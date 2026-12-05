module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Technical Lemmas for Accelerated SGD on Non-Strongly-Convex Least Squares

This module formalizes the $2 \times 2$ spectral, potential, and infinite-series technical
lemmas from the appendix of Varre and Flammarion (arXiv:2203.01744v1).

## Main declarations

* `Papers.«arxiv-2203.01744».gammaMat`: the $2 \times 2$ transition matrix $\Gamma(a, b)$.
* `Papers.«arxiv-2203.01744».alephMat`: the $2 \times 2$ noise matrix $\aleph(a, b)$.
* `Papers.«arxiv-2203.01744».onesMat2`: the $2 \times 2$ all-ones matrix.
* `Papers.«arxiv-2203.01744».invA2Mat`: the $2 \times 2$ matrix $\mathrm{diag}(0, 1 / a^2)$.
* `Papers.«arxiv-2203.01744».stepWeightMat`: the $2 \times 2$ step-weight matrix with rows $(b, a)$.
* `Papers.«arxiv-2203.01744».frobInner2`: the Frobenius inner product $\mathrm{tr}(A^\top B)$ on
  $2 \times 2$ real matrices.
* `Papers.«arxiv-2203.01744».rDisc`, `Papers.«arxiv-2203.01744».rPlus`,
  `Papers.«arxiv-2203.01744».rMinus`, `Papers.«arxiv-2203.01744».rDiff`: complex eigenvalues
  $r_+, r_-$ and spectral gap $\Delta = r_+ - r_-$ of $\Gamma(a, b)$.
* `Papers.«arxiv-2203.01744».eigenU`, `Papers.«arxiv-2203.01744».eigenUInv`,
  `Papers.«arxiv-2203.01744».eigenDiag`: complex eigendecomposition matrices $U, U^{-1}, \Lambda$.
* `Papers.«arxiv-2203.01744».eigen_decomposition_gamma`,
  `Papers.«arxiv-2203.01744».norm_rPlus_lt_one`,
  `Papers.«arxiv-2203.01744».norm_rMinus_lt_one`: eigendecomposition and spectral radius bound
  $|r_+|, |r_-| < 1$ for $0 < a, b < 1$.
* `Papers.«arxiv-2203.01744».norm_one_sub_rPlus_mul_pow_sub_div_sq_le` and
  `Papers.«arxiv-2203.01744».frobInner2_invA2Mat_gammaMat_pow_le`: one-dimensional Nesterov
  potential bounds for $\Gamma^t \aleph (\Gamma^t)^\top$.
* `Papers.«arxiv-2203.01744».seriesLimitAleph`, `Papers.«arxiv-2203.01744».seriesLimitOnes`,
  `Papers.«arxiv-2203.01744».tsum_gammaMat_pow_alephMat`,
  `Papers.«arxiv-2203.01744».stepWeightMat_mul_tsum_gammaMat_pow_onesMat2`,
  `Papers.«arxiv-2203.01744».tsum_nuSeries`,
  `Papers.«arxiv-2203.01744».tsum_nuSeries_complex`: exact closed-form matrix and scalar
  infinite series for $\Gamma(a, b)$.
* `Papers.«arxiv-2203.01744».sq_add_gammaMat_pow_mulVec_le_min`: deterministic one-dimensional
  Nesterov potential bound $u_t^2 \le \min(1 / a, 8(t + 1) / b)$.

## Source correspondence

* Appendix E (`\label{app:technical-lemmas}`, `asgd.tex` lines 1614–2343): Property 2
  (`\label{pro:eigen-decomposition-A}`), Lemma 35 (`\label{lem:nesterov:1D}`), Lemma 36
  (1D potential), Lemma 37 (`\label{lem:A-infinite-series}`), Lemma 38
  (`\label{lem:bias-infinite-series}`), and Lemma 39 (`\label{lem:series-rplus-rminus}`).
* Appendix C.5 (`\label{app:nesterov-potential}`, `asgd.tex` lines 975–1019): 1D scalar potential
  inequality underlying Lemma 27 (`\label{lem:nesterov-potential-H}`).
-/

@[expose] public section

namespace Papers.arxiv_2203_01744

open Matrix Filter Topology

/-! ### $2 \times 2$ Matrices and Frobenius Inner Product -/

/-- The $2 \times 2$ scalar transition matrix
$\Gamma(a, b) = \begin{bmatrix} 1 - b & 1 - b \\ -a & 1 - a \end{bmatrix}$. -/
def gammaMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => 1 - b
    | 0, 1 => 1 - b
    | 1, 0 => -a
    | _, _ => 1 - a)

theorem gammaMat_def (a b : ℝ) :
    gammaMat a b =
      Matrix.of (fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => 1 - b
        | 0, 1 => 1 - b
        | 1, 0 => -a
        | _, _ => 1 - a) := rfl

@[simp, grind =] theorem gammaMat_apply_zero_zero (a b : ℝ) : gammaMat a b 0 0 = 1 - b := rfl
@[simp, grind =] theorem gammaMat_apply_zero_one (a b : ℝ) : gammaMat a b 0 1 = 1 - b := rfl
@[simp, grind =] theorem gammaMat_apply_one_zero (a b : ℝ) : gammaMat a b 1 0 = -a := rfl
@[simp, grind =] theorem gammaMat_apply_one_one (a b : ℝ) : gammaMat a b 1 1 = 1 - a := rfl

/-- The $2 \times 2$ rank-one noise matrix
$\aleph(a, b) = \begin{bmatrix} b^2 & b a \\ b a & a^2 \end{bmatrix}$. -/
def alephMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => b ^ 2
    | 0, 1 => b * a
    | 1, 0 => b * a
    | _, _ => a ^ 2)

theorem alephMat_def (a b : ℝ) :
    alephMat a b =
      Matrix.of (fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => b ^ 2
        | 0, 1 => b * a
        | 1, 0 => b * a
        | _, _ => a ^ 2) := rfl

@[simp, grind =] theorem alephMat_apply_zero_zero (a b : ℝ) : alephMat a b 0 0 = b ^ 2 := rfl
@[simp, grind =] theorem alephMat_apply_zero_one (a b : ℝ) : alephMat a b 0 1 = b * a := rfl
@[simp, grind =] theorem alephMat_apply_one_zero (a b : ℝ) : alephMat a b 1 0 = b * a := rfl
@[simp, grind =] theorem alephMat_apply_one_one (a b : ℝ) : alephMat a b 1 1 = a ^ 2 := rfl

/-- The $2 \times 2$ all-ones matrix $\begin{bmatrix} 1 & 1 \\ 1 & 1 \end{bmatrix}$. -/
def onesMat2 : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun _ _ ↦ 1)

theorem onesMat2_def : onesMat2 = Matrix.of (fun _ _ ↦ 1) := rfl

@[simp, grind =] theorem onesMat2_apply (i j : Fin 2) : onesMat2 i j = 1 := rfl

/-- The $2 \times 2$ matrix $\begin{bmatrix} 0 & 0 \\ 0 & 1 / a^2 \end{bmatrix}$. -/
noncomputable def invA2Mat (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun (i j : Fin 2) ↦
    match i, j with
    | 1, 1 => 1 / a ^ 2
    | _, _ => 0)

theorem invA2Mat_def (a : ℝ) :
    invA2Mat a =
      Matrix.of (fun (i j : Fin 2) ↦
        match i, j with
        | 1, 1 => 1 / a ^ 2
        | _, _ => 0) := rfl

@[simp, grind =] theorem invA2Mat_apply_zero_zero (a : ℝ) : invA2Mat a 0 0 = 0 := rfl
@[simp, grind =] theorem invA2Mat_apply_zero_one (a : ℝ) : invA2Mat a 0 1 = 0 := rfl
@[simp, grind =] theorem invA2Mat_apply_one_zero (a : ℝ) : invA2Mat a 1 0 = 0 := rfl
@[simp, grind =] theorem invA2Mat_apply_one_one (a : ℝ) : invA2Mat a 1 1 = 1 / a ^ 2 := rfl

/-- The $2 \times 2$ step-weight matrix $\begin{bmatrix} b & a \\ b & a \end{bmatrix}$. -/
def stepWeightMat (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun (_ j : Fin 2) ↦
    match j with
    | 0 => b
    | _ => a)

theorem stepWeightMat_def (a b : ℝ) :
    stepWeightMat a b =
      Matrix.of (fun (_ j : Fin 2) ↦
        match j with
        | 0 => b
        | _ => a) := rfl

@[simp, grind =] theorem stepWeightMat_apply_zero_zero (a b : ℝ) : stepWeightMat a b 0 0 = b := rfl
@[simp, grind =] theorem stepWeightMat_apply_zero_one (a b : ℝ) : stepWeightMat a b 0 1 = a := rfl
@[simp, grind =] theorem stepWeightMat_apply_one_zero (a b : ℝ) : stepWeightMat a b 1 0 = b := rfl
@[simp, grind =] theorem stepWeightMat_apply_one_one (a b : ℝ) : stepWeightMat a b 1 1 = a := rfl

/-- The Frobenius inner product $\langle A, B \rangle = \mathrm{tr}(A^\top B)$ on $2 \times 2$
real matrices. -/
def frobInner2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Aᵀ * B).trace

theorem frobInner2_def (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2 A B = (Aᵀ * B).trace := rfl

@[simp, grind =]
theorem frobInner2_invA2Mat (a : ℝ) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner2 (invA2Mat a) B = (1 / a ^ 2) * B 1 1 := by
  simp [frobInner2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

/-! ### Complex Eigenvalues and Eigendecomposition of $\Gamma(a, b)$ -/

/-- The complex square root $\sqrt{((a + b) / 2)^2 - a}$ appearing in the eigenvalues of
$\Gamma(a, b)$. -/
noncomputable def rDisc (a b : ℝ) : ℂ :=
  if ((a + b) / 2) ^ 2 - a ≥ 0 then
    (Real.sqrt (((a + b) / 2) ^ 2 - a) : ℂ)
  else
    Complex.I * (Real.sqrt (a - ((a + b) / 2) ^ 2) : ℂ)

theorem rDisc_def (a b : ℝ) :
    rDisc a b =
      if ((a + b) / 2) ^ 2 - a ≥ 0 then
        (Real.sqrt (((a + b) / 2) ^ 2 - a) : ℂ)
      else
        Complex.I * (Real.sqrt (a - ((a + b) / 2) ^ 2) : ℂ) := rfl

/-- The eigenvalue $r_+ = 1 - \frac{a + b}{2} + \sqrt{\left(\frac{a + b}{2}\right)^2 - a}$ of
$\Gamma(a, b)$. -/
noncomputable def rPlus (a b : ℝ) : ℂ :=
  1 - ((a + b) / 2 : ℝ) + rDisc a b

theorem rPlus_def (a b : ℝ) : rPlus a b = 1 - ((a + b) / 2 : ℝ) + rDisc a b := rfl

/-- The eigenvalue $r_- = 1 - \frac{a + b}{2} - \sqrt{\left(\frac{a + b}{2}\right)^2 - a}$ of
$\Gamma(a, b)$. -/
noncomputable def rMinus (a b : ℝ) : ℂ :=
  1 - ((a + b) / 2 : ℝ) - rDisc a b

theorem rMinus_def (a b : ℝ) : rMinus a b = 1 - ((a + b) / 2 : ℝ) - rDisc a b := rfl

/-- The spectral difference $\Delta = r_+ - r_-$ of $\Gamma(a, b)$. -/
noncomputable def rDiff (a b : ℝ) : ℂ :=
  rPlus a b - rMinus a b

theorem rDiff_def (a b : ℝ) : rDiff a b = rPlus a b - rMinus a b := rfl

theorem rDiff_eq_two_mul_rDisc (a b : ℝ) : rDiff a b = 2 * rDisc a b := by
  dsimp [rDiff, rPlus, rMinus]; ring

@[simp, grind =]
theorem rDisc_sq (a b : ℝ) :
    rDisc a b ^ 2 = ((((a + b) / 2) ^ 2 - a : ℝ) : ℂ) := by
  dsimp [rDisc]
  split_ifs with h
  · rw [← Complex.ofReal_pow, Real.sq_sqrt h]
  · have h' : 0 ≤ a - ((a + b) / 2) ^ 2 := by linarith
    calc
      (Complex.I * (Real.sqrt (a - ((a + b) / 2) ^ 2) : ℂ)) ^ 2
        = Complex.I ^ 2 * ((Real.sqrt (a - ((a + b) / 2) ^ 2) ^ 2 : ℝ) : ℂ) := by push_cast; ring
      _ = ((((a + b) / 2) ^ 2 - a : ℝ) : ℂ) := by
        rw [Complex.I_sq, Real.sq_sqrt h']; push_cast; ring

/-- Sum of the eigenvalues $r_+ + r_- = 2 - (a + b)$. -/
@[simp, grind =]
theorem rPlus_add_rMinus (a b : ℝ) : rPlus a b + rMinus a b = 2 - (a + b) := by
  dsimp [rPlus, rMinus]; push_cast; ring

/-- Product of the eigenvalues $r_+ r_- = 1 - b$. -/
@[simp, grind =]
theorem rPlus_mul_rMinus (a b : ℝ) : rPlus a b * rMinus a b = 1 - b := by
  have h : rPlus a b * rMinus a b = (1 - ((a + b) / 2 : ℝ)) ^ 2 - rDisc a b ^ 2 := by
    dsimp [rPlus, rMinus]; ring
  rw [h, rDisc_sq]; push_cast; ring

/-- Product identity $(1 - r_+)(1 - r_-) = a$. -/
@[simp, grind =]
theorem one_sub_rPlus_mul_one_sub_rMinus (a b : ℝ) :
    (1 - rPlus a b) * (1 - rMinus a b) = a := by
  have h : (1 - rPlus a b) * (1 - rMinus a b) =
      1 - (rPlus a b + rMinus a b) + rPlus a b * rMinus a b := by ring
  rw [h, rPlus_add_rMinus, rPlus_mul_rMinus]; ring

/-- Characteristic polynomial identity for $r_+$. -/
theorem rPlus_sq (a b : ℝ) : rPlus a b ^ 2 = (2 - a - b) * rPlus a b - (1 - b) := by
  calc
    rPlus a b ^ 2 = (rPlus a b + rMinus a b) * rPlus a b - rPlus a b * rMinus a b := by ring
    _ = (2 - a - b) * rPlus a b - (1 - b) := by
      rw [rPlus_add_rMinus, rPlus_mul_rMinus]; ring

/-- Characteristic polynomial identity for $r_-$. -/
theorem rMinus_sq (a b : ℝ) : rMinus a b ^ 2 = (2 - a - b) * rMinus a b - (1 - b) := by
  calc
    rMinus a b ^ 2 = (rPlus a b + rMinus a b) * rMinus a b - rPlus a b * rMinus a b := by ring
    _ = (2 - a - b) * rMinus a b - (1 - b) := by
      rw [rPlus_add_rMinus, rPlus_mul_rMinus]; ring

/-- The complex eigenvector matrix $U$ of $\Gamma(a, b)$. -/
noncomputable def eigenU (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / rDiff a b) •
    Matrix.of (fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => rMinus a b / (1 - rMinus a b)
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => (1 - rPlus a b) / rPlus a b)

theorem eigenU_def (a b : ℝ) :
    eigenU a b =
      (1 / rDiff a b) •
        Matrix.of (fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => rMinus a b / (1 - rMinus a b)
          | 0, 1 => 1
          | 1, 0 => 1
          | _, _ => (1 - rPlus a b) / rPlus a b) := rfl

/-- The inverse eigenvector matrix
$U^{-1} = \begin{bmatrix} -a & (1 - r_-) r_+ \\ (1 - r_-) r_+ & -r_+ r_- \end{bmatrix}$
of $\Gamma(a, b)$. -/
noncomputable def eigenUInv (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => -(a : ℂ)
    | 0, 1 => (1 - rMinus a b) * rPlus a b
    | 1, 0 => (1 - rMinus a b) * rPlus a b
    | _, _ => -(rPlus a b * rMinus a b))

theorem eigenUInv_def (a b : ℝ) :
    eigenUInv a b =
      Matrix.of (fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => -(a : ℂ)
        | 0, 1 => (1 - rMinus a b) * rPlus a b
        | 1, 0 => (1 - rMinus a b) * rPlus a b
        | _, _ => -(rPlus a b * rMinus a b)) := rfl

/-- The diagonal eigenvalue matrix
$\Lambda = \begin{bmatrix} r_+ & 0 \\ 0 & r_- \end{bmatrix}$ of $\Gamma(a, b)$. -/
noncomputable def eigenDiag (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of (fun (i j : Fin 2) ↦
    match i, j with
    | 0, 0 => rPlus a b
    | 1, 1 => rMinus a b
    | _, _ => 0)

theorem eigenDiag_def (a b : ℝ) :
    eigenDiag a b =
      Matrix.of (fun (i j : Fin 2) ↦
        match i, j with
        | 0, 0 => rPlus a b
        | 1, 1 => rMinus a b
        | _, _ => 0) := rfl

/-- The matrix $U$ in the eigendecomposition of $\Gamma(a, b)$ is symmetric. -/
theorem isSymm_eigenU (a b : ℝ) : (eigenU a b).IsSymm := by
  ext i j; revert i j; simp only [Fin.forall_fin_two]; refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The matrix $U^{-1}$ in the eigendecomposition of $\Gamma(a, b)$ is symmetric. -/
theorem isSymm_eigenUInv (a b : ℝ) : (eigenUInv a b).IsSymm := by
  ext i j; revert i j; simp only [Fin.forall_fin_two]; refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

private theorem one_sub_rMinus_ne_zero {a : ℝ} (b : ℝ) (ha : 0 < a) :
    1 - rMinus a b ≠ 0 := by
  intro h
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
  have hmul := one_sub_rPlus_mul_one_sub_rMinus a b
  rw [h, mul_zero] at hmul
  exact ha0 hmul.symm

private theorem rPlus_ne_zero (a : ℝ) {b : ℝ} (hb : b < 1) :
    rPlus a b ≠ 0 := by
  intro h
  have hb0 : (1 - b : ℂ) ≠ 0 := by
    have h1 : (1 - b : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr hb)
    exact_mod_cast h1
  have hmul := rPlus_mul_rMinus a b
  rw [h, zero_mul] at hmul
  exact hb0 hmul.symm

/-- Inverse relation $U U^{-1} = I$ when $0 < a$, $b < 1$, and $\Delta \neq 0$. -/
theorem eigenU_mul_eigenUInv {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hΔ : rDiff a b ≠ 0) :
    eigenU a b * eigenUInv a b = 1 := by
  have hrm : 1 - rMinus a b ≠ 0 := one_sub_rMinus_ne_zero b ha
  have hrp : rPlus a b ≠ 0 := rPlus_ne_zero a hb
  have ha_eq : (a : ℂ) = (1 - rPlus a b) * (1 - rMinus a b) :=
    (one_sub_rPlus_mul_one_sub_rMinus a b).symm
  have hΔ_eq : rDiff a b = rPlus a b - rMinus a b := rfl
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [eigenU, eigenUInv, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
    field_simp [hrm, hΔ]
    rw [ha_eq, hΔ_eq]
    ring
  · simp only [eigenU, eigenUInv, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul]
    have h01 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := rfl
    rw [h01]
    field_simp [hrm, hΔ]
    ring
  · simp only [eigenU, eigenUInv, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul]
    have h10 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := rfl
    rw [h10]
    field_simp [hrp, hΔ]
    rw [ha_eq]
    ring
  · simp only [eigenU, eigenUInv, Matrix.smul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul, Matrix.one_apply_eq]
    field_simp [hrp, hΔ]
    rw [hΔ_eq]
    ring

/-- Eigendecomposition $U \Lambda U^{-1} = \Gamma(a, b)$ over $\mathbb{C}$ when $0 < a$, $b < 1$,
and $\Delta \neq 0$. -/
theorem eigen_decomposition_gamma {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hΔ : rDiff a b ≠ 0) :
    eigenU a b * eigenDiag a b * eigenUInv a b = (gammaMat a b).map Complex.ofReal := by
  have hrm : 1 - rMinus a b ≠ 0 := one_sub_rMinus_ne_zero b ha
  have hrp : rPlus a b ≠ 0 := rPlus_ne_zero a hb
  have ha_eq : (a : ℂ) = (1 - rPlus a b) * (1 - rMinus a b) :=
    (one_sub_rPlus_mul_one_sub_rMinus a b).symm
  have hb_eq : (1 - b : ℂ) = rPlus a b * rMinus a b := (rPlus_mul_rMinus a b).symm
  have hΔ_eq : rDiff a b = rPlus a b - rMinus a b := rfl
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp only [eigenU, eigenDiag, eigenUInv, gammaMat, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul,
      Matrix.map_apply, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hrm, hΔ]
    rw [ha_eq, hb_eq, hΔ_eq]
    ring
  · simp only [eigenU, eigenDiag, eigenUInv, gammaMat, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul,
      Matrix.map_apply, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hrm, hΔ]
    rw [hb_eq, hΔ_eq]
    ring
  · simp only [eigenU, eigenDiag, eigenUInv, gammaMat, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul,
      Matrix.map_apply, Complex.ofReal_neg]
    field_simp [hrp, hΔ]
    rw [ha_eq, hΔ_eq]
    ring
  · simp only [eigenU, eigenDiag, eigenUInv, gammaMat, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul,
      Matrix.map_apply, Complex.ofReal_sub, Complex.ofReal_one]
    field_simp [hrp, hΔ]
    rw [ha_eq, hΔ_eq]
    ring

private theorem star_rDisc_of_neg {a b : ℝ} (h : ¬ (((a + b) / 2) ^ 2 - a ≥ 0)) :
    star (rDisc a b) = -rDisc a b := by
  rw [rDisc_def, ite_eq_right_iff.mpr fun h' ↦ (h h').elim]
  simp

private theorem star_rPlus_of_neg {a b : ℝ} (h : ¬ (((a + b) / 2) ^ 2 - a ≥ 0)) :
    star (rPlus a b) = rMinus a b := by
  rw [rPlus_def, rMinus_def, star_add, star_sub, star_one, star_rDisc_of_neg h]
  have h_real : star (((a + b) / 2 : ℝ) : ℂ) = (((a + b) / 2 : ℝ) : ℂ) :=
    Complex.conj_ofReal _
  rw [h_real]
  ring

/-- For $0 < a < 1$ and $0 < b < 1$, the eigenvalue $r_+$ satisfies $\|r_+\| < 1$. -/
theorem norm_rPlus_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ‖rPlus a b‖ < 1 := by
  by_cases h : ((a + b) / 2) ^ 2 - a ≥ 0
  · have hrp :
        rPlus a b = ((1 - (a + b) / 2 + Real.sqrt (((a + b) / 2) ^ 2 - a) : ℝ) : ℂ) := by
      rw [rPlus_def, rDisc_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
      push_cast; ring
    rw [hrp, Complex.norm_real, Real.norm_eq_abs]
    have hab : 0 < (a + b) / 2 := by linarith
    have hs_lt : Real.sqrt (((a + b) / 2) ^ 2 - a) < (a + b) / 2 :=
      (Real.sqrt_lt' hab).mpr (by linarith)
    have h_pos : 0 < 1 - (a + b) / 2 + Real.sqrt (((a + b) / 2) ^ 2 - a) := by
      have hs_nonneg : 0 ≤ Real.sqrt (((a + b) / 2) ^ 2 - a) := Real.sqrt_nonneg _
      linarith
    rw [abs_of_pos h_pos]
    linarith
  · have hmul : ((Complex.normSq (rPlus a b) : ℝ) : ℂ) = rPlus a b * star (rPlus a b) := by
      rw [Complex.star_def, Complex.mul_conj]
    rw [star_rPlus_of_neg h, rPlus_mul_rMinus] at hmul
    have h_normSq : Complex.normSq (rPlus a b) = 1 - b :=
      Complex.ofReal_injective (by exact_mod_cast hmul)
    have h_norm_sq : ‖rPlus a b‖ ^ 2 = 1 - b := by
      rw [← Complex.normSq_eq_norm_sq, h_normSq]
    have h_nonneg : 0 ≤ ‖rPlus a b‖ := norm_nonneg _
    nlinarith

/-- For $0 < a < 1$ and $0 < b < 1$, the eigenvalue $r_-$ satisfies $\|r_-\| < 1$. -/
theorem norm_rMinus_lt_one {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1) :
    ‖rMinus a b‖ < 1 := by
  by_cases h : ((a + b) / 2) ^ 2 - a ≥ 0
  · have hrm :
        rMinus a b = ((1 - (a + b) / 2 - Real.sqrt (((a + b) / 2) ^ 2 - a) : ℝ) : ℂ) := by
      rw [rMinus_def, rDisc_def, ite_eq_left_iff.mpr fun h' ↦ (h' h).elim]
      push_cast; ring
    rw [hrm, Complex.norm_real, Real.norm_eq_abs]
    have hm_pos : 0 < 1 - (a + b) / 2 := by linarith
    have hs_lt_m : Real.sqrt (((a + b) / 2) ^ 2 - a) < 1 - (a + b) / 2 :=
      (Real.sqrt_lt' hm_pos).mpr (by linarith)
    have h_pos : 0 < 1 - (a + b) / 2 - Real.sqrt (((a + b) / 2) ^ 2 - a) := by linarith
    have hs_nonneg : 0 ≤ Real.sqrt (((a + b) / 2) ^ 2 - a) := Real.sqrt_nonneg _
    rw [abs_of_pos h_pos]
    linarith
  · rw [← star_rPlus_of_neg h, norm_star]
    exact norm_rPlus_lt_one ha0 ha1 hb0 hb1

/-! ### One-Dimensional Nesterov Sequence and Potential Bounds -/

/-- Closed form of $\Delta \cdot \Gamma(a, b)^{t+1} \begin{bmatrix} 1 \\ 0 \end{bmatrix}$ over
$\mathbb{C}$ in terms of $r_+$ and $r_-$. -/
theorem rDiff_smul_gammaMat_pow_succ_mulVec_e0 (a b : ℝ) (t : ℕ) :
    rDiff a b • (((gammaMat a b).map Complex.ofReal) ^ (t + 1)).mulVec ![1, 0] =
      ![-rPlus a b * rMinus a b *
          ((1 - rPlus a b) * rPlus a b ^ t - (1 - rMinus a b) * rMinus a b ^ t),
        -(a : ℂ) * (rPlus a b ^ (t + 1) - rMinus a b ^ (t + 1))] := by
  have ha_eq : (a : ℂ) = (1 - rPlus a b) * (1 - rMinus a b) :=
    (one_sub_rPlus_mul_one_sub_rMinus a b).symm
  have hb_eq : (1 - b : ℂ) = rPlus a b * rMinus a b := (rPlus_mul_rMinus a b).symm
  have hΔ_eq : rDiff a b = rPlus a b - rMinus a b := rfl
  induction t with
  | zero =>
    ext i
    revert i
    simp only [Fin.forall_fin_two]
    constructor
    · simp only [zero_add, pow_one, pow_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.isValue, Matrix.map_apply, gammaMat_apply_zero_zero, gammaMat_apply_zero_one,
        Complex.ofReal_sub, Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      rw [hb_eq, hΔ_eq]; ring
    · simp only [zero_add, pow_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.map_apply, gammaMat_apply_one_zero, gammaMat_apply_one_one, Complex.ofReal_neg,
        Complex.ofReal_sub, Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.smul_apply, smul_eq_mul]
      rw [hΔ_eq]; ring
  | succ t ih =>
    have h_step :
        rDiff a b • (((gammaMat a b).map Complex.ofReal) ^ (t + 1 + 1)).mulVec ![1, 0] =
          ((gammaMat a b).map Complex.ofReal).mulVec
            (rDiff a b • (((gammaMat a b).map Complex.ofReal) ^ (t + 1)).mulVec ![1, 0]) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    rw [h_step, ih]
    ext i
    revert i
    simp only [Fin.forall_fin_two]
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.map_apply,
        gammaMat_apply_zero_zero, gammaMat_apply_zero_one, Complex.ofReal_sub, Complex.ofReal_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hb_eq, ha_eq]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.map_apply,
        gammaMat_apply_one_zero, gammaMat_apply_one_one, Complex.ofReal_neg, Complex.ofReal_sub,
        Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ha_eq]; ring

/-- Closed form of $\Delta \cdot \Gamma(a, b)^t \begin{bmatrix} b \\ a \end{bmatrix}$ over
$\mathbb{C}$ in terms of $r_+$ and $r_-$. -/
theorem rDiff_smul_gammaMat_pow_mulVec_ba (a b : ℝ) (t : ℕ) :
    rDiff a b • (((gammaMat a b).map Complex.ofReal) ^ t).mulVec ![(b : ℂ), (a : ℂ)] =
      ![-(rMinus a b * (1 - rPlus a b) ^ 2 * rPlus a b ^ t -
          rPlus a b * (1 - rMinus a b) ^ 2 * rMinus a b ^ t),
        -(a : ℂ) * ((1 - rPlus a b) * rPlus a b ^ t - (1 - rMinus a b) * rMinus a b ^ t)] := by
  have ha_eq : (a : ℂ) = (1 - rPlus a b) * (1 - rMinus a b) :=
    (one_sub_rPlus_mul_one_sub_rMinus a b).symm
  have hb_eq : (1 - b : ℂ) = rPlus a b * rMinus a b := (rPlus_mul_rMinus a b).symm
  have hb_val : (b : ℂ) = 1 - rPlus a b * rMinus a b := by linear_combination -hb_eq
  have hΔ_eq : rDiff a b = rPlus a b - rMinus a b := rfl
  induction t with
  | zero =>
    ext i
    revert i
    simp only [Fin.forall_fin_two]
    constructor
    · simp only [pow_zero, Matrix.one_mulVec, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      rw [hb_val, hΔ_eq]; ring
    · simp only [pow_zero, Matrix.one_mulVec, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      rw [hΔ_eq]; ring
  | succ t ih =>
    have h_step :
        rDiff a b • (((gammaMat a b).map Complex.ofReal) ^ (t + 1)).mulVec ![(b : ℂ), (a : ℂ)] =
          ((gammaMat a b).map Complex.ofReal).mulVec
            (rDiff a b • (((gammaMat a b).map Complex.ofReal) ^ t).mulVec ![(b : ℂ), (a : ℂ)]) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_smul]
    rw [h_step, ih]
    ext i
    revert i
    simp only [Fin.forall_fin_two]
    constructor
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.map_apply,
        gammaMat_apply_zero_zero, gammaMat_apply_zero_one, Complex.ofReal_sub, Complex.ofReal_one,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [hb_eq, ha_eq]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.map_apply,
        gammaMat_apply_one_zero, gammaMat_apply_one_one, Complex.ofReal_neg, Complex.ofReal_sub,
        Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [ha_eq]; ring

private theorem map_ofReal_gammaMat_pow_mulVec (a b : ℝ) (v : Fin 2 → ℝ) (t : ℕ) :
    (((gammaMat a b).map Complex.ofReal) ^ t).mulVec (fun i ↦ (v i : ℂ)) =
      fun i ↦ (((gammaMat a b ^ t).mulVec v i : ℝ) : ℂ) := by
  induction t with
  | zero => ext i; simp
  | succ t ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ih]
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem map_ofReal_gammaMat_pow_mulVec_ba (a b : ℝ) (t : ℕ) (i : Fin 2) :
    (((gammaMat a b).map Complex.ofReal) ^ t).mulVec ![(b : ℂ), (a : ℂ)] i =
      (((gammaMat a b ^ t).mulVec ![b, a] i : ℝ) : ℂ) := by
  have hvec : (![(b : ℂ), (a : ℂ)] : Fin 2 → ℂ) = fun j ↦ (![b, a] j : ℂ) := by
    ext j; revert j; simp [Fin.forall_fin_two]
  rw [hvec, map_ofReal_gammaMat_pow_mulVec]

/-- Exact one-step identity for the quadratic potential $V(v, w) = v^2 + \frac{1}{a} w^2$ along
$\Gamma(a, b)$. -/
theorem gammaMat_potential_step {a : ℝ} (b : ℝ) (ha : a ≠ 0) (u : Fin 2 → ℝ) :
    (((gammaMat a b).mulVec u 0) ^ 2 + (1 / a) * ((gammaMat a b).mulVec u 1) ^ 2) -
        ((u 0) ^ 2 + (1 / a) * (u 1) ^ 2) =
      -(b * (2 - b) - a) * (u 0 + u 1) ^ 2 - (u 1) ^ 2 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    gammaMat_apply_zero_zero, gammaMat_apply_zero_one, gammaMat_apply_one_zero,
    gammaMat_apply_one_one]
  field_simp [ha]
  ring

/-- Monotonicity of the potential $V(v, w) = v^2 + \frac{1}{a} w^2$ along powers of $\Gamma(a, b)$
when $0 < a \le b \le 1$. -/
theorem gammaMat_potential_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (u : Fin 2 → ℝ) (t : ℕ) :
    (((gammaMat a b ^ t).mulVec u 0) ^ 2 + (1 / a) * ((gammaMat a b ^ t).mulVec u 1) ^ 2) ≤
      (u 0) ^ 2 + (1 / a) * (u 1) ^ 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h_vec : (gammaMat a b ^ (t + 1)).mulVec u =
        (gammaMat a b).mulVec ((gammaMat a b ^ t).mulVec u) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    rw [h_vec]
    have h_step := gammaMat_potential_step b (ne_of_gt ha) ((gammaMat a b ^ t).mulVec u)
    have h_coeff : 0 ≤ b * (2 - b) - a := by nlinarith
    have h_nonpos :
        -(b * (2 - b) - a) *
            ((gammaMat a b ^ t).mulVec u 0 + (gammaMat a b ^ t).mulVec u 1) ^ 2 -
          ((gammaMat a b ^ t).mulVec u 1) ^ 2 ≤ 0 := by
      have h1 : 0 ≤ (b * (2 - b) - a) *
          ((gammaMat a b ^ t).mulVec u 0 + (gammaMat a b ^ t).mulVec u 1) ^ 2 :=
        mul_nonneg h_coeff (sq_nonneg _)
      have h2 : 0 ≤ ((gammaMat a b ^ t).mulVec u 1) ^ 2 := sq_nonneg _
      linarith
    linarith

private theorem gammaMat_pow_alephMat_apply (a b : ℝ) (t : ℕ) (i j : Fin 2) :
    (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j =
      ((gammaMat a b ^ t).mulVec ![b, a] i) * ((gammaMat a b ^ t).mulVec ![b, a] j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Fin.isValue, alephMat_apply_zero_zero, alephMat_apply_zero_one,
    alephMat_apply_one_zero, alephMat_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private theorem one_sub_b_mul_gammaMat_pow_mulVec_ba_one (a b : ℝ) (t : ℕ) :
    (1 - b) * ((gammaMat a b ^ t).mulVec ![b, a] 1) =
      a * ((gammaMat a b ^ t).mulVec ![1 - b, -a] 0) := by
  have h1 : ![b, a] = (1 - gammaMat a b).mulVec ![1, 0] := by
    ext i; revert i
    simp [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h2 : ![1 - b, -a] = (gammaMat a b).mulVec ![1, 0] := by
    ext i; revert i
    simp [Fin.forall_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h_comm1 :
      (gammaMat a b ^ t).mulVec ((1 - gammaMat a b).mulVec ![1, 0]) =
        (1 - gammaMat a b).mulVec ((gammaMat a b ^ t).mulVec ![1, 0]) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, mul_sub, sub_mul, mul_one, one_mul,
      ← pow_succ, ← pow_succ']
  have h_comm2 :
      (gammaMat a b ^ t).mulVec ((gammaMat a b).mulVec ![1, 0]) =
        (gammaMat a b).mulVec ((gammaMat a b ^ t).mulVec ![1, 0]) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← pow_succ, ← pow_succ']
  rw [h1, h_comm1, h2, h_comm2]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
    Matrix.sub_apply, Matrix.one_apply, ite_true, one_ne_zero, ite_false,
    gammaMat_apply_one_zero, gammaMat_apply_one_one, gammaMat_apply_zero_zero,
    gammaMat_apply_zero_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- For $0 < a \le b < 1$ and $T \in \mathbb{N}$, the weighted Frobenius inner product of
$\Gamma^T \aleph (\Gamma^T)^\top$ against $\mathrm{diag}(0, 1 / a^2)$ is at most
$1 + \frac{a}{(1 - b)^2}$. -/
theorem frobInner2_invA2Mat_gammaMat_pow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b < 1)
    (T : ℕ) :
    frobInner2 (invA2Mat a) (gammaMat a b ^ T * alephMat a b * (gammaMat a b ^ T)ᵀ) ≤
      1 + a / (1 - b) ^ 2 := by
  rw [frobInner2_invA2Mat, gammaMat_pow_alephMat_apply, ← sq]
  have hb_pos : 0 < 1 - b := by linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha
  have h_rel := one_sub_b_mul_gammaMat_pow_mulVec_ba_one a b T
  have h_pot := gammaMat_potential_le ha hab (le_of_lt hb1) ![1 - b, -a] T
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h_pot
  have h_w_nonneg : 0 ≤ (1 / a) * ((gammaMat a b ^ T).mulVec ![1 - b, -a] 1) ^ 2 :=
    mul_nonneg (one_div_nonneg.mpr (le_of_lt ha)) (sq_nonneg _)
  have h_v_sq : ((gammaMat a b ^ T).mulVec ![1 - b, -a] 0) ^ 2 ≤ (1 - b) ^ 2 + a := by
    have h_init : (1 - b) ^ 2 + 1 / a * (-a) ^ 2 = (1 - b) ^ 2 + a := by
      field_simp [ha_ne]
    linarith
  have h_mul_sq :
      (1 - b) ^ 2 * ((1 / a ^ 2) * ((gammaMat a b ^ T).mulVec ![b, a] 1) ^ 2) =
        ((gammaMat a b ^ T).mulVec ![1 - b, -a] 0) ^ 2 := by
    calc
      (1 - b) ^ 2 * ((1 / a ^ 2) * ((gammaMat a b ^ T).mulVec ![b, a] 1) ^ 2)
        = (1 / a ^ 2) * ((1 - b) * ((gammaMat a b ^ T).mulVec ![b, a] 1)) ^ 2 := by ring
      _ = (1 / a ^ 2) * (a * ((gammaMat a b ^ T).mulVec ![1 - b, -a] 0)) ^ 2 := by rw [h_rel]
      _ = ((gammaMat a b ^ T).mulVec ![1 - b, -a] 0) ^ 2 := by field_simp [ha_ne]
  have h_div :
      (1 / a ^ 2) * ((gammaMat a b ^ T).mulVec ![b, a] 1) ^ 2 =
        ((gammaMat a b ^ T).mulVec ![1 - b, -a] 0) ^ 2 / (1 - b) ^ 2 := by
    rw [eq_div_iff (ne_of_gt (sq_pos_of_pos hb_pos)), mul_comm, h_mul_sq]
  rw [h_div]
  calc
    ((gammaMat a b ^ T).mulVec ![1 - b, -a] 0) ^ 2 / (1 - b) ^ 2
      ≤ ((1 - b) ^ 2 + a) / (1 - b) ^ 2 :=
        div_le_div_of_nonneg_right h_v_sq (sq_nonneg (1 - b))
    _ = 1 + a / (1 - b) ^ 2 := by
        rw [add_div, div_self (ne_of_gt (sq_pos_of_pos hb_pos))]

/-- One-dimensional Nesterov eigenvalue bound
$\left\| \frac{(1 - r_+) r_+^t - (1 - r_-) r_-^t}{\Delta} \right\|^2 \le 1 + \frac{a}{(1 - b)^2}$
for $0 < a \le b < 1$ and $t \in \mathbb{N}$. -/
theorem norm_one_sub_rPlus_mul_pow_sub_div_sq_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hb1 : b < 1) (t : ℕ) :
    ‖((1 - rPlus a b) * rPlus a b ^ t - (1 - rMinus a b) * rMinus a b ^ t) / rDiff a b‖ ^ 2 ≤
      1 + a / (1 - b) ^ 2 := by
  by_cases hΔ : rDiff a b = 0
  · rw [hΔ, div_zero, norm_zero, sq, mul_zero]
    have hb_pos : 0 < 1 - b := by linarith
    positivity
  · have h_vec := congr_fun (rDiff_smul_gammaMat_pow_mulVec_ba a b t) 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      map_ofReal_gammaMat_pow_mulVec_ba] at h_vec
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ha)
    have h_quot :
        ((1 - rPlus a b) * rPlus a b ^ t - (1 - rMinus a b) * rMinus a b ^ t) / rDiff a b =
          ((-((gammaMat a b ^ t).mulVec ![b, a] 1 / a) : ℝ) : ℂ) := by
      push_cast
      rw [div_eq_iff hΔ]
      calc
        (1 - rPlus a b) * rPlus a b ^ t - (1 - rMinus a b) * rMinus a b ^ t
          = (-(a : ℂ) * ((1 - rPlus a b) * rPlus a b ^ t -
              (1 - rMinus a b) * rMinus a b ^ t)) / -(a : ℂ) := by
            rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr ha_ne)]
        _ = (rDiff a b * (((gammaMat a b ^ t).mulVec ![b, a] 1 : ℝ) : ℂ)) / -(a : ℂ) := by
            rw [← h_vec]
        _ = -((((gammaMat a b ^ t).mulVec ![b, a] 1 : ℝ) : ℂ) / (a : ℂ)) * rDiff a b := by
            ring
    rw [h_quot, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h_sq_eq :
        (-((gammaMat a b ^ t).mulVec ![b, a] 1 / a)) ^ 2 =
          frobInner2 (invA2Mat a) (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) := by
      rw [frobInner2_invA2Mat, gammaMat_pow_alephMat_apply]
      ring
    rw [h_sq_eq]
    exact frobInner2_invA2Mat_gammaMat_pow_le ha hab hb1 t

/-! ### Closed-Form Matrix Infinite Series for $\Gamma(a, b)$ -/

/-- Closed-form limit matrix for $\sum_{t=0}^\infty \Gamma(a, b)^t \aleph (\Gamma(a, b)^t)^\top$:
$\frac{1}{b (4 - (a + 2b))}
\begin{bmatrix} 2a + b(2b - 3a) & a(2b - a) \\ a(2b - a) & 2a^2 \end{bmatrix}$. -/
noncomputable def seriesLimitAleph (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (b * (4 - (a + 2 * b)))) •
    Matrix.of (fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => 2 * a + b * (2 * b - 3 * a)
      | 0, 1 => a * (2 * b - a)
      | 1, 0 => a * (2 * b - a)
      | _, _ => 2 * a ^ 2)

theorem seriesLimitAleph_def (a b : ℝ) :
    seriesLimitAleph a b =
      (1 / (b * (4 - (a + 2 * b)))) •
        Matrix.of (fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => 2 * a + b * (2 * b - 3 * a)
          | 0, 1 => a * (2 * b - a)
          | 1, 0 => a * (2 * b - a)
          | _, _ => 2 * a ^ 2) := rfl

/-- Closed-form limit matrix for
$\sum_{t=0}^\infty (\Gamma(a, b)^t)^\top \mathbf{1}_{2 \times 2} \Gamma(a, b)^t$:
$\frac{1}{a b (4 - (a + 2b))} \begin{bmatrix} 2a & a \\ a & 2 - b \end{bmatrix}$. -/
noncomputable def seriesLimitOnes (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (a * b * (4 - (a + 2 * b)))) •
    Matrix.of (fun (i j : Fin 2) ↦
      match i, j with
      | 0, 0 => 2 * a
      | 0, 1 => a
      | 1, 0 => a
      | _, _ => 2 - b)

theorem seriesLimitOnes_def (a b : ℝ) :
    seriesLimitOnes a b =
      (1 / (a * b * (4 - (a + 2 * b)))) •
        Matrix.of (fun (i j : Fin 2) ↦
          match i, j with
          | 0, 0 => 2 * a
          | 0, 1 => a
          | 1, 0 => a
          | _, _ => 2 - b) := rfl

/-- Discrete Lyapunov equation $M - \Gamma M \Gamma^\top = \aleph$ for `seriesLimitAleph`. -/
theorem seriesLimitAleph_sub_conj {a b : ℝ} (hb : b ≠ 0) (hd : 4 - (a + 2 * b) ≠ 0) :
    seriesLimitAleph a b - gammaMat a b * seriesLimitAleph a b * (gammaMat a b)ᵀ =
      alephMat a b := by
  rw [seriesLimitAleph, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · simp only [gammaMat, alephMat, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul,
        one_div_mul_eq_div]
      rw [div_eq_iff (mul_ne_zero hb hd)]
      ring

/-- Discrete Lyapunov equation $N - \Gamma^\top N \Gamma = \mathbf{1}_{2 \times 2}$ for
`seriesLimitOnes`. -/
theorem seriesLimitOnes_sub_conj {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 4 - (a + 2 * b) ≠ 0) :
    seriesLimitOnes a b - (gammaMat a b)ᵀ * seriesLimitOnes a b * gammaMat a b =
      onesMat2 := by
  rw [seriesLimitOnes, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · simp only [gammaMat, onesMat2, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul,
        one_div_mul_eq_div]
      rw [div_eq_iff (mul_ne_zero (mul_ne_zero ha hb) hd)]
      ring

/-- Finite telescoping identity for $\sum_{t < N} \Gamma^t \aleph (\Gamma^t)^\top$. -/
theorem sum_range_gammaMat_pow_alephMat {a b : ℝ} (hb : b ≠ 0) (hd : 4 - (a + 2 * b) ≠ 0)
    (N : ℕ) :
    ∑ t ∈ Finset.range N, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) =
      seriesLimitAleph a b - gammaMat a b ^ N * seriesLimitAleph a b * (gammaMat a b ^ N)ᵀ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← seriesLimitAleph_sub_conj hb hd]
    have h_step :
        gammaMat a b ^ N *
            (seriesLimitAleph a b - gammaMat a b * seriesLimitAleph a b * (gammaMat a b)ᵀ) *
            (gammaMat a b ^ N)ᵀ =
          gammaMat a b ^ N * seriesLimitAleph a b * (gammaMat a b ^ N)ᵀ -
            gammaMat a b ^ (N + 1) * seriesLimitAleph a b * (gammaMat a b ^ (N + 1))ᵀ := by
      rw [pow_succ, Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [h_step, sub_add_sub_cancel]

/-- Finite telescoping identity for
$\sum_{t < N} (\Gamma^t)^\top \mathbf{1}_{2 \times 2} \Gamma^t$. -/
theorem sum_range_gammaMat_pow_onesMat2 {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hd : 4 - (a + 2 * b) ≠ 0) (N : ℕ) :
    ∑ t ∈ Finset.range N, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) =
      seriesLimitOnes a b - (gammaMat a b ^ N)ᵀ * seriesLimitOnes a b * gammaMat a b ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← seriesLimitOnes_sub_conj ha hb hd]
    have h_step :
        (gammaMat a b ^ N)ᵀ *
            (seriesLimitOnes a b - (gammaMat a b)ᵀ * seriesLimitOnes a b * gammaMat a b) *
            gammaMat a b ^ N =
          (gammaMat a b ^ N)ᵀ * seriesLimitOnes a b * gammaMat a b ^ N -
            (gammaMat a b ^ (N + 1))ᵀ * seriesLimitOnes a b * gammaMat a b ^ (N + 1) := by
      rw [pow_succ', Matrix.transpose_mul, Matrix.mul_sub, Matrix.sub_mul]
      simp only [Matrix.mul_assoc]
    rw [h_step, sub_add_sub_cancel]

private theorem conj_seriesLimitAleph_diag_nonneg {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    0 ≤ (A * seriesLimitAleph a b * Aᵀ) i i := by
  have hd : 0 < 4 - (a + 2 * b) := by linarith
  have h_eq :
      (A * seriesLimitAleph a b * Aᵀ) i i =
        (1 / (b * (4 - (a + 2 * b)))) *
          ((a * (4 - (a + 2 * b)) / 2) * (A i 0) ^ 2 +
            (1 / 2) * ((2 * b - a) * A i 0 + 2 * a * A i 1) ^ 2) := by
    simp only [seriesLimitAleph, Matrix.mul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul]
    ring
  rw [h_eq]
  positivity

private theorem summable_gammaMat_pow_mulVec_ba_sq {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i : Fin 2) :
    Summable (fun t : ℕ ↦ ((gammaMat a b ^ t).mulVec ![b, a] i) ^ 2) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hd_ne : 4 - (a + 2 * b) ≠ 0 := by linarith
  apply summable_of_sum_range_le (c := seriesLimitAleph a b i i)
  · intro t; exact sq_nonneg _
  · intro N
    have h_entry :
        (∑ t ∈ Finset.range N, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ)) i i =
          ∑ t ∈ Finset.range N, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i i := by
      simp [Matrix.sum_apply]
    have h_sum :
        ∑ t ∈ Finset.range N, ((gammaMat a b ^ t).mulVec ![b, a] i) ^ 2 =
          (∑ t ∈ Finset.range N, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ)) i i := by
      rw [h_entry]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [gammaMat_pow_alephMat_apply, sq]
    rw [h_sum, sum_range_gammaMat_pow_alephMat hb_ne hd_ne, Matrix.sub_apply]
    have h_nonneg := conj_seriesLimitAleph_diag_nonneg ha0 ha1 hb0 hb1 (gammaMat a b ^ N) i
    linarith

private theorem tendsto_gammaMat_pow_mulVec_ba_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i : Fin 2) :
    Tendsto (fun t : ℕ ↦ (gammaMat a b ^ t).mulVec ![b, a] i) atTop (nhds 0) := by
  have h_sq := (summable_gammaMat_pow_mulVec_ba_sq ha0 ha1 hb0 hb1 i).tendsto_atTop_zero
  have h_sqrt := (Real.continuous_sqrt.tendsto 0).comp h_sq
  rw [Real.sqrt_zero] at h_sqrt
  have h_abs : Tendsto (fun t : ℕ ↦ |(gammaMat a b ^ t).mulVec ![b, a] i|) atTop (nhds 0) :=
    h_sqrt.congr fun _ ↦ Real.sqrt_sq_eq_abs _
  exact tendsto_zero_iff_norm_tendsto_zero.mpr h_abs

/-- For $0 < a < 1$ and $0 < b < 1$, every entry of $\Gamma(a, b)^t$ tends to $0$ as
$t \to \infty$. -/
theorem tendsto_gammaMat_pow_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i j : Fin 2) :
    Tendsto (fun t : ℕ ↦ (gammaMat a b ^ t) i j) atTop (nhds 0) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha0
  have h_u := tendsto_gammaMat_pow_mulVec_ba_zero ha0 ha1 hb0 hb1 i
  have h_v : Tendsto (fun t : ℕ ↦ (gammaMat a b ^ (t + 1)).mulVec ![b, a] i) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr h_u
  revert j
  rw [Fin.forall_fin_two]
  constructor
  · have h_id :
        (fun t : ℕ ↦ (gammaMat a b ^ t) i 0) =
          fun t : ℕ ↦
            (-1 / a) *
              ((1 - a - b) * ((gammaMat a b ^ t).mulVec ![b, a] i) -
                (gammaMat a b ^ (t + 1)).mulVec ![b, a] i) := by
      ext t
      have h_step :
          (gammaMat a b ^ (t + 1)).mulVec ![b, a] =
            (gammaMat a b ^ t).mulVec ((gammaMat a b).mulVec ![b, a]) := by
        rw [pow_succ, ← Matrix.mulVec_mulVec]
      rw [h_step]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        gammaMat_apply_zero_zero, gammaMat_apply_zero_one, gammaMat_apply_one_zero,
        gammaMat_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha_ne]
      ring
    rw [h_id]
    have h_lim := ((h_u.const_mul (1 - a - b)).sub h_v).const_mul (-1 / a)
    simp only [sub_zero, mul_zero] at h_lim
    exact h_lim
  · have h_id :
        (fun t : ℕ ↦ (gammaMat a b ^ t) i 1) =
          fun t : ℕ ↦
            (1 / a ^ 2) *
              ((1 - b) * (a + b) * ((gammaMat a b ^ t).mulVec ![b, a] i) -
                b * ((gammaMat a b ^ (t + 1)).mulVec ![b, a] i)) := by
      ext t
      have h_step :
          (gammaMat a b ^ (t + 1)).mulVec ![b, a] =
            (gammaMat a b ^ t).mulVec ((gammaMat a b).mulVec ![b, a]) := by
        rw [pow_succ, ← Matrix.mulVec_mulVec]
      rw [h_step]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        gammaMat_apply_zero_zero, gammaMat_apply_zero_one, gammaMat_apply_one_zero,
        gammaMat_apply_one_one, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp [ha_ne]
      ring
    rw [h_id]
    have h_lim := ((h_u.const_mul ((1 - b) * (a + b))).sub (h_v.const_mul b)).const_mul (1 / a ^ 2)
    simp only [mul_zero, sub_zero] at h_lim
    exact h_lim

private theorem tendsto_conj_gammaMat_pow_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    Tendsto (fun N : ℕ ↦ (gammaMat a b ^ N * M * (gammaMat a b ^ N)ᵀ) i j) atTop (nhds 0) := by
  have h00 := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 i 0
  have h01 := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 i 1
  have h10 := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 j 0
  have h11 := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 j 1
  have h_expand :
      (fun N : ℕ ↦ (gammaMat a b ^ N * M * (gammaMat a b ^ N)ᵀ) i j) =
        fun N : ℕ ↦
          (((gammaMat a b ^ N) i 0 * M 0 0 + (gammaMat a b ^ N) i 1 * M 1 0) *
              (gammaMat a b ^ N) j 0) +
            (((gammaMat a b ^ N) i 0 * M 0 1 + (gammaMat a b ^ N) i 1 * M 1 1) *
              (gammaMat a b ^ N) j 1) := by
    ext N
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue]
  rw [h_expand]
  have ht1 := ((h00.mul_const (M 0 0)).add (h01.mul_const (M 1 0))).mul h10
  have ht2 := ((h00.mul_const (M 0 1)).add (h01.mul_const (M 1 1))).mul h11
  simpa using ht1.add ht2

private theorem tendsto_conj_transpose_gammaMat_pow_zero {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (M : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    Tendsto (fun N : ℕ ↦ ((gammaMat a b ^ N)ᵀ * M * gammaMat a b ^ N) i j) atTop (nhds 0) := by
  have h0i := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 0 i
  have h1i := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 1 i
  have h0j := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 0 j
  have h1j := tendsto_gammaMat_pow_zero ha0 ha1 hb0 hb1 1 j
  have h_expand :
      (fun N : ℕ ↦ ((gammaMat a b ^ N)ᵀ * M * gammaMat a b ^ N) i j) =
        fun N : ℕ ↦
          (((gammaMat a b ^ N) 0 i * M 0 0 + (gammaMat a b ^ N) 1 i * M 1 0) *
              (gammaMat a b ^ N) 0 j) +
            (((gammaMat a b ^ N) 0 i * M 0 1 + (gammaMat a b ^ N) 1 i * M 1 1) *
              (gammaMat a b ^ N) 1 j) := by
    ext N
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue]
  rw [h_expand]
  have ht1 := ((h0i.mul_const (M 0 0)).add (h1i.mul_const (M 1 0))).mul h0j
  have ht2 := ((h0i.mul_const (M 0 1)).add (h1i.mul_const (M 1 1))).mul h1j
  simpa using ht1.add ht2

/-- Entrywise `HasSum` for the infinite series
$\sum_{t=0}^\infty \Gamma(a, b)^t \aleph(a, b) (\Gamma(a, b)^t)^\top$ when $0 < a < 1$ and
$0 < b < 1$. -/
theorem hasSum_gammaMat_pow_alephMat {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i j : Fin 2) :
    HasSum (fun t : ℕ ↦ (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j)
      (seriesLimitAleph a b i j) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hd_ne : 4 - (a + 2 * b) ≠ 0 := by linarith
  have h_tendsto :
      Tendsto
        (fun N : ℕ ↦
          ∑ t ∈ Finset.range N, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j)
        atTop (nhds (seriesLimitAleph a b i j)) := by
    have h_eq :
        (fun N : ℕ ↦
            ∑ t ∈ Finset.range N, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j) =
          fun N : ℕ ↦
            seriesLimitAleph a b i j -
              (gammaMat a b ^ N * seriesLimitAleph a b * (gammaMat a b ^ N)ᵀ) i j := by
      ext N
      have h_entry :
          ∑ t ∈ Finset.range N,
              (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j =
            (∑ t ∈ Finset.range N,
              (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ)) i j := by
        simp [Matrix.sum_apply]
      rw [h_entry, sum_range_gammaMat_pow_alephMat hb_ne hd_ne, Matrix.sub_apply]
    rw [h_eq]
    simpa using tendsto_const_nhds.sub
      (tendsto_conj_gammaMat_pow_zero ha0 ha1 hb0 hb1 (seriesLimitAleph a b) i j)
  have h_summable :
      Summable (fun t : ℕ ↦ (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j) := by
    have hsi := summable_gammaMat_pow_mulVec_ba_sq ha0 ha1 hb0 hb1 i
    have hsj := summable_gammaMat_pow_mulVec_ba_sq ha0 ha1 hb0 hb1 j
    refine Summable.of_norm_bounded ((hsi.add hsj).mul_left (1 / 2)) fun t ↦ ?_
    rw [gammaMat_pow_alephMat_apply, Real.norm_eq_abs]
    have h_amgm :
        2 * |((gammaMat a b ^ t).mulVec ![b, a] i) * ((gammaMat a b ^ t).mulVec ![b, a] j)| ≤
          ((gammaMat a b ^ t).mulVec ![b, a] i) ^ 2 +
            ((gammaMat a b ^ t).mulVec ![b, a] j) ^ 2 := by
      rw [abs_mul]
      have h_sq := sq_nonneg
        (|(gammaMat a b ^ t).mulVec ![b, a] i| - |(gammaMat a b ^ t).mulVec ![b, a] j|)
      nlinarith [sq_abs ((gammaMat a b ^ t).mulVec ![b, a] i),
        sq_abs ((gammaMat a b ^ t).mulVec ![b, a] j)]
    linarith
  have h_lim_eq :
      (∑' t : ℕ, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j) =
        seriesLimitAleph a b i j :=
    tendsto_nhds_unique h_summable.hasSum.tendsto_sum_nat h_tendsto
  exact h_lim_eq ▸ h_summable.hasSum

/-- Closed-form evaluation of
$\sum_{t=0}^\infty (\Gamma(a, b)^t \aleph(a, b) (\Gamma(a, b)^t)^\top)_{i, j}$ for $0 < a < 1$ and
$0 < b < 1$. -/
theorem tsum_gammaMat_pow_alephMat {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i j : Fin 2) :
    (∑' t : ℕ, (gammaMat a b ^ t * alephMat a b * (gammaMat a b ^ t)ᵀ) i j) =
      seriesLimitAleph a b i j :=
  (hasSum_gammaMat_pow_alephMat ha0 ha1 hb0 hb1 i j).tsum_eq

/-- Entrywise `HasSum` for the infinite series
$\sum_{t=0}^\infty ((\Gamma(a, b)^t)^\top \mathbf{1}_{2 \times 2} \Gamma(a, b)^t)_{i, j}$ when
$0 < a < 1$ and $0 < b < 1$. -/
theorem hasSum_gammaMat_pow_onesMat2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i j : Fin 2) :
    HasSum (fun t : ℕ ↦ ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) i j)
      (seriesLimitOnes a b i j) := by
  have ha_ne : a ≠ 0 := ne_of_gt ha0
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hd_ne : 4 - (a + 2 * b) ≠ 0 := by linarith
  have h_entry :
      ∀ (k l : Fin 2) (t : ℕ),
        ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) k l =
          ((gammaMat a b ^ t) 0 k + (gammaMat a b ^ t) 1 k) *
            ((gammaMat a b ^ t) 0 l + (gammaMat a b ^ t) 1 l) := by
    intro k l t
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue,
      onesMat2_apply]
    ring
  have h_tendsto :
      ∀ k l : Fin 2,
        Tendsto
          (fun N : ℕ ↦
            ∑ t ∈ Finset.range N, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) k l)
          atTop (nhds (seriesLimitOnes a b k l)) := by
    intro k l
    have h_eq :
        (fun N : ℕ ↦
            ∑ t ∈ Finset.range N, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) k l) =
          fun N : ℕ ↦
            seriesLimitOnes a b k l -
              ((gammaMat a b ^ N)ᵀ * seriesLimitOnes a b * gammaMat a b ^ N) k l := by
      ext N
      have h_sum_apply :
          ∑ t ∈ Finset.range N, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) k l =
            (∑ t ∈ Finset.range N, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t)) k l := by
        simp [Matrix.sum_apply]
      rw [h_sum_apply, sum_range_gammaMat_pow_onesMat2 ha_ne hb_ne hd_ne, Matrix.sub_apply]
    rw [h_eq]
    simpa using tendsto_const_nhds.sub
      (tendsto_conj_transpose_gammaMat_pow_zero ha0 ha1 hb0 hb1 (seriesLimitOnes a b) k l)
  have h_diag_summable :
      ∀ k : Fin 2,
        Summable (fun t : ℕ ↦ ((gammaMat a b ^ t) 0 k + (gammaMat a b ^ t) 1 k) ^ 2) := by
    intro k
    have h_hasSum_diag :
        HasSum (fun t : ℕ ↦ ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) k k)
          (seriesLimitOnes a b k k) := by
      refine (hasSum_iff_tendsto_nat_of_nonneg ?_ _).mpr (h_tendsto k k)
      intro t
      rw [h_entry]
      exact mul_self_nonneg _
    have h_eq :
        (fun t : ℕ ↦ ((gammaMat a b ^ t) 0 k + (gammaMat a b ^ t) 1 k) ^ 2) =
          fun t : ℕ ↦ ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) k k := by
      ext t
      rw [h_entry, sq]
    rw [h_eq]
    exact h_hasSum_diag.summable
  have h_summable :
      Summable (fun t : ℕ ↦ ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) i j) := by
    have hsi := h_diag_summable i
    have hsj := h_diag_summable j
    refine Summable.of_norm_bounded ((hsi.add hsj).mul_left (1 / 2)) fun t ↦ ?_
    rw [h_entry, Real.norm_eq_abs, abs_mul]
    have h_sq := sq_nonneg
      (|(gammaMat a b ^ t) 0 i + (gammaMat a b ^ t) 1 i| -
        |(gammaMat a b ^ t) 0 j + (gammaMat a b ^ t) 1 j|)
    nlinarith [sq_abs ((gammaMat a b ^ t) 0 i + (gammaMat a b ^ t) 1 i),
      sq_abs ((gammaMat a b ^ t) 0 j + (gammaMat a b ^ t) 1 j)]
  have h_lim_eq :
      (∑' t : ℕ, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) i j) =
        seriesLimitOnes a b i j :=
    tendsto_nhds_unique h_summable.hasSum.tendsto_sum_nat (h_tendsto i j)
  exact h_lim_eq ▸ h_summable.hasSum

/-- Closed-form evaluation of
$\sum_{t=0}^\infty ((\Gamma(a, b)^t)^\top \mathbf{1}_{2 \times 2} \Gamma(a, b)^t)_{i, j}$ for
$0 < a < 1$ and $0 < b < 1$. -/
theorem tsum_gammaMat_pow_onesMat2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (i j : Fin 2) :
    (∑' t : ℕ, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) i j) =
      seriesLimitOnes a b i j :=
  (hasSum_gammaMat_pow_onesMat2 ha0 ha1 hb0 hb1 i j).tsum_eq

/-- Closed-form evaluation of
$\begin{bmatrix} b & a \\ b & a \end{bmatrix}
\left(\sum_{t=0}^\infty (\Gamma(a, b)^t)^\top \mathbf{1}_{2 \times 2} \Gamma(a, b)^t\right)
\begin{bmatrix} b & b \\ a & a \end{bmatrix}$ for $0 < a < 1$ and $0 < b < 1$. -/
theorem stepWeightMat_mul_tsum_gammaMat_pow_onesMat2 {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) :
    stepWeightMat a b *
        Matrix.of (fun i j ↦ ∑' t : ℕ, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) i j) *
        (stepWeightMat a b)ᵀ =
      (2 * a / (b * (4 - (a + 2 * b))) + (a + 2 * b) / (4 - (a + 2 * b))) • onesMat2 := by
  have ha_ne : a ≠ 0 := ne_of_gt ha0
  have hb_ne : b ≠ 0 := ne_of_gt hb0
  have hd_ne : 4 - (a + 2 * b) ≠ 0 := by linarith
  have hd1 : 4 - a - b * 2 ≠ 0 := by intro h; apply hd_ne; linarith
  have hd2 : 4 - b * 2 - a ≠ 0 := by intro h; apply hd_ne; linarith
  have h_mat :
      Matrix.of (fun i j ↦ ∑' t : ℕ, ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) i j) =
        seriesLimitOnes a b := by
    ext i j
    exact tsum_gammaMat_pow_onesMat2 ha0 ha1 hb0 hb1 i j
  rw [h_mat]
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    · simp only [stepWeightMat, seriesLimitOnes, onesMat2, Matrix.mul_apply, Matrix.smul_apply,
        Matrix.transpose_apply, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, smul_eq_mul]
      field_simp [ha_ne, hb_ne, hd_ne, hd1, hd2]
      ring

/-- The scalar series term
$\nu(t) = \left\| \frac{(1 - r_+)^2 r_+^t - (1 - r_-)^2 r_-^t}{\Delta} \right\|^2$. -/
noncomputable def nuSeries (a b : ℝ) (t : ℕ) : ℝ :=
  ‖((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) /
      rDiff a b‖ ^ 2

theorem nuSeries_def (a b : ℝ) (t : ℕ) :
    nuSeries a b t =
      ‖((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) /
          rDiff a b‖ ^ 2 := rfl

private lemma nuQuot_eq_real {a b : ℝ} (hΔ : rDiff a b ≠ 0) (t : ℕ) :
    ((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) / rDiff a b =
      ((-((gammaMat a b ^ t).mulVec ![b, a] 0 +
          (gammaMat a b ^ t).mulVec ![b, a] 1) : ℝ) : ℂ) := by
  have h0 := congr_fun (rDiff_smul_gammaMat_pow_mulVec_ba a b t) 0
  have h1 := congr_fun (rDiff_smul_gammaMat_pow_mulVec_ba a b t) 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_ofReal_gammaMat_pow_mulVec_ba] at h0 h1
  have ha_eq : (a : ℂ) = (1 - rPlus a b) * (1 - rMinus a b) :=
    (one_sub_rPlus_mul_one_sub_rMinus a b).symm
  have h_sum :
      rDiff a b *
          ((((gammaMat a b ^ t).mulVec ![b, a] 0 +
              (gammaMat a b ^ t).mulVec ![b, a] 1 : ℝ)) : ℂ) =
        -((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) := by
    push_cast; rw [mul_add, h0, h1, ha_eq]; ring
  rw [div_eq_iff hΔ]
  calc (1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t
      = -(-((1 - rPlus a b) ^ 2 * rPlus a b ^ t -
          (1 - rMinus a b) ^ 2 * rMinus a b ^ t)) := by ring
    _ = -(rDiff a b * ((((gammaMat a b ^ t).mulVec ![b, a] 0 +
          (gammaMat a b ^ t).mulVec ![b, a] 1 : ℝ)) : ℂ)) := by rw [← h_sum]
    _ = ((-((gammaMat a b ^ t).mulVec ![b, a] 0 +
          (gammaMat a b ^ t).mulVec ![b, a] 1) : ℝ) : ℂ) * rDiff a b := by push_cast; ring

/-- Algebraic equivalence between $\nu(t)$ and the $(0, 0)$ entry of
$\begin{bmatrix} b & a \\ b & a \end{bmatrix} (\Gamma^t)^\top \mathbf{1}_{2 \times 2} \Gamma^t
\begin{bmatrix} b & b \\ a & a \end{bmatrix}$ when $\Delta \neq 0$. -/
theorem nuSeries_eq_stepWeightMat_onesMat2 {a b : ℝ} (hΔ : rDiff a b ≠ 0) (t : ℕ) :
    nuSeries a b t =
      (stepWeightMat a b * ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) *
        (stepWeightMat a b)ᵀ) 0 0 := by
  dsimp [nuSeries]
  rw [nuQuot_eq_real hΔ t, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [stepWeightMat, onesMat2, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `HasSum` for the series $\sum_{t=0}^\infty \nu(t)$ when $0 < a < 1$, $0 < b < 1$, and
$\Delta \neq 0$. -/
theorem hasSum_nuSeries {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hΔ : rDiff a b ≠ 0) :
    HasSum (nuSeries a b)
      (2 * a / (b * (4 - (a + 2 * b))) + (a + 2 * b) / (4 - (a + 2 * b))) := by
  have h_fn :
      nuSeries a b =
        fun t : ℕ ↦
          b ^ 2 * ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) 0 0 +
            b * a * ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) 0 1 +
            b * a * ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) 1 0 +
            a ^ 2 * ((gammaMat a b ^ t)ᵀ * onesMat2 * gammaMat a b ^ t) 1 1 := by
    ext t
    rw [nuSeries_eq_stepWeightMat_onesMat2 hΔ]
    simp only [stepWeightMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Fin.isValue, Matrix.of_apply]
    ring
  rw [h_fn]
  have h00 := (hasSum_gammaMat_pow_onesMat2 ha0 ha1 hb0 hb1 0 0).mul_left (b ^ 2)
  have h01 := (hasSum_gammaMat_pow_onesMat2 ha0 ha1 hb0 hb1 0 1).mul_left (b * a)
  have h10 := (hasSum_gammaMat_pow_onesMat2 ha0 ha1 hb0 hb1 1 0).mul_left (b * a)
  have h11 := (hasSum_gammaMat_pow_onesMat2 ha0 ha1 hb0 hb1 1 1).mul_left (a ^ 2)
  have h_comb := ((h00.add h01).add h10).add h11
  have h_lim :
      b ^ 2 * seriesLimitOnes a b 0 0 + b * a * seriesLimitOnes a b 0 1 +
          b * a * seriesLimitOnes a b 1 0 + a ^ 2 * seriesLimitOnes a b 1 1 =
        2 * a / (b * (4 - (a + 2 * b))) + (a + 2 * b) / (4 - (a + 2 * b)) := by
    have ha_ne : a ≠ 0 := ne_of_gt ha0
    have hb_ne : b ≠ 0 := ne_of_gt hb0
    have hd_ne : 4 - (a + 2 * b) ≠ 0 := by linarith
    have hd1 : 4 - a - b * 2 ≠ 0 := by intro h; apply hd_ne; linarith
    have hd2 : 4 - b * 2 - a ≠ 0 := by intro h; apply hd_ne; linarith
    simp only [seriesLimitOnes, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.isValue]
    field_simp [ha_ne, hb_ne, hd_ne, hd1, hd2]
    ring
  exact h_lim ▸ h_comb

/-- Closed-form evaluation of $\sum_{t=0}^\infty \nu(t)$ for $0 < a < 1$, $0 < b < 1$, and
$\Delta \neq 0$. -/
theorem tsum_nuSeries {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hΔ : rDiff a b ≠ 0) :
    (∑' t : ℕ, nuSeries a b t) =
      2 * a / (b * (4 - (a + 2 * b))) + (a + 2 * b) / (4 - (a + 2 * b)) :=
  (hasSum_nuSeries ha0 ha1 hb0 hb1 hΔ).tsum_eq

/-- `HasSum` for the literal complex-squared series of Lemma 39. -/
theorem hasSum_nuSeries_complex {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hΔ : rDiff a b ≠ 0) :
    HasSum
      (fun t : ℕ ↦
        (((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) /
            rDiff a b) ^ 2)
      ((2 * a / (b * (4 - (a + 2 * b))) + (a + 2 * b) / (4 - (a + 2 * b)) : ℝ) : ℂ) := by
  have h_eq : (fun t : ℕ ↦
      (((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) /
          rDiff a b) ^ 2) = fun t : ℕ ↦ ((nuSeries a b t : ℝ) : ℂ) := by
    ext t
    rw [nuQuot_eq_real hΔ t, nuSeries_def, nuQuot_eq_real hΔ t, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
    push_cast; rfl
  rw [h_eq]
  exact Complex.ofRealCLM.hasSum (hasSum_nuSeries ha0 ha1 hb0 hb1 hΔ)

/-- Closed-form evaluation of the literal complex-squared series in Lemma 39. -/
theorem tsum_nuSeries_complex {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hΔ : rDiff a b ≠ 0) :
    (∑' t : ℕ,
      (((1 - rPlus a b) ^ 2 * rPlus a b ^ t - (1 - rMinus a b) ^ 2 * rMinus a b ^ t) /
          rDiff a b) ^ 2) =
      (2 * a / (b * (4 - (a + 2 * b))) + (a + 2 * b) / (4 - (a + 2 * b)) : ℂ) := by
  simpa using (hasSum_nuSeries_complex ha0 ha1 hb0 hb1 hΔ).tsum_eq

/-! ### Deterministic One-Dimensional Nesterov Potential Bound -/

private def uSeq (a b : ℝ) (t : ℕ) : ℝ :=
  (gammaMat a b ^ t).mulVec ![0, 1] 0 + (gammaMat a b ^ t).mulVec ![0, 1] 1

private def dSeq (a b : ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => (1 - b) * dSeq a b t - a * uSeq a b t

private theorem vSeq_add_one_sub_b_mul_dSeq (a b : ℝ) (t : ℕ) :
    (gammaMat a b ^ t).mulVec ![0, 1] 0 + (1 - b) * dSeq a b t =
      (1 - b) * uSeq a b t := by
  induction t with
  | zero =>
    dsimp [uSeq, dSeq]; simp
  | succ t ih =>
    have h_step :
        (gammaMat a b ^ (t + 1)).mulVec ![0, 1] =
          (gammaMat a b).mulVec ((gammaMat a b ^ t).mulVec ![0, 1]) := by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
    have hv_succ : (gammaMat a b ^ (t + 1)).mulVec ![0, 1] 0 = (1 - b) * uSeq a b t := by
      rw [h_step]
      dsimp [uSeq]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        gammaMat_apply_zero_zero, gammaMat_apply_zero_one]
      ring
    have hw_succ :
        (gammaMat a b ^ (t + 1)).mulVec ![0, 1] 1 =
          -a * (gammaMat a b ^ t).mulVec ![0, 1] 0 +
            (1 - a) * (gammaMat a b ^ t).mulVec ![0, 1] 1 := by
      rw [h_step]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hu_succ : uSeq a b (t + 1) = uSeq a b t + dSeq a b (t + 1) := by
      dsimp [uSeq, dSeq]
      rw [hv_succ, hw_succ]
      dsimp [uSeq] at ih ⊢
      linear_combination -ih
    rw [hv_succ, hu_succ]
    ring

private theorem uSeq_succ (a b : ℝ) (t : ℕ) :
    uSeq a b (t + 1) = uSeq a b t + dSeq a b (t + 1) := by
  have h_step :
      (gammaMat a b ^ (t + 1)).mulVec ![0, 1] =
        (gammaMat a b).mulVec ((gammaMat a b ^ t).mulVec ![0, 1]) := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
  have hv_succ : (gammaMat a b ^ (t + 1)).mulVec ![0, 1] 0 = (1 - b) * uSeq a b t := by
    rw [h_step]
    dsimp [uSeq]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      gammaMat_apply_zero_zero, gammaMat_apply_zero_one]
    ring
  have hw_succ :
      (gammaMat a b ^ (t + 1)).mulVec ![0, 1] 1 =
        -a * (gammaMat a b ^ t).mulVec ![0, 1] 0 +
          (1 - a) * (gammaMat a b ^ t).mulVec ![0, 1] 1 := by
    rw [h_step]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have ih := vSeq_add_one_sub_b_mul_dSeq a b t
  dsimp [uSeq, dSeq] at ih ⊢
  rw [hv_succ, hw_succ]
  dsimp [uSeq]
  linear_combination -ih

private theorem uSeq_eq_sum_dSeq (a b : ℝ) (t : ℕ) :
    uSeq a b t = ∑ k ∈ Finset.range (t + 1), dSeq a b k := by
  induction t with
  | zero =>
    rw [Finset.sum_range_one]
    dsimp [uSeq, dSeq]
    simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih, uSeq_succ]

private def lyapE (a b : ℝ) (t : ℕ) : ℝ :=
  a * (uSeq a b t) ^ 2 + (1 - a) * (dSeq a b t) ^ 2

private theorem lyapE_sub_succ (a b : ℝ) (t : ℕ) :
    lyapE a b t - lyapE a b (t + 1) =
      a ^ 2 * (uSeq a b t) ^ 2 + (1 - a - (1 - b) ^ 2) * (dSeq a b t) ^ 2 := by
  dsimp [lyapE]; rw [uSeq_succ]; dsimp [dSeq]; ring

private theorem lyapE_le_one {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1) (t : ℕ) :
    lyapE a b t ≤ 1 := by
  induction t with
  | zero =>
    have h0 : lyapE a b 0 = 1 := by dsimp [lyapE, uSeq, dSeq]; simp
    linarith
  | succ t ih =>
    have h_diff := lyapE_sub_succ a b t
    have h_coeff : 0 ≤ 1 - a - (1 - b) ^ 2 := by nlinarith
    have h_nonneg :
        0 ≤ a ^ 2 * (uSeq a b t) ^ 2 + (1 - a - (1 - b) ^ 2) * (dSeq a b t) ^ 2 :=
      add_nonneg (mul_nonneg (sq_nonneg a) (sq_nonneg _))
        (mul_nonneg h_coeff (sq_nonneg _))
    linarith

private theorem sum_dSeq_sq_mul_le_lyapE_zero {a b : ℝ} (ha : 0 < a) (hab : a < b / 8)
    (hb1 : b ≤ 1) (t : ℕ) :
    (b / 2) * (∑ k ∈ Finset.range (t + 1), (dSeq a b k) ^ 2) ≤ 1 := by
  have h_telesc :
      ∀ n : ℕ, (b / 2) * (∑ k ∈ Finset.range n, (dSeq a b k) ^ 2) + lyapE a b n ≤ 1 := by
    intro n
    induction n with
    | zero =>
      have h0 : lyapE a b 0 = 1 := by dsimp [lyapE, uSeq, dSeq]; simp
      simp [h0]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have h_diff := lyapE_sub_succ a b n
      have h_coeff : b / 2 ≤ 1 - a - (1 - b) ^ 2 := by nlinarith
      have h_step : (b / 2) * (dSeq a b n) ^ 2 ≤ lyapE a b n - lyapE a b (n + 1) := by
        rw [h_diff]
        have h1 : (b / 2) * (dSeq a b n) ^ 2 ≤ (1 - a - (1 - b) ^ 2) * (dSeq a b n) ^ 2 :=
          mul_le_mul_of_nonneg_right h_coeff (sq_nonneg _)
        have h2 : 0 ≤ a ^ 2 * (uSeq a b n) ^ 2 := mul_nonneg (sq_nonneg a) (sq_nonneg _)
        linarith
      linarith
  have h_n := h_telesc t
  rw [Finset.sum_range_succ, mul_add]
  have h_last : (b / 2) * (dSeq a b t) ^ 2 ≤ lyapE a b t := by
    dsimp [lyapE]
    have h_coeff : b / 2 ≤ 1 - a := by linarith
    have h1 : (b / 2) * (dSeq a b t) ^ 2 ≤ (1 - a) * (dSeq a b t) ^ 2 :=
      mul_le_mul_of_nonneg_right h_coeff (sq_nonneg _)
    have h2 : 0 ≤ a * (uSeq a b t) ^ 2 := mul_nonneg (le_of_lt ha) (sq_nonneg _)
    linarith
  linarith

/-- Deterministic one-dimensional Nesterov potential bound: for $0 < a \le b \le 1$ and
$t \in \mathbb{N}$, with $(v_t, w_t) = \Gamma(a, b)^t \begin{bmatrix} 0 \\ 1 \end{bmatrix}$,
$(v_t + w_t)^2 \le \min\left(\frac{1}{a}, \frac{8(t + 1)}{b}\right)$. -/
theorem sq_add_gammaMat_pow_mulVec_le_min {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ 1)
    (t : ℕ) :
    ((gammaMat a b ^ t).mulVec ![0, 1] 0 + (gammaMat a b ^ t).mulVec ![0, 1] 1) ^ 2 ≤
      min (1 / a) (8 * (t + 1 : ℝ) / b) := by
  change (uSeq a b t) ^ 2 ≤ min (1 / a) (8 * (t + 1 : ℝ) / b)
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have h_le_inv_a : (uSeq a b t) ^ 2 ≤ 1 / a := by
    have hE := lyapE_le_one ha hab hb1 t
    dsimp [lyapE] at hE
    have hd_nonneg : 0 ≤ (1 - a) * (dSeq a b t) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hau : a * (uSeq a b t) ^ 2 ≤ 1 := by linarith
    rw [le_div_iff₀' ha]
    exact hau
  refine le_min h_le_inv_a ?_
  by_cases h_case : b / 8 ≤ a
  · have h_inv_le : 1 / a ≤ 8 / b := by
      rw [div_le_div_iff₀ ha hb0]; linarith
    have ht_nonneg : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    have h_eight_le : 8 / b ≤ 8 * ((t : ℝ) + 1) / b := by
      apply div_le_div_of_nonneg_right _ (le_of_lt hb0)
      linarith
    exact h_le_inv_a.trans (h_inv_le.trans h_eight_le)
  · push Not at h_case
    have h_cs :
        (uSeq a b t) ^ 2 ≤
          ((t : ℝ) + 1) * (∑ k ∈ Finset.range (t + 1), (dSeq a b k) ^ 2) := by
      rw [uSeq_eq_sum_dSeq]
      have h_mul :=
        Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (t + 1)) (fun _ ↦ (1 : ℝ)) (dSeq a b)
      simpa using h_mul
    have h_sum_d := sum_dSeq_sq_mul_le_lyapE_zero ha h_case hb1 t
    have h_sum_le : ∑ k ∈ Finset.range (t + 1), (dSeq a b k) ^ 2 ≤ 2 / b := by
      rw [le_div_iff₀' hb0]; linarith
    have ht_nonneg : 0 ≤ (t : ℝ) + 1 := by positivity
    calc
      (uSeq a b t) ^ 2
        ≤ ((t : ℝ) + 1) * (∑ k ∈ Finset.range (t + 1), (dSeq a b k) ^ 2) := h_cs
      _ ≤ ((t : ℝ) + 1) * (2 / b) := mul_le_mul_of_nonneg_left h_sum_le ht_nonneg
      _ ≤ 8 * ((t : ℝ) + 1) / b := by
        rw [mul_div_assoc', le_div_iff₀ hb0, div_mul_cancel₀ _ (ne_of_gt hb0)]
        linarith

end Papers.arxiv_2203_01744
