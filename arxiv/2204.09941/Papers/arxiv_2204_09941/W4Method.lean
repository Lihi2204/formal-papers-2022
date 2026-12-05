module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotada Okawa, Kotaro Fujisawa, Yu
   Yamamoto, Nobutoshi Yasutake, Misa Ogata, Shoichi Yamada, "Singularity-Avoiding
   Multi-Dimensional Root-Finder", arXiv:2204.09941v1, https://arxiv.org/abs/2204.09941. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Filter.Defs
public import Mathlib.Topology.Defs.Filter

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Topology.Instances.Matrix

/-!
# The Generic W4 Iteration Map, Linearization, Characteristic Polynomial, and Spectral Decay

Formalizes Section 2.3 (`\label{ssec:W4}`) of Okawa et al., *Singularity-Avoiding
Multi-Dimensional Root-Finder* (`arXiv:2204.09941v1`, compiled source `draft_W4SV_v5.tex`):

- **Generic W4 iteration map**: `w4Step` and `w4Iter` on `EuclideanSpace ℝ (Fin N)` together with
  projection and iteration API lemmas.
- **Linearization around a root**: the block linearization matrix `w4LinearMatrix`, the block
  sign-flip involution `signFlipBlockMatrix`, Fréchet differentiability `fderiv_w4Step_eq` at a
  root `(x*, 0)`, and characteristic-polynomial invariance under `signFlipBlockMatrix` conjugation.
- **Reduced characteristic determinant**: `det_w4LinearMatrix_sub_smul_one`, reducing the
  $2N \times 2N$ determinant $\det(W - d I)$ to the $N \times N$ determinant
  $\det((1 - d)(1 - 2\Delta\tau - d) I + \Delta\tau^2 Y J X)$ for every `d : ℝ` (including the
  degenerate value $d = 1 - 2\Delta\tau$).
- **Convergence, counterexample, and repaired error bounds**: an explicit `N = 2` counterexample
  (`lem3_counterexample`) to the Euclidean-norm single-step decrease claim, together with repaired
  contraction theorems for orthogonally diagonalizable matrices
  (`norm_mulVec_lt_of_orthogonal_diag`), eigenvector-norm contraction for diagonalizable matrices
  (`norm_diag_mulVec_lt_of_eigbasis`), and asymptotic exponential decay for all matrices whose
  complex eigenvalues satisfy `‖z‖ < 1` via Gelfand's formula
  (`tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one`).

## Main declarations

- `Papers.«arxiv-2204.09941».w4Step`, `Papers.«arxiv-2204.09941».w4Iter`,
  `Papers.«arxiv-2204.09941».w4Step_def`, `Papers.«arxiv-2204.09941».w4Step_fst`,
  `Papers.«arxiv-2204.09941».w4Step_snd`, `Papers.«arxiv-2204.09941».w4Iter_def`,
  `Papers.«arxiv-2204.09941».w4Iter_zero`, `Papers.«arxiv-2204.09941».w4Iter_succ`.
- `Papers.«arxiv-2204.09941».w4LinearMatrix`, `Papers.«arxiv-2204.09941».signFlipBlockMatrix`,
  `Papers.«arxiv-2204.09941».blockMatrixToProdCLM`, `Papers.«arxiv-2204.09941».fderiv_w4Step_eq`,
  `Papers.«arxiv-2204.09941».hasFDerivAt_w4Step_error_flipped`,
  `Papers.«arxiv-2204.09941».eq13_sign_discrepancy_counterexample`,
  `Papers.«arxiv-2204.09941».charpoly_signFlip_w4LinearMatrix`.
- `Papers.«arxiv-2204.09941».det_w4LinearMatrix_sub_smul_one`,
  `Papers.«arxiv-2204.09941».eval_charpoly_w4LinearMatrix`.
- `Papers.«arxiv-2204.09941».lem3_counterexample`,
  `Papers.«arxiv-2204.09941».norm_mulVec_lt_of_orthogonal_diag`,
  `Papers.«arxiv-2204.09941».norm_diag_mulVec_lt_of_eigbasis`,
  `Papers.«arxiv-2204.09941».charpoly_toEuclideanLin`,
  `Papers.«arxiv-2204.09941».exists_norm_pow_mulVec_le_of_eigenvalues_norm_lt_one`,
  `Papers.«arxiv-2204.09941».tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one`.

## Source correspondence

- `draft_W4SV_v5.tex`, Section 2.3 (`\label{ssec:W4}`):
  - Eqs. (12a)–(12b) (`\label{eq:W4map}`, `\label{eq:W4map_x}`, `\label{eq:W4map_p}`): `w4Step`,
    `w4Iter`, `w4Step_def`, `w4Step_fst`, `w4Step_snd`, `w4Iter_def`, `w4Iter_zero`, `w4Iter_succ`.
  - Eqs. (13)–(14) (`\label{eq:W4map_linear}`, `\label{eq:W4_matrix}`): `w4LinearMatrix`,
    `w4LinearMatrix_def`, `signFlipBlockMatrix`, `blockMatrixToProdCLM`, `fderiv_w4Step_eq`,
    `hasFDerivAt_w4Step_error_flipped`, `eq13_sign_discrepancy_counterexample`,
    `charpoly_signFlip_w4LinearMatrix`.
  - Reduced characteristic determinant (`\label{eq:eigenW4map0}`, lines 425–432):
    `det_w4LinearMatrix_sub_smul_one`, `eval_charpoly_w4LinearMatrix`.
  - Lemma 3 (`\label{lem:error}`, lines 392–424): `lem3_counterexample` (disproof of the unguarded
    Euclidean norm decrease statement), `norm_mulVec_lt_of_orthogonal_diag`,
    `norm_diag_mulVec_lt_of_eigbasis`,
    `exists_norm_pow_mulVec_le_of_eigenvalues_norm_lt_one`,
    `tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one`.

## Formalization notes

- `draft_W4SV_v5.tex`, Section 2.3, Eq. (13) (`\label{eq:W4map_linear}`, lines 363–373): defining
  the error vector by `(e_x, e_p) = (x* - x, -p)` yields
  `e_x^(n+1) = e_x^(n) + Δτ X e_p^(n)` and
  `e_p^(n+1) = -Δτ Y J e_x^(n) + (1 - 2 Δτ) e_p^(n)` (opposite signs on
  the off-diagonal blocks `±Δτ X` and `∓Δτ Y J` relative to the displayed matrix
  `W` in `\label{eq:W4_matrix}`), whereas `W` corresponds to error coordinates `(x* - x, p)`.
  `eq13_sign_discrepancy_counterexample` gives an explicit `N = 2` witness (`F = id`, `X = Y = 1`,
  `Δτ = 1 / 2`) where the Fréchet derivative at `0` of
  `e ↦ (0, 0) - w4Step id 1 1 (1 / 2) ((0, 0) - e)` is
  `signFlipBlockMatrix 2 * w4LinearMatrix 1 1 1 (1 / 2) * signFlipBlockMatrix 2` rather than
  `w4LinearMatrix 1 1 1 (1 / 2)`. Conjugation by `signFlipBlockMatrix N` preserves the
  characteristic polynomial (`charpoly_signFlip_w4LinearMatrix`), so all subsequent spectral and
  eigenvalue statements are unaffected.
- `draft_W4SV_v5.tex`, Section 2.3, Lemma 3 (`\label{lem:error}`, lines 392–424): the statement
  claims that if the `2N × 2N` matrix `W` (`\label{eq:W4_matrix}`) has a complete set of real
  eigenvectors with
  all eigenvalues satisfying `|d_i| < 1`, then the Euclidean norm of the error vector strictly
  decreases in every step. Its proof uses `Qᵀ = Q⁻¹` on the eigenvector matrix `Q`, which holds
  when `Q` is orthogonal (e.g., when `W` is symmetric), whereas the W4 matrix `W` is generically
  non-symmetric. `lem3_counterexample` exhibits an explicit `N = 2` W4 matrix with `Δτ = 1 / 2`,
  `X = 1`, `Y = (3 / 4) • 1`, and `J = 1` that is diagonalizable over `ℝ` with eigenvalues
  `3 / 4` and `1 / 4` (both `< 1` in absolute value), together with a nonzero error vector `e₀`
  satisfying `‖e₀‖^2 = 2 < 153 / 64 = ‖W e₀‖^2`. Repaired formulations hold under orthogonality of
  `Q` (`norm_mulVec_lt_of_orthogonal_diag`), in the `Q`-transformed norm
  (`norm_diag_mulVec_lt_of_eigbasis`), and asymptotically as `‖W^n e‖ → 0` for all matrices with
  complex eigenvalues strictly inside the unit disk
  (`tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one`).
-/

public section

namespace Papers.arxiv_2204_09941

open Filter
open scoped Matrix Topology

/-! ### 1. Generic W4 Iteration Map -/

section W4Map

/-- Single step of the generic W4 iteration map with preconditioners `X`, `Y` and step size
`Δτ`. -/
@[expose] noncomputable def w4Step {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
  (z.1 + Δτ • (Matrix.toEuclideanLin X) z.2,
    (1 - 2 * Δτ) • z.2 - Δτ • (Matrix.toEuclideanLin Y) (F z.1))

/-- The `n`-fold iterate of `w4Step` starting from initial state `z₀`. -/
@[expose] noncomputable def w4Iter {N : ℕ}
    (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) :=
  Nat.iterate (w4Step F X Y Δτ) n z₀

/-- Definitional unfolding of `w4Step`. -/
theorem w4Step_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    w4Step F X Y Δτ z =
      (z.1 + Δτ • (Matrix.toEuclideanLin X) z.2,
        (1 - 2 * Δτ) • z.2 - Δτ • (Matrix.toEuclideanLin Y) (F z.1)) := rfl

/-- First component of a single W4 step. -/
@[simp, grind =]
theorem w4Step_fst {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    (w4Step F X Y Δτ z).1 = z.1 + Δτ • (Matrix.toEuclideanLin X) z.2 := rfl

/-- Second component of a single W4 step. -/
@[simp, grind =]
theorem w4Step_snd {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    (w4Step F X Y Δτ z).2 = (1 - 2 * Δτ) • z.2 - Δτ • (Matrix.toEuclideanLin Y) (F z.1) := rfl

/-- Definitional unfolding of `w4Iter`. -/
theorem w4Iter_def {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    w4Iter F X Y Δτ z₀ n = Nat.iterate (w4Step F X Y Δτ) n z₀ := rfl

/-- Zero-step W4 iterate is the initial state `z₀`. -/
@[simp, grind =]
theorem w4Iter_zero {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    w4Iter F X Y Δτ z₀ 0 = z₀ := rfl

/-- Successor-step recurrence for `w4Iter`. -/
@[simp, grind =]
theorem w4Iter_succ {N : ℕ} (F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (X Y : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    w4Iter F X Y Δτ z₀ (n + 1) = w4Step F X Y Δτ (w4Iter F X Y Δτ z₀ n) :=
  Function.iterate_succ_apply' (w4Step F X Y Δτ) n z₀

end W4Map

/-! ### 2. Linearization Matrix and Fréchet Derivative -/

section Linearization

/-- Block linearization matrix of the generic W4 method with preconditioners `X`, `Y`,
Jacobian `J`, and step size `Δτ`. -/
@[expose] def w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks 1 (-Δτ • X) ((Δτ • Y) * J) ((1 - 2 * Δτ) • 1)

/-- Definitional unfolding of `w4LinearMatrix`. -/
theorem w4LinearMatrix_def {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    w4LinearMatrix X Y J Δτ =
      Matrix.fromBlocks 1 (-Δτ • X) ((Δτ • Y) * J) ((1 - 2 * Δτ) • 1) :=
  rfl

/-- Top-left block of `w4LinearMatrix`. -/
theorem toBlocks₁₁_w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    (w4LinearMatrix X Y J Δτ).toBlocks₁₁ = 1 :=
  rfl

/-- Top-right block of `w4LinearMatrix`. -/
theorem toBlocks₁₂_w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    (w4LinearMatrix X Y J Δτ).toBlocks₁₂ = -Δτ • X :=
  rfl

/-- Bottom-left block of `w4LinearMatrix`. -/
theorem toBlocks₂₁_w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    (w4LinearMatrix X Y J Δτ).toBlocks₂₁ = (Δτ • Y) * J :=
  rfl

/-- Bottom-right block of `w4LinearMatrix`. -/
theorem toBlocks₂₂_w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    (w4LinearMatrix X Y J Δτ).toBlocks₂₂ = (1 - 2 * Δτ) • 1 :=
  rfl

/-- Top-left entry of `w4LinearMatrix`. -/
@[simp, grind =]
theorem w4LinearMatrix_inl_inl {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (i j : Fin N) :
    w4LinearMatrix X Y J Δτ (Sum.inl i) (Sum.inl j) =
      (1 : Matrix (Fin N) (Fin N) ℝ) i j :=
  rfl

/-- Top-right entry of `w4LinearMatrix`. -/
@[simp, grind =]
theorem w4LinearMatrix_inl_inr {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (i j : Fin N) :
    w4LinearMatrix X Y J Δτ (Sum.inl i) (Sum.inr j) = (-Δτ • X) i j :=
  rfl

/-- Bottom-left entry of `w4LinearMatrix`. -/
@[simp, grind =]
theorem w4LinearMatrix_inr_inl {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (i j : Fin N) :
    w4LinearMatrix X Y J Δτ (Sum.inr i) (Sum.inl j) = ((Δτ • Y) * J) i j :=
  rfl

/-- Bottom-right entry of `w4LinearMatrix`. -/
@[simp, grind =]
theorem w4LinearMatrix_inr_inr {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ)
    (i j : Fin N) :
    w4LinearMatrix X Y J Δτ (Sum.inr i) (Sum.inr j) =
      ((1 - 2 * Δτ) • (1 : Matrix (Fin N) (Fin N) ℝ)) i j :=
  rfl

/-- Block sign-flip matrix `diag(I, -I)` on `Fin N ⊕ Fin N`. -/
@[expose] def signFlipBlockMatrix (N : ℕ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 0 0 (-1)

/-- Definitional unfolding of `signFlipBlockMatrix`. -/
theorem signFlipBlockMatrix_def (N : ℕ) :
    signFlipBlockMatrix N = Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) 0 0 (-1) :=
  rfl

/-- `signFlipBlockMatrix N` is an involution. -/
@[simp]
theorem signFlipBlockMatrix_mul_self (N : ℕ) :
    signFlipBlockMatrix N * signFlipBlockMatrix N = 1 := by
  rw [signFlipBlockMatrix_def, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

/-- `signFlipBlockMatrix N` is invertible in `Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ`. -/
theorem isUnit_signFlipBlockMatrix (N : ℕ) : IsUnit (signFlipBlockMatrix N) :=
  ⟨⟨signFlipBlockMatrix N, signFlipBlockMatrix N, signFlipBlockMatrix_mul_self N,
    signFlipBlockMatrix_mul_self N⟩, rfl⟩

/-- Conjugating `w4LinearMatrix` by `signFlipBlockMatrix` flips the signs of the off-diagonal
blocks, yielding the Jacobian matrix of `w4Step`. -/
theorem signFlipBlockMatrix_mul_w4LinearMatrix_mul_signFlipBlockMatrix {N : ℕ}
    (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ * signFlipBlockMatrix N =
      Matrix.fromBlocks 1 (Δτ • X) (-(Δτ • Y) * J) ((1 - 2 * Δτ) • 1) := by
  rw [signFlipBlockMatrix_def, w4LinearMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Conjugating `w4LinearMatrix` by `signFlipBlockMatrix` preserves its characteristic
polynomial. -/
theorem charpoly_signFlip_w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) :
    (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ * signFlipBlockMatrix N).charpoly =
      (w4LinearMatrix X Y J Δτ).charpoly := by
  let C : ℝ →+* Polynomial ℝ := Polynomial.C
  let S : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (Polynomial ℝ) :=
    (signFlipBlockMatrix N).map C
  have hSS : S * S = 1 := by
    rw [← Matrix.map_mul, signFlipBlockMatrix_mul_self]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j <;> simp [hij, C, Matrix.one_apply]
  have hS_det_sq : S.det * S.det = 1 := by
    rw [← Matrix.det_mul, hSS, Matrix.det_one]
  have hSX : S * Matrix.scalar (Fin N ⊕ Fin N) (Polynomial.X : Polynomial ℝ) * S =
      Matrix.scalar (Fin N ⊕ Fin N) (Polynomial.X : Polynomial ℝ) := by
    have hdiag : Matrix.scalar (Fin N ⊕ Fin N) (Polynomial.X : Polynomial ℝ) =
        (Polynomial.X : Polynomial ℝ) •
          (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) (Polynomial ℝ)) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j <;> simp [Matrix.scalar, hij]
    rw [hdiag, Matrix.mul_smul S (Polynomial.X : Polynomial ℝ) 1, Matrix.smul_mul,
      Matrix.mul_one, hSS]
  have hmat : Matrix.scalar (Fin N ⊕ Fin N) Polynomial.X -
      (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ * signFlipBlockMatrix N).map C =
      S * (Matrix.scalar (Fin N ⊕ Fin N) Polynomial.X -
        (w4LinearMatrix X Y J Δτ).map C) * S := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hSX, Matrix.map_mul, Matrix.map_mul]
  change (Matrix.scalar (Fin N ⊕ Fin N) Polynomial.X -
    (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ * signFlipBlockMatrix N).map C).det =
    (Matrix.scalar (Fin N ⊕ Fin N) Polynomial.X - (w4LinearMatrix X Y J Δτ).map C).det
  rw [hmat, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hS_det_sq, one_mul]

/-- Continuous linear map on `EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)` represented
in block coordinates by `M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ`. -/
@[expose] noncomputable def blockMatrixToProdCLM {N : ℕ}
    (M : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) →L[ℝ]
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin N) (κ := Fin N)).toContinuousLinearMap.comp
    ((Matrix.toEuclideanLin M).toContinuousLinearMap.comp
      (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin N) (κ := Fin N)).symm.toContinuousLinearMap)

private lemma toEuclideanLin_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    (Matrix.toEuclideanLin (A * B)) v =
      (Matrix.toEuclideanLin A) ((Matrix.toEuclideanLin B) v) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma blockMatrixToProdCLM_mul {N : ℕ}
    (A B : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) :
    blockMatrixToProdCLM (A * B) =
      (blockMatrixToProdCLM A).comp (blockMatrixToProdCLM B) := by
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [blockMatrixToProdCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, toEuclideanLin_mul, LinearMap.coe_toContinuousLinearMap',
    ContinuousLinearEquiv.symm_apply_apply]

/-- Evaluation of `blockMatrixToProdCLM` on a `2 × 2` block matrix. -/
@[simp, grind =]
theorem blockMatrixToProdCLM_fromBlocks {N : ℕ}
    (A B C D : Matrix (Fin N) (Fin N) ℝ)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)) :
    blockMatrixToProdCLM (Matrix.fromBlocks A B C D) z =
      ((Matrix.toEuclideanLin A) z.1 + (Matrix.toEuclideanLin B) z.2,
        (Matrix.toEuclideanLin C) z.1 + (Matrix.toEuclideanLin D) z.2) := by
  have hsum : ∀ (f : Fin N ⊕ Fin N → ℝ),
      (∑ k : Fin N ⊕ Fin N, f k) = (∑ j : Fin N, f (Sum.inl j)) + ∑ j : Fin N, f (Sum.inr j) :=
    fun f ↦ Fintype.sum_sum_type f
  ext i
  · change ((Matrix.toEuclideanLin (Matrix.fromBlocks A B C D))
      (EuclideanSpace.sumEquivProd.symm z)) (Sum.inl i) = _
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, hsum, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      PiLp.add_apply]
    rfl
  · change ((Matrix.toEuclideanLin (Matrix.fromBlocks A B C D))
      (EuclideanSpace.sumEquivProd.symm z)) (Sum.inr i) = _
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      WithLp.ofLp_toLp, hsum, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      PiLp.add_apply]
    rfl

private lemma hasFDerivAt_w4Step_aux {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) {xStar : EuclideanSpace ℝ (Fin N)}
    (hF : HasFDerivAt F (Matrix.toEuclideanLin J).toContinuousLinearMap xStar) :
    HasFDerivAt (w4Step F X Y Δτ)
      (blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N)) (xStar, 0) := by
  let E := EuclideanSpace ℝ (Fin N)
  let L₁ : E × E →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E E +
      Δτ • (Matrix.toEuclideanLin X).toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ E E)
  let L₂ : E × E →L[ℝ] E :=
    (1 - 2 * Δτ) • ContinuousLinearMap.snd ℝ E E -
      (Δτ • (Matrix.toEuclideanLin Y).toContinuousLinearMap).comp
        ((Matrix.toEuclideanLin J).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E E))
  have h1 : HasFDerivAt (fun z : E × E ↦ z.1 + Δτ • (Matrix.toEuclideanLin X) z.2) L₁
      (xStar, 0) :=
    L₁.hasFDerivAt
  have hF_comp : HasFDerivAt (fun z : E × E ↦ F z.1)
      ((Matrix.toEuclideanLin J).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E E))
      (xStar, 0) :=
    hF.comp (xStar, (0 : E)) (hasFDerivAt_fst (𝕜 := ℝ) (E := E) (F := E))
  have hY_comp : HasFDerivAt (fun z : E × E ↦ Δτ • (Matrix.toEuclideanLin Y) (F z.1))
      ((Δτ • (Matrix.toEuclideanLin Y).toContinuousLinearMap).comp
        ((Matrix.toEuclideanLin J).toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ E E)))
      (xStar, 0) :=
    (Δτ • (Matrix.toEuclideanLin Y).toContinuousLinearMap).hasFDerivAt.comp (xStar, 0) hF_comp
  have h2 : HasFDerivAt
      (fun z : E × E ↦ (1 - 2 * Δτ) • z.2 - Δτ • (Matrix.toEuclideanLin Y) (F z.1)) L₂
      (xStar, 0) :=
    ((1 - 2 * Δτ) • ContinuousLinearMap.snd ℝ E E).hasFDerivAt.sub hY_comp
  have hpair : HasFDerivAt (w4Step F X Y Δτ) (L₁.prod L₂) (xStar, 0) :=
    h1.prodMk h2
  have hL_eq : L₁.prod L₂ =
      blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N) := by
    rw [signFlipBlockMatrix_mul_w4LinearMatrix_mul_signFlipBlockMatrix]
    refine ContinuousLinearMap.ext fun z ↦ ?_
    rw [ContinuousLinearMap.prod_apply, blockMatrixToProdCLM_fromBlocks]
    refine Prod.ext ?_ ?_
    · simp [L₁, map_smul]
    · simp [L₂, map_neg, map_smul, sub_eq_add_neg, add_comm]
  exact hL_eq ▸ hpair

/-- Linearization of `w4Step` at a fixed point `(xStar, 0)` where `F xStar = 0`: computes both
`HasFDerivAt` and `fderiv` of `w4Step`, and shows that on the error vector `(xStar - x, -p)` the
induced error map agrees to first order with `signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
signFlipBlockMatrix N`. -/
theorem fderiv_w4Step_eq {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) {xStar : EuclideanSpace ℝ (Fin N)}
    (hx : F xStar = 0)
    (hF : HasFDerivAt F (Matrix.toEuclideanLin J).toContinuousLinearMap xStar) :
    HasFDerivAt (w4Step F X Y Δτ)
      (blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N)) (xStar, 0) ∧
    fderiv ℝ (w4Step F X Y Δτ) (xStar, 0) =
      blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N) ∧
    HasFDerivAt (fun e ↦ (xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - e))
      (blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N)) 0 ∧
    (fun e ↦ ((xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - e)) -
      blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N) e) =o[𝓝 (0 : EuclideanSpace ℝ (Fin N) ×
          EuclideanSpace ℝ (Fin N))] id := by
  let E := EuclideanSpace ℝ (Fin N)
  let L := blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
    signFlipBlockMatrix N)
  have hstep : HasFDerivAt (w4Step F X Y Δτ) L (xStar, 0) :=
    hasFDerivAt_w4Step_aux X Y J Δτ hF
  have hfderiv : fderiv ℝ (w4Step F X Y Δτ) (xStar, 0) = L := hstep.fderiv
  have hsub_arg : HasFDerivAt (fun e : E × E ↦ (xStar, (0 : E)) - e)
      (-ContinuousLinearMap.id ℝ (E × E)) 0 :=
    (hasFDerivAt_id (0 : E × E)).const_sub (xStar, (0 : E))
  have hcomp : HasFDerivAt (fun e : E × E ↦ w4Step F X Y Δτ ((xStar, 0) - e))
      (L.comp (-ContinuousLinearMap.id ℝ (E × E))) 0 := by
    have hstep0 : HasFDerivAt (w4Step F X Y Δτ) L ((xStar, (0 : E)) - 0) := by
      simpa using hstep
    exact hstep0.comp 0 hsub_arg
  have herr : HasFDerivAt (fun e : E × E ↦ (xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - e))
      L 0 := by
    have hraw := hcomp.const_sub (xStar, (0 : E))
    have hderiv_eq : -(L.comp (-ContinuousLinearMap.id ℝ (E × E))) = L := by
      ext v <;> simp
    rwa [hderiv_eq] at hraw
  have herr0 : ((xStar, (0 : E)) - w4Step F X Y Δτ ((xStar, 0) - 0)) = 0 := by
    ext i <;> simp [w4Step_def, hx]
  have hlittle : (fun e : E × E ↦ ((xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - e)) - L e)
      =o[𝓝 (0 : E × E)] id := by
    refine herr.isLittleO.congr' (Eventually.of_forall fun e ↦ ?_)
      (Eventually.of_forall fun e ↦ ?_)
    · dsimp only
      rw [herr0, sub_zero, sub_zero]
    · dsimp only
      rw [sub_zero]
      rfl
  exact ⟨hstep, hfderiv, herr, hlittle⟩

/-- Under sign-flipped error coordinates `(x* - x, p)`, the linearized W4 error map has
matrix `w4LinearMatrix X Y J Δτ`. -/
theorem hasFDerivAt_w4Step_error_flipped {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ : ℝ) {xStar : EuclideanSpace ℝ (Fin N)}
    (hx : F xStar = 0)
    (hF : HasFDerivAt F (Matrix.toEuclideanLin J).toContinuousLinearMap xStar) :
    let S := blockMatrixToProdCLM (signFlipBlockMatrix N)
    let errFlipped := fun e : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) ↦
      S ((xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - S e))
    errFlipped 0 = 0 ∧
    HasFDerivAt errFlipped (blockMatrixToProdCLM (w4LinearMatrix X Y J Δτ)) 0 := by
  intro S errFlipped
  have ⟨_, _, herr, _⟩ := fderiv_w4Step_eq X Y J Δτ hx hF
  have hS0 : S 0 = 0 := map_zero S
  have h0 : errFlipped 0 = 0 := by
    change S ((xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - S 0)) = 0
    rw [hS0]
    simp [w4Step_def, hx, hS0]
  have hcomp : HasFDerivAt errFlipped
      (S.comp ((blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
        signFlipBlockMatrix N)).comp S)) 0 := by
    have herrS0 : HasFDerivAt (fun e ↦ (xStar, 0) - w4Step F X Y Δτ ((xStar, 0) - e))
        (blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
          signFlipBlockMatrix N)) (S 0) := by
      simpa using herr
    exact S.hasFDerivAt.comp 0 (herrS0.comp 0 S.hasFDerivAt)
  have hmat : signFlipBlockMatrix N * ((signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
      signFlipBlockMatrix N) * signFlipBlockMatrix N) = w4LinearMatrix X Y J Δτ := by
    calc signFlipBlockMatrix N * ((signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
          signFlipBlockMatrix N) * signFlipBlockMatrix N)
        = (signFlipBlockMatrix N * signFlipBlockMatrix N) * w4LinearMatrix X Y J Δτ *
          (signFlipBlockMatrix N * signFlipBlockMatrix N) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * w4LinearMatrix X Y J Δτ * 1 := by rw [signFlipBlockMatrix_mul_self]
      _ = w4LinearMatrix X Y J Δτ := by rw [Matrix.one_mul, Matrix.mul_one]
  have hclm : S.comp ((blockMatrixToProdCLM (signFlipBlockMatrix N * w4LinearMatrix X Y J Δτ *
      signFlipBlockMatrix N)).comp S) = blockMatrixToProdCLM (w4LinearMatrix X Y J Δτ) := by
    rw [← blockMatrixToProdCLM_mul, ← blockMatrixToProdCLM_mul, hmat]
  exact ⟨h0, hclm ▸ hcomp⟩

/-- Concrete `N = 2` witness that under the paper's stated error coordinates
`(e_x, e_p) = (x* - x, -p)` (`draft_W4SV_v5.tex`, lines 363–364), the actual Fréchet derivative
of the error map `e ↦ (0, 0) - w4Step id 1 1 (1 / 2) ((0, 0) - e)` at `0` differs in the signs
of its off-diagonal blocks from `w4LinearMatrix 1 1 1 (1 / 2)` (whereas
`hasFDerivAt_w4Step_error_flipped` yields `w4LinearMatrix` in coordinates `(x* - x, p)` with the
same characteristic polynomial by `charpoly_signFlip_w4LinearMatrix`). -/
theorem eq13_sign_discrepancy_counterexample :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := id
    let I2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let errMap := fun e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      ((0, 0) : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) -
        w4Step F I2 I2 (1 / 2) ((0, 0) - e)
    HasFDerivAt errMap
      (blockMatrixToProdCLM (signFlipBlockMatrix 2 * w4LinearMatrix I2 I2 I2 (1 / 2) *
        signFlipBlockMatrix 2)) 0 ∧
    fderiv ℝ errMap 0 ≠ blockMatrixToProdCLM (w4LinearMatrix I2 I2 I2 (1 / 2)) := by
  intro F I2 errMap
  have hId : (Matrix.toEuclideanLin I2).toContinuousLinearMap =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    ext v i
    simp [I2, Matrix.toEuclideanLin]
  have hF : HasFDerivAt F (Matrix.toEuclideanLin I2).toContinuousLinearMap 0 := by
    simpa [F, hId] using hasFDerivAt_id (0 : EuclideanSpace ℝ (Fin 2))
  have ⟨_, _, herr, _⟩ := fderiv_w4Step_eq I2 I2 I2 (1 / 2) rfl hF
  refine ⟨herr, fun heq ↦ ?_⟩
  rw [herr.fderiv, signFlipBlockMatrix_mul_w4LinearMatrix_mul_signFlipBlockMatrix,
    w4LinearMatrix_def] at heq
  let v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.single 0 1, 0)
  have hcoord := congrArg (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    z.2 0) (DFunLike.congr_fun heq v)
  simp only [blockMatrixToProdCLM_fromBlocks, v] at hcoord
  have hlhs : ((Matrix.toEuclideanLin (-((1 / 2 : ℝ) • I2) * I2))
      (EuclideanSpace.single 0 1) +
      (Matrix.toEuclideanLin ((1 - 2 * (1 / 2 : ℝ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0) 0 = -(1 / 2 : ℝ) := by
    simp [I2, Matrix.toEuclideanLin]
  have hrhs : ((Matrix.toEuclideanLin (((1 / 2 : ℝ) • I2) * I2))
      (EuclideanSpace.single 0 1) +
      (Matrix.toEuclideanLin ((1 - 2 * (1 / 2 : ℝ)) •
        (1 : Matrix (Fin 2) (Fin 2) ℝ))) 0) 0 = (1 / 2 : ℝ) := by
    simp [I2, Matrix.toEuclideanLin]
  rw [hlhs, hrhs] at hcoord
  norm_num at hcoord

end Linearization

/-! ### 3. Reduced Characteristic Determinant of `w4LinearMatrix` -/

section CharacteristicDeterminant

private lemma det_smul_one_add_mul_comm {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (μ • (1 : Matrix (Fin N) (Fin N) ℝ) + A * B).det =
      (μ • (1 : Matrix (Fin N) (Fin N) ℝ) + B * A).det := by
  have hL : μ • (1 : Matrix (Fin N) (Fin N) ℝ) + A * B =
      μ • (1 + (μ⁻¹ • A) * B) := by
    rw [smul_add, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  have hR : μ • (1 : Matrix (Fin N) (Fin N) ℝ) + B * A =
      μ • (1 + B * (μ⁻¹ • A)) := by
    rw [smul_add, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hμ, one_smul]
  rw [hL, hR, Matrix.det_smul, Matrix.det_smul, Matrix.det_one_add_mul_comm]

/-- Reduced determinant formula for `w4LinearMatrix X Y J Δτ - d • 1`, valid for all `d : ℝ`
including the degenerate case `d = 1 - 2 * Δτ`. -/
theorem det_w4LinearMatrix_sub_smul_one {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ)
    (Δτ d : ℝ) :
    (w4LinearMatrix X Y J Δτ - d • 1).det =
      (((1 - d) * (1 - 2 * Δτ - d)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (Δτ ^ 2) • (Y * J * X)).det := by
  let f : ℝ → ℝ := fun t ↦ (w4LinearMatrix X Y J Δτ - t • 1).det
  let g : ℝ → ℝ := fun t ↦
    (((1 - t) * (1 - 2 * Δτ - t)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
      (Δτ ^ 2) • (Y * J * X)).det
  have hf : Continuous f := by
    refine Continuous.matrix_det (continuous_const.sub (continuous_id.smul continuous_const))
  have hg : Continuous g := by
    refine Continuous.matrix_det ?_
    refine Continuous.add ?_ continuous_const
    exact ((continuous_const.sub continuous_id).mul
      (continuous_const.sub continuous_id)).smul continuous_const
  have hS : Dense ({1 - 2 * Δτ}ᶜ ∩ {1}ᶜ : Set ℝ) :=
    (dense_compl_singleton (1 - 2 * Δτ)).inter_of_isOpen_right
      (dense_compl_singleton 1) isOpen_compl_singleton
  have h_eq : Set.EqOn f g ({1 - 2 * Δτ}ᶜ ∩ {1}ᶜ) := by
    intro t ht
    have ht1 : t ≠ 1 - 2 * Δτ := ht.1
    have ht2 : t ≠ 1 := ht.2
    let c : ℝ := 1 - 2 * Δτ - t
    have hc : c ≠ 0 := sub_ne_zero.mpr ht1.symm
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht2.symm
    have hμ : (1 - t) * c ≠ 0 := mul_ne_zero h1t hc
    have hblk : w4LinearMatrix X Y J Δτ - t • 1 =
        Matrix.fromBlocks ((1 - t) • 1) (-Δτ • X) ((Δτ • Y) * J) (c • 1) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> by_cases hij : i = j <;>
        simp [w4LinearMatrix_def, c, hij]
    have hinv : Invertible (c • (1 : Matrix (Fin N) (Fin N) ℝ)) :=
      ⟨c⁻¹ • 1,
        by rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hc, one_smul],
        by rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    have : Invertible (c • (1 : Matrix (Fin N) (Fin N) ℝ)) := hinv
    have hdet22 := Matrix.det_fromBlocks₂₂
      ((1 - t) • 1) (-Δτ • X) ((Δτ • Y) * J) (c • 1)
    have hinvOf : ⅟(c • (1 : Matrix (Fin N) (Fin N) ℝ)) = c⁻¹ • 1 :=
      invOf_eq_right_inv
        (by rw [Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hc, one_smul])
    have hdet_c : (c • (1 : Matrix (Fin N) (Fin N) ℝ)).det = c ^ N := by
      rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    have hschur : c • (((1 - t) • (1 : Matrix (Fin N) (Fin N) ℝ)) -
        (-Δτ • X) * (c⁻¹ • 1) * ((Δτ • Y) * J)) =
        ((1 - t) * c) • 1 + (Δτ • X) * ((Δτ • Y) * J) := by
      simp only [smul_smul, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]
      rw [sub_eq_add_neg, smul_add, smul_neg, ← neg_smul, smul_smul, smul_smul]
      congr 1
      · ring_nf
      · congr 1
        field_simp [hc]
    have hswap : (((1 - t) * c) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (Δτ • X) * ((Δτ • Y) * J)).det =
        (((1 - t) * c) • (1 : Matrix (Fin N) (Fin N) ℝ) +
          ((Δτ • Y) * J) * (Δτ • X)).det :=
      det_smul_one_add_mul_comm (Δτ • X) ((Δτ • Y) * J) hμ
    have hprod : ((Δτ • Y) * J) * (Δτ • X) = (Δτ ^ 2) • (Y * J * X) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      ring_nf
    have hdet_mul : ∀ M : Matrix (Fin N) (Fin N) ℝ, c ^ N * M.det = (c • M).det := fun M ↦ by
      rw [Matrix.det_smul, Fintype.card_fin]
    dsimp only [f, g]
    rw [hblk, hdet22, hinvOf, hdet_c, hdet_mul, hschur, hswap, hprod]
  exact congrFun (hf.ext_on hS hg h_eq) d

/-- Evaluation of the characteristic polynomial of `w4LinearMatrix X Y J Δτ` at any `d : ℝ`
matches the reduced `N × N` determinant formula. -/
theorem eval_charpoly_w4LinearMatrix {N : ℕ} (X Y J : Matrix (Fin N) (Fin N) ℝ) (Δτ d : ℝ) :
    (w4LinearMatrix X Y J Δτ).charpoly.eval d =
      (((1 - d) * (1 - 2 * Δτ - d)) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (Δτ ^ 2) • (Y * J * X)).det := by
  rw [Matrix.eval_charpoly, Matrix.scalar_apply]
  have hneg : (Matrix.diagonal (fun _ : Fin N ⊕ Fin N ↦ d) - w4LinearMatrix X Y J Δτ) =
      -(w4LinearMatrix X Y J Δτ - d • 1) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hneg, Matrix.det_neg, Fintype.card_sum, Fintype.card_fin, ← two_mul, pow_mul,
    neg_one_sq, one_pow, one_mul, det_w4LinearMatrix_sub_smul_one]

end CharacteristicDeterminant

/-! ### 4. Counterexample to Stepwise Euclidean Decrease and Repaired Bounds -/

section ErrorAnalysis

/-- Explicit `N = 2` counterexample showing that diagonalizability over `ℝ` with all eigenvalues
strictly less than `1` in absolute value does not imply single-step Euclidean norm decrease for
non-symmetric `W`: for `W = w4LinearMatrix 1 ((3 / 4 : ℝ) • 1) 1 (1 / 2)`, `W` is
real-diagonalizable with eigenvalues `3 / 4` and `1 / 4`, yet `e₀ = (1, 0, -1, 0)` satisfies
`‖e₀‖ < ‖W e₀‖` (`2 < 153 / 64` in squared Euclidean norm). -/
theorem lem3_counterexample :
    let W : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      w4LinearMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) ((3 / 4 : ℝ) • 1) 1 (1 / 2)
    (∃ Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ, ∃ d : Fin 2 ⊕ Fin 2 → ℝ,
      IsUnit Q ∧ W = Q⁻¹ * Matrix.diagonal d * Q ∧ (∀ i, |d i| < 1)) ∧
    (∃ e₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2),
      e₀ ≠ 0 ∧ ‖e₀‖ < ‖(Matrix.toEuclideanLin W) e₀‖) := by
  intro W
  refine ⟨?_, ?_⟩
  · let Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        (-(1 / 2 : ℝ) • 1) (-(1 / 4 : ℝ) • 1) ((1 / 2 : ℝ) • 1)
    let Qinv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
      Matrix.fromBlocks ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
        ((2 : ℝ) • 1) ((1 : ℝ) • 1) ((3 : ℝ) • 1)
    let d : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim (fun _ ↦ 3 / 4) (fun _ ↦ 1 / 4)
    have hQQinv : Q * Qinv = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
      norm_num [Matrix.fromBlocks_one]
    have hQinvQ : Qinv * Q = 1 := by
      rw [Matrix.fromBlocks_multiply]
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← add_smul]
      norm_num [Matrix.fromBlocks_one]
    have hUnit : IsUnit Q := ⟨⟨Q, Qinv, hQQinv, hQinvQ⟩, rfl⟩
    have hInv : Q⁻¹ = Qinv := by
      have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hUnit
      calc Q⁻¹ = Q⁻¹ * (Q * Qinv) := by rw [hQQinv, Matrix.mul_one]
        _ = (Q⁻¹ * Q) * Qinv := (Matrix.mul_assoc _ _ _).symm
        _ = Qinv := by rw [Matrix.nonsing_inv_mul Q hdet, Matrix.one_mul]
    have hdiag : Matrix.diagonal d =
        Matrix.fromBlocks ((3 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          0 0 ((1 / 4 : ℝ) • 1) := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;>
        simp [d, Matrix.diagonal, Matrix.one_apply]
    have hW_eq : W = Q⁻¹ * Matrix.diagonal d * Q := by
      rw [hInv, hdiag, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      dsimp only [W]
      rw [w4LinearMatrix_def]
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.mul_zero, add_zero, zero_add,
        smul_smul, ← add_smul]
      norm_num
    have hd_lt : ∀ i, |d i| < 1 := by
      intro i
      rcases i with i | i <;> simp [d] <;> norm_num
    exact ⟨Q, d, hUnit, hW_eq, hd_lt⟩
  · let e₀ : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
      EuclideanSpace.single (Sum.inl 0) 1 - EuclideanSpace.single (Sum.inr 0) 1
    have he₀_ne : e₀ ≠ 0 := by
      intro hzero
      have h0 : e₀ (Sum.inl 0) = 0 := by simp [hzero]
      simp [e₀] at h0
    have he₀_sq : ‖e₀‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [e₀, Fintype.sum_sum_type]
      norm_num
    have hWe₀_sq : ‖(Matrix.toEuclideanLin W) e₀‖ ^ 2 = 153 / 64 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hcoord : ∀ k : Fin 2 ⊕ Fin 2,
          ((Matrix.toEuclideanLin W) e₀).ofLp k =
            ∑ j : Fin 2 ⊕ Fin 2, W k j * e₀ j := fun k ↦ by
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      simp_rw [hcoord]
      simp only [Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, Fin.sum_univ_two,
        e₀, W, w4LinearMatrix_def]
      norm_num [Matrix.one_apply]
    have hsq_lt : ‖e₀‖ ^ 2 < ‖(Matrix.toEuclideanLin W) e₀‖ ^ 2 := by
      rw [he₀_sq, hWe₀_sq]
      norm_num
    exact ⟨e₀, he₀_ne, lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq_lt⟩

private lemma norm_diagonal_mulVec_lt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (q : EuclideanSpace ℝ ι) (hd : ∀ i, |d i| < 1) (hq : q ≠ 0) :
    ‖(Matrix.toEuclideanLin (Matrix.diagonal d)) q‖ < ‖q‖ := by
  obtain ⟨i₀, hi₀⟩ : ∃ i : ι, q i ≠ 0 := by
    by_contra! h
    apply hq
    ext i
    exact h i
  have hsq_lhs :
      ‖(Matrix.toEuclideanLin (Matrix.diagonal d)) q‖ ^ 2 = ∑ i : ι, d i ^ 2 * q i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord : ((Matrix.toEuclideanLin (Matrix.diagonal d)) q) i = d i * q i := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, sq_abs, mul_pow]
  have hsq_rhs : ‖q‖ ^ 2 = ∑ i : ι, q i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hsq_lt : ∑ i : ι, d i ^ 2 * q i ^ 2 < ∑ i : ι, q i ^ 2 := by
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
    · have hdi : d i ^ 2 ≤ 1 := by
        nlinarith [abs_lt.mp (hd i), sq_nonneg (d i)]
      calc d i ^ 2 * q i ^ 2 ≤ 1 * q i ^ 2 := mul_le_mul_of_nonneg_right hdi (sq_nonneg _)
        _ = q i ^ 2 := one_mul _
    · have hdi₀ : d i₀ ^ 2 < 1 := by
        nlinarith [abs_lt.mp (hd i₀)]
      have hqi₀ : 0 < q i₀ ^ 2 := sq_pos_of_ne_zero hi₀
      calc d i₀ ^ 2 * q i₀ ^ 2 < 1 * q i₀ ^ 2 := mul_lt_mul_of_pos_right hdi₀ hqi₀
        _ = q i₀ ^ 2 := one_mul _
  have hpow : ‖(Matrix.toEuclideanLin (Matrix.diagonal d)) q‖ ^ 2 < ‖q‖ ^ 2 := by
    rwa [hsq_lhs, hsq_rhs]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hpow

private lemma norm_orthogonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℝ) (hU : U ∈ Matrix.orthogonalGroup ι ℝ) (v : EuclideanSpace ℝ ι) :
    ‖(Matrix.toEuclideanLin U) v‖ = ‖v‖ := by
  have hUtU : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' ι ℝ).mp hU
  have hsq_lhs : ‖(Matrix.toEuclideanLin U) v‖ ^ 2 = (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, sq]
  have hsq_rhs : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have hdot : (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
    calc (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp)
        = ((U *ᵥ v.ofLp) ᵥ* U) ⬝ᵥ v.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (v.ofLp ᵥ* (Uᵀ * U)) ⬝ᵥ v.ofLp := by
          rw [← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose]
          simp [Matrix.transpose_mul]
      _ = v.ofLp ⬝ᵥ v.ofLp := by rw [hUtU, Matrix.vecMul_one]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [hsq_lhs, hsq_rhs, hdot])

/-- If `W` is orthogonally diagonalizable over `ℝ` (`W = Qᵀ * Matrix.diagonal d * Q` with
`Q ∈ Matrix.orthogonalGroup ι ℝ`) and every eigenvalue satisfies `|d i| < 1`, then `W` strictly
contracts every nonzero vector in the Euclidean norm. -/
theorem norm_mulVec_lt_of_orthogonal_diag {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W Q : Matrix ι ι ℝ) (d : ι → ℝ) (e : EuclideanSpace ℝ ι)
    (hQ : Q ∈ Matrix.orthogonalGroup ι ℝ)
    (hW : W = Qᵀ * Matrix.diagonal d * Q)
    (hd : ∀ i, |d i| < 1) (he : e ≠ 0) :
    ‖(Matrix.toEuclideanLin W) e‖ < ‖e‖ := by
  have hQt : Qᵀ ∈ Matrix.orthogonalGroup ι ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff' ι ℝ, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff ι ℝ).mp hQ
  let q : EuclideanSpace ℝ ι := (Matrix.toEuclideanLin Q) e
  have hq_norm : ‖q‖ = ‖e‖ := norm_orthogonal_mulVec Q hQ e
  have hq_ne : q ≠ 0 := by
    intro h0
    have hnorm0 : ‖e‖ = 0 := by rw [← hq_norm, h0, norm_zero]
    exact he (norm_eq_zero.mp hnorm0)
  have hWe : (Matrix.toEuclideanLin W) e =
      (Matrix.toEuclideanLin Qᵀ) ((Matrix.toEuclideanLin (Matrix.diagonal d)) q) := by
    rw [hW, toEuclideanLin_mul, toEuclideanLin_mul]
  rw [hWe, norm_orthogonal_mulVec Qᵀ hQt, ← hq_norm]
  exact norm_diagonal_mulVec_lt d q hd hq_ne

/-- If `W` is diagonalizable over `ℝ` (`W = Q⁻¹ * Matrix.diagonal d * Q` with `IsUnit Q`) and
every eigenvalue satisfies `|d i| < 1`, then `W` strictly contracts every nonzero vector in the
`Q`-transformed Euclidean norm `v ↦ ‖(Matrix.toEuclideanLin Q) v‖`. -/
theorem norm_diag_mulVec_lt_of_eigbasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W Q : Matrix ι ι ℝ) (d : ι → ℝ) (e : EuclideanSpace ℝ ι)
    (hQ : IsUnit Q) (hW : W = Q⁻¹ * Matrix.diagonal d * Q)
    (hd : ∀ i, |d i| < 1) (he : e ≠ 0) :
    ‖(Matrix.toEuclideanLin Q) ((Matrix.toEuclideanLin W) e)‖ <
      ‖(Matrix.toEuclideanLin Q) e‖ := by
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ
  have hQQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hdet
  have hQinvQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hdet
  let q : EuclideanSpace ℝ ι := (Matrix.toEuclideanLin Q) e
  have hq_ne : q ≠ 0 := by
    intro h0
    apply he
    calc e = (Matrix.toEuclideanLin (1 : Matrix ι ι ℝ)) e := by simp
      _ = (Matrix.toEuclideanLin (Q⁻¹ * Q)) e := by rw [hQinvQ]
      _ = (Matrix.toEuclideanLin Q⁻¹) q := toEuclideanLin_mul Q⁻¹ Q e
      _ = 0 := by rw [h0, map_zero]
  have hQW : (Matrix.toEuclideanLin Q) ((Matrix.toEuclideanLin W) e) =
      (Matrix.toEuclideanLin (Matrix.diagonal d)) q := by
    rw [← toEuclideanLin_mul, hW, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQQinv, Matrix.one_mul,
      toEuclideanLin_mul]
  rw [hQW]
  exact norm_diagonal_mulVec_lt d q hd hq_ne

/-- The characteristic polynomial of the linear endomorphism `Matrix.toEuclideanLin W` agrees
with `W.charpoly`. -/
theorem charpoly_toEuclideanLin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℝ) :
    (Matrix.toEuclideanLin W : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).charpoly =
      W.charpoly := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.charpoly_toLin]

open scoped Matrix.Norms.L2Operator in
/-- Exponential operator-norm decay bound for `W ^ n` on `EuclideanSpace ℝ ι` when every complex
root of `W.charpoly` lies strictly inside the open unit disk, proved via Gelfand's formula. -/
theorem exists_norm_pow_mulVec_le_of_eigenvalues_norm_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (hspec : ∀ z : ℂ, (W.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1) :
    ∃ C > 0, ∃ r < 1, 0 ≤ r ∧ ∀ (n : ℕ) (e : EuclideanSpace ℝ ι),
      ‖(Matrix.toEuclideanLin (W ^ n)) e‖ ≤ C * r ^ n * ‖e‖ := by
  by_cases hne : Nonempty ι
  · classical
    let Wℂ : Matrix ι ι ℂ := W.map (algebraMap ℝ ℂ)
    have hspec_mem : ∀ z ∈ spectrum ℂ Wℂ, ‖z‖ < 1 := by
      intro z hz
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Matrix.charpoly_map] at hz
      exact hspec z hz
    have hrad : spectralRadius ℂ Wℂ < (1 : NNReal) :=
      spectrum.spectralRadius_lt_of_forall_lt Wℂ (r := 1) fun z hz ↦ by
        exact_mod_cast hspec_mem z hz
    rw [spectrum.spectralRadius_eq_gelfandRadius] at hrad
    have hgr : gelfandRadius Wℂ < 1 := ENNReal.ofReal_lt_one.mp (by simpa using hrad)
    have hgr0 : 0 ≤ gelfandRadius Wℂ := gelfandRadius_nonneg Wℂ
    let r : ℝ := (gelfandRadius Wℂ + 1) / 2
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hr_lt : r < 1 := by dsimp only [r]; linarith
    have hgr_lt : gelfandRadius Wℂ < r := by dsimp only [r]; linarith
    obtain ⟨C, hC, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt Wℂ hgr_lt
    refine ⟨C, hC, r, hr_lt, hr_pos.le, fun n e ↦ ?_⟩
    let eℂ : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i ↦ (e i : ℂ))
    have he_norm : ‖eℂ‖ = ‖e‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [eℂ, Complex.norm_real]
    have hmap_pow : Wℂ ^ n = (W ^ n).map (algebraMap ℝ ℂ) := by
      simpa [Wℂ] using (RingHom.map_pow (algebraMap ℝ ℂ).mapMatrix W n).symm
    have hvec_norm : ‖(Matrix.toEuclideanLin (W ^ n)) e‖ =
        ‖(Matrix.toEuclideanLin (Wℂ ^ n)) eℂ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((Matrix.toEuclideanLin (Wℂ ^ n)) eℂ) i =
          (((Matrix.toEuclideanLin (W ^ n)) e) i : ℂ) := by
        rw [hmap_pow]
        simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          WithLp.ofLp_toLp, Matrix.map_apply, eℂ]
        simp [Complex.coe_algebraMap]
      rw [hcoord, Complex.norm_real]
    have hle : ‖(Matrix.toEuclideanLin (Wℂ ^ n)) eℂ‖ ≤ ‖Wℂ ^ n‖ * ‖eℂ‖ :=
      Matrix.l2_opNorm_mulVec (Wℂ ^ n) eℂ
    calc ‖(Matrix.toEuclideanLin (W ^ n)) e‖
        = ‖(Matrix.toEuclideanLin (Wℂ ^ n)) eℂ‖ := hvec_norm
      _ ≤ ‖Wℂ ^ n‖ * ‖eℂ‖ := hle
      _ ≤ (C * r ^ n) * ‖e‖ := by
          rw [he_norm]
          exact mul_le_mul_of_nonneg_right (hpow n) (norm_nonneg e)
      _ = C * r ^ n * ‖e‖ := by rfl
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, zero_lt_one, 0, zero_lt_one, le_rfl, fun n e ↦ ?_⟩
    have hzero : (Matrix.toEuclideanLin (W ^ n)) e = 0 := Subsingleton.elim _ _
    rw [hzero, norm_zero]
    positivity

/-- Repaired asymptotic convergence theorem: if every complex root `z : ℂ` of `W.charpoly`
satisfies `‖z‖ < 1`, then for every initial error `e : EuclideanSpace ℝ ι`, the iterated vector
`(Matrix.toEuclideanLin (W ^ n)) e` converges to `0` as `n → ∞`. -/
theorem tendsto_pow_mulVec_zero_of_eigenvalues_norm_lt_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (W : Matrix ι ι ℝ)
    (hspec : ∀ z : ℂ, (W.charpoly.map (algebraMap ℝ ℂ)).IsRoot z → ‖z‖ < 1)
    (e : EuclideanSpace ℝ ι) :
    Tendsto (fun n : ℕ ↦ (Matrix.toEuclideanLin (W ^ n)) e) atTop (𝓝 0) := by
  obtain ⟨C, _, r, hr_lt, hr_nonneg, hbound⟩ :=
    exists_norm_pow_mulVec_le_of_eigenvalues_norm_lt_one W hspec
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hbound n e) ?_
  have hpow_lim : Tendsto (fun n : ℕ ↦ r ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  simpa [mul_assoc] using (hpow_lim.const_mul C).mul_const ‖e‖

end ErrorAnalysis

end Papers.arxiv_2204_09941
