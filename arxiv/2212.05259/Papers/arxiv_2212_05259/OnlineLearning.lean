module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Sinha, S. P. Nandanoori,
   D. A. Barajas-Solano, "Online Real-time Learning of Dynamical Systems from Noisy Streaming
   Data: A Koopman Operator Approach", arXiv:2212.05259 (v2), https://arxiv.org/abs/2212.05259.
   Dedicated to the public domain (2022) under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2212_05259.TransferOperators

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Online Recursive Robust Koopman Operator Learning

This module formalizes Section 4 (`\label{sec_online_learning}`, lines 409–533) of S. Sinha,
S. P. Nandanoori, and D. A. Barajas-Solano, *"Online Real-time Learning of Dynamical Systems from
Noisy Streaming Data: A Koopman Operator Approach"*, `arXiv:2212.05259v2`, inside
`namespace Papers.arxiv_2212_05259` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Closed-form ridge Koopman operator and data-space Tikhonov optimality**:
   `ridgeKoopman`, `batchDataMatrix`, `batchGram`, `batchCross`, and `batchDampedGram`. Using
   `Matrix.posDef_conjTranspose_mul_self_add_smul_one` from
   `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`, `batchDampedGram u lam M` is proven
   positive definite and nonsingular for all `lam > 0` and all sample counts `M : ℕ` (including
   `M = 0` and underdetermined regimes `M < K`). We relate `ridgeKoopman` directly to
   `Matrix.tikhonovMatrix` and prove via `matrixTikhonovObj_eq_sum_cols` that it is the unique
   global minimizer of the data-space Frobenius Tikhonov objective `matrixTikhonovObj`, together
   with a dynamical trajectory bridge via `discreteTrajectory` and
   `Dynamics.Semigroup.discreteKoopmanOp`.
2. **Rank-one updates and Sherman–Morrison recursion**:
   `batchDampedGram_succ`, `batchCross_succ`, strict capacitance positivity `one_add_dot_pos`,
   Sherman–Morrison inversion `inv_batchDampedGram_succ` and `inv_batchDampedGram_succ_eq_mul`
   via `Matrix.PosDef.inv_add_vecMulVec_self_star` from
   `PaperLib.LinearAlgebra.Matrix.Woodbury`, and both the direct product update
   `ridgeKoopman_succ` and Kalman-gain innovation update `ridgeKoopman_succ_innovation`.
3. **Algorithm 1 and exact loop-invariant correctness**:
   `RREDMDState`, `rrEdmdInit`, `rrEdmdStep`, `rrEdmdRun`, the exact invariant theorem
   `rrEdmdRun_correct` showing that the online state tracks `(batchDampedGram u lam M)⁻¹`,
   `batchCross u v M`, and the unique Tikhonov-optimal `ridgeKoopman` at every step `M : ℕ`, and
   a concrete `Fin 2` streaming witness on `cubicRadialContraction`.

## Main declarations

- `ridgeKoopman`, `batchDataMatrix`, `batchGram`, `batchCross`, `batchDampedGram`,
  `batchCross_eq_sum`, `batchGram_eq_sum`, `batchDampedGram_posDef`, `batchDampedGram_isUnit`,
  `batchDampedGram_mul_ridgeKoopman_eq`, `batchDampedGram_mul_eq_iff`,
  `ridgeKoopman_eq_tikhonovMatrix_mul`, `matrixTikhonovObj`, `matrixTikhonovObj_eq_sum_cols`,
  `isLeast_matrixTikhonovObj`, `matrixTikhonovObj_eq_iff`.
- `batchCross_succ`, `batchGram_succ`, `batchDampedGram_succ`, `one_le_one_add_dot`,
  `one_add_dot_pos`, `inv_batchDampedGram_zero`, `inv_batchDampedGram_succ`,
  `inv_batchDampedGram_succ_eq_mul`, `ridgeKoopman_succ`, `ridgeKoopman_succ_innovation`.
- `RREDMDState`, `rrEdmdInit`, `rrEdmdStep`, `rrEdmdStep_Kmat_eq_innovation`, `rrEdmdRun`,
  `rrEdmdRun_correct`, `rrEdmdRun_discreteTrajectory_correct`,
  `exists_rrEdmdRun_cubicRadialContraction_witness`.

## Source correspondence

- Closed-form ridge Koopman operator (Eq. (17),
  lines 411–414): `ridgeKoopman`, `ridgeKoopman_def`.
- Lifted batch data matrices and Gram sums (Eqs. (18)–(24), lines 419–462):
  `batchDataMatrix`, `batchGram`, `batchCross`, `batchDampedGram`, `batchCross_eq_sum`,
  `batchGram_eq_sum`, `batchDampedGram_posDef`, `batchDampedGram_isUnit`,
  `batchDampedGram_mul_ridgeKoopman_eq`, `batchDampedGram_mul_eq_iff`,
  `ridgeKoopman_eq_tikhonovMatrix_mul`, `matrixTikhonovObj`, `matrixTikhonovObj_eq_sum_cols`,
  `isLeast_matrixTikhonovObj`, `matrixTikhonovObj_eq_iff`.
- Rank-one Sherman–Morrison updates (Eqs. (25)–(28), lines 464–486): `batchDampedGram_succ`,
  `batchCross_succ`,
  `one_add_dot_pos`, `inv_batchDampedGram_succ`, `inv_batchDampedGram_succ_eq_mul`,
  `ridgeKoopman_succ`, `ridgeKoopman_succ_innovation`.
- Algorithm 1 initialization and streaming loop (Section 4.1, Remark 6, and Algorithm 1, lines
  494–533): `RREDMDState`, `rrEdmdInit`, `rrEdmdStep`, `rrEdmdRun`,
  `rrEdmdRun_correct`, `rrEdmdRun_discreteTrajectory_correct`,
  `exists_rrEdmdRun_cubicRadialContraction_witness`.
-/

public section

namespace Papers.arxiv_2212_05259

open Dynamics Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Closed-form ridge Koopman operator and data-space Tikhonov optimality -/

section BatchRidgeKoopman

/-- Closed-form ridge-regularized Koopman operator `(G + lam • 1)⁻¹ * A`. -/
noncomputable def ridgeKoopman {K : ℕ} (G A : Matrix (Fin K) (Fin K) ℝ) (lam : ℝ) :
    Matrix (Fin K) (Fin K) ℝ :=
  (G + lam • 1)⁻¹ * A

/-- Definitional formula for `ridgeKoopman`. -/
theorem ridgeKoopman_def {K : ℕ} (G A : Matrix (Fin K) (Fin K) ℝ) (lam : ℝ) :
    ridgeKoopman G A lam = (G + lam • 1)⁻¹ * A := by
  rfl

/-- The ridge Koopman operator vanishes when the cross-covariance matrix `A` is zero. -/
@[simp, grind =]
theorem ridgeKoopman_zero_right {K : ℕ} (G : Matrix (Fin K) (Fin K) ℝ) (lam : ℝ) :
    ridgeKoopman G 0 lam = 0 := by
  simp [ridgeKoopman_def]

/-- Lifted batch data matrix whose `i`-th row is the observable vector `u i : Fin K → ℝ`. -/
def batchDataMatrix {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) : Matrix (Fin M) (Fin K) ℝ :=
  Matrix.of fun i j ↦ u i.1 j

/-- Definitional formula for `batchDataMatrix`. -/
theorem batchDataMatrix_def {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) :
    batchDataMatrix u M = Matrix.of fun i j ↦ u i.1 j := by
  rfl

/-- Entrywise evaluation of `batchDataMatrix`. -/
@[simp, grind =]
theorem batchDataMatrix_apply {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) (i : Fin M) (j : Fin K) :
    batchDataMatrix u M i j = u i.1 j := by
  rfl

/-- Empirical Gram matrix `(batchDataMatrix u M)ᵀ * batchDataMatrix u M` on `M` snapshots. -/
def batchGram {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  (batchDataMatrix u M)ᵀ * batchDataMatrix u M

/-- Definitional formula for `batchGram`. -/
theorem batchGram_def {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) :
    batchGram u M = (batchDataMatrix u M)ᵀ * batchDataMatrix u M := by
  rfl

/-- Empirical cross-Gram matrix `(batchDataMatrix u M)ᵀ * batchDataMatrix v M` on `M` pairs. -/
def batchCross {K : ℕ} (u v : ℕ → Fin K → ℝ) (M : ℕ) : Matrix (Fin K) (Fin K) ℝ :=
  (batchDataMatrix u M)ᵀ * batchDataMatrix v M

/-- Definitional formula for `batchCross`. -/
theorem batchCross_def {K : ℕ} (u v : ℕ → Fin K → ℝ) (M : ℕ) :
    batchCross u v M = (batchDataMatrix u M)ᵀ * batchDataMatrix v M := by
  rfl

/-- `batchGram u M` is the diagonal specialization `batchCross u u M`. -/
theorem batchGram_eq_batchCross {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) :
    batchGram u M = batchCross u u M := by
  rfl

/-- Damped Gram matrix `batchGram u M + lam • 1`. -/
def batchDampedGram {K : ℕ} (u : ℕ → Fin K → ℝ) (lam : ℝ) (M : ℕ) :
    Matrix (Fin K) (Fin K) ℝ :=
  batchGram u M + lam • 1

/-- Definitional formula for `batchDampedGram`. -/
theorem batchDampedGram_def {K : ℕ} (u : ℕ → Fin K → ℝ) (lam : ℝ) (M : ℕ) :
    batchDampedGram u lam M = batchGram u M + lam • 1 := by
  rfl

/-- Rank-one sum expansion of `batchCross u v M` over `Fin M`. -/
theorem batchCross_eq_sum {K : ℕ} (u v : ℕ → Fin K → ℝ) (M : ℕ) :
    batchCross u v M = ∑ i : Fin M, Matrix.vecMulVec (u i.1) (v i.1) := by
  ext j l
  simp [batchCross_def, Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Rank-one sum expansion of `batchCross u v M` over `Finset.range M`. -/
theorem batchCross_eq_sum_range {K : ℕ} (u v : ℕ → Fin K → ℝ) (M : ℕ) :
    batchCross u v M = ∑ i ∈ Finset.range M, Matrix.vecMulVec (u i) (v i) := by
  rw [batchCross_eq_sum]
  exact Fin.sum_univ_eq_sum_range (fun i ↦ Matrix.vecMulVec (u i) (v i)) M

/-- Rank-one sum expansion of `batchGram u M` over `Fin M`. -/
theorem batchGram_eq_sum {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) :
    batchGram u M = ∑ i : Fin M, Matrix.vecMulVec (u i.1) (u i.1) :=
  batchCross_eq_sum u u M

/-- Rank-one sum expansion of `batchGram u M` over `Finset.range M`. -/
theorem batchGram_eq_sum_range {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) :
    batchGram u M = ∑ i ∈ Finset.range M, Matrix.vecMulVec (u i) (u i) :=
  batchCross_eq_sum_range u u M

/-- With zero data points, `batchCross` vanishes. -/
@[simp, grind =]
theorem batchCross_zero {K : ℕ} (u v : ℕ → Fin K → ℝ) : batchCross u v 0 = 0 := by
  simp [batchCross_eq_sum_range]

/-- With zero data points, `batchGram` vanishes. -/
@[simp, grind =]
theorem batchGram_zero {K : ℕ} (u : ℕ → Fin K → ℝ) : batchGram u 0 = 0 :=
  batchCross_zero u u

/-- With zero data points, `batchDampedGram` reduces to `lam • 1`. -/
@[simp, grind =]
theorem batchDampedGram_zero {K : ℕ} (u : ℕ → Fin K → ℝ) (lam : ℝ) :
    batchDampedGram u lam 0 = lam • 1 := by
  simp [batchDampedGram_def]

/-- For every `lam > 0` and every `M : ℕ`, `batchDampedGram u lam M` is positive definite. -/
theorem batchDampedGram_posDef {K : ℕ} (u : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) : (batchDampedGram u lam M).PosDef := by
  have h := Matrix.posDef_conjTranspose_mul_self_add_smul_one (batchDataMatrix u M) hlam
  have hEq : (batchDataMatrix u M)ᴴ * batchDataMatrix u M + lam • 1 =
      batchDampedGram u lam M := by
    simp [batchDampedGram_def, batchGram_def]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    by_cases hij : i = j
    · simp [batchDampedGram_def, batchGram_def, Matrix.mul_apply, hij]
    · simp [batchDampedGram_def, batchGram_def, Matrix.mul_apply, mul_comm, hij, Ne.symm hij]
  · have hpos := h.dotProduct_mulVec_pos hx
    rw [RCLike.pos_iff, RCLike.re_to_real, RCLike.ofReal_real_eq_id] at hpos
    have hpos' : 0 < x ⬝ᵥ (batchDampedGram u lam M *ᵥ x) := by
      simpa only [id_eq, hEq, star_trivial] using hpos.1
    rw [star_trivial]
    linarith

/-- For every `lam > 0` and every `M : ℕ`, `batchDampedGram u lam M` is nonsingular. -/
theorem batchDampedGram_isUnit {K : ℕ} (u : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) : IsUnit (batchDampedGram u lam M) :=
  (batchDampedGram_posDef u hlam M).isUnit

/-- Normal equation satisfied by the batch ridge Koopman operator when `lam > 0`. -/
theorem batchDampedGram_mul_ridgeKoopman_eq {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ}
    (hlam : 0 < lam) (M : ℕ) :
    batchDampedGram u lam M * ridgeKoopman (batchGram u M) (batchCross u v M) lam =
      batchCross u v M := by
  have hdet : IsUnit (batchDampedGram u lam M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (batchDampedGram_isUnit u hlam M)
  rw [ridgeKoopman_def, ← batchDampedGram_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Uniqueness of the damped normal equation solution for `lam > 0`. -/
theorem batchDampedGram_mul_eq_iff {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) (Kmat : Matrix (Fin K) (Fin K) ℝ) :
    batchDampedGram u lam M * Kmat = batchCross u v M ↔
      Kmat = ridgeKoopman (batchGram u M) (batchCross u v M) lam := by
  have hdet : IsUnit (batchDampedGram u lam M).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (batchDampedGram_isUnit u hlam M)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc Kmat = (batchDampedGram u lam M)⁻¹ * (batchDampedGram u lam M * Kmat) := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
      _ = (batchDampedGram u lam M)⁻¹ * batchCross u v M := by rw [h]
      _ = ridgeKoopman (batchGram u M) (batchCross u v M) lam := by
          rw [ridgeKoopman_def, batchDampedGram_def]
  · rw [h, batchDampedGram_mul_ridgeKoopman_eq u v hlam M]

/-- Identification of the batch ridge Koopman operator with `(batchDataMatrix u M).tikhonovMatrix
lam * batchDataMatrix v M`. -/
theorem ridgeKoopman_eq_tikhonovMatrix_mul {K : ℕ} (u v : ℕ → Fin K → ℝ) (lam : ℝ) (M : ℕ) :
    ridgeKoopman (batchGram u M) (batchCross u v M) lam =
      (batchDataMatrix u M).tikhonovMatrix lam * batchDataMatrix v M := by
  rw [ridgeKoopman_def, batchGram_def, batchCross_def, Matrix.tikhonovMatrix_def,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]
  rfl

/-- Data-space Frobenius Tikhonov objective `‖ΦX * Kmat - ΦY‖ ^ 2 + lam * ‖Kmat‖ ^ 2`. -/
noncomputable def matrixTikhonovObj {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) (lam : ℝ) (Kmat : Matrix n p ℝ) : ℝ :=
  ‖ΦX * Kmat - ΦY‖ ^ 2 + lam * ‖Kmat‖ ^ 2

/-- Definitional formula for `matrixTikhonovObj`. -/
theorem matrixTikhonovObj_def {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) (lam : ℝ) (Kmat : Matrix n p ℝ) :
    matrixTikhonovObj ΦX ΦY lam Kmat = ‖ΦX * Kmat - ΦY‖ ^ 2 + lam * ‖Kmat‖ ^ 2 := by
  rfl

/-- At `lam = 0`, `matrixTikhonovObj` reduces to the squared Frobenius residual. -/
@[simp, grind =]
theorem matrixTikhonovObj_zero_param {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) (Kmat : Matrix n p ℝ) :
    matrixTikhonovObj ΦX ΦY 0 Kmat = ‖ΦX * Kmat - ΦY‖ ^ 2 := by
  simp [matrixTikhonovObj_def]

/-- Evaluating `matrixTikhonovObj` at `Kmat = 0` yields `‖ΦY‖ ^ 2`. -/
@[simp, grind =]
theorem matrixTikhonovObj_at_zero {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) (lam : ℝ) :
    matrixTikhonovObj ΦX ΦY lam 0 = ‖ΦY‖ ^ 2 := by
  simp [matrixTikhonovObj_def]

private lemma frobenius_norm_sq_eq_sum_col {m p : Type*} [Fintype m] [Fintype p]
    (B : Matrix m p ℝ) :
    ‖B‖ ^ 2 = ∑ j : p, ‖WithLp.toLp 2 (fun i ↦ B i j)‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), RCLike.re_to_real, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simp [sq]

private lemma toLp_col_mul_eq {m n p : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (B : Matrix n p ℝ) (j : p) :
    WithLp.toLp 2 (fun i ↦ (A * B) i j) =
      A.toEuclideanLin (WithLp.toLp 2 (fun i ↦ B i j)) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]

private lemma toLp_col_mul_sub {m n p : Type*} [Fintype n] [DecidableEq n]
    (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) (Kmat : Matrix n p ℝ) (j : p) :
    WithLp.toLp 2 (fun i ↦ (ΦX * Kmat - ΦY) i j) =
      ΦX.toEuclideanLin (WithLp.toLp 2 (fun i ↦ Kmat i j)) -
        WithLp.toLp 2 (fun i ↦ ΦY i j) := by
  rw [← toLp_col_mul_eq]
  ext i
  simp

/-- Columnwise decomposition of `matrixTikhonovObj` into vector `Matrix.tikhonovObjective`
problems. -/
theorem matrixTikhonovObj_eq_sum_cols {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    [DecidableEq n] (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) (lam : ℝ)
    (Kmat : Matrix n p ℝ) :
    matrixTikhonovObj ΦX ΦY lam Kmat =
      ∑ j : p, ΦX.tikhonovObjective (WithLp.toLp 2 fun i ↦ ΦY i j) lam
        (WithLp.toLp 2 fun i ↦ Kmat i j) := by
  simp only [matrixTikhonovObj_def, Matrix.tikhonovObjective_def, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [frobenius_norm_sq_eq_sum_col (ΦX * Kmat - ΦY), frobenius_norm_sq_eq_sum_col Kmat]
  simp_rw [toLp_col_mul_sub]

/-- Exact quadratic excess identity for `matrixTikhonovObj` around
`ΦX.tikhonovMatrix lam * ΦY`. -/
theorem matrixTikhonovObj_sub_tikhonovMatrix_mul {m n p : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype p] (ΦX : Matrix m n ℝ) (ΦY : Matrix m p ℝ) {lam : ℝ}
    (hlam : 0 < lam) (Kmat : Matrix n p ℝ) :
    matrixTikhonovObj ΦX ΦY lam Kmat -
        matrixTikhonovObj ΦX ΦY lam (ΦX.tikhonovMatrix lam * ΦY) =
      ‖ΦX * (Kmat - ΦX.tikhonovMatrix lam * ΦY)‖ ^ 2 +
        lam * ‖Kmat - ΦX.tikhonovMatrix lam * ΦY‖ ^ 2 := by
  classical
  rw [matrixTikhonovObj_eq_sum_cols, matrixTikhonovObj_eq_sum_cols, ← Finset.sum_sub_distrib]
  have hterm (j : p) :
      ΦX.tikhonovObjective (WithLp.toLp 2 fun i ↦ ΦY i j) lam
          (WithLp.toLp 2 fun i ↦ Kmat i j) -
        ΦX.tikhonovObjective (WithLp.toLp 2 fun i ↦ ΦY i j) lam
          (WithLp.toLp 2 fun i ↦ (ΦX.tikhonovMatrix lam * ΦY) i j) =
      ‖ΦX.toEuclideanLin
          (WithLp.toLp 2 fun i ↦ (Kmat - ΦX.tikhonovMatrix lam * ΦY) i j)‖ ^ 2 +
        lam * ‖WithLp.toLp 2 fun i ↦ (Kmat - ΦX.tikhonovMatrix lam * ΦY) i j‖ ^ 2 := by
    rw [toLp_col_mul_eq]
    have hex := Matrix.tikhonovObjective_sub_tikhonovMatrix ΦX
      (WithLp.toLp 2 fun i ↦ ΦY i j) hlam (WithLp.toLp 2 fun i ↦ Kmat i j)
    dsimp only at hex
    rw [hex]
    have hsub : WithLp.toLp 2 (fun i ↦ Kmat i j) -
        (ΦX.tikhonovMatrix lam).toEuclideanLin (WithLp.toLp 2 fun i ↦ ΦY i j) =
        WithLp.toLp 2 (fun i ↦ (Kmat - ΦX.tikhonovMatrix lam * ΦY) i j) := by
      rw [← toLp_col_mul_eq]
      ext i
      simp
    rw [hsub]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [frobenius_norm_sq_eq_sum_col (ΦX * (Kmat - ΦX.tikhonovMatrix lam * ΦY)),
    frobenius_norm_sq_eq_sum_col (Kmat - ΦX.tikhonovMatrix lam * ΦY)]
  simp_rw [← toLp_col_mul_eq]

/-- Global minimization of `matrixTikhonovObj` at `(batchDataMatrix u M, batchDataMatrix v M)` by
`ridgeKoopman (batchGram u M) (batchCross u v M) lam`. -/
theorem isLeast_matrixTikhonovObj {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) :
    IsLeast (Set.range (matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam))
      (matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam
        (ridgeKoopman (batchGram u M) (batchCross u v M) lam)) := by
  refine ⟨⟨ridgeKoopman (batchGram u M) (batchCross u v M) lam, rfl⟩, ?_⟩
  rintro _ ⟨Kmat, rfl⟩
  rw [ridgeKoopman_eq_tikhonovMatrix_mul]
  have hid := matrixTikhonovObj_sub_tikhonovMatrix_mul
    (batchDataMatrix u M) (batchDataMatrix v M) hlam Kmat
  have hnn : 0 ≤ ‖batchDataMatrix u M *
        (Kmat - (batchDataMatrix u M).tikhonovMatrix lam * batchDataMatrix v M)‖ ^ 2 +
      lam * ‖Kmat - (batchDataMatrix u M).tikhonovMatrix lam * batchDataMatrix v M‖ ^ 2 := by
    positivity
  linarith

/-- Uniqueness of the global minimizer `ridgeKoopman (batchGram u M) (batchCross u v M) lam` for
`matrixTikhonovObj`. -/
theorem matrixTikhonovObj_eq_iff {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) (Kmat : Matrix (Fin K) (Fin K) ℝ) :
    matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam Kmat =
        matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam
          (ridgeKoopman (batchGram u M) (batchCross u v M) lam) ↔
      Kmat = ridgeKoopman (batchGram u M) (batchCross u v M) lam := by
  refine ⟨fun heq ↦ ?_, fun h ↦ congrArg _ h⟩
  rw [ridgeKoopman_eq_tikhonovMatrix_mul] at heq ⊢
  set Kstar := (batchDataMatrix u M).tikhonovMatrix lam * batchDataMatrix v M
  have hid := matrixTikhonovObj_sub_tikhonovMatrix_mul
    (batchDataMatrix u M) (batchDataMatrix v M) hlam Kmat
  dsimp only [Kstar] at hid ⊢
  rw [heq, sub_self] at hid
  have h1 : 0 ≤ ‖batchDataMatrix u M * (Kmat - Kstar)‖ ^ 2 := sq_nonneg _
  have h2 : 0 ≤ ‖Kmat - Kstar‖ ^ 2 := sq_nonneg _
  have hnorm_sq : ‖Kmat - Kstar‖ ^ 2 = 0 := by nlinarith
  have hnorm : ‖Kmat - Kstar‖ = 0 := sq_eq_zero_iff.mp hnorm_sq
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

end BatchRidgeKoopman

section DynamicalBridge

/-- One-step trajectory observations `Ψ (discreteTrajectory T (x i) 1)` agree with applying
`Dynamics.Semigroup.discreteKoopmanOp T` componentwise to the observable dictionary `Ψ`. -/
theorem batchDataMatrix_discreteTrajectory_one {X : Type*} {K : ℕ} (T : X → X)
    (Ψ : X → Fin K → ℝ) (x : ℕ → X) (M : ℕ) :
    batchDataMatrix (fun i ↦ Ψ (discreteTrajectory T (x i) 1)) M =
      batchDataMatrix (fun i j ↦ Semigroup.discreteKoopmanOp T (fun z ↦ Ψ z j) (x i)) M := by
  ext i j
  simp [batchDataMatrix_apply, Semigroup.discreteKoopmanOp_apply]

/-- Cross-Gram matrix equality between one-step trajectory data `y i = T (x i)` and Koopman
lifted observations. -/
theorem batchCross_discreteTrajectory_one {X : Type*} {K : ℕ} (T : X → X)
    (Ψ : X → Fin K → ℝ) (x : ℕ → X) (M : ℕ) :
    batchCross (fun i ↦ Ψ (x i)) (fun i ↦ Ψ (discreteTrajectory T (x i) 1)) M =
      batchCross (fun i ↦ Ψ (x i))
        (fun i j ↦ Semigroup.discreteKoopmanOp T (fun z ↦ Ψ z j) (x i)) M := by
  rw [batchCross_def, batchCross_def, batchDataMatrix_discreteTrajectory_one]

/-- Batch ridge Koopman operator equality between one-step trajectory data and `discreteKoopmanOp`
observables. -/
theorem ridgeKoopman_discreteTrajectory_one {X : Type*} {K : ℕ} (T : X → X)
    (Ψ : X → Fin K → ℝ) (x : ℕ → X) (lam : ℝ) (M : ℕ) :
    ridgeKoopman (batchGram (fun i ↦ Ψ (x i)) M)
        (batchCross (fun i ↦ Ψ (x i)) (fun i ↦ Ψ (discreteTrajectory T (x i) 1)) M) lam =
      ridgeKoopman (batchGram (fun i ↦ Ψ (x i)) M)
        (batchCross (fun i ↦ Ψ (x i))
          (fun i j ↦ Semigroup.discreteKoopmanOp T (fun z ↦ Ψ z j) (x i)) M) lam := by
  rw [batchCross_discreteTrajectory_one]

/-- Along an orbit `discreteTrajectory T x₀`, `discreteKoopmanOp T` shifts the dictionary
evaluation by one time step. -/
theorem discreteKoopmanOp_discreteTrajectory_eq {X : Type*} {K : ℕ} (T : X → X)
    (Ψ : X → Fin K → ℝ) (x₀ : X) (i : ℕ) (j : Fin K) :
    Semigroup.discreteKoopmanOp T (fun z ↦ Ψ z j) (discreteTrajectory T x₀ i) =
      Ψ (discreteTrajectory T x₀ (i + 1)) j := by
  rw [Semigroup.discreteKoopmanOp_apply, discreteTrajectory_succ]

/-- When a dictionary `Ψ` spans an exact finite-dimensional Koopman matrix `K_true`, the batch
cross-Gram matrix factors as `batchGram (fun i ↦ Ψ (x i)) M * K_true`. -/
theorem batchCross_eq_batchGram_mul_of_discreteKoopmanOp {X : Type*} {K : ℕ} (T : X → X)
    (Ψ : X → Fin K → ℝ) (x : ℕ → X) (K_true : Matrix (Fin K) (Fin K) ℝ)
    (hK : ∀ z j, Semigroup.discreteKoopmanOp T (fun w ↦ Ψ w j) z = ∑ l, Ψ z l * K_true l j)
    (M : ℕ) :
    batchCross (fun i ↦ Ψ (x i))
        (fun i j ↦ Semigroup.discreteKoopmanOp T (fun w ↦ Ψ w j) (x i)) M =
      batchGram (fun i ↦ Ψ (x i)) M * K_true := by
  have hdata :
      batchDataMatrix (fun i j ↦ Semigroup.discreteKoopmanOp T (fun w ↦ Ψ w j) (x i)) M =
        batchDataMatrix (fun i ↦ Ψ (x i)) M * K_true := by
    ext i j
    simp only [batchDataMatrix_apply, Matrix.mul_apply]
    exact hK (x i.1) j
  rw [batchCross_def, hdata, ← Matrix.mul_assoc, ← batchGram_def]

end DynamicalBridge

/-! ### 2. Rank-one updates and Sherman–Morrison matrix inversion -/

section RankOneUpdates

/-- Rank-one update of `batchCross` upon acquiring the `(M + 1)`-th snapshot pair. -/
theorem batchCross_succ {K : ℕ} (u v : ℕ → Fin K → ℝ) (M : ℕ) :
    batchCross u v (M + 1) = batchCross u v M + Matrix.vecMulVec (u M) (v M) := by
  rw [batchCross_eq_sum_range, batchCross_eq_sum_range, Finset.sum_range_succ]

/-- Rank-one update of `batchGram` upon acquiring the `(M + 1)`-th snapshot. -/
theorem batchGram_succ {K : ℕ} (u : ℕ → Fin K → ℝ) (M : ℕ) :
    batchGram u (M + 1) = batchGram u M + Matrix.vecMulVec (u M) (u M) :=
  batchCross_succ u u M

/-- Rank-one update of `batchDampedGram` upon acquiring the `(M + 1)`-th snapshot. -/
theorem batchDampedGram_succ {K : ℕ} (u : ℕ → Fin K → ℝ) (lam : ℝ) (M : ℕ) :
    batchDampedGram u lam (M + 1) = batchDampedGram u lam M + Matrix.vecMulVec (u M) (u M) := by
  rw [batchDampedGram_def, batchDampedGram_def, batchGram_succ, add_right_comm]

/-- For a positive definite matrix `P`, the Sherman–Morrison denominator `1 + w ⬝ᵥ (P *ᵥ w)`
is bounded below by `1`. -/
theorem one_le_one_add_dot {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ} (hP : P.PosDef)
    (w : Fin K → ℝ) : 1 ≤ 1 + w ⬝ᵥ (P *ᵥ w) := by
  have hnn : 0 ≤ w ⬝ᵥ (P *ᵥ w) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg w
  linarith

/-- For a positive definite matrix `P`, the Sherman–Morrison denominator `1 + w ⬝ᵥ (P *ᵥ w)` is
strictly positive. -/
theorem one_add_dot_pos {K : ℕ} {P : Matrix (Fin K) (Fin K) ℝ} (hP : P.PosDef)
    (w : Fin K → ℝ) : 0 < 1 + w ⬝ᵥ (P *ᵥ w) := by
  linarith [one_le_one_add_dot hP w]

/-- Initial inverse of the damped Gram matrix at `M = 0` for `lam > 0`. -/
theorem inv_batchDampedGram_zero {K : ℕ} (u : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) :
    (batchDampedGram u lam 0)⁻¹ = lam⁻¹ • 1 := by
  rw [batchDampedGram_zero]
  exact Matrix.inv_eq_right_inv (by simp [hlam.ne'])

/-- Sherman–Morrison rank-one inverse update of the damped Gram matrix in outer-product form. -/
theorem inv_batchDampedGram_succ {K : ℕ} (u : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) :
    let P := (batchDampedGram u lam M)⁻¹
    let w := u M
    (batchDampedGram u lam (M + 1))⁻¹ =
      P - (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P) := by
  intro P w
  have hG : (batchDampedGram u lam M).PosDef := batchDampedGram_posDef u hlam M
  rw [batchDampedGram_succ]
  simpa only [star_trivial] using hG.inv_add_vecMulVec_self_star w

private lemma mul_vecMulVec_self_mul {K : ℕ} (P : Matrix (Fin K) (Fin K) ℝ) (w : Fin K → ℝ) :
    P * Matrix.vecMulVec w w * P = Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]

/-- Sherman–Morrison rank-one inverse update of the damped Gram matrix in triple-product form. -/
theorem inv_batchDampedGram_succ_eq_mul {K : ℕ} (u : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) :
    let P := (batchDampedGram u lam M)⁻¹
    let w := u M
    (batchDampedGram u lam (M + 1))⁻¹ =
      P - (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • (P * Matrix.vecMulVec w w * P) := by
  intro P w
  rw [inv_batchDampedGram_succ u hlam M, mul_vecMulVec_self_mul]

/-- Recursive rank-one update formula for `ridgeKoopman` as a product of the Sherman–Morrison
inverse update and the cross-Gram update. -/
theorem ridgeKoopman_succ {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    let P := (batchDampedGram u lam M)⁻¹
    let w := u M
    ridgeKoopman (batchGram u (M + 1)) (batchCross u v (M + 1)) lam =
      (P - (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • (P * Matrix.vecMulVec w w * P)) *
        (batchCross u v M + Matrix.vecMulVec w (v M)) := by
  intro P w
  rw [ridgeKoopman_def, ← batchDampedGram_def, inv_batchDampedGram_succ_eq_mul u hlam M,
    batchCross_succ]

private lemma sherman_morrison_mul_innovation {K : ℕ} (P A : Matrix (Fin K) (Fin K) ℝ)
    (w y : Fin K → ℝ) (hd : 1 + w ⬝ᵥ (P *ᵥ w) ≠ 0) :
    (P - (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P)) *
        (A + Matrix.vecMulVec w y) =
      P * A + (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • Matrix.vecMulVec (P *ᵥ w) (y - (P * A)ᵀ *ᵥ w) := by
  set d : ℝ := 1 + w ⬝ᵥ (P *ᵥ w)
  have h1 : Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P) * A =
      Matrix.vecMulVec (P *ᵥ w) ((P * A)ᵀ *ᵥ w) := by
    rw [Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose P w,
      ← Matrix.mulVec_transpose A (Pᵀ *ᵥ w), Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  have h2 : Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P) * Matrix.vecMulVec w y =
      (w ⬝ᵥ (P *ᵥ w)) • Matrix.vecMulVec (P *ᵥ w) y := by
    rw [Matrix.vecMulVec_mul_vecMulVec, Matrix.dotProduct_mulVec, Matrix.vecMulVec_smul]
  have hc : (1 : ℝ) - d⁻¹ * (w ⬝ᵥ (P *ᵥ w)) = d⁻¹ := by
    have hd_sub : d - w ⬝ᵥ (P *ᵥ w) = 1 := by simp [d]
    field_simp [d, hd]
    linarith
  calc (P - d⁻¹ • Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P)) * (A + Matrix.vecMulVec w y)
      = P * A + P * Matrix.vecMulVec w y -
          d⁻¹ • (Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P) * A) -
          d⁻¹ • (Matrix.vecMulVec (P *ᵥ w) (w ᵥ* P) * Matrix.vecMulVec w y) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul]
        abel
    _ = P * A + Matrix.vecMulVec (P *ᵥ w) y -
          d⁻¹ • Matrix.vecMulVec (P *ᵥ w) ((P * A)ᵀ *ᵥ w) -
          (d⁻¹ * (w ⬝ᵥ (P *ᵥ w))) • Matrix.vecMulVec (P *ᵥ w) y := by
        rw [Matrix.mul_vecMulVec, h1, h2, smul_smul]
    _ = P * A + ((1 : ℝ) - d⁻¹ * (w ⬝ᵥ (P *ᵥ w))) • Matrix.vecMulVec (P *ᵥ w) y -
          d⁻¹ • Matrix.vecMulVec (P *ᵥ w) ((P * A)ᵀ *ᵥ w) := by
        rw [sub_smul, one_smul]
        abel
    _ = P * A + d⁻¹ • Matrix.vecMulVec (P *ᵥ w) y -
          d⁻¹ • Matrix.vecMulVec (P *ᵥ w) ((P * A)ᵀ *ᵥ w) := by rw [hc]
    _ = P * A + d⁻¹ • Matrix.vecMulVec (P *ᵥ w) (y - (P * A)ᵀ *ᵥ w) := by
        rw [Matrix.vecMulVec_sub, smul_sub, add_sub_assoc]

/-- Innovation form of the recursive ridge Koopman update:
`K_{M+1} = K_M + (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • vecMulVec (P *ᵥ w) (v M - K_Mᵀ *ᵥ w)`. -/
theorem ridgeKoopman_succ_innovation {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) :
    let P := (batchDampedGram u lam M)⁻¹
    let w := u M
    let K_M := ridgeKoopman (batchGram u M) (batchCross u v M) lam
    ridgeKoopman (batchGram u (M + 1)) (batchCross u v (M + 1)) lam =
      K_M + (1 + w ⬝ᵥ (P *ᵥ w))⁻¹ • Matrix.vecMulVec (P *ᵥ w) (v M - K_Mᵀ *ᵥ w) := by
  intro P w K_M
  have hP : P.PosDef := (batchDampedGram_posDef u hlam M).inv
  rw [ridgeKoopman_succ u v hlam M, mul_vecMulVec_self_mul]
  exact sherman_morrison_mul_innovation P (batchCross u v M) w (v M) (one_add_dot_pos hP w).ne'

end RankOneUpdates

/-! ### 3. Online recursive algorithm, loop-invariant correctness, and witness -/

section OnlineAlgorithm

/-- Streaming state `(P, A, Kmat)` maintained by the recursive ridge EDMD algorithm. -/
@[ext]
structure RREDMDState (K : ℕ) where
  /-- Current inverse damped Gram matrix `(G + lam • 1)⁻¹`. -/
  P : Matrix (Fin K) (Fin K) ℝ
  /-- Current accumulated cross-Gram matrix `A`. -/
  A : Matrix (Fin K) (Fin K) ℝ
  /-- Current ridge-regularized Koopman operator estimate `P * A`. -/
  Kmat : Matrix (Fin K) (Fin K) ℝ

/-- Initial state `⟨lam⁻¹ • 1, 0, 0⟩` corresponding to `Ĝ₀ = lam • 1` and `A₀ = 0`. -/
noncomputable def rrEdmdInit (K : ℕ) (lam : ℝ) : RREDMDState K :=
  ⟨lam⁻¹ • 1, 0, 0⟩

/-- Definitional formula for `rrEdmdInit`. -/
theorem rrEdmdInit_def (K : ℕ) (lam : ℝ) :
    rrEdmdInit K lam = ⟨lam⁻¹ • 1, 0, 0⟩ := by
  rfl

/-- Initial inverse-Gram component `(rrEdmdInit K lam).P`. -/
@[simp, grind =]
theorem rrEdmdInit_P (K : ℕ) (lam : ℝ) :
    (rrEdmdInit K lam).P = lam⁻¹ • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  rfl

/-- Initial cross-Gram component `(rrEdmdInit K lam).A`. -/
@[simp, grind =]
theorem rrEdmdInit_A (K : ℕ) (lam : ℝ) : (rrEdmdInit K lam).A = 0 := by
  rfl

/-- Initial Koopman matrix component `(rrEdmdInit K lam).Kmat`. -/
@[simp, grind =]
theorem rrEdmdInit_Kmat (K : ℕ) (lam : ℝ) : (rrEdmdInit K lam).Kmat = 0 := by
  rfl

/-- Single online Sherman–Morrison update step for an incoming lifted pair `(u, v)`. -/
noncomputable def rrEdmdStep {K : ℕ} (st : RREDMDState K) (u v : Fin K → ℝ) : RREDMDState K :=
  let A' := st.A + Matrix.vecMulVec u v
  let denom := 1 + u ⬝ᵥ (st.P *ᵥ u)
  let P' := st.P - denom⁻¹ • Matrix.vecMulVec (st.P *ᵥ u) (u ᵥ* st.P)
  ⟨P', A', P' * A'⟩

/-- Definitional formula for `rrEdmdStep`. -/
theorem rrEdmdStep_def {K : ℕ} (st : RREDMDState K) (u v : Fin K → ℝ) :
    rrEdmdStep st u v =
      let A' := st.A + Matrix.vecMulVec u v
      let denom := 1 + u ⬝ᵥ (st.P *ᵥ u)
      let P' := st.P - denom⁻¹ • Matrix.vecMulVec (st.P *ᵥ u) (u ᵥ* st.P)
      ⟨P', A', P' * A'⟩ := by
  rfl

/-- Updated inverse-Gram field `(rrEdmdStep st u v).P`. -/
@[simp, grind =]
theorem rrEdmdStep_P {K : ℕ} (st : RREDMDState K) (u v : Fin K → ℝ) :
    (rrEdmdStep st u v).P =
      st.P - (1 + u ⬝ᵥ (st.P *ᵥ u))⁻¹ • Matrix.vecMulVec (st.P *ᵥ u) (u ᵥ* st.P) := by
  rfl

/-- Updated cross-Gram field `(rrEdmdStep st u v).A`. -/
@[simp, grind =]
theorem rrEdmdStep_A {K : ℕ} (st : RREDMDState K) (u v : Fin K → ℝ) :
    (rrEdmdStep st u v).A = st.A + Matrix.vecMulVec u v := by
  rfl

/-- Updated Koopman matrix field `(rrEdmdStep st u v).Kmat` in expanded product form. -/
@[simp, grind =]
theorem rrEdmdStep_Kmat {K : ℕ} (st : RREDMDState K) (u v : Fin K → ℝ) :
    (rrEdmdStep st u v).Kmat =
      (st.P - (1 + u ⬝ᵥ (st.P *ᵥ u))⁻¹ • Matrix.vecMulVec (st.P *ᵥ u) (u ᵥ* st.P)) *
        (st.A + Matrix.vecMulVec u v) := by
  rfl

/-- Factorization `(rrEdmdStep st u v).Kmat = (rrEdmdStep st u v).P * (rrEdmdStep st u v).A`. -/
theorem rrEdmdStep_Kmat_eq_mul {K : ℕ} (st : RREDMDState K) (u v : Fin K → ℝ) :
    (rrEdmdStep st u v).Kmat = (rrEdmdStep st u v).P * (rrEdmdStep st u v).A := by
  rfl

/-- Innovation form of a single `rrEdmdStep` update whenever `st.Kmat = st.P * st.A` and
`st.P.PosDef`. -/
theorem rrEdmdStep_Kmat_eq_innovation {K : ℕ} {st : RREDMDState K}
    (hK : st.Kmat = st.P * st.A) (hP : st.P.PosDef) (u v : Fin K → ℝ) :
    (rrEdmdStep st u v).Kmat =
      st.Kmat + (1 + u ⬝ᵥ (st.P *ᵥ u))⁻¹ • Matrix.vecMulVec (st.P *ᵥ u) (v - st.Kmatᵀ *ᵥ u) := by
  rw [rrEdmdStep_Kmat, sherman_morrison_mul_innovation st.P st.A u v
    (one_add_dot_pos hP u).ne', hK]

/-- Iterated execution of the recursive ridge EDMD algorithm over a stream `(u, v)`. -/
noncomputable def rrEdmdRun {K : ℕ} (u v : ℕ → Fin K → ℝ) (lam : ℝ) : ℕ → RREDMDState K :=
  Nat.rec (rrEdmdInit K lam) fun M st ↦ rrEdmdStep st (u M) (v M)

/-- Definitional formula for `rrEdmdRun`. -/
theorem rrEdmdRun_def {K : ℕ} (u v : ℕ → Fin K → ℝ) (lam : ℝ) :
    rrEdmdRun u v lam =
      Nat.rec (rrEdmdInit K lam) fun M st ↦ rrEdmdStep st (u M) (v M) := by
  rfl

/-- Base step of `rrEdmdRun` at `M = 0`. -/
@[simp, grind =]
theorem rrEdmdRun_zero {K : ℕ} (u v : ℕ → Fin K → ℝ) (lam : ℝ) :
    rrEdmdRun u v lam 0 = rrEdmdInit K lam := by
  rfl

/-- Recursive step of `rrEdmdRun` at `M + 1`. -/
@[simp, grind =]
theorem rrEdmdRun_succ {K : ℕ} (u v : ℕ → Fin K → ℝ) (lam : ℝ) (M : ℕ) :
    rrEdmdRun u v lam (M + 1) = rrEdmdStep (rrEdmdRun u v lam M) (u M) (v M) := by
  rfl

private theorem rrEdmdRun_P_and_A {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam)
    (M : ℕ) :
    (rrEdmdRun u v lam M).P = (batchDampedGram u lam M)⁻¹ ∧
      (rrEdmdRun u v lam M).A = batchCross u v M := by
  induction M with
  | zero =>
    simp only [rrEdmdRun_zero, rrEdmdInit_P, rrEdmdInit_A]
    exact ⟨(inv_batchDampedGram_zero u hlam).symm, (batchCross_zero u v).symm⟩
  | succ M ih =>
    rcases ih with ⟨ihP, ihA⟩
    simp only [rrEdmdRun_succ, rrEdmdStep_P, rrEdmdStep_A, ihP, ihA]
    exact ⟨(inv_batchDampedGram_succ u hlam M).symm, (batchCross_succ u v M).symm⟩

/-- Loop invariant for `(rrEdmdRun u v lam M).P` at every step `M : ℕ`. -/
theorem rrEdmdRun_P {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (rrEdmdRun u v lam M).P = (batchDampedGram u lam M)⁻¹ :=
  (rrEdmdRun_P_and_A u v hlam M).1

/-- Loop invariant for `(rrEdmdRun u v lam M).A` at every step `M : ℕ`. -/
theorem rrEdmdRun_A {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (rrEdmdRun u v lam M).A = batchCross u v M :=
  (rrEdmdRun_P_and_A u v hlam M).2

/-- Loop invariant for `(rrEdmdRun u v lam M).Kmat` at every step `M : ℕ`. -/
theorem rrEdmdRun_Kmat {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (rrEdmdRun u v lam M).Kmat = ridgeKoopman (batchGram u M) (batchCross u v M) lam := by
  cases M with
  | zero =>
    simp [rrEdmdRun_zero, rrEdmdInit_Kmat, batchCross_zero]
  | succ M =>
    rw [rrEdmdRun_succ, rrEdmdStep_Kmat_eq_mul, ← rrEdmdRun_succ,
      rrEdmdRun_P u v hlam (M + 1), rrEdmdRun_A u v hlam (M + 1),
      ridgeKoopman_def, batchDampedGram_def]

/-- Positive definiteness of `(rrEdmdRun u v lam M).P` for all `lam > 0` and all `M : ℕ`. -/
theorem rrEdmdRun_P_posDef {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (rrEdmdRun u v lam M).P.PosDef := by
  rw [rrEdmdRun_P u v hlam M]
  exact (batchDampedGram_posDef u hlam M).inv

/-- **Main correctness theorem for recursive online ridge EDMD.** For every regularization
parameter `lam > 0` and every sample count `M : ℕ`, the streaming state `rrEdmdRun u v lam M`
maintains the exact inverse damped Gram matrix, cross-Gram matrix, positive definiteness of `P`,
exact closed-form ridge Koopman operator, and unique global minimization of
`matrixTikhonovObj`. -/
theorem rrEdmdRun_correct {K : ℕ} (u v : ℕ → Fin K → ℝ) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    (rrEdmdRun u v lam M).P = (batchDampedGram u lam M)⁻¹ ∧
      (rrEdmdRun u v lam M).A = batchCross u v M ∧
      (rrEdmdRun u v lam M).Kmat = ridgeKoopman (batchGram u M) (batchCross u v M) lam ∧
      (rrEdmdRun u v lam M).P.PosDef ∧
      IsLeast (Set.range (matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam))
        (matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam
          (rrEdmdRun u v lam M).Kmat) ∧
      (∀ Kmat : Matrix (Fin K) (Fin K) ℝ,
        matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam Kmat ≤
          matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam
            (rrEdmdRun u v lam M).Kmat →
          Kmat = (rrEdmdRun u v lam M).Kmat) := by
  have hP := rrEdmdRun_P u v hlam M
  have hA := rrEdmdRun_A u v hlam M
  have hK := rrEdmdRun_Kmat u v hlam M
  have hPos := rrEdmdRun_P_posDef u v hlam M
  have hLeast := isLeast_matrixTikhonovObj u v hlam M
  refine ⟨hP, hA, hK, hPos, hK ▸ hLeast, fun Kmat hle ↦ ?_⟩
  rw [hK] at hle ⊢
  have hge : matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam
        (ridgeKoopman (batchGram u M) (batchCross u v M) lam) ≤
      matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix v M) lam Kmat :=
    hLeast.2 ⟨Kmat, rfl⟩
  exact (matrixTikhonovObj_eq_iff u v hlam M Kmat).mp (le_antisymm hle hge)

/-- Specialization of `rrEdmdRun_correct` to streaming trajectory observations `y i = T (x i)`
evaluated through an observable dictionary `Ψ : X → Fin K → ℝ`. -/
theorem rrEdmdRun_discreteTrajectory_correct {X : Type*} {K : ℕ} (T : X → X)
    (Ψ : X → Fin K → ℝ) (x : ℕ → X) {lam : ℝ} (hlam : 0 < lam) (M : ℕ) :
    let u : ℕ → Fin K → ℝ := fun i ↦ Ψ (x i)
    let v : ℕ → Fin K → ℝ := fun i ↦ Ψ (discreteTrajectory T (x i) 1)
    let vK : ℕ → Fin K → ℝ :=
      fun i j ↦ Semigroup.discreteKoopmanOp T (fun z ↦ Ψ z j) (x i)
    (rrEdmdRun u v lam M).Kmat = ridgeKoopman (batchGram u M) (batchCross u vK M) lam ∧
      IsLeast (Set.range (matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix vK M) lam))
        (matrixTikhonovObj (batchDataMatrix u M) (batchDataMatrix vK M) lam
          (rrEdmdRun u v lam M).Kmat) := by
  intro u v vK
  have hK := (rrEdmdRun_correct u v hlam M).2.2.1
  have hLeast := (rrEdmdRun_correct u v hlam M).2.2.2.2.1
  have hv : batchDataMatrix v M = batchDataMatrix vK M :=
    batchDataMatrix_discreteTrajectory_one T Ψ x M
  have hcross : batchCross u v M = batchCross u vK M :=
    batchCross_discreteTrajectory_one T Ψ x M
  refine ⟨?_, ?_⟩
  · simpa only [hcross] using hK
  · simpa only [hv] using hLeast

end OnlineAlgorithm

section Witness

/-- Concrete `Fin 2` streaming witness generated by `cubicRadialContraction` at states `(1, 0)`
and `(1, 1)` with `lam = 1`, verifying underdetermined invertibility at `M = 1`, exact
agreement of `rrEdmdRun` with direct inversion at `M = 0, 1, 2`, and strict global Tikhonov
optimality at `M = 2`. -/
theorem exists_rrEdmdRun_cubicRadialContraction_witness :
    let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then WithLp.toLp 2 ![1, 0] else WithLp.toLp 2 ![1, 1]
    let u : ℕ → Fin 2 → ℝ := fun i ↦ (x i).ofLp
    let v : ℕ → Fin 2 → ℝ := fun i ↦ (cubicRadialContraction (x i)).ofLp
    (¬ IsUnit (batchGram u 1) ∧ (batchDampedGram u 1 1).PosDef) ∧
      ((rrEdmdRun u v 1 0).P = 1 ∧ (rrEdmdRun u v 1 0).Kmat = 0) ∧
      ((rrEdmdRun u v 1 1).P = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1]] ∧
        (rrEdmdRun u v 1 1).Kmat = Matrix.of ![![(1 / 4 : ℝ), 0], ![0, 0]] ∧
        (rrEdmdRun u v 1 1).P = (batchDampedGram u 1 1)⁻¹ ∧
        (rrEdmdRun u v 1 1).Kmat = ridgeKoopman (batchGram u 1) (batchCross u v 1) 1) ∧
      ((rrEdmdRun u v 1 2).P =
          Matrix.of ![![(2 / 5 : ℝ), -(1 / 5)], ![-(1 / 5), (3 / 5)]] ∧
        (rrEdmdRun u v 1 2).Kmat =
          Matrix.of ![![(2 / 5 : ℝ), (1 / 5)], ![(3 / 10), (2 / 5)]] ∧
        (rrEdmdRun u v 1 2).P = (batchDampedGram u 1 2)⁻¹ ∧
        (rrEdmdRun u v 1 2).Kmat = ridgeKoopman (batchGram u 2) (batchCross u v 2) 1) ∧
      (∀ Kmat : Matrix (Fin 2) (Fin 2) ℝ,
        matrixTikhonovObj (batchDataMatrix u 2) (batchDataMatrix v 2) 1
            (rrEdmdRun u v 1 2).Kmat ≤
          matrixTikhonovObj (batchDataMatrix u 2) (batchDataMatrix v 2) 1 Kmat) ∧
      (matrixTikhonovObj (batchDataMatrix u 2) (batchDataMatrix v 2) 1
          (rrEdmdRun u v 1 2).Kmat <
        matrixTikhonovObj (batchDataMatrix u 2) (batchDataMatrix v 2) 1 0) := by
  intro x u v
  have hx0_norm : ‖x 0‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
  have hx1_norm : ‖x 1‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [x]
    norm_num
  have hu0 : u 0 = ![1, 0] := by
    ext j
    fin_cases j <;> simp [u, x]
  have hu1 : u 1 = ![1, 1] := by
    ext j
    fin_cases j <;> simp [u, x]
  have hv0 : v 0 = ![1 / 2, 0] := by
    ext j
    dsimp [v]
    rw [cubicRadialContraction_def, hx0_norm]
    fin_cases j <;> simp [x]
  have hv1 : v 1 = ![1, 1] := by
    ext j
    dsimp [v]
    rw [cubicRadialContraction_def, hx1_norm]
    fin_cases j <;> simp [x]
  have hG1_sing : ¬ IsUnit (batchGram u 1) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (batchGram u 1).det = 0 := by
      rw [Matrix.det_fin_two, batchGram_eq_sum_range, Finset.sum_range_one, hu0]
      simp [Matrix.vecMulVec_apply]
    rw [hdet]
    exact not_isUnit_zero
  have hP0 : (rrEdmdRun u v 1 0).P = 1 := by simp [rrEdmdRun_zero, rrEdmdInit_P]
  have hK0 : (rrEdmdRun u v 1 0).Kmat = 0 := by simp [rrEdmdRun_zero, rrEdmdInit_Kmat]
  have hP1 : (rrEdmdRun u v 1 1).P = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1]] := by
    rw [rrEdmdRun_succ, rrEdmdStep_P, hP0, hu0]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hA1 : (rrEdmdRun u v 1 1).A = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 0]] := by
    rw [rrEdmdRun_succ, rrEdmdStep_A, rrEdmdRun_zero, rrEdmdInit_A, hu0, hv0, zero_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
  have hK1 : (rrEdmdRun u v 1 1).Kmat = Matrix.of ![![(1 / 4 : ℝ), 0], ![0, 0]] := by
    rw [rrEdmdRun_succ, rrEdmdStep_Kmat_eq_mul, ← rrEdmdRun_succ, hP1, hA1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hP2 : (rrEdmdRun u v 1 2).P =
      Matrix.of ![![(2 / 5 : ℝ), -(1 / 5)], ![-(1 / 5), (3 / 5)]] := by
    rw [rrEdmdRun_succ, rrEdmdStep_P, hP1, hu1]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hA2 : (rrEdmdRun u v 1 2).A = Matrix.of ![![(3 / 2 : ℝ), 1], ![1, 1]] := by
    rw [rrEdmdRun_succ, rrEdmdStep_A, hA1, hu1, hv1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    norm_num
  have hK2 : (rrEdmdRun u v 1 2).Kmat =
      Matrix.of ![![(2 / 5 : ℝ), (1 / 5)], ![(3 / 10), (2 / 5)]] := by
    rw [rrEdmdRun_succ, rrEdmdStep_Kmat_eq_mul, ← rrEdmdRun_succ, hP2, hA2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  obtain ⟨hP1', _, hK1', _, _, _⟩ := rrEdmdRun_correct u v zero_lt_one 1
  obtain ⟨hP2', _, hK2', _, hleast2, huniq2⟩ := rrEdmdRun_correct u v zero_lt_one 2
  have hK2_ne_zero : (rrEdmdRun u v 1 2).Kmat ≠ 0 := by
    intro heq
    have h00 := congrFun₂ heq 0 0
    rw [hK2] at h00
    simp at h00
  have hlt :
      matrixTikhonovObj (batchDataMatrix u 2) (batchDataMatrix v 2) 1
          (rrEdmdRun u v 1 2).Kmat <
        matrixTikhonovObj (batchDataMatrix u 2) (batchDataMatrix v 2) 1 0 := by
    refine lt_of_le_of_ne (hleast2.2 ⟨0, rfl⟩) fun heq ↦ ?_
    exact hK2_ne_zero (huniq2 0 (le_of_eq heq.symm)).symm
  exact ⟨⟨hG1_sing, batchDampedGram_posDef u zero_lt_one 1⟩, ⟨hP0, hK0⟩,
    ⟨hP1, hK1, hP1', hK1'⟩, ⟨hP2, hK2, hP2', hK2'⟩,
    fun Kmat ↦ hleast2.2 ⟨Kmat, rfl⟩, hlt⟩

end Witness

end Papers.arxiv_2212_05259
