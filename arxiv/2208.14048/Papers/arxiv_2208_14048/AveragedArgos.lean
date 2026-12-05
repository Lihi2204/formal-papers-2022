module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yang Cao, Pan Wang, Kang Zheng, Xianghu Liang, Dongjie Liu, Mengting Lou, Jing Jin, Qixing Wang,
Dongming Wang, Yongming Huang, Xiaohu You, and Jiangzhou Wang, "Experimental Performance Evaluation
of Cell-free Massive MIMO Systems Using COTS RRU with OTA Reciprocity Calibration and Phase
Synchronization", arXiv:2208.14048 (v1), https://arxiv.org/abs/2208.14048. Original paper copyright
(c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.Order.Monotone.Basic

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaged Argos OTA Reciprocity Calibration and Path-Loss Model (`arXiv:2208.14048`)

This module formalizes the improved (averaged) Argos over-the-air (OTA) reciprocity calibration
algorithm of Section III-B and the large-scale path-loss model of Section III-C from
`Experimental.tex` (`arXiv:2208.14048v1`).

## Main declarations

* `Papers.arxiv_2208_14048.hadamardDiv`, `Papers.arxiv_2208_14048.argosTheta1`,
  `Papers.arxiv_2208_14048.argosTheta2`, `Papers.arxiv_2208_14048.argosTheta1_noiseless_apply`,
  `Papers.arxiv_2208_14048.argosTheta2_noiseless_apply`,
  `Papers.arxiv_2208_14048.argosTheta1_noiseless_eq_outer`,
  `Papers.arxiv_2208_14048.argosTheta2_noiseless_eq_outer`,
  `Papers.arxiv_2208_14048.argosTheta1_noiseless_rank_eq_one`,
  `Papers.arxiv_2208_14048.argosTheta2_noiseless_rank_eq_one`: elementwise quotient matrices
  `Θ₁ = H₁ ⊘ H₂ᵀ` and `Θ₂ = H₂ ⊘ H₁ᵀ`, exact noiseless calibration ratios `c₂ / c₁` and
  `c₁ / c₂`, rank-1 outer-product factorizations, and explicit matrix rank `1`.
* `Papers.arxiv_2208_14048.argosRefCol`, `Papers.arxiv_2208_14048.argosTheta2Hat`,
  `Papers.arxiv_2208_14048.argosStackedMatrix`,
  `Papers.arxiv_2208_14048.argosStackedMatrix_col_eq`,
  `Papers.arxiv_2208_14048.argosStackedMatrix_colMean_eq`,
  `Papers.arxiv_2208_14048.argosStackedMatrix_lastRow_eq_one`,
  `Papers.arxiv_2208_14048.not_argosStackedMatrix_lastCol_eq_one`,
  `Papers.arxiv_2208_14048.not_forall_argosStackedMatrix_lastCol_eq_one`: stacked calibration
  matrix `Θ` for `M = N`, recovery of `(c_{2,N})⁻¹ • c_cal` across every column and column mean,
  proof that the last row is identically `1`, an explicit `2 × 2` complex counterexample refuting
  the literal prose claim that the last column is all ones, and its universal negation.
* `Papers.arxiv_2208_14048.selectAnchorAntenna1`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna2`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna1_spec`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna2_spec`,
  `Papers.arxiv_2208_14048.thresholdTheta1`, `Papers.arxiv_2208_14048.thresholdTheta2`,
  `Papers.arxiv_2208_14048.calibrateTheta1ByAnchor`,
  `Papers.arxiv_2208_14048.calibrateTheta2ByAnchor`,
  `Papers.arxiv_2208_14048.anchor_calibrated_recovery`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna_calibrated_recovery`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna_calibrated_recovery_witness`: minimum-distance
  anchor selection, SNR-threshold zeroing preserving anchor rows `iStar` and `jStar`, exact
  noiseless calibration recovery for general `(M, N)`, and an explicit `(2, 3)` non-vacuity
  witness.
* `Papers.arxiv_2208_14048.largeScaleFading`, `Papers.arxiv_2208_14048.referencePathLossDb`,
  `Papers.arxiv_2208_14048.largeScaleFading_pos`,
  `Papers.arxiv_2208_14048.largeScaleFading_le_two_mul`,
  `Papers.arxiv_2208_14048.largeScaleFading_strictAntiOn`,
  `Papers.arxiv_2208_14048.rpow_ten_referencePathLossDb_div_ten`,
  `Papers.arxiv_2208_14048.prototype_referencePathLossDb`: large-scale fading law `λ(d)`,
  reference path loss `λ̄_dB`, positivity, upper bound `2 * λ̄`, strict antitonicity on
  `[0, ∞)`, exact linear-scale conversion `10 ^ (λ̄_dB / 10)`, and prototype `50.5` dB evaluation.

## Source correspondence

* Section III-B (`Experimental.tex`, , lines 220–243):
  `Papers.arxiv_2208_14048.hadamardDiv`, `Papers.arxiv_2208_14048.argosTheta1`,
  `Papers.arxiv_2208_14048.argosTheta2`, `Papers.arxiv_2208_14048.argosTheta1_noiseless_apply`,
  `Papers.arxiv_2208_14048.argosTheta2_noiseless_apply`,
  `Papers.arxiv_2208_14048.argosTheta1_noiseless_eq_outer`,
  `Papers.arxiv_2208_14048.argosTheta2_noiseless_eq_outer`,
  `Papers.arxiv_2208_14048.argosTheta1_noiseless_rank_eq_one`,
  `Papers.arxiv_2208_14048.argosTheta2_noiseless_rank_eq_one`.
* Section III-B (`Experimental.tex`, , lines 244–256):
  `Papers.arxiv_2208_14048.argosRefCol`, `Papers.arxiv_2208_14048.argosTheta2Hat`,
  `Papers.arxiv_2208_14048.argosStackedMatrix`,
  `Papers.arxiv_2208_14048.argosStackedMatrix_col_eq`,
  `Papers.arxiv_2208_14048.argosStackedMatrix_colMean_eq`,
  `Papers.arxiv_2208_14048.argosStackedMatrix_lastRow_eq_one`,
  `Papers.arxiv_2208_14048.not_argosStackedMatrix_lastCol_eq_one`,
  `Papers.arxiv_2208_14048.not_forall_argosStackedMatrix_lastCol_eq_one`.
* Section III-B (`Experimental.tex`, , lines 259–266):
  `Papers.arxiv_2208_14048.selectAnchorAntenna1`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna2`,
  `Papers.arxiv_2208_14048.thresholdTheta1`, `Papers.arxiv_2208_14048.thresholdTheta2`,
  `Papers.arxiv_2208_14048.calibrateTheta1ByAnchor`,
  `Papers.arxiv_2208_14048.calibrateTheta2ByAnchor`,
  `Papers.arxiv_2208_14048.anchor_calibrated_recovery`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna_calibrated_recovery`,
  `Papers.arxiv_2208_14048.selectAnchorAntenna_calibrated_recovery_witness`.
* Section III-C (`Experimental.tex`, lines 287–292):
  `Papers.arxiv_2208_14048.largeScaleFading`, `Papers.arxiv_2208_14048.referencePathLossDb`,
  `Papers.arxiv_2208_14048.largeScaleFading_pos`,
  `Papers.arxiv_2208_14048.largeScaleFading_le_two_mul`,
  `Papers.arxiv_2208_14048.largeScaleFading_strictAntiOn`,
  `Papers.arxiv_2208_14048.rpow_ten_referencePathLossDb_div_ten`,
  `Papers.arxiv_2208_14048.prototype_referencePathLossDb`.

## Formalization notes

In `Experimental.tex` (`arXiv:2208.14048v1`), Section III-B line 256 states that all columns of `Θ`
equal `c_cal / c_{2,N}` except the last column containing all ones. In fact, every column of `Θ`
(including the last column) equals `c_cal / c_{2,N}`, whereas the last row `Sum.inr ⟨N - 1, hN⟩`
equals `1` identically; see `Papers.arxiv_2208_14048.argosStackedMatrix_lastRow_eq_one` and
`Papers.arxiv_2208_14048.not_argosStackedMatrix_lastCol_eq_one`. In addition, line 265 refers to
calibrating `Θ₂` and `Θ₁` for the `j`th and `i`th rows respectively, whereas row `iStar` indexes
`Θ₂` (`M × N`) and row `jStar` indexes `Θ₁` (`N × M`).
-/

namespace Papers.arxiv_2208_14048

open scoped Matrix

public section

/-! ### Elementwise Quotient Matrices `Θ₁, Θ₂` and Rank-1 Factorization -/

/-- Elementwise (Hadamard) division `A ⊘ B` of two complex matrices of matching dimensions. -/
@[expose] noncomputable def hadamardDiv {m n : Type*} (A B : Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j ↦ A i j / B i j

/-- Definitional equation for `hadamardDiv`. -/
theorem hadamardDiv_def {m n : Type*} (A B : Matrix m n ℂ) :
    hadamardDiv A B = Matrix.of fun i j ↦ A i j / B i j :=
  rfl

/-- Entrywise evaluation of `hadamardDiv`. -/
@[simp]
theorem hadamardDiv_apply {m n : Type*} (A B : Matrix m n ℂ) (i : m) (j : n) :
    hadamardDiv A B i j = A i j / B i j :=
  rfl

/-- First Argos quotient matrix `Θ₁ = H₁ ⊘ H₂ᵀ` of size `N × M` between RRU Group 2 and Group 1. -/
@[expose] noncomputable def argosTheta1 {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N) (Fin M) ℂ :=
  hadamardDiv H1 H2ᵀ

/-- Definitional equation for `argosTheta1`. -/
theorem argosTheta1_def {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) :
    argosTheta1 H1 H2 = hadamardDiv H1 H2ᵀ :=
  rfl

/-- Entrywise evaluation of `argosTheta1`. -/
@[simp]
theorem argosTheta1_apply {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) (j : Fin N) (i : Fin M) :
    argosTheta1 H1 H2 j i = H1 j i / H2 i j :=
  rfl

/-- Second Argos quotient matrix `Θ₂ = H₂ ⊘ H₁ᵀ` of size `M × N` between RRU Group 1 and Group 2. -/
@[expose] noncomputable def argosTheta2 {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M) (Fin N) ℂ :=
  hadamardDiv H2 H1ᵀ

/-- Definitional equation for `argosTheta2`. -/
theorem argosTheta2_def {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) :
    argosTheta2 H1 H2 = hadamardDiv H2 H1ᵀ :=
  rfl

/-- Entrywise evaluation of `argosTheta2`. -/
@[simp]
theorem argosTheta2_apply {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (j : Fin N) :
    argosTheta2 H1 H2 i j = H2 i j / H1 j i :=
  rfl

/-- In the noiseless regime `H₁ = diag(cRx2) * H * diag(cTx1)` and
`H₂ = diag(cRx1) * Hᵀ * diag(cTx2)` with nonzero channel and RF gains, the `(j, i)` entry of
`argosTheta1 H1 H2` equals `c₂(j) / c₁(i)` where `c₁(i) = cRx1(i) / cTx1(i)` and
`c₂(j) = cRx2(j) / cTx2(j)`. -/
theorem argosTheta1_noiseless_apply {M N : ℕ}
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0)
    (j : Fin N) (i : Fin M) :
    let c1 : Fin M → ℂ := fun k ↦ cRx1 k / cTx1 k
    let c2 : Fin N → ℂ := fun k ↦ cRx2 k / cTx2 k
    argosTheta1 H1 H2 j i = c2 j / c1 i := by
  subst hH1 hH2
  have hHji : H j i ≠ 0 := hH j i
  obtain ⟨hcRx1, hcTx1⟩ := hc1 i
  obtain ⟨hcRx2, hcTx2⟩ := hc2 j
  simp only [argosTheta1_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  field_simp

/-- In the noiseless regime `H₁ = diag(cRx2) * H * diag(cTx1)` and
`H₂ = diag(cRx1) * Hᵀ * diag(cTx2)` with nonzero channel and RF gains, the `(i, j)` entry of
`argosTheta2 H1 H2` equals `c₁(i) / c₂(j)` where `c₁(i) = cRx1(i) / cTx1(i)` and
`c₂(j) = cRx2(j) / cTx2(j)`. -/
theorem argosTheta2_noiseless_apply {M N : ℕ}
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0)
    (i : Fin M) (j : Fin N) :
    let c1 : Fin M → ℂ := fun k ↦ cRx1 k / cTx1 k
    let c2 : Fin N → ℂ := fun k ↦ cRx2 k / cTx2 k
    argosTheta2 H1 H2 i j = c1 i / c2 j := by
  subst hH1 hH2
  have hHji : H j i ≠ 0 := hH j i
  obtain ⟨hcRx1, hcTx1⟩ := hc1 i
  obtain ⟨hcRx2, hcTx2⟩ := hc2 j
  simp only [argosTheta2_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  field_simp

/-- In the noiseless regime, `argosTheta1 H1 H2` factors as the rank-1 outer product
`Matrix.replicateCol Unit c2 * Matrix.replicateRow Unit (fun i ↦ (c1 i)⁻¹)`. -/
theorem argosTheta1_noiseless_eq_outer {M N : ℕ}
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) :
    let c1 : Fin M → ℂ := fun k ↦ cRx1 k / cTx1 k
    let c2 : Fin N → ℂ := fun k ↦ cRx2 k / cTx2 k
    argosTheta1 H1 H2 =
      Matrix.replicateCol Unit c2 * Matrix.replicateRow Unit (fun i ↦ (c1 i)⁻¹) := by
  ext j i
  rw [argosTheta1_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 j i]
  simp [Matrix.mul_apply, div_eq_mul_inv]

/-- In the noiseless regime, `argosTheta2 H1 H2` factors as the rank-1 outer product
`Matrix.replicateCol Unit c1 * Matrix.replicateRow Unit (fun j ↦ (c2 j)⁻¹)`. -/
theorem argosTheta2_noiseless_eq_outer {M N : ℕ}
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) :
    let c1 : Fin M → ℂ := fun k ↦ cRx1 k / cTx1 k
    let c2 : Fin N → ℂ := fun k ↦ cRx2 k / cTx2 k
    argosTheta2 H1 H2 =
      Matrix.replicateCol Unit c1 * Matrix.replicateRow Unit (fun j ↦ (c2 j)⁻¹) := by
  ext i j
  rw [argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 i j]
  simp [Matrix.mul_apply, div_eq_mul_inv]

/-- In the noiseless regime with `0 < M` and `0 < N`, `argosTheta1 H1 H2` has matrix rank `1`. -/
theorem argosTheta1_noiseless_rank_eq_one {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) :
    (argosTheta1 H1 H2).rank = 1 := by
  have hle : (argosTheta1 H1 H2).rank ≤ 1 := by
    rw [argosTheta1_noiseless_eq_outer H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq Fintype.card_unit)
  have hge : 1 ≤ (argosTheta1 H1 H2).rank := by
    let i0 : Fin M := ⟨0, hM⟩
    let j0 : Fin N := ⟨0, hN⟩
    let S := (argosTheta1 H1 H2).submatrix (fun _ : Fin 1 ↦ j0) (fun _ : Fin 1 ↦ i0)
    have hdet : S.det ≠ 0 := by
      rw [Matrix.det_fin_one]
      change argosTheta1 H1 H2 j0 i0 ≠ 0
      rw [argosTheta1_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 j0 i0]
      obtain ⟨hcRx1, hcTx1⟩ := hc1 i0
      obtain ⟨hcRx2, hcTx2⟩ := hc2 j0
      exact div_ne_zero (div_ne_zero hcRx2 hcTx2) (div_ne_zero hcRx1 hcTx1)
    have hrank : S.rank = 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    exact hrank ▸ Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hle hge

/-- In the noiseless regime with `0 < M` and `0 < N`, `argosTheta2 H1 H2` has matrix rank `1`. -/
theorem argosTheta2_noiseless_rank_eq_one {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) :
    (argosTheta2 H1 H2).rank = 1 := by
  have hle : (argosTheta2 H1 H2).rank ≤ 1 := by
    rw [argosTheta2_noiseless_eq_outer H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq Fintype.card_unit)
  have hge : 1 ≤ (argosTheta2 H1 H2).rank := by
    let i0 : Fin M := ⟨0, hM⟩
    let j0 : Fin N := ⟨0, hN⟩
    let S := (argosTheta2 H1 H2).submatrix (fun _ : Fin 1 ↦ i0) (fun _ : Fin 1 ↦ j0)
    have hdet : S.det ≠ 0 := by
      rw [Matrix.det_fin_one]
      change argosTheta2 H1 H2 i0 j0 ≠ 0
      rw [argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 i0 j0]
      obtain ⟨hcRx1, hcTx1⟩ := hc1 i0
      obtain ⟨hcRx2, hcTx2⟩ := hc2 j0
      exact div_ne_zero (div_ne_zero hcRx1 hcTx1) (div_ne_zero hcRx2 hcTx2)
    have hrank : S.rank = 1 := by
      simpa using Matrix.rank_of_det_ne_zero hdet
    exact hrank ▸ Matrix.rank_submatrix_le _ _ _
  exact le_antisymm hle hge

/-! ### Stacked Calibration Matrix `Θ`, Column Recovery, and Last-Row vs. Last-Column Discrepancy -/

/-- Reference column vector `ϑ` formed by the last column `⟨N - 1, _⟩` of `argosTheta2 H1 H2`
when `0 < N`. -/
@[expose] noncomputable def argosRefCol {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hN : 0 < N) : Fin M → ℂ :=
  fun i ↦ argosTheta2 H1 H2 i ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩

/-- Definitional equation for `argosRefCol`. -/
theorem argosRefCol_def {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) (hN : 0 < N) :
    argosRefCol H1 H2 hN = fun i ↦ argosTheta2 H1 H2 i ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
  rfl

/-- Entrywise evaluation of `argosRefCol`. -/
@[simp]
theorem argosRefCol_apply {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) (hN : 0 < N) (i : Fin M) :
    argosRefCol H1 H2 hN i = argosTheta2 H1 H2 i ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ :=
  rfl

/-- Column-aligned matrix `Θ̂₂ = Θ₂ * diag(diag(Θ₁))` for equal group sizes `M = N`. -/
@[expose] noncomputable def argosTheta2Hat {N : ℕ}
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  argosTheta2 H1 H2 * Matrix.diagonal (Matrix.diag (argosTheta1 H1 H2))

/-- Definitional equation for `argosTheta2Hat`. -/
theorem argosTheta2Hat_def {N : ℕ} (H1 H2 : Matrix (Fin N) (Fin N) ℂ) :
    argosTheta2Hat H1 H2 = argosTheta2 H1 H2 * Matrix.diagonal (Matrix.diag (argosTheta1 H1 H2)) :=
  rfl

/-- Entrywise evaluation of `argosTheta2Hat`. -/
@[simp]
theorem argosTheta2Hat_apply {N : ℕ} (H1 H2 : Matrix (Fin N) (Fin N) ℂ) (i k : Fin N) :
    argosTheta2Hat H1 H2 i k = argosTheta2 H1 H2 i k * argosTheta1 H1 H2 k k := by
  simp [argosTheta2Hat]

/-- Stacked calibration matrix `Θ = [Θ̂₂; Θ₁] * diag(ϑ)` of size `(N + N) × N` for `0 < N`. -/
@[expose] noncomputable def argosStackedMatrix {N : ℕ}
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ) (hN : 0 < N) :
    Matrix (Fin N ⊕ Fin N) (Fin N) ℂ :=
  Matrix.fromRows (argosTheta2Hat H1 H2) (argosTheta1 H1 H2) *
    Matrix.diagonal (argosRefCol H1 H2 hN)

/-- Definitional equation for `argosStackedMatrix`. -/
theorem argosStackedMatrix_def {N : ℕ} (H1 H2 : Matrix (Fin N) (Fin N) ℂ) (hN : 0 < N) :
    argosStackedMatrix H1 H2 hN =
      Matrix.fromRows (argosTheta2Hat H1 H2) (argosTheta1 H1 H2) *
        Matrix.diagonal (argosRefCol H1 H2 hN) :=
  rfl

/-- Top-block entrywise evaluation of `argosStackedMatrix`. -/
@[simp]
theorem argosStackedMatrix_apply_inl {N : ℕ}
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ) (hN : 0 < N) (i k : Fin N) :
    argosStackedMatrix H1 H2 hN (Sum.inl i) k =
      argosTheta2Hat H1 H2 i k * argosRefCol H1 H2 hN k := by
  simp [argosStackedMatrix]

/-- Bottom-block entrywise evaluation of `argosStackedMatrix`. -/
@[simp]
theorem argosStackedMatrix_apply_inr {N : ℕ}
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ) (hN : 0 < N) (j k : Fin N) :
    argosStackedMatrix H1 H2 hN (Sum.inr j) k =
      argosTheta1 H1 H2 j k * argosRefCol H1 H2 hN k := by
  simp [argosStackedMatrix]

/-- In the noiseless regime with nonzero channel and RF gains, every column `k` of
`argosStackedMatrix H1 H2 hN` (including the last column `k = ⟨N - 1, _⟩`) equals
`(c₂ ⟨N - 1, _⟩)⁻¹ • Sum.elim c₁ c₂`. -/
theorem argosStackedMatrix_col_eq {N : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℂ) (cRx1 cTx1 cRx2 cTx2 : Fin N → ℂ)
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0)
    (k : Fin N) :
    let c1 : Fin N → ℂ := fun i ↦ cRx1 i / cTx1 i
    let c2 : Fin N → ℂ := fun j ↦ cRx2 j / cTx2 j
    (fun r ↦ argosStackedMatrix H1 H2 hN r k) =
      (c2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⁻¹ • Sum.elim c1 c2 := by
  funext r
  obtain ⟨hcRx1k, hcTx1k⟩ := hc1 k
  obtain ⟨hcRx2k, hcTx2k⟩ := hc2 k
  obtain ⟨hcRx2r, hcTx2r⟩ := hc2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  rcases r with i | j
  · simp only [argosStackedMatrix_apply_inl, argosTheta2Hat_apply, argosRefCol_apply,
      Pi.smul_apply, Sum.elim_inl, smul_eq_mul]
    rw [argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 i k,
      argosTheta1_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 k k,
      argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 k
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩]
    dsimp only
    field_simp
  · simp only [argosStackedMatrix_apply_inr, argosRefCol_apply, Pi.smul_apply, Sum.elim_inr,
      smul_eq_mul]
    rw [argosTheta1_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 j k,
      argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 k
        ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩]
    dsimp only
    field_simp

/-- In the noiseless regime with `0 < N`, the column average of `argosStackedMatrix H1 H2 hN`
equals `(c₂ ⟨N - 1, _⟩)⁻¹ • Sum.elim c₁ c₂`. -/
theorem argosStackedMatrix_colMean_eq {N : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℂ) (cRx1 cTx1 cRx2 cTx2 : Fin N → ℂ)
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) :
    let c1 : Fin N → ℂ := fun i ↦ cRx1 i / cTx1 i
    let c2 : Fin N → ℂ := fun j ↦ cRx2 j / cTx2 j
    (fun r ↦ (N : ℂ)⁻¹ * ∑ k : Fin N, argosStackedMatrix H1 H2 hN r k) =
      (c2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⁻¹ • Sum.elim c1 c2 := by
  funext r
  have hcol : ∀ k : Fin N, argosStackedMatrix H1 H2 hN r k =
      ((fun j ↦ cRx2 j / cTx2 j) ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩)⁻¹ *
        Sum.elim (fun i ↦ cRx1 i / cTx1 i) (fun j ↦ cRx2 j / cTx2 j) r := fun k ↦
    congrFun (argosStackedMatrix_col_eq hN H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 k) r
  simp_rw [hcol]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  exact inv_mul_cancel_left₀ hN0 _

/-- In the noiseless regime with `0 < N`, the last row `Sum.inr ⟨N - 1, _⟩` of
`argosStackedMatrix H1 H2 hN` is identically equal to `1`. -/
theorem argosStackedMatrix_lastRow_eq_one {N : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin N) ℂ) (cRx1 cTx1 cRx2 cTx2 : Fin N → ℂ)
    (H1 H2 : Matrix (Fin N) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) :
    (fun k ↦ argosStackedMatrix H1 H2 hN (Sum.inr ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) k) =
      fun _ ↦ (1 : ℂ) := by
  funext k
  let ref : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  have hrow := congrFun
    (argosStackedMatrix_col_eq hN H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 k) (Sum.inr ref)
  simp only [Pi.smul_apply, Sum.elim_inr, smul_eq_mul] at hrow
  obtain ⟨hcRx2, hcTx2⟩ := hc2 ref
  have hc2ref : cRx2 ref / cTx2 ref ≠ 0 := div_ne_zero hcRx2 hcTx2
  rw [hrow, inv_mul_cancel₀ hc2ref]

/-- Explicit `2 × 2` complex counterexample refuting the literal statement that the last column of
`argosStackedMatrix` equals `fun _ ↦ 1`: with non-degenerate complex RF gains and nonzero OTA
channel matrix `H`, the last column is not identically `1` and instead equals
`(c₂ ⟨1, _⟩)⁻¹ • Sum.elim c₁ c₂`. -/
theorem not_argosStackedMatrix_lastCol_eq_one :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (cRx1 cTx1 cRx2 cTx2 : Fin 2 → ℂ),
      (∀ j i, H j i ≠ 0) ∧
      (∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0) ∧
      (∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) ∧
      let H1 := Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1
      let H2 := Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2
      let c1 : Fin 2 → ℂ := fun i ↦ cRx1 i / cTx1 i
      let c2 : Fin 2 → ℂ := fun j ↦ cRx2 j / cTx2 j
      (fun r ↦ argosStackedMatrix H1 H2 (by omega : 0 < 2) r ⟨1, by omega⟩) ≠
        (fun _ ↦ (1 : ℂ)) ∧
      (fun r ↦ argosStackedMatrix H1 H2 (by omega : 0 < 2) r ⟨1, by omega⟩) =
        (c2 ⟨1, by omega⟩)⁻¹ • Sum.elim c1 c2 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun j i : Fin 2 ↦
    if j = 0 then (if i = 0 then 1 + Complex.I else 2)
    else (if i = 0 then 3 - Complex.I else 4 + 2 * Complex.I)
  let cRx1 : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 + Complex.I else 3
  let cTx1 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 1 + Complex.I
  let cRx2 : Fin 2 → ℂ := fun j ↦ if j = 0 then 4 else 1 - Complex.I
  let cTx2 : Fin 2 → ℂ := fun j ↦ if j = 0 then 2 else 1
  have hH : ∀ j i, H j i ≠ 0 := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [H, Complex.ext_iff]
  have hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0 := by
    intro i
    fin_cases i <;> simp [cRx1, cTx1, Complex.ext_iff]
  have hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0 := by
    intro j
    fin_cases j <;> simp [cRx2, cTx2, Complex.ext_iff]
  refine ⟨H, cRx1, cTx1, cRx2, cTx2, hH, hc1, hc2, ?_, ?_⟩
  · intro hEq
    have hcol := argosStackedMatrix_col_eq (by omega : 0 < 2) H cRx1 cTx1 cRx2 cTx2
      (Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
      (Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2) rfl rfl hH hc1 hc2 ⟨1, by omega⟩
    have h0 := congrFun (hEq.symm.trans hcol) (Sum.inl 0)
    simp only [Pi.smul_apply, Sum.elim_inl, smul_eq_mul, Fin.ext_iff, cRx1, cTx1, cRx2, cTx2] at h0
    norm_num at h0
    have h1 : (1 - Complex.I : ℂ) ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      norm_num at hre
    have h2 := congrArg ((1 - Complex.I) * ·) h0
    rw [← mul_assoc, mul_inv_cancel₀ h1, one_mul, mul_one] at h2
    have hre := congrArg Complex.re h2
    norm_num at hre
  · exact argosStackedMatrix_col_eq (by omega : 0 < 2) H cRx1 cTx1 cRx2 cTx2
      (Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
      (Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2) rfl rfl hH hc1 hc2 ⟨1, by omega⟩

/-- Universal negation of the literal prose claim that the last column of `argosStackedMatrix`
is identically `1` for all `0 < N` and nonzero channel and RF-gain inputs. -/
theorem not_forall_argosStackedMatrix_lastCol_eq_one :
    ¬ (∀ (N : ℕ) (hN : 0 < N)
      (H : Matrix (Fin N) (Fin N) ℂ) (cRx1 cTx1 cRx2 cTx2 : Fin N → ℂ),
      (∀ j i, H j i ≠ 0) →
      (∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0) →
      (∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) →
      let H1 := Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1
      let H2 := Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2
      (fun r ↦ argosStackedMatrix H1 H2 hN r ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩) =
        fun _ ↦ (1 : ℂ)) := by
  intro hAll
  obtain ⟨H, cRx1, cTx1, cRx2, cTx2, hH, hc1, hc2, hne, _⟩ :=
    not_argosStackedMatrix_lastCol_eq_one
  exact hne (hAll 2 (by omega) H cRx1 cTx1 cRx2 cTx2 hH hc1 hc2)

/-! ### Distance-Based Anchor Selection and SNR-Thresholded Recovery -/

/-- Selects an anchor antenna `i*` in Group 1 (`0 < M`) minimizing the total distance
`∑ q, d p q` to all antennas in Group 2. -/
@[expose] noncomputable def selectAnchorAntenna1 {M N : ℕ}
    (d : Fin M → Fin N → ℝ) (hM : 0 < M) : Fin M :=
  Classical.choose <|
    Finset.exists_min_image (Finset.univ : Finset (Fin M)) (fun p ↦ ∑ q : Fin N, d p q)
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩

/-- Definitional equation for `selectAnchorAntenna1`. -/
theorem selectAnchorAntenna1_def {M N : ℕ} (d : Fin M → Fin N → ℝ) (hM : 0 < M) :
    selectAnchorAntenna1 d hM =
      Classical.choose
        (Finset.exists_min_image (Finset.univ : Finset (Fin M)) (fun p ↦ ∑ q : Fin N, d p q)
          ⟨⟨0, hM⟩, Finset.mem_univ _⟩) :=
  rfl

/-- When Group 1 has a single antenna (`M = 1`), `selectAnchorAntenna1` returns `0`. -/
@[simp]
theorem selectAnchorAntenna1_one {N : ℕ} (d : Fin 1 → Fin N → ℝ) (hM : 0 < 1) :
    selectAnchorAntenna1 d hM = 0 :=
  Subsingleton.elim _ 0

/-- Optimality specification for `selectAnchorAntenna1`: no Group 1 antenna has smaller total
distance to Group 2. -/
theorem selectAnchorAntenna1_spec {M N : ℕ} (d : Fin M → Fin N → ℝ) (hM : 0 < M) (p : Fin M) :
    ∑ q : Fin N, d (selectAnchorAntenna1 d hM) q ≤ ∑ q : Fin N, d p q :=
  (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ : Finset (Fin M)) (fun p ↦ ∑ q : Fin N, d p q)
      ⟨⟨0, hM⟩, Finset.mem_univ _⟩)).2
    p (Finset.mem_univ p)

/-- Selects an anchor antenna `j*` in Group 2 (`0 < N`) minimizing the total distance
`∑ p, d p q` to all antennas in Group 1. -/
@[expose] noncomputable def selectAnchorAntenna2 {M N : ℕ}
    (d : Fin M → Fin N → ℝ) (hN : 0 < N) : Fin N :=
  Classical.choose <|
    Finset.exists_min_image (Finset.univ : Finset (Fin N)) (fun q ↦ ∑ p : Fin M, d p q)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩

/-- Definitional equation for `selectAnchorAntenna2`. -/
theorem selectAnchorAntenna2_def {M N : ℕ} (d : Fin M → Fin N → ℝ) (hN : 0 < N) :
    selectAnchorAntenna2 d hN =
      Classical.choose
        (Finset.exists_min_image (Finset.univ : Finset (Fin N)) (fun q ↦ ∑ p : Fin M, d p q)
          ⟨⟨0, hN⟩, Finset.mem_univ _⟩) :=
  rfl

/-- When Group 2 has a single antenna (`N = 1`), `selectAnchorAntenna2` returns `0`. -/
@[simp]
theorem selectAnchorAntenna2_one {M : ℕ} (d : Fin M → Fin 1 → ℝ) (hN : 0 < 1) :
    selectAnchorAntenna2 d hN = 0 :=
  Subsingleton.elim _ 0

/-- Optimality specification for `selectAnchorAntenna2`: no Group 2 antenna has smaller total
distance to Group 1. -/
theorem selectAnchorAntenna2_spec {M N : ℕ} (d : Fin M → Fin N → ℝ) (hN : 0 < N) (q : Fin N) :
    ∑ p : Fin M, d p (selectAnchorAntenna2 d hN) ≤ ∑ p : Fin M, d p q :=
  (Classical.choose_spec
    (Finset.exists_min_image (Finset.univ : Finset (Fin N)) (fun q ↦ ∑ p : Fin M, d p q)
      ⟨⟨0, hN⟩, Finset.mem_univ _⟩)).2
    q (Finset.mem_univ q)

/-- Zeroes entries `(q, p)` of `Θ₁` (`N × M`) with `snr p q < γ` and `q ≠ jStar`, leaving row
`jStar` untouched. -/
@[expose] noncomputable def thresholdTheta1 {M N : ℕ} (Θ1 : Matrix (Fin N) (Fin M) ℂ)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (jStar : Fin N) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.of fun q p ↦
    @ite _ (snr p q < γ ∧ q ≠ jStar) (Classical.propDecidable _) 0 (Θ1 q p)

/-- Definitional equation for `thresholdTheta1`. -/
theorem thresholdTheta1_def {M N : ℕ} (Θ1 : Matrix (Fin N) (Fin M) ℂ)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (jStar : Fin N) :
    thresholdTheta1 Θ1 snr γ jStar =
      Matrix.of fun q p ↦
        @ite _ (snr p q < γ ∧ q ≠ jStar) (Classical.propDecidable _) 0 (Θ1 q p) :=
  rfl

/-- Entrywise evaluation of `thresholdTheta1`. -/
@[simp]
theorem thresholdTheta1_apply {M N : ℕ} (Θ1 : Matrix (Fin N) (Fin M) ℂ)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (jStar : Fin N) (q : Fin N) (p : Fin M) :
    thresholdTheta1 Θ1 snr γ jStar q p =
      @ite _ (snr p q < γ ∧ q ≠ jStar) (Classical.propDecidable _) 0 (Θ1 q p) :=
  rfl

/-- Zeroes entries `(p, q)` of `Θ₂` (`M × N`) with `snr p q < γ` and `p ≠ iStar`, leaving row
`iStar` untouched. -/
@[expose] noncomputable def thresholdTheta2 {M N : ℕ} (Θ2 : Matrix (Fin M) (Fin N) ℂ)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (iStar : Fin M) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.of fun p q ↦
    @ite _ (snr p q < γ ∧ p ≠ iStar) (Classical.propDecidable _) 0 (Θ2 p q)

/-- Definitional equation for `thresholdTheta2`. -/
theorem thresholdTheta2_def {M N : ℕ} (Θ2 : Matrix (Fin M) (Fin N) ℂ)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (iStar : Fin M) :
    thresholdTheta2 Θ2 snr γ iStar =
      Matrix.of fun p q ↦
        @ite _ (snr p q < γ ∧ p ≠ iStar) (Classical.propDecidable _) 0 (Θ2 p q) :=
  rfl

/-- Entrywise evaluation of `thresholdTheta2`. -/
@[simp]
theorem thresholdTheta2_apply {M N : ℕ} (Θ2 : Matrix (Fin M) (Fin N) ℂ)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (iStar : Fin M) (p : Fin M) (q : Fin N) :
    thresholdTheta2 Θ2 snr γ iStar p q =
      @ite _ (snr p q < γ ∧ p ≠ iStar) (Classical.propDecidable _) 0 (Θ2 p q) :=
  rfl

/-- Calibrates `Θ₂` (`M × N`) by dividing each column `q` by the preserved anchor entry
`Θ₂ iStar q` and scaling by `Θ₂ iStar ⟨N - 1, hN⟩` so every retained entry in row `p` equals
`c₁(p) / c₂(N)`. -/
@[expose] noncomputable def calibrateTheta2ByAnchor {M N : ℕ} (Θ2 : Matrix (Fin M) (Fin N) ℂ)
    (iStar : Fin M) (hN : 0 < N) : Matrix (Fin M) (Fin N) ℂ :=
  Θ2 iStar ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ •
    (Θ2 * Matrix.diagonal (fun q ↦ (Θ2 iStar q)⁻¹))

/-- Definitional equation for `calibrateTheta2ByAnchor`. -/
theorem calibrateTheta2ByAnchor_def {M N : ℕ} (Θ2 : Matrix (Fin M) (Fin N) ℂ)
    (iStar : Fin M) (hN : 0 < N) :
    calibrateTheta2ByAnchor Θ2 iStar hN =
      Θ2 iStar ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ •
        (Θ2 * Matrix.diagonal (fun q ↦ (Θ2 iStar q)⁻¹)) :=
  rfl

/-- Entrywise evaluation of `calibrateTheta2ByAnchor`. -/
@[simp]
theorem calibrateTheta2ByAnchor_apply {M N : ℕ} (Θ2 : Matrix (Fin M) (Fin N) ℂ)
    (iStar : Fin M) (hN : 0 < N) (p : Fin M) (q : Fin N) :
    calibrateTheta2ByAnchor Θ2 iStar hN p q =
      Θ2 iStar ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ * (Θ2 p q * (Θ2 iStar q)⁻¹) := by
  simp [calibrateTheta2ByAnchor]

/-- Calibrates `Θ₁` (`N × M`) by dividing each column `p` by the preserved anchor entry
`Θ₁ jStar p` and scaling by `Θ₂ iStar ⟨N - 1, hN⟩ / Θ₂ iStar jStar` so every retained entry in row
`q` equals `c₂(q) / c₂(N)`. -/
@[expose] noncomputable def calibrateTheta1ByAnchor {M N : ℕ} (Θ1 : Matrix (Fin N) (Fin M) ℂ)
    (Θ2 : Matrix (Fin M) (Fin N) ℂ) (iStar : Fin M) (jStar : Fin N) (hN : 0 < N) :
    Matrix (Fin N) (Fin M) ℂ :=
  (Θ2 iStar ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ / Θ2 iStar jStar) •
    (Θ1 * Matrix.diagonal (fun p ↦ (Θ1 jStar p)⁻¹))

/-- Definitional equation for `calibrateTheta1ByAnchor`. -/
theorem calibrateTheta1ByAnchor_def {M N : ℕ} (Θ1 : Matrix (Fin N) (Fin M) ℂ)
    (Θ2 : Matrix (Fin M) (Fin N) ℂ) (iStar : Fin M) (jStar : Fin N) (hN : 0 < N) :
    calibrateTheta1ByAnchor Θ1 Θ2 iStar jStar hN =
      (Θ2 iStar ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ / Θ2 iStar jStar) •
        (Θ1 * Matrix.diagonal (fun p ↦ (Θ1 jStar p)⁻¹)) :=
  rfl

/-- Entrywise evaluation of `calibrateTheta1ByAnchor`. -/
@[simp]
theorem calibrateTheta1ByAnchor_apply {M N : ℕ} (Θ1 : Matrix (Fin N) (Fin M) ℂ)
    (Θ2 : Matrix (Fin M) (Fin N) ℂ) (iStar : Fin M) (jStar : Fin N) (hN : 0 < N)
    (q : Fin N) (p : Fin M) :
    calibrateTheta1ByAnchor Θ1 Θ2 iStar jStar hN q p =
      (Θ2 iStar ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ / Θ2 iStar jStar) *
        (Θ1 q p * (Θ1 jStar p)⁻¹) := by
  simp [calibrateTheta1ByAnchor]

/-- Subset of Group 2 antennas `q` retained in row `p` of `thresholdTheta2` (`γ ≤ snr p q` or
`p = iStar`). -/
@[expose] noncomputable def retainedGroup2Antennas {M N : ℕ} (snr : Fin M → Fin N → ℝ)
    (γ : ℝ) (iStar : Fin M) (p : Fin M) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun q ↦ γ ≤ snr p q ∨ p = iStar)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional equation for `retainedGroup2Antennas`. -/
theorem retainedGroup2Antennas_def {M N : ℕ} (snr : Fin M → Fin N → ℝ)
    (γ : ℝ) (iStar : Fin M) (p : Fin M) :
    retainedGroup2Antennas snr γ iStar p =
      @Finset.filter (Fin N) (fun q ↦ γ ≤ snr p q ∨ p = iStar)
        (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  rfl

/-- Membership characterization for `retainedGroup2Antennas`. -/
@[simp]
theorem mem_retainedGroup2Antennas {M N : ℕ} (snr : Fin M → Fin N → ℝ)
    (γ : ℝ) (iStar : Fin M) (p : Fin M) (q : Fin N) :
    q ∈ retainedGroup2Antennas snr γ iStar p ↔ γ ≤ snr p q ∨ p = iStar := by
  classical
  simp [retainedGroup2Antennas]

/-- Subset of Group 1 antennas `p` retained in row `q` of `thresholdTheta1` (`γ ≤ snr p q` or
`q = jStar`). -/
@[expose] noncomputable def retainedGroup1Antennas {M N : ℕ} (snr : Fin M → Fin N → ℝ)
    (γ : ℝ) (jStar : Fin N) (q : Fin N) : Finset (Fin M) :=
  @Finset.filter (Fin M) (fun p ↦ γ ≤ snr p q ∨ q = jStar)
    (fun _ ↦ Classical.propDecidable _) Finset.univ

/-- Definitional equation for `retainedGroup1Antennas`. -/
theorem retainedGroup1Antennas_def {M N : ℕ} (snr : Fin M → Fin N → ℝ)
    (γ : ℝ) (jStar : Fin N) (q : Fin N) :
    retainedGroup1Antennas snr γ jStar q =
      @Finset.filter (Fin M) (fun p ↦ γ ≤ snr p q ∨ q = jStar)
        (fun _ ↦ Classical.propDecidable _) Finset.univ :=
  rfl

/-- Membership characterization for `retainedGroup1Antennas`. -/
@[simp]
theorem mem_retainedGroup1Antennas {M N : ℕ} (snr : Fin M → Fin N → ℝ)
    (γ : ℝ) (jStar : Fin N) (q : Fin N) (p : Fin M) :
    p ∈ retainedGroup1Antennas snr γ jStar q ↔ γ ≤ snr p q ∨ q = jStar := by
  classical
  simp [retainedGroup1Antennas]

/-- For arbitrary group sizes `(M, N)` with `0 < N`, any anchor pair `(iStar, jStar)`, and any
SNR threshold `γ`, thresholding `Θ₁` and `Θ₂` preserves rows `jStar` and `iStar` intact, zeros
sub-threshold non-anchor entries, and calibrating via rows `iStar` and `jStar` recovers
`c₁(p) / c₂(N)` and `c₂(q) / c₂(N)` on every retained entry and every nonempty retained row
average in the noiseless regime. -/
theorem anchor_calibrated_recovery {M N : ℕ} (hN : 0 < N)
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) (iStar : Fin M) (jStar : Fin N) :
    let c1 : Fin M → ℂ := fun p ↦ cRx1 p / cTx1 p
    let c2 : Fin N → ℂ := fun q ↦ cRx2 q / cTx2 q
    let ref : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    let T1 := thresholdTheta1 (argosTheta1 H1 H2) snr γ jStar
    let T2 := thresholdTheta2 (argosTheta2 H1 H2) snr γ iStar
    let C2 := calibrateTheta2ByAnchor T2 iStar hN
    let C1 := calibrateTheta1ByAnchor T1 T2 iStar jStar hN
    (∀ q : Fin N, T2 iStar q = c1 iStar / c2 q) ∧
    (∀ p : Fin M, T1 jStar p = c2 jStar / c1 p) ∧
    (∀ p : Fin M, ∀ q : Fin N, (γ ≤ snr p q ∨ p = iStar) → C2 p q = c1 p / c2 ref) ∧
    (∀ q : Fin N, ∀ p : Fin M, (γ ≤ snr p q ∨ q = jStar) → C1 q p = c2 q / c2 ref) ∧
    (∀ p : Fin M, ∀ q : Fin N, snr p q < γ → p ≠ iStar → C2 p q = 0) ∧
    (∀ q : Fin N, ∀ p : Fin M, snr p q < γ → q ≠ jStar → C1 q p = 0) ∧
    (∀ p : Fin M, (∃ q : Fin N, γ ≤ snr p q ∨ p = iStar) →
      ((retainedGroup2Antennas snr γ iStar p).card : ℂ)⁻¹ *
        ∑ q ∈ retainedGroup2Antennas snr γ iStar p, C2 p q = c1 p / c2 ref) ∧
    (∀ q : Fin N, (∃ p : Fin M, γ ≤ snr p q ∨ q = jStar) →
      ((retainedGroup1Antennas snr γ jStar q).card : ℂ)⁻¹ *
        ∑ p ∈ retainedGroup1Antennas snr γ jStar q, C1 q p = c2 q / c2 ref) := by
  classical
  let c1 : Fin M → ℂ := fun p ↦ cRx1 p / cTx1 p
  let c2 : Fin N → ℂ := fun q ↦ cRx2 q / cTx2 q
  let ref : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
  let T1 := thresholdTheta1 (argosTheta1 H1 H2) snr γ jStar
  let T2 := thresholdTheta2 (argosTheta2 H1 H2) snr γ iStar
  let C2 := calibrateTheta2ByAnchor T2 iStar hN
  let C1 := calibrateTheta1ByAnchor T1 T2 iStar jStar hN
  have hT2_anchor : ∀ q : Fin N, T2 iStar q = c1 iStar / c2 q := by
    intro q
    dsimp only [T2]
    rw [thresholdTheta2_apply, ite_eq_right (fun h ↦ False.elim (h.2 rfl))]
    exact argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 iStar q
  have hT1_anchor : ∀ p : Fin M, T1 jStar p = c2 jStar / c1 p := by
    intro p
    dsimp only [T1]
    rw [thresholdTheta1_apply, ite_eq_right (fun h ↦ False.elim (h.2 rfl))]
    exact argosTheta1_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 jStar p
  have hC2_ret : ∀ p : Fin M, ∀ q : Fin N, (γ ≤ snr p q ∨ p = iStar) → C2 p q = c1 p / c2 ref := by
    intro p q hpq
    have hnot : ¬ (snr p q < γ ∧ p ≠ iStar) := by
      rcases hpq with hle | rfl
      · exact fun ⟨hlt, _⟩ ↦ not_lt_of_ge hle hlt
      · exact fun ⟨_, hne⟩ ↦ hne rfl
    have hT2pq : T2 p q = c1 p / c2 q := by
      dsimp only [T2]
      rw [thresholdTheta2_apply, ite_eq_right hnot]
      exact argosTheta2_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 p q
    obtain ⟨hcRx1i, hcTx1i⟩ := hc1 iStar
    obtain ⟨hcRx2q, hcTx2q⟩ := hc2 q
    obtain ⟨hcRx2r, hcTx2r⟩ := hc2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    dsimp only [C2]
    rw [calibrateTheta2ByAnchor_apply, hT2_anchor ref, hT2_anchor q, hT2pq]
    dsimp only [c1, c2, ref]
    field_simp
  have hC1_ret : ∀ q : Fin N, ∀ p : Fin M, (γ ≤ snr p q ∨ q = jStar) → C1 q p = c2 q / c2 ref := by
    intro q p hqp
    have hnot : ¬ (snr p q < γ ∧ q ≠ jStar) := by
      rcases hqp with hle | rfl
      · exact fun ⟨hlt, _⟩ ↦ not_lt_of_ge hle hlt
      · exact fun ⟨_, hne⟩ ↦ hne rfl
    have hT1qp : T1 q p = c2 q / c1 p := by
      dsimp only [T1]
      rw [thresholdTheta1_apply, ite_eq_right hnot]
      exact argosTheta1_noiseless_apply H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 q p
    obtain ⟨hcRx1i, hcTx1i⟩ := hc1 iStar
    obtain ⟨hcRx1p, hcTx1p⟩ := hc1 p
    obtain ⟨hcRx2j, hcTx2j⟩ := hc2 jStar
    obtain ⟨hcRx2r, hcTx2r⟩ := hc2 ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    dsimp only [C1]
    rw [calibrateTheta1ByAnchor_apply, hT2_anchor ref, hT2_anchor jStar, hT1_anchor p, hT1qp]
    dsimp only [c1, c2, ref]
    field_simp
  refine ⟨hT2_anchor, hT1_anchor, hC2_ret, hC1_ret, ?_, ?_, ?_, ?_⟩
  · intro p q hlt hne
    rw [calibrateTheta2ByAnchor_apply]
    nth_rw 2 [thresholdTheta2_apply]
    rw [ite_eq_left ⟨hlt, hne⟩, zero_mul, mul_zero]
  · intro q p hlt hne
    rw [calibrateTheta1ByAnchor_apply]
    nth_rw 1 [thresholdTheta1_apply]
    rw [ite_eq_left ⟨hlt, hne⟩, zero_mul, mul_zero]
  · intro p ⟨q0, hq0⟩
    have hne : (retainedGroup2Antennas snr γ iStar p).Nonempty :=
      ⟨q0, (mem_retainedGroup2Antennas snr γ iStar p q0).mpr hq0⟩
    have hsum : ∑ q ∈ retainedGroup2Antennas snr γ iStar p, C2 p q =
        ((retainedGroup2Antennas snr γ iStar p).card : ℂ) * (c1 p / c2 ref) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      exact hC2_ret p q ((mem_retainedGroup2Antennas snr γ iStar p q).mp hq)
    rw [hsum]
    have hcard : ((retainedGroup2Antennas snr γ iStar p).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.card_pos.ne'
    exact inv_mul_cancel_left₀ hcard _
  · intro q ⟨p0, hp0⟩
    have hne : (retainedGroup1Antennas snr γ jStar q).Nonempty :=
      ⟨p0, (mem_retainedGroup1Antennas snr γ jStar q p0).mpr hp0⟩
    have hsum : ∑ p ∈ retainedGroup1Antennas snr γ jStar q, C1 q p =
        ((retainedGroup1Antennas snr γ jStar q).card : ℂ) * (c2 q / c2 ref) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      exact hC1_ret q p ((mem_retainedGroup1Antennas snr γ jStar q p).mp hp)
    rw [hsum]
    have hcard : ((retainedGroup1Antennas snr γ jStar q).card : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr hne.card_pos.ne'
    exact inv_mul_cancel_left₀ hcard _

/-- Combined distance-minimizing anchor selection and SNR-thresholded calibration recovery for
arbitrary group sizes `(M, N)` with `0 < M` and `0 < N`: selecting `i* = selectAnchorAntenna1 d hM`
and `j* = selectAnchorAntenna2 d hN` achieves minimal inter-group distance sums and recovers
`c₁(p) / c₂(N)` and `c₂(q) / c₂(N)` across all retained entries and nonempty retained row averages
in the noiseless regime. -/
theorem selectAnchorAntenna_calibrated_recovery {M N : ℕ} (hM : 0 < M) (hN : 0 < N)
    (d : Fin M → Fin N → ℝ)
    (H : Matrix (Fin N) (Fin M) ℂ) (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (hH1 : H1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1)
    (hH2 : H2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2)
    (hH : ∀ j i, H j i ≠ 0)
    (hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0)
    (hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0)
    (snr : Fin M → Fin N → ℝ) (γ : ℝ) :
    let iStar := selectAnchorAntenna1 d hM
    let jStar := selectAnchorAntenna2 d hN
    let c1 : Fin M → ℂ := fun p ↦ cRx1 p / cTx1 p
    let c2 : Fin N → ℂ := fun q ↦ cRx2 q / cTx2 q
    let ref : Fin N := ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩
    let T1 := thresholdTheta1 (argosTheta1 H1 H2) snr γ jStar
    let T2 := thresholdTheta2 (argosTheta2 H1 H2) snr γ iStar
    let C2 := calibrateTheta2ByAnchor T2 iStar hN
    let C1 := calibrateTheta1ByAnchor T1 T2 iStar jStar hN
    (∀ p : Fin M, ∑ q : Fin N, d iStar q ≤ ∑ q : Fin N, d p q) ∧
    (∀ q : Fin N, ∑ p : Fin M, d p jStar ≤ ∑ p : Fin M, d p q) ∧
    (∀ q : Fin N, T2 iStar q = c1 iStar / c2 q) ∧
    (∀ p : Fin M, T1 jStar p = c2 jStar / c1 p) ∧
    (∀ p : Fin M, ∀ q : Fin N, (γ ≤ snr p q ∨ p = iStar) → C2 p q = c1 p / c2 ref) ∧
    (∀ q : Fin N, ∀ p : Fin M, (γ ≤ snr p q ∨ q = jStar) → C1 q p = c2 q / c2 ref) ∧
    (∀ p : Fin M, ∀ q : Fin N, snr p q < γ → p ≠ iStar → C2 p q = 0) ∧
    (∀ q : Fin N, ∀ p : Fin M, snr p q < γ → q ≠ jStar → C1 q p = 0) ∧
    (∀ p : Fin M, (∃ q : Fin N, γ ≤ snr p q ∨ p = iStar) →
      ((retainedGroup2Antennas snr γ iStar p).card : ℂ)⁻¹ *
        ∑ q ∈ retainedGroup2Antennas snr γ iStar p, C2 p q = c1 p / c2 ref) ∧
    (∀ q : Fin N, (∃ p : Fin M, γ ≤ snr p q ∨ q = jStar) →
      ((retainedGroup1Antennas snr γ jStar q).card : ℂ)⁻¹ *
        ∑ p ∈ retainedGroup1Antennas snr γ jStar q, C1 q p = c2 q / c2 ref) :=
  ⟨selectAnchorAntenna1_spec d hM, selectAnchorAntenna2_spec d hN,
    anchor_calibrated_recovery hN H cRx1 cTx1 cRx2 cTx2 H1 H2 hH1 hH2 hH hc1 hc2 snr γ
      (selectAnchorAntenna1 d hM) (selectAnchorAntenna2 d hN)⟩

/-- Explicit non-vacuity witness for `selectAnchorAntenna_calibrated_recovery` with unequal group
sizes `M = 2` and `N = 3`, threshold `γ = 10`, both sub-threshold (`< 10`) and super-threshold
(`≥ 10`) SNR entries, a non-diagonal channel matrix `H : Matrix (Fin 3) (Fin 2) ℂ`, and nonzero
complex RF chains. -/
theorem selectAnchorAntenna_calibrated_recovery_witness :
    ∃ (d : Fin 2 → Fin 3 → ℝ)
      (H : Matrix (Fin 3) (Fin 2) ℂ) (cRx1 cTx1 : Fin 2 → ℂ) (cRx2 cTx2 : Fin 3 → ℂ)
      (snr : Fin 2 → Fin 3 → ℝ),
      (∃ p q, snr p q < 10) ∧
      (∃ p q, (10 : ℝ) ≤ snr p q) ∧
      (H 1 0 ≠ 0 ∧ H 0 1 ≠ 0) ∧
      (∀ j i, H j i ≠ 0) ∧
      (∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0) ∧
      (∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0) ∧
      let H1 := Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1
      let H2 := Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2
      let iStar := selectAnchorAntenna1 d (by omega : 0 < 2)
      let jStar := selectAnchorAntenna2 d (by omega : 0 < 3)
      let c1 : Fin 2 → ℂ := fun p ↦ cRx1 p / cTx1 p
      let c2 : Fin 3 → ℂ := fun q ↦ cRx2 q / cTx2 q
      let ref : Fin 3 := ⟨2, by omega⟩
      let T1 := thresholdTheta1 (argosTheta1 H1 H2) snr 10 jStar
      let T2 := thresholdTheta2 (argosTheta2 H1 H2) snr 10 iStar
      let C2 := calibrateTheta2ByAnchor T2 iStar (by omega : 0 < 3)
      let C1 := calibrateTheta1ByAnchor T1 T2 iStar jStar (by omega : 0 < 3)
      (∃ p q, snr p q < 10 ∧ p ≠ iStar ∧ q ≠ jStar) ∧
      (∀ p : Fin 2, ∑ q : Fin 3, d iStar q ≤ ∑ q : Fin 3, d p q) ∧
      (∀ q : Fin 3, ∑ p : Fin 2, d p jStar ≤ ∑ p : Fin 2, d p q) ∧
      (∀ q : Fin 3, T2 iStar q = c1 iStar / c2 q) ∧
      (∀ p : Fin 2, T1 jStar p = c2 jStar / c1 p) ∧
      (∀ p : Fin 2, ∀ q : Fin 3, ((10 : ℝ) ≤ snr p q ∨ p = iStar) → C2 p q = c1 p / c2 ref) ∧
      (∀ q : Fin 3, ∀ p : Fin 2, ((10 : ℝ) ≤ snr p q ∨ q = jStar) → C1 q p = c2 q / c2 ref) ∧
      (∀ p : Fin 2, ∀ q : Fin 3, snr p q < 10 → p ≠ iStar → C2 p q = 0) ∧
      (∀ q : Fin 3, ∀ p : Fin 2, snr p q < 10 → q ≠ jStar → C1 q p = 0) ∧
      (∀ p : Fin 2, (∃ q : Fin 3, (10 : ℝ) ≤ snr p q ∨ p = iStar) →
        ((retainedGroup2Antennas snr 10 iStar p).card : ℂ)⁻¹ *
          ∑ q ∈ retainedGroup2Antennas snr 10 iStar p, C2 p q = c1 p / c2 ref) ∧
      (∀ q : Fin 3, (∃ p : Fin 2, (10 : ℝ) ≤ snr p q ∨ q = jStar) →
        ((retainedGroup1Antennas snr 10 jStar q).card : ℂ)⁻¹ *
          ∑ p ∈ retainedGroup1Antennas snr 10 jStar q, C1 q p = c2 q / c2 ref) := by
  let d : Fin 2 → Fin 3 → ℝ := fun p q ↦
    if p = 0 then (if q = 0 then 1 else if q = 1 then 2 else 3)
    else (if q = 0 then 4 else if q = 1 then 1 else 5)
  let H : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun j i ↦
    if j = 0 then (if i = 0 then 1 + Complex.I else 2)
    else if j = 1 then (if i = 0 then 3 - Complex.I else 1 + 2 * Complex.I)
    else (if i = 0 then 2 + Complex.I else 4 - Complex.I)
  let cRx1 : Fin 2 → ℂ := fun i ↦ if i = 0 then 2 + Complex.I else 3
  let cTx1 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 else 1 + Complex.I
  let cRx2 : Fin 3 → ℂ := fun j ↦
    if j = 0 then 4 else if j = 1 then 1 - Complex.I else 2 + 3 * Complex.I
  let cTx2 : Fin 3 → ℂ := fun j ↦
    if j = 0 then 2 else if j = 1 then 1 else 1 + Complex.I
  let snr : Fin 2 → Fin 3 → ℝ := fun p q ↦
    if p = 0 then (if q = 0 then 12 else if q = 1 then 8 else 15)
    else (if q = 0 then 6 else if q = 1 then 11 else 9)
  have hH : ∀ j i, H j i ≠ 0 := by
    intro j i
    fin_cases j <;> fin_cases i <;> simp [H, Complex.ext_iff]
  have hc1 : ∀ i, cRx1 i ≠ 0 ∧ cTx1 i ≠ 0 := by
    intro i
    fin_cases i <;> simp [cRx1, cTx1, Complex.ext_iff]
  have hc2 : ∀ j, cRx2 j ≠ 0 ∧ cTx2 j ≠ 0 := by
    intro j
    fin_cases j <;> simp [cRx2, cTx2, Complex.ext_iff]
  have hiStar : selectAnchorAntenna1 d (by omega : 0 < 2) = 0 := by
    have hspec := selectAnchorAntenna1_spec d (by omega : 0 < 2) 0
    have hle : (selectAnchorAntenna1 d (by omega : 0 < 2)).val < 2 :=
      (selectAnchorAntenna1 d (by omega : 0 < 2)).isLt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hle with h0 | h1
    · exact Fin.ext (Nat.lt_one_iff.mp h0)
    · exfalso
      have heq : selectAnchorAntenna1 d (by omega : 0 < 2) = 1 := Fin.ext h1
      rw [heq] at hspec
      simp only [Fin.sum_univ_three, Fin.isValue, d] at hspec
      norm_num at hspec
  have hjStar : selectAnchorAntenna2 d (by omega : 0 < 3) = 1 := by
    have hspec := selectAnchorAntenna2_spec d (by omega : 0 < 3) 1
    by_contra hne
    have h02 : selectAnchorAntenna2 d (by omega : 0 < 3) = 0 ∨
        selectAnchorAntenna2 d (by omega : 0 < 3) = 2 := by
      have hlt := (selectAnchorAntenna2 d (by omega : 0 < 3)).isLt
      have hne1 : (selectAnchorAntenna2 d (by omega : 0 < 3)).val ≠ 1 :=
        fun h ↦ hne (Fin.ext h)
      rcases (by omega : (selectAnchorAntenna2 d (by omega : 0 < 3)).val = 0 ∨
          (selectAnchorAntenna2 d (by omega : 0 < 3)).val = 2) with h0 | h2
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h2)
    rcases h02 with h0 | h2
    · rw [h0] at hspec
      simp only [Fin.sum_univ_two, Fin.isValue, d] at hspec
      norm_num at hspec
    · rw [h2] at hspec
      simp only [Fin.sum_univ_two, Fin.isValue, d] at hspec
      norm_num at hspec
  refine ⟨d, H, cRx1, cTx1, cRx2, cTx2, snr,
    ⟨1, 0, by norm_num [snr]⟩, ⟨0, 0, by norm_num [snr]⟩, ⟨hH 1 0, hH 0 1⟩,
    hH, hc1, hc2, ⟨1, 0, by norm_num [snr], ?_, ?_⟩, ?_⟩
  · rw [hiStar]
    decide
  · rw [hjStar]
    decide
  · exact selectAnchorAntenna_calibrated_recovery (by omega : 0 < 2) (by omega : 0 < 3) d H
      cRx1 cTx1 cRx2 cTx2 _ _ rfl rfl hH hc1 hc2 snr 10

/-! ### Section III-C Large-Scale Path-Loss Model -/

/-- Large-scale fading coefficient `λ(d) = 2 * λ̄ * (1 + ((1 + d) / d₀) ^ α)⁻¹` at distance `d`,
with reference path loss `λ̄`, reference distance `d₀`, and path-loss exponent `α`. -/
@[expose] noncomputable def largeScaleFading (lambdaBar d0 alpha d : ℝ) : ℝ :=
  2 * lambdaBar * (1 + ((1 + d) / d0) ^ alpha)⁻¹

/-- Definitional equation for `largeScaleFading`. -/
theorem largeScaleFading_def (lambdaBar d0 alpha d : ℝ) :
    largeScaleFading lambdaBar d0 alpha d =
      2 * lambdaBar * (1 + ((1 + d) / d0) ^ alpha)⁻¹ :=
  rfl

/-- Large-scale fading vanishes when the reference path loss `λ̄` is zero. -/
@[simp]
theorem largeScaleFading_zero_left (d0 alpha d : ℝ) :
    largeScaleFading 0 d0 alpha d = 0 := by
  simp [largeScaleFading]

/-- Reference-point path loss in decibels:
`λ̄_dB = -34.5 - 20 * log₁₀(d₀) - N_NF - 10 * log₁₀(N_BW) - N₀`. -/
@[expose] noncomputable def referencePathLossDb (d0 nNF nBW n0 : ℝ) : ℝ :=
  -34.5 - 20 * Real.logb 10 d0 - nNF - 10 * Real.logb 10 nBW - n0

/-- Definitional equation for `referencePathLossDb`. -/
theorem referencePathLossDb_def (d0 nNF nBW n0 : ℝ) :
    referencePathLossDb d0 nNF nBW n0 =
      -34.5 - 20 * Real.logb 10 d0 - nNF - 10 * Real.logb 10 nBW - n0 :=
  rfl

/-- Reference path loss in decibels at `d₀ = 1`, `N_NF = 0`, `N_BW = 1`, and `N₀ = 0`. -/
@[simp]
theorem referencePathLossDb_one_zero_one_zero :
    referencePathLossDb 1 0 1 0 = -69 / 2 := by
  norm_num [referencePathLossDb]

/-- Large-scale fading `λ(d)` is strictly positive for positive reference path loss `0 < λ̄`,
positive reference distance `0 < d₀`, and nonnegative distance `0 ≤ d`. -/
theorem largeScaleFading_pos {lambdaBar d0 alpha d : ℝ}
    (hlam : 0 < lambdaBar) (hd0 : 0 < d0) (hd : 0 ≤ d) :
    0 < largeScaleFading lambdaBar d0 alpha d := by
  rw [largeScaleFading_def]
  have hbase : 0 ≤ (1 + d) / d0 := by positivity
  have hpow : 0 ≤ ((1 + d) / d0) ^ alpha := Real.rpow_nonneg hbase alpha
  have hden : 0 < 1 + ((1 + d) / d0) ^ alpha := by linarith
  positivity

/-- Large-scale fading `λ(d)` is bounded above by `2 * λ̄` when `0 ≤ λ̄`, `0 < d₀`, and `0 ≤ d`. -/
theorem largeScaleFading_le_two_mul {lambdaBar d0 alpha d : ℝ}
    (hlam : 0 ≤ lambdaBar) (hd0 : 0 < d0) (hd : 0 ≤ d) :
    largeScaleFading lambdaBar d0 alpha d ≤ 2 * lambdaBar := by
  rw [largeScaleFading_def]
  have hbase : 0 ≤ (1 + d) / d0 := by positivity
  have hpow : 0 ≤ ((1 + d) / d0) ^ alpha := Real.rpow_nonneg hbase alpha
  have hden : 1 ≤ 1 + ((1 + d) / d0) ^ alpha := by linarith
  have hinv : (1 + ((1 + d) / d0) ^ alpha)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
  calc
    2 * lambdaBar * (1 + ((1 + d) / d0) ^ alpha)⁻¹ ≤ 2 * lambdaBar * 1 :=
      mul_le_mul_of_nonneg_left hinv (by linarith)
    _ = 2 * lambdaBar := mul_one _

/-- Large-scale fading `d ↦ λ(d)` is strictly decreasing on `[0, ∞)` whenever `0 < λ̄`, `0 < d₀`,
and `0 < α`. -/
theorem largeScaleFading_strictAntiOn {lambdaBar d0 alpha : ℝ}
    (hlam : 0 < lambdaBar) (hd0 : 0 < d0) (halpha : 0 < alpha) :
    StrictAntiOn (largeScaleFading lambdaBar d0 alpha) (Set.Ici 0) := by
  intro d₁ hd₁ d₂ hd₂ hd₁₂
  rw [Set.mem_Ici] at hd₁ hd₂
  rw [largeScaleFading_def, largeScaleFading_def]
  have hbase₁ : 0 < (1 + d₁) / d0 := by positivity
  have hbase_lt : (1 + d₁) / d0 < (1 + d₂) / d0 := by
    exact div_lt_div_of_pos_right (by linarith) hd0
  have hpow_lt : ((1 + d₁) / d0) ^ alpha < ((1 + d₂) / d0) ^ alpha :=
    Real.rpow_lt_rpow hbase₁.le hbase_lt halpha
  have hden₁ : 0 < 1 + ((1 + d₁) / d0) ^ alpha := by
    have hpow₁ : 0 < ((1 + d₁) / d0) ^ alpha := Real.rpow_pos_of_pos hbase₁ alpha
    linarith
  have hinv_lt : (1 + ((1 + d₂) / d0) ^ alpha)⁻¹ < (1 + ((1 + d₁) / d0) ^ alpha)⁻¹ :=
    inv_strictAnti₀ hden₁ (by linarith)
  exact mul_lt_mul_of_pos_left hinv_lt (by linarith)

/-- Linear-scale conversion of the reference path loss `10 ^ (λ̄_dB / 10)` for positive reference
distance `0 < d₀` and positive system bandwidth `0 < N_BW`. -/
theorem rpow_ten_referencePathLossDb_div_ten {d0 nNF nBW n0 : ℝ}
    (hd0 : 0 < d0) (hnBW : 0 < nBW) :
    (10 : ℝ) ^ (referencePathLossDb d0 nNF nBW n0 / 10) =
      (10 : ℝ) ^ ((-34.5 - nNF - n0) / 10) / (d0 ^ 2 * nBW) := by
  rw [referencePathLossDb_def]
  have hexp :
      (-34.5 - 20 * Real.logb 10 d0 - nNF - 10 * Real.logb 10 nBW - n0) / 10 =
        (-34.5 - nNF - n0) / 10 + (-(2 * Real.logb 10 d0) + -Real.logb 10 nBW) := by
    ring
  rw [hexp, Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
  rw [Real.rpow_neg (by norm_num), Real.rpow_neg (by norm_num)]
  rw [show 2 * Real.logb 10 d0 = Real.logb 10 d0 * 2 by ring, Real.rpow_mul (by norm_num)]
  rw [Real.rpow_logb (by norm_num) (by norm_num) hd0,
    Real.rpow_logb (by norm_num) (by norm_num) hnBW]
  norm_num
  ring

/-- Reference path loss in decibels for the Section III-C prototype parameters (`d₀ = 10 m`,
`N_NF = 9 dB`, `N_BW = 1 MHz = 10^6 Hz`, `N₀ = -174 dBm/Hz`) evaluates to `50.5` dB. -/
theorem prototype_referencePathLossDb :
    referencePathLossDb 10 9 (10 ^ 6) (-174) = 101 / 2 := by
  rw [referencePathLossDb_def, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

end

end Papers.arxiv_2208_14048
