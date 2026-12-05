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

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Matrix.PosDef

/-!
# Total Least-Squares Over-the-Air Reciprocity Calibration

Formalization of Section III-A (TLS calibration algorithm) of Yang Cao, Pan Wang, Kang Zheng,
Xianghu Liang, Dongjie Liu, Mengting Lou, Jing Jin, Qixing Wang, Dongming Wang, Yongming Huang,
Xiaohu You, and Jiangzhou Wang, *Experimental Performance Evaluation of Cell-free Massive MIMO
Systems Using COTS RRU with OTA Reciprocity Calibration and Phase Synchronization*
(`Experimental.tex`, `arXiv:2208.14048v1`).

## Main declarations

- `Papers.arxiv_2208_14048.forwardChannel`, `Papers.arxiv_2208_14048.reverseChannel`,
  `Papers.arxiv_2208_14048.calibVector`,
  `Papers.arxiv_2208_14048.forwardChannel_mul_diagonal_calibVector`: bidirectional RRU-group
  channel model with diagonal RF mismatch matrices and the noiseless reciprocity relation.
- `Papers.arxiv_2208_14048.tlsObjective`,
  `Papers.arxiv_2208_14048.tlsObjective_eq_frobenius_norm_sq`,
  `Papers.arxiv_2208_14048.tls_trace_term1`, `Papers.arxiv_2208_14048.tls_trace_term2`,
  `Papers.arxiv_2208_14048.tls_trace_term3`, `Papers.arxiv_2208_14048.tls_trace_term4`:
  Frobenius-norm TLS objective and its four trace identities.
- `Papers.arxiv_2208_14048.tlsMatrix`, `Papers.arxiv_2208_14048.tlsMatrix_isHermitian`,
  `Papers.arxiv_2208_14048.tlsMatrix_isPosSemidef`,
  `Papers.arxiv_2208_14048.tlsObjective_eq_quadraticForm`: block-Hermitian positive-semidefinite
  matrix formulation of the TLS quadratic form.
- `Papers.arxiv_2208_14048.tlsObjective_eq_zero_of_reciprocity`,
  `Papers.arxiv_2208_14048.tlsMatrix_mulVec_eq_zero_of_reciprocity`,
  `Papers.arxiv_2208_14048.tlsObjective_min_eigenvalue_optimal`,
  `Papers.arxiv_2208_14048.tlsMatrix_min_eigenvector`: noiseless nullspace property,
  general Rayleigh-quotient optimality via the minimum eigenvalue, and explicit minimum-eigenvalue
  eigenvector equation.
- `Papers.arxiv_2208_14048.witnessChannel`, `Papers.arxiv_2208_14048.witness_nontrivial_setup`,
  `Papers.arxiv_2208_14048.witness_tls_optimality`: concrete non-diagonal `2 × 2` complex
  witness with nontrivial RF mismatches.

## Source correspondence

Corresponds to Section III-A of `Experimental.tex`
(`arXiv:2208.14048v1`, lines 149–218):

- –: `forwardChannel`, `reverseChannel`, `calibVector`,
  `forwardChannel_mul_diagonal_calibVector`.
-  and trace expansion: `tlsObjective`,
  `tlsObjective_eq_frobenius_norm_sq`, `tlsObjective_eq_trace`, `tls_trace_term1`,
  `tls_trace_term2`, `tls_trace_term3`, `tls_trace_term4`.
- Block-Hermitian matrix and : `tlsMatrix`, `tlsMatrix_isHermitian`,
  `tlsMatrix_isPosSemidef`, `tlsObjective_eq_quadraticForm`,
  `tlsObjective_eq_zero_of_reciprocity`, `tlsMatrix_mulVec_eq_zero_of_reciprocity`,
  `tlsObjective_min_eigenvalue_optimal`, `tlsMatrix_min_eigenvector`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2208_14048

open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace

/-! ### Part 1: Bidirectional Channel Model and Reciprocity -/

/-- Forward effective channel matrix
$\mathbf{H}_1 = \mathbf{C}_{\mathrm{rx},2} \mathbf{H} \mathbf{C}_{\mathrm{tx},1}$
from Group 1 ($M$ antennas) to Group 2 ($N$ antennas). -/
@[expose] def forwardChannel {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx2 : Fin N → ℂ) (cTx1 : Fin M → ℂ) : Matrix (Fin N) (Fin M) ℂ :=
  Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1

/-- Definitional unfolding lemma for `forwardChannel`. -/
lemma forwardChannel_def {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx2 : Fin N → ℂ) (cTx1 : Fin M → ℂ) :
    forwardChannel H cRx2 cTx1 = Matrix.diagonal cRx2 * H * Matrix.diagonal cTx1 :=
  rfl

/-- Entrywise evaluation of `forwardChannel`. -/
@[simp]
theorem forwardChannel_apply {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx2 : Fin N → ℂ) (cTx1 : Fin M → ℂ) (j : Fin N) (i : Fin M) :
    forwardChannel H cRx2 cTx1 j i = cRx2 j * H j i * cTx1 i := by
  simp [forwardChannel]

/-- Reverse effective channel matrix
$\mathbf{H}_2 = \mathbf{C}_{\mathrm{rx},1} \mathbf{H}^{\mathrm{T}} \mathbf{C}_{\mathrm{tx},2}$
from Group 2 ($N$ antennas) to Group 1 ($M$ antennas). -/
@[expose] def reverseChannel {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx1 : Fin M → ℂ) (cTx2 : Fin N → ℂ) : Matrix (Fin M) (Fin N) ℂ :=
  Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2

/-- Definitional unfolding lemma for `reverseChannel`. -/
lemma reverseChannel_def {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx1 : Fin M → ℂ) (cTx2 : Fin N → ℂ) :
    reverseChannel H cRx1 cTx2 = Matrix.diagonal cRx1 * Hᵀ * Matrix.diagonal cTx2 :=
  rfl

/-- Entrywise evaluation of `reverseChannel`. -/
@[simp]
theorem reverseChannel_apply {M N : ℕ} (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx1 : Fin M → ℂ) (cTx2 : Fin N → ℂ) (i : Fin M) (j : Fin N) :
    reverseChannel H cRx1 cTx2 i j = cRx1 i * H j i * cTx2 j := by
  simp [reverseChannel]

/-- Per-antenna reciprocity calibration vector $c_{\mathrm{rx}} / c_{\mathrm{tx}}$
for a group of $K$ antennas. -/
@[expose] noncomputable def calibVector {K : ℕ} (cRx cTx : Fin K → ℂ) : Fin K → ℂ :=
  fun i ↦ cRx i / cTx i

/-- Definitional unfolding lemma for `calibVector`. -/
lemma calibVector_def {K : ℕ} (cRx cTx : Fin K → ℂ) :
    calibVector cRx cTx = fun i ↦ cRx i / cTx i :=
  rfl

/-- Entrywise evaluation of `calibVector`. -/
@[simp]
theorem calibVector_apply {K : ℕ} (cRx cTx : Fin K → ℂ) (i : Fin K) :
    calibVector cRx cTx i = cRx i / cTx i :=
  rfl

/-- Noiseless bidirectional reciprocity equation
$\mathbf{H}_1 \mathbf{C}_1 = \mathbf{C}_2 \mathbf{H}_2^{\mathrm{T}}$
for diagonal calibration matrices
$\mathbf{C}_1 = \mathrm{diag}(c_{\mathrm{rx},1} / c_{\mathrm{tx},1})$ and
$\mathbf{C}_2 = \mathrm{diag}(c_{\mathrm{rx},2} / c_{\mathrm{tx},2})$ when all transmit
mismatch coefficients are nonzero. -/
theorem forwardChannel_mul_diagonal_calibVector {M N : ℕ}
    (H : Matrix (Fin N) (Fin M) ℂ)
    (cRx1 cTx1 : Fin M → ℂ) (cRx2 cTx2 : Fin N → ℂ)
    (hTx1 : ∀ i, cTx1 i ≠ 0) (hTx2 : ∀ j, cTx2 j ≠ 0) :
    forwardChannel H cRx2 cTx1 * Matrix.diagonal (calibVector cRx1 cTx1) =
      Matrix.diagonal (calibVector cRx2 cTx2) * (reverseChannel H cRx1 cTx2)ᵀ := by
  ext j i
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    forwardChannel_apply, reverseChannel_apply, calibVector_apply]
  field_simp [hTx1 i, hTx2 j]

/-! ### Part 2: Frobenius-Norm Objective and Block-Hermitian Quadratic Form -/

/-- Total least-squares reciprocity calibration objective
$\|\mathbf{H}_1 \mathrm{diag}(\mathbf{c}_1)
  - \mathrm{diag}(\mathbf{c}_2) \mathbf{H}_2^{\mathrm{T}}\|_F^2$. -/
@[expose] noncomputable def tlsObjective {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) : ℝ :=
  ∑ j : Fin N, ∑ i : Fin M,
    ‖(H1 * Matrix.diagonal c1 - Matrix.diagonal c2 * H2ᵀ) j i‖ ^ 2

/-- Definitional unfolding lemma for `tlsObjective`. -/
lemma tlsObjective_def {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    tlsObjective H1 H2 c1 c2 =
      ∑ j : Fin N, ∑ i : Fin M,
        ‖(H1 * Matrix.diagonal c1 - Matrix.diagonal c2 * H2ᵀ) j i‖ ^ 2 :=
  rfl

/-- Evaluating `tlsObjective` at zero calibration vectors yields zero. -/
@[simp]
theorem tlsObjective_zero {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    tlsObjective H1 H2 0 0 = 0 := by
  simp [tlsObjective]

/-- The total least-squares calibration objective is nonnegative. -/
theorem tlsObjective_nonneg {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    0 ≤ tlsObjective H1 H2 c1 c2 :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Equivalence between `tlsObjective` and the squared Frobenius norm of
$\mathbf{H}_1 \mathrm{diag}(\mathbf{c}_1)
  - \mathrm{diag}(\mathbf{c}_2) \mathbf{H}_2^{\mathrm{T}}$. -/
theorem tlsObjective_eq_frobenius_norm_sq {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    tlsObjective H1 H2 c1 c2 =
      ‖H1 * Matrix.diagonal c1 - Matrix.diagonal c2 * H2ᵀ‖ ^ 2 := by
  rw [tlsObjective_def, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  have hNonneg : 0 ≤ ∑ j : Fin N, ∑ i : Fin M,
      ‖(H1 * Matrix.diagonal c1 - Matrix.diagonal c2 * H2ᵀ) j i‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [Real.sq_sqrt hNonneg]
  simp

/-- First trace identity in the expansion of the squared Frobenius norm:
$\mathrm{Tr}(\mathbf{C}_1^{\mathrm{H}} \mathbf{H}_1^{\mathrm{H}} \mathbf{H}_1 \mathbf{C}_1)
= \mathbf{c}_1^{\mathrm{H}}
  \mathrm{diag}(\mathrm{diag}(\mathbf{H}_1^{\mathrm{H}} \mathbf{H}_1)) \mathbf{c}_1$. -/
theorem tls_trace_term1 {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ) (c1 : Fin M → ℂ) :
    Matrix.trace ((Matrix.diagonal c1)ᴴ * H1ᴴ * H1 * Matrix.diagonal c1) =
      star c1 ⬝ᵥ (Matrix.diagonal (Matrix.diag (H1ᴴ * H1)) *ᵥ c1) := by
  rw [Matrix.diagonal_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_assoc (Matrix.diagonal (star c1)), Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  ring

/-- Second trace identity in the expansion of the squared Frobenius norm:
$\mathrm{Tr}(\mathbf{C}_2 \mathbf{H}_2^{\mathrm{T}} \mathbf{H}_2^{*} \mathbf{C}_2^{\mathrm{H}})
= \mathbf{c}_2^{\mathrm{H}}
  \mathrm{diag}(\mathrm{diag}(\mathbf{H}_2^{\mathrm{H}} \mathbf{H}_2)) \mathbf{c}_2$. -/
theorem tls_trace_term2 {M N : ℕ} (H2 : Matrix (Fin M) (Fin N) ℂ) (c2 : Fin N → ℂ) :
    Matrix.trace (Matrix.diagonal c2 * H2ᵀ * H2.map star * (Matrix.diagonal c2)ᴴ) =
      star c2 ⬝ᵥ (Matrix.diagonal (Matrix.diag (H2ᴴ * H2)) *ᵥ c2) := by
  rw [Matrix.diagonal_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_assoc (Matrix.diagonal c2), Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    Matrix.conjTranspose_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Third trace identity in the expansion of the squared Frobenius norm:
$\mathrm{Tr}(\mathbf{C}_2 \mathbf{H}_2^{\mathrm{T}}
  \mathbf{C}_1^{\mathrm{H}} \mathbf{H}_1^{\mathrm{H}})
= \mathbf{c}_1^{\mathrm{H}} (\mathbf{H}_1^{\mathrm{H}} \odot \mathbf{H}_2) \mathbf{c}_2$. -/
theorem tls_trace_term3 {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    Matrix.trace (Matrix.diagonal c2 * H2ᵀ * (Matrix.diagonal c1)ᴴ * H1ᴴ) =
      star c1 ⬝ᵥ ((H1ᴴ ⊙ H2) *ᵥ c2) := by
  rw [Matrix.diagonal_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec, Matrix.hadamard_apply]
  conv_lhs =>
    arg 2
    ext j
    rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.conjTranspose_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fourth trace identity in the expansion of the squared Frobenius norm:
$\mathrm{Tr}(\mathbf{H}_1 \mathbf{C}_1 \mathbf{H}_2^{*} \mathbf{C}_2^{\mathrm{H}})
= \mathbf{c}_2^{\mathrm{H}} (\mathbf{H}_2^{\mathrm{H}} \odot \mathbf{H}_1) \mathbf{c}_1$. -/
theorem tls_trace_term4 {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    Matrix.trace (H1 * Matrix.diagonal c1 * H2.map star * (Matrix.diagonal c2)ᴴ) =
      star c2 ⬝ᵥ ((H2ᴴ ⊙ H1) *ᵥ c1) := by
  rw [Matrix.diagonal_conjTranspose]
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mulVec, Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.conjTranspose_apply]
  simp only [Pi.star_apply]
  ring

/-- Trace expansion of the complexified TLS objective
$J(\mathbf{c}_1, \mathbf{c}_2) =
  \mathrm{Tr}(\mathbf{C}_1^{\mathrm{H}} \mathbf{H}_1^{\mathrm{H}} \mathbf{H}_1 \mathbf{C}_1)
  + \mathrm{Tr}(\mathbf{C}_2 \mathbf{H}_2^{\mathrm{T}} \mathbf{H}_2^{*} \mathbf{C}_2^{\mathrm{H}})
  - \mathrm{Tr}(\mathbf{C}_2 \mathbf{H}_2^{\mathrm{T}}
      \mathbf{C}_1^{\mathrm{H}} \mathbf{H}_1^{\mathrm{H}})
  - \mathrm{Tr}(\mathbf{H}_1 \mathbf{C}_1 \mathbf{H}_2^{*} \mathbf{C}_2^{\mathrm{H}})$. -/
theorem tlsObjective_eq_trace {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    ((tlsObjective H1 H2 c1 c2 : ℝ) : ℂ) =
      Matrix.trace ((Matrix.diagonal c1)ᴴ * H1ᴴ * H1 * Matrix.diagonal c1) +
        Matrix.trace (Matrix.diagonal c2 * H2ᵀ * H2.map star * (Matrix.diagonal c2)ᴴ) -
        Matrix.trace (Matrix.diagonal c2 * H2ᵀ * (Matrix.diagonal c1)ᴴ * H1ᴴ) -
        Matrix.trace (H1 * Matrix.diagonal c1 * H2.map star * (Matrix.diagonal c2)ᴴ) := by
  set D : Matrix (Fin N) (Fin M) ℂ := H1 * Matrix.diagonal c1 - Matrix.diagonal c2 * H2ᵀ
  have hObjTrace : ((tlsObjective H1 H2 c1 c2 : ℝ) : ℂ) = Matrix.trace (Dᴴ * D) := by
    rw [tlsObjective_def, Complex.ofReal_sum]
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hNorm : ((‖D j i‖ ^ 2 : ℝ) : ℂ) = star (D j i) * D j i := by
      rw [← Complex.normSq_eq_norm_sq, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.normSq_eq_norm_sq]
    simpa [D] using hNorm
  have hDH : Dᴴ = (Matrix.diagonal c1)ᴴ * H1ᴴ - H2.map star * (Matrix.diagonal c2)ᴴ := by
    simp only [D, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
    rfl
  have hExpand : Dᴴ * D =
      (Matrix.diagonal c1)ᴴ * H1ᴴ * H1 * Matrix.diagonal c1 -
      (Matrix.diagonal c1)ᴴ * H1ᴴ * (Matrix.diagonal c2 * H2ᵀ) -
      H2.map star * (Matrix.diagonal c2)ᴴ * (H1 * Matrix.diagonal c1) +
      H2.map star * (Matrix.diagonal c2)ᴴ * (Matrix.diagonal c2 * H2ᵀ) := by
    rw [hDH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    simp only [Matrix.mul_assoc]
    abel
  have hT2 : Matrix.trace (H2.map star * (Matrix.diagonal c2)ᴴ * (Matrix.diagonal c2 * H2ᵀ)) =
      Matrix.trace (Matrix.diagonal c2 * H2ᵀ * H2.map star * (Matrix.diagonal c2)ᴴ) := by
    rw [Matrix.trace_mul_comm (H2.map star * (Matrix.diagonal c2)ᴴ) (Matrix.diagonal c2 * H2ᵀ),
      Matrix.mul_assoc (Matrix.diagonal c2 * H2ᵀ) (H2.map star)]
  have hT3 : Matrix.trace ((Matrix.diagonal c1)ᴴ * H1ᴴ * (Matrix.diagonal c2 * H2ᵀ)) =
      Matrix.trace (Matrix.diagonal c2 * H2ᵀ * (Matrix.diagonal c1)ᴴ * H1ᴴ) := by
    rw [Matrix.trace_mul_comm ((Matrix.diagonal c1)ᴴ * H1ᴴ) (Matrix.diagonal c2 * H2ᵀ),
      Matrix.mul_assoc (Matrix.diagonal c2 * H2ᵀ) (Matrix.diagonal c1)ᴴ]
  have hT4 : Matrix.trace (H2.map star * (Matrix.diagonal c2)ᴴ * (H1 * Matrix.diagonal c1)) =
      Matrix.trace (H1 * Matrix.diagonal c1 * H2.map star * (Matrix.diagonal c2)ᴴ) := by
    rw [Matrix.trace_mul_comm (H2.map star * (Matrix.diagonal c2)ᴴ) (H1 * Matrix.diagonal c1),
      Matrix.mul_assoc (H1 * Matrix.diagonal c1) (H2.map star)]
  rw [hObjTrace, hExpand]
  simp only [Matrix.trace_add, Matrix.trace_sub, hT2, hT3, hT4]
  ring

/-- Block-Hermitian matrix $\mathbf{A}$ representing the TLS quadratic form
$J(\mathbf{c}_1, \mathbf{c}_2)
  = \mathbf{c}_{\mathrm{cal}}^{\mathrm{H}} \mathbf{A} \mathbf{c}_{\mathrm{cal}}$
for $\mathbf{c}_{\mathrm{cal}}
  = [\mathbf{c}_1^{\mathrm{T}}, \mathbf{c}_2^{\mathrm{T}}]^{\mathrm{T}}$. -/
@[expose] def tlsMatrix {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
  Matrix.fromBlocks
    (Matrix.diagonal (Matrix.diag (H1ᴴ * H1)))
    (-(H2 ⊙ H1ᴴ))
    (-(H1 ⊙ H2ᴴ))
    (Matrix.diagonal (Matrix.diag (H2ᴴ * H2)))

/-- Definitional unfolding lemma for `tlsMatrix`. -/
lemma tlsMatrix_def {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    tlsMatrix H1 H2 =
      Matrix.fromBlocks
        (Matrix.diagonal (Matrix.diag (H1ᴴ * H1)))
        (-(H2 ⊙ H1ᴴ))
        (-(H1 ⊙ H2ᴴ))
        (Matrix.diagonal (Matrix.diag (H2ᴴ * H2))) :=
  rfl

/-- Top-left diagonal block of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_toBlocks₁₁ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    (tlsMatrix H1 H2).toBlocks₁₁ = Matrix.diagonal (Matrix.diag (H1ᴴ * H1)) :=
  rfl

/-- Top-right off-diagonal block of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_toBlocks₁₂ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    (tlsMatrix H1 H2).toBlocks₁₂ = -(H2 ⊙ H1ᴴ) :=
  rfl

/-- Bottom-left off-diagonal block of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_toBlocks₂₁ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    (tlsMatrix H1 H2).toBlocks₂₁ = -(H1 ⊙ H2ᴴ) :=
  rfl

/-- Bottom-right diagonal block of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_toBlocks₂₂ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    (tlsMatrix H1 H2).toBlocks₂₂ = Matrix.diagonal (Matrix.diag (H2ᴴ * H2)) :=
  rfl

/-- Top-left block entry evaluation of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_apply₁₁ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (i j : Fin M) :
    tlsMatrix H1 H2 (Sum.inl i) (Sum.inl j) =
      Matrix.diagonal (Matrix.diag (H1ᴴ * H1)) i j :=
  rfl

/-- Top-right block entry evaluation of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_apply₁₂ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (i : Fin M) (j : Fin N) :
    tlsMatrix H1 H2 (Sum.inl i) (Sum.inr j) = -(H2 i j * star (H1 j i)) :=
  rfl

/-- Bottom-left block entry evaluation of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_apply₂₁ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (i : Fin N) (j : Fin M) :
    tlsMatrix H1 H2 (Sum.inr i) (Sum.inl j) = -(H1 i j * star (H2 j i)) :=
  rfl

/-- Bottom-right block entry evaluation of `tlsMatrix`. -/
@[simp]
theorem tlsMatrix_apply₂₂ {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) (i j : Fin N) :
    tlsMatrix H1 H2 (Sum.inr i) (Sum.inr j) =
      Matrix.diagonal (Matrix.diag (H2ᴴ * H2)) i j :=
  rfl

/-- The block TLS matrix `tlsMatrix H1 H2` is Hermitian. -/
theorem tlsMatrix_isHermitian {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    (tlsMatrix H1 H2).IsHermitian := by
  refine Matrix.IsHermitian.fromBlocks ?_ ?_ ?_
  · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose, ← Matrix.diag_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · simp [Matrix.conjTranspose_hadamard]
  · rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose, ← Matrix.diag_conjTranspose,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- Complex quadratic-form identity
$\mathbf{c}_{\mathrm{cal}}^{\mathrm{H}} \mathbf{A} \mathbf{c}_{\mathrm{cal}}
  = (J(\mathbf{c}_1, \mathbf{c}_2) : \mathbb{C})$
for $\mathbf{c}_{\mathrm{cal}}
  = [\mathbf{c}_1^{\mathrm{T}}, \mathbf{c}_2^{\mathrm{T}}]^{\mathrm{T}}$. -/
theorem tlsObjective_eq_quadraticForm_complex {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    star (Sum.elim c1 c2) ⬝ᵥ (tlsMatrix H1 H2 *ᵥ Sum.elim c1 c2) =
      ((tlsObjective H1 H2 c1 c2 : ℝ) : ℂ) := by
  rw [tlsObjective_eq_trace, tls_trace_term1, tls_trace_term2, tls_trace_term3, tls_trace_term4]
  rw [tlsMatrix_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  have hStarInl : star (Sum.elim c1 c2) ∘ Sum.inl = star c1 := rfl
  have hStarInr : star (Sum.elim c1 c2) ∘ Sum.inr = star c2 := rfl
  have hInl : Sum.elim c1 c2 ∘ Sum.inl = c1 := rfl
  have hInr : Sum.elim c1 c2 ∘ Sum.inr = c2 := rfl
  rw [hStarInl, hStarInr, hInl, hInr]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add, Matrix.neg_mulVec,
    dotProduct_neg, Matrix.hadamard_comm H2 H1ᴴ, Matrix.hadamard_comm H1 H2ᴴ]
  ring

/-- Real-and-imaginary characterization of the TLS quadratic form: for
$\mathbf{c}_{\mathrm{cal}}
  = [\mathbf{c}_1^{\mathrm{T}}, \mathbf{c}_2^{\mathrm{T}}]^{\mathrm{T}}$,
$J(\mathbf{c}_1, \mathbf{c}_2)
  = \mathrm{Re}(\mathbf{c}_{\mathrm{cal}}^{\mathrm{H}} \mathbf{A} \mathbf{c}_{\mathrm{cal}})$
and
$\mathrm{Im}(\mathbf{c}_{\mathrm{cal}}^{\mathrm{H}} \mathbf{A} \mathbf{c}_{\mathrm{cal}}) = 0$. -/
theorem tlsObjective_eq_quadraticForm {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (c1 : Fin M → ℂ) (c2 : Fin N → ℂ) :
    let cCal := Sum.elim c1 c2
    tlsObjective H1 H2 c1 c2 = Complex.re (star cCal ⬝ᵥ (tlsMatrix H1 H2 *ᵥ cCal)) ∧
      Complex.im (star cCal ⬝ᵥ (tlsMatrix H1 H2 *ᵥ cCal)) = 0 := by
  intro cCal
  have hQ := tlsObjective_eq_quadraticForm_complex H1 H2 c1 c2
  change star cCal ⬝ᵥ (tlsMatrix H1 H2 *ᵥ cCal) = ((tlsObjective H1 H2 c1 c2 : ℝ) : ℂ) at hQ
  rw [hQ]
  exact ⟨rfl, Complex.ofReal_im _⟩

/-- The block TLS matrix `tlsMatrix H1 H2` is positive semidefinite. -/
theorem tlsMatrix_isPosSemidef {M N : ℕ} (H1 : Matrix (Fin N) (Fin M) ℂ)
    (H2 : Matrix (Fin M) (Fin N) ℂ) :
    (tlsMatrix H1 H2).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (tlsMatrix_isHermitian H1 H2) fun x ↦ ?_
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := (Sum.elim_comp_inl_inr x).symm
  rw [hx, tlsObjective_eq_quadraticForm_complex, Complex.zero_le_real]
  exact tlsObjective_nonneg H1 H2 (x ∘ Sum.inl) (x ∘ Sum.inr)

/-! ### Part 3: Noiseless Nullspace and Minimum-Eigenvalue Optimality -/

/-- When
$\mathbf{H}_1 \mathrm{diag}(\mathbf{c}_1)
  = \mathrm{diag}(\mathbf{c}_2) \mathbf{H}_2^{\mathrm{T}}$,
the TLS objective vanishes. -/
theorem tlsObjective_eq_zero_of_reciprocity {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (c1 : Fin M → ℂ) (c2 : Fin N → ℂ)
    (hRec : H1 * Matrix.diagonal c1 = Matrix.diagonal c2 * H2ᵀ) :
    tlsObjective H1 H2 c1 c2 = 0 := by
  simp [tlsObjective, hRec]

/-- When
$\mathbf{H}_1 \mathrm{diag}(\mathbf{c}_1)
  = \mathrm{diag}(\mathbf{c}_2) \mathbf{H}_2^{\mathrm{T}}$,
the concatenated calibration vector
$[\mathbf{c}_1^{\mathrm{T}}, \mathbf{c}_2^{\mathrm{T}}]^{\mathrm{T}}$
lies in the nullspace of `tlsMatrix H1 H2`. -/
theorem tlsMatrix_mulVec_eq_zero_of_reciprocity {M N : ℕ}
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ)
    (c1 : Fin M → ℂ) (c2 : Fin N → ℂ)
    (hRec : H1 * Matrix.diagonal c1 = Matrix.diagonal c2 * H2ᵀ) :
    tlsMatrix H1 H2 *ᵥ Sum.elim c1 c2 = 0 := by
  rw [← (tlsMatrix_isPosSemidef H1 H2).dotProduct_mulVec_zero_iff]
  rw [tlsObjective_eq_quadraticForm_complex, tlsObjective_eq_zero_of_reciprocity H1 H2 c1 c2 hRec]
  simp

/-- Minimum-eigenvalue optimality of the TLS calibration problem: for any
$M, N$ with $0 < M + N$, the minimum eigenvalue $\lambda_{\min}$ of `tlsMatrix H1 H2` satisfies
$0 \le \lambda_{\min}$, lower-bounds $J(\mathbf{c}_1, \mathbf{c}_2)$ on the unit sphere
$\|\mathbf{c}_{\mathrm{cal}}\|^2 = 1$, and is attained by the unit eigenvector of `tlsMatrix H1 H2`
associated with $\lambda_{\min}$. -/
theorem tlsObjective_min_eigenvalue_optimal {M N : ℕ} (hMN : 0 < M + N)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) :
    let hHerm := tlsMatrix_isHermitian H1 H2
    let lambdaMin := hHerm.eigenvalues₀
      ⟨Fintype.card (Fin M ⊕ Fin N) - 1,
        Nat.sub_lt (by simpa using hMN) zero_lt_one⟩
    0 ≤ lambdaMin ∧
      (∀ (c1 : Fin M → ℂ) (c2 : Fin N → ℂ),
        star (Sum.elim c1 c2) ⬝ᵥ Sum.elim c1 c2 = 1 →
        lambdaMin ≤ tlsObjective H1 H2 c1 c2) ∧
      (∃ (c1Star : Fin M → ℂ) (c2Star : Fin N → ℂ),
        star (Sum.elim c1Star c2Star) ⬝ᵥ Sum.elim c1Star c2Star = 1 ∧
        tlsObjective H1 H2 c1Star c2Star = lambdaMin) := by
  intro hHerm lambdaMin
  have hPos : (tlsMatrix H1 H2).PosSemidef := tlsMatrix_isPosSemidef H1 H2
  set e : Fin (Fintype.card (Fin M ⊕ Fin N)) ≃ Fin M ⊕ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let kMin : Fin (Fintype.card (Fin M ⊕ Fin N)) :=
    ⟨Fintype.card (Fin M ⊕ Fin N) - 1, Nat.sub_lt (by simpa using hMN) zero_lt_one⟩
  let iMin : Fin M ⊕ Fin N := e kMin
  have hEigMin : hHerm.eigenvalues iMin = lambdaMin := by
    change hHerm.eigenvalues₀ (e.symm (e kMin)) = lambdaMin
    rw [e.symm_apply_apply]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hEigMin]
    exact hPos.eigenvalues_nonneg iMin
  · intro c1 c2 hNorm
    set v : Fin M ⊕ Fin N → ℂ := Sum.elim c1 c2
    set U : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ :=
      (hHerm.eigenvectorUnitary : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ)
    set w : Fin M ⊕ Fin N → ℂ := star U *ᵥ v
    have hStarU : star v ᵥ* U = star w := by
      have hSU : (star U)ᴴ = U := by
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [Matrix.star_mulVec, hSU]
    have hQuadSpec : star v ⬝ᵥ (tlsMatrix H1 H2 *ᵥ v) =
        ∑ k : Fin M ⊕ Fin N, (hHerm.eigenvalues k : ℂ) * (star (w k) * w k) := by
      have hSpec : tlsMatrix H1 H2 =
          U * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * star U := by
        simpa [U, Unitary.conjStarAlgAut_apply] using hHerm.spectral_theorem
      conv_lhs => rw [hSpec]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hStarU]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hw : (star U *ᵥ v) k = w k := rfl
      rw [hw, mul_left_comm]
      rfl
    have hNormSpec : star v ⬝ᵥ v = ∑ k : Fin M ⊕ Fin N, star (w k) * w k := by
      have hUU : U * star U = 1 := Unitary.coe_mul_star_self hHerm.eigenvectorUnitary
      calc star v ⬝ᵥ v
          = star v ⬝ᵥ ((1 : Matrix (Fin M ⊕ Fin N) (Fin M ⊕ Fin N) ℂ) *ᵥ v) := by
            rw [Matrix.one_mulVec]
        _ = star v ⬝ᵥ (U *ᵥ w) := by
            rw [← hUU, ← Matrix.mulVec_mulVec]
        _ = star w ⬝ᵥ w := by
            rw [Matrix.dotProduct_mulVec, hStarU]
        _ = ∑ k : Fin M ⊕ Fin N, star (w k) * w k := rfl
    have hReQuad : Complex.re (star v ⬝ᵥ (tlsMatrix H1 H2 *ᵥ v)) =
        ∑ k : Fin M ⊕ Fin N, hHerm.eigenvalues k * ‖w k‖ ^ 2 := by
      rw [hQuadSpec, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    have hReNorm : (1 : ℝ) = ∑ k : Fin M ⊕ Fin N, ‖w k‖ ^ 2 := by
      have h1 : Complex.re (star v ⬝ᵥ v) = 1 := by rw [hNorm]; exact Complex.one_re
      rw [← h1, hNormSpec, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [(tlsObjective_eq_quadraticForm H1 H2 c1 c2).1]
    change Complex.re (star v ⬝ᵥ (tlsMatrix H1 H2 *ᵥ v)) ≥ lambdaMin
    rw [hReQuad]
    calc lambdaMin = lambdaMin * 1 := (mul_one lambdaMin).symm
      _ = lambdaMin * ∑ k : Fin M ⊕ Fin N, ‖w k‖ ^ 2 := by rw [← hReNorm]
      _ = ∑ k : Fin M ⊕ Fin N, lambdaMin * ‖w k‖ ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin M ⊕ Fin N, hHerm.eigenvalues k * ‖w k‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hkLe : e.symm k ≤ kMin := Nat.le_sub_one_of_lt (e.symm k).isLt
          exact hHerm.eigenvalues₀_antitone hkLe
  · set bMin : EuclideanSpace ℂ (Fin M ⊕ Fin N) := hHerm.eigenvectorBasis iMin
    set vStar : Fin M ⊕ Fin N → ℂ := ⇑bMin
    have hInner : star vStar ⬝ᵥ vStar = 1 := by
      have hI : ⟪bMin, bMin⟫_ℂ = 1 := by
        simp [bMin]
      rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hI
    refine ⟨vStar ∘ Sum.inl, vStar ∘ Sum.inr, ?_, ?_⟩
    · rw [Sum.elim_comp_inl_inr vStar]
      exact hInner
    · rw [(tlsObjective_eq_quadraticForm H1 H2 _ _).1, Sum.elim_comp_inl_inr vStar]
      have hEigVec : tlsMatrix H1 H2 *ᵥ vStar = hHerm.eigenvalues iMin • vStar :=
        hHerm.mulVec_eigenvectorBasis iMin
      have hDot : star vStar ⬝ᵥ (tlsMatrix H1 H2 *ᵥ vStar) = (lambdaMin : ℂ) := by
        rw [hEigVec, hEigMin]
        have hSmul : (lambdaMin • vStar : Fin M ⊕ Fin N → ℂ) = (lambdaMin : ℂ) • vStar := by
          ext k
          simp [Complex.real_smul]
        rw [hSmul, dotProduct_smul, hInner, smul_eq_mul, mul_one]
      change Complex.re (star vStar ⬝ᵥ (tlsMatrix H1 H2 *ᵥ vStar)) = lambdaMin
      rw [hDot, Complex.ofReal_re]

/-- Explicit minimum-eigenvalue eigenvector equation for the TLS block matrix: for any
$M, N$ with $0 < M + N$, there exists a unit calibration vector
$\mathbf{c}_{\mathrm{cal}}^{\star} = [\mathbf{c}_1^{\star \mathrm{T}},
\mathbf{c}_2^{\star \mathrm{T}}]^{\mathrm{T}}$
satisfying $\mathbf{A}\mathbf{c}_{\mathrm{cal}}^{\star} =
\lambda_{\min}\mathbf{c}_{\mathrm{cal}}^{\star}$ and attaining
$J(\mathbf{c}_1^{\star}, \mathbf{c}_2^{\star}) = \lambda_{\min}$. -/
theorem tlsMatrix_min_eigenvector {M N : ℕ} (hMN : 0 < M + N)
    (H1 : Matrix (Fin N) (Fin M) ℂ) (H2 : Matrix (Fin M) (Fin N) ℂ) :
    let hHerm := tlsMatrix_isHermitian H1 H2
    let lambdaMin := hHerm.eigenvalues₀
      ⟨Fintype.card (Fin M ⊕ Fin N) - 1,
        Nat.sub_lt (by simpa using hMN) zero_lt_one⟩
    ∃ (c1Star : Fin M → ℂ) (c2Star : Fin N → ℂ),
      star (Sum.elim c1Star c2Star) ⬝ᵥ Sum.elim c1Star c2Star = 1 ∧
      tlsMatrix H1 H2 *ᵥ Sum.elim c1Star c2Star = (lambdaMin : ℂ) • Sum.elim c1Star c2Star ∧
      tlsObjective H1 H2 c1Star c2Star = lambdaMin := by
  intro hHerm lambdaMin
  set e : Fin (Fintype.card (Fin M ⊕ Fin N)) ≃ Fin M ⊕ Fin N :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  let kMin : Fin (Fintype.card (Fin M ⊕ Fin N)) :=
    ⟨Fintype.card (Fin M ⊕ Fin N) - 1, Nat.sub_lt (by simpa using hMN) zero_lt_one⟩
  let iMin : Fin M ⊕ Fin N := e kMin
  have hEigMin : hHerm.eigenvalues iMin = lambdaMin := by
    change hHerm.eigenvalues₀ (e.symm (e kMin)) = lambdaMin
    rw [e.symm_apply_apply]
  set bMin : EuclideanSpace ℂ (Fin M ⊕ Fin N) := hHerm.eigenvectorBasis iMin
  set vStar : Fin M ⊕ Fin N → ℂ := ⇑bMin
  have hInner : star vStar ⬝ᵥ vStar = 1 := by
    have hI : ⟪bMin, bMin⟫_ℂ = 1 := by
      simp [bMin]
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hI
  have hEigVec : tlsMatrix H1 H2 *ᵥ vStar = (lambdaMin : ℂ) • vStar := by
    have hEV : tlsMatrix H1 H2 *ᵥ vStar = hHerm.eigenvalues iMin • vStar :=
      hHerm.mulVec_eigenvectorBasis iMin
    rw [hEV, hEigMin]
    ext k
    simp [Complex.real_smul]
  refine ⟨vStar ∘ Sum.inl, vStar ∘ Sum.inr, ?_, ?_, ?_⟩
  · rw [Sum.elim_comp_inl_inr vStar]
    exact hInner
  · rw [Sum.elim_comp_inl_inr vStar]
    exact hEigVec
  · rw [(tlsObjective_eq_quadraticForm H1 H2 _ _).1, Sum.elim_comp_inl_inr vStar, hEigVec,
      dotProduct_smul, hInner, smul_eq_mul, mul_one, Complex.ofReal_re]

/-! ### Part 4: Concrete Non-Diagonal 2 × 2 Complex Witness -/

/-- Non-diagonal `2 × 2` complex over-the-air channel matrix between two 2-antenna groups. -/
@[expose] def witnessChannel : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 1 + Complex.I else 2 - Complex.I)
    else (if j = 0 then -1 + 2 * Complex.I else 3)

/-- Definitional unfolding lemma for `witnessChannel`. -/
lemma witnessChannel_def :
    witnessChannel = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 + Complex.I else 2 - Complex.I)
      else (if j = 0 then -1 + 2 * Complex.I else 3) :=
  rfl

/-- Entrywise evaluation of `witnessChannel`. -/
@[simp]
theorem witnessChannel_apply (i j : Fin 2) :
    witnessChannel i j =
      if i = 0 then (if j = 0 then 1 + Complex.I else 2 - Complex.I)
      else (if j = 0 then -1 + 2 * Complex.I else 3) :=
  rfl

/-- Nontrivial Group 1 receive RF mismatch coefficients for the `2 × 2` witness. -/
@[expose] def witnessRx1 : Fin 2 → ℂ := fun i ↦ if i = 0 then -1 + Complex.I else 3 + Complex.I

/-- Definitional unfolding lemma for `witnessRx1`. -/
lemma witnessRx1_def :
    witnessRx1 = fun i : Fin 2 ↦ if i = 0 then -1 + Complex.I else 3 + Complex.I :=
  rfl

/-- Entrywise evaluation of `witnessRx1`. -/
@[simp]
theorem witnessRx1_apply (i : Fin 2) :
    witnessRx1 i = if i = 0 then -1 + Complex.I else 3 + Complex.I :=
  rfl

/-- Nontrivial Group 1 transmit RF mismatch coefficients for the `2 × 2` witness. -/
@[expose] def witnessTx1 : Fin 2 → ℂ := fun i ↦ if i = 0 then 1 + Complex.I else 2 - Complex.I

/-- Definitional unfolding lemma for `witnessTx1`. -/
lemma witnessTx1_def :
    witnessTx1 = fun i : Fin 2 ↦ if i = 0 then 1 + Complex.I else 2 - Complex.I :=
  rfl

/-- Entrywise evaluation of `witnessTx1`. -/
@[simp]
theorem witnessTx1_apply (i : Fin 2) :
    witnessTx1 i = if i = 0 then 1 + Complex.I else 2 - Complex.I :=
  rfl

/-- Nontrivial Group 2 receive RF mismatch coefficients for the `2 × 2` witness. -/
@[expose] def witnessRx2 : Fin 2 → ℂ := fun j ↦ if j = 0 then 2 else -4 + 2 * Complex.I

/-- Definitional unfolding lemma for `witnessRx2`. -/
lemma witnessRx2_def :
    witnessRx2 = fun j : Fin 2 ↦ if j = 0 then 2 else -4 + 2 * Complex.I :=
  rfl

/-- Entrywise evaluation of `witnessRx2`. -/
@[simp]
theorem witnessRx2_apply (j : Fin 2) :
    witnessRx2 j = if j = 0 then 2 else -4 + 2 * Complex.I :=
  rfl

/-- Nontrivial Group 2 transmit RF mismatch coefficients for the `2 × 2` witness. -/
@[expose] def witnessTx2 : Fin 2 → ℂ := fun j ↦ if j = 0 then 1 - Complex.I else 1 + 2 * Complex.I

/-- Definitional unfolding lemma for `witnessTx2`. -/
lemma witnessTx2_def :
    witnessTx2 = fun j : Fin 2 ↦ if j = 0 then 1 - Complex.I else 1 + 2 * Complex.I :=
  rfl

/-- Entrywise evaluation of `witnessTx2`. -/
@[simp]
theorem witnessTx2_apply (j : Fin 2) :
    witnessTx2 j = if j = 0 then 1 - Complex.I else 1 + 2 * Complex.I :=
  rfl

/-- Verification that `witnessChannel` is genuinely non-diagonal and that all transmit RF
mismatch coefficients in `witnessTx1` and `witnessTx2` are nonzero. -/
theorem witness_nontrivial_setup :
    witnessChannel 0 1 ≠ 0 ∧ witnessChannel 1 0 ≠ 0 ∧
      (∀ i : Fin 2, witnessTx1 i ≠ 0) ∧ (∀ j : Fin 2, witnessTx2 j ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [Complex.ext_iff]
  · simp [Complex.ext_iff]
  · intro i
    fin_cases i <;> simp [Complex.ext_iff]
  · intro j
    fin_cases j <;> simp [Complex.ext_iff]

/-- Verification of the bidirectional reciprocity identity, nullspace membership, unit-norm
optimality, and zero minimum eigenvalue on the concrete non-diagonal `2 × 2` complex witness. -/
theorem witness_tls_optimality :
    let H1 := forwardChannel witnessChannel witnessRx2 witnessTx1
    let H2 := reverseChannel witnessChannel witnessRx1 witnessTx2
    let c1 := calibVector witnessRx1 witnessTx1
    let c2 := calibVector witnessRx2 witnessTx2
    let u1 : Fin 2 → ℂ := fun i ↦ (1 / 3 : ℂ) * c1 i
    let u2 : Fin 2 → ℂ := fun j ↦ (1 / 3 : ℂ) * c2 j
    let hHerm := tlsMatrix_isHermitian H1 H2
    let lambdaMin := hHerm.eigenvalues₀
      ⟨Fintype.card (Fin 2 ⊕ Fin 2) - 1, Nat.sub_lt (by decide) zero_lt_one⟩
    H1 * Matrix.diagonal c1 = Matrix.diagonal c2 * H2ᵀ ∧
      tlsMatrix H1 H2 *ᵥ Sum.elim c1 c2 = 0 ∧
      star (Sum.elim u1 u2) ⬝ᵥ Sum.elim u1 u2 = 1 ∧
      tlsObjective H1 H2 u1 u2 = 0 ∧
      lambdaMin = 0 := by
  intro H1 H2 c1 c2 u1 u2 hHerm lambdaMin
  have hTx1 : ∀ i : Fin 2, witnessTx1 i ≠ 0 := witness_nontrivial_setup.2.2.1
  have hTx2 : ∀ j : Fin 2, witnessTx2 j ≠ 0 := witness_nontrivial_setup.2.2.2
  have hRec : H1 * Matrix.diagonal c1 = Matrix.diagonal c2 * H2ᵀ :=
    forwardChannel_mul_diagonal_calibVector witnessChannel witnessRx1 witnessTx1
      witnessRx2 witnessTx2 hTx1 hTx2
  have hNull : tlsMatrix H1 H2 *ᵥ Sum.elim c1 c2 = 0 :=
    tlsMatrix_mulVec_eq_zero_of_reciprocity H1 H2 c1 c2 hRec
  have hc10 : c1 0 = Complex.I := by
    have hNe : (1 + Complex.I : ℂ) ≠ 0 := by simpa using hTx1 0
    change calibVector witnessRx1 witnessTx1 0 = Complex.I
    simp only [calibVector_apply, witnessRx1_apply, witnessTx1_apply, ↓reduceIte]
    rw [div_eq_iff hNe]
    apply Complex.ext <;> norm_num
  have hc11 : c1 1 = 1 + Complex.I := by
    have hNe : (2 - Complex.I : ℂ) ≠ 0 := by simpa using hTx1 1
    change calibVector witnessRx1 witnessTx1 1 = 1 + Complex.I
    simp only [calibVector_apply, witnessRx1_apply, witnessTx1_apply]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    rw [div_eq_iff hNe]
    apply Complex.ext <;> norm_num
  have hc20 : c2 0 = 1 + Complex.I := by
    have hNe : (1 - Complex.I : ℂ) ≠ 0 := by simpa using hTx2 0
    change calibVector witnessRx2 witnessTx2 0 = 1 + Complex.I
    simp only [calibVector_apply, witnessRx2_apply, witnessTx2_apply, ↓reduceIte]
    rw [div_eq_iff hNe]
    apply Complex.ext <;> norm_num
  have hc21 : c2 1 = 2 * Complex.I := by
    have hNe : (1 + 2 * Complex.I : ℂ) ≠ 0 := by simpa using hTx2 1
    change calibVector witnessRx2 witnessTx2 1 = 2 * Complex.I
    simp only [calibVector_apply, witnessRx2_apply, witnessTx2_apply]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte]
    rw [div_eq_iff hNe]
    apply Complex.ext <;> norm_num
  have hUnit : star (Sum.elim u1 u2) ⬝ᵥ Sum.elim u1 u2 = 1 := by
    rw [Matrix.dotProduct_block]
    have hInl : Sum.elim u1 u2 ∘ Sum.inl = u1 := rfl
    have hInr : Sum.elim u1 u2 ∘ Sum.inr = u2 := rfl
    have hStarInl : star (Sum.elim u1 u2) ∘ Sum.inl = star u1 := rfl
    have hStarInr : star (Sum.elim u1 u2) ∘ Sum.inr = star u2 := rfl
    rw [hInl, hInr, hStarInl, hStarInr]
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, u1, u2, hc10, hc11, hc20, hc21]
    simp only [star_mul', star_div₀, star_one, star_ofNat, Complex.star_def, Complex.conj_I,
      map_add, map_one]
    apply Complex.ext <;> norm_num
  have hUnitRec : H1 * Matrix.diagonal u1 = Matrix.diagonal u2 * H2ᵀ := by
    have hDiag1 : Matrix.diagonal u1 = (1 / 3 : ℂ) • Matrix.diagonal c1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u1]
    have hDiag2 : Matrix.diagonal u2 = (1 / 3 : ℂ) • Matrix.diagonal c2 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u2]
    rw [hDiag1, hDiag2, Matrix.mul_smul, Matrix.smul_mul, hRec]
  have hObjZero : tlsObjective H1 H2 u1 u2 = 0 :=
    tlsObjective_eq_zero_of_reciprocity H1 H2 u1 u2 hUnitRec
  have hOpt := tlsObjective_min_eigenvalue_optimal (M := 2) (N := 2) (by decide) H1 H2
  have hLambdaZero : lambdaMin = 0 :=
    le_antisymm ((hOpt.2.1 u1 u2 hUnit).trans_eq hObjZero) hOpt.1
  exact ⟨hRec, hNull, hUnit, hObjZero, hLambdaZero⟩

end Papers.arxiv_2208_14048

end
