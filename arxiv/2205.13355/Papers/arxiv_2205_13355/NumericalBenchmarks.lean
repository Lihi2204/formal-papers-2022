module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erin Carson, Ieva Daužickaitė, "Single-Pass
   Nyström Approximation in Mixed Precision", arXiv:2205.13355 (v3),
   https://arxiv.org/abs/2205.13355, DOI: https://doi.org/10.1137/22m154079x. Original paper
   copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_13355.NystromErrorBounds
public import Papers.arxiv_2205_13355.Preconditioning

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Synthetic Spectral-Decay Benchmarks, Left-Preconditioned PCG, Kernel Ridge Regression, and FP8

Formalization of the synthetic spectral-decay test matrices (exponential decay, polynomial decay,
and positive semidefinite Gaussian noise), the equivalence and split-preconditioned similarity of
left-preconditioned shifted linear systems for preconditioned conjugate gradients (PCG), the
entrywise exponential Schur theorem and Gaussian radial basis function (RBF) kernel ridge
regression matrices, and supplementary quarter-precision (`fp8-e5m2` and `fp8-e4m3`) rounding
threshold analyses from Section 4 of Erin Carson and Ieva Daužickaitė, *Single-Pass Nyström
Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Exponential spectral-decay benchmark (`Section 4.1.1`)**: `expDecayDiag`, `expDecayDiag_def`,
  `expDecayDiag_apply`, `expDecayDiag_nonneg`, `expDecayDiag_pos`, `antitone_expDecayDiag`,
  `expDecayMatrix`, `expDecayMatrix_def`, `expDecayMatrix_apply`, `isSymm_expDecayMatrix`,
  `posSemidef_expDecayMatrix`, `posDef_expDecayMatrix`, `singularValues_expDecayMatrix`,
  `l2_opNorm_expDecayMatrix`, `nystromHeuristicRatio_expDecayMatrix`,
  `nystromHeuristicRatio_expDecayMatrix_of_lt`, `nystromHeuristicRatio_expDecayMatrix_of_le`.
- **Polynomial spectral-decay benchmark (`Section 4.1.1`)**: `polyDecayDiag`, `polyDecayDiag_def`,
  `polyDecayDiag_apply`, `polyDecayDiag_nonneg`, `polyDecayDiag_pos`, `antitone_polyDecayDiag`,
  `polyDecayMatrix`, `polyDecayMatrix_def`, `polyDecayMatrix_apply`, `isSymm_polyDecayMatrix`,
  `posSemidef_polyDecayMatrix`, `posDef_polyDecayMatrix`, `singularValues_polyDecayMatrix`,
  `l2_opNorm_polyDecayMatrix`, `nystromHeuristicRatio_polyDecayMatrix`,
  `nystromHeuristicRatio_polyDecayMatrix_of_lt`, `nystromHeuristicRatio_polyDecayMatrix_of_le`.
- **Positive semidefinite noise benchmark (`Section 4.1.1`)**: `psdNoiseMatrix`,
  `psdNoiseMatrix_def`, `psdNoiseMatrix_zero_noise`, `psdNoiseMatrix_zero_right`,
  `isSymm_psdNoiseMatrix`, `posSemidef_psdNoiseMatrix`, `diagonal_le_psdNoiseMatrix`,
  `le_l2_opNorm_psdNoiseMatrix`, `l2_opNorm_psdNoiseMatrix_le`.
- **Left-preconditioned PCG equivalence & similarity (`Section 4.2.2`)**:
  `mulVec_nystromLMPInv_mul_shifted_eq_iff`, `isUnit_sqrt_nystromLMPInv`,
  `conj_sqrt_splitPrecondShifted_eq_leftPrecond`.
- **Entrywise exponential & Gaussian RBF kernel ridge regression (`Section 4.3`)**:
  `posSemidef_exp_entrywise` (via `Matrix.PosSemidef.hadamard` from
  `Mathlib.Analysis.Matrix.Order`), `gaussianKernelMatrix`, `gaussianKernelMatrix_def`,
  `gaussianKernelMatrix_apply`, `gaussianKernelMatrix_apply_same`,
  `gaussianKernelMatrix_apply_pos`, `gaussianKernelMatrix_apply_le_one`,
  `gaussianKernelMatrix_apply_lt_one`, `isSymm_gaussianKernelMatrix`,
  `trace_gaussianKernelMatrix`, `posSemidef_gaussianKernelMatrix`,
  `posDef_gaussianKernelMatrix_add_smul_one`.
- **Supplementary quarter-precision (`fp8`) breakdown & witnesses**:
  `one_lt_mul_fp8E5M2UnitRoundoff_iff`, `one_lt_mul_fp8E4M3UnitRoundoff_iff`,
  `one_lt_mul_fp8E5M2MachineEps_iff`, `one_lt_mul_fp8E4M3MachineEps_iff`,
  `not_one_lt_five_mul_fp8E5M2UnitRoundoff`, `not_one_lt_nine_mul_fp8E4M3UnitRoundoff`,
  `gammaConst_neg_of_one_lt`, `highamTildeGamma_neg_of_one_lt`, `suiteSparse_fp8_breakdown`,
  `exists_synthetic_decay_witness_fin_four`, `exists_gaussianKernelMatrix_krr_witness_fin_three`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2205.13355v3`):
  - Section 4.1.1, synthetic exponential decay, polynomial decay, and PSD noise families with
    effective rank `r`, top plateau `β`, spectral norm `‖A‖₂ = β`, and rank-`r` cliff:
    `expDecayDiag`, `expDecayMatrix`, `l2_opNorm_expDecayMatrix`,
    `nystromHeuristicRatio_expDecayMatrix`, `polyDecayDiag`, `polyDecayMatrix`,
    `l2_opNorm_polyDecayMatrix`, `nystromHeuristicRatio_polyDecayMatrix`, `psdNoiseMatrix`,
    `le_l2_opNorm_psdNoiseMatrix`, `l2_opNorm_psdNoiseMatrix_le`.
  - Section 4.2.2, left-preconditioned PCG system `P̂⁻¹ (A + μ I) x = P̂⁻¹ b` and similarity to the
    symmetric split-preconditioned operator `P̂⁻¹/² (A + μ I) P̂⁻¹/²`:
    `mulVec_nystromLMPInv_mul_shifted_eq_iff`, `isUnit_sqrt_nystromLMPInv`,
    `conj_sqrt_splitPrecondShifted_eq_leftPrecond`.
  - Section 4.3, Gaussian RBF kernel matrix `A_{ij} = exp(-‖y_i - y_j‖₂² / (2 σ²))` and regularized
    SPD system `(A + μ I) x = b`: `posSemidef_exp_entrywise`, `gaussianKernelMatrix`,
    `posSemidef_gaussianKernelMatrix`, `posDef_gaussianKernelMatrix_add_smul_one`.
-/

public section

open scoped MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2205_13355

open Matrix

/-! ### 1. Synthetic Spectral-Decay Benchmark Families -/

section DiagonalSpectralHelpers

private lemma singularValues_diagonal_antitone {n : ℕ} {w : Fin n → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_anti : Antitone w) (i : Fin n) :
    (toEuclideanLin (diagonal w)).singularValues i = w i :=
  singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (diagonal w) w hw_nn hw_anti 1 1 (by simp) i

private lemma l2_opNorm_diagonal_antitone_zero {n : ℕ} (hn : 0 < n) {w : Fin n → ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_anti : Antitone w) : ‖diagonal w‖ = w ⟨0, hn⟩ := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact (l2_opNorm_eq_singularValues_zero (PosSemidef.diagonal hw_nn)).trans
    (singularValues_diagonal_antitone hw_nn hw_anti ⟨0, hn⟩)

private lemma posSemidef_l2_opNorm_le_of_le {n : Type*} [Fintype n] [DecidableEq n]
    {B A : Matrix n n ℝ} (hB : B.PosSemidef) (hA : A.PosSemidef) (hBA : B ≤ A) :
    ‖B‖ ≤ ‖A‖ := by
  have hnorm_eq {M : Matrix n n ℝ} (hM : M.PosSemidef) :
      hM.isHermitian.isSymm.maxEigenvalue = ‖M‖ :=
    hM.maxEigenvalue_eq_l2_opNorm.trans (by rw [← l2_opNorm_toEuclideanCLM (𝕜 := ℝ) M]; congr 1)
  rw [← hnorm_eq hB, ← hnorm_eq hA]
  exact IsSymm.maxEigenvalue_le_of_le _ _ hBA

end DiagonalSpectralHelpers

section ExponentialDecay

/-- Diagonal entries of the synthetic **exponential spectral-decay** family: a leading plateau of
`r` entries equal to `β` followed by exponentially decaying entries `10 ^ (-(i - r + 1) * q)`. -/
noncomputable def expDecayDiag (n r : ℕ) (β q : ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < r then β else (10 : ℝ) ^ (-(((i : ℕ) - r + 1 : ℕ) : ℝ) * q)
/-- Definitional expansion of `expDecayDiag`. -/
theorem expDecayDiag_def (n r : ℕ) (β q : ℝ) :
    expDecayDiag n r β q = fun i : Fin n ↦
      if (i : ℕ) < r then β else (10 : ℝ) ^ (-(((i : ℕ) - r + 1 : ℕ) : ℝ) * q) := by rfl
@[simp, grind =] theorem expDecayDiag_apply (n r : ℕ) (β q : ℝ) (i : Fin n) :
    expDecayDiag n r β q i =
      if (i : ℕ) < r then β else (10 : ℝ) ^ (-(((i : ℕ) - r + 1 : ℕ) : ℝ) * q) := by rfl
/-- Nonnegativity of `expDecayDiag` when `0 ≤ β`. -/
theorem expDecayDiag_nonneg {n r : ℕ} {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) (i : Fin n) :
    0 ≤ expDecayDiag n r β q i := by
  rw [expDecayDiag_apply]; split_ifs; exacts [hβ, Real.rpow_nonneg (by norm_num) _]
/-- Strict positivity of `expDecayDiag` when `0 < β`. -/
theorem expDecayDiag_pos {n r : ℕ} {β : ℝ} (hβ : 0 < β) (q : ℝ) (i : Fin n) :
    0 < expDecayDiag n r β q i := by
  rw [expDecayDiag_apply]; split_ifs; exacts [hβ, Real.rpow_pos_of_pos (by norm_num) _]

/-- `expDecayDiag n r β q` is antitone on `Fin n` whenever `1 ≤ β` and `0 ≤ q`. -/
theorem antitone_expDecayDiag (n r : ℕ) {β q : ℝ} (hβ : 1 ≤ β) (hq : 0 ≤ q) :
    Antitone (expDecayDiag n r β q) := by
  intro i j hij
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := Fin.val_le_of_le hij
  rw [expDecayDiag_apply, expDecayDiag_apply]
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [hi, hj, ↓reduceIte]
  · exact le_rfl
  · have hexp_nonpos : -(((j : ℕ) - r + 1 : ℕ) : ℝ) * q ≤ 0 := by
      have hpos : (0 : ℝ) ≤ (((j : ℕ) - r + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    exact (Real.rpow_le_one_of_one_le_of_nonpos (show (1 : ℝ) ≤ 10 by norm_num) hexp_nonpos).trans
      hβ
  · exact absurd (lt_of_le_of_lt hij_nat hj) hi
  · have hcast : (((i : ℕ) - r + 1 : ℕ) : ℝ) ≤ (((j : ℕ) - r + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.add_le_add_right (Nat.sub_le_sub_right hij_nat r) 1)
    exact Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 10 by norm_num) (by nlinarith)

/-- The `n × n` diagonal **exponential spectral-decay benchmark matrix**
`diag(β, ..., β, 10 ^ (-q), 10 ^ (-2 q), ..., 10 ^ (-(n - r) q))`. -/
noncomputable def expDecayMatrix (n r : ℕ) (β q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (expDecayDiag n r β q)
/-- Definitional expansion of `expDecayMatrix`. -/
theorem expDecayMatrix_def (n r : ℕ) (β q : ℝ) :
    expDecayMatrix n r β q = diagonal (expDecayDiag n r β q) := by rfl
@[simp, grind =] theorem expDecayMatrix_apply (n r : ℕ) (β q : ℝ) (i j : Fin n) :
    expDecayMatrix n r β q i j = if i = j then expDecayDiag n r β q i else 0 := by
  exact diagonal_apply (expDecayDiag n r β q) i j
/-- Symmetry of `expDecayMatrix`. -/
theorem isSymm_expDecayMatrix (n r : ℕ) (β q : ℝ) : (expDecayMatrix n r β q).IsSymm :=
  isSymm_diagonal _
/-- Positive semidefiniteness of `expDecayMatrix` when `0 ≤ β`. -/
theorem posSemidef_expDecayMatrix (n r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) :
    (expDecayMatrix n r β q).PosSemidef := PosSemidef.diagonal (expDecayDiag_nonneg hβ q)
/-- Strict positive definiteness of `expDecayMatrix` when `0 < β`. -/
theorem posDef_expDecayMatrix (n r : ℕ) {β : ℝ} (hβ : 0 < β) (q : ℝ) :
    (expDecayMatrix n r β q).PosDef := PosDef.diagonal (expDecayDiag_pos hβ q)

/-- Exact singular values of `expDecayMatrix` when `1 ≤ β` and `0 ≤ q`: the `i`-th singular
value coincides with `expDecayDiag n r β q i`. -/
theorem singularValues_expDecayMatrix {n r : ℕ} {β q : ℝ} (hβ : 1 ≤ β) (hq : 0 ≤ q) (i : Fin n) :
    (toEuclideanLin (expDecayMatrix n r β q)).singularValues i = expDecayDiag n r β q i :=
  singularValues_diagonal_antitone (expDecayDiag_nonneg (by linarith) q)
    (antitone_expDecayDiag n r hβ hq) i

/-- **Exact spectral norm of `expDecayMatrix`**: when `1 ≤ r`, `r ≤ n`, `1 ≤ β`, and `0 ≤ q`,
`‖expDecayMatrix n r β q‖ = β`. -/
theorem l2_opNorm_expDecayMatrix {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {β q : ℝ}
    (hβ : 1 ≤ β) (hq : 0 ≤ q) : ‖expDecayMatrix n r β q‖ = β := by
  have hn : 0 < n := lt_of_lt_of_le hr hrn
  rw [expDecayMatrix_def, l2_opNorm_diagonal_antitone_zero hn
    (expDecayDiag_nonneg (by linarith) q) (antitone_expDecayDiag n r hβ hq), expDecayDiag_apply]
  simp only [show 0 < r from hr, ↓reduceIte]

/-- **Closed-form Nyström heuristic ratio for `expDecayMatrix`**: for `1 ≤ r`, `k < n`, `1 ≤ β`,
and `0 ≤ q`, the ratio `σ_k / ‖A‖` equals `1` on the leading plateau `k < r` and drops to
`10 ^ (-(k - r + 1) * q) / β` for `r ≤ k`. -/
theorem nystromHeuristicRatio_expDecayMatrix {n r k : ℕ} (hr : 1 ≤ r) (hkn : k < n)
    {β q : ℝ} (hβ : 1 ≤ β) (hq : 0 ≤ q) :
    nystromHeuristicRatio (expDecayMatrix n r β q) k =
      if k < r then 1 else (10 : ℝ) ^ (-(((k - r + 1 : ℕ) : ℝ) * q)) / β := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  have hnorm : ‖expDecayMatrix n r β q‖ = β := by
    rw [expDecayMatrix_def, l2_opNorm_diagonal_antitone_zero hn
      (expDecayDiag_nonneg (by linarith) q) (antitone_expDecayDiag n r hβ hq), expDecayDiag_apply]
    simp only [show 0 < r from hr, ↓reduceIte]
  rw [nystromHeuristicRatio_def, singularValues_expDecayMatrix hβ hq ⟨k, hkn⟩, hnorm,
    expDecayDiag_apply]
  split_ifs with hkr
  · exact div_self (by linarith)
  · rw [neg_mul]

/-- Plateau specialization (`k < r`, `k < n`) of `nystromHeuristicRatio_expDecayMatrix`. -/
theorem nystromHeuristicRatio_expDecayMatrix_of_lt {n r k : ℕ} (hkr : k < r) (hkn : k < n)
    {β q : ℝ} (hβ : 1 ≤ β) (hq : 0 ≤ q) :
    nystromHeuristicRatio (expDecayMatrix n r β q) k = 1 := by
  rw [nystromHeuristicRatio_expDecayMatrix (by omega) hkn hβ hq]; simp only [hkr, ↓reduceIte]

/-- Tail specialization (`1 ≤ r`, `r ≤ k`, `k < n`) of `nystromHeuristicRatio_expDecayMatrix`. -/
theorem nystromHeuristicRatio_expDecayMatrix_of_le {n r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hkn : k < n) {β q : ℝ} (hβ : 1 ≤ β) (hq : 0 ≤ q) :
    nystromHeuristicRatio (expDecayMatrix n r β q) k =
      (10 : ℝ) ^ (-(((k - r + 1 : ℕ) : ℝ) * q)) / β := by
  rw [nystromHeuristicRatio_expDecayMatrix hr hkn hβ hq]; simp only [not_lt.mpr hrk, ↓reduceIte]

end ExponentialDecay

section PolynomialDecay

/-- Diagonal entries of the synthetic **polynomial spectral-decay** family: a leading plateau of
`r` entries equal to `β` followed by polynomially decaying entries `(i - r + 2) ^ (-p)`. -/
noncomputable def polyDecayDiag (n r : ℕ) (β p : ℝ) (i : Fin n) : ℝ :=
  if (i : ℕ) < r then β else (((i : ℕ) - r + 2 : ℕ) : ℝ) ^ (-p)
/-- Definitional expansion of `polyDecayDiag`. -/
theorem polyDecayDiag_def (n r : ℕ) (β p : ℝ) :
    polyDecayDiag n r β p = fun i : Fin n ↦
      if (i : ℕ) < r then β else (((i : ℕ) - r + 2 : ℕ) : ℝ) ^ (-p) := by rfl
@[simp, grind =] theorem polyDecayDiag_apply (n r : ℕ) (β p : ℝ) (i : Fin n) :
    polyDecayDiag n r β p i =
      if (i : ℕ) < r then β else (((i : ℕ) - r + 2 : ℕ) : ℝ) ^ (-p) := by rfl
/-- Nonnegativity of `polyDecayDiag` when `0 ≤ β`. -/
theorem polyDecayDiag_nonneg {n r : ℕ} {β : ℝ} (hβ : 0 ≤ β) (p : ℝ) (i : Fin n) :
    0 ≤ polyDecayDiag n r β p i := by
  rw [polyDecayDiag_apply]; split_ifs; exacts [hβ, Real.rpow_nonneg (Nat.cast_nonneg _) _]
/-- Strict positivity of `polyDecayDiag` when `0 < β`. -/
theorem polyDecayDiag_pos {n r : ℕ} {β : ℝ} (hβ : 0 < β) (p : ℝ) (i : Fin n) :
    0 < polyDecayDiag n r β p i := by
  rw [polyDecayDiag_apply]; split_ifs
  exacts [hβ, Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) _]

/-- `polyDecayDiag n r β p` is antitone on `Fin n` whenever `1 ≤ β` and `0 ≤ p`. -/
theorem antitone_polyDecayDiag (n r : ℕ) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 ≤ p) :
    Antitone (polyDecayDiag n r β p) := by
  intro i j hij
  have hij_nat : (i : ℕ) ≤ (j : ℕ) := Fin.val_le_of_le hij
  rw [polyDecayDiag_apply, polyDecayDiag_apply]
  by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [hi, hj, ↓reduceIte]
  · exact le_rfl
  · have h1 : (1 : ℝ) ≤ (((j : ℕ) - r + 2 : ℕ) : ℝ) := Nat.one_le_cast.mpr (by omega)
    exact (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hp)).trans hβ
  · exact absurd (lt_of_le_of_lt hij_nat hj) hi
  · set a : ℝ := (((i : ℕ) - r + 2 : ℕ) : ℝ)
    set b : ℝ := (((j : ℕ) - r + 2 : ℕ) : ℝ)
    have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
    have hab : a ≤ b :=
      Nat.cast_le.mpr (Nat.add_le_add_right (Nat.sub_le_sub_right hij_nat r) 2)
    rw [Real.rpow_neg (le_trans ha_pos.le hab) p, Real.rpow_neg ha_pos.le p]
    exact inv_anti₀ (Real.rpow_pos_of_pos ha_pos p) (Real.rpow_le_rpow ha_pos.le hab hp)

/-- The `n × n` diagonal **polynomial spectral-decay benchmark matrix**
`diag(β, ..., β, 2 ^ (-p), 3 ^ (-p), ..., (n - r + 1) ^ (-p))`. -/
noncomputable def polyDecayMatrix (n r : ℕ) (β p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  diagonal (polyDecayDiag n r β p)
/-- Definitional expansion of `polyDecayMatrix`. -/
theorem polyDecayMatrix_def (n r : ℕ) (β p : ℝ) :
    polyDecayMatrix n r β p = diagonal (polyDecayDiag n r β p) := by rfl
@[simp, grind =] theorem polyDecayMatrix_apply (n r : ℕ) (β p : ℝ) (i j : Fin n) :
    polyDecayMatrix n r β p i j = if i = j then polyDecayDiag n r β p i else 0 := by
  exact diagonal_apply (polyDecayDiag n r β p) i j
/-- Symmetry of `polyDecayMatrix`. -/
theorem isSymm_polyDecayMatrix (n r : ℕ) (β p : ℝ) : (polyDecayMatrix n r β p).IsSymm :=
  isSymm_diagonal _
/-- Positive semidefiniteness of `polyDecayMatrix` when `0 ≤ β`. -/
theorem posSemidef_polyDecayMatrix (n r : ℕ) {β : ℝ} (hβ : 0 ≤ β) (p : ℝ) :
    (polyDecayMatrix n r β p).PosSemidef := PosSemidef.diagonal (polyDecayDiag_nonneg hβ p)
/-- Strict positive definiteness of `polyDecayMatrix` when `0 < β`. -/
theorem posDef_polyDecayMatrix (n r : ℕ) {β : ℝ} (hβ : 0 < β) (p : ℝ) :
    (polyDecayMatrix n r β p).PosDef := PosDef.diagonal (polyDecayDiag_pos hβ p)

/-- Exact singular values of `polyDecayMatrix` when `1 ≤ β` and `0 ≤ p`: the `i`-th singular
value coincides with `polyDecayDiag n r β p i`. -/
theorem singularValues_polyDecayMatrix {n r : ℕ} {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 ≤ p) (i : Fin n) :
    (toEuclideanLin (polyDecayMatrix n r β p)).singularValues i = polyDecayDiag n r β p i :=
  singularValues_diagonal_antitone (polyDecayDiag_nonneg (by linarith) p)
    (antitone_polyDecayDiag n r hβ hp) i

/-- **Exact spectral norm of `polyDecayMatrix`**: when `1 ≤ r`, `r ≤ n`, `1 ≤ β`, and `0 ≤ p`,
`‖polyDecayMatrix n r β p‖ = β`. -/
theorem l2_opNorm_polyDecayMatrix {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {β p : ℝ}
    (hβ : 1 ≤ β) (hp : 0 ≤ p) : ‖polyDecayMatrix n r β p‖ = β := by
  have hn : 0 < n := lt_of_lt_of_le hr hrn
  rw [polyDecayMatrix_def, l2_opNorm_diagonal_antitone_zero hn
    (polyDecayDiag_nonneg (by linarith) p) (antitone_polyDecayDiag n r hβ hp), polyDecayDiag_apply]
  simp only [show 0 < r from hr, ↓reduceIte]

/-- **Closed-form Nyström heuristic ratio for `polyDecayMatrix`**: for `1 ≤ r`, `k < n`, `1 ≤ β`,
and `0 ≤ p`, the ratio `σ_k / ‖A‖` equals `1` on the leading plateau `k < r` and drops to
`(k - r + 2) ^ (-p) / β` for `r ≤ k`. -/
theorem nystromHeuristicRatio_polyDecayMatrix {n r k : ℕ} (hr : 1 ≤ r) (hkn : k < n)
    {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 ≤ p) :
    nystromHeuristicRatio (polyDecayMatrix n r β p) k =
      if k < r then 1 else (((k - r + 2 : ℕ) : ℝ) ^ (-p)) / β := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  have hnorm : ‖polyDecayMatrix n r β p‖ = β := by
    rw [polyDecayMatrix_def, l2_opNorm_diagonal_antitone_zero hn
      (polyDecayDiag_nonneg (by linarith) p) (antitone_polyDecayDiag n r hβ hp),
      polyDecayDiag_apply]
    simp only [show 0 < r from hr, ↓reduceIte]
  rw [nystromHeuristicRatio_def, singularValues_polyDecayMatrix hβ hp ⟨k, hkn⟩, hnorm,
    polyDecayDiag_apply]
  split_ifs with hkr
  · exact div_self (by linarith)
  · rfl

/-- Plateau specialization (`k < r`, `k < n`) of `nystromHeuristicRatio_polyDecayMatrix`. -/
theorem nystromHeuristicRatio_polyDecayMatrix_of_lt {n r k : ℕ} (hkr : k < r) (hkn : k < n)
    {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 ≤ p) :
    nystromHeuristicRatio (polyDecayMatrix n r β p) k = 1 := by
  rw [nystromHeuristicRatio_polyDecayMatrix (by omega) hkn hβ hp]; simp only [hkr, ↓reduceIte]

/-- Tail specialization (`1 ≤ r`, `r ≤ k`, `k < n`) of `nystromHeuristicRatio_polyDecayMatrix`. -/
theorem nystromHeuristicRatio_polyDecayMatrix_of_le {n r k : ℕ} (hr : 1 ≤ r) (hrk : r ≤ k)
    (hkn : k < n) {β p : ℝ} (hβ : 1 ≤ β) (hp : 0 ≤ p) :
    nystromHeuristicRatio (polyDecayMatrix n r β p) k = (((k - r + 2 : ℕ) : ℝ) ^ (-p)) / β := by
  rw [nystromHeuristicRatio_polyDecayMatrix hr hkn hβ hp]; simp only [not_lt.mpr hrk, ↓reduceIte]

end PolynomialDecay

section PsdNoise

/-- The `n × n` **positive semidefinite noise benchmark matrix**
`diag(β, ..., β, 0, ..., 0) + (ξ / n) • (G * Gᵀ)`. -/
noncomputable def psdNoiseMatrix (n r : ℕ) (β ξ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  diagonal (fun i : Fin n ↦ if (i : ℕ) < r then β else 0) + (ξ / (n : ℝ)) • (G * Gᵀ)
/-- Definitional expansion of `psdNoiseMatrix`. -/
theorem psdNoiseMatrix_def (n r : ℕ) (β ξ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    psdNoiseMatrix n r β ξ G =
      diagonal (fun i : Fin n ↦ if (i : ℕ) < r then β else 0) + (ξ / (n : ℝ)) • (G * Gᵀ) := by rfl
@[simp, grind =]
theorem psdNoiseMatrix_zero_noise (n r : ℕ) (β : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    psdNoiseMatrix n r β 0 G = diagonal (fun i : Fin n ↦ if (i : ℕ) < r then β else 0) := by
  simp [psdNoiseMatrix_def]
@[simp, grind =] theorem psdNoiseMatrix_zero_right (n r : ℕ) (β ξ : ℝ) :
    psdNoiseMatrix n r β ξ 0 = diagonal (fun i : Fin n ↦ if (i : ℕ) < r then β else 0) := by
  simp [psdNoiseMatrix_def]

/-- Symmetry of `psdNoiseMatrix`. -/
theorem isSymm_psdNoiseMatrix (n r : ℕ) (β ξ : ℝ) (G : Matrix (Fin n) (Fin n) ℝ) :
    (psdNoiseMatrix n r β ξ G).IsSymm := by
  rw [psdNoiseMatrix_def]
  have hGG : (G * Gᵀ).IsSymm := by rw [IsSymm, transpose_mul, transpose_transpose]
  exact (isSymm_diagonal _).add (hGG.smul _)

/-- Positive semidefiniteness of `psdNoiseMatrix` when `0 ≤ β` and `0 ≤ ξ`. -/
theorem posSemidef_psdNoiseMatrix (n r : ℕ) {β ξ : ℝ} (hβ : 0 ≤ β) (hξ : 0 ≤ ξ)
    (G : Matrix (Fin n) (Fin n) ℝ) : (psdNoiseMatrix n r β ξ G).PosSemidef := by
  rw [psdNoiseMatrix_def]
  have hdiag : (diagonal fun i : Fin n ↦ if (i : ℕ) < r then β else (0 : ℝ)).PosSemidef :=
    PosSemidef.diagonal fun i ↦ by split_ifs; exacts [hβ, le_rfl]
  have hGG : (G * Gᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
  exact hdiag.add (hGG.smul (div_nonneg hξ (Nat.cast_nonneg n)))

/-- Loewner lower bound `diag(β, ..., β, 0, ..., 0) ≤ psdNoiseMatrix n r β ξ G` when `0 ≤ ξ`. -/
theorem diagonal_le_psdNoiseMatrix (n r : ℕ) (β : ℝ) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (G : Matrix (Fin n) (Fin n) ℝ) :
    diagonal (fun i : Fin n ↦ if (i : ℕ) < r then β else 0) ≤ psdNoiseMatrix n r β ξ G := by
  rw [Matrix.le_iff, psdNoiseMatrix_def, add_sub_cancel_left]
  have hGG : (G * Gᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose G
  exact hGG.smul (div_nonneg hξ (Nat.cast_nonneg n))

/-- **Spectral norm lower bound for `psdNoiseMatrix`**: when `1 ≤ r`, `r ≤ n`, `0 ≤ β`, and `0 ≤ ξ`,
`β ≤ ‖psdNoiseMatrix n r β ξ G‖`. -/
theorem le_l2_opNorm_psdNoiseMatrix {n r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) {β ξ : ℝ}
    (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (G : Matrix (Fin n) (Fin n) ℝ) :
    β ≤ ‖psdNoiseMatrix n r β ξ G‖ := by
  have hn : 0 < n := lt_of_lt_of_le hr hrn
  let w : Fin n → ℝ := fun i ↦ if (i : ℕ) < r then β else 0
  have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by dsimp only [w]; split_ifs; exacts [hβ, le_rfl]
  have hw_anti : Antitone w := fun i j hij ↦ by
    have hij_nat : (i : ℕ) ≤ (j : ℕ) := Fin.val_le_of_le hij
    dsimp only [w]
    by_cases hi : (i : ℕ) < r <;> by_cases hj : (j : ℕ) < r <;> simp only [hi, hj, ↓reduceIte]
    exacts [le_rfl, hβ, absurd (lt_of_le_of_lt hij_nat hj) hi, le_rfl]
  have hD_norm : ‖diagonal w‖ = β := by
    rw [l2_opNorm_diagonal_antitone_zero hn hw_nn hw_anti]
    simp only [w, show 0 < r from hr, ↓reduceIte]
  calc β = ‖diagonal w‖ := hD_norm.symm
    _ ≤ ‖psdNoiseMatrix n r β ξ G‖ :=
        posSemidef_l2_opNorm_le_of_le (PosSemidef.diagonal hw_nn)
          (posSemidef_psdNoiseMatrix n r hβ hξ G) (diagonal_le_psdNoiseMatrix n r β hξ G)

/-- **Spectral norm upper bound for `psdNoiseMatrix`**: when `1 ≤ n`, `0 ≤ β`, and `0 ≤ ξ`,
`‖psdNoiseMatrix n r β ξ G‖ ≤ β + (ξ / n) * ‖G‖ ^ 2`. -/
theorem l2_opNorm_psdNoiseMatrix_le {n : ℕ} (hn : 1 ≤ n) (r : ℕ) {β ξ : ℝ}
    (hβ : 0 ≤ β) (hξ : 0 ≤ ξ) (G : Matrix (Fin n) (Fin n) ℝ) :
    ‖psdNoiseMatrix n r β ξ G‖ ≤ β + (ξ / (n : ℝ)) * ‖G‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hD_le : ‖diagonal (fun i : Fin n ↦ if (i : ℕ) < r then β else 0)‖ ≤ β := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hβ]
    intro i; split_ifs <;> simp [abs_of_nonneg hβ, hβ]
  have hGG_norm : ‖(ξ / (n : ℝ)) • (G * Gᵀ)‖ = (ξ / (n : ℝ)) * ‖G‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hξ hn_pos.le),
      ← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose,
      CStarRing.norm_self_mul_star, sq]
  rw [psdNoiseMatrix_def]; exact (norm_add_le _ _).trans (by linarith)

end PsdNoise

/-! ### 2. Left-Preconditioned Shifted Linear System Equivalence & Similarity -/

section LeftPreconditionedPCG

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- **Equivalence of the shifted system and left-preconditioned PCG system**: when `Ûᵀ * Û = 1`,
`0 < lam_k + μ`, and `∀ i, lam_k ≤ θ i`, solving `(P̂⁻¹ * (A + μ • 1)) *ᵥ x = P̂⁻¹ *ᵥ b` is
equivalent to solving `(A + μ • 1) *ᵥ x = b`. -/
theorem mulVec_nystromLMPInv_mul_shifted_eq_iff {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i)
    (A : Matrix n n ℝ) (x b : n → ℝ) :
    (nystromLMPInv Û θ lam_k μ * (A + μ • 1)) *ᵥ x = nystromLMPInv Û θ lam_k μ *ᵥ b ↔
      (A + μ • 1) *ᵥ x = b := by
  rw [← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.mpr (posDef_nystromLMPInv hÛ hlam_μ hθ).isUnit).eq_iff

/-- Invertibility (`IsUnit`) of the positive definite square root
`CFC.sqrt (nystromLMPInv Û θ lam_k μ)` when `Ûᵀ * Û = 1`, `0 < lam_k + μ`, and
`∀ i, lam_k ≤ θ i`. -/
theorem isUnit_sqrt_nystromLMPInv {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    IsUnit (CFC.sqrt (nystromLMPInv Û θ lam_k μ)) := by
  set S := CFC.sqrt (nystromLMPInv Û θ lam_k μ)
  have hpd := posDef_nystromLMPInv hÛ hlam_μ hθ
  have hsq : S * S = nystromLMPInv Û θ lam_k μ := CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg
  have hdet : S.det * S.det ≠ 0 := by rw [← det_mul, hsq]; exact hpd.det_pos.ne'
  exact (isUnit_iff_isUnit_det S).mpr (isUnit_iff_ne_zero.mpr (mul_self_ne_zero.mp hdet))

/-- **Exact similarity between split and left Nyström preconditioning**: conjugating the symmetric
split-preconditioned matrix `splitPrecondShifted A Û θ lam_k μ` by
`CFC.sqrt (nystromLMPInv Û θ lam_k μ)` recovers the left-preconditioned PCG operator
`nystromLMPInv Û θ lam_k μ * (A + μ • 1)`. -/
theorem conj_sqrt_splitPrecondShifted_eq_leftPrecond {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i)
    (A : Matrix n n ℝ) :
    CFC.sqrt (nystromLMPInv Û θ lam_k μ) * splitPrecondShifted A Û θ lam_k μ *
        (CFC.sqrt (nystromLMPInv Û θ lam_k μ))⁻¹ =
      nystromLMPInv Û θ lam_k μ * (A + μ • 1) := by
  set S := CFC.sqrt (nystromLMPInv Û θ lam_k μ)
  have hpd := posDef_nystromLMPInv hÛ hlam_μ hθ
  have hSS : S * S = nystromLMPInv Û θ lam_k μ := CFC.sqrt_mul_sqrt_self _ hpd.posSemidef.nonneg
  have hS_inv : S * S⁻¹ = 1 :=
    Matrix.mul_nonsing_inv S ((isUnit_iff_isUnit_det S).mp (isUnit_sqrt_nystromLMPInv hÛ hlam_μ hθ))
  calc S * splitPrecondShifted A Û θ lam_k μ * S⁻¹
      = (S * S) * (A + μ • 1) * (S * S⁻¹) := by
          rw [splitPrecondShifted_def]
          change S * (S * (A + μ • 1) * S) * S⁻¹ = (S * S) * (A + μ • 1) * (S * S⁻¹)
          simp only [Matrix.mul_assoc]
    _ = nystromLMPInv Û θ lam_k μ * (A + μ • 1) := by rw [hSS, hS_inv, Matrix.mul_one]

end LeftPreconditionedPCG

/-! ### 3. Entrywise Exponential & Gaussian RBF Kernel Ridge Regression -/

section EntrywiseExp

private lemma posSemidef_of_support_submatrix {n : Type*} {M : Matrix n n ℝ}
    (hM : M.IsHermitian)
    (hfin : ∀ s : Finset n, (M.submatrix ((↑) : s → n) ((↑) : s → n)).PosSemidef) :
    M.PosSemidef := by
  classical
  refine ⟨hM, fun x ↦ ?_⟩
  let z : x.support → ℝ := fun i ↦ x i
  have hnn := (hfin x.support).dotProduct_mulVec_nonneg z
  have heq : star z ⬝ᵥ M.submatrix ((↑) : x.support → n) ((↑) : x.support → n) *ᵥ z =
      x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (M i j * xj) := by
    simp only [z, dotProduct, mulVec, Pi.star_apply, star_trivial, submatrix_apply,
      Finset.mul_sum, Finsupp.sum]
    rw [Finset.sum_subtype x.support (fun _ ↦ Iff.rfl)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_subtype x.support (fun _ ↦ Iff.rfl)]
  simpa only [mul_assoc, ← heq] using hnn

private lemma exp_entrywise_finite {n : Type*} [Finite n] {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : (Matrix.of fun i j ↦ Real.exp (G i j)).PosSemidef := by
  cases nonempty_fintype n
  have hpow : ∀ m : ℕ, (Matrix.of fun i j : n ↦ (G i j) ^ m).PosSemidef := fun m ↦ by
    induction m with
    | zero =>
      convert posSemidef_vecMulVec_self_star (fun _ : n ↦ (1 : ℝ)) using 1
      ext i j; simp [vecMulVec_apply]
    | succ m ih =>
      have hsucc : (Matrix.of fun i j : n ↦ (G i j) ^ (m + 1)) =
          (Matrix.of fun i j : n ↦ (G i j) ^ m) ⊙ G := by ext i j; simp [pow_succ]
      exact hsucc ▸ ih.hadamard hG
  have hsymm : (Matrix.of fun i j ↦ Real.exp (G i j)).IsHermitian := by
    ext i j; simp only [conjTranspose_apply, star_trivial, Matrix.of_apply]
    rw [show G j i = G i j by simpa using congrFun (congrFun hG.isHermitian i) j]
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hsymm, fun x ↦ ?_⟩
  let term : ℕ → ℝ := fun m ↦
    star x ⬝ᵥ (((m.factorial : ℝ)⁻¹) • Matrix.of fun i j : n ↦ (G i j) ^ m) *ᵥ x
  have hterm_nn : ∀ m : ℕ, 0 ≤ term m := fun m ↦
    ((hpow m).smul (inv_nonneg.mpr (Nat.cast_nonneg m.factorial))).dotProduct_mulVec_nonneg x
  have hhasSum : HasSum term (star x ⬝ᵥ (Matrix.of fun i j ↦ Real.exp (G i j)) *ᵥ x) := by
    have htarget : star x ⬝ᵥ (Matrix.of fun i j ↦ Real.exp (G i j)) *ᵥ x =
        ∑ i : n, ∑ j : n, x i * Real.exp (G i j) * x j := by
      simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hterm_eq : ∀ m : ℕ,
        term m = ∑ i : n, ∑ j : n, x i * ((G i j) ^ m / (m.factorial : ℝ)) * x j := fun m ↦ by
      simp only [term, dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.smul_apply,
        Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [htarget, funext hterm_eq]
    refine hasSum_sum fun i _ ↦ hasSum_sum fun j _ ↦ ?_
    have hexp : HasSum (fun m : ℕ ↦ (G i j) ^ m / (m.factorial : ℝ)) (Real.exp (G i j)) := by
      simpa only [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (G i j)
    exact (hexp.mul_left (x i)).mul_right (x j)
  exact hhasSum.nonneg hterm_nn

/-- **Entrywise exponential of a positive semidefinite matrix**: if `G : Matrix n n ℝ` is positive
semidefinite on any index type `n`, then `Matrix.of fun i j ↦ Real.exp (G i j)` is positive
semidefinite, proved by summing nonnegative Hadamard powers (`Matrix.PosSemidef.hadamard`) in the
exponential series on finite supports. -/
theorem posSemidef_exp_entrywise {n : Type*} {G : Matrix n n ℝ}
    (hG : G.PosSemidef) : (Matrix.of fun i j ↦ Real.exp (G i j)).PosSemidef := by
  refine posSemidef_of_support_submatrix ?_ fun s ↦ exp_entrywise_finite (hG.submatrix _)
  ext i j; simp only [conjTranspose_apply, star_trivial, Matrix.of_apply]
  rw [show G j i = G i j by simpa using congrFun (congrFun hG.isHermitian i) j]

end EntrywiseExp

section GaussianKernelBasic

variable {n E : Type*} [SeminormedAddCommGroup E]

/-- The **Gaussian radial basis function (RBF) kernel matrix** with entries
`A_{ij} = exp(- ‖y i - y j‖ ^ 2 / (2 * σ ^ 2))` for sample points `y : n → E` and bandwidth `σ : ℝ`
(evaluating to the all-ones matrix when `σ = 0` via `/ 0 = 0`). -/
noncomputable def gaussianKernelMatrix (y : n → E) (σ : ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ Real.exp (- ‖y i - y j‖ ^ 2 / (2 * σ ^ 2))
/-- Definitional expansion of `gaussianKernelMatrix`. -/
theorem gaussianKernelMatrix_def (y : n → E) (σ : ℝ) :
    gaussianKernelMatrix y σ =
      Matrix.of fun i j ↦ Real.exp (- ‖y i - y j‖ ^ 2 / (2 * σ ^ 2)) := by rfl
@[simp, grind =] theorem gaussianKernelMatrix_apply (y : n → E) (σ : ℝ) (i j : n) :
    gaussianKernelMatrix y σ i j = Real.exp (- ‖y i - y j‖ ^ 2 / (2 * σ ^ 2)) := by rfl
/-- Every diagonal entry of `gaussianKernelMatrix` equals `1`. -/
@[grind =] theorem gaussianKernelMatrix_apply_same (y : n → E) (σ : ℝ) (i : n) :
    gaussianKernelMatrix y σ i i = 1 := by simp [gaussianKernelMatrix_apply]
/-- Every entry of `gaussianKernelMatrix` is strictly positive. -/
theorem gaussianKernelMatrix_apply_pos (y : n → E) (σ : ℝ) (i j : n) :
    0 < gaussianKernelMatrix y σ i j := by rw [gaussianKernelMatrix_apply]; exact Real.exp_pos _
/-- Every entry of `gaussianKernelMatrix` is bounded above by `1`. -/
theorem gaussianKernelMatrix_apply_le_one (y : n → E) (σ : ℝ) (i j : n) :
    gaussianKernelMatrix y σ i j ≤ 1 := by
  rw [gaussianKernelMatrix_apply, Real.exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)

/-- Off-diagonal entries at separated points (`‖y i - y j‖ ≠ 0`) with nonzero bandwidth (`σ ≠ 0`)
are strictly smaller than `1`. -/
theorem gaussianKernelMatrix_apply_lt_one {y : n → E} {σ : ℝ} {i j : n}
    (hy : ‖y i - y j‖ ≠ 0) (hσ : σ ≠ 0) : gaussianKernelMatrix y σ i j < 1 := by
  rw [gaussianKernelMatrix_apply, Real.exp_lt_one_iff]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (sq_pos_of_ne_zero hy))
    (mul_pos zero_lt_two (sq_pos_of_ne_zero hσ))

/-- Symmetry of `gaussianKernelMatrix`. -/
theorem isSymm_gaussianKernelMatrix (y : n → E) (σ : ℝ) :
    (gaussianKernelMatrix y σ).IsSymm := by
  ext i j; simp only [transpose_apply, gaussianKernelMatrix_apply, norm_sub_rev (y j) (y i)]

/-- Exact trace `(gaussianKernelMatrix y σ).trace = Fintype.card n` on any finite index set. -/
theorem trace_gaussianKernelMatrix [Fintype n] (y : n → E) (σ : ℝ) :
    (gaussianKernelMatrix y σ).trace = (Fintype.card n : ℝ) := by simp [Matrix.trace, Matrix.diag]

end GaussianKernelBasic

section GaussianKernelPosSemidef

private lemma posSemidef_gaussianKernelMatrix_finite {n E : Type*} [Finite n]
    [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (y : n → E) (σ : ℝ) :
    (gaussianKernelMatrix y σ).PosSemidef := by
  cases nonempty_fintype n
  let G : Matrix n n ℝ := Matrix.of fun i j ↦ (σ ^ 2)⁻¹ * inner ℝ (y i) (y j)
  have hG_psd : G.PosSemidef := by
    refine posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i j; simp [G, real_inner_comm], fun x ↦ ?_⟩
    have hquad : star x ⬝ᵥ G *ᵥ x =
        (σ ^ 2)⁻¹ * inner ℝ (∑ i : n, x i • y i) (∑ j : n, x j • y j) := by
      rw [sum_inner]
      simp only [G, dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply,
        Finset.mul_sum, inner_sum, real_inner_smul_left, real_inner_smul_right]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hquad]; exact mul_nonneg (inv_nonneg.mpr (sq_nonneg σ)) real_inner_self_nonneg
  have hexp_psd := posSemidef_exp_entrywise hG_psd
  let d : n → ℝ := fun i ↦ Real.exp (- ‖y i‖ ^ 2 / (2 * σ ^ 2))
  have hentry : ∀ i j : n,
      gaussianKernelMatrix y σ i j = d i * Real.exp (G i j) * d j := fun i j ↦ by
    simp only [gaussianKernelMatrix_apply, d, G, Matrix.of_apply, ← Real.exp_add]; congr 1
    by_cases hσ : σ = 0
    · simp [hσ]
    · rw [norm_sub_sq_real]; field_simp [hσ]; ring
  have hK_herm : (gaussianKernelMatrix y σ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_gaussianKernelMatrix y σ
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨hK_herm, fun x ↦ ?_⟩
  let z : n → ℝ := fun i ↦ d i * x i
  have hquad_eq : star x ⬝ᵥ gaussianKernelMatrix y σ *ᵥ x =
      star z ⬝ᵥ (Matrix.of fun i j ↦ Real.exp (G i j)) *ᵥ z := by
    simp only [dotProduct, mulVec, Pi.star_apply, star_trivial, Matrix.of_apply, Finset.mul_sum, z]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hentry i j]; ring
  rw [hquad_eq]; exact hexp_psd.dotProduct_mulVec_nonneg z

variable {n E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Mercer / Bochner positive semidefiniteness of `gaussianKernelMatrix`**: for every sample
family `y : n → E` in a real inner-product space and every `σ : ℝ` (including `σ ≤ 0`),
`(gaussianKernelMatrix y σ).PosSemidef`. -/
theorem posSemidef_gaussianKernelMatrix (y : n → E) (σ : ℝ) :
    (gaussianKernelMatrix y σ).PosSemidef := by
  have hK_herm : (gaussianKernelMatrix y σ).IsHermitian := by
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact isSymm_gaussianKernelMatrix y σ
  exact posSemidef_of_support_submatrix hK_herm fun s ↦
    posSemidef_gaussianKernelMatrix_finite (fun i : s ↦ y i) σ

/-- **Kernel ridge regression shifted SPD theorem**: for any `0 < μ`, any sample family `y : n → E`
in a real inner-product space, and any `σ : ℝ`, `(gaussianKernelMatrix y σ + μ • 1).PosDef`. -/
theorem posDef_gaussianKernelMatrix_add_smul_one [DecidableEq n] (y : n → E) (σ : ℝ)
    {μ : ℝ} (hμ : 0 < μ) : (gaussianKernelMatrix y σ + μ • 1).PosDef := by
  rw [add_comm]; exact (PosDef.one.smul hμ).add_posSemidef (posSemidef_gaussianKernelMatrix y σ)

end GaussianKernelPosSemidef

/-! ### 4. Quarter-Precision (`fp8-e5m2` and `fp8-e4m3`) Breakdown of `n * u_p < 1` -/

section QuarterPrecisionBreakdown

private lemma one_lt_mul_inv_nat_iff {m : ℕ} (hm : 0 < m) (n : ℕ) :
    1 < (n : ℝ) * (1 / (m : ℝ)) ↔ m + 1 ≤ n := by
  rw [mul_one_div, one_lt_div (Nat.cast_pos.mpr hm), Nat.cast_lt]; omega

/-- Exact threshold for the `fp8-e5m2` unit roundoff (`u = 2⁻³ = 1 / 8`):
`1 < (n : ℝ) * FloatingPoint.fp8E5M2UnitRoundoff ↔ 9 ≤ n`. -/
theorem one_lt_mul_fp8E5M2UnitRoundoff_iff (n : ℕ) :
    1 < (n : ℝ) * FloatingPoint.fp8E5M2UnitRoundoff ↔ 9 ≤ n := by
  rw [FloatingPoint.fp8E5M2UnitRoundoff_eq]
  simpa using one_lt_mul_inv_nat_iff (m := 8) (by decide) n
/-- Exact threshold for the `fp8-e4m3` unit roundoff (`u = 2⁻⁴ = 1 / 16`):
`1 < (n : ℝ) * FloatingPoint.fp8E4M3UnitRoundoff ↔ 17 ≤ n`. -/
theorem one_lt_mul_fp8E4M3UnitRoundoff_iff (n : ℕ) :
    1 < (n : ℝ) * FloatingPoint.fp8E4M3UnitRoundoff ↔ 17 ≤ n := by
  rw [FloatingPoint.fp8E4M3UnitRoundoff_eq]
  simpa using one_lt_mul_inv_nat_iff (m := 16) (by decide) n
/-- Exact threshold for the `fp8-e5m2` machine epsilon (`ε_mach = 2⁻² = 1 / 4`, quoted as `0.25` in
the source prose): `1 < (n : ℝ) * FloatingPoint.fp8E5M2MachineEps ↔ 5 ≤ n`. -/
theorem one_lt_mul_fp8E5M2MachineEps_iff (n : ℕ) :
    1 < (n : ℝ) * FloatingPoint.fp8E5M2MachineEps ↔ 5 ≤ n := by
  rw [FloatingPoint.fp8E5M2MachineEps_eq]
  simpa using one_lt_mul_inv_nat_iff (m := 4) (by decide) n
/-- Exact threshold for the `fp8-e4m3` machine epsilon (`ε_mach = 2⁻³ = 1 / 8`, quoted as `0.125`
in the source prose): `1 < (n : ℝ) * FloatingPoint.fp8E4M3MachineEps ↔ 9 ≤ n`. -/
theorem one_lt_mul_fp8E4M3MachineEps_iff (n : ℕ) :
    1 < (n : ℝ) * FloatingPoint.fp8E4M3MachineEps ↔ 9 ≤ n := by
  rw [FloatingPoint.fp8E4M3MachineEps_eq]
  simpa using one_lt_mul_inv_nat_iff (m := 8) (by decide) n
/-- Separation witness at `n = 5` between `fp8-e5m2` unit roundoff (`1 / 8`) and machine epsilon
(`1 / 4`): `5 * u_p < 1` still holds for unit roundoff while `1 < 5 * ε_mach`. -/
theorem not_one_lt_five_mul_fp8E5M2UnitRoundoff :
    ¬ (1 < (5 : ℝ) * FloatingPoint.fp8E5M2UnitRoundoff) ∧
      1 < (5 : ℝ) * FloatingPoint.fp8E5M2MachineEps :=
  ⟨by simpa using mt (one_lt_mul_fp8E5M2UnitRoundoff_iff 5).mp (by omega),
   by simpa using (one_lt_mul_fp8E5M2MachineEps_iff 5).mpr (by omega)⟩
/-- Separation witness at `n = 9` between `fp8-e4m3` unit roundoff (`1 / 16`) and machine epsilon
(`1 / 8`): `9 * u_p < 1` still holds for unit roundoff while `1 < 9 * ε_mach`. -/
theorem not_one_lt_nine_mul_fp8E4M3UnitRoundoff :
    ¬ (1 < (9 : ℝ) * FloatingPoint.fp8E4M3UnitRoundoff) ∧
      1 < (9 : ℝ) * FloatingPoint.fp8E4M3MachineEps :=
  ⟨by simpa using mt (one_lt_mul_fp8E4M3UnitRoundoff_iff 9).mp (by omega),
   by simpa using (one_lt_mul_fp8E4M3MachineEps_iff 9).mpr (by omega)⟩

/-- **Sign-flip breakdown of `FloatingPoint.gammaConst`**: whenever `1 < (n : ℝ) * u`, the
denominator `1 - n * u` becomes strictly negative while the numerator `n * u > 1 > 0` is positive,
forcing `FloatingPoint.gammaConst n u < 0`. -/
theorem gammaConst_neg_of_one_lt {n : ℕ} {u : ℝ} (hnu : 1 < (n : ℝ) * u) :
    FloatingPoint.gammaConst n u < 0 :=
  FloatingPoint.gammaConst_neg_of_gt_one hnu

/-- **Sign-flip breakdown of `FloatingPoint.highamTildeGamma`**: whenever `1 < c * (n : ℝ) * u`,
`FloatingPoint.highamTildeGamma c n u < 0`. -/
theorem highamTildeGamma_neg_of_one_lt {c : ℝ} {n : ℕ} {u : ℝ} (hcnu : 1 < c * (n : ℝ) * u) :
    FloatingPoint.highamTildeGamma c n u < 0 :=
  FloatingPoint.highamTildeGamma_neg_of_gt_one hcnu

/-- **Quarter-precision breakdown on all SuiteSparse benchmark dimensions `{124, 362, 420, 494}`**
(`Journals` `n = 124`, `plat362` `n = 362`, `bcsstm07` `n = 420`, `494_bus` `n = 494`): both
`fp8-e5m2` and `fp8-e4m3` violate `n * u_p < 1` and flip `FloatingPoint.gammaConst` negative. -/
theorem suiteSparse_fp8_breakdown {n : ℕ} (hn : n ∈ ({124, 362, 420, 494} : Finset ℕ)) :
    1 < (n : ℝ) * FloatingPoint.fp8E5M2UnitRoundoff ∧
    1 < (n : ℝ) * FloatingPoint.fp8E4M3UnitRoundoff ∧
    FloatingPoint.gammaConst n FloatingPoint.fp8E5M2UnitRoundoff < 0 ∧
    FloatingPoint.gammaConst n FloatingPoint.fp8E4M3UnitRoundoff < 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have h5 := (one_lt_mul_fp8E5M2UnitRoundoff_iff n).mpr (by omega)
  have h4 := (one_lt_mul_fp8E4M3UnitRoundoff_iff n).mpr (by omega)
  exact ⟨h5, h4, gammaConst_neg_of_one_lt h5, gammaConst_neg_of_one_lt h4⟩

end QuarterPrecisionBreakdown

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- **Concrete `Fin 4` synthetic spectral-decay benchmark witness (`r = 2`, `β = 100`, `q = 1`,
`p = 1`)**: both `expDecayMatrix 4 2 100 1` and `polyDecayMatrix 4 2 100 1` are positive definite
with exact spectral norm `100`, exhibit constant heuristic ratio `1` below `r = 2`, drop sharply
across the rank-`2` cliff (`1 / 1000` and `1 / 200` at `k = 2`), and continue decaying strictly at
`k = 3` (`1 / 10000` and `1 / 300`), while `psdNoiseMatrix 4 2 100 (1 / 10) 1` satisfies the two-
sided spectral norm sandwich `[100, 100 + 1 / 40]`. -/
theorem exists_synthetic_decay_witness_fin_four :
    let A_exp := expDecayMatrix 4 2 100 1
    let A_poly := polyDecayMatrix 4 2 100 1
    let A_noise := psdNoiseMatrix 4 2 100 (1 / 10) 1
    A_exp.PosDef ∧ A_poly.PosDef ∧ A_noise.PosSemidef ∧
    ‖A_exp‖ = 100 ∧ ‖A_poly‖ = 100 ∧
    nystromHeuristicRatio A_exp 1 = 1 ∧
    nystromHeuristicRatio A_exp 2 = 1 / 1000 ∧
    nystromHeuristicRatio A_exp 3 = 1 / 10000 ∧
    nystromHeuristicRatio A_exp 3 < nystromHeuristicRatio A_exp 2 ∧
    nystromHeuristicRatio A_exp 2 < nystromHeuristicRatio A_exp 1 ∧
    nystromHeuristicRatio A_poly 1 = 1 ∧
    nystromHeuristicRatio A_poly 2 = 1 / 200 ∧
    nystromHeuristicRatio A_poly 3 = 1 / 300 ∧
    nystromHeuristicRatio A_poly 3 < nystromHeuristicRatio A_poly 2 ∧
    nystromHeuristicRatio A_poly 2 < nystromHeuristicRatio A_poly 1 ∧
    100 ≤ ‖A_noise‖ ∧ ‖A_noise‖ ≤ 100 + 1 / 40 := by
  dsimp only
  have hβ1 : (1 : ℝ) ≤ 100 := by norm_num
  have hq0 : (0 : ℝ) ≤ 1 := by norm_num
  have hexp1 := nystromHeuristicRatio_expDecayMatrix_of_lt (n := 4) (r := 2) (k := 1)
    (by decide) (by decide) hβ1 hq0
  have hexp2 : nystromHeuristicRatio (expDecayMatrix 4 2 100 1) 2 = 1 / 1000 := by
    rw [nystromHeuristicRatio_expDecayMatrix_of_le (by decide) (by decide) (by decide) hβ1 hq0]
    norm_num
  have hexp3 : nystromHeuristicRatio (expDecayMatrix 4 2 100 1) 3 = 1 / 10000 := by
    rw [nystromHeuristicRatio_expDecayMatrix_of_le (by decide) (by decide) (by decide) hβ1 hq0]
    norm_num
  have hpoly1 := nystromHeuristicRatio_polyDecayMatrix_of_lt (n := 4) (r := 2) (k := 1)
    (by decide) (by decide) hβ1 hq0
  have hpoly2 : nystromHeuristicRatio (polyDecayMatrix 4 2 100 1) 2 = 1 / 200 := by
    rw [nystromHeuristicRatio_polyDecayMatrix_of_le (by decide) (by decide) (by decide) hβ1 hq0]
    norm_num
  have hpoly3 : nystromHeuristicRatio (polyDecayMatrix 4 2 100 1) 3 = 1 / 300 := by
    rw [nystromHeuristicRatio_polyDecayMatrix_of_le (by decide) (by decide) (by decide) hβ1 hq0]
    norm_num
  have hone_norm : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]; simp
  have hnoise_up : ‖psdNoiseMatrix 4 2 100 (1 / 10) 1‖ ≤ 100 + 1 / 40 := by
    refine (l2_opNorm_psdNoiseMatrix_le (by decide) 2 (by norm_num) (by norm_num) 1).trans_eq ?_
    rw [hone_norm]; norm_num
  exact ⟨posDef_expDecayMatrix 4 2 (by norm_num) 1, posDef_polyDecayMatrix 4 2 (by norm_num) 1,
    posSemidef_psdNoiseMatrix 4 2 (by norm_num) (by norm_num) 1,
    l2_opNorm_expDecayMatrix (by decide) (by decide) hβ1 hq0,
    l2_opNorm_polyDecayMatrix (by decide) (by decide) hβ1 hq0,
    hexp1, hexp2, hexp3, by linarith, by linarith,
    hpoly1, hpoly2, hpoly3, by linarith, by linarith,
    le_l2_opNorm_psdNoiseMatrix (by decide) (by decide) (by norm_num) (by norm_num) 1, hnoise_up⟩

/-- **Concrete `Fin 3` Gaussian RBF kernel ridge regression witness on `EuclideanSpace ℝ (Fin 2)`**
(`σ = 1 / 2`, `μ = 1 / 100`): at distinct sample points `0`, `e₀`, `e₁` in `ℝ²`, the kernel matrix
`K = gaussianKernelMatrix y (1 / 2)` is positive semidefinite with `K.trace = 3`, all off-diagonal
entries lie strictly in `(0, 1)` (`K 0 1 = exp (-2)` and `K 1 2 = exp (-4)`), and the regularized
ridge regression operator `K + (1 / 100) • 1` is strictly positive definite. -/
theorem exists_gaussianKernelMatrix_krr_witness_fin_three :
    ∃ y : Fin 3 → EuclideanSpace ℝ (Fin 2),
      Function.Injective y ∧
      (gaussianKernelMatrix y (1 / 2)).PosSemidef ∧
      (gaussianKernelMatrix y (1 / 2)).trace = 3 ∧
      (∀ i j : Fin 3, i ≠ j →
        0 < gaussianKernelMatrix y (1 / 2) i j ∧ gaussianKernelMatrix y (1 / 2) i j < 1) ∧
      gaussianKernelMatrix y (1 / 2) 0 1 = Real.exp (-2) ∧
      gaussianKernelMatrix y (1 / 2) 1 2 = Real.exp (-4) ∧
      (gaussianKernelMatrix y (1 / 2) + (1 / 100 : ℝ) • 1).PosDef := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  let y : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, e₁]
  have hnorm01 : ‖y 0 - y 1‖ = 1 := by change ‖(0 : _) - e₀‖ = 1; rw [zero_sub, norm_neg, he₀]
  have hnorm02 : ‖y 0 - y 2‖ = 1 := by change ‖(0 : _) - e₁‖ = 1; rw [zero_sub, norm_neg, he₁]
  have hnorm12_sq : ‖y 1 - y 2‖ ^ 2 = 2 := by
    change ‖e₀ - e₁‖ ^ 2 = 2
    have hinner : inner ℝ e₀ e₁ = 0 := by
      dsimp [e₀, e₁]; rw [EuclideanSpace.inner_single_right]; simp
    rw [norm_sub_sq_real, he₀, he₁, hinner]; norm_num
  have hdist_ne : ∀ i j : Fin 3, i ≠ j → ‖y i - y j‖ ≠ 0 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hij ⊢
    exacts [absurd rfl hij, by rw [hnorm01]; exact one_ne_zero, by rw [hnorm02]; exact one_ne_zero,
      by rw [norm_sub_rev, hnorm01]; exact one_ne_zero, absurd rfl hij,
      fun h0 ↦ by rw [h0] at hnorm12_sq; norm_num at hnorm12_sq,
      by rw [norm_sub_rev, hnorm02]; exact one_ne_zero,
      fun h0 ↦ by rw [norm_sub_rev] at h0; rw [h0] at hnorm12_sq; norm_num at hnorm12_sq,
      absurd rfl hij]
  have hy_inj : Function.Injective y := fun i j hij ↦ by
    by_contra hne; exact hdist_ne i j hne (by rw [hij, sub_self, norm_zero])
  have hK01 : gaussianKernelMatrix y (1 / 2) 0 1 = Real.exp (-2) := by
    rw [gaussianKernelMatrix_apply, hnorm01]; congr 1; norm_num
  have hK12 : gaussianKernelMatrix y (1 / 2) 1 2 = Real.exp (-4) := by
    rw [gaussianKernelMatrix_apply, hnorm12_sq]; congr 1; norm_num
  refine ⟨y, hy_inj, posSemidef_gaussianKernelMatrix y (1 / 2), ?_, ?_, hK01, hK12,
    posDef_gaussianKernelMatrix_add_smul_one y (1 / 2) (by norm_num)⟩
  · simpa using trace_gaussianKernelMatrix y (1 / 2)
  · intro i j hij
    exact ⟨gaussianKernelMatrix_apply_pos y (1 / 2) i j,
      gaussianKernelMatrix_apply_lt_one (hdist_ne i j hij) (by norm_num)⟩

end Witnesses

end Papers.arxiv_2205_13355
