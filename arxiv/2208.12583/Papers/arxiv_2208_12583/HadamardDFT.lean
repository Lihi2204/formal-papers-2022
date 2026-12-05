/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Dirckx, D. Huybrechs, R. Ongenae, "On
   the Computation of the SVD of Fourier Submatrices", arXiv:2208.12583,
   https://arxiv.org/abs/2208.12583, DOI: https://doi.org/10.1007/s10915-023-02171-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HadamardProduct
public import Papers.arxiv_2208_12583.FourierSubmatrix

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Low-Rank Hadamard Relation Between DFTs of Different Lengths

Formalization of Section 3.3 (`\label{eq:hadamard}`, `fouriersub.tex` lines 317–365) of Simon
Dirckx, Daan Huybrechs, and Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), inside `namespace Papers.arxiv_2208_12583`.

The `N × N` DFT matrix `F = discreteFourierMatrix N` and the leading `N × N` submatrix
`G = fourierWindow (N + 1) N N` of the `(N + 1) × (N + 1)` DFT matrix are linked elementwise via
`F = G ⊙ H` and `G = F ⊙ \overline{H}`, where `H = fourierWindow (N * (N + 1)) N N` is the
leading `N × N` submatrix of the DFT matrix of length `N * (N + 1)`. Because the plateau-length
ratio `N^2 / (N * (N + 1)) = N / (N + 1) < 1`, `H` has no plateau and admits low-rank
approximations `B`, yielding an `r`-term Hadamard matrix-vector evaluation using `r` DFTs of
length `N` with spectral and Frobenius error controlled by `√N ‖\overline{H} - B‖`.

## Main declarations

- **Exact DFT Hadamard identities**:
  - `discreteFourierMatrix_eq_fourierWindow_hadamard`
  - `fourierWindow_succ_eq_discreteFourier_hadamard_map_star`
  - `fourierWindow_succ_eq_discreteFourier_hadamard_map_conj`
  - `fourierWindow_succ_eq_submatrix`
  - `fourierWindow_mul_succ_eq_submatrix`
- **Difference-frequency matrix `H` and plateau ratio**:
  - `det_fourierWindow_mul_succ_ne_zero`, `rank_fourierWindow_mul_succ`
  - `singularValues_fourierWindow_mul_succ_pos`,
    `singularValues_fourierWindow_mul_succ_le_sqrt`
  - `fourier_hadamard_plateau_ratio_eq`, `fourier_hadamard_plateau_ratio_lt_one`
- **Hadamard spectral and Frobenius norm bounds**:
  - `l2_opNorm_discreteFourierMatrix`, `l2_opNorm_fourierWindow_succ_le`,
    `l2_opNorm_fourierWindow_mul_succ_le`
  - `l2_opNorm_discreteFourierMatrix_le_hadamard_mul`
  - `l2_opNorm_fourierWindow_succ_sub_hadamard_le`,
    `l2_opNorm_fourierWindow_succ_sub_hadamard_mulVec_le`
  - `sqrt_sum_norm_sq_fourierWindow_succ_sub_hadamard_le`
- **Rank-`r` Hadamard matrix-vector decomposition**:
  - `hadamard_mulVec_eq_sum_of_eq_mul`,
    `hadamard_eq_sum_diagonal_mul_mul_diagonal`
  - `exists_hadamard_mulVec_eq_sum_of_rank_le`,
    `exists_hadamard_eq_sum_diagonal_mul_mul_diagonal_of_rank_le`
  - `exists_fourierWindow_succ_approx_mulVec_of_rank_le`
- **Concrete `N = 2` witness**:
  - `hadamardDFT_two_witness`

## Source correspondence

- `fouriersub.tex`, Section 3.3 (`fouriersub.tex:317-365`):
  - Leading submatrix identifications `G` and `H` (`fouriersub.tex:335-338, 351`):
    `fourierWindow_succ_eq_submatrix`, `fourierWindow_mul_succ_eq_submatrix`.
  - Hadamard DFT relation `\label{eq:hadamard}` (`F = G ∘ H`, `fouriersub.tex:340-351`):
    `discreteFourierMatrix_eq_fourierWindow_hadamard`.
  - Conjugate relation `G = F ∘ \overline{H}` (`fouriersub.tex:360-362`):
    `fourierWindow_succ_eq_discreteFourier_hadamard_map_star`,
    `fourierWindow_succ_eq_discreteFourier_hadamard_map_conj`.
  - Full rank, singular-value bounds, and plateau length `N^2 / (N(N+1)) = N/(N+1) < 1`
    (`fouriersub.tex:351-357`): `det_fourierWindow_mul_succ_ne_zero`,
    `rank_fourierWindow_mul_succ`, `singularValues_fourierWindow_mul_succ_pos`,
    `singularValues_fourierWindow_mul_succ_le_sqrt`,
    `fourier_hadamard_plateau_ratio_eq`, `fourier_hadamard_plateau_ratio_lt_one`.
  - Schur/Frobenius Hadamard norm bounds for DFT linking (`fouriersub.tex:362-364`):
    `l2_opNorm_discreteFourierMatrix`, `l2_opNorm_fourierWindow_succ_le`,
    `l2_opNorm_fourierWindow_mul_succ_le`,
    `l2_opNorm_discreteFourierMatrix_le_hadamard_mul`,
    `l2_opNorm_fourierWindow_succ_sub_hadamard_le`,
    `l2_opNorm_fourierWindow_succ_sub_hadamard_mulVec_le`,
    `sqrt_sum_norm_sq_fourierWindow_succ_sub_hadamard_le`.
  - Rank-`r` Hadamard matvec decomposition (`fouriersub.tex:364`):
    `hadamard_mulVec_eq_sum_of_eq_mul`,
    `hadamard_eq_sum_diagonal_mul_mul_diagonal`,
    `exists_hadamard_mulVec_eq_sum_of_rank_le`,
    `exists_hadamard_eq_sum_diagonal_mul_mul_diagonal_of_rank_le`,
    `exists_fourierWindow_succ_approx_mulVec_of_rank_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### Exact DFT Hadamard Identities -/

/-- Exact Hadamard link between the `N × N` DFT matrix and the leading `N × N` submatrices of the
`(N + 1)`- and `N(N + 1)`-point DFT matrices:
`discreteFourierMatrix N = fourierWindow (N + 1) N N ⊙ fourierWindow (N * (N + 1)) N N`.
Holds for all `N : ℕ` (for `N = 0`, both sides are `0 × 0` matrices). -/
theorem discreteFourierMatrix_eq_fourierWindow_hadamard (N : ℕ) :
    discreteFourierMatrix N = fourierWindow (N + 1) N N ⊙ fourierWindow (N * (N + 1)) N N := by
  by_cases hN : N = 0
  · subst hN
    ext j
    exact j.elim0
  · have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hN1C : (N : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero N
    ext j k
    rw [hadamard_apply, discreteFourierMatrix_apply, fourierWindow_apply, fourierWindow_apply,
      ← Complex.exp_add]
    congr 1
    push_cast
    field_simp [hNC, hN1C]
    ring

/-- Conjugate Hadamard link expressing the leading `N × N` submatrix of the `(N + 1)`-point DFT
via `discreteFourierMatrix N` and the entrywise complex conjugate `star` of the difference-frequency
submatrix `fourierWindow (N * (N + 1)) N N`. Holds for all `N : ℕ`. -/
theorem fourierWindow_succ_eq_discreteFourier_hadamard_map_star (N : ℕ) :
    fourierWindow (N + 1) N N =
      discreteFourierMatrix N ⊙ (fourierWindow (N * (N + 1)) N N).map star := by
  by_cases hN : N = 0
  · subst hN
    ext j
    exact j.elim0
  · have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
    have hN1C : (N : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero N
    ext j k
    rw [hadamard_apply, fourierWindow_apply, discreteFourierMatrix_apply, Matrix.map_apply,
      fourierWindow_apply, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.conj_natCast]
    push_cast
    field_simp [hNC, hN1C]
    ring

/-- `starRingEnd ℂ` variant of the conjugate Hadamard link:
`fourierWindow (N + 1) N N = discreteFourierMatrix N ⊙ (fourierWindow (N * (N + 1)) N N).map
(starRingEnd ℂ)`. -/
theorem fourierWindow_succ_eq_discreteFourier_hadamard_map_conj (N : ℕ) :
    fourierWindow (N + 1) N N =
      discreteFourierMatrix N ⊙
        (fourierWindow (N * (N + 1)) N N).map (starRingEnd ℂ) := by
  simpa only [← Complex.star_def] using
    fourierWindow_succ_eq_discreteFourier_hadamard_map_star N

/-- Identification of `fourierWindow (N + 1) N N` as the leading `N × N` submatrix of
`discreteFourierMatrix (N + 1)`. -/
theorem fourierWindow_succ_eq_submatrix (N : ℕ) :
    fourierWindow (N + 1) N N =
      (discreteFourierMatrix (N + 1)).submatrix
        (Fin.castLE (Nat.le_succ N)) (Fin.castLE (Nat.le_succ N)) :=
  fourierWindow_eq_submatrix (Nat.le_succ N) (Nat.le_succ N)

/-- Identification of the difference-frequency matrix `fourierWindow (N * (N + 1)) N N` as the
leading `N × N` submatrix of `discreteFourierMatrix (N * (N + 1))`. -/
theorem fourierWindow_mul_succ_eq_submatrix (N : ℕ) :
    fourierWindow (N * (N + 1)) N N =
      (discreteFourierMatrix (N * (N + 1))).submatrix
        (Fin.castLE (Nat.le_mul_of_pos_right N (Nat.succ_pos N)))
        (Fin.castLE (Nat.le_mul_of_pos_right N (Nat.succ_pos N))) :=
  fourierWindow_eq_submatrix
    (Nat.le_mul_of_pos_right N (Nat.succ_pos N))
    (Nat.le_mul_of_pos_right N (Nat.succ_pos N))

/-! ### Difference-Frequency Matrix Properties and Plateau Ratio -/

/-- For `N ≠ 0`, the `N × N` difference-frequency submatrix `fourierWindow (N * (N + 1)) N N` is
nonsingular. -/
theorem det_fourierWindow_mul_succ_ne_zero (N : ℕ) [NeZero N] :
    (fourierWindow (N * (N + 1)) N N).det ≠ 0 := by
  have hne : NeZero (N * (N + 1)) := ⟨mul_ne_zero (NeZero.ne N) (Nat.succ_ne_zero N)⟩
  exact det_fourierWindow_square_ne_zero (Nat.le_mul_of_pos_right N (Nat.succ_pos N))

/-- For `N ≠ 0`, the `N × N` difference-frequency submatrix `fourierWindow (N * (N + 1)) N N` has
full algebraic rank `N`. -/
theorem rank_fourierWindow_mul_succ (N : ℕ) [NeZero N] :
    (fourierWindow (N * (N + 1)) N N).rank = N := by
  have hne : NeZero (N * (N + 1)) := ⟨mul_ne_zero (NeZero.ne N) (Nat.succ_ne_zero N)⟩
  have hle : N ≤ N * (N + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos N)
  simpa only [min_self] using rank_fourierWindow hle hle

/-- For `N ≠ 0`, all `N` leading singular values of `fourierWindow (N * (N + 1)) N N` are strictly
positive. -/
theorem singularValues_fourierWindow_mul_succ_pos (N : ℕ) [NeZero N] (k : ℕ) (hk : k < N) :
    0 < (toEuclideanLin (fourierWindow (N * (N + 1)) N N)).singularValues k := by
  have hne : NeZero (N * (N + 1)) := ⟨mul_ne_zero (NeZero.ne N) (Nat.succ_ne_zero N)⟩
  have hle : N ≤ N * (N + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos N)
  exact singularValues_fourierWindow_pos hle hle k (by simpa only [min_self] using hk)

/-- For `N ≠ 0`, every singular value of `fourierWindow (N * (N + 1)) N N` is at most
`√(N * (N + 1))`. -/
theorem singularValues_fourierWindow_mul_succ_le_sqrt (N : ℕ) [NeZero N] (k : ℕ) :
    (toEuclideanLin (fourierWindow (N * (N + 1)) N N)).singularValues k ≤
      Real.sqrt ((N * (N + 1) : ℕ) : ℝ) := by
  have hne : NeZero (N * (N + 1)) := ⟨mul_ne_zero (NeZero.ne N) (Nat.succ_ne_zero N)⟩
  have hle : N ≤ N * (N + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos N)
  exact singularValues_fourierWindow_le_sqrt hle hle k

/-- Plateau-length ratio identity for `fourierWindow (N * (N + 1)) N N` when `N ≠ 0`:
`N^2 / (N * (N + 1)) = N / (N + 1)`. -/
theorem fourier_hadamard_plateau_ratio_eq (N : ℕ) [NeZero N] :
    ((N : ℝ) * (N : ℝ)) / ((N * (N + 1) : ℕ) : ℝ) = (N : ℝ) / ((N : ℝ) + 1) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hN, hN1]

/-- For every `N : ℕ`, the plateau-length ratio `N^2 / (N * (N + 1))` is strictly less than `1`,
explaining why `fourierWindow (N * (N + 1)) N N` has no plateau. -/
theorem fourier_hadamard_plateau_ratio_lt_one (N : ℕ) :
    ((N : ℝ) * (N : ℝ)) / ((N * (N + 1) : ℕ) : ℝ) < 1 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hne : NeZero N := ⟨hN⟩
    rw [fourier_hadamard_plateau_ratio_eq]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [div_lt_one hpos]
    linarith

/-! ### Hadamard Spectral and Frobenius Norm Bounds -/

/-- For `N ≠ 0`, the Euclidean operator norm of the unnormalized `N × N` DFT matrix equals
`√N`. -/
theorem l2_opNorm_discreteFourierMatrix (N : ℕ) [NeZero N] :
    ‖discreteFourierMatrix N‖ = Real.sqrt N := by
  have hdft_sq : ‖dftMatrix N‖ * ‖dftMatrix N‖ = 1 := by
    rw [← l2_opNorm_conjTranspose_mul_self, dftMatrix_conjTranspose_mul_self,
      ← Matrix.diagonal_one, l2_opNorm_diagonal]
    simp
  have hdft : ‖dftMatrix N‖ = 1 := by
    nlinarith [norm_nonneg (dftMatrix N)]
  rw [discreteFourierMatrix_eq_smul_dftMatrix, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg N), hdft, mul_one]

private lemma l2_opNorm_rowRestrictMatrix_le_one {p M : ℕ} (hp : p ≤ M) :
    ‖(rowRestrictMatrix p M).map Complex.ofReal‖ ≤ 1 := by
  let R : Matrix (Fin p) (Fin M) ℂ := (rowRestrictMatrix p M).map Complex.ofReal
  have hRR : R * Rᴴ = 1 := by
    ext i j
    have hentry := congr_fun (congr_fun (rowRestrictMatrix_mul_transpose hp) i) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hentry
    simp only [R, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, RCLike.star_def,
      Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_sum, hentry, Matrix.one_apply]
    split_ifs <;> simp
  have hsq : ‖R‖ * ‖R‖ ≤ 1 := by
    calc ‖R‖ * ‖R‖ = ‖Rᴴ‖ * ‖Rᴴ‖ := by rw [l2_opNorm_conjTranspose]
      _ = ‖Rᴴᴴ * Rᴴ‖ := (l2_opNorm_conjTranspose_mul_self Rᴴ).symm
      _ = ‖(1 : Matrix (Fin p) (Fin p) ℂ)‖ := by rw [conjTranspose_conjTranspose, hRR]
      _ ≤ 1 := by
          rw [← Matrix.diagonal_one, l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg R]

private lemma l2_opNorm_fourierWindow_le_sqrt {M p q : ℕ} [NeZero M] (hp : p ≤ M) (hq : q ≤ M) :
    ‖fourierWindow M p q‖ ≤ Real.sqrt M := by
  let R : Matrix (Fin p) (Fin M) ℂ := (rowRestrictMatrix p M).map Complex.ofReal
  let E : Matrix (Fin M) (Fin q) ℂ := (zeroPadMatrix M q).map Complex.ofReal
  have hE : E = ((rowRestrictMatrix q M).map Complex.ofReal)ᴴ := by
    ext i j
    simp [E, Complex.conj_ofReal, eq_comm]
  have hR_le : ‖R‖ ≤ 1 := l2_opNorm_rowRestrictMatrix_le_one hp
  have hE_le : ‖E‖ ≤ 1 := by
    rw [hE, l2_opNorm_conjTranspose]
    exact l2_opNorm_rowRestrictMatrix_le_one hq
  rw [fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad hp hq]
  calc ‖R * discreteFourierMatrix M * E‖
      ≤ ‖R * discreteFourierMatrix M‖ * ‖E‖ := l2_opNorm_mul _ _
    _ ≤ (‖R‖ * ‖discreteFourierMatrix M‖) * ‖E‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
    _ = (‖R‖ * Real.sqrt M) * ‖E‖ := by rw [l2_opNorm_discreteFourierMatrix M]
    _ ≤ (1 * Real.sqrt M) * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right hR_le (Real.sqrt_nonneg M))
          hE_le (norm_nonneg _) (by positivity)
    _ = Real.sqrt M := by ring

/-- Spectral norm upper bound `‖fourierWindow (N + 1) N N‖ ≤ √(N + 1)` valid for all `N : ℕ`. -/
theorem l2_opNorm_fourierWindow_succ_le (N : ℕ) :
    ‖fourierWindow (N + 1) N N‖ ≤ Real.sqrt (N + 1) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    l2_opNorm_fourierWindow_le_sqrt (M := N + 1) (Nat.le_succ N) (Nat.le_succ N)

/-- For `N ≠ 0`, the spectral norm of the difference-frequency matrix is at most
`√(N * (N + 1))`. -/
theorem l2_opNorm_fourierWindow_mul_succ_le (N : ℕ) [NeZero N] :
    ‖fourierWindow (N * (N + 1)) N N‖ ≤ Real.sqrt ((N * (N + 1) : ℕ) : ℝ) := by
  have hne : NeZero (N * (N + 1)) := ⟨mul_ne_zero (NeZero.ne N) (Nat.succ_ne_zero N)⟩
  have hle : N ≤ N * (N + 1) := Nat.le_mul_of_pos_right N (Nat.succ_pos N)
  exact l2_opNorm_fourierWindow_le_sqrt hle hle

/-- Schur spectral-norm bound on the DFT Hadamard link:
`‖discreteFourierMatrix N‖ ≤ ‖fourierWindow (N + 1) N N‖ * ‖fourierWindow (N * (N + 1)) N N‖`. -/
theorem l2_opNorm_discreteFourierMatrix_le_hadamard_mul (N : ℕ) :
    ‖discreteFourierMatrix N‖ ≤
      ‖fourierWindow (N + 1) N N‖ * ‖fourierWindow (N * (N + 1)) N N‖ := by
  rw [discreteFourierMatrix_eq_fourierWindow_hadamard N]
  exact l2_opNorm_hadamard_le _ _

/-- Spectral-norm stability for approximating `G = fourierWindow (N + 1) N N` via `F ⊙ B`:
`‖G - F ⊙ B‖ ≤ √N * ‖H.map star - B‖` whenever `N ≠ 0`. -/
theorem l2_opNorm_fourierWindow_succ_sub_hadamard_le (N : ℕ) [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) :
    ‖fourierWindow (N + 1) N N - discreteFourierMatrix N ⊙ B‖ ≤
      Real.sqrt N * ‖(fourierWindow (N * (N + 1)) N N).map star - B‖ := by
  rw [fourierWindow_succ_eq_discreteFourier_hadamard_map_star N]
  have hsub : discreteFourierMatrix N ⊙ (fourierWindow (N * (N + 1)) N N).map star -
        discreteFourierMatrix N ⊙ B =
      discreteFourierMatrix N ⊙ ((fourierWindow (N * (N + 1)) N N).map star - B) := by
    ext i j
    simp [mul_sub]
  rw [hsub, ← l2_opNorm_discreteFourierMatrix N]
  exact l2_opNorm_hadamard_le _ _

/-- Matrix-vector `ℓ²` error bound for approximating `fourierWindow (N + 1) N N` via `F ⊙ B`:
`‖(G - F ⊙ B).toEuclideanLin x‖ ≤ √N * ‖H.map star - B‖ * ‖x‖` whenever `N ≠ 0`. -/
theorem l2_opNorm_fourierWindow_succ_sub_hadamard_mulVec_le (N : ℕ) [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) (x : EuclideanSpace ℂ (Fin N)) :
    ‖(fourierWindow (N + 1) N N - discreteFourierMatrix N ⊙ B).toEuclideanLin x‖ ≤
      Real.sqrt N * ‖(fourierWindow (N * (N + 1)) N N).map star - B‖ * ‖x‖ :=
  ((fourierWindow (N + 1) N N - discreteFourierMatrix N ⊙ B).l2_opNorm_mulVec x).trans
    (mul_le_mul_of_nonneg_right (l2_opNorm_fourierWindow_succ_sub_hadamard_le N B)
      (norm_nonneg x))

/-- Mixed Frobenius–spectral error bound for approximating `fourierWindow (N + 1) N N` via
`F ⊙ B`: the Frobenius norm of `G - F ⊙ B` is at most `√N` times the Frobenius norm of
`H.map star - B`. -/
theorem sqrt_sum_norm_sq_fourierWindow_succ_sub_hadamard_le (N : ℕ) [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (∑ i : Fin N, ∑ j : Fin N,
        ‖(fourierWindow (N + 1) N N - discreteFourierMatrix N ⊙ B) i j‖ ^ 2) ≤
      Real.sqrt N * Real.sqrt (∑ i : Fin N, ∑ j : Fin N,
        ‖(fourierWindow (N * (N + 1)) N N).map star i j - B i j‖ ^ 2) := by
  rw [fourierWindow_succ_eq_discreteFourier_hadamard_map_star N]
  have hsub : discreteFourierMatrix N ⊙ (fourierWindow (N * (N + 1)) N N).map star -
        discreteFourierMatrix N ⊙ B =
      discreteFourierMatrix N ⊙ ((fourierWindow (N * (N + 1)) N N).map star - B) := by
    ext i j
    simp [mul_sub]
  rw [hsub, ← l2_opNorm_discreteFourierMatrix N]
  simpa only [Matrix.sub_apply] using sqrt_sum_norm_sq_hadamard_le_l2_opNorm_mul
    (discreteFourierMatrix N) ((fourierWindow (N * (N + 1)) N N).map star - B)

/-! ### Rank-`r` Hadamard Matrix-Vector Decomposition -/

/-- Exact `r`-term matrix-vector evaluation of `A ⊙ B` from an explicit rank-`r` factorization
`B = L * R` over a commutative semiring:
`(A ⊙ B) *ᵥ x = ∑ s : Fin r, fun i ↦ L i s * (A *ᵥ fun j ↦ R s j * x j) i`. -/
theorem hadamard_mulVec_eq_sum_of_eq_mul {K m n : Type*} [CommSemiring K] [Fintype n] {r : ℕ}
    (A : Matrix m n K) {L : Matrix m (Fin r) K} {R : Matrix (Fin r) n K} {B : Matrix m n K}
    (hB : B = L * R) (x : n → K) :
    (A ⊙ B) *ᵥ x = ∑ s : Fin r, fun i ↦ L i s * (A *ᵥ fun j ↦ R s j * x j) i := by
  ext i
  rw [Finset.sum_apply, mulVec, dotProduct]
  calc ∑ j : n, (A ⊙ B) i j * x j
      = ∑ j : n, ∑ s : Fin r, L i s * (A i j * (R s j * x j)) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hadamard_apply, hB, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        ring
    _ = ∑ s : Fin r, ∑ j : n, L i s * (A i j * (R s j * x j)) := Finset.sum_comm
    _ = ∑ s : Fin r, L i s * (A *ᵥ fun j ↦ R s j * x j) i := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← Finset.mul_sum, mulVec, dotProduct]

/-- Operator-level `r`-term diagonal decomposition of `A ⊙ B` from a factorization `B = L * R`
over a commutative ring:
`A ⊙ B = ∑ s : Fin r, diagonal (fun i ↦ L i s) * A * diagonal (R s)`. -/
theorem hadamard_eq_sum_diagonal_mul_mul_diagonal {K m n : Type*} [CommRing K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {r : ℕ} (A : Matrix m n K)
    {L : Matrix m (Fin r) K} {R : Matrix (Fin r) n K} {B : Matrix m n K} (hB : B = L * R) :
    A ⊙ B = ∑ s : Fin r, diagonal (fun i ↦ L i s) * A * diagonal (R s) := by
  ext i j
  rw [hadamard_apply, hB, Matrix.mul_apply, Finset.mul_sum, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- Rank-`r` existential Hadamard matrix-vector decomposition over a field: if `B.rank ≤ r`, then
there exist `r` pairs of scaling vectors `l s : m → K` and `rVec s : n → K` such that `(A ⊙ B) *ᵥ x`
is evaluated by `r` matrix-vector products with `A`. -/
theorem exists_hadamard_mulVec_eq_sum_of_rank_le {K m n : Type*} [Field K] [Fintype n]
    (A B : Matrix m n K) {r : ℕ} (hB : B.rank ≤ r) :
    ∃ (l : Fin r → m → K) (rVec : Fin r → n → K),
      ∀ x : n → K, (A ⊙ B) *ᵥ x = ∑ s : Fin r, fun i ↦ l s i * (A *ᵥ fun j ↦ rVec s j * x j) i := by
  obtain ⟨L, R, hLR⟩ := B.exists_eq_mul_of_rank_le hB
  exact ⟨fun s i ↦ L i s, fun s j ↦ R s j, fun x ↦ hadamard_mulVec_eq_sum_of_eq_mul A hLR x⟩

/-- Operator-level rank-`r` existential decomposition of `A ⊙ B` into `r` two-sided diagonal
scalings of `A` whenever `B.rank ≤ r`. -/
theorem exists_hadamard_eq_sum_diagonal_mul_mul_diagonal_of_rank_le {K m n : Type*} [Field K]
    [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (A B : Matrix m n K) {r : ℕ}
    (hB : B.rank ≤ r) :
    ∃ (l : Fin r → m → K) (rVec : Fin r → n → K),
      A ⊙ B = ∑ s : Fin r, diagonal (l s) * A * diagonal (rVec s) := by
  obtain ⟨L, R, hLR⟩ := B.exists_eq_mul_of_rank_le hB
  exact ⟨fun s i ↦ L i s, fun s j ↦ R s j, hadamard_eq_sum_diagonal_mul_mul_diagonal A hLR⟩

/-- Specialization to DFTs of lengths `N` and `N + 1`: for any rank-`r` approximant `B` to
`(fourierWindow (N * (N + 1)) N N).map star`, the product `(discreteFourierMatrix N ⊙ B) *ᵥ x`
evaluates using `r` matrix-vector products with `discreteFourierMatrix N`, and approximates
`fourierWindow (N + 1) N N` within `√N * ‖H.map star - B‖ * ‖x‖` in Euclidean norm. -/
theorem exists_fourierWindow_succ_approx_mulVec_of_rank_le {N r : ℕ} [NeZero N]
    (B : Matrix (Fin N) (Fin N) ℂ) (hB : B.rank ≤ r) :
    ∃ (l rVec : Fin r → Fin N → ℂ),
      (∀ x : Fin N → ℂ,
        (discreteFourierMatrix N ⊙ B) *ᵥ x =
          ∑ s : Fin r,
            fun i ↦ l s i * (discreteFourierMatrix N *ᵥ fun j ↦ rVec s j * x j) i) ∧
      (∀ x : EuclideanSpace ℂ (Fin N),
        ‖(fourierWindow (N + 1) N N).toEuclideanLin x -
            WithLp.toLp 2
              (∑ s : Fin r,
                fun i ↦ l s i * (discreteFourierMatrix N *ᵥ fun j ↦ rVec s j * x.ofLp j) i)‖ ≤
          Real.sqrt N * ‖(fourierWindow (N * (N + 1)) N N).map star - B‖ * ‖x‖) := by
  obtain ⟨l, rVec, hmul⟩ := exists_hadamard_mulVec_eq_sum_of_rank_le (discreteFourierMatrix N) B hB
  refine ⟨l, rVec, hmul, fun x ↦ ?_⟩
  have hlin : (fourierWindow (N + 1) N N).toEuclideanLin x -
        WithLp.toLp 2
          (∑ s : Fin r,
            fun i ↦ l s i * (discreteFourierMatrix N *ᵥ fun j ↦ rVec s j * x.ofLp j) i) =
      (fourierWindow (N + 1) N N - discreteFourierMatrix N ⊙ B).toEuclideanLin x := by
    rw [← hmul x.ofLp, map_sub, LinearMap.sub_apply]
    rfl
  rw [hlin]
  exact l2_opNorm_fourierWindow_succ_sub_hadamard_mulVec_le N B x

/-! ### Concrete `N = 2` Witness -/

/-- Concrete `N = 2` witness confirming non-vacuity of the DFT Hadamard link
`F_2 = G_2 ⊙ H_2` and `G_2 = F_2 ⊙ \overline{H_2}`, full rank `2` and nonsingularity of
`H_2 = fourierWindow 6 2 2`, plateau ratio `2 / 3 < 1`, `‖F_2‖ = √2`, and the explicit rank-`1`
all-ones approximant `B` with 1-term DFT Hadamard matvec decomposition and exact error
`‖\overline{H_2} - B‖ = 1`. -/
theorem hadamardDFT_two_witness :
    discreteFourierMatrix 2 = fourierWindow 3 2 2 ⊙ fourierWindow 6 2 2 ∧
      fourierWindow 3 2 2 = discreteFourierMatrix 2 ⊙ (fourierWindow 6 2 2).map star ∧
      (fourierWindow 6 2 2).rank = 2 ∧
      (fourierWindow 6 2 2).det ≠ 0 ∧
      ((2 : ℝ) * 2) / ((2 * (2 + 1) : ℕ) : ℝ) = 2 / 3 ∧
      ((2 : ℝ) * 2) / ((2 * (2 + 1) : ℕ) : ℝ) < 1 ∧
      ‖discreteFourierMatrix 2‖ = Real.sqrt 2 ∧
      ∃ B : Matrix (Fin 2) (Fin 2) ℂ,
        B.rank = 1 ∧
        (∃ (l rVec : Fin 1 → Fin 2 → ℂ), ∀ x : Fin 2 → ℂ,
          (discreteFourierMatrix 2 ⊙ B) *ᵥ x =
            ∑ s : Fin 1,
              fun i ↦ l s i * (discreteFourierMatrix 2 *ᵥ fun j ↦ rVec s j * x j) i) ∧
        (∀ x : EuclideanSpace ℂ (Fin 2),
          ‖(fourierWindow 3 2 2 - discreteFourierMatrix 2 ⊙ B).toEuclideanLin x‖ ≤
            Real.sqrt 2 * ‖(fourierWindow 6 2 2).map star - B‖ * ‖x‖) ∧
        ‖(fourierWindow 6 2 2).map star - B‖ = 1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of (1 : Fin 2 → Fin 2 → ℂ)
  let L : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of (1 : Fin 2 → Fin 1 → ℂ)
  let R : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of (1 : Fin 1 → Fin 2 → ℂ)
  have hB_fac : B = L * R := by
    ext i j
    simp [B, L, R, Matrix.mul_apply]
  have hB_rank_le : B.rank ≤ 1 := by
    rw [hB_fac]
    exact (Matrix.rank_mul_le_left L R).trans (by simpa using L.rank_le_card_width)
  have hB_rank_ge : 1 ≤ B.rank := by
    by_contra! hlt
    have hr0 : LinearMap.range B.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp hlt)
    have hmem : B *ᵥ (fun _ : Fin 2 ↦ (1 : ℂ)) ∈ LinearMap.range B.mulVecLin :=
      ⟨fun _ ↦ 1, rfl⟩
    rw [hr0, Submodule.mem_bot] at hmem
    have h0 := congr_fun hmem 0
    simp [B, Matrix.mulVec, dotProduct] at h0
  have hB_rank : B.rank = 1 := le_antisymm hB_rank_le hB_rank_ge
  let D : Matrix (Fin 2) (Fin 2) ℂ := (fourierWindow 6 2 2).map star - B
  have hD_00 : D 0 0 = 0 := by simp [D, B]
  have hD_01 : D 0 1 = 0 := by simp [D, B]
  have hD_10 : D 1 0 = 0 := by simp [D, B]
  have hD_11_norm : ‖D 1 1‖ = 1 := by
    have harg : star (fourierWindow 6 2 2 1 1) =
        Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) := by
      rw [fourierWindow_apply, show ((1 : Fin 2) : ℂ) = 1 by simp, mul_one, mul_one,
        Complex.star_def, ← Complex.exp_conj]
      congr 1
      rw [show ((-2 * Real.pi * Complex.I : ℂ) / ((2 * (2 + 1) : ℕ) : ℂ)) =
          (((-Real.pi / 3 : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    have hexp : Complex.exp ((Real.pi / 3 : ℝ) * Complex.I) =
        (1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_three, Real.sin_pi_div_three]
      push_cast
      ring
    have hD11 : D 1 1 = ((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      simp only [D, Matrix.sub_apply, Matrix.map_apply, B, Matrix.of_apply, Pi.one_apply]
      rw [harg, hexp]
      push_cast
      ring
    rw [hD11]
    have hnorm_sq : ‖((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      simp only [div_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      norm_num
    have hnn : 0 ≤ ‖((-1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I‖ := norm_nonneg _
    exact (sq_eq_one_iff.mp hnorm_sq).resolve_right (by linarith)
  have hD_norm : ‖D‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine l2_opNorm_def D ▸ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      change ‖D.toEuclideanLin x‖ ≤ 1 * ‖x‖
      have hcoord0 : (D.toEuclideanLin x) 0 = 0 := by
        simp [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD_00, hD_01]
      have hcoord1 : (D.toEuclideanLin x) 1 = D 1 1 * x 1 := by
        simp [toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hD_10]
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Fin.sum_univ_two]
      change ‖(D.toEuclideanLin x) 0‖ ^ 2 + ‖(D.toEuclideanLin x) 1‖ ^ 2 ≤
        ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2
      rw [hcoord0, hcoord1, norm_zero, zero_pow two_ne_zero, zero_add, norm_mul, hD_11_norm,
        one_mul]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · let e₁ : EuclideanSpace ℂ (Fin 2) := PiLp.single 2 1 (1 : ℂ)
      have he₁_norm : ‖e₁‖ = 1 := by simp [e₁, PiLp.norm_single]
      have hDe₁ : ‖D.toEuclideanLin e₁‖ = 1 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        have h0 : (D.toEuclideanLin e₁) 0 = 0 := by
          simp [e₁, toLpLin_apply, Matrix.mulVec_single, hD_01]
        have h1 : (D.toEuclideanLin e₁) 1 = D 1 1 := by
          simp [e₁, toLpLin_apply, Matrix.mulVec_single]
        change Real.sqrt (‖(D.toEuclideanLin e₁) 0‖ ^ 2 + ‖(D.toEuclideanLin e₁) 1‖ ^ 2) = 1
        rw [h0, h1, norm_zero, zero_pow two_ne_zero, zero_add, hD_11_norm, one_pow, Real.sqrt_one]
      have hle : ‖D.toEuclideanLin e₁‖ ≤ ‖D‖ * ‖e₁‖ := D.l2_opNorm_mulVec e₁
      rwa [hDe₁, he₁_norm, mul_one] at hle
  refine ⟨discreteFourierMatrix_eq_fourierWindow_hadamard 2,
    fourierWindow_succ_eq_discreteFourier_hadamard_map_star 2,
    rank_fourierWindow_mul_succ 2,
    det_fourierWindow_mul_succ_ne_zero 2,
    (fourier_hadamard_plateau_ratio_eq 2).trans (by norm_num),
    fourier_hadamard_plateau_ratio_lt_one 2,
    l2_opNorm_discreteFourierMatrix 2,
    B, hB_rank,
    ⟨fun s i ↦ L i s, fun s j ↦ R s j, fun x ↦ hadamard_mulVec_eq_sum_of_eq_mul _ hB_fac x⟩,
    fun x ↦ l2_opNorm_fourierWindow_succ_sub_hadamard_mulVec_le 2 B x,
    hD_norm⟩

end Papers.arxiv_2208_12583
