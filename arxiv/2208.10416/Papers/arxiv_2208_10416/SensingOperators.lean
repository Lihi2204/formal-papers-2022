module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian-Feng Cai, Jae Kyu Choi, Jianbin Yang,
   "Approximation Theory of Wavelet Frame Based Image Restoration", arXiv:2208.10416v1,
   https://arxiv.org/abs/2208.10416, DOI: https://doi.org/10.1016/j.acha.2024.101712. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_10416.Defs

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum

/-!
# Sensing Operator Examples Satisfying Assumption `A1`

Operator-norm and minimum-singular-value bounds independent of grid size $|\boldsymbol{\Omega}|$
for the three canonical imaging operators in Section 2.2 (`Example 2.1`, lines 759–777) of
Jian-Feng Cai, Jae Kyu Choi, and Jianbin Yang,
*Approximation Theory of Wavelet Frame Based Image Restoration* (`arXiv:2208.10416v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_10416.matMaxSingularValue`,
  `Papers.arxiv_2208_10416.matMinSingularValue_of_transpose_mul_self`,
  `Papers.arxiv_2208_10416.matMaxSingularValue_of_transpose_mul_self`,
  `Papers.arxiv_2208_10416.matLinfOpNorm_one`,
  `Papers.arxiv_2208_10416.matMinSingularValue_one`,
  `Papers.arxiv_2208_10416.matMaxSingularValue_one`,
  `Papers.arxiv_2208_10416.assumptionA1_identity`: extreme singular values of orthogonal matrices
  and verification of `AssumptionA1` for the identity inpainting operator (`Example 2.1(1)`).
* `Papers.arxiv_2208_10416.gaussianKernel2D`, `Papers.arxiv_2208_10416.gaussianBlurMatrix`,
  `Papers.arxiv_2208_10416.exists_gaussianBlur_normConst`,
  `Papers.arxiv_2208_10416.matLinfOpNorm_gaussianBlurMatrix`,
  `Papers.arxiv_2208_10416.matMinSingularValue_gaussianBlurMatrix_ge`,
  `Papers.arxiv_2208_10416.assumptionA1_gaussianBlur`: periodized 2D Gaussian convolution matrix,
  Poisson summation spectral lower bound, and verification of `AssumptionA1` (`Example 2.1(2)`).
* `Papers.arxiv_2208_10416.cmfHighPass`, `Papers.arxiv_2208_10416.cmfBank1D`,
  `Papers.arxiv_2208_10416.cmfBank2D`, `Papers.arxiv_2208_10416.cmfWaveletMatrix`,
  `Papers.arxiv_2208_10416.matLinfOpNorm_cmfWaveletMatrix_le`,
  `Papers.arxiv_2208_10416.matLinfOpNorm_cmfWaveletMatrix_eq_of_injOn`,
  `Papers.arxiv_2208_10416.cmfWaveletMatrix_singularValues`,
  `Papers.arxiv_2208_10416.assumptionA1_cmfWavelet`,
  `Papers.arxiv_2208_10416.haarFilter1D`,
  `Papers.arxiv_2208_10416.assumptionA1_haarWavelet_grid2`: 2D conjugate mirror filter wavelet
  transform matrix, extreme singular value identities, $\ell_\infty$ operator norm bounds,
  `AssumptionA1` verification, and concrete Haar wavelet witness (`Example 2.1(3)`).

## Source correspondence

* `FrameApproximation_ArXiv.tex` (`arXiv:2208.10416v1`):
  - `Example 2.1` (1)–(3) (Section 2.2, lines 759–777).

## Formalization Notes

* In `Example 2.1(3)` (lines 771–776), periodization modulo $N$ gives the general upper bound
  $\|\mathbf{A}\|_\infty \le \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$
  (`matLinfOpNorm_cmfWaveletMatrix_le`), with exact equality whenever wrap-around modulo $N$ is
  injective on `h.support` (`matLinfOpNorm_cmfWaveletMatrix_eq_of_injOn`). See
  `README.md#formalization-notes`.
-/

public section

open Finset
open scoped Matrix NNReal

namespace Papers.arxiv_2208_10416

/-! ### 1. Orthogonal Matrices and Identity Inpainting (`Example 2.1(1)`) -/

/-- Maximum singular value $\sigma_{\max}(\mathbf{A}) = \sigma_0(\mathbf{A})$ of a matrix on
`Grid N`. -/
noncomputable def matMaxSingularValue {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) : ℝ :=
  (A.toEuclideanLin).singularValues 0

theorem matMaxSingularValue_def {N : ℕ} (A : Matrix (Grid N) (Grid N) ℝ) :
    matMaxSingularValue A = (A.toEuclideanLin).singularValues 0 := by rfl

private lemma gridL2Norm_mulVec_eq_of_transpose_mul_self {N : ℕ} {A : Matrix (Grid N) (Grid N) ℝ}
    (hA : Aᵀ * A = 1) (u : Grid N → ℝ) : gridL2Norm (A *ᵥ u) = gridL2Norm u := by
  have hsq : gridL2NormSq (A *ᵥ u) = gridL2NormSq u := by
    calc gridL2NormSq (A *ᵥ u) = (A *ᵥ u) ⬝ᵥ (A *ᵥ u) := by
            rw [gridL2NormSq_def]; simp [dotProduct, sq]
      _ = (u ᵥ* (Aᵀ * A)) ⬝ᵥ u := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul]
      _ = gridL2NormSq u := by rw [hA, Matrix.vecMul_one, gridL2NormSq_def]; simp [dotProduct, sq]
  rw [gridL2Norm_def, gridL2Norm_def, hsq]

private lemma le_matMinSingularValue_of_le_mulVec {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Grid N) (Grid N) ℝ} {c : ℝ}
    (h : ∀ u : Grid N → ℝ, c * gridL2Norm u ≤ gridL2Norm (A *ᵥ u)) :
    c ≤ matMinSingularValue A := by
  let T : EuclideanSpace ℝ (Grid N) →ₗ[ℝ] EuclideanSpace ℝ (Grid N) :=
    (A.toEuclideanLin : EuclideanSpace ℝ (Grid N) →ₗ[ℝ] EuclideanSpace ℝ (Grid N))
  have hcard : 1 ≤ Fintype.card (Grid N) := by rw [card_grid]; nlinarith
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Grid N)) = Fintype.card (Grid N) :=
    finrank_euclideanSpace
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Grid N))) :=
    ⟨Fintype.card (Grid N) - 1, by omega⟩
  let v : EuclideanSpace ℝ (Grid N) := T.rightSingularBasis idx
  have hv_norm : gridL2Norm v.ofLp = 1 := by
    rw [gridL2Norm_def, show gridL2NormSq v.ofLp = ‖v‖ ^ 2 by
      simp [EuclideanSpace.norm_sq_eq, gridL2NormSq_def],
      T.rightSingularBasis.orthonormal.1 idx, one_pow, Real.sqrt_one]
  have hAv_norm : gridL2Norm (A *ᵥ v.ofLp) = matMinSingularValue A := by
    rw [gridL2Norm_def, show gridL2NormSq (A *ᵥ v.ofLp) = ‖T v‖ ^ 2 by
      simp [T, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, gridL2NormSq_def],
      Real.sqrt_sq (norm_nonneg _), LinearMap.norm_apply_rightSingularBasis,
      matMinSingularValue_def, Matrix.minSingularValue_def]
  simpa [hv_norm, hAv_norm] using h v.ofLp

/-- Every orthogonal matrix $\mathbf{A}^T\mathbf{A} = \mathbf{I}$ on `Grid N` ($N \ge 1$) has
minimum singular value $\sigma_{\min}(\mathbf{A}) = 1$. -/
theorem matMinSingularValue_of_transpose_mul_self {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Grid N) (Grid N) ℝ} (hA : Aᵀ * A = 1) : matMinSingularValue A = 1 := by
  have hiso : ∀ u : Grid N → ℝ, gridL2Norm (A *ᵥ u) = gridL2Norm u :=
    gridL2Norm_mulVec_eq_of_transpose_mul_self hA
  refine le_antisymm ?_ (le_matMinSingularValue_of_le_mulVec hN fun u ↦ by rw [hiso u, one_mul])
  let k₀ : Grid N := (⟨0, by omega⟩, ⟨0, by omega⟩); let u₀ : Grid N → ℝ := Pi.single k₀ 1
  have hu₀ : gridL2NormSq u₀ = 1 := by
    rw [gridL2NormSq_def, Finset.sum_eq_single k₀ (fun _ _ hk ↦ by simp [u₀, hk])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [u₀]
  have h := sq_matMinSingularValue_mul_gridL2NormSq_le A u₀
  have hAu₀ : gridL2NormSq (A *ᵥ u₀) = 1 := by rw [← gridL2Norm_sq, hiso u₀, gridL2Norm_sq, hu₀]
  rw [hu₀, hAu₀, mul_one] at h; nlinarith [matMinSingularValue_nonneg A]

/-- Every orthogonal matrix $\mathbf{A}^T\mathbf{A} = \mathbf{I}$ on `Grid N` ($N \ge 1$) has
maximum singular value $\sigma_{\max}(\mathbf{A}) = 1$. -/
theorem matMaxSingularValue_of_transpose_mul_self {N : ℕ} (hN : 1 ≤ N)
    {A : Matrix (Grid N) (Grid N) ℝ} (hA : Aᵀ * A = 1) : matMaxSingularValue A = 1 := by
  let T : EuclideanSpace ℝ (Grid N) →ₗ[ℝ] EuclideanSpace ℝ (Grid N) :=
    (A.toEuclideanLin : EuclideanSpace ℝ (Grid N) →ₗ[ℝ] EuclideanSpace ℝ (Grid N))
  have hcard : 1 ≤ Fintype.card (Grid N) := by rw [card_grid]; nlinarith
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Grid N)) = Fintype.card (Grid N) :=
    finrank_euclideanSpace
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Grid N))) := ⟨0, by omega⟩
  let v : EuclideanSpace ℝ (Grid N) := T.rightSingularBasis idx
  have hv_norm : gridL2Norm v.ofLp = 1 := by
    rw [gridL2Norm_def, show gridL2NormSq v.ofLp = ‖v‖ ^ 2 by
      simp [EuclideanSpace.norm_sq_eq, gridL2NormSq_def],
      T.rightSingularBasis.orthonormal.1 idx, one_pow, Real.sqrt_one]
  have hAv_norm : gridL2Norm (A *ᵥ v.ofLp) = matMaxSingularValue A := by
    rw [gridL2Norm_def, show gridL2NormSq (A *ᵥ v.ofLp) = ‖T v‖ ^ 2 by
      simp [T, EuclideanSpace.norm_sq_eq, Matrix.toLpLin_apply, gridL2NormSq_def],
      Real.sqrt_sq (norm_nonneg _), LinearMap.norm_apply_rightSingularBasis]
    rfl
  rw [← hAv_norm, gridL2Norm_mulVec_eq_of_transpose_mul_self hA, hv_norm]

/-- The identity matrix on `Grid N` ($N \ge 1$) has $\ell_\infty$ operator norm $1$. -/
@[simp, grind =]
theorem matLinfOpNorm_one {N : ℕ} (hN : 1 ≤ N) :
    matLinfOpNorm (1 : Matrix (Grid N) (Grid N) ℝ) = 1 := by
  have huniv_ne : (Finset.univ : Finset (Grid N)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  rw [matLinfOpNorm_eq_sup_sum]
  have hrow : ∀ i : Grid N, ∑ j : Grid N, ‖(1 : Matrix (Grid N) (Grid N) ℝ) i j‖₊ = 1 := fun i ↦ by
    rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Matrix.one_apply_ne (Ne.symm hji)])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp
  simp [hrow, Finset.sup_const huniv_ne]

/-- The identity matrix on `Grid N` ($N \ge 1$) has minimum singular value $1$. -/
@[simp, grind =]
theorem matMinSingularValue_one {N : ℕ} (hN : 1 ≤ N) :
    matMinSingularValue (1 : Matrix (Grid N) (Grid N) ℝ) = 1 :=
  matMinSingularValue_of_transpose_mul_self hN (by simp)

/-- The identity matrix on `Grid N` ($N \ge 1$) has maximum singular value $1$. -/
@[simp, grind =]
theorem matMaxSingularValue_one {N : ℕ} (hN : 1 ≤ N) :
    matMaxSingularValue (1 : Matrix (Grid N) (Grid N) ℝ) = 1 :=
  matMaxSingularValue_of_transpose_mul_self hN (by simp)

/-- Standing coercivity and $\ell_\infty$-norm bounds hold for the identity inpainting operator
$\mathbf{A} = \mathbf{I}$ with $\sigma_{\min} = C_\infty = 1$. -/
theorem assumptionA1_identity {N : ℕ} (hN : 1 ≤ N) :
    AssumptionA1 (1 : Matrix (Grid N) (Grid N) ℝ) 1 1 := by
  rw [assumptionA1_iff, matMinSingularValue_one hN, matLinfOpNorm_one hN]
  exact ⟨zero_lt_one, le_rfl, le_rfl⟩

/-! ### 2. Periodized 2D Gaussian Convolution Matrix (`Example 2.1(2)`) -/

private def finProdIntEquiv {N : ℕ} (hN : 1 ≤ N) : Fin N × ℤ ≃ ℤ where
  toFun p := (p.1 : ℤ) + (N : ℤ) * p.2
  invFun z := (⟨(z % (N : ℤ)).toNat, by
    have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
    have := Int.emod_nonneg z hN0.ne'; have := Int.emod_lt_of_pos z hN0; omega⟩, z / (N : ℤ))
  left_inv := fun ⟨j, m⟩ ↦ by
    have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
    have hj0 : 0 ≤ (j : ℤ) := Nat.cast_nonneg j.1; have hjlt : (j : ℤ) < N := by exact_mod_cast j.2
    ext <;> simp [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hj0 hjlt,
      Int.add_mul_ediv_left _ _ hN0.ne', Int.ediv_eq_zero_of_lt hj0 hjlt]
  right_inv z := by
    have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
    simp only [Int.toNat_of_nonneg (Int.emod_nonneg z hN0.ne')]; exact Int.emod_add_mul_ediv z N

private lemma sum_fin_tsum_int_equiv {α : Type*} [NormedAddCommGroup α] [CompleteSpace α]
    {N : ℕ} (e : Fin N × ℤ ≃ ℤ) {g : ℤ → α} (hg : Summable g) :
    (∑ j : Fin N, ∑' m : ℤ, g (e (j, m))) = ∑' z : ℤ, g z := by
  have hs : Summable (fun p : Fin N × ℤ ↦ g (e p)) := e.summable_iff.mpr hg
  rw [← tsum_fintype (L := SummationFilter.unconditional (Fin N)), ← hs.tsum_prod, e.tsum_eq]

private noncomputable def gaussianKernel1D (σ : ℝ) (k : ℤ) : ℝ :=
  (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))
private lemma gaussianKernel1D_nonneg (σ : ℝ) (k : ℤ) : 0 ≤ gaussianKernel1D σ k := by
  unfold gaussianKernel1D; positivity

/-- Unperiodized 2D discrete Gaussian kernel on $\mathbb{Z}^2$. -/
noncomputable def gaussianKernel2D (σ C : ℝ) (k : ℤ × ℤ) : ℝ :=
  (C / (2 * Real.pi * σ ^ 2)) * Real.exp (-((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (2 * σ ^ 2))

theorem gaussianKernel2D_def (σ C : ℝ) (k : ℤ × ℤ) :
    gaussianKernel2D σ C k = (C / (2 * Real.pi * σ ^ 2)) *
      Real.exp (-((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (2 * σ ^ 2)) := by unfold gaussianKernel2D; rfl

private lemma gaussianKernel2D_eq_mul_1D {σ : ℝ} (hσ : 0 < σ) (C : ℝ) (k : ℤ × ℤ) :
    gaussianKernel2D σ C k = C * gaussianKernel1D σ k.1 * gaussianKernel1D σ k.2 := by
  rw [gaussianKernel2D_def]; dsimp [gaussianKernel1D]
  rw [show Real.exp (-((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(k.1 : ℝ) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(k.2 : ℝ) ^ 2 / (2 * σ ^ 2)) by
    rw [← Real.exp_add]; congr 1; ring]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * σ ^ 2)).ne']
  rw [sq, Real.mul_self_sqrt (by positivity)]; ring

/-- Matrix of the $N$-periodized 2D Gaussian convolution operator on `Grid N`. -/
noncomputable def gaussianBlurMatrix (N : ℕ) (σ C : ℝ) : Matrix (Grid N) (Grid N) ℝ :=
  Matrix.of fun k n ↦ ∑' m : ℤ × ℤ, gaussianKernel2D σ C
    ((k.1 : ℤ) - (n.1 : ℤ) + (N : ℤ) * m.1, (k.2 : ℤ) - (n.2 : ℤ) + (N : ℤ) * m.2)

theorem gaussianBlurMatrix_def (N : ℕ) (σ C : ℝ) :
    gaussianBlurMatrix N σ C = Matrix.of fun k n ↦ ∑' m : ℤ × ℤ, gaussianKernel2D σ C
      ((k.1 : ℤ) - (n.1 : ℤ) + (N : ℤ) * m.1, (k.2 : ℤ) - (n.2 : ℤ) + (N : ℤ) * m.2) := by
  unfold gaussianBlurMatrix; rfl

@[simp, grind =] theorem gaussianBlurMatrix_apply (N : ℕ) (σ C : ℝ) (k n : Grid N) :
    gaussianBlurMatrix N σ C k n = ∑' m : ℤ × ℤ, gaussianKernel2D σ C
      ((k.1 : ℤ) - (n.1 : ℤ) + (N : ℤ) * m.1, (k.2 : ℤ) - (n.2 : ℤ) + (N : ℤ) * m.2) := by
  unfold gaussianBlurMatrix; rfl

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-c * (k : ℝ) ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ Real.exp_le_exp.mpr ?_)
    (TauCeti.summable_exp_neg_mul_abs_int hc)
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
    rw [← sq_abs]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h1)]

private lemma summable_gaussianKernel1D {σ : ℝ} (hσ : 0 < σ) : Summable (gaussianKernel1D σ) :=
  ((summable_exp_neg_mul_int_sq (by positivity : 0 < 1 / (2 * σ ^ 2))).mul_left
    (1 / Real.sqrt (2 * Real.pi * σ ^ 2))).congr fun k ↦ by dsimp [gaussianKernel1D]; congr 2; ring
private lemma summable_gaussianKernel1D_shift {σ : ℝ} (hσ : 0 < σ) (a b : ℤ) (hb : b ≠ 0) :
    Summable fun m : ℤ ↦ gaussianKernel1D σ (a + b * m) :=
  (summable_gaussianKernel1D hσ).comp_injective fun _ _ h ↦ mul_left_cancel₀ hb (by linarith)
private lemma tsum_gaussianKernel2D_eq {σ : ℝ} (hσ : 0 < σ) (C : ℝ) :
    (∑' k : ℤ × ℤ, gaussianKernel2D σ C k) = C * (∑' k : ℤ, gaussianKernel1D σ k) ^ 2 := by
  have hfg := tsum_mul_tsum_of_summable_norm
    (((summable_gaussianKernel1D hσ).mul_left C).norm) (summable_gaussianKernel1D hσ).norm
  rw [tsum_congr (fun k ↦ gaussianKernel2D_eq_mul_1D hσ C k), ← hfg, tsum_mul_left, sq]; ring
private lemma tsum_gaussianKernel1D_pos {σ : ℝ} (hσ : 0 < σ) :
    0 < ∑' k : ℤ, gaussianKernel1D σ k :=
  (by unfold gaussianKernel1D; positivity : 0 < gaussianKernel1D σ 0).trans_le <| by
    simpa using (summable_gaussianKernel1D hσ).sum_le_tsum {0} fun _ _ ↦ gaussianKernel1D_nonneg _ _

/-- Existence of a positive normalizing constant $C > 0$ with
$\|\mathbf{a}\|_{\ell_1(\mathbb{Z}^2)} = 1$. -/
theorem exists_gaussianBlur_normConst {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ (∑' k : ℤ × ℤ, gaussianKernel2D σ C k) = 1 ∧
      (∑' k : ℤ × ℤ, |gaussianKernel2D σ C k|) = 1 := by
  let S : ℝ := ∑' k : ℤ, gaussianKernel1D σ k; have hS : 0 < S := tsum_gaussianKernel1D_pos hσ
  have h1 : (∑' k : ℤ × ℤ, gaussianKernel2D σ (S ^ 2)⁻¹ k) = 1 := by
    rw [tsum_gaussianKernel2D_eq hσ, inv_mul_cancel₀ (pow_ne_zero 2 hS.ne')]
  have hpos : ∀ k : ℤ × ℤ, 0 ≤ gaussianKernel2D σ (S ^ 2)⁻¹ k := fun _ ↦ by
    rw [gaussianKernel2D_def]; positivity
  refine ⟨(S ^ 2)⁻¹, by positivity, h1, ?_⟩; simp_rw [abs_of_nonneg (hpos _)]; exact h1

private noncomputable def gaussianBlur1D (N : ℕ) (σ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ ∑' m : ℤ, gaussianKernel1D σ ((i : ℤ) - (j : ℤ) + (N : ℤ) * m)
private lemma gaussianBlur1D_nonneg {N : ℕ} {σ : ℝ} (i j : Fin N) :
    0 ≤ gaussianBlur1D N σ i j := tsum_nonneg fun _ ↦ gaussianKernel1D_nonneg _ _
private lemma gaussianBlurMatrix_eq_mul_1D {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (C : ℝ) (k n : Grid N) :
    gaussianBlurMatrix N σ C k n = C * gaussianBlur1D N σ k.1 n.1 * gaussianBlur1D N σ k.2 n.2 := by
  have hN0 : (N : ℤ) ≠ 0 := by positivity
  have hfg := tsum_mul_tsum_of_summable_norm
    (((summable_gaussianKernel1D_shift hσ ((k.1 : ℤ) - (n.1 : ℤ)) (N : ℤ) hN0).mul_left C).norm)
    (summable_gaussianKernel1D_shift hσ ((k.2 : ℤ) - (n.2 : ℤ)) (N : ℤ) hN0).norm
  rw [gaussianBlurMatrix_apply, tsum_congr (fun m ↦ gaussianKernel2D_eq_mul_1D hσ C _), ← hfg,
    tsum_mul_left]; rfl
private lemma sum_row_gaussianBlur1D {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ) (i : Fin N) :
    (∑ j : Fin N, gaussianBlur1D N σ i j) = ∑' z : ℤ, gaussianKernel1D σ z := by
  let e : Fin N × ℤ ≃ ℤ := ((Equiv.prodCongr (Equiv.refl (Fin N)) (Equiv.neg ℤ)).trans
    (finProdIntEquiv hN)).trans (Equiv.subLeft (i : ℤ))
  simp_rw [gaussianBlur1D, Matrix.of_apply, show ∀ (j : Fin N) (m : ℤ),
    gaussianKernel1D σ ((i : ℤ) - (j : ℤ) + (N : ℤ) * m) = gaussianKernel1D σ (e (j, m)) from
      fun j m ↦ congr_arg (gaussianKernel1D σ) (by simp [e, finProdIntEquiv]; ring)]
  exact sum_fin_tsum_int_equiv e (summable_gaussianKernel1D hσ)

/-- The $\ell_\infty$ operator norm of `gaussianBlurMatrix N σ C` ($N \ge 1, \sigma > 0, C \ge 0$)
equals the $\ell_1(\mathbb{Z}^2)$ sum of `gaussianKernel2D σ C`. -/
theorem matLinfOpNorm_gaussianBlurMatrix {N : ℕ} (hN : 1 ≤ N) {σ C : ℝ} (hσ : 0 < σ)
    (hC : 0 ≤ C) :
    matLinfOpNorm (gaussianBlurMatrix N σ C) = ∑' k : ℤ × ℤ, gaussianKernel2D σ C k := by
  have huniv_ne : (Finset.univ : Finset (Grid N)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  let S : ℝ := ∑' k : ℤ × ℤ, gaussianKernel2D σ C k
  have hS0 : 0 ≤ S := tsum_nonneg fun k ↦ by rw [gaussianKernel2D_def]; positivity
  rw [matLinfOpNorm_eq_sup_sum]
  have hrow : ∀ k : Grid N, (∑ n : Grid N, ‖gaussianBlurMatrix N σ C k n‖₊) = Real.toNNReal S := by
    intro k; apply NNReal.eq; rw [Real.coe_toNNReal S hS0]; push_cast
    simp_rw [show ∀ n : Grid N, ‖gaussianBlurMatrix N σ C k n‖ =
        C * gaussianBlur1D N σ k.1 n.1 * gaussianBlur1D N σ k.2 n.2 from fun n ↦ by
      rw [gaussianBlurMatrix_eq_mul_1D hN hσ C k n, Real.norm_of_nonneg
        (mul_nonneg (mul_nonneg hC (gaussianBlur1D_nonneg _ _)) (gaussianBlur1D_nonneg _ _))],
      Fintype.sum_prod_type, ← Finset.mul_sum]
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_row_gaussianBlur1D hN hσ k.1,
      sum_row_gaussianBlur1D hN hσ k.2, mul_assoc, ← sq, ← tsum_gaussianKernel2D_eq hσ C]
  rw [Finset.sup_congr rfl fun k _ ↦ hrow k, Finset.sup_const huniv_ne, Real.coe_toNNReal S hS0]

private noncomputable def gaussianFourier1D (σ ω : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-σ ^ 2 * (ω + 2 * Real.pi * (n : ℝ)) ^ 2 / 2)
private lemma summable_gaussianFourier1D {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    Summable fun n : ℤ ↦ Real.exp (-σ ^ 2 * (ω + 2 * Real.pi * (n : ℝ)) ^ 2 / 2) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    ((summable_exp_neg_mul_int_sq (by positivity : 0 < σ ^ 2 * Real.pi ^ 2)).mul_left
      (Real.exp (σ ^ 2 * ω ^ 2 / 2)))
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (2 * Real.pi * (n : ℝ) + 2 * ω)])
private lemma gaussianFourier1D_ge {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    Real.exp (-σ ^ 2 * Real.pi ^ 2 / 2) ≤ gaussianFourier1D σ ω := by
  let x : ℝ := -ω / (2 * Real.pi); let m₀ : ℤ := ⌊x + 1 / 2⌋
  have hdiff : ((m₀ : ℝ) - x) ^ 2 ≤ 1 / 4 := by
    nlinarith [Int.floor_le (x + 1 / 2), Int.lt_floor_add_one (x + 1 / 2)]
  have hω : ω + 2 * Real.pi * (m₀ : ℝ) = 2 * Real.pi * ((m₀ : ℝ) - x) := by
    dsimp [x]; field_simp [(by positivity : (2 * Real.pi) ≠ 0)]; ring
  have hterm : Real.exp (-σ ^ 2 * Real.pi ^ 2 / 2) ≤
      Real.exp (-σ ^ 2 * (ω + 2 * Real.pi * (m₀ : ℝ)) ^ 2 / 2) :=
    Real.exp_le_exp.mpr <| by
      have : (ω + 2 * Real.pi * (m₀ : ℝ)) ^ 2 ≤ Real.pi ^ 2 := by
        rw [hω]; nlinarith [sq_nonneg Real.pi]
      nlinarith
  have hle := (summable_gaussianFourier1D hσ ω).sum_le_tsum {m₀} fun _ _ ↦ (Real.exp_pos _).le
  rw [Finset.sum_singleton] at hle; exact hterm.trans hle
private lemma tsum_gaussianKernel1D_mul_cexp {σ : ℝ} (hσ : 0 < σ) (ω : ℝ) :
    (∑' k : ℤ, (gaussianKernel1D σ k : ℂ) *
        Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ))) = (gaussianFourier1D σ ω : ℂ) := by
  let a₀ : ℝ := 1 / (2 * Real.pi * σ ^ 2); have ha₀ : 0 < a₀ := by positivity
  let b : ℂ := -Complex.I * (ω : ℂ) / (2 * (Real.pi : ℂ))
  have hπc : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hσc : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ.ne'
  have hps := Complex.tsum_exp_neg_quadratic (a := (a₀ : ℂ)) (by simpa using ha₀) b
  simp_rw [show ∀ k : ℤ, Complex.exp (-(Real.pi : ℂ) * (a₀ : ℂ) * (k : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * b * (k : ℂ)) = (Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) from fun k ↦ by
    rw [show -(Real.pi : ℂ) * (a₀ : ℂ) * (k : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * b * (k : ℂ) =
      ((-(k : ℝ) ^ 2 / (2 * σ ^ 2) : ℝ) : ℂ) + (-Complex.I * (ω : ℂ) * (k : ℂ)) by
        dsimp [a₀, b]; push_cast; field_simp [hπc, hσc], Complex.exp_add, Complex.ofReal_exp],
    show ∀ n : ℤ, Complex.exp (-(Real.pi : ℂ) / (a₀ : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2) =
      (Real.exp (-σ ^ 2 * (ω + 2 * Real.pi * (n : ℝ)) ^ 2 / 2) : ℂ) from fun n ↦ by
        rw [show -(Real.pi : ℂ) / (a₀ : ℂ) * ((n : ℂ) + Complex.I * b) ^ 2 =
          ((-σ ^ 2 * (ω + 2 * Real.pi * (n : ℝ)) ^ 2 / 2 : ℝ) : ℂ) by
            dsimp [a₀, b]; push_cast; field_simp [hπc, hσc]; rw [Complex.I_sq]; ring,
          Complex.ofReal_exp]] at hps
  rw [← Complex.ofReal_tsum] at hps
  let c₀ : ℝ := 1 / Real.sqrt (2 * Real.pi * σ ^ 2)
  have hmul := congr_arg ((c₀ : ℂ) * ·) hps; rw [← tsum_mul_left] at hmul
  simp_rw [show ∀ k : ℤ, (c₀ : ℂ) * ((Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) : ℂ) *
      Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ))) =
    (gaussianKernel1D σ k : ℂ) * Complex.exp (-Complex.I * (ω : ℂ) * (k : ℂ)) from
      fun k ↦ by simp [c₀, gaussianKernel1D, mul_assoc]] at hmul
  have hpref : (c₀ : ℂ) * (1 / (a₀ : ℂ) ^ (1 / 2 : ℂ)) = 1 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow ha₀.le,
      ← Real.sqrt_eq_rpow]
    exact_mod_cast (show c₀ * (1 / Real.sqrt a₀) = 1 by
      dsimp [c₀, a₀]; rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * σ ^ 2)).ne'])
  unfold gaussianFourier1D; rw [hmul, ← mul_assoc, hpref, one_mul]

private noncomputable def dftExp (N : ℕ) (q : Fin N) (k : ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * (k : ℂ))
private lemma dftExp_periodic {N : ℕ} (hN : 1 ≤ N) (q : Fin N) (k m : ℤ) :
    dftExp N q (k + (N : ℤ) * m) = dftExp N q k := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold dftExp
  rw [show -Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * ((k + (N : ℤ) * m : ℤ) : ℂ) =
    (-Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * (k : ℂ)) +
      ((-(q.1 : ℤ) * m : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by
        push_cast; field_simp [hNc]; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
private lemma sum_dftExp_sub {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    (∑ q : Fin N, dftExp N q ((i : ℤ) - (j : ℤ))) = if i = j then (N : ℂ) else 0 := by
  by_cases hij : i = j
  · subst hij; simp [dftExp]
  · simp only [hij, ↓reduceIte]
    let d : ℤ := (i : ℤ) - (j : ℤ)
    let ζ : ℂ := Complex.exp (-Complex.I * ((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ))
    simp_rw [show ∀ q : Fin N, dftExp N q ((i : ℤ) - (j : ℤ)) = ζ ^ q.1 from fun q ↦ by
      unfold dftExp ζ; rw [← Complex.exp_nat_mul]; congr 1; dsimp [d]; push_cast; ring]
    rw [Fin.sum_univ_eq_sum_range (fun q : ℕ ↦ ζ ^ q) N]
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
    have hζN : ζ ^ N = 1 := by
      unfold ζ; rw [← Complex.exp_nat_mul,
        show (N : ℂ) * (-Complex.I * ((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
          ((-d : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; field_simp [hNc],
        Complex.exp_int_mul_two_pi_mul_I]
    have hζ1 : ζ ≠ 1 := by
      intro h1; obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
      have h2πI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (-(d : ℝ) / (N : ℝ) : ℂ) = (n : ℂ) := mul_right_cancel₀ h2πI (by
        calc (-(d : ℝ) / (N : ℝ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
            = -Complex.I * ((2 * Real.pi * (d : ℝ) / (N : ℝ) : ℝ) : ℂ) := by push_cast; ring
          _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn)
      have hreal : -(d : ℝ) / (N : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hint : -d = n * (N : ℤ) := by
        have hmul : -(d : ℝ) = (n : ℝ) * (N : ℝ) := by field_simp [hNpos.ne'] at hreal; linarith
        exact_mod_cast hmul
      have hi_lt : (i : ℤ) < N := by exact_mod_cast i.2
      have hj_lt : (j : ℤ) < N := by exact_mod_cast j.2
      have hd_ne : d ≠ 0 := fun hd0 ↦ hij <| Fin.ext <| by
        exact_mod_cast (by dsimp [d] at hd0; omega : (i : ℤ) = j)
      have hn0 : n = 0 := by
        by_contra hn_ne; rcases lt_or_gt_of_ne hn_ne with hlt | hgt
        · have : n ≤ -1 := by omega
          nlinarith [Nat.cast_nonneg (α := ℤ) i.1, Nat.cast_nonneg (α := ℤ) j.1]
        · have : 1 ≤ n := by omega
          nlinarith [Nat.cast_nonneg (α := ℤ) i.1, Nat.cast_nonneg (α := ℤ) j.1]
      exact hd_ne (by rw [hn0, zero_mul] at hint; exact neg_eq_zero.mp hint)
    have hgeom := geom_sum_mul ζ N; rw [hζN, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ1)

private noncomputable def dft1D {N : ℕ} (v : Fin N → ℝ) (q : Fin N) : ℂ :=
  ∑ j : Fin N, (v j : ℂ) * dftExp N q (j : ℤ)
private lemma dft1D_parseval {N : ℕ} (hN : 1 ≤ N) (v : Fin N → ℝ) :
    (∑ q : Fin N, ‖dft1D v q‖ ^ 2) = (N : ℝ) * ∑ j : Fin N, v j ^ 2 := by
  apply Complex.ofReal_inj.mp; push_cast
  simp_rw [show ∀ q : Fin N, (‖dft1D v q‖ : ℂ) ^ 2 = dft1D v q * (starRingEnd ℂ) (dft1D v q) from
    fun q ↦ by
      rw [show (‖dft1D v q‖ : ℂ) ^ 2 = ((‖dft1D v q‖ ^ 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]]
  have hconj_exp : ∀ (q j : Fin N), (starRingEnd ℂ) (dftExp N q (j : ℤ)) = dftExp N q (-(j : ℤ)) :=
    fun q j ↦ by
      unfold dftExp; rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_intCast]
      push_cast; ring
  have hexpand : ∀ q : Fin N, dft1D v q * (starRingEnd ℂ) (dft1D v q) =
      ∑ i : Fin N, ∑ j : Fin N, (v i : ℂ) * (v j : ℂ) * dftExp N q ((i : ℤ) - (j : ℤ)) := fun q ↦ by
    unfold dft1D; rw [map_sum, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, hconj_exp]
    have hmul_exp :
        dftExp N q (i : ℤ) * dftExp N q (-(j : ℤ)) = dftExp N q ((i : ℤ) - (j : ℤ)) := by
      unfold dftExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc ((v i : ℂ) * dftExp N q (i : ℤ)) * ((v j : ℂ) * dftExp N q (-(j : ℤ)))
        = (v i : ℂ) * (v j : ℂ) * (dftExp N q (i : ℤ) * dftExp N q (-(j : ℤ))) := by ring
      _ = (v i : ℂ) * (v j : ℂ) * dftExp N q ((i : ℤ) - (j : ℤ)) := by rw [hmul_exp]
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hswap : (∑ i : Fin N, ∑ q : Fin N, ∑ j : Fin N,
        (v i : ℂ) * (v j : ℂ) * dftExp N q ((i : ℤ) - (j : ℤ))) =
      ∑ i : Fin N, ∑ j : Fin N,
        (v i : ℂ) * (v j : ℂ) * ∑ q : Fin N, dftExp N q ((i : ℤ) - (j : ℤ)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.mul_sum]
  rw [hswap]; simp_rw [sum_dftExp_sub hN]
  have hdiag : ∀ i : Fin N,
      (∑ j : Fin N, (v i : ℂ) * (v j : ℂ) * (if i = j then (N : ℂ) else 0)) =
        (N : ℂ) * (v i : ℂ) ^ 2 := fun i ↦ by
    rw [Finset.sum_eq_single i (fun _ _ hji ↦ by simp [Ne.symm hji])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]; simp [sq, mul_comm]
  simp_rw [hdiag, ← Finset.mul_sum]
private lemma dft1D_gaussianBlur1D_mulVec {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (w : Fin N → ℝ) (q : Fin N) :
    dft1D (gaussianBlur1D N σ *ᵥ w) q =
      (gaussianFourier1D σ (2 * Real.pi * (q : ℝ) / (N : ℝ)) : ℂ) * dft1D w q := by
  let ω : ℝ := 2 * Real.pi * (q : ℝ) / (N : ℝ)
  have hsum_cexp : Summable fun z : ℤ ↦ (gaussianKernel1D σ z : ℂ) * dftExp N q z := by
    refine Summable.of_norm_bounded (summable_gaussianKernel1D hσ) fun z ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (gaussianKernel1D_nonneg σ z),
      show ‖dftExp N q z‖ = 1 by
        unfold dftExp
        rw [show -Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * (z : ℂ) =
          ((-(2 * Real.pi * (q : ℝ) / (N : ℝ) * (z : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I], mul_one]
  unfold dft1D; simp_rw [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul,
    Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ j : Fin N,
      (∑ i : Fin N, (gaussianBlur1D N σ i j : ℂ) * (w j : ℂ) * dftExp N q (i : ℤ)) =
        (gaussianFourier1D σ ω : ℂ) * ((w j : ℂ) * dftExp N q (j : ℤ)) := fun j ↦ by
    have hsplit_exp : ∀ i : Fin N, dftExp N q (i : ℤ) =
        dftExp N q (j : ℤ) * dftExp N q ((i : ℤ) - (j : ℤ)) := fun i ↦ by
      unfold dftExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [show (∑ i : Fin N, (gaussianBlur1D N σ i j : ℂ) * (w j : ℂ) * dftExp N q (i : ℤ)) =
      ((w j : ℂ) * dftExp N q (j : ℤ)) *
        ∑ i : Fin N, (gaussianBlur1D N σ i j : ℂ) * dftExp N q ((i : ℤ) - (j : ℤ)) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hsplit_exp i]; ring]
    let e : Fin N × ℤ ≃ ℤ := (finProdIntEquiv hN).trans (Equiv.subRight (j : ℤ))
    simp_rw [show ∀ i : Fin N, (gaussianBlur1D N σ i j : ℂ) * dftExp N q ((i : ℤ) - (j : ℤ)) =
        ∑' m : ℤ, (gaussianKernel1D σ (e (i, m)) : ℂ) * dftExp N q (e (i, m)) from fun i ↦ by
      simp only [gaussianBlur1D, Matrix.of_apply, Complex.ofReal_tsum, ← tsum_mul_right]
      exact tsum_congr fun m ↦ by
        rw [show e (i, m) = (i : ℤ) - (j : ℤ) + (N : ℤ) * m by simp [e, finProdIntEquiv]; ring,
          dftExp_periodic hN q ((i : ℤ) - (j : ℤ)) m]]
    rw [sum_fin_tsum_int_equiv e (g := fun z ↦ (gaussianKernel1D σ z : ℂ) * dftExp N q z) hsum_cexp,
      show (∑' z : ℤ, (gaussianKernel1D σ z : ℂ) * dftExp N q z) = (gaussianFourier1D σ ω : ℂ) by
        unfold dftExp; exact tsum_gaussianKernel1D_mul_cexp hσ ω, mul_comm]
  simp_rw [hinner, ← Finset.mul_sum]; rfl
private lemma l2_gaussianBlur1D_mulVec_ge {N : ℕ} (hN : 1 ≤ N) {σ : ℝ} (hσ : 0 < σ)
    (w : Fin N → ℝ) :
    Real.exp (-σ ^ 2 * Real.pi ^ 2 / 2) ^ 2 * (∑ j : Fin N, w j ^ 2) ≤
      ∑ i : Fin N, ((gaussianBlur1D N σ *ᵥ w) i) ^ 2 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  let c₁ : ℝ := Real.exp (-σ ^ 2 * Real.pi ^ 2 / 2); have hc₁ : 0 ≤ c₁ := (Real.exp_pos _).le
  have hsum := Finset.sum_le_sum fun q (_ : q ∈ Finset.univ) ↦
    (show c₁ ^ 2 * ‖dft1D w q‖ ^ 2 ≤ ‖dft1D (gaussianBlur1D N σ *ᵥ w) q‖ ^ 2 by
      rw [dft1D_gaussianBlur1D_mulVec hN hσ w q, norm_mul, mul_pow, Complex.norm_real]
      have hge := gaussianFourier1D_ge hσ (2 * Real.pi * (q : ℝ) / (N : ℝ))
      rw [Real.norm_of_nonneg (hc₁.trans hge)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc₁ hge 2) (sq_nonneg _))
  rw [← Finset.mul_sum, dft1D_parseval hN w, dft1D_parseval hN (gaussianBlur1D N σ *ᵥ w)] at hsum
  nlinarith

/-- By Poisson summation, the minimum singular value of `gaussianBlurMatrix N σ C` ($N \ge 1,
\sigma > 0, C \ge 0$) is bounded below by $C \exp(-\sigma^2 \pi^2)$, uniformly in $N$. -/
theorem matMinSingularValue_gaussianBlurMatrix_ge {N : ℕ} (hN : 1 ≤ N) {σ C : ℝ}
    (hσ : 0 < σ) (hC : 0 ≤ C) :
    C * Real.exp (-σ ^ 2 * Real.pi ^ 2) ≤ matMinSingularValue (gaussianBlurMatrix N σ C) := by
  refine le_matMinSingularValue_of_le_mulVec hN fun u ↦ ?_
  let G₁ := gaussianBlur1D N σ
  let v : Fin N → Fin N → ℝ := fun n₁ k₂ ↦ (G₁ *ᵥ fun n₂ ↦ u (n₁, n₂)) k₂
  have hAu : ∀ k : Grid N,
      (gaussianBlurMatrix N σ C *ᵥ u) k = C * (G₁ *ᵥ fun n₁ ↦ v n₁ k.2) k.1 := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, v]
    simp_rw [gaussianBlurMatrix_eq_mul_1D hN hσ C k, Fintype.sum_prod_type]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n₂ _ ↦ by ring
  let c₁ : ℝ := Real.exp (-σ ^ 2 * Real.pi ^ 2 / 2)
  have hc₁_sq : c₁ ^ 2 * c₁ ^ 2 = Real.exp (-σ ^ 2 * Real.pi ^ 2) ^ 2 := by
    dsimp [c₁]; rw [← pow_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hsq : (C * Real.exp (-σ ^ 2 * Real.pi ^ 2)) ^ 2 * gridL2NormSq u ≤
      gridL2NormSq (gaussianBlurMatrix N σ C *ᵥ u) := by
    rw [gridL2NormSq_def, gridL2NormSq_def]; simp_rw [hAu, Fintype.sum_prod_type, mul_pow]
    have h1 := Finset.sum_le_sum fun k₂ (_ : k₂ ∈ Finset.univ) ↦
      (show C ^ 2 * (c₁ ^ 2 * ∑ n₁ : Fin N, (v n₁ k₂) ^ 2) ≤
          ∑ k₁ : Fin N, C ^ 2 * ((G₁ *ᵥ fun n₁ ↦ v n₁ k₂) k₁) ^ 2 by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (l2_gaussianBlur1D_mulVec_ge hN hσ _) (sq_nonneg C))
    rw [Finset.sum_comm (f := fun k₁ k₂ ↦ C ^ 2 * ((G₁ *ᵥ fun n₁ ↦ v n₁ k₂) k₁) ^ 2)]
    refine le_trans ?_ h1
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (f := fun k₂ n₁ ↦ (v n₁ k₂) ^ 2)]
    have hstep2 : c₁ ^ 2 * (∑ n₁ : Fin N, ∑ n₂ : Fin N, u (n₁, n₂) ^ 2) ≤
        ∑ n₁ : Fin N, ∑ k₂ : Fin N, (v n₁ k₂) ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun n₁ _ ↦ l2_gaussianBlur1D_mulVec_ge hN hσ _
    calc C ^ 2 * Real.exp (-σ ^ 2 * Real.pi ^ 2) ^ 2 * ∑ n₁ : Fin N, ∑ n₂ : Fin N, u (n₁, n₂) ^ 2
        = C ^ 2 * (c₁ ^ 2 * (c₁ ^ 2 * ∑ n₁ : Fin N, ∑ n₂ : Fin N, u (n₁, n₂) ^ 2)) := by
          rw [← hc₁_sq]; ring
      _ ≤ C ^ 2 * (c₁ ^ 2 * ∑ n₁ : Fin N, ∑ k₂ : Fin N, (v n₁ k₂) ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep2 (sq_nonneg c₁)) (sq_nonneg C)
  rw [gridL2Norm_def, gridL2Norm_def, ← Real.sqrt_sq (by positivity : 0 ≤ C * Real.exp _),
    ← Real.sqrt_mul (sq_nonneg _)]; exact Real.sqrt_le_sqrt hsq

/-- Standing coercivity and $\ell_\infty$-norm bounds hold for normalized `gaussianBlurMatrix`. -/
theorem assumptionA1_gaussianBlur {N : ℕ} (hN : 1 ≤ N) {σ C : ℝ} (hσ : 0 < σ) (hC : 0 < C)
    (hnorm : (∑' k : ℤ × ℤ, gaussianKernel2D σ C k) = 1) :
    AssumptionA1 (gaussianBlurMatrix N σ C) (C * Real.exp (-σ ^ 2 * Real.pi ^ 2)) 1 := by
  rw [assumptionA1_iff]
  refine ⟨by positivity, matMinSingularValue_gaussianBlurMatrix_ge hN hσ hC.le, ?_⟩
  rw [matLinfOpNorm_gaussianBlurMatrix hN hσ hC.le, hnorm]

/-! ### 3. Orthonormal Conjugate Mirror Filter Wavelet Transform (`Example 2.1(3)`) -/

/-- High-pass conjugate mirror filter $\mathbf{h}_1[k] = (-1)^{1-k}\mathbf{h}[1-k]$. -/
noncomputable def cmfHighPass (h : Filter1D) : Filter1D :=
  Finsupp.onFinset (h.support.map (Equiv.subLeft (1 : ℤ)).toEmbedding)
    (fun k ↦ (-1 : ℝ) ^ (1 - k) * h (1 - k)) fun k hk ↦
      Finset.mem_map.mpr ⟨1 - k, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk),
        sub_sub_cancel 1 k⟩

theorem cmfHighPass_def (h : Filter1D) :
    cmfHighPass h = Finsupp.onFinset (h.support.map (Equiv.subLeft (1 : ℤ)).toEmbedding)
      (fun k ↦ (-1 : ℝ) ^ (1 - k) * h (1 - k)) fun k hk ↦
        Finset.mem_map.mpr ⟨1 - k, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk),
          sub_sub_cancel 1 k⟩ := by unfold cmfHighPass; rfl

@[simp, grind =] theorem cmfHighPass_apply (h : Filter1D) (k : ℤ) :
    cmfHighPass h k = (-1 : ℝ) ^ (1 - k) * h (1 - k) := by unfold cmfHighPass; simp

/-- Two-channel 1D conjugate mirror filter bank $\mathbf{h}_0 = \mathbf{h}$ and
$\mathbf{h}_1 = \mathrm{cmfHighPass}\,\mathbf{h}$. -/
noncomputable def cmfBank1D (h : Filter1D) (β : Fin 2) : Filter1D :=
  if β = 0 then h else cmfHighPass h

theorem cmfBank1D_def (h : Filter1D) (β : Fin 2) :
    cmfBank1D h β = if β = 0 then h else cmfHighPass h := by unfold cmfBank1D; rfl

@[simp, grind =] theorem cmfBank1D_zero (h : Filter1D) : cmfBank1D h 0 = h := by
  unfold cmfBank1D; rfl
@[simp, grind =] theorem cmfBank1D_one (h : Filter1D) : cmfBank1D h 1 = cmfHighPass h := by
  unfold cmfBank1D; simp

/-- Separable 2D conjugate mirror filter bank on $\{0, 1\}^2$. -/
noncomputable def cmfBank2D (h : Filter1D) (β : Fin 2 × Fin 2) : Filter2D :=
  tensorFilter (cmfBank1D h β.1) (cmfBank1D h β.2)

theorem cmfBank2D_def (h : Filter1D) (β : Fin 2 × Fin 2) :
    cmfBank2D h β = tensorFilter (cmfBank1D h β.1) (cmfBank1D h β.2) := by unfold cmfBank2D; rfl

@[simp, grind =] theorem cmfBank2D_apply (h : Filter1D) (β : Fin 2 × Fin 2) (k : ℤ × ℤ) :
    cmfBank2D h β k = cmfBank1D h β.1 k.1 * cmfBank1D h β.2 k.2 := by unfold cmfBank2D; simp

/-- One-level $N$-periodized 2D decimated wavelet transform matrix on `Grid N` generated by a
1D conjugate mirror filter $\mathbf{h}$. -/
noncomputable def cmfWaveletMatrix (N : ℕ) (h : Filter1D) : Matrix (Grid N) (Grid N) ℝ :=
  Matrix.of fun i n ↦ periodize2D N
    (cmfBank2D h (⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨i.2.1 % 2, Nat.mod_lt _ two_pos⟩))
    ((n.1 : ℤ) - 2 * (i.1.1 / 2 : ℕ), (n.2 : ℤ) - 2 * (i.2.1 / 2 : ℕ))

theorem cmfWaveletMatrix_def (N : ℕ) (h : Filter1D) :
    cmfWaveletMatrix N h = Matrix.of fun i n ↦ periodize2D N
      (cmfBank2D h (⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨i.2.1 % 2, Nat.mod_lt _ two_pos⟩))
      ((n.1 : ℤ) - 2 * (i.1.1 / 2 : ℕ), (n.2 : ℤ) - 2 * (i.2.1 / 2 : ℕ)) := by
  unfold cmfWaveletMatrix; rfl

@[simp, grind =] theorem cmfWaveletMatrix_apply (N : ℕ) (h : Filter1D) (i n : Grid N) :
    cmfWaveletMatrix N h i n = periodize2D N
      (cmfBank2D h (⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩, ⟨i.2.1 % 2, Nat.mod_lt _ two_pos⟩))
      ((n.1 : ℤ) - 2 * (i.1.1 / 2 : ℕ), (n.2 : ℤ) - 2 * (i.2.1 / 2 : ℕ)) := by
  unfold cmfWaveletMatrix; rfl

private lemma sum_abs_cmfBank1D (h : Filter1D) (β : Fin 2) :
    (∑ k ∈ (cmfBank1D h β).support, |cmfBank1D h β k|) = ∑ k ∈ h.support, |h k| := by
  revert β; refine Fin.forall_fin_two.mpr ⟨by rw [cmfBank1D_zero], ?_⟩; rw [cmfBank1D_one]
  have hsupp : (cmfHighPass h).support = h.support.map (Equiv.subLeft (1 : ℤ)).toEmbedding := by
    ext k; simp only [Finsupp.mem_support_iff, cmfHighPass_apply, Finset.mem_map,
      Equiv.coe_toEmbedding, Equiv.subLeft_apply]
    exact ⟨fun hk ↦ ⟨1 - k, right_ne_zero_of_mul hk, sub_sub_cancel 1 k⟩, fun ⟨m, hm, hmk⟩ ↦
      mul_ne_zero (zpow_ne_zero _ (by norm_num)) (by rw [show 1 - k = m by omega]; exact hm)⟩
  rw [hsupp, Finset.sum_map]; refine Finset.sum_congr rfl fun k _ ↦ by
    simp only [cmfHighPass_apply, Equiv.coe_toEmbedding, Equiv.subLeft_apply, sub_sub_cancel,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]

private lemma periodize2D_tensorFilter (N : ℕ) (a₁ a₂ : Filter1D) (k : ℤ × ℤ) :
    periodize2D N (tensorFilter a₁ a₂) k =
      (∑ m₁ ∈ a₁.support with m₁ ≡ k.1 [ZMOD N], a₁ m₁) *
        (∑ m₂ ∈ a₂.support with m₂ ≡ k.2 [ZMOD N], a₂ m₂) := by
  have hsupp : (tensorFilter a₁ a₂).support = a₁.support ×ˢ a₂.support := by
    ext m; simp [Finsupp.mem_support_iff, tensorFilter_apply]
  have hprod : ((a₁.support ×ˢ a₂.support).filter fun m : ℤ × ℤ ↦
        m.1 ≡ k.1 [ZMOD N] ∧ m.2 ≡ k.2 [ZMOD N]) =
      (a₁.support.filter fun m₁ ↦ m₁ ≡ k.1 [ZMOD N]) ×ˢ
        (a₂.support.filter fun m₂ ↦ m₂ ≡ k.2 [ZMOD N]) := by
    ext m; simp [Finset.mem_filter, Finset.mem_product, and_left_comm, and_assoc]
  rw [periodize2D_def, hsupp, hprod, Finset.sum_product, Finset.sum_mul_sum]
  simp_rw [tensorFilter_apply]

private lemma sum_fin_periodize1D_abs {N : ℕ} (hN : 1 ≤ N) (a : Filter1D) (s : ℤ) :
    (∑ n : Fin N, ∑ m ∈ a.support with m ≡ (n : ℤ) - s [ZMOD N], |a m|) =
      ∑ m ∈ a.support, |a m| := by
  simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
  let n₀ : Fin N := ⟨((m + s) % (N : ℤ)).toNat, by
    have := Int.emod_nonneg (m + s) hN0.ne'; have := Int.emod_lt_of_pos (m + s) hN0; omega⟩
  have hn₀_val : (n₀ : ℤ) = (m + s) % (N : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (m + s) hN0.ne')
  have hn₀_mod : m ≡ (n₀ : ℤ) - s [ZMOD N] := by
    rw [Int.ModEq, hn₀_val]
    calc m % (N : ℤ) = (m + s - s) % (N : ℤ) := by ring_nf
      _ = ((m + s) % (N : ℤ) - s) % (N : ℤ) := Int.ModEq.sub_right s (Int.emod_emod _ _).symm
  refine Finset.sum_eq_single n₀ (fun n _ hnn₀ ↦ ite_eq_right_iff.mpr fun hmod ↦ False.elim <|
    hnn₀ <| Fin.ext <| by
      have h1 : ((n : ℤ) - s + s) % (N : ℤ) = (m + s) % (N : ℤ) := hmod.symm.add_right s
      rw [sub_add_cancel, Int.emod_eq_of_lt (Nat.cast_nonneg n.1) (by exact_mod_cast n.2)] at h1
      exact_mod_cast h1.trans hn₀_val.symm)
    (fun hmem ↦ False.elim (hmem (Finset.mem_univ n₀))) |>.trans (by simp [hn₀_mod])

/-- General $\ell_\infty$ operator norm bound $\|\mathbf{A}\|_\infty \le
\|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$ for `cmfWaveletMatrix N h` (equality holds when wrap-around
terms modulo $N$ do not cancel; see `matLinfOpNorm_cmfWaveletMatrix_eq_of_injOn`). -/
theorem matLinfOpNorm_cmfWaveletMatrix_le {N : ℕ} (hN : 1 ≤ N) (h : Filter1D) :
    matLinfOpNorm (cmfWaveletMatrix N h) ≤ (∑ k ∈ h.support, |h k|) ^ 2 := by
  let H : ℝ := ∑ k ∈ h.support, |h k|
  rw [matLinfOpNorm_eq_sup_sum]
  change (((Finset.univ : Finset (Grid N)).sup fun i ↦
    ∑ n : Grid N, ‖cmfWaveletMatrix N h i n‖₊ : ℝ≥0) : ℝ) ≤ H ^ 2
  rw [← NNReal.coe_mk (H ^ 2) (sq_nonneg H), NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _; rw [← NNReal.coe_le_coe]; push_cast
  let β₁ : Fin 2 := ⟨i.1.1 % 2, Nat.mod_lt _ two_pos⟩
  let β₂ : Fin 2 := ⟨i.2.1 % 2, Nat.mod_lt _ two_pos⟩
  let s₁ : ℤ := 2 * (i.1.1 / 2 : ℕ); let s₂ : ℤ := 2 * (i.2.1 / 2 : ℕ)
  have hentry : ∀ n : Grid N, ‖cmfWaveletMatrix N h i n‖ =
      |∑ m₁ ∈ (cmfBank1D h β₁).support with m₁ ≡ (n.1 : ℤ) - s₁ [ZMOD N], cmfBank1D h β₁ m₁| *
        |∑ m₂ ∈ (cmfBank1D h β₂).support with m₂ ≡ (n.2 : ℤ) - s₂ [ZMOD N], cmfBank1D h β₂ m₂| :=
    fun n ↦ by
      rw [cmfWaveletMatrix_apply, cmfBank2D_def, periodize2D_tensorFilter, Real.norm_eq_abs,
        abs_mul]
  simp_rw [hentry, Fintype.sum_prod_type, ← Finset.sum_mul_sum]
  have h1d : ∀ (β : Fin 2) (s : ℤ), (∑ n₁ : Fin N,
      |∑ m ∈ (cmfBank1D h β).support with m ≡ (n₁ : ℤ) - s [ZMOD N], cmfBank1D h β m|) ≤ H :=
    fun β s ↦ (Finset.sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _).trans_eq
      ((sum_fin_periodize1D_abs hN _ _).trans (sum_abs_cmfBank1D h β))
  rw [sq]; exact mul_le_mul (h1d β₁ s₁) (h1d β₂ s₂)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Exact equality $\|\mathbf{A}\|_\infty = \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$ when
`k ↦ k % N` is injective on `h.support`. -/
theorem matLinfOpNorm_cmfWaveletMatrix_eq_of_injOn {N : ℕ} (hN : 1 ≤ N) (h : Filter1D)
    (hinj : Set.InjOn (fun k : ℤ ↦ k % (N : ℤ)) h.support) :
    matLinfOpNorm (cmfWaveletMatrix N h) = (∑ k ∈ h.support, |h k|) ^ 2 := by
  apply le_antisymm (matLinfOpNorm_cmfWaveletMatrix_le hN h)
  let i₀ : Grid N := (⟨0, by omega⟩, ⟨0, by omega⟩); let H : ℝ := ∑ k ∈ h.support, |h k|
  have hrow0 : (∑ n : Grid N, ‖cmfWaveletMatrix N h i₀ n‖) = H ^ 2 := by
    have hentry : ∀ n : Grid N, ‖cmfWaveletMatrix N h i₀ n‖ =
        |∑ m₁ ∈ h.support with m₁ ≡ (n.1 : ℤ) [ZMOD N], h m₁| *
          |∑ m₂ ∈ h.support with m₂ ≡ (n.2 : ℤ) [ZMOD N], h m₂| := fun n ↦ by
      rw [cmfWaveletMatrix_apply, show (⟨0 % 2, Nat.mod_lt 0 two_pos⟩ : Fin 2) = 0 from rfl,
        cmfBank2D_def, cmfBank1D_zero, periodize2D_tensorFilter, Real.norm_eq_abs, abs_mul]
      simp [i₀]
    simp_rw [hentry, Fintype.sum_prod_type, ← Finset.sum_mul_sum, ← sq]; congr 1
    have h1d : ∀ n₁ : Fin N, |∑ m ∈ h.support with m ≡ (n₁ : ℤ) [ZMOD N], h m| =
        ∑ m ∈ h.support with m ≡ (n₁ : ℤ) [ZMOD N], |h m| := fun n₁ ↦ by
      let F := h.support.filter fun m ↦ m ≡ (n₁ : ℤ) [ZMOD N]
      have hcard : F.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
        simp only [F, Finset.mem_filter] at ha hb; exact hinj ha.1 hb.1 (ha.2.trans hb.2.symm)
      rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨x, hx⟩
      by_cases hmem : x ∈ F
      · simp [F, Finset.Subset.antisymm hx (Finset.singleton_subset_iff.mpr hmem)]
      · simp [F, Finset.eq_empty_of_forall_notMem fun y hy ↦
          hmem (Finset.mem_singleton.mp (hx hy) ▸ hy)]
    simp_rw [h1d]; simpa using sum_fin_periodize1D_abs hN h 0
  rw [← hrow0, matLinfOpNorm_eq_sup_sum]
  have hle := NNReal.coe_le_coe.mpr <|
    Finset.le_sup (f := fun i ↦ ∑ n : Grid N, ‖cmfWaveletMatrix N h i n‖₊) (Finset.mem_univ i₀)
  push_cast at hle; exact hle

/-- Every orthogonal 2D conjugate mirror filter wavelet transform matrix on `Grid N` ($N \ge 1$)
has $\sigma_{\min}(\mathbf{A}) = 1$ and $\sigma_{\max}(\mathbf{A}) = 1$ (`Example 2.1(3)`). -/
theorem cmfWaveletMatrix_singularValues {N : ℕ} (hN : 1 ≤ N) (h : Filter1D)
    (horth : (cmfWaveletMatrix N h)ᵀ * cmfWaveletMatrix N h = 1) :
    matMinSingularValue (cmfWaveletMatrix N h) = 1 ∧
      matMaxSingularValue (cmfWaveletMatrix N h) = 1 :=
  ⟨matMinSingularValue_of_transpose_mul_self hN horth,
   matMaxSingularValue_of_transpose_mul_self hN horth⟩

/-- Standing coercivity and $\ell_\infty$-norm bounds hold for any orthogonal 2D conjugate mirror
filter wavelet transform matrix on `Grid N` ($N \ge 1$). -/
theorem assumptionA1_cmfWavelet {N : ℕ} (hN : 1 ≤ N) (h : Filter1D)
    (horth : (cmfWaveletMatrix N h)ᵀ * cmfWaveletMatrix N h = 1) :
    AssumptionA1 (cmfWaveletMatrix N h) 1 ((∑ k ∈ h.support, |h k|) ^ 2) := by
  rw [assumptionA1_iff, matMinSingularValue_of_transpose_mul_self hN horth]
  exact ⟨zero_lt_one, le_rfl, matLinfOpNorm_cmfWaveletMatrix_le hN h⟩

/-- Concrete 1D Haar conjugate mirror filter $\mathbf{h}[0] = \mathbf{h}[1] = 1/\sqrt{2}$. -/
noncomputable def haarFilter1D : Filter1D :=
  Finsupp.single 0 (1 / Real.sqrt 2) + Finsupp.single 1 (1 / Real.sqrt 2)

/-- Concrete non-vacuity witness on `Grid 2`: the 2D Haar wavelet transform matrix is orthogonal,
has $\sigma_{\min} = 1$ and $\|\mathbf{A}\|_\infty = 2$, and satisfies `AssumptionA1`. -/
theorem assumptionA1_haarWavelet_grid2 :
    (cmfWaveletMatrix 2 haarFilter1D)ᵀ * cmfWaveletMatrix 2 haarFilter1D = 1 ∧
      matMinSingularValue (cmfWaveletMatrix 2 haarFilter1D) = 1 ∧
      matLinfOpNorm (cmfWaveletMatrix 2 haarFilter1D) = 2 ∧
      AssumptionA1 (cmfWaveletMatrix 2 haarFilter1D) 1 2 := by
  have hpos : (0 : ℝ) < (Real.sqrt 2)⁻¹ := by positivity
  have hsupp : haarFilter1D.support = {0, 1} := by
    ext k; by_cases hk0 : k = 0
    · subst hk0; simp [haarFilter1D, hpos.ne']
    · by_cases hk1 : k = 1
      · subst hk1; simp [haarFilter1D, hpos.ne']
      · simp [haarFilter1D, Finsupp.single_eq_of_ne hk0, Finsupp.single_eq_of_ne hk1, hk0, hk1]
  have hval0 : haarFilter1D 0 = (Real.sqrt 2)⁻¹ := by simp [haarFilter1D]
  have hval1 : haarFilter1D 1 = (Real.sqrt 2)⁻¹ := by simp [haarFilter1D]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  have hsub : ∀ b : Fin 2, (cmfBank1D haarFilter1D b).support ⊆ {0, 1} :=
    Fin.forall_fin_two.mpr ⟨by rw [cmfBank1D_zero, hsupp], fun k hk ↦ by
      rw [cmfBank1D_one, Finsupp.mem_support_iff, cmfHighPass_apply] at hk
      have := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)
      rw [hsupp] at this; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega⟩
  have h1d : ∀ (b n : Fin 2),
      (∑ m ∈ (cmfBank1D haarFilter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D haarFilter1D b m) =
        if b = 0 then (Real.sqrt 2)⁻¹
        else if n = 0 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹ := by
    intro b n
    have hsum_eq : (∑ m ∈ (cmfBank1D haarFilter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D haarFilter1D b m) =
        ∑ m ∈ ({0, 1} : Finset ℤ) with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D haarFilter1D b m :=
      Finset.sum_subset (Finset.filter_subset_filter _ (hsub b)) fun m hm hnot ↦
        Finsupp.notMem_support_iff.mp fun hs ↦ hnot (Finset.mem_filter.mpr
          ⟨hs, (Finset.mem_filter.mp hm).2⟩)
    rw [hsum_eq]; fin_cases b <;> fin_cases n <;>
      simp +decide [Finset.sum_filter, hval0, hval1]
  have hentry : ∀ i n : Grid 2, cmfWaveletMatrix 2 haarFilter1D i n =
      (if i.1 = 0 then (Real.sqrt 2)⁻¹
        else if n.1 = 0 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹) *
      (if i.2 = 0 then (Real.sqrt 2)⁻¹
        else if n.2 = 0 then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹) := by
    intro ⟨i₁, i₂⟩ ⟨n₁, n₂⟩
    have hi₁ : (⟨i₁.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = i₁ ∧ i₁.1 / 2 = 0 := by
      fin_cases i₁ <;> decide
    have hi₂ : (⟨i₂.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = i₂ ∧ i₂.1 / 2 = 0 := by
      fin_cases i₂ <;> decide
    rw [cmfWaveletMatrix_apply, hi₁.1, hi₂.1, hi₁.2, hi₂.2, cmfBank2D_def, periodize2D_tensorFilter]
    simp only [Nat.cast_zero, mul_zero]; rw [h1d i₁ n₁, h1d i₂ n₂]
  have horth : (cmfWaveletMatrix 2 haarFilter1D)ᵀ * cmfWaveletMatrix 2 haarFilter1D = 1 := by
    ext ⟨n₁, n₂⟩ ⟨m₁, m₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hentry]
    fin_cases n₁ <;> fin_cases n₂ <;> fin_cases m₁ <;> fin_cases m₂ <;> simp [hsq2] <;> norm_num
  have hl1 : (∑ k ∈ haarFilter1D.support, |haarFilter1D k|) ^ 2 = 2 := by
    rw [hsupp, Finset.sum_pair (by decide), hval0, hval1, abs_of_pos hpos]; nlinarith [hsq2]
  have hinj : Set.InjOn (fun k : ℤ ↦ k % (2 : ℤ)) haarFilter1D.support := by
    rw [hsupp]; intro a ha b hb (hab : a % 2 = b % 2)
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
  refine ⟨horth, matMinSingularValue_of_transpose_mul_self (by decide) horth,
    (matLinfOpNorm_cmfWaveletMatrix_eq_of_injOn (by decide) haarFilter1D hinj).trans hl1, ?_⟩
  rw [← hl1]; exact assumptionA1_cmfWavelet (by decide) haarFilter1D horth

/-- Concrete 1D Daubechies-4 conjugate mirror filter supported on `{0, 1, 2, 3}`. -/
noncomputable def db4Filter1D : Filter1D :=
  Finsupp.single 0 ((1 + Real.sqrt 3) / (4 * Real.sqrt 2)) +
  Finsupp.single 1 ((3 + Real.sqrt 3) / (4 * Real.sqrt 2)) +
  Finsupp.single 2 ((3 - Real.sqrt 3) / (4 * Real.sqrt 2)) +
  Finsupp.single 3 ((1 - Real.sqrt 3) / (4 * Real.sqrt 2))

/-- Wrap-around cancellation counterexample for Example 2.1(3) on a small periodic grid ($N = 2$):
for the orthogonal Daubechies-4 conjugate mirror filter $\mathbf{h}$ ($\sum_k \mathbf{h}[k]^2 = 1$,
$\sum_k \mathbf{h}[k]\mathbf{h}[k+2] = 0$), the periodized 2D wavelet matrix $\mathbf{A}$ is
orthogonal ($\mathbf{A}^T\mathbf{A} = \mathbf{A}\mathbf{A}^T = \mathbf{I}$) with
$\|\mathbf{A}\|_\infty = 2 < \|\mathbf{h}\|_{\ell_1(\mathbb{Z})}^2$. -/
theorem cmfWaveletMatrix_linfOpNorm_lt_sq_l1_wraparound :
    (∑ k ∈ db4Filter1D.support, db4Filter1D k ^ 2) = 1 ∧
      (∑ k ∈ db4Filter1D.support, db4Filter1D k * db4Filter1D (k + 2)) = 0 ∧
      (cmfWaveletMatrix 2 db4Filter1D)ᵀ * cmfWaveletMatrix 2 db4Filter1D = 1 ∧
      cmfWaveletMatrix 2 db4Filter1D * (cmfWaveletMatrix 2 db4Filter1D)ᵀ = 1 ∧
      matLinfOpNorm (cmfWaveletMatrix 2 db4Filter1D) <
        (∑ k ∈ db4Filter1D.support, |db4Filter1D k|) ^ 2 := by
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt3_gt1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt3_lt2 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv0 : db4Filter1D 0 = (1 + Real.sqrt 3) / (4 * Real.sqrt 2) := by simp [db4Filter1D]
  have hv1 : db4Filter1D 1 = (3 + Real.sqrt 3) / (4 * Real.sqrt 2) := by simp [db4Filter1D]
  have hv2 : db4Filter1D 2 = (3 - Real.sqrt 3) / (4 * Real.sqrt 2) := by simp [db4Filter1D]
  have hv3 : db4Filter1D 3 = (1 - Real.sqrt 3) / (4 * Real.sqrt 2) := by simp [db4Filter1D]
  have hpos0 : 0 < db4Filter1D 0 := by rw [hv0]; positivity
  have hpos1 : 0 < db4Filter1D 1 := by rw [hv1]; positivity
  have hpos2 : 0 < db4Filter1D 2 := by rw [hv2]; exact div_pos (by linarith) (by positivity)
  have hneg3 : db4Filter1D 3 < 0 := by
    rw [hv3]; exact div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hsupp : db4Filter1D.support = {0, 1, 2, 3} := by
    ext k
    by_cases h0 : k = 0
    · subst h0; simp [hpos0.ne']
    · by_cases h1 : k = 1
      · subst h1; simp [hpos1.ne']
      · by_cases h2 : k = 2
        · subst h2; simp [hpos2.ne']
        · by_cases h3 : k = 3
          · subst h3; simp [hneg3.ne]
          · simp [db4Filter1D, Finsupp.single_eq_of_ne h0, Finsupp.single_eq_of_ne h1,
              Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h3, h0, h1, h2, h3]
  have hnorm2 : (∑ k ∈ db4Filter1D.support, db4Filter1D k ^ 2) = 1 := by
    rw [hsupp]
    simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
      Finset.sum_singleton, hv0, hv1, hv2, hv3]
    field_simp [hsqrt2_pos.ne']
    nlinarith [hsq2, hsq3]
  have hshift2 : (∑ k ∈ db4Filter1D.support, db4Filter1D k * db4Filter1D (k + 2)) = 0 := by
    rw [hsupp]
    have hv4 : db4Filter1D 4 = 0 := by simp [db4Filter1D]
    have hv5 : db4Filter1D 5 = 0 := by simp [db4Filter1D]
    simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
      Finset.sum_singleton]
    norm_num only
    rw [hv0, hv1, hv2, hv3, hv4, hv5]
    field_simp [hsqrt2_pos.ne']
    nlinarith [hsq3]
  have hsub_db4 : ∀ b : Fin 2, (cmfBank1D db4Filter1D b).support ⊆ {-2, -1, 0, 1, 2, 3} :=
    Fin.forall_fin_two.mpr ⟨by
      rw [cmfBank1D_zero, hsupp]
      intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢; omega,
      fun k hk ↦ by
        rw [cmfBank1D_one, Finsupp.mem_support_iff, cmfHighPass_apply] at hk
        have := Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hk)
        rw [hsupp] at this
        simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; omega⟩
  have hhaar_sub : ∀ b : Fin 2, (cmfBank1D haarFilter1D b).support ⊆ {0, 1} :=
    Fin.forall_fin_two.mpr ⟨by
      intro k hk; rw [cmfBank1D_zero, Finsupp.mem_support_iff] at hk
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hk (by simp [haarFilter1D, Finsupp.single_eq_of_ne hnot.1,
        Finsupp.single_eq_of_ne hnot.2]),
      fun k hk ↦ by
        rw [cmfBank1D_one, Finsupp.mem_support_iff, cmfHighPass_apply] at hk
        have hne := right_ne_zero_of_mul hk
        by_contra hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        have h0 : (1 - k) ≠ 0 := by omega
        have h1 : (1 - k) ≠ 1 := by omega
        exact hne (by simp [haarFilter1D, Finsupp.single_eq_of_ne h0,
          Finsupp.single_eq_of_ne h1])⟩
  have h1d_eq : ∀ (b n : Fin 2),
      (∑ m ∈ (cmfBank1D db4Filter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D db4Filter1D b m) =
        ∑ m ∈ (cmfBank1D haarFilter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D haarFilter1D b m := by
    intro b n
    have hL : (∑ m ∈ (cmfBank1D db4Filter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D db4Filter1D b m) =
        ∑ m ∈ ({-2, -1, 0, 1, 2, 3} : Finset ℤ) with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D db4Filter1D b m :=
      Finset.sum_subset (Finset.filter_subset_filter _ (hsub_db4 b)) fun m hm hnot ↦
        Finsupp.notMem_support_iff.mp fun hs ↦ hnot (Finset.mem_filter.mpr
          ⟨hs, (Finset.mem_filter.mp hm).2⟩)
    have hR : (∑ m ∈ (cmfBank1D haarFilter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D haarFilter1D b m) =
        ∑ m ∈ ({0, 1} : Finset ℤ) with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
          cmfBank1D haarFilter1D b m :=
      Finset.sum_subset (Finset.filter_subset_filter _ (hhaar_sub b)) fun m hm hnot ↦
        Finsupp.notMem_support_iff.mp fun hs ↦ hnot (Finset.mem_filter.mpr
          ⟨hs, (Finset.mem_filter.mp hm).2⟩)
    rw [hL, hR]
    have hvm1 : db4Filter1D (-1) = 0 := by simp [db4Filter1D]
    have hvm2 : db4Filter1D (-2) = 0 := by simp [db4Filter1D]
    have hhv0 : haarFilter1D 0 = 1 / Real.sqrt 2 := by simp [haarFilter1D]
    have hhv1 : haarFilter1D 1 = 1 / Real.sqrt 2 := by simp [haarFilter1D]
    fin_cases b <;> fin_cases n <;>
      simp +decide [Finset.sum_filter, hv0, hv1, hv2, hv3, hvm1, hvm2, hhv0, hhv1] <;>
      field_simp [hsqrt2_pos.ne'] <;> ring
  have hmat_eq : cmfWaveletMatrix 2 db4Filter1D = cmfWaveletMatrix 2 haarFilter1D := by
    ext ⟨i₁, i₂⟩ ⟨n₁, n₂⟩
    have hi₁ : i₁.1 / 2 = 0 := by fin_cases i₁ <;> decide
    have hi₂ : i₂.1 / 2 = 0 := by fin_cases i₂ <;> decide
    rw [cmfWaveletMatrix_apply, cmfWaveletMatrix_apply, cmfBank2D_def, cmfBank2D_def,
      periodize2D_tensorFilter, periodize2D_tensorFilter, hi₁, hi₂]
    simp only [Nat.cast_zero, mul_zero, h1d_eq]
  obtain ⟨horth, _, hlinf, _⟩ := assumptionA1_haarWavelet_grid2
  rw [← hmat_eq] at horth hlinf
  have horth_right : cmfWaveletMatrix 2 db4Filter1D * (cmfWaveletMatrix 2 db4Filter1D)ᵀ = 1 := by
    have h1d_h : ∀ (b n : Fin 2),
        (∑ m ∈ (cmfBank1D haarFilter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
            cmfBank1D haarFilter1D b m) =
          if b = 0 then 1 / Real.sqrt 2
          else if n = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2 := by
      intro b n
      have hR : (∑ m ∈ (cmfBank1D haarFilter1D b).support with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
            cmfBank1D haarFilter1D b m) =
          ∑ m ∈ ({0, 1} : Finset ℤ) with m ≡ (n : ℤ) - 0 [ZMOD (2 : ℕ)],
            cmfBank1D haarFilter1D b m :=
        Finset.sum_subset (Finset.filter_subset_filter _ (hhaar_sub b)) fun m hm hnot ↦
          Finsupp.notMem_support_iff.mp fun hs ↦ hnot (Finset.mem_filter.mpr
            ⟨hs, (Finset.mem_filter.mp hm).2⟩)
      have hhv0 : haarFilter1D 0 = 1 / Real.sqrt 2 := by simp [haarFilter1D]
      have hhv1 : haarFilter1D 1 = 1 / Real.sqrt 2 := by simp [haarFilter1D]
      rw [hR]; fin_cases b <;> fin_cases n <;> simp +decide [Finset.sum_filter, hhv0, hhv1]
    have hentry : ∀ i n : Grid 2, cmfWaveletMatrix 2 haarFilter1D i n =
        (if i.1 = 0 then 1 / Real.sqrt 2
          else if n.1 = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2) *
        (if i.2 = 0 then 1 / Real.sqrt 2
          else if n.2 = 0 then -(1 / Real.sqrt 2) else 1 / Real.sqrt 2) := by
      intro ⟨i₁, i₂⟩ ⟨n₁, n₂⟩
      have hi₁ : (⟨i₁.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = i₁ ∧ i₁.1 / 2 = 0 := by
        fin_cases i₁ <;> decide
      have hi₂ : (⟨i₂.1 % 2, Nat.mod_lt _ two_pos⟩ : Fin 2) = i₂ ∧ i₂.1 / 2 = 0 := by
        fin_cases i₂ <;> decide
      rw [cmfWaveletMatrix_apply, hi₁.1, hi₂.1, hi₁.2, hi₂.2, cmfBank2D_def,
        periodize2D_tensorFilter]
      simp only [Nat.cast_zero, mul_zero]; rw [h1d_h i₁ n₁, h1d_h i₂ n₂]
    rw [hmat_eq]
    ext ⟨n₁, n₂⟩ ⟨m₁, m₂⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      hentry]
    fin_cases n₁ <;> fin_cases n₂ <;> fin_cases m₁ <;> fin_cases m₂ <;>
      simp <;> field_simp [hsqrt2_pos.ne'] <;> nlinarith [hsq2]
  have hl1_gt : 2 < (∑ k ∈ db4Filter1D.support, |db4Filter1D k|) ^ 2 := by
    rw [hsupp]
    simp only [Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2, 3} : Finset ℤ)),
      Finset.sum_insert (by decide : (2 : ℤ) ∉ ({3} : Finset ℤ)),
      Finset.sum_singleton]
    rw [abs_of_pos hpos0, abs_of_pos hpos1, abs_of_pos hpos2, abs_of_neg hneg3,
      hv0, hv1, hv2, hv3]
    have hsum : (1 + Real.sqrt 3) / (4 * Real.sqrt 2) +
        ((3 + Real.sqrt 3) / (4 * Real.sqrt 2) +
          ((3 - Real.sqrt 3) / (4 * Real.sqrt 2) + -((1 - Real.sqrt 3) / (4 * Real.sqrt 2)))) =
        (3 + Real.sqrt 3) / (2 * Real.sqrt 2) := by
      field_simp [hsqrt2_pos.ne']; ring
    rw [hsum, div_pow, mul_pow, hsq2]
    nlinarith [hsq3, hsqrt3_gt1]
  exact ⟨hnorm2, hshift2, horth, horth_right, hlinf.trans_lt hl1_gt⟩

end Papers.arxiv_2208_10416
