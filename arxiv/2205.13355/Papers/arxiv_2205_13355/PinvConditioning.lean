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

public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.Probability.RandomMatrix.GaussianComparison
public import Papers.arxiv_2205_13355.NystromApprox

import PaperLib.NumericalAnalysis.LinearAlgebra.TruncatedSVD
import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Moore–Penrose Condition Numbers and Gaussian Singular-Value Tail Bounds

Formalization of the Moore–Penrose Euclidean $2$-norm condition number $\kappa(A) =
\|A^{\dagger}\|_2 \|A\|_2$, its exact formulas on truncated SVD approximations `A.truncatedSVD k`
and full-row-rank matrices, and companion Davidson–Szarek and Szarek singular-value tail bounds
for standard Gaussian matrices from Section 2.1 of Erin Carson and Ieva Daužickaitė, *Single-Pass
Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Moore–Penrose $2$-norm condition number & truncated SVD**: `l2PinvCondNumber`,
  `one_le_l2PinvCondNumber_of_ne_zero`, `l2PinvCondNumber_eq_l2CondNumber_of_isUnit`,
  `truncatedSVD_eq_self_of_rank_le`, `l2_opNorm_truncatedSVD_le`,
  `l2_opNorm_truncatedSVD_eq_opNorm`, `l2_opNorm_pinv_truncatedSVD`,
  `l2PinvCondNumber_truncatedSVD`, `one_le_l2PinvCondNumber_truncatedSVD`,
  `l2PinvCondNumber_truncatedSVD_eq_eigenvalues₀`,
  `posDef_self_mul_transpose_of_pos_singularValues`,
  `pinv_eq_transpose_mul_inv_of_pos_singularValues`, `l2_opNorm_pinv_of_pos_singularValues`,
  `l2_opNorm_inv_self_mul_transpose_of_pos_singularValues`.
- **Gaussian spectral norm & smallest singular value tail bounds**:
  `continuous_singularValues`, `measurable_singularValues`,
  `measureReal_l2_opNorm_gt_stdGaussianMatrix_le`,
  `measureReal_l2_opNorm_ge_stdGaussianMatrix_le`,
  `measureReal_singularValues_pred_lt_stdGaussianMatrix_le`.
- **Non-vacuity witness**: `exists_l2PinvCondNumber_vs_l2CondNumber_fin_two`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2205.13355v3`), Section 2.1:
  - Moore–Penrose condition number $\kappa(A) = \|A^{\dagger}\|_2 \|A\|_2$ and rank-$k$
    truncated-SVD conditioning: `l2PinvCondNumber`, `l2PinvCondNumber_truncatedSVD`,
    `l2PinvCondNumber_truncatedSVD_eq_eigenvalues₀`.
  - Companion Davidson–Szarek spectral norm tail bound and Szarek smallest singular value tail
    bound (with universal constant $c_1 = e$): `measureReal_l2_opNorm_ge_stdGaussianMatrix_le`,
    `measureReal_singularValues_pred_lt_stdGaussianMatrix_le`.
-/

public section

namespace Papers.arxiv_2205_13355

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace Topology

/-! ### 1. Moore–Penrose $2$-Norm Condition Number and Truncated-SVD Formulas -/

section PinvCondNumber

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The **Moore–Penrose $2$-norm condition number** `‖A.pinv‖ * ‖A‖` of a real matrix `A` in the
Euclidean spectral operator norm (`Matrix.Norms.L2Operator`). Unlike `Matrix.l2CondNumber` (which
uses `A⁻¹` and vanishes on singular matrices), `l2PinvCondNumber` measures the ratio of extremal
positive singular values on rank-deficient matrices such as `A.truncatedSVD k`. -/
noncomputable def l2PinvCondNumber (A : Matrix m n ℝ) : ℝ :=
  ‖A.pinv‖ * ‖A‖

/-- Definitional expansion of `l2PinvCondNumber`. -/
theorem l2PinvCondNumber_def (A : Matrix m n ℝ) :
    l2PinvCondNumber A = ‖A.pinv‖ * ‖A‖ := by rfl

@[simp, grind =]
theorem l2PinvCondNumber_zero : l2PinvCondNumber (0 : Matrix m n ℝ) = 0 := by
  simp [l2PinvCondNumber_def]

/-- Nonnegativity `0 ≤ l2PinvCondNumber A` for every real matrix `A`. -/
theorem l2PinvCondNumber_nonneg (A : Matrix m n ℝ) : 0 ≤ l2PinvCondNumber A :=
  mul_nonneg (norm_nonneg A.pinv) (norm_nonneg A)

/-- Involution invariance `l2PinvCondNumber A.pinv = l2PinvCondNumber A`. -/
@[simp, grind =]
theorem l2PinvCondNumber_pinv (A : Matrix m n ℝ) :
    l2PinvCondNumber A.pinv = l2PinvCondNumber A := by
  rw [l2PinvCondNumber_def, l2PinvCondNumber_def, pinv_pinv, mul_comm]

/-- Transpose invariance `l2PinvCondNumber Aᵀ = l2PinvCondNumber A`. -/
@[simp, grind =]
theorem l2PinvCondNumber_transpose (A : Matrix m n ℝ) :
    l2PinvCondNumber Aᵀ = l2PinvCondNumber A := by
  have hp : Aᵀ.pinv = A.pinvᵀ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose A
  have hn1 : ‖A.pinvᵀ‖ = ‖A.pinv‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A.pinv
  have hn2 : ‖Aᵀ‖ = ‖A‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose A
  rw [l2PinvCondNumber_def, l2PinvCondNumber_def, hp, hn1, hn2]

/-- Every nonzero real matrix satisfies `1 ≤ l2PinvCondNumber A`, since `A * A.pinv` is a nonzero
symmetric idempotent matrix of Euclidean operator norm `1`. -/
theorem one_le_l2PinvCondNumber_of_ne_zero {A : Matrix m n ℝ} (hA : A ≠ 0) :
    1 ≤ l2PinvCondNumber A := by
  let P : Matrix m m ℝ := A * A.pinv
  have hP_ne : P ≠ 0 := fun h0 ↦ hA <| by
    rw [← mul_pinv_mul_self A, show A * A.pinv * A = P * A from rfl, h0, Matrix.zero_mul]
  have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP_ne
  have hP_gram : Pᴴ * P = P := by
    rw [(isHermitian_mul_pinv A).eq]
    calc (A * A.pinv) * (A * A.pinv) = (A * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = P := by rw [mul_pinv_mul_self]
  have hP_sq : ‖P‖ * ‖P‖ = ‖P‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self P, hP_gram]
  have hP_one : ‖P‖ = 1 := mul_left_cancel₀ hP_pos.ne' (hP_sq.trans (mul_one ‖P‖).symm)
  rw [l2PinvCondNumber_def, mul_comm]
  exact hP_one ▸ l2_opNorm_mul A A.pinv

end PinvCondNumber

section PinvCondNumberSquare

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On a nonempty index type, the identity matrix has `l2PinvCondNumber` equal to `1`. -/
@[simp, grind =]
theorem l2PinvCondNumber_one [Nonempty n] : l2PinvCondNumber (1 : Matrix n n ℝ) = 1 := by
  have hone : ‖(1 : Matrix n n ℝ)‖ = 1 := by rw [← diagonal_one, l2_opNorm_diagonal]; simp
  rw [l2PinvCondNumber_def, pinv_one, hone, mul_one]

/-- For an invertible square matrix `A`, `l2PinvCondNumber A` coincides with `A.l2CondNumber`. -/
theorem l2PinvCondNumber_eq_l2CondNumber_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A) :
    l2PinvCondNumber A = A.l2CondNumber := by
  rw [l2PinvCondNumber_def, l2CondNumber_def, IsUnit.pinv_eq_inv hA, mul_comm]

end PinvCondNumberSquare

section TruncatedSVDAndFullRowRank

private lemma norm_toCLM_eq_l2_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    ‖LinearMap.toContinuousLinearMap (toEuclideanLin M)‖ = ‖M‖ :=
  rfl

private lemma l2_opNorm_eq_singularValues_zero' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) :
    ‖M‖ = (toEuclideanLin M).singularValues 0 := by
  rw [← norm_toCLM_eq_l2_opNorm, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] {V : Matrix m k ℝ} (hV : Vᵀ * V = 1) : ‖V‖ ≤ 1 := by
  have hsq : ‖V‖ * ‖V‖ = ‖(1 : Matrix k k ℝ)‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hV] using
      (l2_opNorm_conjTranspose_mul_self V).symm
  have h1 : ‖(1 : Matrix k k ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg V]

private lemma norm_toEuclideanLin_isometry {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] {V : Matrix m k ℝ} (hV : Vᵀ * V = 1)
    (x : EuclideanSpace ℝ k) : ‖toEuclideanLin V x‖ = ‖x‖ := by
  classical
  have hsq : ‖toEuclideanLin V x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
      ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hV, toLpLin_one,
      LinearMap.id_apply, real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- When `A.rank ≤ k`, the rank-`k` truncated SVD coincides with `A`. -/
theorem truncatedSVD_eq_self_of_rank_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {A : Matrix m n ℝ} {k : ℕ} (hA : A.rank ≤ k) : A.truncatedSVD k = A := by
  have hσ : (toEuclideanLin A).singularValues k = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin]
    exact hA
  have hnorm : ‖A - A.truncatedSVD k‖ = 0 := (A.l2_opNorm_sub_truncatedSVD k).trans hσ
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm)).symm

/-- Spectral contraction `‖A.truncatedSVD k‖ ≤ ‖A‖` for every `k : ℕ`. -/
theorem l2_opNorm_truncatedSVD_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) (k : ℕ) : ‖A.truncatedSVD k‖ ≤ ‖A‖ := by
  let v := (toEuclideanLin A).rightSingularBasis
  let V := v.spanIndices {i | (i : ℕ) < k}
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  have htr : LinearMap.toContinuousLinearMap (toEuclideanLin (A.truncatedSVD k)) x =
      LinearMap.toContinuousLinearMap (toEuclideanLin A) (V.starProjection x) := by
    simp [truncatedSVD_def, v, V]
  change ‖LinearMap.toContinuousLinearMap (toEuclideanLin (A.truncatedSVD k)) x‖ ≤ ‖A‖ * ‖x‖
  rw [htr]
  calc ‖LinearMap.toContinuousLinearMap (toEuclideanLin A) (V.starProjection x)‖
      ≤ ‖A‖ * ‖V.starProjection x‖ :=
          (LinearMap.toContinuousLinearMap (toEuclideanLin A)).le_opNorm _
    _ ≤ ‖A‖ * ‖x‖ :=
        mul_le_mul_of_nonneg_left (Submodule.norm_starProjection_apply_le V x) (norm_nonneg A)

/-- For `1 ≤ k`, `A.truncatedSVD k` preserves the Euclidean spectral operator norm of `A`. -/
theorem l2_opNorm_truncatedSVD_eq_opNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) {k : ℕ} (hk : 1 ≤ k) : ‖A.truncatedSVD k‖ = ‖A‖ := by
  refine le_antisymm (l2_opNorm_truncatedSVD_le A k) ?_
  by_cases hn : Nonempty n
  · let L := toEuclideanLin A
    let v := L.rightSingularBasis
    let V := v.spanIndices {i | (i : ℕ) < k}
    have hfin : 0 < Module.finrank ℝ (EuclideanSpace ℝ n) := by
      rw [finrank_euclideanSpace]; exact Fintype.card_pos
    let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := ⟨0, hfin⟩
    have hi₀ : v i₀ ∈ V := v.mem_spanIndices_of_mem (show 0 < k by omega)
    have hact : toEuclideanLin (A.truncatedSVD k) (v i₀) = L (v i₀) := by
      rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply, LinearMap.comp_apply]
      change L (V.starProjection (v i₀)) = L (v i₀)
      rw [Submodule.starProjection_eq_self_iff.mpr hi₀]
    have h1 : ‖L (v i₀)‖ ≤ ‖A.truncatedSVD k‖ * ‖v i₀‖ := by
      rw [← hact]
      exact (LinearMap.toContinuousLinearMap (toEuclideanLin (A.truncatedSVD k))).le_opNorm (v i₀)
    rw [L.norm_apply_rightSingularBasis i₀, v.norm_eq_one i₀, mul_one] at h1
    exact (l2_opNorm_eq_singularValues_zero' A).trans_le h1
  · have : IsEmpty n := not_nonempty_iff.mp hn
    have hA0 : A = 0 := by ext _ j; exact IsEmpty.elim ‹IsEmpty n› j
    rw [hA0, norm_zero]
    exact norm_nonneg _

/-- Compact orthonormal SVD factorization of `A.truncatedSVD k` when `1 ≤ k` and
`0 < (toEuclideanLin A).singularValues (k - 1)`. -/
private lemma exists_svd_truncatedSVD {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin A).singularValues (k - 1)) :
    ∃ (U : Matrix m (Fin k) ℝ) (V : Matrix n (Fin k) ℝ),
      Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧
      A.truncatedSVD k =
        U * diagonal (fun j : Fin k ↦ (toEuclideanLin A).singularValues j) * Vᵀ := by
  let L := toEuclideanLin A
  have hk_lt_n : k - 1 < Module.finrank ℝ (EuclideanSpace ℝ n) :=
    lt_of_not_ge fun hge ↦ hσ.ne' (L.singularValues_of_finrank_le hge)
  have hkn : k ≤ Module.finrank ℝ (EuclideanSpace ℝ n) := by omega
  let v := L.rightSingularBasis
  let u := L.leftSingularVector
  let V_sub := v.spanIndices {i | (i : ℕ) < k}
  let idx : Fin k → Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) := Fin.castLE hkn
  have hσ_pos : ∀ j : Fin k, 0 < L.singularValues (idx j) := fun j ↦
    lt_of_lt_of_le hσ (L.singularValues_antitone (show j.1 ≤ k - 1 by omega))
  let U : Matrix m (Fin k) ℝ := Matrix.of fun r j ↦ (u (idx j)).ofLp r
  let V : Matrix n (Fin k) ℝ := Matrix.of fun c j ↦ (v (idx j)).ofLp c
  let d : Fin k → ℝ := fun j ↦ L.singularValues j
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    rw [Matrix.one_apply]
    have hinn := L.inner_leftSingularVector (idx i) (idx j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinn
    have hdot : ((Uᵀ * U) i j : ℝ) =
        dotProduct (L.leftSingularVector (idx i)).ofLp (L.leftSingularVector (idx j)).ofLp := by
      simp [U, u, Matrix.mul_apply, dotProduct]
    rw [hdot, hinn]
    by_cases hij : i = j
    · subst hij; simp [(hσ_pos i).ne']
    · have hne : idx i ≠ idx j := fun h ↦ hij (Fin.castLE_injective hkn h)
      simp [hij, hne]
  have hVtV : Vᵀ * V = 1 := by
    ext i j
    rw [Matrix.one_apply]
    have hinn := orthonormal_iff_ite.mp v.orthonormal (idx i) (idx j)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinn
    have hdot : ((Vᵀ * V) i j : ℝ) = dotProduct (v (idx i)).ofLp (v (idx j)).ofLp := by
      simp [V, Matrix.mul_apply, dotProduct]
    rw [hdot, hinn]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : idx i ≠ idx j := fun h ↦ hij (Fin.castLE_injective hkn h)
      simp [hij, hne]
  refine ⟨U, V, hUtU, hVtV, ?_⟩
  refine toEuclideanLin.injective (v.toBasis.ext fun i ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis]
  have hVtv : ∀ j : Fin k, (Vᵀ *ᵥ (v i).ofLp) j = if idx j = i then 1 else 0 := fun j ↦ by
    have hinn := orthonormal_iff_ite.mp v.orthonormal (idx j) i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinn
    calc (Vᵀ *ᵥ (v i).ofLp) j
        = dotProduct (v (idx j)).ofLp (v i).ofLp := by simp [V, mulVec, dotProduct]
      _ = if idx j = i then 1 else 0 := hinn
  have hlhs : toEuclideanLin (A.truncatedSVD k) (v i) = L (V_sub.starProjection (v i)) := by
    rw [truncatedSVD_def, toEuclideanLin.apply_symm_apply, LinearMap.comp_apply]
    rfl
  rw [hlhs]
  by_cases hi : (i : ℕ) < k
  · let j₀ : Fin k := ⟨i.1, hi⟩
    have hj₀ : idx j₀ = i := by ext; rfl
    have hmem : v i ∈ V_sub := v.mem_spanIndices_of_mem hi
    rw [Submodule.starProjection_eq_self_iff.mpr hmem, L.apply_rightSingularBasis i]
    apply WithLp.ofLp_injective 2
    have hVtv' : Vᵀ *ᵥ (v i).ofLp = Pi.single j₀ 1 := by
      ext j; rw [hVtv j, Pi.single_apply]
      by_cases h : j = j₀
      · subst h; simp [hj₀]
      · have hne : idx j ≠ i := fun heq ↦ h (Fin.castLE_injective hkn (heq.trans hj₀.symm))
        simp [h, hne]
    have hdiag_s : diagonal d *ᵥ Pi.single j₀ 1 = Pi.single j₀ (d j₀) := by
      ext j
      simp only [mulVec_diagonal, Pi.single_apply]
      by_cases h : j = j₀ <;> simp [h]
    have hU_s : U *ᵥ Pi.single j₀ (d j₀) = d j₀ • (u (idx j₀)).ofLp := by
      ext r
      simp [U, mulVec, dotProduct, Pi.single_apply, mul_comm]
    change L.singularValues i • (L.leftSingularVector i).ofLp =
      (U * diagonal d * Vᵀ) *ᵥ (v i).ofLp
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hVtv', hdiag_s, hU_s]
    simp only [u, hj₀, d, j₀]
  · have horth : v i ∈ V_subᗮ := v.orthogonal_spanIndices _ ▸ v.mem_spanIndices_of_mem hi
    rw [(Submodule.starProjection_apply_eq_zero_iff V_sub).mpr horth, map_zero]
    have hVtv0 : Vᵀ *ᵥ (v i).ofLp = 0 := by
      ext j; rw [hVtv j]
      have hne : idx j ≠ i := fun heq ↦ hi (heq ▸ j.isLt)
      simp [hne]
    apply WithLp.ofLp_injective 2
    change (0 : m → ℝ) = (U * diagonal d * Vᵀ) *ᵥ (v i).ofLp
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hVtv0, mulVec_zero, mulVec_zero]

/-- When `1 ≤ k` and `0 < (toEuclideanLin A).singularValues (k - 1)`, the Euclidean operator norm
of `(A.truncatedSVD k).pinv` equals `((toEuclideanLin A).singularValues (k - 1))⁻¹`. -/
theorem l2_opNorm_pinv_truncatedSVD {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin A).singularValues (k - 1)) :
    ‖(A.truncatedSVD k).pinv‖ = ((toEuclideanLin A).singularValues (k - 1))⁻¹ := by
  obtain ⟨U, V, hUtU, hVtV, hfac⟩ := exists_svd_truncatedSVD hk hσ
  let d : Fin k → ℝ := fun j ↦ (toEuclideanLin A).singularValues j
  have hd_pos : ∀ j : Fin k, 0 < d j := fun j ↦
    lt_of_lt_of_le hσ ((toEuclideanLin A).singularValues_antitone (show j.1 ≤ k - 1 by omega))
  have hU_inj : Function.Injective U.mulVec := by
    rw [← isUnit_conjTranspose_mul_self_iff_mulVec_injective, conjTranspose_eq_transpose_of_trivial,
      hUtU]
    exact isUnit_one
  have hVt_inj : Function.Injective Vᵀ.vecMul := by
    rw [← isUnit_self_mul_conjTranspose_iff_vecMul_injective, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, hVtV]
    exact isUnit_one
  have hU_pinv : U.pinv = Uᵀ := by
    rw [pinv_eq_of_mulVec_injective hU_inj, conjTranspose_eq_transpose_of_trivial, hUtU, inv_one,
      Matrix.one_mul]
  have hVt_pinv : Vᵀ.pinv = V := by
    rw [pinv_eq_of_vecMul_injective hVt_inj, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose, hVtV, inv_one, Matrix.mul_one]
  have hd_unit : IsUnit (diagonal d) :=
    isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun j ↦ (hd_pos j).ne'.isUnit)
  have hpinv_eq : (A.truncatedSVD k).pinv = V * diagonal (fun j ↦ (d j)⁻¹) * Uᵀ := by
    rw [hfac, pinv_mul_mul_of_full_rank hU_inj hd_unit hVt_inj, hVt_pinv, hU_pinv,
      inv_diagonal_eq_diagonal_inv fun j ↦ (hd_pos j).ne']
  rw [hpinv_eq]
  let j_last : Fin k := ⟨k - 1, by omega⟩
  have hd_inv_le : ‖diagonal (fun j : Fin k ↦ (d j)⁻¹)‖ ≤ (d j_last)⁻¹ := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (hd_pos j_last).le)).mpr fun j ↦ ?_
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos j).le)]
    exact inv_anti₀ (hd_pos j_last)
      ((toEuclideanLin A).singularValues_antitone (show j.1 ≤ k - 1 by omega))
  refine le_antisymm ?_ ?_
  · calc ‖V * diagonal (fun j ↦ (d j)⁻¹) * Uᵀ‖
        ≤ ‖V * diagonal (fun j ↦ (d j)⁻¹)‖ * ‖Uᵀ‖ := l2_opNorm_mul _ _
      _ ≤ ‖V‖ * ‖diagonal (fun j ↦ (d j)⁻¹)‖ * ‖Uᵀ‖ :=
          mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ 1 * (d j_last)⁻¹ * 1 := by
          have hV1 : ‖V‖ ≤ 1 := l2_opNorm_le_one_of_transpose_mul_self_eq_one hVtV
          have hU1 : ‖Uᵀ‖ ≤ 1 := by
            have h := l2_opNorm_le_one_of_transpose_mul_self_eq_one hUtU
            rwa [show ‖Uᵀ‖ = ‖U‖ by
              simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose U]
          exact mul_le_mul (mul_le_mul hV1 hd_inv_le (norm_nonneg _) zero_le_one) hU1
            (norm_nonneg _) (mul_nonneg zero_le_one (inv_nonneg.mpr (hd_pos j_last).le))
      _ = ((toEuclideanLin A).singularValues (k - 1))⁻¹ := by simp [d, j_last]
  · let e_last : EuclideanSpace ℝ (Fin k) := EuclideanSpace.single j_last 1
    let y : EuclideanSpace ℝ m := toEuclideanLin U e_last
    have hy_norm : ‖y‖ = 1 := by
      rw [norm_toEuclideanLin_isometry hUtU]
      simp [e_last, PiLp.norm_single]
    have hUty : toEuclideanLin Uᵀ y = e_last := by
      change (toEuclideanLin Uᵀ ∘ₗ toEuclideanLin U) e_last = e_last
      rw [toEuclideanLin, ← toLpLin_mul_same, hUtU, toLpLin_one, LinearMap.id_apply]
    have hact : toEuclideanLin (V * diagonal (fun j ↦ (d j)⁻¹) * Uᵀ) y =
        (d j_last)⁻¹ • toEuclideanLin V e_last := by
      have hmul : toEuclideanLin (V * diagonal (fun j ↦ (d j)⁻¹) * Uᵀ) y =
          toEuclideanLin V (toEuclideanLin (diagonal (fun j ↦ (d j)⁻¹)) (toEuclideanLin Uᵀ y)) := by
        simp [toEuclideanLin, toLpLin_mul_same]
      rw [hmul, hUty]
      have hdiag : toEuclideanLin (diagonal (fun j ↦ (d j)⁻¹)) e_last = (d j_last)⁻¹ • e_last := by
        apply WithLp.ofLp_injective 2
        ext j
        by_cases h : j = j_last <;> simp [e_last, toEuclideanLin, toLpLin_apply, h]
      rw [hdiag, map_smul]
    have hnorm_act : ‖toEuclideanLin (V * diagonal (fun j ↦ (d j)⁻¹) * Uᵀ) y‖ = (d j_last)⁻¹ := by
      rw [hact, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hd_pos j_last).le),
        norm_toEuclideanLin_isometry hVtV]
      simp [e_last, PiLp.norm_single]
    have hle := (LinearMap.toContinuousLinearMap
      (toEuclideanLin (V * diagonal (fun j ↦ (d j)⁻¹) * Uᵀ))).le_opNorm y
    rw [hy_norm, mul_one] at hle
    exact (show ((toEuclideanLin A).singularValues (k - 1))⁻¹ = (d j_last)⁻¹ from rfl).trans_le
      (hnorm_act ▸ hle)

/-- When `1 ≤ k` and `0 < (toEuclideanLin A).singularValues (k - 1)`, the Moore–Penrose condition
number of `A.truncatedSVD k` equals `‖A‖ / (toEuclideanLin A).singularValues (k - 1)`. -/
theorem l2PinvCondNumber_truncatedSVD {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin A).singularValues (k - 1)) :
    l2PinvCondNumber (A.truncatedSVD k) = ‖A‖ / (toEuclideanLin A).singularValues (k - 1) := by
  rw [l2PinvCondNumber_def, l2_opNorm_pinv_truncatedSVD hk hσ,
    l2_opNorm_truncatedSVD_eq_opNorm A hk, inv_mul_eq_div]

/-- When `1 ≤ k` and `0 < (toEuclideanLin A).singularValues (k - 1)`,
`1 ≤ l2PinvCondNumber (A.truncatedSVD k)`. -/
theorem one_le_l2PinvCondNumber_truncatedSVD {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m n ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hσ : 0 < (toEuclideanLin A).singularValues (k - 1)) :
    1 ≤ l2PinvCondNumber (A.truncatedSVD k) := by
  rw [l2PinvCondNumber_truncatedSVD hk hσ, one_le_div hσ, l2_opNorm_eq_singularValues_zero']
  exact (toEuclideanLin A).singularValues_antitone (Nat.zero_le _)

/-- Sorted-eigenvalue (`eigenvalues₀`) formula for `l2PinvCondNumber (A.truncatedSVD k)` when `A`
is symmetric positive semidefinite and `0 < hA.isHermitian.eigenvalues₀ ⟨k - 1, hk_lt⟩`. -/
theorem l2PinvCondNumber_truncatedSVD_eq_eigenvalues₀ {n : Type*} [Fintype n]
    [DecidableEq n] {A : Matrix n n ℝ} (hA : A.PosSemidef) {k : ℕ} (hk : 1 ≤ k)
    (hk_lt : k - 1 < Fintype.card n)
    (hlam : 0 < hA.isHermitian.eigenvalues₀ ⟨k - 1, hk_lt⟩) :
    l2PinvCondNumber (A.truncatedSVD k) =
      hA.isHermitian.eigenvalues₀ ⟨0, Nat.zero_lt_of_lt hk_lt⟩ /
        hA.isHermitian.eigenvalues₀ ⟨k - 1, hk_lt⟩ := by
  have : Nonempty n := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hk_lt)
  have hσ : (toEuclideanLin A).singularValues (k - 1) =
      hA.isHermitian.eigenvalues₀ ⟨k - 1, hk_lt⟩ :=
    singularValues_eq_eigenvalues₀ hA (k - 1) hk_lt
  rw [l2PinvCondNumber_truncatedSVD hk (hσ ▸ hlam), hσ, hA.l2_opNorm_eq_eigenvalues₀_zero]

/-- If `1 ≤ Fintype.card K` and `0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)`, then
`M : Matrix K n ℝ` has full row rank and `(M * Mᵀ).PosDef`. -/
theorem posDef_self_mul_transpose_of_pos_singularValues {K n : Type*} [Fintype K]
    [Fintype n] [DecidableEq n] {M : Matrix K n ℝ} (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)) :
    (M * Mᵀ).PosDef := by
  classical
  have hrank_gt : ¬ M.rank ≤ Fintype.card K - 1 := by
    rw [rank_eq_finrank_range_toEuclideanLin,
      ← LinearMap.singularValues_eq_zero_iff_le_finrank_range]
    exact hσ.ne'
  have hrank : M.rank = Fintype.card K :=
    le_antisymm M.rank_le_card_height (by omega)
  have hvec : Function.Injective M.vecMul :=
    (isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mp
      ((isUnit_self_mul_conjTranspose_iff_rank_eq_card M).mpr hrank)
  have hmul : Function.Injective Mᵀ.mulVec := by
    intro x y hxy
    exact hvec (by simpa only [mulVec_transpose] using hxy)
  simpa only [conjTranspose_eq_transpose_of_trivial, transpose_transpose] using
    PosDef.conjTranspose_mul_self Mᵀ hmul

/-- Full-row-rank pseudoinverse formula `M.pinv = Mᵀ * (M * Mᵀ)⁻¹` from positivity of the
`(Fintype.card K - 1)`-th singular value of `M : Matrix K n ℝ`. -/
theorem pinv_eq_transpose_mul_inv_of_pos_singularValues {K n : Type*} [Fintype K] [DecidableEq K]
    [Fintype n] [DecidableEq n] {M : Matrix K n ℝ} (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)) :
    M.pinv = Mᵀ * (M * Mᵀ)⁻¹ := by
  have hpd := posDef_self_mul_transpose_of_pos_singularValues hk hσ
  have hvec : Function.Injective M.vecMul := by
    rw [← isUnit_self_mul_conjTranspose_iff_vecMul_injective, conjTranspose_eq_transpose_of_trivial]
    exact hpd.isUnit
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_eq_of_vecMul_injective hvec

/-- Full-row-rank pseudoinverse norm formula: for `M : Matrix K n ℝ` with `1 ≤ Fintype.card K` and
`0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)`,
`‖M.pinv‖ = ((toEuclideanLin M).singularValues (Fintype.card K - 1))⁻¹`. -/
theorem l2_opNorm_pinv_of_pos_singularValues {K n : Type*} [Fintype K] [DecidableEq K]
    [Fintype n] [DecidableEq n] {M : Matrix K n ℝ} (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)) :
    ‖M.pinv‖ = ((toEuclideanLin M).singularValues (Fintype.card K - 1))⁻¹ := by
  conv_lhs => rw [← truncatedSVD_eq_self_of_rank_le M.rank_le_card_height]
  exact l2_opNorm_pinv_truncatedSVD hk hσ

/-- Full-row-rank inverse Gram norm formula: for `M : Matrix K n ℝ` with `1 ≤ Fintype.card K` and
`0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)`,
`‖(M * Mᵀ)⁻¹‖ = ((toEuclideanLin M).singularValues (Fintype.card K - 1))⁻¹ ^ 2`. -/
theorem l2_opNorm_inv_self_mul_transpose_of_pos_singularValues {K n : Type*} [Fintype K]
    [DecidableEq K] [Fintype n] [DecidableEq n] {M : Matrix K n ℝ} (hk : 1 ≤ Fintype.card K)
    (hσ : 0 < (toEuclideanLin M).singularValues (Fintype.card K - 1)) :
    ‖(M * Mᵀ)⁻¹‖ = ((toEuclideanLin M).singularValues (Fintype.card K - 1))⁻¹ ^ 2 := by
  have hpd := posDef_self_mul_transpose_of_pos_singularValues hk hσ
  have hdet : IsUnit (M * Mᵀ).det := (isUnit_iff_isUnit_det _).mp hpd.isUnit
  have hsymm : ((M * Mᵀ)⁻¹)ᵀ = (M * Mᵀ)⁻¹ := by
    rw [transpose_nonsing_inv, hpd.isHermitian.isSymm.eq]
  have hgram : M.pinvᴴ * M.pinv = (M * Mᵀ)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial,
      pinv_eq_transpose_mul_inv_of_pos_singularValues hk hσ, transpose_mul, transpose_transpose,
      hsymm, Matrix.mul_assoc, ← Matrix.mul_assoc M Mᵀ (M * Mᵀ)⁻¹, mul_nonsing_inv _ hdet,
      Matrix.mul_one]
  rw [← hgram, l2_opNorm_conjTranspose_mul_self, ← sq, l2_opNorm_pinv_of_pos_singularValues hk hσ]

end TruncatedSVDAndFullRowRank

/-! ### 2. Gaussian Spectral Norm and Smallest Singular Value Tail Bounds -/

section GaussianTailBounds

/-- Continuity of `G ↦ (toEuclideanLin G).singularValues j` on `Matrix (Fin m) (Fin k) ℝ`. -/
theorem continuous_singularValues (m k j : ℕ) :
    Continuous fun G : Matrix (Fin m) (Fin k) ℝ ↦ (toEuclideanLin G).singularValues j := by
  let φ : Matrix (Fin m) (Fin k) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin m)) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ
  rw [continuous_iff_continuousAt]
  intro G₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hφ.continuousAt (x := G₀)) ε hε
  refine ⟨δ, hδ, fun G hG ↦ ?_⟩
  rw [Real.dist_eq]
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin G) (toEuclideanLin G₀) j
  have hnorm : ‖LinearMap.toContinuousLinearMap (toEuclideanLin G - toEuclideanLin G₀)‖ =
      dist (φ G) (φ G₀) := by
    rw [dist_eq_norm, ← map_sub, ← map_sub]
    rfl
  exact hweyl.trans_lt (hnorm ▸ hball hG)

/-- Borel measurability of `G ↦ (toEuclideanLin G).singularValues j`. -/
theorem measurable_singularValues (m k j : ℕ) :
    Measurable fun G : Matrix (Fin m) (Fin k) ℝ ↦ (toEuclideanLin G).singularValues j :=
  (continuous_singularValues m k j).measurable

/-- **Davidson–Szarek Gaussian spectral norm strict upper-tail bound**: for all `n k : ℕ` and
`0 ≤ t`, `P(‖G‖₂ > √n + √k + t) ≤ exp (-t² / 2)` under `stdGaussianMatrix n k`. -/
theorem measureReal_l2_opNorm_gt_stdGaussianMatrix_le (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | Real.sqrt n + Real.sqrt k + t < ‖G‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hempty : {G : Matrix (Fin 0) (Fin k) ℝ |
        Real.sqrt (0 : ℕ) + Real.sqrt k + t < ‖G‖} = ∅ := by
      ext G
      have hG0 : G = 0 := by ext i _; exact Fin.elim0 i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hG0, norm_zero]
      positivity
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hempty : {G : Matrix (Fin n) (Fin 0) ℝ |
        Real.sqrt n + Real.sqrt (0 : ℕ) + t < ‖G‖} = ∅ := by
      ext G
      have hG0 : G = 0 := by ext _ j; exact Fin.elim0 j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hG0, norm_zero]
      positivity
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk_pos⟩⟩
  let T : Matrix (Fin n) (Fin n) ℝ := 1
  let S : Matrix (Fin k) (Fin k) ℝ := 1
  have hT_norm : ‖T.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    change ‖T‖ = 1
    rw [show T = diagonal (fun _ : Fin n ↦ (1 : ℝ)) from diagonal_one.symm, l2_opNorm_diagonal]
    simp
  have hS_norm : ‖S.toEuclideanLin.toContinuousLinearMap‖ = 1 := by
    change ‖S‖ = 1
    rw [show S = diagonal (fun _ : Fin k ↦ (1 : ℝ)) from diagonal_one.symm, l2_opNorm_diagonal]
    simp
  have hT_tr : (Tᵀ * T).trace = (n : ℝ) := by simp [T]
  have hS_tr : (Sᵀ * S).trace = (k : ℝ) := by simp [S]
  have hraw := TauCeti.Probability.measureReal_opNorm_mul_mul_stdGaussianMatrix_gt_le T S ht
  have hset : {G : Matrix (Fin n) (Fin k) ℝ | Real.sqrt n + Real.sqrt k + t < ‖G‖} =
      {G | ‖T.toEuclideanLin.toContinuousLinearMap‖ * Real.sqrt (Sᵀ * S).trace +
          Real.sqrt (Tᵀ * T).trace * ‖S.toEuclideanLin.toContinuousLinearMap‖ +
          t * ‖T.toEuclideanLin.toContinuousLinearMap‖ *
            ‖S.toEuclideanLin.toContinuousLinearMap‖ <
        ‖(T * G * S).toEuclideanLin.toContinuousLinearMap‖} := by
    ext G
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, hT_norm, hS_norm, hT_tr, hS_tr]
    have hmul : T * G * S = G := by simp [T, S]
    rw [hmul]
    change Real.sqrt n + Real.sqrt k + t < ‖G‖ ↔ _ < ‖G‖
    constructor <;> intro h <;> linarith
  rwa [← hset] at hraw

/-- **Davidson–Szarek Gaussian spectral norm upper-tail bound**: for all `n k : ℕ` and `0 ≤ t`,
`P(‖G‖₂ ≥ √n + √k + t) ≤ exp (-t² / 2)` under `stdGaussianMatrix n k`. -/
theorem measureReal_l2_opNorm_ge_stdGaussianMatrix_le (n k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {G | Real.sqrt n + Real.sqrt k + t ≤ ‖G‖} ≤
      Real.exp (-t ^ 2 / 2) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · let u : ℕ → ℝ := fun m ↦ (1 - ((m : ℝ) + 2)⁻¹) * t
    have hbound : ∀ m : ℕ,
        (TauCeti.Probability.stdGaussianMatrix n k).real
            {G | Real.sqrt n + Real.sqrt k + t ≤ ‖G‖} ≤
          Real.exp (-(u m) ^ 2 / 2) := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hinv_lt : ((m : ℝ) + 2)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
      have hu_nn : 0 ≤ u m := mul_nonneg (sub_nonneg.mpr hinv_lt.le) ht_pos.le
      have hu_lt : u m < t := by
        calc u m = t - ((m : ℝ) + 2)⁻¹ * t := by simp only [u]; ring
          _ < t := sub_lt_self t (mul_pos (inv_pos.mpr hm_pos) ht_pos)
      have hsub : {G : Matrix (Fin n) (Fin k) ℝ | Real.sqrt n + Real.sqrt k + t ≤ ‖G‖} ⊆
          {G | Real.sqrt n + Real.sqrt k + u m < ‖G‖} := fun G hG ↦ by
        simp only [Set.mem_ofPred_eq] at hG ⊢
        linarith
      exact (measureReal_mono hsub).trans (measureReal_l2_opNorm_gt_stdGaussianMatrix_le n k hu_nn)
    have hu_tend : Tendsto u atTop (𝓝 t) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).mul_const t
      rwa [sub_zero, one_mul] at h1
    have hexp_cont : Continuous (fun x : ℝ ↦ Real.exp (-x ^ 2 / 2)) := by fun_prop
    exact ge_of_tendsto' ((hexp_cont.tendsto t).comp hu_tend) hbound

private lemma l2_opNorm_pinv_eq_inv_sqrt_wishartMinEigenvalue {k r : ℕ} (hk : 1 ≤ k)
    {G : Matrix (Fin k) (Fin r) ℝ} (hG : (G * Gᵀ).PosDef) :
    ‖G.pinv‖ =
      (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G)))⁻¹ := by
  let S : Matrix (Fin k) (Fin k) ℝ := CFC.sqrt (G * Gᵀ)⁻¹
  have hG_coe : (TauCeti.Probability.gramSym G : Matrix (Fin k) (Fin k) ℝ).PosDef :=
    (TauCeti.Probability.coe_gramSym G).symm ▸ hG
  have hS_norm : ‖S‖ =
      (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G)))⁻¹ := by
    have h := TauCeti.Probability.l2_opNorm_cfcSqrt_inv_eq hk hG_coe
    rwa [TauCeti.Probability.coe_gramSym] at h
  have hS_symm : Sᴴ = S :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (G * Gᵀ)⁻¹)).isHermitian.eq
  have hSS : Sᴴ * S = (G * Gᵀ)⁻¹ := by
    rw [hS_symm, CFC.sqrt_mul_sqrt_self _ hG.inv.posSemidef.nonneg]
  have hgram : G.pinvᴴ * G.pinv = (G * Gᵀ)⁻¹ := by
    rw [conjTranspose_eq_transpose_of_trivial]
    exact (TauCeti.Probability.pinv_eq_of_posDef_mul_transpose hG).2.2.2
  have hsq : ‖G.pinv‖ ^ 2 = ‖S‖ ^ 2 := by
    rw [sq, ← l2_opNorm_conjTranspose_mul_self G.pinv, hgram, ← hSS,
      l2_opNorm_conjTranspose_mul_self S, ← sq]
  exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq).trans hS_norm

private lemma wishartMinEigenvalue_gramSym_eq_sq_singularValues {k r : ℕ} (hk : 1 ≤ k)
    {G : Matrix (Fin k) (Fin r) ℝ} (hG : (G * Gᵀ).PosDef) :
    TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) =
      (toEuclideanLin G).singularValues (k - 1) ^ 2 := by
  have hrank : G.rank = Fintype.card (Fin k) := by
    rw [← isUnit_self_mul_conjTranspose_iff_rank_eq_card, conjTranspose_eq_transpose_of_trivial]
    exact hG.isUnit
  have hσ_ne : (toEuclideanLin G).singularValues (k - 1) ≠ 0 := by
    rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, hrank, Fintype.card_fin]
    omega
  have hσ_pos : 0 < (toEuclideanLin G).singularValues (k - 1) :=
    lt_of_le_of_ne ((toEuclideanLin G).singularValues_nonneg _) hσ_ne.symm
  have h1 : ((toEuclideanLin G).singularValues (k - 1))⁻¹ =
      (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G)))⁻¹ := by
    have hk_card : 1 ≤ Fintype.card (Fin k) := by rw [Fintype.card_fin]; exact hk
    have hσ_card : 0 < (toEuclideanLin G).singularValues (Fintype.card (Fin k) - 1) := by
      rwa [Fintype.card_fin]
    simpa only [Fintype.card_fin] using
      (l2_opNorm_pinv_of_pos_singularValues hk_card hσ_card).symm.trans
        (l2_opNorm_pinv_eq_inv_sqrt_wishartMinEigenvalue hk hG)
  have hsq_eq : Real.sqrt
      (TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G)) =
      (toEuclideanLin G).singularValues (k - 1) :=
    inv_injective h1.symm
  have hw_nn : 0 ≤ TauCeti.Probability.wishartMinEigenvalue (TauCeti.Probability.gramSym G) := by
    by_contra hneg
    rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le] at hsq_eq
    linarith
  rw [← hsq_eq, Real.sq_sqrt hw_nn]

/-- **Szarek smallest singular value lower-tail bound for square Gaussian matrices** with explicit
universal constant `c₁ = Real.exp 1`: for `1 ≤ k` and `0 ≤ α`,
`P(σ_{k-1}(G) < α / √k) ≤ exp 1 * α` under `stdGaussianMatrix k k`. -/
theorem measureReal_singularValues_pred_lt_stdGaussianMatrix_le {k : ℕ} (hk : 1 ≤ k)
    {α : ℝ} (hα : 0 ≤ α) :
    (TauCeti.Probability.stdGaussianMatrix k k).real
        {G | (toEuclideanLin G).singularValues (k - 1) < α / Real.sqrt k} ≤
      Real.exp 1 * α := by
  rcases hα.eq_or_lt with rfl | hα_pos
  · have hempty : {G : Matrix (Fin k) (Fin k) ℝ |
        (toEuclideanLin G).singularValues (k - 1) < 0 / Real.sqrt k} = ∅ := by
      ext G
      simp only [zero_div, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (toEuclideanLin G).singularValues_nonneg _
    rw [hempty, measureReal_empty, mul_zero]
  · have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    let q : ℝ := α / Real.sqrt k
    have hq_pos : 0 < q := div_pos hα_pos (Real.sqrt_pos.mpr hk_pos)
    let μ := TauCeti.Probability.stdGaussianMatrix k k
    let E_W : Set (selfAdjoint.submodule ℝ (Matrix (Fin k) (Fin k) ℝ)) :=
      {W | (W : Matrix (Fin k) (Fin k) ℝ).PosDef ∧
        TauCeti.Probability.wishartMinEigenvalue W < q ^ 2}
    have hEW_ms : MeasurableSet E_W :=
      (TauCeti.isOpen_posDefMatrix k).measurableSet.inter
        (measurableSet_Iio.preimage (TauCeti.Probability.measurable_wishartMinEigenvalue k))
    let P : Set (Matrix (Fin k) (Fin k) ℝ) := {G | (G * Gᵀ).PosDef}
    have hP_null : μ Pᶜ = 0 :=
      mem_ae_iff.mp (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix (le_rfl : k ≤ k))
    have hsub : {G : Matrix (Fin k) (Fin k) ℝ |
          (toEuclideanLin G).singularValues (k - 1) < q} ⊆
        TauCeti.Probability.gramSym ⁻¹' E_W ∪ Pᶜ := fun G hG ↦ by
      by_cases hpd : (G * Gᵀ).PosDef
      · refine Or.inl ⟨(TauCeti.Probability.coe_gramSym G).symm ▸ hpd, ?_⟩
        rw [wishartMinEigenvalue_gramSym_eq_sq_singularValues hk hpd]
        exact pow_lt_pow_left₀ hG ((toEuclideanLin G).singularValues_nonneg _) two_ne_zero
      · exact Or.inr hpd
    have hmeas_le : μ {G | (toEuclideanLin G).singularValues (k - 1) < q} ≤
        μ (TauCeti.Probability.gramSym ⁻¹' E_W) := by
      calc μ {G | (toEuclideanLin G).singularValues (k - 1) < q}
          ≤ μ (TauCeti.Probability.gramSym ⁻¹' E_W ∪ Pᶜ) := measure_mono hsub
        _ ≤ μ (TauCeti.Probability.gramSym ⁻¹' E_W) + μ Pᶜ := measure_union_le _ _
        _ = μ (TauCeti.Probability.gramSym ⁻¹' E_W) := by rw [hP_null, add_zero]
    have hreal_le : μ.real {G | (toEuclideanLin G).singularValues (k - 1) < q} ≤
        (μ.map (TauCeti.Probability.gramSym (k := k) (n := k))).real E_W := by
      rw [Measure.real, Measure.real,
        Measure.map_apply (TauCeti.Probability.measurable_gramSym k k) hEW_ms]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hmeas_le
    rw [TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure
      (le_rfl : k ≤ k), show (k : ℝ) = (k : ℝ) + (0 : ℕ) by simp] at hreal_le
    refine hreal_le.trans
      ((TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
        (p := 0) hk (sq_pos_of_pos hq_pos)).trans_eq ?_)
    rw [Real.sqrt_sq hq_pos.le]
    simp only [q, Nat.cast_zero, add_zero, zero_add, div_one, pow_one]
    field_simp [(Real.sqrt_pos.mpr hk_pos).ne']

end GaussianTailBounds

/-! ### 3. Non-Vacuity Witness -/

section Witnesses

/-- **Rank-deficient condition-number separation witness**: on `A = diagonal ![4, 0]`,
`A.l2CondNumber = 0` whereas `l2PinvCondNumber A = 1`, showing why `l2PinvCondNumber`
captures the nonzero singular range of rank-`k` approximations `A.truncatedSVD k`. -/
theorem exists_l2PinvCondNumber_vs_l2CondNumber_fin_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, A.PosSemidef ∧ A ≠ 0 ∧ A.det = 0 ∧
      A.l2CondNumber = 0 ∧ l2PinvCondNumber A = 1 ∧
      (diagonal ![(4 : ℝ), 1]).truncatedSVD 1 = A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 0]
  let B : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
  have hA_psd : A.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA_ne : A ≠ 0 := fun h ↦ by simpa [A] using congr_fun₂ h 0 0
  have hA_det : A.det = 0 := by simp [A, det_diagonal]
  have hA_cond : A.l2CondNumber = 0 := l2CondNumber_eq_zero_of_det_eq_zero hA_det
  have hB_sv : ∀ i : Fin 2,
      (toEuclideanLin B).singularValues i = (![(4 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary B _
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢) 1 1 (by simp [B]) i
  have hB_sv0 : (toEuclideanLin B).singularValues 0 = 4 := by simpa using hB_sv ⟨0, by decide⟩
  have hB_sv1 : (toEuclideanLin B).singularValues 1 = 1 := by simpa using hB_sv ⟨1, by decide⟩
  have htrunc : B.truncatedSVD 1 = A := by
    have htol : B.truncSvdTol 2 = B.truncatedSVD 1 :=
      B.truncSvdTol_eq_truncatedSVD
        (fun i hi ↦ by
          have hi0 : i = 0 := by omega
          subst hi0; rw [hB_sv0]; norm_num)
        (by rw [hB_sv1]; norm_num)
    rw [← htol]
    have hdiag := truncSvdTol_diagonal_ofReal (𝕜 := ℝ) (d := ![(4 : ℝ), 1])
      (fun i ↦ by fin_cases i <;> norm_num) 2
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdiag
    change (diagonal ![(4 : ℝ), 1]).truncSvdTol 2 = A
    rw [hdiag]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hA_pcond : l2PinvCondNumber A = 1 := by
    rw [← htrunc, l2PinvCondNumber_truncatedSVD (by decide) (by rw [hB_sv0]; norm_num),
      l2_opNorm_eq_singularValues_zero' B, hB_sv0]
    norm_num
  exact ⟨A, hA_psd, hA_ne, hA_det, hA_cond, hA_pcond, htrunc⟩

end Witnesses

end Papers.arxiv_2205_13355
