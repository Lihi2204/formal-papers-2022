/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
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

public import Papers.arxiv_2208_12583.ProlateSingularVectors

import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Reduced and Full P-DPSS SVD and FFT Evaluation

Formalization of the constructive P-DPSS singular value decomposition, FFT evaluation, Parseval
energy, and full SVD completion from Simon Dirckx, Daan Huybrechs, and Robbe Ongenae,
*On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), inside `namespace Papers.arxiv_2208_12583`:

1. **Section 2.6**: FFT-based matrix-vector evaluation
   `prolateFFTCandidateLeft` (`R_p *ᵥ (F_N *ᵥ (E_q *ᵥ v))`) and normalized left singular vectors
   `prolateFFTSingularVec`, proving `A v_k = σ_k u_k`, recovery of `J(q, p)` and `S(q, p)`
   eigenvectors, and the alternative one-sided SVD construction using only `J(p, q)`.
2. **Section 1.2, Section 1.1, and full SVD completion
   (`fouriersub.tex:275–277`)**: constructive
   reduced P-DPSS SVD (`Uᴴ * U = 1`, `Vᴴ * V = 1`, `A = U * diagonal σ * Vᴴ`), shifted submatrix
   reduced SVD, rectangular diagonal carrier `rectSigmaMatrix`, Parseval energy
   `∑ k : Fin q, σ_k^2 = p * q`, and full unitary P-DPSS SVD
   (`U : unitaryGroup (Fin p) ℂ`, `V : unitaryGroup (Fin q) ℂ`,
   `A = U * rectSigmaMatrix p q σ * Vᴴ`) extending both `J(p, q)` and `J(q, p)` eigenbases.

## Main declarations

- `fourierWindow_mulVec_eq_rowRestrict_dft_zeroPad`, `prolateFFTCandidateLeft`,
  `prolateFFTSingularVec`, `prolateFFTSingularVec_spec`,
  `prolateFFTSingularVec_recover_prolateTridiag_eigenvector`,
  `exists_fft_prolateSingularVec_basis`.
- `rectSigmaMatrix`, `sum_sq_singularValues_fourierWindow`,
  `exists_reduced_prolate_svd`, `exists_reduced_shiftedFourierWindow_svd`,
  `exists_full_prolate_svd`, `exists_full_shiftedFourierWindow_svd`.

## Source correspondence

- `fouriersub.tex`:
  - Sec. 1.2 (`\label{eq:svd}`, `fouriersub.tex:89–95`) & Sec. 1.1 (`fouriersub.tex:80–87`):
    `rectSigmaMatrix`, `exists_reduced_prolate_svd`,
    `exists_reduced_shiftedFourierWindow_svd`, `exists_full_prolate_svd`,
    `exists_full_shiftedFourierWindow_svd`.
  - Sec. 2.6 (`\label{ss:fft}`, `fouriersub.tex:240–260`) &
    full SVD extension (`fouriersub.tex:275–277`):
    `prolateFFTCandidateLeft`, `prolateFFTSingularVec`,
    `prolateFFTSingularVec_spec`,
    `prolateFFTSingularVec_recover_prolateTridiag_eigenvector`,
    `exists_fft_prolateSingularVec_basis`, `exists_full_prolate_svd`.

## Formalization Notes

None in the present sections; Errata 1–3 from Sections 2.2 and 2.5 are formalized and disproved in
`PeriodicProlate` and `ProlateSingularVectors`.
-/

@[expose] public section

open scoped ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### Private Inner-Product & Orthonormal-Basis Helpers -/

section Helpers

private lemma inner_toLp_C_eq_dot {n : ℕ} (x y : Fin n → ℂ) :
    inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n)) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, Pi.star_apply, RCLike.star_def, mul_comm]

private lemma inner_toLp_R_eq_dot {n : ℕ} (x y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma ofReal_comp_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v) = Complex.ofReal ∘ (M *ᵥ v) := by
  ext i
  simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma ofReal_comp_mulVec_eq_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {l : ℝ}
    {v : Fin n → ℝ} (hv : M *ᵥ v = l • v) :
    (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v) = (l : ℂ) • (Complex.ofReal ∘ v) := by
  rw [ofReal_comp_mulVec, hv]
  ext i
  simp

private lemma star_fourierDiagShift_dot {N n : ℕ} (α : ℝ) (x y : Fin n → ℂ) :
    star (fourierDiagShift N n α *ᵥ x) ⬝ᵥ (fourierDiagShift N n α *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, fourierDiagShift_conjTranspose,
    fourierDiagShift_neg_mul, one_mulVec]

private lemma fourierDiagShift_npow (N n m : ℕ) :
    fourierDiagShift N n 1 ^ m = fourierDiagShift N n (m : ℝ) := by
  rw [← zpow_natCast, fourierDiagShift_zpow, Int.cast_natCast]

private lemma norm_fourierDiagShift_mulVec {N n : ℕ} (α : ℝ) (x : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (fourierDiagShift N n α *ᵥ x) : EuclideanSpace ℂ (Fin n))‖ =
      ‖(WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_toLp_C_eq_dot, inner_toLp_C_eq_dot, star_fourierDiagShift_dot]

private lemma conjTranspose_mul_eq_one_iff_orthonormal {p m : ℕ}
    (U : Matrix (Fin p) (Fin m) ℂ) :
    Uᴴ * U = 1 ↔
      Orthonormal ℂ (fun r : Fin m ↦ (WithLp.toLp 2 (U.col r) : EuclideanSpace ℂ (Fin p))) := by
  classical
  rw [orthonormal_iff_ite]
  constructor
  · intro hU r₁ r₂
    have hentry := congrFun (congrFun hU r₁) r₂
    rw [Matrix.mul_apply, Matrix.one_apply] at hentry
    rw [inner_toLp_C_eq_dot, ← hentry]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.conjTranspose_apply, Matrix.col_apply]
  · intro hortho
    ext r₁ r₂
    have h := hortho r₁ r₂
    rw [inner_toLp_C_eq_dot] at h
    rw [Matrix.mul_apply, Matrix.one_apply, ← h]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [Matrix.conjTranspose_apply, Matrix.col_apply]

private lemma unitaryGroup_iff_conjTranspose_mul_eq_one {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) :
    U ∈ Matrix.unitaryGroup (Fin n) ℂ ↔ Uᴴ * U = 1 :=
  ⟨fun h ↦ (Matrix.mem_unitaryGroup_iff'.mp h),
   fun h ↦ (Matrix.mem_unitaryGroup_iff'.mpr h)⟩

private lemma conjTranspose_mulVec_apply_eq_inner {p m : ℕ} (M : Matrix (Fin p) (Fin m) ℂ)
    (y : Fin p → ℂ) (r : Fin m) :
    (Mᴴ *ᵥ y) r = star (M.col r) ⬝ᵥ y := by
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Matrix.col_apply]

private lemma dotProduct_eq_zero_of_symm_mulVec {n : ℕ} {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂) {x y : Fin n → ℝ}
    (hx : J *ᵥ x = μ₁ • x) (hy : J *ᵥ y = μ₂ • y) :
    star x ⬝ᵥ y = 0 := by
  have h1 : μ₁ * (star x ⬝ᵥ y) = star (J *ᵥ x) ⬝ᵥ y := by
    rw [hx, star_smul, star_trivial μ₁, smul_dotProduct, smul_eq_mul]
  have h2 : star (J *ᵥ x) ⬝ᵥ y = μ₂ * (star x ⬝ᵥ y) := by
    rw [star_mulVec, conjTranspose_eq_transpose_of_trivial, ← dotProduct_mulVec, hJ.eq, hy,
      dotProduct_smul, smul_eq_mul]
  have hsub : (μ₁ - μ₂) * (star x ⬝ᵥ y) = 0 := by rw [sub_mul, h1, h2, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma matrix_eq_of_unitary_basis {p q : ℕ}
    (V : Matrix (Fin q) (Fin q) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin q) ℂ)
    {M₁ M₂ : Matrix (Fin p) (Fin q) ℂ}
    (hcol : ∀ k : Fin q, M₁ *ᵥ V.col k = M₂ *ᵥ V.col k) : M₁ = M₂ := by
  have hVV : V * Vᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hV
  have hMV : M₁ * V = M₂ * V := Matrix.ext fun j k ↦ by
    have hk := congrFun (hcol k) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using hk
  have hfin := congrArg (· * Vᴴ) hMV
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one, Matrix.mul_one] at hfin
  exact hfin

private lemma conjTranspose_mulVec_col_single {q r : ℕ} {V : Matrix (Fin q) (Fin r) ℂ}
    (hVV : Vᴴ * V = 1) (k : Fin r) : Vᴴ *ᵥ V.col k = Pi.single k (1 : ℂ) := by
  ext s
  rw [conjTranspose_mulVec_apply_eq_inner]
  have he := congrFun (congrFun hVV s) k
  rw [Matrix.mul_apply, Matrix.one_apply] at he
  simpa [Matrix.conjTranspose_apply, Matrix.col_apply, dotProduct,
    Pi.single_apply, eq_comm] using he

private lemma mulVec_eq_zero_of_gram_mulVec_eq_zero {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℂ)
    {v : Fin q → ℂ} (hv : (Mᴴ * M) *ᵥ v = 0) : M *ᵥ v = 0 := by
  have hdot : star (M *ᵥ v) ⬝ᵥ (M *ᵥ v) = 0 := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hv, dotProduct_zero]
  have hn : ‖(WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ (Fin p))‖ ^ 2 = 0 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toLp_C_eq_dot, hdot, map_zero]
  exact congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hn))

private lemma star_fourierTwiddle_zpow_mul (N : ℕ) (z : ℤ) :
    star (fourierTwiddle N ^ z) * fourierTwiddle N ^ z = 1 := by
  rw [RCLike.star_def, Complex.conj_mul']
  simp [norm_zpow]

private lemma fourierWindow_eq_reduced_svd_of_basis {N p q : ℕ} [NeZero N] (hq : q ≤ N)
    {vtilde : Fin q → Fin q → ℝ}
    (hv_all_ortho : Orthonormal ℝ
      (fun k : Fin q ↦ (WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q))))
    (hvS_all : ∀ k : Fin q,
      periodicProlateMatrix N p q *ᵥ vtilde k =
        ((toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) • vtilde k)
    (hzero : ∀ k : Fin q, min p q ≤ k.1 →
      (toEuclideanLin (fourierWindow N p q)).singularValues k = 0)
    {U : Matrix (Fin p) (Fin (min p q)) ℂ} {V : Matrix (Fin q) (Fin (min p q)) ℂ}
    (hVV : Vᴴ * V = 1)
    (hVcol : ∀ r : Fin (min p q),
      V.col r = prolateRightSingularVec N p q (vtilde (Fin.castLE (min_le_right p q) r)))
    (hAv : ∀ r : Fin (min p q),
      fourierWindow N p q *ᵥ V.col r =
        ((toEuclideanLin (fourierWindow N p q)).singularValues r.1 : ℂ) • U.col r) :
    fourierWindow N p q =
      U * diagonal (fun r : Fin (min p q) ↦
        ((toEuclideanLin (fourierWindow N p q)).singularValues r.1 : ℂ)) * Vᴴ := by
  have hv_all_c : Orthonormal ℂ
      (fun k : Fin q ↦ (WithLp.toLp 2 (prolateRightSingularVec N p q (vtilde k)) :
        EuclideanSpace ℂ (Fin q))) :=
    orthonormal_prolateRightSingularVec N p q hv_all_ortho
  have hV_unit : Matrix.of (fun k j ↦ prolateRightSingularVec N p q (vtilde j) k) ∈
      Matrix.unitaryGroup (Fin q) ℂ := by
    rw [unitaryGroup_iff_conjTranspose_mul_eq_one, conjTranspose_mul_eq_one_iff_orthonormal]
    have hcol_eq (j : Fin q) :
        (Matrix.of fun k i ↦ prolateRightSingularVec N p q (vtilde i) k).col j =
          prolateRightSingularVec N p q (vtilde j) := by ext k; rfl
    simp_rw [hcol_eq]
    exact hv_all_c
  refine matrix_eq_of_unitary_basis _ hV_unit fun k ↦ ?_
  change fourierWindow N p q *ᵥ prolateRightSingularVec N p q (vtilde k) =
    (U * diagonal (fun r : Fin (min p q) ↦
      ((toEuclideanLin (fourierWindow N p q)).singularValues r.1 : ℂ)) * Vᴴ) *ᵥ
      prolateRightSingularVec N p q (vtilde k)
  by_cases hk : k.1 < min p q
  · let r : Fin (min p q) := ⟨k.1, hk⟩
    have hvr : prolateRightSingularVec N p q (vtilde k) = V.col r := by
      rw [hVcol r, show Fin.castLE (min_le_right p q) r = k from Fin.ext rfl]
    have hUr : U *ᵥ Pi.single r (1 : ℂ) = U.col r := Matrix.mulVec_single_one U r
    have hVhr : Vᴴ *ᵥ V.col r = Pi.single r (1 : ℂ) := conjTranspose_mulVec_col_single hVV r
    have hdiag : diagonal (fun s : Fin (min p q) ↦
        ((toEuclideanLin (fourierWindow N p q)).singularValues s.1 : ℂ)) *ᵥ Pi.single r (1 : ℂ) =
        ((toEuclideanLin (fourierWindow N p q)).singularValues r.1 : ℂ) • Pi.single r (1 : ℂ) := by
      ext s
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
      by_cases hs : s = r <;> simp [hs]
    rw [hvr, hAv r, ← mulVec_mulVec, ← mulVec_mulVec, hVhr, hdiag, mulVec_smul, hUr]
  · have hk_ge : min p q ≤ k.1 := not_lt.mp hk
    have hσ0 : (toEuclideanLin (fourierWindow N p q)).singularValues k = 0 := hzero k hk_ge
    have hAAv : ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ
        prolateRightSingularVec N p q (vtilde k) = 0 := by
      rw [conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq (hvS_all k),
        hσ0, zero_pow two_ne_zero, Complex.ofReal_zero, zero_smul]
    have hAv0 : fourierWindow N p q *ᵥ prolateRightSingularVec N p q (vtilde k) = 0 :=
      mulVec_eq_zero_of_gram_mulVec_eq_zero (fourierWindow N p q) hAAv
    have hVh0 : Vᴴ *ᵥ prolateRightSingularVec N p q (vtilde k) = 0 := by
      ext r
      rw [conjTranspose_mulVec_apply_eq_inner]
      have hne : Fin.castLE (min_le_right p q) r ≠ k := fun he ↦ hk (he ▸ r.2)
      have hiv := (orthonormal_iff_ite.mp hv_all_c) (Fin.castLE (min_le_right p q) r) k
      simp only [hne, ↓reduceIte, inner_toLp_C_eq_dot] at hiv
      rwa [hVcol r]
    rw [hAv0, ← mulVec_mulVec, hVh0, mulVec_zero]

end Helpers

/-! ### 1. Section 2.6: FFT Matvec Computation (`\label{eq:from_v_to_u}`, `A v_k = σ_k u_k`) -/

section FFTComputation

/-- Matrix-vector evaluation of `\label{eq:RFE}`: for `p ≤ N` and `q ≤ N`, multiplying
`fourierWindow N p q` by `v` equals zero-padding `v` to length `N`, applying
`discreteFourierMatrix N`, and restricting to the first `p` entries. -/
theorem fourierWindow_mulVec_eq_rowRestrict_dft_zeroPad {N p q : ℕ} (hp : p ≤ N) (hq : q ≤ N)
    (v : Fin q → ℂ) :
    fourierWindow N p q *ᵥ v =
      (rowRestrictMatrix p N).map Complex.ofReal *ᵥ
        (discreteFourierMatrix N *ᵥ ((zeroPadMatrix N q).map Complex.ofReal *ᵥ v)) := by
  rw [fourierWindow_eq_rowRestrict_mul_discreteFourier_mul_zeroPad hp hq, mulVec_mulVec,
    mulVec_mulVec]

/-- Unnormalized FFT-based left singular vector candidate `R_p *ᵥ (F_N *ᵥ (E_q *ᵥ v))` from
Section 2.6. -/
noncomputable def prolateFFTCandidateLeft (N p q : ℕ) (v : Fin q → ℂ) : Fin p → ℂ :=
  (rowRestrictMatrix p N).map Complex.ofReal *ᵥ
    (discreteFourierMatrix N *ᵥ ((zeroPadMatrix N q).map Complex.ofReal *ᵥ v))

/-- Definitional expansion of `Papers.arxiv_2208_12583.prolateFFTCandidateLeft`. -/
theorem prolateFFTCandidateLeft_def (N p q : ℕ) (v : Fin q → ℂ) :
    prolateFFTCandidateLeft N p q v =
      (rowRestrictMatrix p N).map Complex.ofReal *ᵥ
        (discreteFourierMatrix N *ᵥ ((zeroPadMatrix N q).map Complex.ofReal *ᵥ v)) :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2208_12583.prolateFFTCandidateLeft`. -/
@[simp, grind =]
theorem prolateFFTCandidateLeft_apply (N p q : ℕ) (v : Fin q → ℂ) (j : Fin p) :
    prolateFFTCandidateLeft N p q v j =
      ∑ n : Fin N, ∑ k : Fin N, ∑ m : Fin q,
        ((rowRestrictMatrix p N j n : ℝ) : ℂ) * discreteFourierMatrix N n k *
          ((zeroPadMatrix N q k m : ℝ) : ℂ) * v m := by
  rw [prolateFFTCandidateLeft_def, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [Matrix.map_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- When `p ≤ N` and `q ≤ N`, `prolateFFTCandidateLeft N p q v` equals
`fourierWindow N p q *ᵥ v`. -/
theorem prolateFFTCandidateLeft_eq_fourierWindow_mulVec {N p q : ℕ} (hp : p ≤ N) (hq : q ≤ N)
    (v : Fin q → ℂ) :
    prolateFFTCandidateLeft N p q v = fourierWindow N p q *ᵥ v :=
  (fourierWindow_mulVec_eq_rowRestrict_dft_zeroPad hp hq v).symm

/-- Normalized left singular vector obtained via `\label{eq:from_v_to_u}` by dividing
`prolateFFTCandidateLeft N p q v` by its Euclidean norm, fixing a real nonnegative singular
value. -/
noncomputable def prolateFFTSingularVec (N p q : ℕ) (v : Fin q → ℂ) : Fin p → ℂ :=
  (((‖(WithLp.toLp 2 (prolateFFTCandidateLeft N p q v) : EuclideanSpace ℂ (Fin p))‖ : ℝ) :
      ℂ)⁻¹) •
    prolateFFTCandidateLeft N p q v

/-- Definitional expansion of `Papers.arxiv_2208_12583.prolateFFTSingularVec`. -/
theorem prolateFFTSingularVec_def (N p q : ℕ) (v : Fin q → ℂ) :
    prolateFFTSingularVec N p q v =
      (((‖(WithLp.toLp 2 (prolateFFTCandidateLeft N p q v) : EuclideanSpace ℂ (Fin p))‖ : ℝ) :
          ℂ)⁻¹) •
        prolateFFTCandidateLeft N p q v :=
  rfl

/-- Coordinate evaluation of `Papers.arxiv_2208_12583.prolateFFTSingularVec`. -/
@[simp, grind =]
theorem prolateFFTSingularVec_apply (N p q : ℕ) (v : Fin q → ℂ) (j : Fin p) :
    prolateFFTSingularVec N p q v j =
      ((‖(WithLp.toLp 2 (prolateFFTCandidateLeft N p q v) : EuclideanSpace ℂ (Fin p))‖ : ℝ) :
          ℂ)⁻¹ *
        prolateFFTCandidateLeft N p q v j :=
  rfl

/-- When `p ≤ N` and `q ≤ N`, `prolateFFTSingularVec N p q v` equals
`‖A *ᵥ v‖⁻¹ • (A *ᵥ v)`. -/
theorem prolateFFTSingularVec_eq_fourierWindow_mulVec_smul {N p q : ℕ} (hp : p ≤ N) (hq : q ≤ N)
    (v : Fin q → ℂ) :
    prolateFFTSingularVec N p q v =
      (((‖toEuclideanLin (fourierWindow N p q) (WithLp.toLp 2 v)‖ : ℝ) : ℂ)⁻¹) •
        (fourierWindow N p q *ᵥ v) := by
  rw [prolateFFTSingularVec_def, prolateFFTCandidateLeft_eq_fourierWindow_mulVec hp hq]
  rfl

/-- Whenever the FFT candidate vector `prolateFFTCandidateLeft N p q v` has positive norm,
`prolateFFTSingularVec N p q v` is a Euclidean unit vector. -/
theorem norm_prolateFFTSingularVec_of_ne_zero {N p q : ℕ} {v : Fin q → ℂ}
    (hne : ‖(WithLp.toLp 2 (prolateFFTCandidateLeft N p q v) : EuclideanSpace ℂ (Fin p))‖ ≠ 0) :
    ‖(WithLp.toLp 2 (prolateFFTSingularVec N p q v) : EuclideanSpace ℂ (Fin p))‖ = 1 := by
  let w : EuclideanSpace ℂ (Fin p) := WithLp.toLp 2 (prolateFFTCandidateLeft N p q v)
  change ‖((‖w‖ : ℝ) : ℂ)⁻¹ • w‖ = 1
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
    inv_mul_cancel₀ hne]

/-- **FFT singular-pair determination (`\label{eq:from_v_to_u}`, Section 2.6)**: if `vtilde` is a
unit real eigenvector of `periodicProlateMatrix N p q` with strictly positive eigenvalue `l > 0`
(`N ≠ 0`, `p ≤ N`, `q ≤ N`) and `v := prolateRightSingularVec N p q vtilde`, then
`w := prolateFFTCandidateLeft N p q v` has norm `√l`, `u := prolateFFTSingularVec N p q v` is
unit, `A *ᵥ v = (√l : ℂ) • u`, `Aᴴ *ᵥ u = (√l : ℂ) • v`, and
`prolateSigmaProj N p q u v = √l`. -/
theorem prolateFFTSingularVec_spec {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {l : ℝ} (hl : 0 < l) {vtilde : Fin q → ℝ}
    (hv_norm : ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ = 1)
    (hvS : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    let v := prolateRightSingularVec N p q vtilde
    let w := prolateFFTCandidateLeft N p q v
    let u := prolateFFTSingularVec N p q v
    ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin p))‖ = Real.sqrt l ∧
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p))‖ = 1 ∧
      fourierWindow N p q *ᵥ v = (Real.sqrt l : ℂ) • u ∧
      (fourierWindow N p q)ᴴ *ᵥ u = (Real.sqrt l : ℂ) • v ∧
      prolateSigmaProj N p q u v = (Real.sqrt l : ℂ) := by
  intro v w u
  have hw_eq : w = fourierWindow N p q *ᵥ v :=
    prolateFFTCandidateLeft_eq_fourierWindow_mulVec hp hq v
  have hw_norm : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin p))‖ = Real.sqrt l := by
    dsimp [w]
    rw [prolateFFTCandidateLeft_eq_fourierWindow_mulVec hp hq v]
    have hnorm := norm_fourierWindow_mulVec_prolateRightSingularVec p hq hl.le hvS
    rwa [hv_norm, mul_one] at hnorm
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hsqrtC_ne : (Real.sqrt l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hu_norm : ‖(WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p))‖ = 1 :=
    norm_prolateFFTSingularVec_of_ne_zero (hw_norm ▸ hsqrt_pos.ne')
  have hu_eq : u = (Real.sqrt l : ℂ)⁻¹ • (fourierWindow N p q *ᵥ v) := by
    dsimp [u]
    rw [prolateFFTSingularVec_def, hw_norm, ← hw_eq]
  have hAv : fourierWindow N p q *ᵥ v = (Real.sqrt l : ℂ) • u := by
    rw [hu_eq, smul_smul, mul_inv_cancel₀ hsqrtC_ne, one_smul]
  have hAAv : ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ v = (l : ℂ) • v :=
    conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq hvS
  have hAstar_u : (fourierWindow N p q)ᴴ *ᵥ u = (Real.sqrt l : ℂ) • v := by
    rw [hu_eq, mulVec_smul, mulVec_mulVec, hAAv, smul_smul,
      show (l : ℂ) = (Real.sqrt l : ℂ) * (Real.sqrt l : ℂ) by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl.le],
      inv_mul_cancel_left₀ hsqrtC_ne]
  have hproj : prolateSigmaProj N p q u v = (Real.sqrt l : ℂ) := by
    rw [prolateSigmaProj_eq_inner,
      show toEuclideanLin (fourierWindow N p q) (WithLp.toLp 2 v) =
        (Real.sqrt l : ℂ) • (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p)) from
        WithLp.ofLp_injective 2 hAv,
      inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  exact ⟨hw_norm, hu_norm, hAv, hAstar_u, hproj⟩

/-- **Recovery of `J(q, p)` and `S(q, p)` eigenvectors from the FFT left singular vector**:
under the hypotheses of `prolateFFTSingularVec_spec` together with
`J(p, q) *ᵥ vtilde = μ • vtilde`, unshifting
`u := prolateFFTSingularVec N p q (prolateRightSingularVec N p q vtilde)` by
`D_p ^ (-((q - 1) / 2))` produces a unit complex eigenvector of `J(q, p)` with the same
eigenvalue `μ` and of `S(q, p)` with eigenvalue `l`, and `u` is a unit `l`-eigenvector of
`A * Aᴴ`. -/
theorem prolateFFTSingularVec_recover_prolateTridiag_eigenvector {N p q : ℕ} [NeZero N]
    (hp : p ≤ N) (hq : q ≤ N) {μ l : ℝ} (hl : 0 < l) {vtilde : Fin q → ℝ}
    (hv_norm : ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ = 1)
    (hvJ : prolateTridiag N p q *ᵥ vtilde = μ • vtilde)
    (hvS : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    let v := prolateRightSingularVec N p q vtilde
    let u := prolateFFTSingularVec N p q v
    let utildeC := fourierDiagShift N p (-(((q : ℝ) - 1) / 2)) *ᵥ u
    ‖(WithLp.toLp 2 utildeC : EuclideanSpace ℂ (Fin p))‖ = 1 ∧
      ((prolateTridiag N q p).map Complex.ofReal) *ᵥ utildeC = (μ : ℂ) • utildeC ∧
      ((periodicProlateMatrix N q p).map Complex.ofReal) *ᵥ utildeC = (l : ℂ) • utildeC ∧
      (fourierWindow N p q * (fourierWindow N p q)ᴴ) *ᵥ u = (l : ℂ) • u := by
  intro v u utildeC
  obtain ⟨_, hu_norm, hAv, hAstar_u, _⟩ :=
    prolateFFTSingularVec_spec hp hq hl hv_norm hvS
  have hsqrtC_ne : (Real.sqrt l : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hl).ne'
  have hutildeC_norm : ‖(WithLp.toLp 2 utildeC : EuclideanSpace ℂ (Fin p))‖ = 1 := by
    dsimp [utildeC]
    rw [norm_fourierDiagShift_mulVec, hu_norm]
  let ω : ℂ :=
    Complex.exp
      (2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ))
  have hutildeC_eq :
      utildeC = (ω * (Real.sqrt l : ℂ)⁻¹) •
        (centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)) := by
    have hu_eq : u = (Real.sqrt l : ℂ)⁻¹ • (fourierWindow N p q *ᵥ v) := by
      rw [hAv, smul_smul, inv_mul_cancel₀ hsqrtC_ne, one_smul]
    dsimp [utildeC]
    rw [hu_eq, mulVec_smul]
    dsimp [v]
    rw [fourierWindow_mulVec_prolateRightSingularVec, mulVec_smul, mulVec_mulVec,
      fourierDiagShift_neg_mul, one_mulVec, smul_smul, mul_comm (Real.sqrt l : ℂ)⁻¹ ω]
  have huJ : ((prolateTridiag N q p).map Complex.ofReal) *ᵥ utildeC = (μ : ℂ) • utildeC := by
    rw [hutildeC_eq, mulVec_smul,
      prolateTridiag_map_mulVec_centeredFourierWindow_mulVec (ofReal_comp_mulVec_eq_smul hvJ),
      smul_comm]
  have huS :
      ((periodicProlateMatrix N q p).map Complex.ofReal) *ᵥ utildeC = (l : ℂ) • utildeC := by
    rw [hutildeC_eq, mulVec_smul,
      periodicProlateMatrix_mulVec_centeredFourierWindow_mulVec hp hq
        (ofReal_comp_mulVec_eq_smul hvS),
      smul_comm]
  have hAAu : (fourierWindow N p q * (fourierWindow N p q)ᴴ) *ᵥ u = (l : ℂ) • u := by
    rw [← mulVec_mulVec, hAstar_u, mulVec_smul, hAv, smul_smul, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hl.le]
  exact ⟨hutildeC_norm, huJ, huS, hAAu⟩

/-- **Alternative one-sided SVD via FFT (Section 2.6)**: solving only
the single tridiagonal eigenvalue problem `J(p, q)` yields an orthonormal eigenbasis `vtilde` of
`J(p, q)` whose leading `min p q` right singular vectors `v_r = D_q ^ (-((p - 1)/2)) *ᵥ vtilde_r`
and FFT-computed left singular vectors `u_r = prolateFFTSingularVec N p q v_r` assemble into
column-orthonormal matrices `U, V` realizing the reduced SVD
`A = U * diagonal (fun r ↦ (σ r : ℂ)) * Vᴴ`. -/
theorem exists_fft_prolateSingularVec_basis {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ∃ (vtilde : Fin q → Fin q → ℝ) (μ : Fin q → ℝ),
      Orthonormal ℝ (fun k : Fin q ↦ (WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q))) ∧
      Function.Injective μ ∧
      (∀ k : Fin q, prolateTridiag N p q *ᵥ vtilde k = μ k • vtilde k) ∧
      (∀ k : Fin q,
        periodicProlateMatrix N p q *ᵥ vtilde k =
          ((toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) • vtilde k) ∧
      (let σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
       let v : Fin (min p q) → Fin q → ℂ :=
         fun r ↦ prolateRightSingularVec N p q (vtilde (Fin.castLE (min_le_right p q) r))
       let u : Fin (min p q) → Fin p → ℂ := fun r ↦ prolateFFTSingularVec N p q (v r)
       let U : Matrix (Fin p) (Fin (min p q)) ℂ := Matrix.of fun j r ↦ u r j
       let V : Matrix (Fin q) (Fin (min p q)) ℂ := Matrix.of fun k r ↦ v r k
       Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
       (∀ r : Fin (min p q), 0 < σ r ∧
         fourierWindow N p q *ᵥ v r = (σ r : ℂ) • u r ∧
         (fourierWindow N p q)ᴴ *ᵥ u r = (σ r : ℂ) • v r ∧
         prolateSigmaProj N p q (u r) (v r) = (σ r : ℂ)) ∧
       fourierWindow N p q =
         U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * Vᴴ) := by
  obtain ⟨vtilde, μ, _, hv_ortho, hμ_inj, hvJ, hvS, _, hpos, hzero, _, _⟩ :=
    exists_ordered_prolateSingularVec_eigenbasis hp hq
  refine ⟨vtilde, μ, hv_ortho, hμ_inj, hvJ, hvS, ?_⟩
  dsimp only
  set σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
  let v : Fin (min p q) → Fin q → ℂ :=
    fun r ↦ prolateRightSingularVec N p q (vtilde (Fin.castLE (min_le_right p q) r))
  let u : Fin (min p q) → Fin p → ℂ := fun r ↦ prolateFFTSingularVec N p q (v r)
  let U : Matrix (Fin p) (Fin (min p q)) ℂ := Matrix.of fun j r ↦ u r j
  let V : Matrix (Fin q) (Fin (min p q)) ℂ := Matrix.of fun k r ↦ v r k
  have hv_all_ortho : Orthonormal ℂ
      (fun k : Fin q ↦ (WithLp.toLp 2 (prolateRightSingularVec N p q (vtilde k)) :
        EuclideanSpace ℂ (Fin q))) :=
    orthonormal_prolateRightSingularVec N p q hv_ortho
  have hv_sub_ortho : Orthonormal ℂ
      (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (V.col r) : EuclideanSpace ℂ (Fin q))) := by
    have hcomp :
        (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (V.col r) : EuclideanSpace ℂ (Fin q))) =
          (fun k : Fin q ↦ (WithLp.toLp 2 (prolateRightSingularVec N p q (vtilde k)) :
            EuclideanSpace ℂ (Fin q))) ∘ Fin.castLE (min_le_right p q) := by
      ext r j
      rfl
    rw [hcomp]
    exact hv_all_ortho.comp _ (Fin.castLE_injective (min_le_right p q))
  have hVV : Vᴴ * V = 1 := (conjTranspose_mul_eq_one_iff_orthonormal V).mpr hv_sub_ortho
  have hspec (r : Fin (min p q)) :
      ‖(WithLp.toLp 2 (prolateFFTCandidateLeft N p q (v r)) : EuclideanSpace ℂ (Fin p))‖ = σ r ∧
      ‖(WithLp.toLp 2 (u r) : EuclideanSpace ℂ (Fin p))‖ = 1 ∧
      fourierWindow N p q *ᵥ v r = (σ r : ℂ) • u r ∧
      (fourierWindow N p q)ᴴ *ᵥ u r = (σ r : ℂ) • v r ∧
      prolateSigmaProj N p q (u r) (v r) = (σ r : ℂ) := by
    let kr : Fin q := Fin.castLE (min_le_right p q) r
    have hkr_val : (kr : ℕ) = r.1 := rfl
    have hl : 0 < σ r ^ 2 := by simpa only [hkr_val] using hpos kr r.2
    have hsqrt : Real.sqrt (σ r ^ 2) = σ r :=
      Real.sqrt_sq ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg r)
    have hv_n : ‖(WithLp.toLp 2 (vtilde kr) : EuclideanSpace ℝ (Fin q))‖ = 1 := hv_ortho.1 kr
    have hv_s : periodicProlateMatrix N p q *ᵥ vtilde kr = (σ r ^ 2) • vtilde kr := by
      simpa only [hkr_val] using hvS kr
    simpa only [hsqrt] using prolateFFTSingularVec_spec hp hq hl hv_n hv_s
  have hu_ortho : Orthonormal ℂ
      (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (U.col r) : EuclideanSpace ℂ (Fin p))) := by
    classical
    refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
    have hcol (r : Fin (min p q)) : U.col r = u r := by ext j; rfl
    rw [inner_toLp_C_eq_dot, hcol r₁, hcol r₂]
    by_cases hr : r₁ = r₂
    · subst hr
      simp only [↓reduceIte]
      have h1 : ‖(WithLp.toLp 2 (u r₁) : EuclideanSpace ℂ (Fin p))‖ ^ 2 = 1 := by
        rw [(hspec r₁).2.1, one_pow]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toLp_C_eq_dot] at h1
      have hc : RCLike.re (star (u r₁) ⬝ᵥ u r₁) = 1 := by simp [h1]
      have him : (star (u r₁) ⬝ᵥ u r₁).im = 0 := by
        have hself : star (u r₁) ⬝ᵥ u r₁ =
            (∑ j : Fin p, ((‖u r₁ j‖ ^ 2 : ℝ) : ℂ)) := by
          simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul',
            Complex.ofReal_pow]
        rw [hself, ← Complex.ofReal_sum, Complex.ofReal_im]
      exact Complex.ext (by simpa using hc) him
    · simp only [hr, ↓reduceIte]
      have hσ1 : (σ r₁ : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (singularValues_fourierWindow_pos hp hq r₁.1 r₁.2).ne'
      have hdot_v : star (v r₁) ⬝ᵥ v r₂ = 0 := by
        have hne_k : Fin.castLE (min_le_right p q) r₁ ≠ Fin.castLE (min_le_right p q) r₂ :=
          fun h ↦ hr (Fin.castLE_injective (min_le_right p q) h)
        have hiv := (orthonormal_iff_ite.mp hv_all_ortho)
          (Fin.castLE (min_le_right p q) r₁) (Fin.castLE (min_le_right p q) r₂)
        simp only [hne_k, ↓reduceIte, inner_toLp_C_eq_dot] at hiv
        exact hiv
      have hscaled : (σ r₁ : ℂ) * (star (u r₁) ⬝ᵥ u r₂) = 0 := by
        calc (σ r₁ : ℂ) * (star (u r₁) ⬝ᵥ u r₂)
            = star ((σ r₁ : ℂ) • u r₁) ⬝ᵥ u r₂ := by
              rw [star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
          _ = star (fourierWindow N p q *ᵥ v r₁) ⬝ᵥ u r₂ := by rw [(hspec r₁).2.2.1]
          _ = star (v r₁) ⬝ᵥ ((fourierWindow N p q)ᴴ *ᵥ u r₂) := by
              rw [star_mulVec, ← dotProduct_mulVec]
          _ = star (v r₁) ⬝ᵥ ((σ r₂ : ℂ) • v r₂) := by rw [(hspec r₂).2.2.2.1]
          _ = (σ r₂ : ℂ) * (star (v r₁) ⬝ᵥ v r₂) := by rw [dotProduct_smul, smul_eq_mul]
          _ = 0 := by rw [hdot_v, mul_zero]
      exact (mul_eq_zero.mp hscaled).resolve_left hσ1
  have hUU : Uᴴ * U = 1 := (conjTranspose_mul_eq_one_iff_orthonormal U).mpr hu_ortho
  have hSVD :
      fourierWindow N p q =
        U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * Vᴴ :=
    fourierWindow_eq_reduced_svd_of_basis hq hv_ortho hvS hzero hVV
      (fun r ↦ by ext i; rfl) fun r ↦ by
      have hVr : V.col r = v r := by ext i; rfl
      have hUr : U.col r = u r := by ext j; rfl
      rw [hVr, hUr]
      exact (hspec r).2.2.1
  refine ⟨hUU, hVV, fun r ↦ ⟨singularValues_fourierWindow_pos hp hq r.1 r.2,
    (hspec r).2.2.1, (hspec r).2.2.2.1, (hspec r).2.2.2.2⟩, hSVD⟩

end FFTComputation

/-! ### 2. Section 1.2 & Full Completion: Reduced and Full P-DPSS SVD and Shifted SVD -/

section ReducedAndFullSVD

/-- Rectangular `p × q` diagonal singular-value matrix `Σ`
(Section 1.2 and `fouriersub.tex:275–277`) with `(j, k)` entry `(σ j : ℂ)` when `j.1 = k.1`,
and `0` otherwise. -/
noncomputable def rectSigmaMatrix (p q : ℕ) (σ : ℕ → ℝ) : Matrix (Fin p) (Fin q) ℂ :=
  Matrix.of fun (j : Fin p) (k : Fin q) ↦ if (j : ℕ) = (k : ℕ) then (σ j.1 : ℂ) else 0

/-- Definitional expansion of `Papers.arxiv_2208_12583.rectSigmaMatrix`. -/
theorem rectSigmaMatrix_def (p q : ℕ) (σ : ℕ → ℝ) :
    rectSigmaMatrix p q σ =
      Matrix.of fun (j : Fin p) (k : Fin q) ↦ if (j : ℕ) = (k : ℕ) then (σ j.1 : ℂ) else 0 :=
  rfl

/-- Entrywise evaluation of `Papers.arxiv_2208_12583.rectSigmaMatrix`. -/
@[simp, grind =]
theorem rectSigmaMatrix_apply (p q : ℕ) (σ : ℕ → ℝ) (j : Fin p) (k : Fin q) :
    rectSigmaMatrix p q σ j k = if (j : ℕ) = (k : ℕ) then (σ j.1 : ℂ) else 0 :=
  rfl

/-- When `p = q`, `rectSigmaMatrix p p σ` coincides with `Matrix.diagonal`. -/
theorem rectSigmaMatrix_square (p : ℕ) (σ : ℕ → ℝ) :
    rectSigmaMatrix p p σ = Matrix.diagonal fun j : Fin p ↦ (σ j.1 : ℂ) := by
  ext j k
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : (j : ℕ) ≠ k.1 := Fin.val_ne_of_ne hjk
    simp [hjk, hne]

/-- The conjugate transpose of `rectSigmaMatrix p q σ` is `rectSigmaMatrix q p σ`. -/
@[simp]
theorem conjTranspose_rectSigmaMatrix (p q : ℕ) (σ : ℕ → ℝ) :
    (rectSigmaMatrix p q σ)ᴴ = rectSigmaMatrix q p σ := by
  ext k j
  rw [Matrix.conjTranspose_apply, rectSigmaMatrix_apply, rectSigmaMatrix_apply]
  split_ifs with h₁ h₂ h₂
  · rw [h₂]; simp
  · omega
  · omega
  · simp

/-- Coordinate formula for multiplying `rectSigmaMatrix p q σ` by a vector `x : Fin q → ℂ`. -/
theorem rectSigmaMatrix_mulVec_apply (p q : ℕ) (σ : ℕ → ℝ) (x : Fin q → ℂ) (j : Fin p) :
    (rectSigmaMatrix p q σ *ᵥ x) j =
      if h : j.1 < q then (σ j.1 : ℂ) * x ⟨j.1, h⟩ else 0 := by
  rw [Matrix.mulVec, dotProduct]
  split_ifs with hj
  · rw [Finset.sum_eq_single ⟨j.1, hj⟩]
    · simp
    · intro k _ hk
      have hne : (j : ℕ) ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : (j : ℕ) ≠ k.1 := fun h ↦ hj (h ▸ k.2)
    simp [hne]

private lemma sum_sq_singularValues_eq_sum_norm_sq {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) :
    ∑ k : Fin q, (toEuclideanLin A).singularValues k ^ 2 =
      ∑ j : Fin p, ∑ k : Fin q, ‖A j k‖ ^ 2 := by
  have hA_toMat : (toEuclideanLin A).toMatrix (EuclideanSpace.basisFun (Fin q) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin p) ℂ).toBasis = A := by
    rw [toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]
  have hfrob :
      TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
          (EuclideanSpace ℂ (Fin q)) (EuclideanSpace ℂ (Fin p)) (toEuclideanLin A) =
        @norm (Matrix (Fin p) (Fin q) ℂ) Matrix.frobeniusSeminormedAddCommGroup.toNorm A := by
    conv_rhs => rw [← hA_toMat]
    exact (LinearMap.frobenius_norm_toMatrix (toEuclideanLin A)
      (EuclideanSpace.basisFun (Fin q) ℂ) (EuclideanSpace.basisFun (Fin p) ℂ)).symm
  have hsq := (toEuclideanLin A).sq_frobenius_apply_eq_sum_sq_singularValues
  rw [finrank_euclideanSpace_fin] at hsq
  rw [← hsq, hfrob]
  open scoped Matrix.Norms.Frobenius in
  change ‖A‖ ^ 2 = ∑ j : Fin p, ∑ k : Fin q, ‖A j k‖ ^ 2
  open scoped Matrix.Norms.Frobenius in
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp

/-- **Unconditional Parseval energy identity**: for all `N, p, q : ℕ`, the squared singular values
of `fourierWindow N p q` sum to `p * q`. -/
theorem sum_sq_singularValues_fourierWindow (N p q : ℕ) :
    ∑ k : Fin q, (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 =
      (p : ℝ) * (q : ℝ) := by
  rw [sum_sq_singularValues_eq_sum_norm_sq]
  have hunit (j : Fin p) (k : Fin q) : ‖fourierWindow N p q j k‖ = 1 := by
    rw [fourierWindow_apply,
      show -2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (N : ℂ) =
        ((-2 * Real.pi * (j : ℝ) * (k : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  simp_rw [hunit]
  simp

private lemma orthonormal_phase_leftSingularVec {N p q m : ℕ} {u : Fin m → Fin p → ℝ}
    {phase : Fin m → ℂ} (hphase : ∀ r, ‖phase r‖ = 1)
    (hu : Orthonormal ℝ (fun r : Fin m ↦ (WithLp.toLp 2 (u r) : EuclideanSpace ℝ (Fin p)))) :
    let U : Matrix (Fin p) (Fin m) ℂ :=
      Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (u r)) j
    Uᴴ * U = 1 := by
  classical
  dsimp only
  rw [conjTranspose_mul_eq_one_iff_orthonormal]
  have hu_left := orthonormal_prolateLeftSingularVec N p q hu
  refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
  have hcol (r : Fin m) :
      (WithLp.toLp 2 ((Matrix.of fun j s ↦
          (phase s • prolateLeftSingularVec N p q (u s)) j).col r) :
        EuclideanSpace ℂ (Fin p)) =
        phase r • (WithLp.toLp 2 (prolateLeftSingularVec N p q (u r)) :
          EuclideanSpace ℂ (Fin p)) :=
    WithLp.ofLp_injective 2 (by ext j; rfl)
  rw [hcol r₁, hcol r₂, inner_smul_left, inner_smul_right,
    (orthonormal_iff_ite.mp hu_left) r₁ r₂]
  by_cases hr : r₁ = r₂
  · subst hr
    simp only [↓reduceIte, mul_one]
    rw [Complex.conj_mul', hphase r₁, Complex.ofReal_one, one_pow]
  · simp [hr]

/-- **Constructive reduced P-DPSS SVD (`\label{eq:svd}`, Section 1.2, 2.4–2.6)**: for `N ≠ 0`,
`p ≤ N`, `q ≤ N`, there exist orthonormal `J(p, q)` eigenvectors `vtilde`, orthonormal `J(q, p)`
eigenvectors `utilde` sharing the same simple `J`-eigenvalues `μ`, and unit phase scalars `phase`
(from the repaired `\label{eq:normalization}` formula `σhat / |σhat|`) such that the shifted P-DPSS
matrices `V` (columns `prolateRightSingularVec N p q (vtilde r)`) and `U` (columns
`phase r • prolateLeftSingularVec N p q (utilde r)` = `prolateFFTSingularVec N p q (V.col r)`)
satisfy `Uᴴ * U = 1`, `Vᴴ * V = 1`, `A *ᵥ V.col r = σ r • U.col r`, `Aᴴ *ᵥ U.col r = σ r • V.col r`,
and `A = U * diagonal σ * Vᴴ` with `0 < σ r` for all `r : Fin (min p q)`. -/
theorem exists_reduced_prolate_svd {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ∃ (vtilde : Fin (min p q) → Fin q → ℝ) (utilde : Fin (min p q) → Fin p → ℝ)
      (μ : Fin (min p q) → ℝ) (phase : Fin (min p q) → ℂ),
      Orthonormal ℝ
        (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin q))) ∧
      Orthonormal ℝ
        (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin p))) ∧
      Function.Injective μ ∧
      (∀ r : Fin (min p q), ‖phase r‖ = 1) ∧
      (∀ r : Fin (min p q),
        let σr := (toEuclideanLin (fourierWindow N p q)).singularValues r.1
        prolateTridiag N p q *ᵥ vtilde r = μ r • vtilde r ∧
        periodicProlateMatrix N p q *ᵥ vtilde r = (σr ^ 2) • vtilde r ∧
        prolateTridiag N q p *ᵥ utilde r = μ r • utilde r ∧
        periodicProlateMatrix N q p *ᵥ utilde r = (σr ^ 2) • utilde r) ∧
      (let σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
       let V : Matrix (Fin q) (Fin (min p q)) ℂ :=
         Matrix.of fun k r ↦ prolateRightSingularVec N p q (vtilde r) k
       let U : Matrix (Fin p) (Fin (min p q)) ℂ :=
         Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (utilde r)) j
       Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
       (∀ r : Fin (min p q), 0 < σ r.1 ∧
         U.col r = prolateFFTSingularVec N p q (V.col r) ∧
         fourierWindow N p q *ᵥ V.col r = (σ r.1 : ℂ) • U.col r ∧
         (fourierWindow N p q)ᴴ *ᵥ U.col r = (σ r.1 : ℂ) • V.col r ∧
         prolateSigmaProj N p q (U.col r) (V.col r) = (σ r.1 : ℂ)) ∧
       fourierWindow N p q = U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * Vᴴ ∧
       fourierWindow N p q * V = U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) ∧
       (fourierWindow N p q)ᴴ * U = V * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) ∧
       Uᴴ * fourierWindow N p q * V = diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ))) := by
  obtain ⟨vtilde_all, μ_all, utilde, hv_all_ortho, hμ_all_inj, hvJ_all, hvS_all, _, hpos,
    hzero, hu_ortho, hmatch⟩ := exists_ordered_prolateSingularVec_eigenbasis hp hq
  let vtilde : Fin (min p q) → Fin q → ℝ :=
    fun r ↦ vtilde_all (Fin.castLE (min_le_right p q) r)
  let μ : Fin (min p q) → ℝ := fun r ↦ μ_all (Fin.castLE (min_le_right p q) r)
  have hv_ortho : Orthonormal ℝ
      (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (vtilde r) : EuclideanSpace ℝ (Fin q))) :=
    hv_all_ortho.comp _ (Fin.castLE_injective (min_le_right p q))
  have hμ_inj : Function.Injective μ :=
    hμ_all_inj.comp (Fin.castLE_injective (min_le_right p q))
  set σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
  let σhat : Fin (min p q) → ℂ := fun r ↦
    prolateSigmaProj N p q (prolateLeftSingularVec N p q (utilde r))
      (prolateRightSingularVec N p q (vtilde r))
  let phase : Fin (min p q) → ℂ := fun r ↦ σhat r / ((‖σhat r‖ : ℝ) : ℂ)
  have hvS_red (r : Fin (min p q)) :
      periodicProlateMatrix N p q *ᵥ vtilde r = (σ r.1 ^ 2) • vtilde r := by
    have hkr : (Fin.castLE (min_le_right p q) r : Fin q).1 = r.1 := rfl
    simpa only [vtilde, hkr] using hvS_all (Fin.castLE (min_le_right p q) r)
  have hrep (r : Fin (min p q)) :=
    prolateSigmaProj_matched_and_repaired_normalization hp hq
      (by simpa using hpos (Fin.castLE (min_le_right p q) r) r.2)
      (hv_ortho.1 r) (hu_ortho.1 r) (hvJ_all (Fin.castLE (min_le_right p q) r))
      (hvS_red r) (hmatch r).1
  have hsqrt (r : Fin (min p q)) : Real.sqrt (σ r.1 ^ 2) = σ r.1 :=
    Real.sqrt_sq ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg r.1)
  have hphase_norm (r : Fin (min p q)) : ‖phase r‖ = 1 := by
    obtain ⟨_, hσ_ne, _⟩ := hrep r
    dsimp [phase]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hσ_ne)]
  refine ⟨vtilde, utilde, μ, phase, hv_ortho, hu_ortho, hμ_inj, hphase_norm, fun r ↦ ?_, ?_⟩
  · exact ⟨hvJ_all _, hvS_red r, (hmatch r).1, (hmatch r).2.1⟩
  · dsimp only
    let V : Matrix (Fin q) (Fin (min p q)) ℂ :=
      Matrix.of fun k r ↦ prolateRightSingularVec N p q (vtilde r) k
    let U : Matrix (Fin p) (Fin (min p q)) ℂ :=
      Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (utilde r)) j
    have hVV : Vᴴ * V = 1 :=
      (conjTranspose_mul_eq_one_iff_orthonormal V).mpr
        (orthonormal_prolateRightSingularVec N p q hv_ortho)
    have hUU : Uᴴ * U = 1 := orthonormal_phase_leftSingularVec hphase_norm hu_ortho
    have hcol_spec (r : Fin (min p q)) :
        0 < σ r.1 ∧
        U.col r = prolateFFTSingularVec N p q (V.col r) ∧
        fourierWindow N p q *ᵥ V.col r = (σ r.1 : ℂ) • U.col r ∧
        (fourierWindow N p q)ᴴ *ᵥ U.col r = (σ r.1 : ℂ) • V.col r ∧
        prolateSigmaProj N p q (U.col r) (V.col r) = (σ r.1 : ℂ) := by
      obtain ⟨_, _, _, hproj, hAv, hAstar, _⟩ := hrep r
      rw [hsqrt r] at hproj hAv hAstar
      have hVr : V.col r = prolateRightSingularVec N p q (vtilde r) := by ext j; rfl
      have hUr : U.col r = phase r • prolateLeftSingularVec N p q (utilde r) := by ext j; rfl
      have hσ_pos : 0 < σ r.1 := singularValues_fourierWindow_pos hp hq r.1 r.2
      have hσC_ne : (σ r.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
      have hfft_eq : U.col r = prolateFFTSingularVec N p q (V.col r) := by
        rw [prolateFFTSingularVec_eq_fourierWindow_mulVec_smul hp hq, hVr, hAv, ← hUr]
        have hn : ‖toEuclideanLin (fourierWindow N p q)
            (WithLp.toLp 2 (prolateRightSingularVec N p q (vtilde r)))‖ = σ r.1 := by
          have hnm := norm_fourierWindow_mulVec_prolateRightSingularVec p hq (sq_nonneg (σ r.1))
            (hvS_red r)
          rwa [hv_ortho.1 r, mul_one, Real.sqrt_sq
            ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg r.1)] at hnm
        rw [hn, smul_smul, inv_mul_cancel₀ hσC_ne, one_smul]
      exact ⟨hσ_pos, hfft_eq, by rw [hVr, hUr]; exact hAv, by rw [hUr, hVr]; exact hAstar,
        by rw [hUr, hVr]; exact hproj⟩
    have hSVD :
        fourierWindow N p q = U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * Vᴴ :=
      fourierWindow_eq_reduced_svd_of_basis hq hv_all_ortho hvS_all hzero hVV
        (fun r ↦ by ext i; rfl) fun r ↦ (hcol_spec r).2.2.1
    have hAV : fourierWindow N p q * V = U * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) := by
      rw [hSVD, Matrix.mul_assoc, Matrix.mul_assoc, hVV, Matrix.mul_one]
    have hAU : (fourierWindow N p q)ᴴ * U =
        V * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) := by
      have hdiag : (diagonal fun r : Fin (min p q) ↦ (σ r.1 : ℂ))ᴴ =
          diagonal fun r : Fin (min p q) ↦ (σ r.1 : ℂ) := by
        ext r s
        by_cases hrs : r = s
        · subst hrs; simp
        · simp [hrs, Ne.symm hrs]
      rw [hSVD, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hdiag,
        Matrix.mul_assoc, Matrix.mul_assoc, hUU, Matrix.mul_one]
    have hUAV : Uᴴ * fourierWindow N p q * V =
        diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) := by
      rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
    exact ⟨hUU, hVV, hcol_spec, hSVD, hAV, hAU, hUAV⟩

/-- **Reduced SVD of any shifted Fourier submatrix `B = shiftedFourierWindow N p q j0 k0`
(Section 1.1 `\label{eq:B}` and Section 1.2 `\label{eq:svd}`)**: obtained directly from the
reduced P-DPSS SVD of `fourierWindow N p q` via diagonal phase shifts `D_p ^ k0` and
`D_q ^ (-j0)`. -/
theorem exists_reduced_shiftedFourierWindow_svd {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    (j0 k0 : ℕ) :
    let σ := fun k ↦ (toEuclideanLin (shiftedFourierWindow N p q j0 k0)).singularValues k
    ∃ (U_B : Matrix (Fin p) (Fin (min p q)) ℂ) (V_B : Matrix (Fin q) (Fin (min p q)) ℂ),
      U_Bᴴ * U_B = 1 ∧ V_Bᴴ * V_B = 1 ∧
      (∀ r : Fin (min p q), 0 < σ r.1) ∧
      shiftedFourierWindow N p q j0 k0 =
        U_B * diagonal (fun r : Fin (min p q) ↦ (σ r.1 : ℂ)) * V_Bᴴ := by
  dsimp only
  let ωs : ℂ := fourierTwiddle N ^ (-((j0 * k0 : ℕ) : ℤ))
  have hωs_mul : star ωs * ωs = 1 := star_fourierTwiddle_zpow_mul N _
  let Dp : Matrix (Fin p) (Fin p) ℂ := fourierDiagShift N p (k0 : ℝ)
  let Dq : Matrix (Fin q) (Fin q) ℂ := fourierDiagShift N q (-((j0 : ℝ)))
  obtain ⟨vtilde, utilde, μ, phase, hv_o, hu_o, hμ_i, hph_n, hJS, hrest⟩ :=
    exists_reduced_prolate_svd hp hq (N := N)
  dsimp only at hrest
  rcases hrest with ⟨hU1, hV1, hcol1, hSVD1, _⟩
  let V₀ : Matrix (Fin q) (Fin (min p q)) ℂ :=
    Matrix.of fun k r ↦ prolateRightSingularVec N p q (vtilde r) k
  let U₀ : Matrix (Fin p) (Fin (min p q)) ℂ :=
    Matrix.of fun j r ↦ (phase r • prolateLeftSingularVec N p q (utilde r)) j
  let U_B : Matrix (Fin p) (Fin (min p q)) ℂ := ωs • (Dp * U₀)
  let V_B : Matrix (Fin q) (Fin (min p q)) ℂ := Dq * V₀
  have hUB_orth : U_Bᴴ * U_B = 1 := by
    dsimp only [U_B, Dp]
    rw [conjTranspose_smul, conjTranspose_mul, fourierDiagShift_conjTranspose,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hωs_mul, one_smul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fourierDiagShift N p (-(k0 : ℝ))), fourierDiagShift_neg_mul,
      Matrix.one_mul, hU1]
  have hVB_orth : V_Bᴴ * V_B = 1 := by
    dsimp only [V_B, Dq]
    rw [conjTranspose_mul, fourierDiagShift_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fourierDiagShift N q (-(-(j0 : ℝ)))), neg_neg, fourierDiagShift_mul_neg,
      Matrix.one_mul, hV1]
  have hB_eq : shiftedFourierWindow N p q j0 k0 =
      U_B * diagonal (fun r : Fin (min p q) ↦
        ((toEuclideanLin (shiftedFourierWindow N p q j0 k0)).singularValues r.1 : ℂ)) * V_Bᴴ := by
    have hσ_eq := singularValues_shiftedFourierWindow_eq N p q j0 k0
    have hDqj : fourierDiagShift N q (j0 : ℝ) = Dqᴴ := by
      dsimp only [Dq]; rw [fourierDiagShift_conjTranspose, neg_neg]
    rw [hσ_eq]
    conv_lhs =>
      rw [shiftedFourierWindow_eq N p q j0 k0, fourierDiagShift_npow, fourierDiagShift_npow,
        hSVD1, hDqj]
    dsimp only [ωs, Dp, U_B, V_B, U₀, V₀]
    rw [Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  exact ⟨U_B, V_B, hUB_orth, hVB_orth,
    fun r ↦ by rw [singularValues_shiftedFourierWindow_eq]; exact (hcol1 r).1, hB_eq⟩

private lemma exists_inj_eigenvalues_of_orthonormal_eigenvectors {n m : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hJ : M.IsHermitian)
    (u : Fin m → Fin n → ℝ) (μ : Fin m → ℝ)
    (hu_norm : ∀ r, ‖(WithLp.toLp 2 (u r) : EuclideanSpace ℝ (Fin n))‖ = 1)
    (hμ_inj : Function.Injective μ)
    (huJ : ∀ r, M *ᵥ u r = μ r • u r) :
    ∃ ι : Fin m ↪ Fin n, ∀ r, μ r = hJ.eigenvalues (ι r) := by
  have hex : ∀ r : Fin m, ∃ j : Fin n, μ r = hJ.eigenvalues j := fun r ↦ by
    let ur : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (u r)
    have hur_ne : ur ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_norm r]; norm_num)
    have hcoeff_ne : ∃ j : Fin n, inner ℝ (hJ.eigenvectorBasis j) ur ≠ 0 := by
      by_contra h0
      push Not at h0
      have hsum := hJ.eigenvectorBasis.sum_repr' ur
      simp_rw [h0, zero_smul, Finset.sum_const_zero] at hsum
      exact hur_ne hsum.symm
    obtain ⟨j, hj⟩ := hcoeff_ne
    refine ⟨j, ?_⟩
    have h1 : inner ℝ (hJ.eigenvectorBasis j) (WithLp.toLp 2 (M *ᵥ u r)) =
        μ r * inner ℝ (hJ.eigenvectorBasis j) ur := by
      have hmul : (WithLp.toLp 2 (M *ᵥ u r) : EuclideanSpace ℝ (Fin n)) = μ r • ur :=
        WithLp.ofLp_injective 2 (huJ r)
      rw [hmul, inner_smul_right]
    have h2 : inner ℝ (hJ.eigenvectorBasis j) (WithLp.toLp 2 (M *ᵥ u r)) =
        hJ.eigenvalues j * inner ℝ (hJ.eigenvectorBasis j) ur := by
      have hMd : star (hJ.eigenvectorBasis j).ofLp ⬝ᵥ (M *ᵥ u r) =
          star (M *ᵥ (hJ.eigenvectorBasis j).ofLp) ⬝ᵥ u r := by
        have hMh : Mᴴ = M := by simpa only [conjTranspose_eq_transpose_of_trivial] using hJ.eq
        rw [star_mulVec, hMh, ← dotProduct_mulVec]
      have heig : (WithLp.toLp 2 (M *ᵥ (hJ.eigenvectorBasis j).ofLp) : EuclideanSpace ℝ (Fin n)) =
          hJ.eigenvalues j • hJ.eigenvectorBasis j :=
        WithLp.ofLp_injective 2 (hJ.mulVec_eigenvectorBasis j)
      rw [inner_toLp_R_eq_dot, hMd, ← inner_toLp_R_eq_dot, heig, inner_smul_left]
      simp [ur]
    exact mul_right_cancel₀ hj (h1.symm.trans h2)
  choose f hf using hex
  refine ⟨⟨f, fun r₁ r₂ h ↦ hμ_inj (by rw [hf r₁, hf r₂, h])⟩, hf⟩

private lemma extend_prolateTridiag_eigenbasis {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    {utilde₀ : Fin (min p q) → Fin p → ℝ} {μ_red : Fin (min p q) → ℝ}
    (hu₀_ortho : Orthonormal ℝ
      (fun s : Fin (min p q) ↦ (WithLp.toLp 2 (utilde₀ s) : EuclideanSpace ℝ (Fin p))))
    (hμred_inj : Function.Injective μ_red)
    (hmatch_J : ∀ s : Fin (min p q), prolateTridiag N q p *ᵥ utilde₀ s = μ_red s • utilde₀ s) :
    ∃ (utilde : Fin p → Fin p → ℝ) (μ_u : Fin p → ℝ),
      Orthonormal ℝ (fun j : Fin p ↦ (WithLp.toLp 2 (utilde j) : EuclideanSpace ℝ (Fin p))) ∧
      Function.Injective μ_u ∧
      (∀ s : Fin (min p q), utilde (Fin.castLE (min_le_left p q) s) = utilde₀ s) ∧
      (∀ s : Fin (min p q), μ_u (Fin.castLE (min_le_left p q) s) = μ_red s) ∧
      (∀ j : Fin p, prolateTridiag N q p *ᵥ utilde j = μ_u j • utilde j) := by
  classical
  let hJp := isHermitian_prolateTridiag N q p
  let r := min p q
  obtain ⟨ι, hι⟩ := exists_inj_eigenvalues_of_orthonormal_eigenvectors hJp utilde₀ μ_red
    (fun s ↦ hu₀_ortho.1 s) hμred_inj hmatch_J
  let S_im : Finset (Fin p) := Finset.univ.image ι
  have hcard_rem : Fintype.card {j : Fin p // j ∈ S_imᶜ} = p - r := by
    rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin,
      Finset.card_image_of_injective _ ι.injective, Finset.card_univ, Fintype.card_fin]
  let e_rem : Fin (p - r) ≃ {j : Fin p // j ∈ S_imᶜ} :=
    (Fintype.equivFinOfCardEq hcard_rem).symm
  let idx_u : Fin p → Fin p := fun j ↦
    if h : j.1 < r then ι ⟨j.1, h⟩ else (e_rem ⟨j.1 - r, by omega⟩).1
  have hidx_inj : Function.Injective idx_u := fun j₁ j₂ heq ↦ by
    dsimp [idx_u] at heq
    split_ifs at heq with h₁ h₂ h₂
    · exact Fin.ext (Fin.mk.inj (ι.injective heq))
    · have hmem : ι ⟨j₁.1, h₁⟩ ∈ S_im := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hnot : (e_rem ⟨j₂.1 - r, by omega⟩).1 ∉ S_im :=
        Finset.mem_compl.mp (e_rem ⟨j₂.1 - r, by omega⟩).2
      exact absurd (heq ▸ hmem) hnot
    · have hmem : ι ⟨j₂.1, h₂⟩ ∈ S_im := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      have hnot : (e_rem ⟨j₁.1 - r, by omega⟩).1 ∉ S_im :=
        Finset.mem_compl.mp (e_rem ⟨j₁.1 - r, by omega⟩).2
      exact absurd (heq.symm ▸ hmem) hnot
    · have hsub := Fin.mk.inj (e_rem.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  let utilde : Fin p → Fin p → ℝ := fun j ↦
    if h : j.1 < r then utilde₀ ⟨j.1, h⟩
    else (hJp.eigenvectorBasis (e_rem ⟨j.1 - r, by omega⟩).1).ofLp
  let μ_u : Fin p → ℝ := fun j ↦ hJp.eigenvalues (idx_u j)
  have hμu_inj : Function.Injective μ_u := (prolateTridiag_injective_eigenvalues q hp).comp hidx_inj
  have huJ (j : Fin p) : prolateTridiag N q p *ᵥ utilde j = μ_u j • utilde j := by
    dsimp [utilde, μ_u, idx_u]
    split_ifs with h
    · rw [← hι ⟨j.1, h⟩]; exact hmatch_J ⟨j.1, h⟩
    · exact hJp.mulVec_eigenvectorBasis (e_rem ⟨j.1 - r, by omega⟩).1
  have hu_norm (j : Fin p) : ‖(WithLp.toLp 2 (utilde j) : EuclideanSpace ℝ (Fin p))‖ = 1 := by
    dsimp [utilde]
    split_ifs with h
    · exact hu₀_ortho.1 ⟨j.1, h⟩
    · exact hJp.eigenvectorBasis.orthonormal.1 _
  have hu_ortho :
      Orthonormal ℝ (fun j : Fin p ↦ (WithLp.toLp 2 (utilde j) : EuclideanSpace ℝ (Fin p))) := by
    refine orthonormal_iff_ite.mpr fun j₁ j₂ ↦ ?_
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceIte, real_inner_self_eq_norm_sq, hu_norm j₁, one_pow]
    · simp only [hj, ↓reduceIte, inner_toLp_R_eq_dot]
      exact dotProduct_eq_zero_of_symm_mulVec (isSymm_prolateTridiag N q p)
        (fun h ↦ hj (hμu_inj h)) (huJ j₁) (huJ j₂)
  refine ⟨utilde, μ_u, hu_ortho, hμu_inj, fun s ↦ ?_, fun s ↦ ?_, huJ⟩
  · dsimp [utilde]
    split_ifs with h
    · rfl
    · exact absurd s.2 h
  · dsimp [μ_u, idx_u]
    split_ifs with h
    · exact (hι s).symm
    · exact absurd s.2 h

private lemma exists_full_left_prolate_eigenbasis {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {utilde₀ : Fin (min p q) → Fin p → ℝ} {μ_red : Fin (min p q) → ℝ}
    (hu₀_ortho : Orthonormal ℝ
      (fun s : Fin (min p q) ↦ (WithLp.toLp 2 (utilde₀ s) : EuclideanSpace ℝ (Fin p))))
    (hμred_inj : Function.Injective μ_red)
    (hmatch_J : ∀ s : Fin (min p q), prolateTridiag N q p *ᵥ utilde₀ s = μ_red s • utilde₀ s)
    (hmatch_S : ∀ s : Fin (min p q),
      periodicProlateMatrix N q p *ᵥ utilde₀ s =
        ((toEuclideanLin (fourierWindow N p q)).singularValues s.1 ^ 2) • utilde₀ s) :
    ∃ (utilde : Fin p → Fin p → ℝ) (μ_u : Fin p → ℝ),
      Orthonormal ℝ (fun j : Fin p ↦ (WithLp.toLp 2 (utilde j) : EuclideanSpace ℝ (Fin p))) ∧
      Function.Injective μ_u ∧
      (∀ s : Fin (min p q), utilde (Fin.castLE (min_le_left p q) s) = utilde₀ s) ∧
      (∀ s : Fin (min p q), μ_u (Fin.castLE (min_le_left p q) s) = μ_red s) ∧
      (∀ j : Fin p,
        prolateTridiag N q p *ᵥ utilde j = μ_u j • utilde j ∧
        periodicProlateMatrix N q p *ᵥ utilde j =
          ((toEuclideanLin (fourierWindow N p q)).singularValues j.1 ^ 2) • utilde j) := by
  classical
  obtain ⟨utilde, μ_u, hu_ortho, hμu_inj, hu_sub, hμ_sub, huJ⟩ :=
    extend_prolateTridiag_eigenbasis hp hu₀_ortho hμred_inj hmatch_J
  set σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
  let r := min p q
  have hrp : r ≤ p := min_le_left p q
  have hrq : r ≤ q := min_le_right p q
  have hσ_ge_zero : ∀ k : ℕ, r ≤ k → σ k = 0 := fun k hk ↦ by
    rwa [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]
  have hu_norm (j : Fin p) : ‖(WithLp.toLp 2 (utilde j) : EuclideanSpace ℝ (Fin p))‖ = 1 :=
    hu_ortho.1 j
  have huS_ex : ∀ j : Fin p, ∃ l : ℝ, periodicProlateMatrix N q p *ᵥ utilde j = l • utilde j :=
    fun j ↦ exists_smul_periodicProlateMatrix_of_prolateTridiag q hp
      (fun h0 ↦ by simpa [h0] using hu_norm j) (huJ j)
  choose l_u hl_u using huS_ex
  have hl_nn (j : Fin p) : 0 ≤ l_u j := periodicProlateMatrix_eigenvalue_nonneg q hp
    (fun h0 ↦ by simpa [h0] using hu_norm j) (hl_u j)
  have hl_lt (j : Fin p) (hj : j.1 < r) : l_u j = σ j.1 ^ 2 := by
    have hjeq : j = Fin.castLE hrp ⟨j.1, hj⟩ := Fin.ext rfl
    have hsm : periodicProlateMatrix N q p *ᵥ utilde j = (σ j.1 ^ 2) • utilde j := by
      rw [hjeq, hu_sub ⟨j.1, hj⟩]
      exact hmatch_S ⟨j.1, hj⟩
    rw [hl_u j] at hsm
    have hne : utilde j ≠ 0 := fun h0 ↦ by simpa [h0] using hu_norm j
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact mul_right_cancel₀ hi (congrFun hsm i)
  let Q : Matrix (Fin p) (Fin p) ℝ := Matrix.of fun i j ↦ utilde j i
  have hQ_ortho : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext j₁ j₂
    have hiv := (orthonormal_iff_ite.mp hu_ortho) j₁ j₂
    rw [inner_toLp_R_eq_dot] at hiv
    rw [Matrix.mul_apply, Matrix.one_apply, ← hiv]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [Q, Matrix.transpose_apply]
  have hQQT : Q * Qᵀ = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]
    exact hQ_ortho
  have hdiag : Qᵀ * periodicProlateMatrix N q p * Q = diagonal l_u := by
    ext j₁ j₂
    rw [Matrix.mul_assoc, Matrix.mul_apply, diagonal_apply]
    have hcol : ∀ j : Fin p, (periodicProlateMatrix N q p * Q) j j₂ =
        l_u j₂ * utilde j₂ j := fun j ↦ by
      have hi := congrFun (hl_u j₂) j
      simpa [Q, Matrix.mul_apply, Matrix.mulVec, dotProduct, smul_eq_mul] using hi
    simp_rw [hcol, Matrix.transpose_apply, show ∀ i, Q i j₁ = utilde j₁ i from fun _ ↦ rfl]
    have hdot : ∑ i : Fin p, utilde j₁ i * (l_u j₂ * utilde j₂ i) =
        l_u j₂ * (star (utilde j₁) ⬝ᵥ utilde j₂) := by
      rw [dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp; ring
    rw [hdot, ← inner_toLp_R_eq_dot, (orthonormal_iff_ite.mp hu_ortho) j₁ j₂]
    split_ifs with h <;> simp [h]
  have htr_lu : ∑ j : Fin p, l_u j = (p : ℝ) * (q : ℝ) := by
    calc ∑ j : Fin p, l_u j = (diagonal l_u).trace := by simp [Matrix.trace]
      _ = (Qᵀ * periodicProlateMatrix N q p * Q).trace := by rw [hdiag]
      _ = ((Qᵀ * periodicProlateMatrix N q p) * Q).trace := rfl
      _ = (Q * (Qᵀ * periodicProlateMatrix N q p)).trace := Matrix.trace_mul_comm _ _
      _ = ((Q * Qᵀ) * periodicProlateMatrix N q p).trace := by rw [Matrix.mul_assoc]
      _ = (periodicProlateMatrix N q p).trace := by rw [hQQT, Matrix.one_mul]
      _ = (p : ℝ) * (q : ℝ) := trace_periodicProlateMatrix N q p
  have hsum_A : ∑ j : Fin q, σ j.1 ^ 2 = (p : ℝ) * (q : ℝ) :=
    sum_sq_singularValues_fourierWindow N p q
  have hsum_red_q : ∑ s : Fin r, σ s.1 ^ 2 = ∑ k : Fin q, σ k.1 ^ 2 := by
    have hfilt : ∑ s : Fin r, σ s.1 ^ 2 = ∑ k : Fin q, if k.1 < r then σ k.1 ^ 2 else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun s _ ↦ Fin.castLE hrq s) (fun s _ ↦ by simp [s.2])
        (fun _ _ _ _ h ↦ Fin.castLE_injective hrq h) (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact ⟨⟨k.1, hk⟩, Finset.mem_univ _, Fin.ext rfl⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · rw [hσ_ge_zero k.1 (not_lt.mp hk), sq, mul_zero]
  have hsum_red_p : ∑ s : Fin r, σ s.1 ^ 2 = ∑ j : Fin p, if j.1 < r then l_u j else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun s _ ↦ Fin.castLE hrp s) (fun s _ ↦ by simp [s.2])
      (fun _ _ _ _ h ↦ Fin.castLE_injective hrp h) (fun j hj ↦ ?_)
      (fun s _ ↦ (hl_lt (Fin.castLE hrp s) s.2).symm)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨⟨j.1, hj⟩, Finset.mem_univ _, Fin.ext rfl⟩
  have hsum_tail0 : ∑ j : Fin p, (if r ≤ j.1 then l_u j else 0) = 0 := by
    have hsplit : ∑ j : Fin p, l_u j =
        (∑ j : Fin p, if j.1 < r then l_u j else 0) +
          ∑ j : Fin p, if r ≤ j.1 then l_u j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : j.1 < r <;> simp [hj, not_lt.mp]
    linarith [htr_lu, hsum_A, hsum_red_q, hsum_red_p]
  refine ⟨utilde, μ_u, hu_ortho, hμu_inj, hu_sub, hμ_sub, fun j ↦ ⟨huJ j, ?_⟩⟩
  by_cases hj : j.1 < r
  · rw [← hl_lt j hj, hl_u j]
  · have hj_ge : r ≤ j.1 := not_lt.mp hj
    have h0 : l_u j = 0 := by
      have hm := (Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ by
        split_ifs <;> [exact hl_nn x; exact le_rfl]).mp hsum_tail0 j (Finset.mem_univ j)
      simpa [hj_ge] using hm
    have hσj : (toEuclideanLin (fourierWindow N p q)).singularValues j.1 = 0 := hσ_ge_zero j.1 hj_ge
    rw [hl_u j, h0, hσj]
    simp

private lemma rectSigmaMatrix_mulVec_single_of_lt {p q : ℕ} (σ : ℕ → ℝ) {k : Fin q}
    (hk : k.1 < min p q) :
    rectSigmaMatrix p q σ *ᵥ Pi.single k (1 : ℂ) =
      (σ k.1 : ℂ) • Pi.single (Fin.castLE (min_le_left p q) ⟨k.1, hk⟩) (1 : ℂ) := by
  ext j
  rw [rectSigmaMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hjk : (j : ℕ) = k.1
  · have hjq : j.1 < q := hjk ▸ k.2
    have hjeq : j = Fin.castLE (min_le_left p q) ⟨k.1, hk⟩ := Fin.ext hjk
    have hkeq : (⟨j.1, hjq⟩ : Fin q) = k := Fin.ext hjk
    split_ifs
    rw [hkeq, Pi.single_eq_same, mul_one, hjk, hjeq, Pi.single_eq_same, mul_one]
  · have hjne : j ≠ Fin.castLE (min_le_left p q) ⟨k.1, hk⟩ := fun h ↦
      hjk (congrArg Fin.val h)
    rw [Pi.single_eq_of_ne hjne, mul_zero]
    split_ifs with hjq
    · have hkne : (⟨j.1, hjq⟩ : Fin q) ≠ k := fun h ↦ hjk (congrArg Fin.val h)
      rw [Pi.single_eq_of_ne hkne, mul_zero]
    · rfl

private lemma rectSigmaMatrix_mulVec_single_of_le {p q : ℕ} (σ : ℕ → ℝ) {k : Fin q}
    (hk : min p q ≤ k.1) :
    rectSigmaMatrix p q σ *ᵥ Pi.single k (1 : ℂ) = 0 := by
  ext j
  rw [rectSigmaMatrix_mulVec_apply, Pi.zero_apply]
  split_ifs with hq_lt
  · have hne : (⟨j.1, hq_lt⟩ : Fin q) ≠ k := fun h ↦ by
      have hjk : j.1 = k.1 := congrArg Fin.val h
      omega
    rw [Pi.single_eq_of_ne hne, mul_zero]
  · rfl

/-- **Full unitary P-DPSS SVD completion (`fouriersub.tex:275–277` and Section 1.2)**: for
`N ≠ 0`, `p ≤ N`, and `q ≤ N`, extending the active `min p q` P-DPSS eigenbasis vectors by the
remaining `|p - q|` orthonormal eigenvectors of `J(p, q)` (when `q > p`) or `J(q, p)` (when
`p > q`) produces full real orthonormal eigenbases `vtilde : Fin q → Fin q → ℝ` and
`utilde : Fin p → Fin p → ℝ` of `(J(p, q), S(p, q))` and `(J(q, p), S(q, p))` (matching
`J`-eigenvalues on `< min p q` and having zero `S`-eigenvalues on `≥ min p q`), together with full
unitary matrices `U : unitaryGroup (Fin p) ℂ` and `V : unitaryGroup (Fin q) ℂ` satisfying
`A = U * rectSigmaMatrix p q σ * Vᴴ`. -/
theorem exists_full_prolate_svd {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N) :
    ∃ (vtilde : Fin q → Fin q → ℝ) (utilde : Fin p → Fin p → ℝ)
      (μ_v : Fin q → ℝ) (μ_u : Fin p → ℝ) (phase : Fin p → ℂ),
      Orthonormal ℝ (fun k : Fin q ↦ (WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q))) ∧
      Orthonormal ℝ (fun j : Fin p ↦ (WithLp.toLp 2 (utilde j) : EuclideanSpace ℝ (Fin p))) ∧
      Function.Injective μ_v ∧
      Function.Injective μ_u ∧
      (∀ r : Fin (min p q),
        μ_u (Fin.castLE (min_le_left p q) r) = μ_v (Fin.castLE (min_le_right p q) r)) ∧
      (∀ j : Fin p, ‖phase j‖ = 1) ∧
      (let σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
       let Vm : Matrix (Fin q) (Fin q) ℂ :=
         Matrix.of fun i k ↦ prolateRightSingularVec N p q (vtilde k) i
       let Um : Matrix (Fin p) (Fin p) ℂ :=
         Matrix.of fun i j ↦ (phase j • prolateLeftSingularVec N p q (utilde j)) i
       (∀ k : Fin q,
         prolateTridiag N p q *ᵥ vtilde k = μ_v k • vtilde k ∧
         periodicProlateMatrix N p q *ᵥ vtilde k = (σ k.1 ^ 2) • vtilde k) ∧
       (∀ j : Fin p,
         prolateTridiag N q p *ᵥ utilde j = μ_u j • utilde j ∧
         periodicProlateMatrix N q p *ᵥ utilde j = (σ j.1 ^ 2) • utilde j) ∧
       ∃ (U : Matrix.unitaryGroup (Fin p) ℂ) (V : Matrix.unitaryGroup (Fin q) ℂ),
         (U : Matrix (Fin p) (Fin p) ℂ) = Um ∧
         (V : Matrix (Fin q) (Fin q) ℂ) = Vm ∧
         (∀ r : Fin (min p q),
           Um.col (Fin.castLE (min_le_left p q) r) =
             prolateFFTSingularVec N p q (Vm.col (Fin.castLE (min_le_right p q) r)) ∧
           fourierWindow N p q *ᵥ Vm.col (Fin.castLE (min_le_right p q) r) =
             (σ r.1 : ℂ) • Um.col (Fin.castLE (min_le_left p q) r) ∧
           (fourierWindow N p q)ᴴ *ᵥ Um.col (Fin.castLE (min_le_left p q) r) =
             (σ r.1 : ℂ) • Vm.col (Fin.castLE (min_le_right p q) r)) ∧
         (∀ k : Fin q, min p q ≤ k.1 → fourierWindow N p q *ᵥ Vm.col k = 0) ∧
         (∀ j : Fin p, min p q ≤ j.1 → (fourierWindow N p q)ᴴ *ᵥ Um.col j = 0) ∧
         fourierWindow N p q = Um * rectSigmaMatrix p q σ * Vmᴴ) := by
  classical
  obtain ⟨vtilde, μ_v, utilde₀, hv_ortho, hμv_inj, hvJ, hvS, _, hpos, hzero_v, hu₀_ortho, hmatch⟩ :=
    exists_ordered_prolateSingularVec_eigenbasis hp hq
  set σ := fun k ↦ (toEuclideanLin (fourierWindow N p q)).singularValues k
  let r := min p q
  have hrp : r ≤ p := min_le_left p q
  have hrq : r ≤ q := min_le_right p q
  have hσ_ge_zero : ∀ k : ℕ, r ≤ k → σ k = 0 := fun k hk ↦ by
    rwa [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]
  obtain ⟨utilde, μ_u, hu_ortho, hμu_inj, hu_sub, hμ_sub, huJS⟩ :=
    exists_full_left_prolate_eigenbasis hp hq hu₀_ortho
      (hμv_inj.comp (Fin.castLE_injective hrq))
      (fun s ↦ (hmatch s).1) (fun s ↦ (hmatch s).2.1)
  let σhat : Fin r → ℂ := fun s ↦
    prolateSigmaProj N p q (prolateLeftSingularVec N p q (utilde₀ s))
      (prolateRightSingularVec N p q (vtilde (Fin.castLE hrq s)))
  have hrep (s : Fin r) :=
    prolateSigmaProj_matched_and_repaired_normalization hp hq
      (by simpa using hpos (Fin.castLE hrq s) s.2) (hv_ortho.1 _) (hu₀_ortho.1 s)
      (hvJ (Fin.castLE hrq s)) (hvS (Fin.castLE hrq s)) (hmatch s).1
  let phase : Fin p → ℂ := fun j ↦
    if h : j.1 < r then σhat ⟨j.1, h⟩ / ((‖σhat ⟨j.1, h⟩‖ : ℝ) : ℂ) else 1
  have hphase_norm (j : Fin p) : ‖phase j‖ = 1 := by
    dsimp [phase]
    split_ifs with h
    · obtain ⟨_, hσ_ne, _⟩ := hrep ⟨j.1, h⟩
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hσ_ne)]
    · exact norm_one
  refine ⟨vtilde, utilde, μ_v, μ_u, phase, hv_ortho, hu_ortho, hμv_inj, hμu_inj,
    hμ_sub, hphase_norm, ?_⟩
  dsimp only
  let Vm : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.of fun i k ↦ prolateRightSingularVec N p q (vtilde k) i
  let Um : Matrix (Fin p) (Fin p) ℂ :=
    Matrix.of fun i j ↦ (phase j • prolateLeftSingularVec N p q (utilde j)) i
  have hVm_orth : Vmᴴ * Vm = 1 :=
    (conjTranspose_mul_eq_one_iff_orthonormal Vm).mpr
      (orthonormal_prolateRightSingularVec N p q hv_ortho)
  have hUm_orth : Umᴴ * Um = 1 := orthonormal_phase_leftSingularVec hphase_norm hu_ortho
  let U : Matrix.unitaryGroup (Fin p) ℂ :=
    ⟨Um, (unitaryGroup_iff_conjTranspose_mul_eq_one Um).mpr hUm_orth⟩
  let V : Matrix.unitaryGroup (Fin q) ℂ :=
    ⟨Vm, (unitaryGroup_iff_conjTranspose_mul_eq_one Vm).mpr hVm_orth⟩
  have hcol_red (s : Fin r) :
      Um.col (Fin.castLE hrp s) = prolateFFTSingularVec N p q (Vm.col (Fin.castLE hrq s)) ∧
      fourierWindow N p q *ᵥ Vm.col (Fin.castLE hrq s) = (σ s.1 : ℂ) • Um.col (Fin.castLE hrp s) ∧
      (fourierWindow N p q)ᴴ *ᵥ Um.col (Fin.castLE hrp s) =
        (σ s.1 : ℂ) • Vm.col (Fin.castLE hrq s) := by
    obtain ⟨_, _, _, _, hAv, hAstar, _⟩ := hrep s
    have hsqrt : Real.sqrt
        ((toEuclideanLin (fourierWindow N p q)).singularValues (Fin.castLE hrq s : Fin q).1 ^ 2) =
        σ s.1 := by
      change Real.sqrt (σ s.1 ^ 2) = σ s.1
      exact Real.sqrt_sq ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg s.1)
    have hVcol : Vm.col (Fin.castLE hrq s) =
        prolateRightSingularVec N p q (vtilde (Fin.castLE hrq s)) := by ext i; rfl
    have hUcol : Um.col (Fin.castLE hrp s) =
        (σhat s / ((‖σhat s‖ : ℝ) : ℂ)) • prolateLeftSingularVec N p q (utilde₀ s) := by
      ext j
      simp [Um, Matrix.col_apply, phase, s.2, hu_sub s]
    have hσ_pos : 0 < σ s.1 := singularValues_fourierWindow_pos hp hq s.1 s.2
    have hσC_ne : (σ s.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
    rw [hsqrt] at hAv hAstar
    have hAv' : fourierWindow N p q *ᵥ Vm.col (Fin.castLE hrq s) =
        (σ s.1 : ℂ) • Um.col (Fin.castLE hrp s) := by rw [hVcol, hUcol]; exact hAv
    have hAstar' : (fourierWindow N p q)ᴴ *ᵥ Um.col (Fin.castLE hrp s) =
        (σ s.1 : ℂ) • Vm.col (Fin.castLE hrq s) := by rw [hUcol, hVcol]; exact hAstar
    have hfft' : Um.col (Fin.castLE hrp s) =
        prolateFFTSingularVec N p q (Vm.col (Fin.castLE hrq s)) := by
      rw [prolateFFTSingularVec_eq_fourierWindow_mulVec_smul hp hq, hAv']
      have hn : ‖toEuclideanLin (fourierWindow N p q)
          (WithLp.toLp 2 (Vm.col (Fin.castLE hrq s)))‖ = σ s.1 := by
        rw [hVcol]
        have hnm := norm_fourierWindow_mulVec_prolateRightSingularVec p hq (sq_nonneg _)
          (hvS (Fin.castLE hrq s))
        rwa [hv_ortho.1 _, mul_one, Real.sqrt_sq
          ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg _)] at hnm
      rw [hn, smul_smul, inv_mul_cancel₀ hσC_ne, one_smul]
    exact ⟨hfft', hAv', hAstar'⟩
  have htail_v (k : Fin q) (hk : r ≤ k.1) : fourierWindow N p q *ᵥ Vm.col k = 0 := by
    have hAAv : ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ Vm.col k = 0 := by
      have hcol_eq : Vm.col k = prolateRightSingularVec N p q (vtilde k) := by ext i; rfl
      rw [hcol_eq,
        conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq (hvS k),
        hzero_v k hk, zero_pow two_ne_zero, Complex.ofReal_zero, zero_smul]
    exact mulVec_eq_zero_of_gram_mulVec_eq_zero (fourierWindow N p q) hAAv
  have htail_u (j : Fin p) (hj : r ≤ j.1) : (fourierWindow N p q)ᴴ *ᵥ Um.col j = 0 := by
    have hcol_eq : Um.col j = phase j • prolateLeftSingularVec N p q (utilde j) := by ext i; rfl
    have hσj : (toEuclideanLin (fourierWindow N p q)).singularValues j.1 = 0 := hσ_ge_zero j.1 hj
    have hAAu : (((fourierWindow N p q)ᴴ)ᴴ * (fourierWindow N p q)ᴴ) *ᵥ Um.col j = 0 := by
      rw [conjTranspose_conjTranspose, hcol_eq, mulVec_smul,
        fourierWindow_mul_conjTranspose_mulVec_prolateLeftSingularVec q hp (huJS j).2,
        hσj, zero_pow two_ne_zero, Complex.ofReal_zero, zero_smul, smul_zero]
    exact mulVec_eq_zero_of_gram_mulVec_eq_zero (fourierWindow N p q)ᴴ hAAu
  have hSVD : fourierWindow N p q = Um * rectSigmaMatrix p q σ * Vmᴴ := by
    refine matrix_eq_of_unitary_basis Vm V.2 fun k ↦ ?_
    have hVk : Vmᴴ *ᵥ Vm.col k = Pi.single k (1 : ℂ) := conjTranspose_mulVec_col_single hVm_orth k
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, hVk]
    by_cases hk : k.1 < r
    · let s : Fin r := ⟨k.1, hk⟩
      rw [rectSigmaMatrix_mulVec_single_of_lt σ hk, mulVec_smul, Matrix.mulVec_single_one Um _]
      exact (hcol_red s).2.1
    · rw [rectSigmaMatrix_mulVec_single_of_le σ (not_lt.mp hk), mulVec_zero,
        htail_v k (not_lt.mp hk)]
  exact ⟨fun k ↦ ⟨hvJ k, hvS k⟩, huJS, U, V, rfl, rfl, hcol_red, htail_v, htail_u, hSVD⟩

/-- **Full unitary SVD of any shifted Fourier submatrix `B = shiftedFourierWindow N p q j0 k0`
(Section 1.1 `\label{eq:B}` and full SVD completion)**: obtained directly from
`exists_full_prolate_svd` via the unitary phase shifts `ωs • D_p ^ k0` and `D_q ^ (-j0)`. -/
theorem exists_full_shiftedFourierWindow_svd {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    (j0 k0 : ℕ) :
    let σ := fun k ↦ (toEuclideanLin (shiftedFourierWindow N p q j0 k0)).singularValues k
    ∃ (U_B : Matrix.unitaryGroup (Fin p) ℂ) (V_B : Matrix.unitaryGroup (Fin q) ℂ),
      shiftedFourierWindow N p q j0 k0 =
        (U_B : Matrix (Fin p) (Fin p) ℂ) * rectSigmaMatrix p q σ *
          (V_B : Matrix (Fin q) (Fin q) ℂ)ᴴ := by
  dsimp only
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, U₀, V₀, hU₀_eq, hV₀_eq, _, _, _, hSVD⟩ :=
    exists_full_prolate_svd hp hq (N := N)
  let ωs : ℂ := fourierTwiddle N ^ (-((j0 * k0 : ℕ) : ℤ))
  have hωs_mul : star ωs * ωs = 1 := star_fourierTwiddle_zpow_mul N _
  let Dp : Matrix (Fin p) (Fin p) ℂ := fourierDiagShift N p (k0 : ℝ)
  let Dq : Matrix (Fin q) (Fin q) ℂ := fourierDiagShift N q (-((j0 : ℝ)))
  have hUB_mem : ωs • (Dp * (U₀ : Matrix (Fin p) (Fin p) ℂ)) ∈ Matrix.unitaryGroup (Fin p) ℂ := by
    rw [unitaryGroup_iff_conjTranspose_mul_eq_one, conjTranspose_smul, conjTranspose_mul]
    dsimp only [Dp]
    rw [fourierDiagShift_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hωs_mul,
      one_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (fourierDiagShift N p (-(k0 : ℝ))),
      fourierDiagShift_neg_mul, Matrix.one_mul]
    exact (unitaryGroup_iff_conjTranspose_mul_eq_one _).mp U₀.2
  have hVB_mem : Dq * (V₀ : Matrix (Fin q) (Fin q) ℂ) ∈ Matrix.unitaryGroup (Fin q) ℂ := by
    rw [unitaryGroup_iff_conjTranspose_mul_eq_one, conjTranspose_mul]
    dsimp only [Dq]
    rw [fourierDiagShift_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (fourierDiagShift N q (-(-(j0 : ℝ)))), neg_neg,
      fourierDiagShift_mul_neg, Matrix.one_mul]
    exact (unitaryGroup_iff_conjTranspose_mul_eq_one _).mp V₀.2
  let U_B : Matrix.unitaryGroup (Fin p) ℂ :=
    ⟨ωs • (Dp * (U₀ : Matrix (Fin p) (Fin p) ℂ)), hUB_mem⟩
  let V_B : Matrix.unitaryGroup (Fin q) ℂ := ⟨Dq * (V₀ : Matrix (Fin q) (Fin q) ℂ), hVB_mem⟩
  have hU_coe : (U_B : Matrix (Fin p) (Fin p) ℂ) = ωs • (Dp * (U₀ : Matrix (Fin p) (Fin p) ℂ)) :=
    rfl
  have hV_coe : (V_B : Matrix (Fin q) (Fin q) ℂ) = Dq * (V₀ : Matrix (Fin q) (Fin q) ℂ) := rfl
  refine ⟨U_B, V_B, ?_⟩
  have hDqj : fourierDiagShift N q (j0 : ℝ) = Dqᴴ := by
    dsimp only [Dq]; rw [fourierDiagShift_conjTranspose, neg_neg]
  rw [singularValues_shiftedFourierWindow_eq]
  conv_lhs =>
    rw [shiftedFourierWindow_eq N p q j0 k0, fourierDiagShift_npow, fourierDiagShift_npow,
      hSVD, hDqj, ← hU₀_eq, ← hV₀_eq]
  rw [hU_coe, hV_coe, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rfl

end ReducedAndFullSVD

end Papers.arxiv_2208_12583
