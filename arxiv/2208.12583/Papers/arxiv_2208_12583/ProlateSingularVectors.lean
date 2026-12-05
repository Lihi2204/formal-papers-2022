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

public import Papers.arxiv_2208_12583.CommutingTridiagonal

/-!
# Periodic Prolate Singular Vectors, Projection Formula, and Normalization/Ordering Errata

Formalization of Sections 2.4 and 2.5 (`fouriersub.tex` lines 181–238) of Simon Dirckx,
Daan Huybrechs, and Robbe Ongenae, *On the computation of the SVD of Fourier submatrices*
(`fouriersub.tex`), inside `namespace Papers.arxiv_2208_12583`.

We define the phase-shifted right and left singular vector maps `prolateRightSingularVec`
(`D_q ^ (-((p - 1) / 2)) *ᵥ ṽ`) and `prolateLeftSingularVec`
(`D_p ^ (((q - 1) / 2)) *ᵥ ũ`), establish their Euclidean inner-product, norm, and orthonormality
invariance, prove the full right and left singular eigenvector transfer chains from Grünbaum's
tridiagonal matrices `J(p, q)` and `J(q, p)` to `Cᴴ * C`, `C * Cᴴ`, `Aᴴ * A`, and `A * Aᴴ`,
identify the singular values `σ_k = √(λ_k(S))`, establish exact `J`- and `S`-eigenvalue matching
across `C` and `A` together with a permutation-ordered matched P-DPSS eigenbasis, formalize the
projection functional `prolateSigmaProj` (`σ̂ = uᴴ A v`) and its repaired phase
normalization, and prove concrete disproofs for both Erratum 2 (conjugate-phase error in Eq. (11))
and Erratum 3 (eigenvalue-ordering mismatch in Section 2.5).

## Main declarations

- **Shifted singular vectors and unitarity**: `prolateRightSingularVec`,
  `prolateRightSingularVec_def`, `prolateRightSingularVec_apply`,
  `star_prolateRightSingularVec_dotProduct`, `inner_prolateRightSingularVec`,
  `norm_prolateRightSingularVec`, `orthonormal_prolateRightSingularVec_iff`,
  `orthonormal_prolateRightSingularVec`, `prolateRightSingularVec_eq_zero_iff`,
  `prolateRightSingularVec_ne_zero_iff`, `prolateLeftSingularVec`, `prolateLeftSingularVec_def`,
  `prolateLeftSingularVec_apply`, `star_prolateLeftSingularVec_dotProduct`,
  `inner_prolateLeftSingularVec`, `norm_prolateLeftSingularVec`,
  `orthonormal_prolateLeftSingularVec_iff`, `orthonormal_prolateLeftSingularVec`,
  `prolateLeftSingularVec_eq_zero_iff`, `prolateLeftSingularVec_ne_zero_iff`,
  `fourierWindow_mulVec_prolateRightSingularVec`,
  `conjTranspose_fourierWindow_mulVec_prolateLeftSingularVec`.
- **Singular eigenvector chains, norms, and singular values**:
  `periodicProlateMatrix_eigenvalue_nonneg`,
  `conjTranspose_centeredFourierWindow_mul_self_mulVec_ofReal`,
  `conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec`,
  `exists_prolateRightSingularVec_chain`, `exists_prolateRightSingularVec_chain_le`,
  `norm_centeredFourierWindow_mulVec_of_periodicProlateMatrix`,
  `norm_fourierWindow_mulVec_prolateRightSingularVec`,
  `centeredFourierWindow_mul_conjTranspose_mulVec_ofReal`,
  `fourierWindow_mul_conjTranspose_mulVec_prolateLeftSingularVec`,
  `exists_prolateLeftSingularVec_chain`, `exists_prolateLeftSingularVec_chain_le`,
  `norm_conjTranspose_centeredFourierWindow_mulVec_of_periodicProlateMatrix`,
  `norm_conjTranspose_fourierWindow_mulVec_prolateLeftSingularVec`,
  `singularValues_fourierWindow_eq_sqrt_eigenvalues₀`,
  `singularValues_centeredFourierWindow_eq_sqrt_eigenvalues₀`,
  `singularValues_fourierWindow_eq_sqrt_eigenvalues₀_swap`,
  `singularValues_centeredFourierWindow_eq_sqrt_eigenvalues₀_swap`.
- **Spectral matching, ordered P-DPSS eigenbasis, projection, and Errata 2 & 3 disproofs**:
  `exists_matched_prolateLeftSingularVec_of_pos`, `exists_ordered_prolateSingularVec_eigenbasis`,
  `prolateSigmaProj`, `prolateSigmaProj_def`, `prolateSigmaProj_apply`, `prolateSigmaProj_eq_inner`,
  `prolateSigmaProj_smul_left`, `prolateSigmaProj_smul_right`,
  `fourierWindow_mulVec_eq_prolateSigmaProj_smul_of_matched`, `norm_prolateSigmaProj_of_matched`,
  `prolateSigmaProj_matched_and_repaired_normalization`,
  `prolateSigmaProj_source_normalization_eq`,
  `prolateSigmaProj_source_normalization_eq_norm_iff_im_eq_zero`,
  `prolateSigmaProj_source_normalization_ne_of_im_ne_zero`,
  `erratum_normalization_three_two_two_disproof`, `erratum_ordering_J_three_one_two_disproof`,
  `erratum_ordering_J_three_two_two_reversed`, `erratum_ordering_S_four_three_three_disproof`.

## Source correspondence

- `fouriersub.tex`, Section 2.4 (`fouriersub.tex:181–223`):
  `\label{eq:eigen_Jpq}`, `\label{eq:vk}` → `prolateRightSingularVec`,
  `exists_prolateRightSingularVec_chain`, `exists_prolateRightSingularVec_chain_le`,
  `norm_fourierWindow_mulVec_prolateRightSingularVec`; `\label{eq:eigen_Jqp}`,
  `\label{eq:uk}` → `prolateLeftSingularVec`, `exists_prolateLeftSingularVec_chain`,
  `exists_prolateLeftSingularVec_chain_le`,
  `norm_conjTranspose_fourierWindow_mulVec_prolateLeftSingularVec`; `σ_k = √(λ_k)` and
  intertwining across `C` (`fouriersub.tex:141, 195, 207, 215`) →
  `singularValues_fourierWindow_eq_sqrt_eigenvalues₀`,
  `singularValues_fourierWindow_eq_sqrt_eigenvalues₀_swap`,
  `exists_matched_prolateLeftSingularVec_of_pos`,
  `exists_ordered_prolateSingularVec_eigenbasis`.
- `fouriersub.tex`, Section 2.5 (`fouriersub.tex:224–238`):
  `\label{eq:sigma_projection}`, `σ_k = |σ̂_k|`, and repaired `\label{eq:normalization}` →
  `prolateSigmaProj`, `norm_prolateSigmaProj_of_matched`,
  `prolateSigmaProj_matched_and_repaired_normalization`.

## Formalization Notes

- **Erratum 2** (`fouriersub.tex`, Section 2.5, Eq. (11), line 236): because `σ̂_k = u_k^* A v_k` is
  conjugate-linear in `u_k`, `u_k ↦ (|σ̂_k| / σ̂_k) u_k` maps the projection to `σ̂_k^2 / |σ̂_k|`
  (failing whenever `σ̂_k.im ≠ 0`, witnessed at `(3, 2, 2)` by
  `erratum_normalization_three_two_two_disproof`); the sharp update is
  `u_k ↦ (σ̂_k / |σ̂_k|) u_k` (`prolateSigmaProj_matched_and_repaired_normalization`).
- **Erratum 3** (`fouriersub.tex`, Section 2.5, lines 228–237): independent decreasing-eigenvalue
  ordering of `v_k` and `u_k` fails under both `J`-ordering (`(3, 1, 2)` kernel mismatch and
  `(3, 2, 2)` order reversal) and `S`-ordering (`(4, 3, 3)` repeated-eigenvalue orthogonality);
  pairing by shared `J`-eigenvalue `μ` on `0 < l` restores exact singular matching.
-/

@[expose] public section

open scoped ComplexConjugate Matrix

namespace Papers.arxiv_2208_12583

open Matrix

/-! ### 1. Shifted Singular Vector Carriers and Unitarity -/

section ShiftedSingularVectors

private lemma star_fourierDiagShift_mulVec_dotProduct (N n : ℕ) (α : ℝ) (x y : Fin n → ℂ) :
    star (fourierDiagShift N n α *ᵥ x) ⬝ᵥ (fourierDiagShift N n α *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, fourierDiagShift_conjTranspose,
    fourierDiagShift_neg_mul, one_mulVec]

private lemma star_ofReal_comp_dotProduct {n : ℕ} (u v : Fin n → ℝ) :
    star (Complex.ofReal ∘ u) ⬝ᵥ (Complex.ofReal ∘ v) = ((star u ⬝ᵥ v : ℝ) : ℂ) := by
  simp [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma inner_toLp_complex_eq_dotProduct {n : ℕ} (x y : Fin n → ℂ) :
    inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n)) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [RCLike.inner_apply, Pi.star_apply, RCLike.star_def, mul_comm]

private lemma inner_toLp_real_eq_dotProduct {n : ℕ} (x y : Fin n → ℝ) :
    inner ℝ (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin n)) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma norm_toLp_of_dotProduct_eq {n : ℕ} (w : Fin n → ℂ) (u : Fin n → ℝ)
    (hdot : star w ⬝ᵥ w = ((star u ⬝ᵥ u : ℝ) : ℂ)) :
    ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← real_inner_self_eq_norm_sq,
    inner_toLp_complex_eq_dotProduct, inner_toLp_real_eq_dotProduct, hdot]
  simp

/-- Phase-shifted right singular vector `D_q ^ (-((p - 1) / 2)) *ᵥ (Complex.ofReal ∘ vtilde)`
associated with a real prolate eigenvector `vtilde : Fin q → ℝ`. -/
noncomputable def prolateRightSingularVec (N p q : ℕ) (vtilde : Fin q → ℝ) : Fin q → ℂ :=
  fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *ᵥ (Complex.ofReal ∘ vtilde)

/-- Definitional expansion of `prolateRightSingularVec`. -/
theorem prolateRightSingularVec_def (N p q : ℕ) (vtilde : Fin q → ℝ) :
    prolateRightSingularVec N p q vtilde =
      fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *ᵥ (Complex.ofReal ∘ vtilde) :=
  rfl

/-- Coordinate evaluation of `prolateRightSingularVec`. -/
@[simp, grind =]
theorem prolateRightSingularVec_apply (N p q : ℕ) (vtilde : Fin q → ℝ) (k : Fin q) :
    prolateRightSingularVec N p q vtilde k =
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (((p : ℂ) - 1) / 2) / (N : ℂ)) *
        (vtilde k : ℂ) := by
  rw [prolateRightSingularVec_def, fourierDiagShift_def, mulVec_diagonal, Function.comp_apply]
  congr 2; push_cast; ring

/-- `prolateRightSingularVec` preserves Hermitian dot products of real vectors. -/
@[simp]
theorem star_prolateRightSingularVec_dotProduct (N p q : ℕ) (u v : Fin q → ℝ) :
    star (prolateRightSingularVec N p q u) ⬝ᵥ prolateRightSingularVec N p q v =
      ((star u ⬝ᵥ v : ℝ) : ℂ) := by
  rw [prolateRightSingularVec_def, prolateRightSingularVec_def,
    star_fourierDiagShift_mulVec_dotProduct, star_ofReal_comp_dotProduct]

/-- `prolateRightSingularVec` preserves `EuclideanSpace` inner products. -/
theorem inner_prolateRightSingularVec (N p q : ℕ) (u v : Fin q → ℝ) :
    inner ℂ (WithLp.toLp 2 (prolateRightSingularVec N p q u) : EuclideanSpace ℂ (Fin q))
        (WithLp.toLp 2 (prolateRightSingularVec N p q v)) =
      ((inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin q)) (WithLp.toLp 2 v) : ℝ) : ℂ) := by
  rw [inner_toLp_complex_eq_dotProduct, inner_toLp_real_eq_dotProduct,
    star_prolateRightSingularVec_dotProduct]

/-- `prolateRightSingularVec` preserves `EuclideanSpace` norms. -/
@[simp]
theorem norm_prolateRightSingularVec (N p q : ℕ) (vtilde : Fin q → ℝ) :
    ‖(WithLp.toLp 2 (prolateRightSingularVec N p q vtilde) : EuclideanSpace ℂ (Fin q))‖ =
      ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ :=
  norm_toLp_of_dotProduct_eq _ _ (star_prolateRightSingularVec_dotProduct N p q vtilde vtilde)

/-- `prolateRightSingularVec` preserves orthonormality of arbitrary vector families. -/
theorem orthonormal_prolateRightSingularVec_iff {ι : Type*} (N p q : ℕ) (v : ι → Fin q → ℝ) :
    Orthonormal ℂ
        (fun i ↦ (WithLp.toLp 2 (prolateRightSingularVec N p q (v i)) : EuclideanSpace ℂ (Fin q))) ↔
      Orthonormal ℝ (fun i ↦ (WithLp.toLp 2 (v i) : EuclideanSpace ℝ (Fin q))) := by
  classical
  simp only [orthonormal_iff_ite, inner_prolateRightSingularVec]
  exact forall₂_congr fun _ _ ↦ by split_ifs <;> simp [← Complex.ofReal_one, ← Complex.ofReal_zero]

/-- Forward direction of `orthonormal_prolateRightSingularVec_iff`. -/
theorem orthonormal_prolateRightSingularVec {ι : Type*} (N p q : ℕ) {v : ι → Fin q → ℝ}
    (hv : Orthonormal ℝ fun i ↦ (WithLp.toLp 2 (v i) : EuclideanSpace ℝ (Fin q))) :
    Orthonormal ℂ
      fun i ↦ (WithLp.toLp 2 (prolateRightSingularVec N p q (v i)) : EuclideanSpace ℂ (Fin q)) :=
  (orthonormal_prolateRightSingularVec_iff N p q v).mpr hv

/-- `prolateRightSingularVec N p q vtilde` vanishes if and only if `vtilde = 0`. -/
@[simp, grind =]
theorem prolateRightSingularVec_eq_zero_iff {N p q : ℕ} {vtilde : Fin q → ℝ} :
    prolateRightSingularVec N p q vtilde = 0 ↔ vtilde = 0 := by
  refine ⟨fun h ↦ funext fun k ↦ ?_, fun h ↦ by subst h; ext; simp⟩
  have hk := congrFun h k
  rwa [prolateRightSingularVec_apply, Pi.zero_apply, mul_eq_zero_iff_left (Complex.exp_ne_zero _),
    Complex.ofReal_eq_zero] at hk

/-- `prolateRightSingularVec N p q vtilde` is nonzero if and only if `vtilde` is nonzero. -/
theorem prolateRightSingularVec_ne_zero_iff {N p q : ℕ} {vtilde : Fin q → ℝ} :
    prolateRightSingularVec N p q vtilde ≠ 0 ↔ vtilde ≠ 0 :=
  not_congr prolateRightSingularVec_eq_zero_iff

/-- Phase-shifted left singular vector `D_p ^ (((q - 1) / 2)) *ᵥ (Complex.ofReal ∘ utilde)`
associated with a real prolate eigenvector `utilde : Fin p → ℝ`. -/
noncomputable def prolateLeftSingularVec (N p q : ℕ) (utilde : Fin p → ℝ) : Fin p → ℂ :=
  fourierDiagShift N p (((q : ℝ) - 1) / 2) *ᵥ (Complex.ofReal ∘ utilde)

/-- Definitional expansion of `prolateLeftSingularVec`. -/
theorem prolateLeftSingularVec_def (N p q : ℕ) (utilde : Fin p → ℝ) :
    prolateLeftSingularVec N p q utilde =
      fourierDiagShift N p (((q : ℝ) - 1) / 2) *ᵥ (Complex.ofReal ∘ utilde) := rfl

/-- Coordinate evaluation of `prolateLeftSingularVec`. -/
@[simp, grind =]
theorem prolateLeftSingularVec_apply (N p q : ℕ) (utilde : Fin p → ℝ) (j : Fin p) :
    prolateLeftSingularVec N p q utilde j =
      Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (((q : ℂ) - 1) / 2) / (N : ℂ)) *
        (utilde j : ℂ) := by
  rw [prolateLeftSingularVec_def, fourierDiagShift_def, mulVec_diagonal, Function.comp_apply]
  congr 2; push_cast; ring

/-- `prolateLeftSingularVec` preserves Hermitian dot products of real vectors. -/
@[simp]
theorem star_prolateLeftSingularVec_dotProduct (N p q : ℕ) (u v : Fin p → ℝ) :
    star (prolateLeftSingularVec N p q u) ⬝ᵥ prolateLeftSingularVec N p q v =
      ((star u ⬝ᵥ v : ℝ) : ℂ) := by
  rw [prolateLeftSingularVec_def, prolateLeftSingularVec_def,
    star_fourierDiagShift_mulVec_dotProduct, star_ofReal_comp_dotProduct]

/-- `prolateLeftSingularVec` preserves `EuclideanSpace` inner products. -/
theorem inner_prolateLeftSingularVec (N p q : ℕ) (u v : Fin p → ℝ) :
    inner ℂ (WithLp.toLp 2 (prolateLeftSingularVec N p q u) : EuclideanSpace ℂ (Fin p))
        (WithLp.toLp 2 (prolateLeftSingularVec N p q v)) =
      ((inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin p)) (WithLp.toLp 2 v) : ℝ) : ℂ) := by
  rw [inner_toLp_complex_eq_dotProduct, inner_toLp_real_eq_dotProduct,
    star_prolateLeftSingularVec_dotProduct]

/-- `prolateLeftSingularVec` preserves `EuclideanSpace` norms. -/
@[simp]
theorem norm_prolateLeftSingularVec (N p q : ℕ) (utilde : Fin p → ℝ) :
    ‖(WithLp.toLp 2 (prolateLeftSingularVec N p q utilde) : EuclideanSpace ℂ (Fin p))‖ =
      ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ :=
  norm_toLp_of_dotProduct_eq _ _ (star_prolateLeftSingularVec_dotProduct N p q utilde utilde)

/-- `prolateLeftSingularVec` preserves orthonormality of arbitrary vector families. -/
theorem orthonormal_prolateLeftSingularVec_iff {ι : Type*} (N p q : ℕ) (u : ι → Fin p → ℝ) :
    Orthonormal ℂ
        (fun i ↦ (WithLp.toLp 2 (prolateLeftSingularVec N p q (u i)) : EuclideanSpace ℂ (Fin p))) ↔
      Orthonormal ℝ (fun i ↦ (WithLp.toLp 2 (u i) : EuclideanSpace ℝ (Fin p))) := by
  classical
  simp only [orthonormal_iff_ite, inner_prolateLeftSingularVec]
  exact forall₂_congr fun _ _ ↦ by split_ifs <;> simp [← Complex.ofReal_one, ← Complex.ofReal_zero]

/-- Forward direction of `orthonormal_prolateLeftSingularVec_iff`. -/
theorem orthonormal_prolateLeftSingularVec {ι : Type*} (N p q : ℕ) {u : ι → Fin p → ℝ}
    (hu : Orthonormal ℝ fun i ↦ (WithLp.toLp 2 (u i) : EuclideanSpace ℝ (Fin p))) :
    Orthonormal ℂ
      fun i ↦ (WithLp.toLp 2 (prolateLeftSingularVec N p q (u i)) : EuclideanSpace ℂ (Fin p)) :=
  (orthonormal_prolateLeftSingularVec_iff N p q u).mpr hu

/-- `prolateLeftSingularVec N p q utilde` vanishes if and only if `utilde = 0`. -/
@[simp, grind =]
theorem prolateLeftSingularVec_eq_zero_iff {N p q : ℕ} {utilde : Fin p → ℝ} :
    prolateLeftSingularVec N p q utilde = 0 ↔ utilde = 0 := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h ↦ by subst h; ext; simp⟩
  have hj := congrFun h j
  rwa [prolateLeftSingularVec_apply, Pi.zero_apply, mul_eq_zero_iff_left (Complex.exp_ne_zero _),
    Complex.ofReal_eq_zero] at hj

/-- `prolateLeftSingularVec N p q utilde` is nonzero if and only if `utilde` is nonzero. -/
theorem prolateLeftSingularVec_ne_zero_iff {N p q : ℕ} {utilde : Fin p → ℝ} :
    prolateLeftSingularVec N p q utilde ≠ 0 ↔ utilde ≠ 0 :=
  not_congr prolateLeftSingularVec_eq_zero_iff

/-- Action of `fourierWindow N p q` on `prolateRightSingularVec N p q vtilde` in terms of
`centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)`. -/
theorem fourierWindow_mulVec_prolateRightSingularVec (N p q : ℕ) (vtilde : Fin q → ℝ) :
    fourierWindow N p q *ᵥ prolateRightSingularVec N p q vtilde =
      Complex.exp
          (2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) •
        (fourierDiagShift N p (((q : ℝ) - 1) / 2) *ᵥ
          (centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde))) := by
  rw [prolateRightSingularVec_def, fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift,
    smul_mulVec, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, fourierDiagShift_mul_neg,
    Matrix.mul_one, ← mulVec_mulVec]

/-- Action of `(fourierWindow N p q)ᴴ` on `prolateLeftSingularVec N p q utilde` in terms of
`(centeredFourierWindow N p q)ᴴ *ᵥ (Complex.ofReal ∘ utilde)`. -/
theorem conjTranspose_fourierWindow_mulVec_prolateLeftSingularVec (N p q : ℕ)
    (utilde : Fin p → ℝ) :
    (fourierWindow N p q)ᴴ *ᵥ prolateLeftSingularVec N p q utilde =
      Complex.exp
          (-2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) •
        (fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *ᵥ
          ((centeredFourierWindow N p q)ᴴ *ᵥ (Complex.ofReal ∘ utilde))) := by
  rw [prolateLeftSingularVec_def, fourierWindow_eq_shift_mul_centeredFourierWindow_mul_shift,
    conjTranspose_smul, smul_mulVec, conjTranspose_mul, conjTranspose_mul,
    fourierDiagShift_conjTranspose, fourierDiagShift_conjTranspose, mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, fourierDiagShift_neg_mul, Matrix.mul_one, ← mulVec_mulVec]
  congr 2
  rw [RCLike.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_sub, map_ofNat, map_one, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_natCast]
  ring

end ShiftedSingularVectors

/-! ### 2. Singular Eigenvector Chains, Norm Identities, and Singular Value Identification -/

section SingularEigenvectorChains

private lemma map_ofReal_mulVec {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v) = Complex.ofReal ∘ (M *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma map_ofReal_mulVec_eq_smul {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {l : ℝ}
    {v : Fin n → ℝ} (hv : M *ᵥ v = l • v) :
    (M.map Complex.ofReal) *ᵥ (Complex.ofReal ∘ v) = (l : ℂ) • (Complex.ofReal ∘ v) := by
  rw [map_ofReal_mulVec, hv]; ext i; simp

private lemma norm_exp_two_pi_I_mul_real (N : ℕ) (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * (r : ℂ) / (N : ℂ) =
    ((2 * Real.pi * r / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_fourierDiagShift_mulVec (N n : ℕ) (α : ℝ) (w : Fin n → ℂ) :
    ‖(WithLp.toLp 2 (fourierDiagShift N n α *ᵥ w) : EuclideanSpace ℂ (Fin n))‖ =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin n))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
    inner_toLp_complex_eq_dotProduct, inner_toLp_complex_eq_dotProduct,
    star_fourierDiagShift_mulVec_dotProduct]

/-- Every nonzero real eigenvector of `periodicProlateMatrix N p q` has nonnegative eigenvalue when
`N ≠ 0` and `q ≤ N`. -/
theorem periodicProlateMatrix_eigenvalue_nonneg {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N)
    {l : ℝ} {v : Fin q → ℝ} (hv0 : v ≠ 0) (hv : periodicProlateMatrix N p q *ᵥ v = l • v) :
    0 ≤ l := by
  have hpsd := (posSemidef_periodicProlateMatrix p hq).re_dotProduct_nonneg v
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  have hdot_pos : 0 < star v ⬝ᵥ v :=
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  rw [hv, dotProduct_smul, smul_eq_mul, RCLike.re_to_real] at hpsd
  exact nonneg_of_mul_nonneg_left hpsd hdot_pos

/-- If `periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde` (`N ≠ 0`, `q ≤ N`), then
`Complex.ofReal ∘ vtilde` is an `(l : ℂ)`-eigenvector of `Cᴴ * C`. -/
theorem conjTranspose_centeredFourierWindow_mul_self_mulVec_ofReal {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) {l : ℝ} {vtilde : Fin q → ℝ}
    (hv : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    ((centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q) *ᵥ
        (Complex.ofReal ∘ vtilde) =
      (l : ℂ) • (Complex.ofReal ∘ vtilde) := by
  rw [conjTranspose_centeredFourierWindow_mul_self p hq]
  exact map_ofReal_mulVec_eq_smul hv

/-- If `periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde` (`N ≠ 0`, `q ≤ N`), then
`prolateRightSingularVec N p q vtilde` is an `(l : ℂ)`-eigenvector of `Aᴴ * A`. -/
theorem conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec {N q : ℕ} (p : ℕ)
    [NeZero N] (hq : q ≤ N) {l : ℝ} {vtilde : Fin q → ℝ}
    (hv : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ prolateRightSingularVec N p q vtilde =
      (l : ℂ) • prolateRightSingularVec N p q vtilde := by
  rw [prolateRightSingularVec_def]
  exact conjTranspose_fourierWindow_mul_self_mulVec_of_periodicProlateMatrix p hq
    (map_ofReal_mulVec_eq_smul hv)

/-- Right singular eigenvector transfer chain: when `N ≠ 0` and `q ≤ N`, every nonzero real
eigenvector `vtilde` of `prolateTridiag N p q` has a nonnegative `periodicProlateMatrix N p q`
eigenvalue `l ≥ 0` that simultaneously governs `Cᴴ * C` on `Complex.ofReal ∘ vtilde` and `Aᴴ * A`
on `prolateRightSingularVec N p q vtilde`. -/
theorem exists_prolateRightSingularVec_chain {N q : ℕ} (p : ℕ) [NeZero N] (hq : q ≤ N)
    {μ : ℝ} {vtilde : Fin q → ℝ} (hv0 : vtilde ≠ 0)
    (hv : prolateTridiag N p q *ᵥ vtilde = μ • vtilde) :
    ∃ l : ℝ, 0 ≤ l ∧
      periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde ∧
      ((centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q) *ᵥ
          (Complex.ofReal ∘ vtilde) = (l : ℂ) • (Complex.ofReal ∘ vtilde) ∧
      ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ prolateRightSingularVec N p q vtilde =
        (l : ℂ) • prolateRightSingularVec N p q vtilde := by
  obtain ⟨l, hl⟩ := exists_smul_periodicProlateMatrix_of_prolateTridiag p hq hv0 hv
  exact ⟨l, periodicProlateMatrix_eigenvalue_nonneg p hq hv0 hl, hl,
    conjTranspose_centeredFourierWindow_mul_self_mulVec_ofReal p hq hl,
    conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq hl⟩

/-- Right singular eigenvector transfer chain with upper bound `l ≤ N` when `p ≤ N` and `q ≤ N`. -/
theorem exists_prolateRightSingularVec_chain_le {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {μ : ℝ} {vtilde : Fin q → ℝ} (hv0 : vtilde ≠ 0)
    (hv : prolateTridiag N p q *ᵥ vtilde = μ • vtilde) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ (N : ℝ) ∧
      periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde ∧
      ((centeredFourierWindow N p q)ᴴ * centeredFourierWindow N p q) *ᵥ
          (Complex.ofReal ∘ vtilde) = (l : ℂ) • (Complex.ofReal ∘ vtilde) ∧
      ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ prolateRightSingularVec N p q vtilde =
        (l : ℂ) • prolateRightSingularVec N p q vtilde := by
  obtain ⟨l, h0, hle, hl⟩ :=
    exists_nonneg_le_smul_periodicProlateMatrix_of_prolateTridiag hp hq hv0 hv
  exact ⟨l, h0, hle, hl, conjTranspose_centeredFourierWindow_mul_self_mulVec_ofReal p hq hl,
    conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq hl⟩

/-- Euclidean norm of `centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)` on an
`l`-eigenvector of `periodicProlateMatrix N p q`: `‖C *ᵥ ṽ‖ = √l * ‖ṽ‖` whenever `0 ≤ l`,
`N ≠ 0`, and `q ≤ N`. -/
theorem norm_centeredFourierWindow_mulVec_of_periodicProlateMatrix {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) {l : ℝ} (hl : 0 ≤ l) {vtilde : Fin q → ℝ}
    (hv : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    ‖toEuclideanLin (centeredFourierWindow N p q)
        (WithLp.toLp 2 (Complex.ofReal ∘ vtilde))‖ =
      Real.sqrt l * ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg l) (norm_nonneg _))).mp ?_
  have hsq := centeredFourierWindow_mulVec_norm_sq_of_periodicProlateMatrix p hq hv
  let w := centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)
  have hL : ‖toEuclideanLin (centeredFourierWindow N p q)
        (WithLp.toLp 2 (Complex.ofReal ∘ vtilde))‖ ^ 2 = RCLike.re (star w ⬝ᵥ w) := by
    change ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin p))‖ ^ 2 = RCLike.re (star w ⬝ᵥ w)
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_toLp_complex_eq_dotProduct]
  have hR : ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ ^ 2 = star vtilde ⬝ᵥ vtilde := by
    rw [← real_inner_self_eq_norm_sq, inner_toLp_real_eq_dotProduct]
  rw [hL, mul_pow, Real.sq_sqrt hl, hR, hsq, ← Complex.ofReal_mul]
  simp

/-- Euclidean norm of `fourierWindow N p q` applied to `prolateRightSingularVec N p q vtilde`:
`‖A *ᵥ v‖ = √l * ‖ṽ‖` whenever `0 ≤ l`, `N ≠ 0`, and `q ≤ N`. -/
theorem norm_fourierWindow_mulVec_prolateRightSingularVec {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) {l : ℝ} (hl : 0 ≤ l) {vtilde : Fin q → ℝ}
    (hv : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    ‖toEuclideanLin (fourierWindow N p q)
        (WithLp.toLp 2 (prolateRightSingularVec N p q vtilde))‖ =
      Real.sqrt l * ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ := by
  let w := centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)
  have hA : toEuclideanLin (fourierWindow N p q)
      (WithLp.toLp 2 (prolateRightSingularVec N p q vtilde)) =
      Complex.exp
          (2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) •
        (WithLp.toLp 2 (fourierDiagShift N p (((q : ℝ) - 1) / 2) *ᵥ w) :
          EuclideanSpace ℂ (Fin p)) :=
    WithLp.ofLp_injective 2 (fourierWindow_mulVec_prolateRightSingularVec N p q vtilde)
  have hphase := norm_exp_two_pi_I_mul_real N ((((p : ℝ) - 1) / 2) * (((q : ℝ) - 1) / 2))
  push_cast at hphase
  rw [hA, norm_smul, hphase, one_mul, norm_fourierDiagShift_mulVec]
  exact norm_centeredFourierWindow_mulVec_of_periodicProlateMatrix p hq hl hv

/-- If `periodicProlateMatrix N q p *ᵥ utilde = l • utilde` (`N ≠ 0`, `p ≤ N`), then
`Complex.ofReal ∘ utilde` is an `(l : ℂ)`-eigenvector of `C * Cᴴ`. -/
theorem centeredFourierWindow_mul_conjTranspose_mulVec_ofReal {N p : ℕ} (q : ℕ) [NeZero N]
    (hp : p ≤ N) {l : ℝ} {utilde : Fin p → ℝ}
    (hu : periodicProlateMatrix N q p *ᵥ utilde = l • utilde) :
    (centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ) *ᵥ
        (Complex.ofReal ∘ utilde) = (l : ℂ) • (Complex.ofReal ∘ utilde) :=
  centeredFourierWindow_mul_conjTranspose q hp ▸ map_ofReal_mulVec_eq_smul hu

/-- If `periodicProlateMatrix N q p *ᵥ utilde = l • utilde` (`N ≠ 0`, `p ≤ N`), then
`prolateLeftSingularVec N p q utilde` is an `(l : ℂ)`-eigenvector of `A * Aᴴ`. -/
theorem fourierWindow_mul_conjTranspose_mulVec_prolateLeftSingularVec {N p : ℕ} (q : ℕ)
    [NeZero N] (hp : p ≤ N) {l : ℝ} {utilde : Fin p → ℝ}
    (hu : periodicProlateMatrix N q p *ᵥ utilde = l • utilde) :
    (fourierWindow N p q * (fourierWindow N p q)ᴴ) *ᵥ prolateLeftSingularVec N p q utilde =
      (l : ℂ) • prolateLeftSingularVec N p q utilde :=
  fourierWindow_mul_conjTranspose_mulVec_of_periodicProlateMatrix q hp
    (map_ofReal_mulVec_eq_smul hu)

/-- Left singular eigenvector transfer chain: when `N ≠ 0` and `p ≤ N`, every nonzero real
eigenvector `utilde` of `prolateTridiag N q p` has a nonnegative `periodicProlateMatrix N q p`
eigenvalue `l ≥ 0` that simultaneously governs `C * Cᴴ` on `Complex.ofReal ∘ utilde` and `A * Aᴴ`
on `prolateLeftSingularVec N p q utilde`. -/
theorem exists_prolateLeftSingularVec_chain {N p : ℕ} (q : ℕ) [NeZero N] (hp : p ≤ N)
    {μ : ℝ} {utilde : Fin p → ℝ} (hu0 : utilde ≠ 0)
    (hu : prolateTridiag N q p *ᵥ utilde = μ • utilde) :
    ∃ l : ℝ, 0 ≤ l ∧
      periodicProlateMatrix N q p *ᵥ utilde = l • utilde ∧
      (centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ) *ᵥ
          (Complex.ofReal ∘ utilde) = (l : ℂ) • (Complex.ofReal ∘ utilde) ∧
      (fourierWindow N p q * (fourierWindow N p q)ᴴ) *ᵥ prolateLeftSingularVec N p q utilde =
        (l : ℂ) • prolateLeftSingularVec N p q utilde := by
  obtain ⟨l, hl⟩ := exists_smul_periodicProlateMatrix_of_prolateTridiag q hp hu0 hu
  exact ⟨l, periodicProlateMatrix_eigenvalue_nonneg q hp hu0 hl, hl,
    centeredFourierWindow_mul_conjTranspose_mulVec_ofReal q hp hl,
    fourierWindow_mul_conjTranspose_mulVec_prolateLeftSingularVec q hp hl⟩

/-- Left singular eigenvector transfer chain with upper bound `l ≤ N` when `p ≤ N` and `q ≤ N`. -/
theorem exists_prolateLeftSingularVec_chain_le {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {μ : ℝ} {utilde : Fin p → ℝ} (hu0 : utilde ≠ 0)
    (hu : prolateTridiag N q p *ᵥ utilde = μ • utilde) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ (N : ℝ) ∧
      periodicProlateMatrix N q p *ᵥ utilde = l • utilde ∧
      (centeredFourierWindow N p q * (centeredFourierWindow N p q)ᴴ) *ᵥ
          (Complex.ofReal ∘ utilde) = (l : ℂ) • (Complex.ofReal ∘ utilde) ∧
      (fourierWindow N p q * (fourierWindow N p q)ᴴ) *ᵥ prolateLeftSingularVec N p q utilde =
        (l : ℂ) • prolateLeftSingularVec N p q utilde := by
  obtain ⟨l, h0, hle, hl⟩ :=
    exists_nonneg_le_smul_periodicProlateMatrix_of_prolateTridiag hq hp hu0 hu
  exact ⟨l, h0, hle, hl, centeredFourierWindow_mul_conjTranspose_mulVec_ofReal q hp hl,
    fourierWindow_mul_conjTranspose_mulVec_prolateLeftSingularVec q hp hl⟩

/-- Euclidean norm of `(centeredFourierWindow N p q)ᴴ *ᵥ (Complex.ofReal ∘ utilde)` on an
`l`-eigenvector of `periodicProlateMatrix N q p`: `‖Cᴴ *ᵥ ũ‖ = √l * ‖ũ‖` whenever `0 ≤ l`,
`N ≠ 0`, and `p ≤ N`. -/
theorem norm_conjTranspose_centeredFourierWindow_mulVec_of_periodicProlateMatrix {N p : ℕ}
    (q : ℕ) [NeZero N] (hp : p ≤ N) {l : ℝ} (hl : 0 ≤ l) {utilde : Fin p → ℝ}
    (hu : periodicProlateMatrix N q p *ᵥ utilde = l • utilde) :
    ‖toEuclideanLin (centeredFourierWindow N p q)ᴴ
        (WithLp.toLp 2 (Complex.ofReal ∘ utilde))‖ =
      Real.sqrt l * ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ := by
  let z := centeredFourierWindow N q p *ᵥ (Complex.ofReal ∘ utilde)
  have hvec : (centeredFourierWindow N p q)ᴴ *ᵥ (Complex.ofReal ∘ utilde) = star z := by
    ext k
    simp only [z, Matrix.mulVec, dotProduct, Pi.star_apply, map_sum, map_mul, conjTranspose_apply,
      ← transpose_centeredFourierWindow N q p, transpose_apply, Function.comp_apply,
      RCLike.star_def, Complex.conj_ofReal]
  have hnorm_conj : ‖toEuclideanLin (centeredFourierWindow N p q)ᴴ
      (WithLp.toLp 2 (Complex.ofReal ∘ utilde))‖ =
      ‖toEuclideanLin (centeredFourierWindow N q p) (WithLp.toLp 2 (Complex.ofReal ∘ utilde))‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(WithLp.toLp 2 ((centeredFourierWindow N p q)ᴴ *ᵥ (Complex.ofReal ∘ utilde)) :
        EuclideanSpace ℂ (Fin q))‖ ^ 2 = ‖(WithLp.toLp 2 z : EuclideanSpace ℂ (Fin q))‖ ^ 2
    rw [hvec, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_toLp_complex_eq_dotProduct, inner_toLp_complex_eq_dotProduct, star_star]
    congr 1; simp [dotProduct, mul_comm]
  rw [hnorm_conj]
  exact norm_centeredFourierWindow_mulVec_of_periodicProlateMatrix q hp hl hu

/-- Euclidean norm of `(fourierWindow N p q)ᴴ` applied to `prolateLeftSingularVec N p q utilde`:
`‖Aᴴ *ᵥ u‖ = √l * ‖ũ‖` whenever `0 ≤ l`, `N ≠ 0`, and `p ≤ N`. -/
theorem norm_conjTranspose_fourierWindow_mulVec_prolateLeftSingularVec {N p : ℕ} (q : ℕ)
    [NeZero N] (hp : p ≤ N) {l : ℝ} (hl : 0 ≤ l) {utilde : Fin p → ℝ}
    (hu : periodicProlateMatrix N q p *ᵥ utilde = l • utilde) :
    ‖toEuclideanLin (fourierWindow N p q)ᴴ
        (WithLp.toLp 2 (prolateLeftSingularVec N p q utilde))‖ =
      Real.sqrt l * ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ := by
  let w := (centeredFourierWindow N p q)ᴴ *ᵥ (Complex.ofReal ∘ utilde)
  have hA : toEuclideanLin (fourierWindow N p q)ᴴ
      (WithLp.toLp 2 (prolateLeftSingularVec N p q utilde)) =
      Complex.exp
          (-2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ)) •
        (WithLp.toLp 2 (fourierDiagShift N q (-(((p : ℝ) - 1) / 2)) *ᵥ w) :
          EuclideanSpace ℂ (Fin q)) :=
    WithLp.ofLp_injective 2 (conjTranspose_fourierWindow_mulVec_prolateLeftSingularVec N p q utilde)
  have hr := norm_exp_two_pi_I_mul_real N (-((((p : ℝ) - 1) / 2) * (((q : ℝ) - 1) / 2)))
  push_cast at hr
  have hphase : ‖Complex.exp
      (-2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ))‖ = 1 := by
    simpa [neg_mul] using hr
  rw [hA, norm_smul, hphase, one_mul, norm_fourierDiagShift_mulVec]
  exact norm_conjTranspose_centeredFourierWindow_mulVec_of_periodicProlateMatrix q hp hl hu

/-- For `N ≠ 0` and `q ≤ N`, the `k`-th singular value of `fourierWindow N p q` equals the square
root of the `k`-th sorted eigenvalue of `periodicProlateMatrix N p q`. -/
theorem singularValues_fourierWindow_eq_sqrt_eigenvalues₀ {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) (k : Fin (Fintype.card (Fin q))) :
    (toEuclideanLin (fourierWindow N p q)).singularValues k =
      Real.sqrt ((isHermitian_periodicProlateMatrix N p q).eigenvalues₀ k) := by
  rw [eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues p hq k,
    Real.sqrt_sq ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg k)]

/-- For `N ≠ 0` and `q ≤ N`, the `k`-th singular value of `centeredFourierWindow N p q` equals the
square root of the `k`-th sorted eigenvalue of `periodicProlateMatrix N p q`. -/
theorem singularValues_centeredFourierWindow_eq_sqrt_eigenvalues₀ {N q : ℕ} (p : ℕ) [NeZero N]
    (hq : q ≤ N) (k : Fin (Fintype.card (Fin q))) :
    (toEuclideanLin (centeredFourierWindow N p q)).singularValues k =
      Real.sqrt ((isHermitian_periodicProlateMatrix N p q).eigenvalues₀ k) := by
  rw [singularValues_centeredFourierWindow_eq]
  exact singularValues_fourierWindow_eq_sqrt_eigenvalues₀ p hq k

/-- Target-Gram singular value identification: for `N ≠ 0` and `p ≤ N`, the `k`-th singular value
of `fourierWindow N p q` (`k < p`) equals the square root of the `k`-th sorted eigenvalue of
`periodicProlateMatrix N q p`. -/
theorem singularValues_fourierWindow_eq_sqrt_eigenvalues₀_swap {N p : ℕ} (q : ℕ) [NeZero N]
    (hp : p ≤ N) (k : Fin (Fintype.card (Fin p))) :
    (toEuclideanLin (fourierWindow N p q)).singularValues k =
      Real.sqrt ((isHermitian_periodicProlateMatrix N q p).eigenvalues₀ k) := by
  have hsq_eq : (isHermitian_periodicProlateMatrix N q p).eigenvalues₀ k =
      (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 := by
    rw [← singularValues_centeredFourierWindow_eq N p q]
    let C := centeredFourierWindow N p q
    have hsq := (toEuclideanLin C).sq_singularValues_eq_eigenvalues_self_comp_adjoint
      finrank_euclideanSpace k.2
    have hop : toEuclideanLin C ∘ₗ LinearMap.adjoint (toEuclideanLin C) =
        toEuclideanLin ((periodicProlateMatrix N q p).map (algebraMap ℝ ℂ)) := by
      rw [← toEuclideanLin_conjTranspose_eq_adjoint, ← toLpLin_mul_same,
        centeredFourierWindow_mul_conjTranspose q hp]; rfl
    have hS_ℂ : ((periodicProlateMatrix N q p).map (algebraMap ℝ ℂ)).IsHermitian :=
      (isHermitian_periodicProlateMatrix N q p).map_algebraMap_real
    have hcongr :
        (toEuclideanLin C).isSymmetric_self_comp_adjoint.eigenvalues finrank_euclideanSpace k =
          (isSymmetric_toEuclideanLin_iff.mpr hS_ℂ).eigenvalues finrank_euclideanSpace k :=
      congrFun (LinearMap.IsSymmetric.eigenvalues_congr hop _ _ finrank_euclideanSpace) k
    have heig : (isSymmetric_toEuclideanLin_iff.mpr hS_ℂ).eigenvalues finrank_euclideanSpace k =
        hS_ℂ.eigenvalues₀ k := rfl
    rw [hsq, hcongr, heig,
      (isHermitian_periodicProlateMatrix N q p).eigenvalues₀_map_algebraMap_real]
  rw [hsq_eq, Real.sqrt_sq ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg k)]

/-- Target-Gram singular value identification for `centeredFourierWindow N p q` when `N ≠ 0` and
`p ≤ N`. -/
theorem singularValues_centeredFourierWindow_eq_sqrt_eigenvalues₀_swap {N p : ℕ} (q : ℕ)
    [NeZero N] (hp : p ≤ N) (k : Fin (Fintype.card (Fin p))) :
    (toEuclideanLin (centeredFourierWindow N p q)).singularValues k =
      Real.sqrt ((isHermitian_periodicProlateMatrix N q p).eigenvalues₀ k) := by
  rw [singularValues_centeredFourierWindow_eq]
  exact singularValues_fourierWindow_eq_sqrt_eigenvalues₀_swap q hp k

end SingularEigenvectorChains

/-! ### 3. Spectral Matching, Intertwining via `C`, and Ordered P-DPSS Eigenbasis -/

section SpectralMatchingAndEigenbasis

private lemma exists_real_eigenvector_of_map_ofReal_mulVec {n : ℕ}
    {J : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {w : Fin n → ℂ} (hw0 : w ≠ 0)
    (hw : (J.map Complex.ofReal) *ᵥ w = (μ : ℂ) • w) :
    ∃ u₀ : Fin n → ℝ, u₀ ≠ 0 ∧ J *ᵥ u₀ = μ • u₀ := by
  let w_re : Fin n → ℝ := fun i ↦ (w i).re
  let w_im : Fin n → ℝ := fun i ↦ (w i).im
  have hre : J *ᵥ w_re = μ • w_re := funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, w_re] using congrArg Complex.re (congrFun hw i)
  have him : J *ᵥ w_im = μ • w_im := funext fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, w_im] using congrArg Complex.im (congrFun hw i)
  by_cases hre0 : w_re = 0
  · exact ⟨w_im, fun him0 ↦ hw0 (funext fun i ↦ Complex.ext (congrFun hre0 i) (congrFun him0 i)),
      him⟩
  · exact ⟨w_re, hre0, hre⟩

private lemma dotProduct_eq_zero_of_isHermitian_mulVec {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {M : Matrix (Fin n) (Fin n) 𝕜} (hM : M.IsHermitian) {μ₁ μ₂ : ℝ} (hne : μ₁ ≠ μ₂)
    {x y : Fin n → 𝕜} (hx : M *ᵥ x = (μ₁ : 𝕜) • x) (hy : M *ᵥ y = (μ₂ : 𝕜) • y) :
    star x ⬝ᵥ y = 0 := by
  have h1 : (μ₁ : 𝕜) * (star x ⬝ᵥ y) = star (M *ᵥ x) ⬝ᵥ y := by
    rw [hx, star_smul, smul_dotProduct, smul_eq_mul, RCLike.star_def, RCLike.conj_ofReal]
  have h2 : star (M *ᵥ x) ⬝ᵥ y = (μ₂ : 𝕜) * (star x ⬝ᵥ y) := by
    rw [star_mulVec, ← dotProduct_mulVec, hM.eq, hy, dotProduct_smul, smul_eq_mul]
  have hsub : ((μ₁ : 𝕜) - (μ₂ : 𝕜)) * (star x ⬝ᵥ y) = 0 := by
    rw [sub_mul, h1, h2, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left
    (sub_ne_zero.mpr fun h ↦ hne (RCLike.ofReal_inj.mp h))

private noncomputable def orthonormalBasisOfOrthonormal {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v) :
    OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
  (basisOfLinearIndependentOfCardEqFinrank' v hv.linearIndependent
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])).toOrthonormalBasis
    (by rwa [coe_basisOfLinearIndependentOfCardEqFinrank'])

private lemma orthonormalBasisOfOrthonormal_apply {n : ℕ}
    {v : Fin n → EuclideanSpace ℂ (Fin n)} (hv : Orthonormal ℂ v) (k : Fin n) :
    orthonormalBasisOfOrthonormal hv k = v k := by
  rw [orthonormalBasisOfOrthonormal, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

/-- Spectral matching and intertwining theorem: if `vtilde ≠ 0` is a real eigenvector of
`prolateTridiag N p q` with eigenvalue `μ` and of `periodicProlateMatrix N p q` with strictly
positive eigenvalue `l > 0` (`N ≠ 0`, `p ≤ N`, `q ≤ N`), then there exists a unit real eigenvector
`utilde` of `prolateTridiag N q p` with the **same** `J`-eigenvalue `μ` and **same**
`S`-eigenvalue `l`, such that `centeredFourierWindow N p q` and `fourierWindow N p q` carry `vtilde`
and `prolateRightSingularVec N p q vtilde` onto unit-phase multiples of `utilde` and
`prolateLeftSingularVec N p q utilde` scaled by `√l * ‖vtilde‖`. -/
theorem exists_matched_prolateLeftSingularVec_of_pos {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    (hq : q ≤ N) {μ l : ℝ} (hl : 0 < l) {vtilde : Fin q → ℝ} (hv0 : vtilde ≠ 0)
    (hvJ : prolateTridiag N p q *ᵥ vtilde = μ • vtilde)
    (hvS : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde) :
    ∃ utilde : Fin p → ℝ,
      ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ = 1 ∧
      prolateTridiag N q p *ᵥ utilde = μ • utilde ∧
      periodicProlateMatrix N q p *ᵥ utilde = l • utilde ∧
      (∃ α : ℂ, ‖α‖ = 1 ∧
        centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde) =
          (α * (Real.sqrt l : ℂ) *
            (‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ : ℂ)) •
            (Complex.ofReal ∘ utilde)) ∧
      (∃ β : ℂ, ‖β‖ = 1 ∧
        fourierWindow N p q *ᵥ prolateRightSingularVec N p q vtilde =
          (β * (Real.sqrt l : ℂ) *
            (‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ : ℂ)) •
            prolateLeftSingularVec N p q utilde) := by
  let w : Fin p → ℂ := centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)
  have hw0 : w ≠ 0 :=
    centeredFourierWindow_mulVec_ne_zero_of_periodicProlateMatrix_pos p hq hl hv0 hvS
  have hwJ : ((prolateTridiag N q p).map Complex.ofReal) *ᵥ w = (μ : ℂ) • w :=
    prolateTridiag_map_mulVec_centeredFourierWindow_mulVec (map_ofReal_mulVec_eq_smul hvJ)
  obtain ⟨u₀, hu₀_ne, hu₀_J⟩ := exists_real_eigenvector_of_map_ofReal_mulVec hw0 hwJ
  let u₀_lp : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 u₀
  have hu₀_norm_ne : ‖u₀_lp‖ ≠ 0 :=
    norm_ne_zero_iff.mpr fun h ↦ hu₀_ne (congrArg WithLp.ofLp h)
  let utilde : Fin p → ℝ := ‖u₀_lp‖⁻¹ • u₀
  have hu_norm : ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ = 1 := by
    change ‖‖u₀_lp‖⁻¹ • u₀_lp‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u₀_lp)),
      inv_mul_cancel₀ hu₀_norm_ne]
  have huJ : prolateTridiag N q p *ᵥ utilde = μ • utilde := by
    dsimp [utilde]; rw [mulVec_smul, hu₀_J, smul_comm]
  have huc_ne : (Complex.ofReal ∘ utilde : Fin p → ℂ) ≠ 0 := fun h0 ↦ by
    have hut : utilde = 0 := funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i)
    simp [hut] at hu_norm
  obtain ⟨c, hc_eq⟩ := exists_smul_eq_of_prolateTridiag_map_mulVec_eq_smul (K := ℂ) hp hwJ
    (map_ofReal_mulVec_eq_smul huJ) huc_ne
  have hc0 : c ≠ 0 := fun hc0 ↦ hw0 (by rw [hc_eq, hc0, zero_smul])
  have huS : periodicProlateMatrix N q p *ᵥ utilde = l • utilde := by
    have hwS := periodicProlateMatrix_mulVec_centeredFourierWindow_mulVec hp hq
      (map_ofReal_mulVec_eq_smul hvS)
    change ((periodicProlateMatrix N q p).map Complex.ofReal) *ᵥ w = (l : ℂ) • w at hwS
    rw [hc_eq, mulVec_smul, smul_smul, mul_comm (l : ℂ) c, ← smul_smul] at hwS
    have huc_S := (smul_right_inj hc0).mp hwS
    rw [map_ofReal_mulVec] at huc_S
    exact funext fun i ↦ Complex.ofReal_injective (by simpa using congrFun huc_S i)
  have hc_norm : ‖c‖ = Real.sqrt l * ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ := by
    have h1 : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin p))‖ = ‖c‖ := by
      rw [show (WithLp.toLp 2 w : EuclideanSpace ℂ (Fin p)) =
          c • (WithLp.toLp 2 (Complex.ofReal ∘ utilde) : EuclideanSpace ℂ (Fin p)) from
        WithLp.ofLp_injective 2 hc_eq, norm_smul,
        norm_toLp_of_dotProduct_eq _ _ (star_ofReal_comp_dotProduct utilde utilde), hu_norm,
        mul_one]
    rw [← h1]
    exact norm_centeredFourierWindow_mulVec_of_periodicProlateMatrix p hq hl.le hvS
  have hc_norm_ne : ((‖c‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hc0)
  let α : ℂ := c / ((‖c‖ : ℝ) : ℂ)
  have hα_norm : ‖α‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg c),
      div_self (norm_ne_zero_iff.mpr hc0)]
  have hα_mul : α * (Real.sqrt l : ℂ) *
      (‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ : ℂ) = c := by
    rw [mul_assoc, ← Complex.ofReal_mul, ← hc_norm]
    exact div_mul_cancel₀ c hc_norm_ne
  let ω : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ))
  have hω_norm : ‖ω‖ = 1 := by
    have hr := norm_exp_two_pi_I_mul_real N ((((p : ℝ) - 1) / 2) * (((q : ℝ) - 1) / 2))
    push_cast at hr; exact hr
  refine ⟨utilde, hu_norm, huJ, huS, ⟨α, hα_norm, by rw [hα_mul, ← hc_eq]⟩,
    ⟨ω * α, by rw [norm_mul, hω_norm, hα_norm, mul_one], ?_⟩⟩
  rw [fourierWindow_mulVec_prolateRightSingularVec, show centeredFourierWindow N p q *ᵥ
      (Complex.ofReal ∘ vtilde) = w from rfl, hc_eq, mulVec_smul, ← prolateLeftSingularVec_def,
    smul_smul, show ω * α * (Real.sqrt l : ℂ) *
      (‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ : ℂ) =
      ω * (α * (Real.sqrt l : ℂ) * (‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ : ℂ)) by
      ring, hα_mul]

/-- Permutation-ordered matched P-DPSS eigenbasis: for `N ≠ 0`, `p ≤ N`, and `q ≤ N`, there exists
an orthonormal eigenbasis `vtilde : Fin q → Fin q → ℝ` of `prolateTridiag N p q` (with injective
`J`-eigenvalues `μ`) ordered so that its `periodicProlateMatrix N p q` eigenvalues equal the
decreasing squared singular values `(toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2`
(positive for `k < min p q` and zero from `min p q` onward), together with an orthonormal family
`utilde : Fin (min p q) → Fin p → ℝ` of `prolateTridiag N q p` eigenvectors sharing the exact same
`J`- and `S`-eigenvalues and intertwined via `C` and `A` up to unit complex phases. -/
theorem exists_ordered_prolateSingularVec_eigenbasis {N p q : ℕ} [NeZero N] (hp : p ≤ N)
    (hq : q ≤ N) :
    ∃ (vtilde : Fin q → Fin q → ℝ) (μ : Fin q → ℝ) (utilde : Fin (min p q) → Fin p → ℝ),
      Orthonormal ℝ (fun k : Fin q ↦ (WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q))) ∧
      Function.Injective μ ∧
      (∀ k : Fin q, prolateTridiag N p q *ᵥ vtilde k = μ k • vtilde k) ∧
      (∀ k : Fin q,
        periodicProlateMatrix N p q *ᵥ vtilde k =
          ((toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) • vtilde k) ∧
      (∀ k : Fin q,
        (isHermitian_periodicProlateMatrix N p q).eigenvalues₀
            (Fin.cast (Fintype.card_fin q).symm k) =
          (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) ∧
      (∀ k : Fin q, k.1 < min p q →
        0 < (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) ∧
      (∀ k : Fin q, min p q ≤ k.1 →
        (toEuclideanLin (fourierWindow N p q)).singularValues k = 0) ∧
      Orthonormal ℝ
        (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin p))) ∧
      (∀ r : Fin (min p q),
        let k : Fin q := Fin.castLE (min_le_right p q) r
        prolateTridiag N q p *ᵥ utilde r = μ k • utilde r ∧
        periodicProlateMatrix N q p *ᵥ utilde r =
          ((toEuclideanLin (fourierWindow N p q)).singularValues r ^ 2) • utilde r ∧
        (∃ α : ℂ, ‖α‖ = 1 ∧
          centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde k) =
            (α * ((toEuclideanLin (fourierWindow N p q)).singularValues r : ℂ)) •
              (Complex.ofReal ∘ utilde r)) ∧
        (∃ β : ℂ, ‖β‖ = 1 ∧
          fourierWindow N p q *ᵥ prolateRightSingularVec N p q (vtilde k) =
            (β * ((toEuclideanLin (fourierWindow N p q)).singularValues r : ℂ)) •
              prolateLeftSingularVec N p q (utilde r))) := by
  let hJ := isHermitian_prolateTridiag N p q
  choose l₀ hl₀ using exists_smul_eigenvectorBasis_periodicProlateMatrix (N := N) p hq
  let π : Equiv.Perm (Fin q) := Tuple.sortDesc l₀
  let l : Fin q → ℝ := l₀ ∘ π
  have hl_anti : Antitone l := Tuple.antitone_sortDesc l₀
  let vtilde : Fin q → Fin q → ℝ := fun k ↦ (hJ.eigenvectorBasis (π k)).ofLp
  let μ : Fin q → ℝ := fun k ↦ hJ.eigenvalues (π k)
  have hv_lp (k : Fin q) :
      (WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q)) =
        (hJ.eigenvectorBasis.reindex π.symm) k := by
    rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  have hv_ortho :
      Orthonormal ℝ (fun k : Fin q ↦ (WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q))) := by
    simp_rw [hv_lp]; exact (hJ.eigenvectorBasis.reindex π.symm).orthonormal
  have hμ_inj : Function.Injective μ :=
    (prolateTridiag_injective_eigenvalues p hq).comp π.injective
  have hvJ (k : Fin q) : prolateTridiag N p q *ᵥ vtilde k = μ k • vtilde k :=
    hJ.mulVec_eigenvectorBasis (π k)
  have hvS_l (k : Fin q) : periodicProlateMatrix N p q *ᵥ vtilde k = l k • vtilde k := hl₀ (π k)
  let e_C : OrthonormalBasis (Fin q) ℂ (EuclideanSpace ℂ (Fin q)) :=
    orthonormalBasisOfOrthonormal (orthonormal_prolateRightSingularVec N p q hv_ortho)
  have he_C (k : Fin q) :
      (LinearMap.adjoint (toEuclideanLin (fourierWindow N p q)) ∘ₗ
          toEuclideanLin (fourierWindow N p q)) (e_C k) = (l k : ℂ) • e_C k := by
    rw [orthonormalBasisOfOrthonormal_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toLpLin_mul_same]
    exact WithLp.ofLp_injective 2
      (conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq (hvS_l k))
  have hsq_eq (k : Fin q) :
      (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 = l k :=
    (toEuclideanLin (fourierWindow N p q)).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e_C hl_anti he_C k
  have hvS (k : Fin q) :
      periodicProlateMatrix N p q *ᵥ vtilde k =
        ((toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) • vtilde k :=
    (hsq_eq k).symm ▸ hvS_l k
  have heig₀ (k : Fin q) :
      (isHermitian_periodicProlateMatrix N p q).eigenvalues₀
          (Fin.cast (Fintype.card_fin q).symm k) =
        (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 :=
    eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues p hq
      (Fin.cast (Fintype.card_fin q).symm k)
  have hpos (k : Fin q) (hk : k.1 < min p q) :
      0 < (toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2 :=
    pow_pos (singularValues_fourierWindow_pos hp hq k.1 hk) 2
  have hzero (k : Fin q) (hk : min p q ≤ k.1) :
      (toEuclideanLin (fourierWindow N p q)).singularValues k = 0 := by
    rwa [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← rank_eq_finrank_range_toEuclideanLin, rank_fourierWindow hp hq]
  have hmatch : ∀ r : Fin (min p q), ∃ u : Fin p → ℝ,
      let k : Fin q := Fin.castLE (min_le_right p q) r
      ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin p))‖ = 1 ∧
      prolateTridiag N q p *ᵥ u = μ k • u ∧
      periodicProlateMatrix N q p *ᵥ u =
        ((toEuclideanLin (fourierWindow N p q)).singularValues r ^ 2) • u ∧
      (∃ α : ℂ, ‖α‖ = 1 ∧ centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde k) =
        (α * ((toEuclideanLin (fourierWindow N p q)).singularValues r : ℂ)) •
          (Complex.ofReal ∘ u)) ∧
      (∃ β : ℂ, ‖β‖ = 1 ∧ fourierWindow N p q *ᵥ prolateRightSingularVec N p q (vtilde k) =
        (β * ((toEuclideanLin (fourierWindow N p q)).singularValues r : ℂ)) •
          prolateLeftSingularVec N p q u) := fun r ↦ by
    let k : Fin q := Fin.castLE (min_le_right p q) r
    have hkr : (k : ℕ) = (r : ℕ) := rfl
    have hk_norm : ‖(WithLp.toLp 2 (vtilde k) : EuclideanSpace ℝ (Fin q))‖ = 1 := hv_ortho.1 k
    have hk_ne : vtilde k ≠ 0 := fun h0 ↦ by simp [h0] at hk_norm
    obtain ⟨u, hu_norm, huJ, huS, hα, hβ⟩ :=
      exists_matched_prolateLeftSingularVec_of_pos hp hq (hpos k r.2) hk_ne (hvJ k) (hvS k)
    have hsqrt : Real.sqrt ((toEuclideanLin (fourierWindow N p q)).singularValues k ^ 2) =
        (toEuclideanLin (fourierWindow N p q)).singularValues r := by
      rw [Real.sqrt_sq ((toEuclideanLin (fourierWindow N p q)).singularValues_nonneg k), hkr]
    simp only [hk_norm, Complex.ofReal_one, mul_one, hsqrt] at hα hβ
    rw [hkr] at huS
    exact ⟨u, hu_norm, huJ, huS, hα, hβ⟩
  choose utilde hutilde using hmatch
  have hu_ortho :
      Orthonormal ℝ
        (fun r : Fin (min p q) ↦ (WithLp.toLp 2 (utilde r) : EuclideanSpace ℝ (Fin p))) := by
    refine orthonormal_iff_ite.mpr fun r₁ r₂ ↦ ?_
    by_cases hr : r₁ = r₂
    · subst hr; simp only [↓reduceIte, real_inner_self_eq_norm_sq, (hutilde r₁).1, one_pow]
    · simp only [hr, ↓reduceIte, inner_toLp_real_eq_dotProduct]
      have hne_μ : μ (Fin.castLE (min_le_right p q) r₁) ≠
          μ (Fin.castLE (min_le_right p q) r₂) :=
        fun h ↦ hr ((Fin.castLE_injective (min_le_right p q)) (hμ_inj h))
      exact dotProduct_eq_zero_of_isHermitian_mulVec (𝕜 := ℝ) (isHermitian_prolateTridiag N q p)
        hne_μ (hutilde r₁).2.1 (hutilde r₂).2.1
  exact ⟨vtilde, μ, utilde, hv_ortho, hμ_inj, hvJ, hvS, heig₀, hpos, hzero, hu_ortho,
    fun r ↦ (hutilde r).2⟩

end SpectralMatchingAndEigenbasis

/-! ### 4. Projection Formula and Repaired Phase Normalization -/

section ProjectionAndNormalization

/-- Singular-value projection functional `uᴴ A v = star u ⬝ᵥ (fourierWindow N p q *ᵥ v)` on
candidate left and right singular vectors. -/
noncomputable def prolateSigmaProj (N p q : ℕ) (u : Fin p → ℂ) (v : Fin q → ℂ) : ℂ :=
  star u ⬝ᵥ (fourierWindow N p q *ᵥ v)

/-- Definitional expansion of `prolateSigmaProj`. -/
theorem prolateSigmaProj_def (N p q : ℕ) :
    prolateSigmaProj N p q = fun u v ↦ star u ⬝ᵥ (fourierWindow N p q *ᵥ v) :=
  rfl

/-- Evaluation of `prolateSigmaProj` as `star u ⬝ᵥ (fourierWindow N p q *ᵥ v)`. -/
@[simp, grind =]
theorem prolateSigmaProj_apply (N p q : ℕ) (u : Fin p → ℂ) (v : Fin q → ℂ) :
    prolateSigmaProj N p q u v = star u ⬝ᵥ (fourierWindow N p q *ᵥ v) :=
  rfl

/-- `EuclideanSpace` inner-product representation of `prolateSigmaProj`:
`prolateSigmaProj N p q u v = ⟪u, A v⟫_ℂ`. -/
theorem prolateSigmaProj_eq_inner (N p q : ℕ) (u : Fin p → ℂ) (v : Fin q → ℂ) :
    prolateSigmaProj N p q u v =
      inner ℂ (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p))
        (toEuclideanLin (fourierWindow N p q) (WithLp.toLp 2 v)) := by
  rw [prolateSigmaProj_apply]
  exact (inner_toLp_complex_eq_dotProduct u (fourierWindow N p q *ᵥ v)).symm

/-- `prolateSigmaProj` is conjugate-linear (`star`-semilinear) in its left vector `u`. -/
theorem prolateSigmaProj_smul_left (N p q : ℕ) (c : ℂ) (u : Fin p → ℂ) (v : Fin q → ℂ) :
    prolateSigmaProj N p q (c • u) v = star c * prolateSigmaProj N p q u v := by
  rw [prolateSigmaProj_apply, prolateSigmaProj_apply, star_smul, smul_dotProduct, smul_eq_mul]

/-- `prolateSigmaProj` is complex-linear in its right vector `v`. -/
theorem prolateSigmaProj_smul_right (N p q : ℕ) (c : ℂ) (u : Fin p → ℂ) (v : Fin q → ℂ) :
    prolateSigmaProj N p q u (c • v) = c * prolateSigmaProj N p q u v := by
  rw [prolateSigmaProj_apply, prolateSigmaProj_apply, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- When `vtilde` and a unit vector `utilde` share the same `J`-eigenvalue `μ` (`N ≠ 0`, `p ≤ N`),
`fourierWindow N p q *ᵥ v` equals `prolateSigmaProj N p q u v • u`, where
`v = prolateRightSingularVec N p q vtilde` and `u = prolateLeftSingularVec N p q utilde`. -/
theorem fourierWindow_mulVec_eq_prolateSigmaProj_smul_of_matched {N p q : ℕ} [NeZero N]
    (hp : p ≤ N) {μ : ℝ} {vtilde : Fin q → ℝ} {utilde : Fin p → ℝ}
    (hu_norm : ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ = 1)
    (hvJ : prolateTridiag N p q *ᵥ vtilde = μ • vtilde)
    (huJ : prolateTridiag N q p *ᵥ utilde = μ • utilde) :
    let v := prolateRightSingularVec N p q vtilde
    let u := prolateLeftSingularVec N p q utilde
    fourierWindow N p q *ᵥ v = prolateSigmaProj N p q u v • u := by
  intro v u
  let w := centeredFourierWindow N p q *ᵥ (Complex.ofReal ∘ vtilde)
  have hwJ : ((prolateTridiag N q p).map Complex.ofReal) *ᵥ w = (μ : ℂ) • w :=
    prolateTridiag_map_mulVec_centeredFourierWindow_mulVec (map_ofReal_mulVec_eq_smul hvJ)
  have huc_ne : (Complex.ofReal ∘ utilde : Fin p → ℂ) ≠ 0 := fun h0 ↦ by
    have hut : utilde = 0 := funext fun i ↦ Complex.ofReal_eq_zero.mp (congrFun h0 i)
    simp [hut] at hu_norm
  obtain ⟨c, hc⟩ := exists_smul_eq_of_prolateTridiag_map_mulVec_eq_smul (K := ℂ) hp hwJ
    (map_ofReal_mulVec_eq_smul huJ) huc_ne
  let ω : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((((p : ℂ) - 1) / 2) * (((q : ℂ) - 1) / 2)) / (N : ℂ))
  have hAv : fourierWindow N p q *ᵥ v = (ω * c) • u := by
    dsimp only [v, u]
    rw [fourierWindow_mulVec_prolateRightSingularVec, show centeredFourierWindow N p q *ᵥ
        (Complex.ofReal ∘ vtilde) = w from rfl, hc, mulVec_smul, ← prolateLeftSingularVec_def,
      smul_smul]
  have hdot_u : star utilde ⬝ᵥ utilde = 1 := by
    rw [← inner_toLp_real_eq_dotProduct, real_inner_self_eq_norm_sq, hu_norm, one_pow]
  have hproj : prolateSigmaProj N p q u v = ω * c := by
    rw [prolateSigmaProj_apply, hAv, dotProduct_smul]
    dsimp only [u]
    rw [star_prolateLeftSingularVec_dotProduct, hdot_u, Complex.ofReal_one, smul_eq_mul, mul_one]
  rw [hproj, hAv]

/-- Modulus of `prolateSigmaProj` for `J`-matched unit eigenvectors: if `vtilde` and `utilde` are
unit eigenvectors of `prolateTridiag N p q` and `prolateTridiag N q p` sharing `μ` (`N ≠ 0`,
`p ≤ N`, `q ≤ N`) and `periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde`, then
`‖prolateSigmaProj N p q u v‖ = √l`. -/
theorem norm_prolateSigmaProj_of_matched {N p q : ℕ} [NeZero N] (hp : p ≤ N) (hq : q ≤ N)
    {μ l : ℝ} {vtilde : Fin q → ℝ} {utilde : Fin p → ℝ}
    (hv_norm : ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ = 1)
    (hu_norm : ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ = 1)
    (hvJ : prolateTridiag N p q *ᵥ vtilde = μ • vtilde)
    (hvS : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde)
    (huJ : prolateTridiag N q p *ᵥ utilde = μ • utilde) :
    ‖prolateSigmaProj N p q (prolateLeftSingularVec N p q utilde)
        (prolateRightSingularVec N p q vtilde)‖ = Real.sqrt l := by
  have hv0 : vtilde ≠ 0 := fun h0 ↦ by simp [h0] at hv_norm
  have hl0 : 0 ≤ l := periodicProlateMatrix_eigenvalue_nonneg p hq hv0 hvS
  have hnorm_Av := norm_fourierWindow_mulVec_prolateRightSingularVec p hq hl0 hvS
  have hlp : toEuclideanLin (fourierWindow N p q)
      (WithLp.toLp 2 (prolateRightSingularVec N p q vtilde)) =
      prolateSigmaProj N p q (prolateLeftSingularVec N p q utilde)
          (prolateRightSingularVec N p q vtilde) •
        (WithLp.toLp 2 (prolateLeftSingularVec N p q utilde) : EuclideanSpace ℂ (Fin p)) :=
    WithLp.ofLp_injective 2 (fourierWindow_mulVec_eq_prolateSigmaProj_smul_of_matched hp hu_norm
      hvJ huJ)
  rwa [hlp, norm_smul, norm_prolateLeftSingularVec, hu_norm, mul_one, hv_norm, mul_one] at hnorm_Av

/-- Matched singular-value projection and repaired phase normalization theorem: when `N ≠ 0`,
`p ≤ N`, `q ≤ N`, `0 < l`, and unit vectors `vtilde` and `utilde` share the same `J`-eigenvalue `μ`
with `periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde`, the projection
`σhat := prolateSigmaProj N p q u v` satisfies `‖σhat‖ = √l ≠ 0`, the repaired left update
`u' := (σhat / ‖σhat‖) • u` is unit and satisfies `u'ᴴ A v = √l`, `A *ᵥ v = √l • u'`, and
`Aᴴ *ᵥ u' = √l • v`, and the equivalent right update `v' := (‖σhat‖ / σhat) • v` is unit and
satisfies `uᴴ A v' = √l`, `A *ᵥ v' = √l • u`, and `Aᴴ *ᵥ u = √l • v'`. -/
theorem prolateSigmaProj_matched_and_repaired_normalization {N p q : ℕ} [NeZero N]
    (hp : p ≤ N) (hq : q ≤ N) {μ l : ℝ} (hl : 0 < l)
    {vtilde : Fin q → ℝ} {utilde : Fin p → ℝ}
    (hv_norm : ‖(WithLp.toLp 2 vtilde : EuclideanSpace ℝ (Fin q))‖ = 1)
    (hu_norm : ‖(WithLp.toLp 2 utilde : EuclideanSpace ℝ (Fin p))‖ = 1)
    (hvJ : prolateTridiag N p q *ᵥ vtilde = μ • vtilde)
    (hvS : periodicProlateMatrix N p q *ᵥ vtilde = l • vtilde)
    (huJ : prolateTridiag N q p *ᵥ utilde = μ • utilde) :
    let v := prolateRightSingularVec N p q vtilde
    let u := prolateLeftSingularVec N p q utilde
    let σhat := prolateSigmaProj N p q u v
    let u' := (σhat / ((‖σhat‖ : ℝ) : ℂ)) • u
    let v' := (((‖σhat‖ : ℝ) : ℂ) / σhat) • v
    ‖σhat‖ = Real.sqrt l ∧
      σhat ≠ 0 ∧
      ‖(WithLp.toLp 2 u' : EuclideanSpace ℂ (Fin p))‖ = 1 ∧
      prolateSigmaProj N p q u' v = (Real.sqrt l : ℂ) ∧
      fourierWindow N p q *ᵥ v = (Real.sqrt l : ℂ) • u' ∧
      (fourierWindow N p q)ᴴ *ᵥ u' = (Real.sqrt l : ℂ) • v ∧
      ‖(WithLp.toLp 2 v' : EuclideanSpace ℂ (Fin q))‖ = 1 ∧
      prolateSigmaProj N p q u v' = (Real.sqrt l : ℂ) ∧
      fourierWindow N p q *ᵥ v' = (Real.sqrt l : ℂ) • u ∧
      (fourierWindow N p q)ᴴ *ᵥ u = (Real.sqrt l : ℂ) • v' := by
  intro v u σhat u' v'
  have hnorm : ‖σhat‖ = Real.sqrt l :=
    norm_prolateSigmaProj_of_matched hp hq hv_norm hu_norm hvJ hvS huJ
  have hsqrt_pos : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have hσ_ne : σhat ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ hsqrt_pos.ne')
  have hnormC_ne : ((‖σhat‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hnorm ▸ hsqrt_pos.ne')
  have hsqrtC_ne : (Real.sqrt l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_pos.ne'
  have hAv_σ : fourierWindow N p q *ᵥ v = σhat • u :=
    fourierWindow_mulVec_eq_prolateSigmaProj_smul_of_matched hp hu_norm hvJ huJ
  have hu'_norm : ‖(WithLp.toLp 2 u' : EuclideanSpace ℂ (Fin p))‖ = 1 := by
    change ‖(σhat / ((‖σhat‖ : ℝ) : ℂ)) • (WithLp.toLp 2 u : EuclideanSpace ℂ (Fin p))‖ = 1
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg σhat),
      div_self (hnorm ▸ hsqrt_pos.ne'), one_mul, norm_prolateLeftSingularVec, hu_norm]
  have hAv_u' : fourierWindow N p q *ᵥ v = (Real.sqrt l : ℂ) • u' := by
    change fourierWindow N p q *ᵥ v = (Real.sqrt l : ℂ) • ((σhat / ((‖σhat‖ : ℝ) : ℂ)) • u)
    rw [smul_smul, ← hnorm, mul_comm _ (σhat / _), div_mul_cancel₀ σhat hnormC_ne, hAv_σ]
  have hproj_u' : prolateSigmaProj N p q u' v = (Real.sqrt l : ℂ) := by
    rw [prolateSigmaProj_smul_left, show prolateSigmaProj N p q u v = σhat from rfl,
      RCLike.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      mul_comm ((starRingEnd ℂ) σhat) σhat, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
      Complex.ofReal_mul, mul_div_cancel_right₀ _ hnormC_ne, hnorm]
  have hAstar_u' : (fourierWindow N p q)ᴴ *ᵥ u' = (Real.sqrt l : ℂ) • v := by
    have hu'_eq : u' = ((Real.sqrt l : ℂ)⁻¹) • (fourierWindow N p q *ᵥ v) := by
      rw [hAv_u', smul_smul, inv_mul_cancel₀ hsqrtC_ne, one_smul]
    have hAAv := conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec p hq hvS
    change ((fourierWindow N p q)ᴴ * fourierWindow N p q) *ᵥ v = (l : ℂ) • v at hAAv
    rw [hu'_eq, mulVec_smul, mulVec_mulVec, hAAv, smul_smul,
      show (l : ℂ) = (Real.sqrt l : ℂ) * (Real.sqrt l : ℂ) by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hl.le],
      inv_mul_cancel_left₀ hsqrtC_ne]
  have hv'_norm : ‖(WithLp.toLp 2 v' : EuclideanSpace ℂ (Fin q))‖ = 1 := by
    change ‖(((‖σhat‖ : ℝ) : ℂ) / σhat) • (WithLp.toLp 2 v : EuclideanSpace ℂ (Fin q))‖ = 1
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg σhat),
      div_self (hnorm ▸ hsqrt_pos.ne'), one_mul, norm_prolateRightSingularVec, hv_norm]
  have hAv'_u : fourierWindow N p q *ᵥ v' = (Real.sqrt l : ℂ) • u := by
    change fourierWindow N p q *ᵥ ((((‖σhat‖ : ℝ) : ℂ) / σhat) • v) = (Real.sqrt l : ℂ) • u
    rw [mulVec_smul, hAv_σ, smul_smul, div_mul_cancel₀ _ hσ_ne, hnorm]
  have hproj_v' : prolateSigmaProj N p q u v' = (Real.sqrt l : ℂ) := by
    rw [prolateSigmaProj_smul_right, show prolateSigmaProj N p q u v = σhat from rfl,
      div_mul_cancel₀ _ hσ_ne, hnorm]
  have hAstar_u : (fourierWindow N p q)ᴴ *ᵥ u = (Real.sqrt l : ℂ) • v' := by
    have hu_eq : u = (((‖σhat‖ : ℝ) : ℂ) / σhat) • u' := by
      change u = (((‖σhat‖ : ℝ) : ℂ) / σhat) • ((σhat / ((‖σhat‖ : ℝ) : ℂ)) • u)
      rw [smul_smul, div_mul_div_cancel₀ hσ_ne, div_self hnormC_ne, one_smul]
    rw [hu_eq, mulVec_smul, hAstar_u', smul_comm]
  exact ⟨hnorm, hσ_ne, hu'_norm, hproj_u', hAv_u', hAstar_u', hv'_norm, hproj_v', hAv'_u,
    hAstar_u⟩

end ProjectionAndNormalization

/-! ### 5. Erratum 2 and Erratum 3 Disproofs -/

section ErrataDisproofs

/-- Under the un-conjugated source phase formula `u_src := (‖σhat‖ / σhat) • u`, conjugate-linearity
of `prolateSigmaProj` in its left argument yields `prolateSigmaProj N p q u_src v = σhat^2 / ‖σhat‖`
whenever `σhat ≠ 0`. -/
theorem prolateSigmaProj_source_normalization_eq {N p q : ℕ} {u : Fin p → ℂ} {v : Fin q → ℂ}
    {σhat : ℂ} (hσ : prolateSigmaProj N p q u v = σhat) (h0 : σhat ≠ 0) :
    prolateSigmaProj N p q ((((‖σhat‖ : ℝ) : ℂ) / σhat) • u) v =
      σhat ^ 2 / ((‖σhat‖ : ℝ) : ℂ) := by
  have hnorm_ne : ((‖σhat‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
  have hconj_ne : (starRingEnd ℂ) σhat ≠ 0 := (map_ne_zero_iff _ (RingHom.injective _)).mpr h0
  rw [prolateSigmaProj_smul_left, hσ, RCLike.star_def, map_div₀, Complex.conj_ofReal,
    div_mul_eq_mul_div]
  apply (div_eq_div_iff hconj_ne hnorm_ne).mpr
  have hmul : σhat * (starRingEnd ℂ) σhat = ((‖σhat‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  linear_combination σhat * hmul.symm

/-- For `σhat ≠ 0`, the source normalization gives `prolateSigmaProj N p q u_src v = ‖σhat‖` if and
only if `σhat.im = 0`. -/
theorem prolateSigmaProj_source_normalization_eq_norm_iff_im_eq_zero {N p q : ℕ}
    {u : Fin p → ℂ} {v : Fin q → ℂ} {σhat : ℂ}
    (hσ : prolateSigmaProj N p q u v = σhat) (h0 : σhat ≠ 0) :
    prolateSigmaProj N p q ((((‖σhat‖ : ℝ) : ℂ) / σhat) • u) v = ((‖σhat‖ : ℝ) : ℂ) ↔
      σhat.im = 0 := by
  have hnorm_ne : ((‖σhat‖ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
  rw [prolateSigmaProj_source_normalization_eq hσ h0, div_eq_iff hnorm_ne, ← sq]
  constructor
  · intro hsq
    have hfac : (σhat - ((‖σhat‖ : ℝ) : ℂ)) * (σhat + ((‖σhat‖ : ℝ) : ℂ)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with hpos | hneg
    · rw [sub_eq_zero.mp hpos, Complex.ofReal_im]
    · rw [eq_neg_of_add_eq_zero_left hneg, Complex.neg_im, Complex.ofReal_im, neg_zero]
  · intro him
    have hre : σhat = (σhat.re : ℂ) := Complex.ext rfl (by simpa using him)
    rw [hre, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      sq_abs]

/-- Whenever `σhat.im ≠ 0` (which already includes `σhat ≠ 0`), the source normalization fails to
produce the nonnegative real singular value `‖σhat‖`. -/
theorem prolateSigmaProj_source_normalization_ne_of_im_ne_zero {N p q : ℕ}
    {u : Fin p → ℂ} {v : Fin q → ℂ} {σhat : ℂ}
    (hσ : prolateSigmaProj N p q u v = σhat) (him : σhat.im ≠ 0) :
    prolateSigmaProj N p q ((((‖σhat‖ : ℝ) : ℂ) / σhat) • u) v ≠ ((‖σhat‖ : ℝ) : ℂ) := by
  have h0 : σhat ≠ 0 := fun h ↦ him (by simp [h])
  exact mt (prolateSigmaProj_source_normalization_eq_norm_iff_im_eq_zero hσ h0).mp him

private lemma norm_inv_sqrt_two_pair (s : ℝ) (hs : s ^ 2 = 1) :
    ‖(WithLp.toLp 2 ((Real.sqrt 2)⁻¹ • ![1, s]) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, inner_toLp_real_eq_dotProduct]
  simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Pi.smul_apply, star_trivial, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  linear_combination 2 * hsq2 + (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * hs

private lemma eigenvalues₀_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : M.IsHermitian) :
    hM.eigenvalues₀ 0 = M 0 0 := by
  have heig := hM.mulVec_eigenvectorBasis 0
  let b0 := (hM.eigenvectorBasis 0).ofLp
  have hb0_ne : b0 0 ≠ 0 := fun h0 ↦ by
    have hn := hM.eigenvectorBasis.orthonormal.1 0
    have hzero : b0 = 0 := funext fun i ↦ by fin_cases i; exact h0
    exact absurd (WithLp.ofLp_injective 2 hzero) (norm_ne_zero_iff.mp (by rw [hn]; norm_num))
  have hrow := congrFun heig 0
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Pi.smul_apply, smul_eq_mul] at hrow
  have hev : hM.eigenvalues 0 = M 0 0 := mul_right_cancel₀ hb0_ne hrow.symm
  let idx := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 1)))).symm 0
  have hdef : hM.eigenvalues 0 = hM.eigenvalues₀ idx := rfl
  have hidx : idx = 0 := Fin.ext (by have hi := idx.2; simp at hi; omega)
  rwa [hdef, hidx] at hev

/-- Concrete `(N, p, q) = (3, 2, 2)` disproof of the un-conjugated phase normalization: for the
leading `S(2, 2)` unit eigenvector `ṽ₀ = ũ₀ = (√2)⁻¹ • ![1, 1]`, the projection is
`σhat = 3 / 2 + (√3 / 2) I` (`‖σhat‖ = √3 = σ₀`, `σhat.im ≠ 0`), so the source update
`u_src := (‖σhat‖ / σhat) • u₀` yields `(√3 / 2) + (3 / 2) I ≠ √3` and `A *ᵥ v₀ ≠ √3 • u_src`,
whereas the repaired update `u_rep := (σhat / ‖σhat‖) • u₀` yields `u_repᴴ A v₀ = √3` and
`A *ᵥ v₀ = √3 • u_rep`. -/
theorem erratum_normalization_three_two_two_disproof :
    let vtilde₀ : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • ![1, 1]
    let v₀ := prolateRightSingularVec 3 2 2 vtilde₀
    let u₀ := prolateLeftSingularVec 3 2 2 vtilde₀
    let σhat := prolateSigmaProj 3 2 2 u₀ v₀
    let u_src := (((‖σhat‖ : ℝ) : ℂ) / σhat) • u₀
    let u_rep := (σhat / ((‖σhat‖ : ℝ) : ℂ)) • u₀
    ‖(WithLp.toLp 2 vtilde₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      prolateTridiag 3 2 2 *ᵥ vtilde₀ = (-1 : ℝ) • vtilde₀ ∧
      periodicProlateMatrix 3 2 2 *ᵥ vtilde₀ = (3 : ℝ) • vtilde₀ ∧
      σhat = (3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I ∧
      σhat.im ≠ 0 ∧
      ‖σhat‖ = Real.sqrt 3 ∧
      (toEuclideanLin (fourierWindow 3 2 2)).singularValues 0 = Real.sqrt 3 ∧
      prolateSigmaProj 3 2 2 u_src v₀ =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (3 / 2 : ℂ) * Complex.I ∧
      prolateSigmaProj 3 2 2 u_src v₀ ≠ (Real.sqrt 3 : ℂ) ∧
      fourierWindow 3 2 2 *ᵥ v₀ ≠ (Real.sqrt 3 : ℂ) • u_src ∧
      ‖(WithLp.toLp 2 u_rep : EuclideanSpace ℂ (Fin 2))‖ = 1 ∧
      prolateSigmaProj 3 2 2 u_rep v₀ = (Real.sqrt 3 : ℂ) ∧
      fourierWindow 3 2 2 *ᵥ v₀ = (Real.sqrt 3 : ℂ) • u_rep ∧
      (fourierWindow 3 2 2)ᴴ *ᵥ u_rep = (Real.sqrt 3 : ℂ) • v₀ := by
  intro vtilde₀ v₀ u₀ σhat u_src u_rep
  have hv_norm : ‖(WithLp.toLp 2 vtilde₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_inv_sqrt_two_pair 1 (by norm_num)
  rcases prolateTridiag_three_two_two_witness with ⟨_, _, hJ1, _⟩
  rcases periodicProlateMatrix_three_two_two_witness with
    ⟨_, hC00, hC01, hC10, hC11, _, _, hS1, _, _, _, hsv0, _⟩
  have hvJ : prolateTridiag 3 2 2 *ᵥ vtilde₀ = (-1 : ℝ) • vtilde₀ := by
    dsimp [vtilde₀]; rw [mulVec_smul, hJ1, smul_comm]
  have hvS : periodicProlateMatrix 3 2 2 *ᵥ vtilde₀ = (3 : ℝ) • vtilde₀ := by
    dsimp [vtilde₀]; rw [mulVec_smul, hS1, smul_comm]
  obtain ⟨hnorm, hσ_ne, hrep_norm, hrep_proj, hrep_Av, hrep_Astar, _⟩ :=
    prolateSigmaProj_matched_and_repaired_normalization (N := 3) (p := 2) (q := 2)
      (by decide) (by decide) (by norm_num : (0 : ℝ) < 3) hv_norm hv_norm hvJ hvS hvJ
  have hmul3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hσ_eq : σhat = (3 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    change prolateSigmaProj 3 2 2 u₀ v₀ = _
    dsimp only [u₀, v₀]
    rw [prolateSigmaProj_apply, fourierWindow_mulVec_prolateRightSingularVec,
      prolateLeftSingularVec_def, dotProduct_smul, star_fourierDiagShift_mulVec_dotProduct,
      smul_eq_mul]
    have hsq2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hexp_pos : Complex.exp ((Real.pi : ℂ) * Complex.I / 6) =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (1 / 2 : ℂ) * Complex.I := by
      rw [show (Real.pi : ℂ) * Complex.I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_six, Real.sin_pi_div_six]
      push_cast; ring
    have hexp_neg : Complex.exp (-(Real.pi : ℂ) * Complex.I / 6) =
        ((Real.sqrt 3 / 2 : ℝ) : ℂ) - (1 / 2 : ℂ) * Complex.I := by
      rw [show -(Real.pi : ℂ) * Complex.I / 6 = (-(Real.pi / 6) : ℝ) * Complex.I by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg, Real.cos_pi_div_six, Real.sin_pi_div_six]
      push_cast; ring
    have hphase : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        ((((2 : ℕ) : ℂ) - 1) / 2 * ((((2 : ℕ) : ℂ) - 1) / 2)) / (3 : ℕ)) =
        Complex.exp ((Real.pi : ℂ) * Complex.I / 6) := by congr 1; push_cast; ring
    have hdotC : star (Complex.ofReal ∘ vtilde₀) ⬝ᵥ
        (centeredFourierWindow 3 2 2 *ᵥ (Complex.ofReal ∘ vtilde₀)) = (Real.sqrt 3 : ℂ) := by
      simp only [vtilde₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Function.comp_apply,
        Pi.star_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_one, RCLike.star_def, Complex.conj_ofReal, hC00, hC01, hC10, hC11, hexp_pos, hexp_neg]
      push_cast at hsq2 ⊢; linear_combination (2 * (Real.sqrt 3 : ℂ)) * hsq2
    rw [hphase, hdotC, hexp_pos]; push_cast; linear_combination (1 / 2 : ℂ) * hmul3
  have him_ne : σhat.im ≠ 0 := by
    have him : σhat.im = Real.sqrt 3 / 2 := by rw [hσ_eq]; simp [Complex.add_im]
    rw [him]; positivity
  have hsqrt3_ne : (Real.sqrt 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsrc_proj : prolateSigmaProj 3 2 2 u_src v₀ =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) + (3 / 2 : ℂ) * Complex.I := by
    rw [prolateSigmaProj_source_normalization_eq (σhat := σhat) rfl hσ_ne, hnorm, hσ_eq]
    apply (div_eq_iff hsqrt3_ne).mpr; push_cast; ring_nf
    rw [Complex.I_sq, show (Real.sqrt 3 : ℂ) ^ 2 = 3 by rw [sq, hmul3]]; ring
  have hsrc_ne : prolateSigmaProj 3 2 2 u_src v₀ ≠ (Real.sqrt 3 : ℂ) :=
    hnorm ▸ prolateSigmaProj_source_normalization_ne_of_im_ne_zero rfl him_ne
  have hAv_ne_src : fourierWindow 3 2 2 *ᵥ v₀ ≠ (Real.sqrt 3 : ℂ) • u_src := fun hbad ↦
    hsrc_ne (((smul_right_inj hsqrt3_ne).mp (hbad.symm.trans hrep_Av)) ▸ hrep_proj)
  exact ⟨hv_norm, hvJ, hvS, hσ_eq, him_ne, hnorm, hsv0, hsrc_proj, hsrc_ne, hAv_ne_src,
    hrep_norm, hrep_proj, hrep_Av, hrep_Astar⟩

/-- Erratum 3 rectangular disproof (`(N, p, q) = (3, 1, 2)`): ordering `v_k` and `u_k`
independently by decreasing eigenvalues of `J(1, 2)` and `J(2, 1)` selects the kernel vector
`ṽ₀ = (√2)⁻¹ • ![1, -1]` (`J`-eigenvalue `1 = eigenvalues₀ 0`) and `ũ₀ = ![1]` (`J`-eigenvalue
`-1 / 2 = eigenvalues₀ 0`), giving `prolateSigmaProj 3 1 2 u₀ v₀ = 0` and missing the true leading
singular value `σ₀ = √2`. -/
theorem erratum_ordering_J_three_one_two_disproof :
    let vtilde₀ : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • ![1, -1]
    let utilde₀ : Fin 1 → ℝ := ![1]
    let v₀ := prolateRightSingularVec 3 1 2 vtilde₀
    let u₀ := prolateLeftSingularVec 3 1 2 utilde₀
    ‖(WithLp.toLp 2 vtilde₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      ‖(WithLp.toLp 2 utilde₀ : EuclideanSpace ℝ (Fin 1))‖ = 1 ∧
      prolateTridiag 3 1 2 *ᵥ vtilde₀ =
        ((isHermitian_prolateTridiag 3 1 2).eigenvalues₀ 0) • vtilde₀ ∧
      prolateTridiag 3 2 1 *ᵥ utilde₀ =
        ((isHermitian_prolateTridiag 3 2 1).eigenvalues₀ 0) • utilde₀ ∧
      prolateSigmaProj 3 1 2 u₀ v₀ = 0 ∧
      ‖prolateSigmaProj 3 1 2 u₀ v₀‖ ≠
        (toEuclideanLin (fourierWindow 3 1 2)).singularValues 0 ∧
      (toEuclideanLin (fourierWindow 3 1 2)).singularValues 0 = Real.sqrt 2 := by
  intro vtilde₀ utilde₀ v₀ u₀
  have hv_norm : ‖(WithLp.toLp 2 vtilde₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_inv_sqrt_two_pair (-1) (by norm_num)
  have hu_norm : ‖(WithLp.toLp 2 utilde₀ : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, inner_toLp_real_eq_dotProduct]
    simp [utilde₀, dotProduct]
  rcases prolateTridiag_three_one_two_and_two_one_witness with
    ⟨_, hJ1_v, _, _, hJ1_e0, _, hJ2_eq⟩
  have hvJ : prolateTridiag 3 1 2 *ᵥ vtilde₀ =
      ((isHermitian_prolateTridiag 3 1 2).eigenvalues₀ 0) • vtilde₀ := by
    rw [hJ1_e0]; dsimp [vtilde₀]; rw [mulVec_smul, hJ1_v, smul_comm]
  have huJ : prolateTridiag 3 2 1 *ᵥ utilde₀ =
      ((isHermitian_prolateTridiag 3 2 1).eigenvalues₀ 0) • utilde₀ := by
    rw [eigenvalues₀_fin_one _ (isHermitian_prolateTridiag 3 2 1), hJ2_eq]
    ext i; fin_cases i
    simp [utilde₀, Matrix.mulVec, dotProduct]
  have hproj0 : prolateSigmaProj 3 1 2 u₀ v₀ = 0 := by
    rw [prolateSigmaProj_apply]
    simp [u₀, v₀, utilde₀, vtilde₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  have hsv0 : (toEuclideanLin (fourierWindow 3 1 2)).singularValues 0 = Real.sqrt 2 := by
    change (toEuclideanLin (fourierWindow 3 1 2)).singularValues
      ((0 : Fin (Fintype.card (Fin 1))) : ℕ) = Real.sqrt 2
    rw [singularValues_fourierWindow_eq_sqrt_eigenvalues₀_swap (N := 3) (p := 1) 2 (by decide) 0,
      eigenvalues₀_fin_one _ (isHermitian_periodicProlateMatrix 3 2 1),
      periodicProlateMatrix_apply_self]
    norm_num
  have hne : ‖prolateSigmaProj 3 1 2 u₀ v₀‖ ≠
      (toEuclideanLin (fourierWindow 3 1 2)).singularValues 0 := by
    rw [hproj0, norm_zero, hsv0]
    exact (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne
  exact ⟨hv_norm, hu_norm, hvJ, huJ, hproj0, hne, hsv0⟩

/-- Erratum 3 square reversal disproof (`(N, p, q) = (3, 2, 2)`): ordering unit eigenvectors by
decreasing eigenvalues of `J(2, 2)` (`1 / 2 > -1`) produces projection moduli `(1, √3)` in strictly
increasing order `1 < √3`, reversing the standard decreasing singular value order
`σ₀ = √3 > 1 = σ₁`. -/
theorem erratum_ordering_J_three_two_two_reversed :
    let w₀ : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • ![1, -1]
    let w₁ : Fin 2 → ℝ := (Real.sqrt 2)⁻¹ • ![1, 1]
    let hJ := isHermitian_prolateTridiag 3 2 2
    ‖(WithLp.toLp 2 w₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      ‖(WithLp.toLp 2 w₁ : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      prolateTridiag 3 2 2 *ᵥ w₀ = (hJ.eigenvalues₀ 0) • w₀ ∧
      prolateTridiag 3 2 2 *ᵥ w₁ = (hJ.eigenvalues₀ 1) • w₁ ∧
      hJ.eigenvalues₀ 1 < hJ.eigenvalues₀ 0 ∧
      ‖prolateSigmaProj 3 2 2 (prolateLeftSingularVec 3 2 2 w₀)
          (prolateRightSingularVec 3 2 2 w₀)‖ = 1 ∧
      ‖prolateSigmaProj 3 2 2 (prolateLeftSingularVec 3 2 2 w₁)
          (prolateRightSingularVec 3 2 2 w₁)‖ = Real.sqrt 3 ∧
      ‖prolateSigmaProj 3 2 2 (prolateLeftSingularVec 3 2 2 w₀)
          (prolateRightSingularVec 3 2 2 w₀)‖ <
        ‖prolateSigmaProj 3 2 2 (prolateLeftSingularVec 3 2 2 w₁)
          (prolateRightSingularVec 3 2 2 w₁)‖ := by
  intro w₀ w₁ _
  have hw0_norm : ‖(WithLp.toLp 2 w₀ : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_inv_sqrt_two_pair (-1) (by norm_num)
  have hw1_norm : ‖(WithLp.toLp 2 w₁ : EuclideanSpace ℝ (Fin 2))‖ = 1 :=
    norm_inv_sqrt_two_pair 1 (by norm_num)
  rcases prolateTridiag_three_two_two_witness with ⟨_, _, hJ_11, hJ_1m1, _, he0, he1, hlt⟩
  rcases periodicProlateMatrix_three_two_two_witness with ⟨_, _, _, _, _, _, _, hS_11, hS_1m1, _⟩
  have hw0_J : prolateTridiag 3 2 2 *ᵥ w₀ = (1 / 2 : ℝ) • w₀ := by
    dsimp [w₀]; rw [mulVec_smul, hJ_1m1, smul_comm]
  have hw1_J : prolateTridiag 3 2 2 *ᵥ w₁ = (-1 : ℝ) • w₁ := by
    dsimp [w₁]; rw [mulVec_smul, hJ_11, smul_comm]
  have hw0_S : periodicProlateMatrix 3 2 2 *ᵥ w₀ = (1 : ℝ) • w₀ := by
    dsimp [w₀]; rw [mulVec_smul, hS_1m1, smul_comm]
  have hw1_S : periodicProlateMatrix 3 2 2 *ᵥ w₁ = (3 : ℝ) • w₁ := by
    dsimp [w₁]; rw [mulVec_smul, hS_11, smul_comm]
  have hn0 : ‖prolateSigmaProj 3 2 2 (prolateLeftSingularVec 3 2 2 w₀)
      (prolateRightSingularVec 3 2 2 w₀)‖ = 1 := by
    rw [norm_prolateSigmaProj_of_matched (by decide) (by decide) hw0_norm hw0_norm hw0_J hw0_S
      hw0_J, Real.sqrt_one]
  have hn1 : ‖prolateSigmaProj 3 2 2 (prolateLeftSingularVec 3 2 2 w₁)
      (prolateRightSingularVec 3 2 2 w₁)‖ = Real.sqrt 3 :=
    norm_prolateSigmaProj_of_matched (by decide) (by decide) hw1_norm hw1_norm hw1_J hw1_S hw1_J
  have h1_lt_sqrt3 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  exact ⟨hw0_norm, hw1_norm, he0 ▸ hw0_J, he1 ▸ hw1_J, hlt, hn0, hn1, by rwa [hn0, hn1]⟩

/-- Erratum 3 repeated-eigenvalue disproof (`(N, p, q) = (4, 3, 3)`): even when `v_k` and `u_k` are
unit joint eigenvectors of `J(3, 3)` and `S(3, 3)` ordered by decreasing `S(3, 3)` eigenvalues
(`4 ≥ 4 ≥ 1`), the maximum `S`-eigenvalue `4` has multiplicity `2` on orthogonal `J(3, 3)`
eigenvectors `w₁ = (√2)⁻¹ • ![1, 0, -1]` (`μ = 0`) and `w₂ = (√6)⁻¹ • ![1, 2, 1]` (`μ = -√2`), so
pairing `w₁` with `w₂` at `k = 0` yields `prolateSigmaProj 4 3 3 u₀ v₀ = 0 ≠ 2 = σ₀`. -/
theorem erratum_ordering_S_four_three_three_disproof :
    let w₁ : Fin 3 → ℝ := (Real.sqrt 2)⁻¹ • ![1, 0, -1]
    let w₂ : Fin 3 → ℝ := (Real.sqrt 6)⁻¹ • ![1, 2, 1]
    let w₃ : Fin 3 → ℝ := (Real.sqrt 3)⁻¹ • ![1, -1, 1]
    let v₀ := prolateRightSingularVec 4 3 3 w₁
    let u₀ := prolateLeftSingularVec 4 3 3 w₂
    Orthonormal ℝ (fun k : Fin 3 ↦ (WithLp.toLp 2 (![w₁, w₂, w₃] k) : EuclideanSpace ℝ (Fin 3))) ∧
      Orthonormal ℝ
        (fun k : Fin 3 ↦ (WithLp.toLp 2 (![w₂, w₁, w₃] k) : EuclideanSpace ℝ (Fin 3))) ∧
      prolateTridiag 4 3 3 *ᵥ w₁ = (0 : ℝ) • w₁ ∧
      prolateTridiag 4 3 3 *ᵥ w₂ = (-Real.sqrt 2 : ℝ) • w₂ ∧
      prolateTridiag 4 3 3 *ᵥ w₃ = (Real.sqrt 2 / 2 : ℝ) • w₃ ∧
      periodicProlateMatrix 4 3 3 *ᵥ w₁ = (4 : ℝ) • w₁ ∧
      periodicProlateMatrix 4 3 3 *ᵥ w₂ = (4 : ℝ) • w₂ ∧
      periodicProlateMatrix 4 3 3 *ᵥ w₃ = (1 : ℝ) • w₃ ∧
      (isHermitian_periodicProlateMatrix 4 3 3).eigenvalues₀ 0 = 4 ∧
      (isHermitian_periodicProlateMatrix 4 3 3).eigenvalues₀ 1 = 4 ∧
      (toEuclideanLin (fourierWindow 4 3 3)).singularValues 0 = 2 ∧
      prolateSigmaProj 4 3 3 u₀ v₀ = 0 ∧
      ‖prolateSigmaProj 4 3 3 u₀ v₀‖ ≠
        (toEuclideanLin (fourierWindow 4 3 3)).singularValues 0 := by
  intro w₁ w₂ w₃ v₀ u₀
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq6 : (Real.sqrt 6)⁻¹ * (Real.sqrt 6)⁻¹ = (1 / 6 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 6)]; norm_num
  have hsq3 : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hortho1 : Orthonormal ℝ
      (fun k : Fin 3 ↦ (WithLp.toLp 2 (![w₁, w₂, w₃] k) : EuclideanSpace ℝ (Fin 3))) := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    rw [inner_toLp_real_eq_dotProduct]
    fin_cases i <;> fin_cases j <;>
      simp only [w₁, w₂, w₃, dotProduct, Fin.sum_univ_three, Pi.star_apply, Pi.smul_apply,
        star_trivial, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte] <;>
      first | ring1 | linear_combination 2 * hsq2 | linear_combination 6 * hsq6 |
        linear_combination 3 * hsq3
  have hortho2 : Orthonormal ℝ
      (fun k : Fin 3 ↦ (WithLp.toLp 2 (![w₂, w₁, w₃] k) : EuclideanSpace ℝ (Fin 3))) := by
    let swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hcomp : (fun k : Fin 3 ↦ (WithLp.toLp 2 (![w₂, w₁, w₃] k) : EuclideanSpace ℝ (Fin 3))) =
        (fun k : Fin 3 ↦ (WithLp.toLp 2 (![w₁, w₂, w₃] k) : EuclideanSpace ℝ (Fin 3))) ∘
          swap01 := by funext k; fin_cases k <;> rfl
    rw [hcomp]; exact hortho1.comp swap01 swap01.injective
  have hcos_3pi4 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    rw [show (3 * Real.pi / 4 : ℝ) = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_four]
  have hdiag : prolateTridiagDiag 4 3 3 = ![0, -(Real.sqrt 2 / 2), 0] := by
    ext k; fin_cases k <;> rw [prolateTridiagDiag_apply]
    · rw [show Real.pi * (2 * ((0 : ℕ) : ℝ) + 1 - (3 : ℕ)) / (4 : ℕ) = -(Real.pi / 2) by
        push_cast; ring, Real.cos_neg, Real.cos_pi_div_two, zero_mul]; rfl
    · rw [show Real.pi * (2 * ((1 : ℕ) : ℝ) + 1 - (3 : ℕ)) / (4 : ℕ) = 0 by push_cast; ring,
        show ((3 : ℕ) : ℝ) * Real.pi / (4 : ℕ) = 3 * Real.pi / 4 by push_cast; ring,
        Real.cos_zero, hcos_3pi4, one_mul]; rfl
    · rw [show Real.pi * (2 * ((2 : ℕ) : ℝ) + 1 - (3 : ℕ)) / (4 : ℕ) = Real.pi / 2 by
        push_cast; ring, Real.cos_pi_div_two, zero_mul]; rfl
  have hoff : prolateTridiagOffDiag 4 3 = ![-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)] := by
    ext k; fin_cases k <;> rw [prolateTridiagOffDiag_apply]
    · rw [show Real.pi * (((0 : ℕ) : ℝ) + 1) / (4 : ℕ) = Real.pi / 4 by push_cast; ring,
        show Real.pi * ((3 : ℕ) - (((0 : ℕ) : ℝ) + 1)) / (4 : ℕ) = Real.pi / 2 by
          push_cast; ring, Real.sin_pi_div_four, Real.sin_pi_div_two, mul_one]; rfl
    · rw [show Real.pi * (((1 : ℕ) : ℝ) + 1) / (4 : ℕ) = Real.pi / 2 by push_cast; ring,
        show Real.pi * ((3 : ℕ) - (((1 : ℕ) : ℝ) + 1)) / (4 : ℕ) = Real.pi / 4 by
          push_cast; ring, Real.sin_pi_div_two, Real.sin_pi_div_four]
      change -1 * (Real.sqrt 2 / 2) = -(Real.sqrt 2 / 2); ring
  have hJ_eq : prolateTridiag 4 3 3 =
      symTridiag 3 ![0, -(Real.sqrt 2 / 2), 0] ![-(Real.sqrt 2 / 2), -(Real.sqrt 2 / 2)] := by
    rw [prolateTridiag_def, hdiag, hoff]
  have hJ_w1 : prolateTridiag 4 3 3 *ᵥ w₁ = (0 : ℝ) • w₁ := by
    dsimp [w₁]; rw [mulVec_smul, smul_comm, hJ_eq]; congr 1
    ext i; fin_cases i <;> (rw [symTridiag_mulVec_apply]; simp)
  have hJ_w2 : prolateTridiag 4 3 3 *ᵥ w₂ = (-Real.sqrt 2 : ℝ) • w₂ := by
    have hmid : -(Real.sqrt 2 / 2) + -Real.sqrt 2 + -(Real.sqrt 2 / 2) = -(Real.sqrt 2 * 2) := by
      ring
    dsimp [w₂]; rw [mulVec_smul, smul_comm, hJ_eq]; congr 1
    ext i; fin_cases i <;> rw [symTridiag_mulVec_apply]
    · simp
    · simp [hmid]
    · simp
  have hJ_w3 : prolateTridiag 4 3 3 *ᵥ w₃ = (Real.sqrt 2 / 2 : ℝ) • w₃ := by
    dsimp [w₃]; rw [mulVec_smul, smul_comm, hJ_eq]; congr 1
    ext i; fin_cases i <;> (rw [symTridiag_mulVec_apply]; simp)
  rcases periodicProlateMatrix_four_three_three_nonconverse_witness with ⟨hS_eq, _⟩
  have hS_w1 : periodicProlateMatrix 4 3 3 *ᵥ w₁ = (4 : ℝ) • w₁ := by
    dsimp [w₁]; rw [mulVec_smul, smul_comm, hS_eq]; congr 1
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hS_w2 : periodicProlateMatrix 4 3 3 *ᵥ w₂ = (4 : ℝ) • w₂ := by
    dsimp [w₂]; rw [mulVec_smul, smul_comm, hS_eq]; congr 1
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hS_w3 : periodicProlateMatrix 4 3 3 *ᵥ w₃ = (1 : ℝ) • w₃ := by
    dsimp [w₃]; rw [mulVec_smul, smul_comm, hS_eq]; congr 1
    ext i; fin_cases i <;> norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let e_C : OrthonormalBasis (Fin 3) ℂ (EuclideanSpace ℂ (Fin 3)) :=
    orthonormalBasisOfOrthonormal (orthonormal_prolateRightSingularVec 4 3 3 hortho1)
  have he_C (k : Fin 3) : (LinearMap.adjoint (toEuclideanLin (fourierWindow 4 3 3)) ∘ₗ
      toEuclideanLin (fourierWindow 4 3 3)) (e_C k) = ((![4, 4, 1] k : ℝ) : ℂ) • e_C k := by
    rw [orthonormalBasisOfOrthonormal_apply, ← toEuclideanLin_conjTranspose_eq_adjoint,
      ← toLpLin_mul_same]
    apply WithLp.ofLp_injective 2; fin_cases k
    · exact conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec 3 (by decide) hS_w1
    · exact conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec 3 (by decide) hS_w2
    · exact conjTranspose_fourierWindow_mul_self_mulVec_prolateRightSingularVec 3 (by decide) hS_w3
  have hanti_441 : Antitone (![4, 4, 1] : Fin 3 → ℝ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  have hsq_k (k : Fin 3) :=
    (toEuclideanLin (fourierWindow 4 3 3)).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis
      e_C hanti_441 he_C k
  have heig0 : (isHermitian_periodicProlateMatrix 4 3 3).eigenvalues₀ 0 = 4 :=
    (eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues 3 (by decide) 0).trans (hsq_k 0)
  have heig1 : (isHermitian_periodicProlateMatrix 4 3 3).eigenvalues₀ 1 = 4 :=
    (eigenvalues₀_periodicProlateMatrix_eq_sq_singularValues 3 (by decide) 1).trans (hsq_k 1)
  have hsv0 : (toEuclideanLin (fourierWindow 4 3 3)).singularValues 0 = 2 :=
    (sq_eq_sq₀ ((toEuclideanLin (fourierWindow 4 3 3)).singularValues_nonneg 0) (by norm_num)).mp
      ((hsq_k 0).trans (by norm_num))
  have hproj0 : prolateSigmaProj 4 3 3 u₀ v₀ = 0 := by
    dsimp only [u₀, v₀]
    rw [prolateSigmaProj_apply, fourierWindow_mulVec_prolateRightSingularVec,
      prolateLeftSingularVec_def, dotProduct_smul, star_fourierDiagShift_mulVec_dotProduct]
    have hne_eig : (-Real.sqrt 2 : ℝ) ≠ 0 :=
      neg_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
    rw [dotProduct_eq_zero_of_isHermitian_mulVec (𝕜 := ℂ)
      ((isHermitian_prolateTridiag 4 3 3).map_algebraMap_real (𝕜 := ℂ)) hne_eig
      (map_ofReal_mulVec_eq_smul hJ_w2)
      (prolateTridiag_map_mulVec_centeredFourierWindow_mulVec (map_ofReal_mulVec_eq_smul hJ_w1)),
      smul_zero]
  have hne : ‖prolateSigmaProj 4 3 3 u₀ v₀‖ ≠
      (toEuclideanLin (fourierWindow 4 3 3)).singularValues 0 := by
    rw [hproj0, norm_zero, hsv0]; norm_num
  exact ⟨hortho1, hortho2, hJ_w1, hJ_w2, hJ_w3, hS_w1, hS_w2, hS_w3, heig0, heig1, hsv0,
    hproj0, hne⟩

end ErrataDisproofs

end Papers.arxiv_2208_12583
