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

public import Papers.arxiv_2205_13355.Preconditioning

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Split-Preconditioned Eigenvalue and Condition Number Bounds

Formalization of the extremal eigenvalue bounds, general and SPD spectral condition number bounds,
exact-precision Frangella–Tropp–Udell specializations, and perturbed witnesses and counterexamples
from Section 3.1 (Theorem 3.1), Section 4.2.1, and Appendix B of Erin Carson and Ieva Daužickaitė,
*Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Extremal eigenvalue bounds**: `maxEigenvalue_splitPrecondShifted_le`,
  `le_minEigenvalue_splitPrecondShifted`, `le_maxEigenvalue_splitPrecondShifted`,
  `minEigenvalue_splitPrecondShifted_le`, `inv_minEigenvalue_splitPrecondShifted_le_general`,
  `inv_minEigenvalue_splitPrecondShifted_le`.
- **Spectral condition number bounds**: `precondCondLowerBound_le_spectralCond`,
  `spectralCond_le_precondCondUpperBound`, `spectralCond_mem_Icc_precondCondBounds`,
  `spectralCond_le_precondCondSpdGeneralUpperBound_of_posSemidef`,
  `spectralCond_le_precondCondSpdGeneralUpperBound`,
  `spectralCond_le_precondCondSpdUpperBound_of_posSemidef`,
  `spectralCond_le_precondCondSpdUpperBound`, `spectralCond_exact_nystrom_mem_Icc`,
  `spectralCond_exact_nystrom_spd_le`.
- **Perturbed witness & counterexamples**:
  `exists_perturbed_precondCondBounds_witness_fin_two`,
  `exists_counterexample_precondCondSpdUpperBound_fin_two`,
  `exists_counterexample_precondCondSpdUpperBound_low_rank`.

## Source correspondence

- `main_arxiv.tex` (`arXiv:2205.13355v3`):
  - Theorem 3.1 (Section 3.1, eqs. (3.5)–(3.6), and Appendix B, eqs. (B.1)–(B.11)) and Section
    4.2.1 (`b_low`, `b_upp`, `b_uppspd`): `maxEigenvalue_splitPrecondShifted_le`,
    `le_minEigenvalue_splitPrecondShifted`, `le_maxEigenvalue_splitPrecondShifted`,
    `minEigenvalue_splitPrecondShifted_le`, `inv_minEigenvalue_splitPrecondShifted_le_general`,
    `inv_minEigenvalue_splitPrecondShifted_le`, `precondCondLowerBound_le_spectralCond`,
    `spectralCond_le_precondCondUpperBound`, `spectralCond_mem_Icc_precondCondBounds`,
    `spectralCond_le_precondCondSpdGeneralUpperBound_of_posSemidef`,
    `spectralCond_le_precondCondSpdGeneralUpperBound`,
    `spectralCond_le_precondCondSpdUpperBound_of_posSemidef`,
    `spectralCond_le_precondCondSpdUpperBound`, `spectralCond_exact_nystrom_mem_Icc`,
    `spectralCond_exact_nystrom_spd_le`.

## Formalization notes

In `arXiv:2205.13355v3`, Theorem 3.1 eq. (3.6) (line 658, repeated as `b_uppspd` on line 864) and
Appendix B eq. (B.11) (line 1202) omit the factor `1 / (λ̂_k + μ)` on `‖ℰ‖₂ / (λ_min(A) + μ)` when
combining eqs. (B.6)–(B.10). When `0 < λ̂_k + μ < 1` and `ℰ ≠ 0`, both fail
(`exists_counterexample_precondCondSpdUpperBound_fin_two` and
`exists_counterexample_precondCondSpdUpperBound_low_rank`, plus the IEEE `binary16`
`FloatingPoint.flMatMul` witness `exists_counterexample_precondCondSpdUpperBound_flMatMul_fin_four`
in `FinitePrecisionCounterexamples.lean`). We prove both the unconditional general bound
(`spectralCond_le_precondCondSpdGeneralUpperBound`) for all `0 < λ̂_k + μ` and the verbatim
displayed bound (`spectralCond_le_precondCondSpdUpperBound`) under `1 ≤ λ̂_k + μ ∨ ℰ = 0`.
-/

public section

open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2205_13355

open Matrix

/-! ### 1. Quadratic Form and Rayleigh Quotient Helpers -/

section SpectralHelpers

private lemma transpose_cfcSqrt {n : Type*} [Fintype n] (M : Matrix n n ℝ)
    [NonUnitalContinuousFunctionalCalculus ℝ (Matrix n n ℝ) IsSelfAdjoint] :
    (CFC.sqrt M)ᵀ = CFC.sqrt M :=
  (conjTranspose_eq_transpose_of_trivial _).symm.trans
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma isSymm_minEigenvalue_congr_eq {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (h : M₁ = M₂) : h₁.minEigenvalue = h₂.minEigenvalue := by
  subst h; rfl

private lemma isSymm_maxEigenvalue_congr_eq {n : Type*} [Fintype n] {M₁ M₂ : Matrix n n ℝ}
    (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm) (h : M₁ = M₂) : h₁.maxEigenvalue = h₂.maxEigenvalue := by
  subst h; rfl

private lemma abs_dotProduct_mulVec_le_norm_mul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (y : n → ℝ) : |dotProduct y (X *ᵥ y)| ≤ ‖X‖ * dotProduct y y := by
  let y₂ : EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm y
  let Xy₂ : EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm (X *ᵥ y)
  have hinner : ⟪y₂, Xy₂⟫ = dotProduct y (X *ᵥ y) := by
    simp [y₂, Xy₂, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hnorm_sq : ‖y₂‖ ^ 2 = dotProduct y y := by
    rw [EuclideanSpace.norm_sq_eq]; simp [y₂, dotProduct, sq]
  have hop : ‖Xy₂‖ ≤ ‖X‖ * ‖y₂‖ := (X.toEuclideanLin.toContinuousLinearMap).le_opNorm y₂
  calc |dotProduct y (X *ᵥ y)| = |⟪y₂, Xy₂⟫| := by rw [hinner]
    _ ≤ ‖y₂‖ * ‖Xy₂‖ := abs_real_inner_le_norm y₂ Xy₂
    _ ≤ ‖y₂‖ * (‖X‖ * ‖y₂‖) := mul_le_mul_of_nonneg_left hop (norm_nonneg y₂)
    _ = ‖X‖ * dotProduct y y := by rw [← hnorm_sq]; ring

private lemma dotProduct_mulVec_le_norm_mul {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (y : n → ℝ) : dotProduct y (X *ᵥ y) ≤ ‖X‖ * dotProduct y y :=
  (le_abs_self _).trans (abs_dotProduct_mulVec_le_norm_mul X y)

private lemma neg_norm_mul_le_dotProduct_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℝ) (y : n → ℝ) : -(‖X‖ * dotProduct y y) ≤ dotProduct y (X *ᵥ y) :=
  neg_le_of_abs_le (abs_dotProduct_mulVec_le_norm_mul X y)

private lemma dotProduct_mulVec_self_le_norm_sq_mul {n : Type*} [Fintype n] [DecidableEq n]
    (R : Matrix n n ℝ) (c : n → ℝ) :
    dotProduct (R *ᵥ c) (R *ᵥ c) ≤ ‖R‖ ^ 2 * dotProduct c c := by
  let c₂ : EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm c
  let Rc₂ : EuclideanSpace ℝ n := (WithLp.equiv 2 (n → ℝ)).symm (R *ᵥ c)
  have hc_sq : ‖c₂‖ ^ 2 = dotProduct c c := by
    rw [EuclideanSpace.norm_sq_eq]; simp [c₂, dotProduct, sq]
  have hRc_sq : ‖Rc₂‖ ^ 2 = dotProduct (R *ᵥ c) (R *ᵥ c) := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Rc₂, dotProduct, sq]
  have hop : ‖Rc₂‖ ≤ ‖R‖ * ‖c₂‖ := (R.toEuclideanLin.toContinuousLinearMap).le_opNorm c₂
  calc dotProduct (R *ᵥ c) (R *ᵥ c) = ‖Rc₂‖ ^ 2 := hRc_sq.symm
    _ ≤ (‖R‖ * ‖c₂‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg Rc₂) hop 2
    _ = ‖R‖ ^ 2 * dotProduct c c := by rw [← hc_sq]; ring

private lemma dotProduct_sandwich_eq {n : Type*} [Fintype n] {R : Matrix n n ℝ} (hR : Rᵀ = R)
    (X : Matrix n n ℝ) (c : n → ℝ) :
    dotProduct c ((R * X * R) *ᵥ c) = dotProduct (R *ᵥ c) (X *ᵥ (R *ᵥ c)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hR]

private lemma minEigenvalue_add_smul_one {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (μ : ℝ) (hAμ : (A + μ • 1).IsSymm) :
    hAμ.minEigenvalue = hA.minEigenvalue + μ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
    have h := hAμ.minEigenvalue_mul_dotProduct_le v
    rw [add_mulVec, smul_mulVec, one_mulVec, heig, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul, hv1, mul_one, mul_one, mul_one] at h; exact h
  · refine hAμ.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_
    rw [add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [hA.minEigenvalue_mul_dotProduct_le c]

private lemma norm_inv_shifted_eq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {μ : ℝ} (hAμ : (A + μ • 1).PosDef) :
    ‖(A + μ • 1)⁻¹‖ = 1 / (hA.minEigenvalue + μ) :=
  hAμ.inv.posSemidef.maxEigenvalue_eq_l2_opNorm.symm.trans <| by
    rw [hAμ.maxEigenvalue_inv, minEigenvalue_add_smul_one hA μ hAμ.isHermitian.isSymm, one_div]

private lemma approx_quad_decomp {n k : Type*} [DecidableEq n] [Fintype k]
    (Û : Matrix n k ℝ) (lam_k μ : ℝ) :
    μ • (1 - Û * Ûᵀ) + (lam_k + μ) • (Û * Ûᵀ) = μ • 1 + lam_k • (Û * Ûᵀ) := by
  rw [smul_sub, add_smul]; abel

private lemma dotProduct_sqrt_nystromLMPInv_sandwich_le {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1) {θ : k → ℝ}
    {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) (X : Matrix n n ℝ)
    (c : n → ℝ) :
    dotProduct c
      ((CFC.sqrt (nystromLMPInv Û θ lam_k μ) * X * CFC.sqrt (nystromLMPInv Û θ lam_k μ)) *ᵥ c) ≤
      ‖X‖ * dotProduct c c := by
  set S := CFC.sqrt (nystromLMPInv Û θ lam_k μ)
  have hS_norm : ‖S‖ ^ 2 ≤ 1 := by
    nlinarith [norm_sqrt_nystromLMPInv_le_one hÛ hlam_μ hθ, norm_nonneg S]
  have hc_nn : 0 ≤ dotProduct c c := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (c i)
  rw [dotProduct_sandwich_eq (transpose_cfcSqrt (nystromLMPInv Û θ lam_k μ))]
  calc dotProduct (S *ᵥ c) (X *ᵥ (S *ᵥ c))
      ≤ ‖X‖ * dotProduct (S *ᵥ c) (S *ᵥ c) := dotProduct_mulVec_le_norm_mul X (S *ᵥ c)
    _ ≤ ‖X‖ * (‖S‖ ^ 2 * dotProduct c c) :=
        mul_le_mul_of_nonneg_left (dotProduct_mulVec_self_le_norm_sq_mul S c) (norm_nonneg X)
    _ ≤ ‖X‖ * (1 * dotProduct c c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_norm hc_nn) (norm_nonneg X)
    _ = ‖X‖ * dotProduct c c := by ring

private lemma neg_norm_le_dotProduct_sqrt_nystromLMPInv_sandwich {n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] [DecidableEq k] {Û : Matrix n k ℝ} (hÛ : Ûᵀ * Û = 1)
    {θ : k → ℝ} {lam_k μ : ℝ} (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i)
    (X : Matrix n n ℝ) (c : n → ℝ) :
    -(‖X‖ * dotProduct c c) ≤ dotProduct c
      ((CFC.sqrt (nystromLMPInv Û θ lam_k μ) * X *
        CFC.sqrt (nystromLMPInv Û θ lam_k μ)) *ᵥ c) := by
  have h := dotProduct_sqrt_nystromLMPInv_sandwich_le hÛ hlam_μ hθ (-X) c
  rw [Matrix.mul_neg, Matrix.neg_mul, neg_mulVec, dotProduct_neg, norm_neg] at h; linarith

private lemma splitPrecondShifted_expand {n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] [DecidableEq k] {A E ℰ : Matrix n n ℝ} {Û : Matrix n k ℝ} {θ : k → ℝ}
    {lam_k μ : ℝ} (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    splitPrecondShifted A Û θ lam_k μ = (μ • (1 - Û * Ûᵀ) + (lam_k + μ) • (Û * Ûᵀ)) +
      CFC.sqrt (nystromLMPInv Û θ lam_k μ) * E * CFC.sqrt (nystromLMPInv Û θ lam_k μ) +
      CFC.sqrt (nystromLMPInv Û θ lam_k μ) * ℰ * CFC.sqrt (nystromLMPInv Û θ lam_k μ) := by
  rw [splitPrecondShifted_def, show A + μ • 1 = (Û * diagonal θ * Ûᵀ + μ • 1) + E + ℰ by
    rw [hDecomp]; abel, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    sqrt_nystromLMPInv_mul_approx_shifted_mul_sqrt hÛ hlam_μ hθ]

end SpectralHelpers

/-! ### 2. Extremal Eigenvalue and Spectral Condition Number Bounds -/

section MainBounds

variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- **Upper bound on the largest split-preconditioned eigenvalue**:
`λ_max(P̂⁻¹/² (A + μ I) P̂⁻¹/²) ≤ lam_k + μ + ‖E‖ + ‖ℰ‖`. -/
theorem maxEigenvalue_splitPrecondShifted_le [Nonempty n] {A E ℰ : Matrix n n ℝ} (hA : A.IsSymm)
    {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ)
    (hÛ : Ûᵀ * Û = 1) (hlam_k : 0 ≤ lam_k) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    (isSymm_splitPrecondShifted hA Û θ lam_k μ).maxEigenvalue ≤ lam_k + μ + ‖E‖ + ‖ℰ‖ := by
  refine (isSymm_splitPrecondShifted hA Û θ lam_k μ).maxEigenvalue_le_of_forall_le_dotProduct
    fun c ↦ ?_
  rw [splitPrecondShifted_expand hDecomp hÛ hlam_μ hθ, approx_quad_decomp,
    add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
  have h0 : dotProduct c ((μ • 1 + lam_k • (Û * Ûᵀ)) *ᵥ c) ≤ (lam_k + μ) * dotProduct c c := by
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have h := (Matrix.le_iff.mp (mul_transpose_le_one hÛ)).dotProduct_mulVec_nonneg c
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at h; nlinarith
  linarith [dotProduct_sqrt_nystromLMPInv_sandwich_le hÛ hlam_μ hθ E c,
    dotProduct_sqrt_nystromLMPInv_sandwich_le hÛ hlam_μ hθ ℰ c]

/-- **Lower bound on the smallest split-preconditioned eigenvalue**:
`μ - ‖ℰ‖ ≤ λ_min(P̂⁻¹/² (A + μ I) P̂⁻¹/²)`. -/
theorem le_minEigenvalue_splitPrecondShifted [Nonempty n] {A E ℰ : Matrix n n ℝ} (hA : A.IsSymm)
    (hE : E.PosSemidef) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ}
    (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1) (hlam_k : 0 ≤ lam_k)
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    μ - ‖ℰ‖ ≤ (isSymm_splitPrecondShifted hA Û θ lam_k μ).minEigenvalue := by
  refine (isSymm_splitPrecondShifted hA Û θ lam_k μ).le_minEigenvalue_of_forall_dotProduct_le
    fun c ↦ ?_
  rw [splitPrecondShifted_expand hDecomp hÛ hlam_μ hθ, approx_quad_decomp,
    add_mulVec, add_mulVec, dotProduct_add, dotProduct_add]
  have h0 : μ * dotProduct c c ≤ dotProduct c ((μ • 1 + lam_k • (Û * Ûᵀ)) *ᵥ c) := by
    rw [add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hUU : 0 ≤ dotProduct c ((Û * Ûᵀ) *ᵥ c) := by
      simpa [star_trivial] using
        (Matrix.le_iff.mp (mul_transpose_nonneg Û)).dotProduct_mulVec_nonneg c
    nlinarith
  have hE_ge : 0 ≤ dotProduct c
      ((CFC.sqrt (nystromLMPInv Û θ lam_k μ) * E *
        CFC.sqrt (nystromLMPInv Û θ lam_k μ)) *ᵥ c) := by
    rw [dotProduct_sandwich_eq (transpose_cfcSqrt (nystromLMPInv Û θ lam_k μ))]
    simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg _
  linarith [neg_norm_le_dotProduct_sqrt_nystromLMPInv_sandwich hÛ hlam_μ hθ ℰ c]

/-- **Lower bound on the largest split-preconditioned eigenvalue**: when `k` is nonempty,
`lam_k + μ - ‖ℰ‖ ≤ λ_max(P̂⁻¹/² (A + μ I) P̂⁻¹/²)`. -/
theorem le_maxEigenvalue_splitPrecondShifted [Nonempty k] {A E ℰ : Matrix n n ℝ} (hA : A.IsSymm)
    (hE : E.PosSemidef) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ}
    (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1) (hlam_μ : 0 < lam_k + μ)
    (hθ : ∀ i, lam_k ≤ θ i) :
    lam_k + μ - ‖ℰ‖ ≤ (isSymm_splitPrecondShifted hA Û θ lam_k μ).maxEigenvalue := by
  obtain ⟨i₀⟩ := ‹Nonempty k›
  let v : n → ℝ := Û *ᵥ Pi.single i₀ 1
  have hv_dot : dotProduct v v = 1 := by
    dsimp [v]; rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hÛ, one_mulVec]; simp
  have hhi := (isSymm_splitPrecondShifted hA Û θ lam_k μ).dotProduct_mulVec_le_maxEigenvalue_mul v
  rw [hv_dot, mul_one] at hhi; refine le_trans ?_ hhi
  rw [splitPrecondShifted_expand hDecomp hÛ hlam_μ hθ, add_mulVec, add_mulVec,
    dotProduct_add, dotProduct_add]
  have h0 : dotProduct v ((μ • (1 - Û * Ûᵀ) + (lam_k + μ) • (Û * Ûᵀ)) *ᵥ v) = lam_k + μ := by
    have hcompl_v : (1 - Û * Ûᵀ) *ᵥ v = 0 := by
      dsimp [v]; rw [mulVec_mulVec, one_sub_mul_transpose_mul_self hÛ, zero_mulVec]
    have hproj_v : (Û * Ûᵀ) *ᵥ v = v := by
      dsimp [v]; rw [mulVec_mulVec, mul_transpose_mul_self_of_orthogonal hÛ]
    rw [add_mulVec, smul_mulVec, hcompl_v, smul_zero, zero_add, smul_mulVec, hproj_v,
      dotProduct_smul, smul_eq_mul, hv_dot, mul_one]
  have hE_ge : 0 ≤ dotProduct v
      ((CFC.sqrt (nystromLMPInv Û θ lam_k μ) * E *
        CFC.sqrt (nystromLMPInv Û θ lam_k μ)) *ᵥ v) := by
    rw [dotProduct_sandwich_eq (transpose_cfcSqrt (nystromLMPInv Û θ lam_k μ))]
    simpa only [star_trivial] using hE.dotProduct_mulVec_nonneg _
  have hℰ_ge := neg_norm_le_dotProduct_sqrt_nystromLMPInv_sandwich hÛ hlam_μ hθ ℰ v
  rw [hv_dot, mul_one] at hℰ_ge; linarith

/-- **Upper bound on the smallest split-preconditioned eigenvalue**:
`λ_min(P̂⁻¹/² (A + μ I) P̂⁻¹/²) ≤ λ_min(A) + μ`. -/
theorem minEigenvalue_splitPrecondShifted_le [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsSymm)
    {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosSemidef)
    (hÛ : Ûᵀ * Û = 1) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    (isSymm_splitPrecondShifted hA Û θ lam_k μ).minEigenvalue ≤ hA.minEigenvalue + μ := by
  obtain ⟨v, hv1, heig⟩ := hA.exists_unit_eigenvector_minEigenvalue
  set P_inv := nystromLMPInv Û θ lam_k μ
  have hP_pd : P_inv.PosDef := posDef_nystromLMPInv hÛ hlam_μ hθ
  set S := CFC.sqrt P_inv
  have hS_unit : IsUnit S.det :=
    (isUnit_iff_isUnit_det S).mp (hP_pd.isStrictlyPositive.isUnit_cfcSqrt P_inv)
  have hS_tr : Sᵀ = S := transpose_cfcSqrt P_inv
  let w : n → ℝ := S⁻¹ *ᵥ v
  have hSw : S *ᵥ w = v := by dsimp [w]; rw [mulVec_mulVec, mul_nonsing_inv S hS_unit, one_mulVec]
  have hw_ge_one : 1 ≤ dotProduct w w := by
    have hww : dotProduct w w = dotProduct v (nystromLMP Û θ lam_k μ *ᵥ v) := by
      dsimp [w]
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hS_tr, mulVec_mulVec,
        ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self P_inv hP_pd.posSemidef.nonneg,
        inv_nystromLMPInv hÛ hlam_μ hθ, dotProduct_comm]
    have h1 := (Matrix.le_iff.mp (one_le_nystromLMP Û hlam_μ hθ)).dotProduct_mulVec_nonneg v
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg, hv1] at h1
    rwa [hww]
  have hpsd_split : (splitPrecondShifted A Û θ lam_k μ).PosSemidef := by
    have htr : (CFC.sqrt (nystromLMPInv Û θ lam_k μ))ᴴ = CFC.sqrt (nystromLMPInv Û θ lam_k μ) := by
      rw [conjTranspose_eq_transpose_of_trivial, transpose_cfcSqrt]
    rw [splitPrecondShifted_def]; nth_rewrite 2 [← htr]
    exact hAμ.mul_mul_conjTranspose_same _
  have hmin_nn : 0 ≤ (isSymm_splitPrecondShifted hA Û θ lam_k μ).minEigenvalue := by
    rw [isSymm_minEigenvalue_congr_eq _ hpsd_split.isHermitian.isSymm rfl]
    exact hpsd_split.minEigenvalue_nonneg
  have hray := (isSymm_splitPrecondShifted hA Û θ lam_k μ).minEigenvalue_mul_dotProduct_le w
  have hquad : dotProduct w (splitPrecondShifted A Û θ lam_k μ *ᵥ w) = hA.minEigenvalue + μ := by
    rw [splitPrecondShifted_def, dotProduct_sandwich_eq hS_tr, hSw, add_mulVec, heig,
      smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul, hv1, mul_one, mul_one]
  rw [hquad] at hray; nlinarith

/-- **Unconditional general inverse-minimum-eigenvalue bound**: holds for all `0 < lam_k + μ`. -/
theorem inv_minEigenvalue_splitPrecondShifted_le_general [Nonempty n] {A E ℰ : Matrix n n ℝ}
    (hA : A.IsSymm) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef)
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hμ : 0 ≤ μ) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    ((posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).isHermitian.isSymm.minEigenvalue)⁻¹ ≤
      (1 / (lam_k + μ)) * (1 + ‖ℰ‖ / (hA.minEigenvalue + μ)) +
        1 / (hA.minEigenvalue + μ) := by
  set H := A + μ • 1; set P := nystromLMP Û θ lam_k μ; set P_inv := nystromLMPInv Û θ lam_k μ
  have hP_pd : P_inv.PosDef := posDef_nystromLMPInv hÛ hlam_μ hθ
  set S_P := CFC.sqrt P_inv; set S_H := CFC.sqrt H
  have hSP_tr : S_Pᵀ = S_P := transpose_cfcSqrt P_inv
  have hSH_tr : S_Hᵀ = S_H := transpose_cfcSqrt H
  have hL_unit : IsUnit (S_P * S_H) :=
    (hP_pd.isStrictlyPositive.isUnit_cfcSqrt P_inv).mul (hAμ.isStrictlyPositive.isUnit_cfcSqrt H)
  have hLLt : (S_P * S_H) * (S_P * S_H)ᵀ = splitPrecondShifted A Û θ lam_k μ := by
    rw [transpose_mul, hSH_tr, hSP_tr, Matrix.mul_assoc, ← Matrix.mul_assoc S_H,
      CFC.sqrt_mul_sqrt_self H hAμ.posSemidef.nonneg, ← Matrix.mul_assoc, splitPrecondShifted_def]
  have hLtL : (S_P * S_H)ᵀ * (S_P * S_H) = S_H * P_inv * S_H := by
    rw [transpose_mul, hSH_tr, hSP_tr, Matrix.mul_assoc, ← Matrix.mul_assoc S_P,
      CFC.sqrt_mul_sqrt_self P_inv hP_pd.posSemidef.nonneg, ← Matrix.mul_assoc]
  have hSH_Pinv_pd : (S_H * P_inv * S_H).PosDef :=
    hLtL ▸ posDef_transpose_mul_self_of_isUnit hL_unit
  have hmin_eq : (posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).isHermitian.isSymm.minEigenvalue =
      hSH_Pinv_pd.isHermitian.isSymm.minEigenvalue := by
    rw [isSymm_minEigenvalue_congr_eq _
        (posDef_self_mul_transpose_of_isUnit hL_unit).isHermitian.isSymm hLLt.symm,
      minEigenvalue_mul_transpose_self_eq_of_isUnit hL_unit,
      isSymm_minEigenvalue_congr_eq _ _ hLtL]
  set R := S_H⁻¹
  have hR_tr : Rᵀ = R := by dsimp [R]; rw [transpose_nonsing_inv, hSH_tr]
  have hinv_sandwich : (S_H * P_inv * S_H)⁻¹ = R * P * R := by
    dsimp [R]; rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_nystromLMPInv hÛ hlam_μ hθ,
      Matrix.mul_assoc]
  have hHR_one : R * H * R = 1 := by
    have hdet : IsUnit S_H.det :=
      (isUnit_iff_isUnit_det S_H).mp (hAμ.isStrictlyPositive.isUnit_cfcSqrt H)
    dsimp [R]
    calc S_H⁻¹ * H * S_H⁻¹ = (S_H⁻¹ * S_H) * (S_H * S_H⁻¹) := by
          rw [← CFC.sqrt_mul_sqrt_self H hAμ.posSemidef.nonneg]; simp only [Matrix.mul_assoc, S_H]
      _ = 1 := by rw [nonsing_inv_mul S_H hdet, mul_nonsing_inv S_H hdet, Matrix.mul_one]
  have hRPR_symm : (R * P * R).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, hR_tr, transpose_nystromLMP, Matrix.mul_assoc]
  rw [hmin_eq, ← hSH_Pinv_pd.maxEigenvalue_inv,
    isSymm_maxEigenvalue_congr_eq _ hRPR_symm hinv_sandwich]
  refine hRPR_symm.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_
  have hRc_sq : dotProduct (R *ᵥ c) (R *ᵥ c) ≤ (1 / (hA.minEigenvalue + μ)) * dotProduct c c := by
    have hid : dotProduct (R *ᵥ c) (R *ᵥ c) = dotProduct c (H⁻¹ *ᵥ c) := by
      dsimp [R]
      rw [dotProduct_mulVec, ← mulVec_transpose, transpose_nonsing_inv, hSH_tr, mulVec_mulVec,
        ← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self H hAμ.posSemidef.nonneg, dotProduct_comm]
    rw [hid, ← norm_inv_shifted_eq hA hAμ]; exact dotProduct_mulVec_le_norm_mul H⁻¹ c
  have hP_decomp : R * P * R = (1 / (lam_k + μ)) •
      (R * (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) * R - R * ℰ * R) + R * (1 - Û * Ûᵀ) * R := by
    dsimp [P]
    rw [nystromLMP_eq_smul_approx_add_compl, show Û * diagonal θ * Ûᵀ + μ • (Û * Ûᵀ) =
      (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) - ℰ by abel, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  rw [hP_decomp, add_mulVec, smul_mulVec, sub_mulVec, dotProduct_add, dotProduct_smul,
    dotProduct_sub, smul_eq_mul]
  have hterm1 : dotProduct c ((R * (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) * R) *ᵥ c) ≤
      dotProduct c c := by
    have hrem_psd : (H - (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ))).PosSemidef := by
      rw [show H - (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) = E + μ • (1 - Û * Ûᵀ) by
        dsimp [H]; rw [hDecomp, smul_sub]; abel]
      exact hE.add ((Matrix.le_iff.mp (mul_transpose_le_one hÛ)).smul hμ)
    have hconj_psd : (1 - R * (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) * R).PosSemidef := by
      rw [show 1 - R * (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) * R =
        R * (H - (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ))) * R by
        rw [Matrix.mul_sub, Matrix.sub_mul, hHR_one]]
      exact hrem_psd.inv_sqrt_conj H
    have h := hconj_psd.dotProduct_mulVec_nonneg c
    rwa [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at h
  have hterm2 : -dotProduct c ((R * ℰ * R) *ᵥ c) ≤
      (‖ℰ‖ / (hA.minEigenvalue + μ)) * dotProduct c c := by
    rw [dotProduct_sandwich_eq hR_tr]
    have h1 := neg_norm_mul_le_dotProduct_mulVec ℰ (R *ᵥ c)
    have h2 := mul_le_mul_of_nonneg_left hRc_sq (norm_nonneg ℰ)
    linarith [show ‖ℰ‖ * (1 / (hA.minEigenvalue + μ) * dotProduct c c) =
      (‖ℰ‖ / (hA.minEigenvalue + μ)) * dotProduct c c by ring]
  have hterm3 : dotProduct c ((R * (1 - Û * Ûᵀ) * R) *ᵥ c) ≤
      (1 / (hA.minEigenvalue + μ)) * dotProduct c c := by
    rw [dotProduct_sandwich_eq hR_tr]
    have h := (Matrix.le_iff.mp (one_sub_mul_transpose_le_one Û)).dotProduct_mulVec_nonneg (R *ᵥ c)
    rw [star_trivial, sub_mulVec, one_mulVec, dotProduct_sub, sub_nonneg] at h
    exact h.trans hRc_sq
  have hsub : dotProduct c ((R * (Û * diagonal θ * Ûᵀ + ℰ + μ • (Û * Ûᵀ)) * R) *ᵥ c) -
      dotProduct c ((R * ℰ * R) *ᵥ c) ≤
      (1 + ‖ℰ‖ / (hA.minEigenvalue + μ)) * dotProduct c c := by linarith
  have hsum12 := mul_le_mul_of_nonneg_left hsub (one_div_nonneg.mpr hlam_μ.le)
  linarith [show (1 / (lam_k + μ)) * ((1 + ‖ℰ‖ / (hA.minEigenvalue + μ)) * dotProduct c c) =
    (1 / (lam_k + μ)) * (1 + ‖ℰ‖ / (hA.minEigenvalue + μ)) * dotProduct c c by ring]

/-- **Sharp repaired inverse-minimum-eigenvalue bound** under `1 ≤ lam_k + μ ∨ ℰ = 0`. -/
theorem inv_minEigenvalue_splitPrecondShifted_le [Nonempty n] {A E ℰ : Matrix n n ℝ}
    (hA : A.IsSymm) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef)
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hμ : 0 ≤ μ) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i)
    (hscale : 1 ≤ lam_k + μ ∨ ℰ = 0) :
    ((posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).isHermitian.isSymm.minEigenvalue)⁻¹ ≤
      1 / (lam_k + μ) + (‖ℰ‖ + 1) / (hA.minEigenvalue + μ) := by
  refine (inv_minEigenvalue_splitPrecondShifted_le_general hA hAμ hE hDecomp hÛ hμ hlam_μ hθ).trans
    ?_
  have hmin_pos : 0 < hA.minEigenvalue + μ := by
    rw [← minEigenvalue_add_smul_one hA μ hAμ.isHermitian.isSymm]
    exact hAμ.isSymm_minEigenvalue_pos
  rcases hscale with h1 | rfl
  · have hmul : (1 / (lam_k + μ)) * (‖ℰ‖ / (hA.minEigenvalue + μ)) ≤
        1 * (‖ℰ‖ / (hA.minEigenvalue + μ)) :=
      mul_le_mul_of_nonneg_right (div_le_one_of_le₀ h1 hlam_μ.le)
        (div_nonneg (norm_nonneg ℰ) hmin_pos.le)
    linarith [show 1 / (lam_k + μ) + (‖ℰ‖ + 1) / (hA.minEigenvalue + μ) =
      1 / (lam_k + μ) + ‖ℰ‖ / (hA.minEigenvalue + μ) + 1 / (hA.minEigenvalue + μ) by ring]
  · rw [norm_zero, zero_div, add_zero, zero_add, mul_one]

/-- **Lower bound on the split-preconditioned condition number**. -/
theorem precondCondLowerBound_le_spectralCond [Nonempty n] [Nonempty k] {A E ℰ : Matrix n n ℝ}
    (hA : A.IsSymm) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef)
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    precondCondLowerBound lam_k μ hA.minEigenvalue ‖ℰ‖ ≤
      (posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).spectralCond := by
  set hPD := posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ
  rw [precondCondLowerBound_def]; refine max_le hPD.one_le_spectralCond ?_
  have hden_pos : 0 < μ + hA.minEigenvalue := by
    have hpos := hAμ.isSymm_minEigenvalue_pos
    rw [minEigenvalue_add_smul_one hA μ hAμ.isHermitian.isSymm] at hpos; linarith
  by_cases hnum : lam_k + μ - ‖ℰ‖ ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg hnum hden_pos.le).trans
      (zero_le_one.trans hPD.one_le_spectralCond)
  · push Not at hnum
    rw [PosDef.spectralCond_def,
      isSymm_maxEigenvalue_congr_eq _ (isSymm_splitPrecondShifted hA Û θ lam_k μ) rfl,
      isSymm_minEigenvalue_congr_eq _ (isSymm_splitPrecondShifted hA Û θ lam_k μ) rfl]
    have hmax := le_maxEigenvalue_splitPrecondShifted hA hE hDecomp hÛ hlam_μ hθ
    have hmin : (isSymm_splitPrecondShifted hA Û θ lam_k μ).minEigenvalue ≤
        μ + hA.minEigenvalue := by
      linarith [minEigenvalue_splitPrecondShifted_le hA hAμ.posSemidef hÛ hlam_μ hθ]
    have hmin_pos : 0 < (isSymm_splitPrecondShifted hA Û θ lam_k μ).minEigenvalue := by
      rw [← isSymm_minEigenvalue_congr_eq hPD.isHermitian.isSymm _ rfl]
      exact hPD.isSymm_minEigenvalue_pos
    exact div_le_div₀ (hnum.le.trans hmax) hmax hmin_pos hmin

/-- **Upper bound on the split-preconditioned condition number (`‖ℰ‖ < μ`)**. -/
theorem spectralCond_le_precondCondUpperBound [Nonempty n] {A E ℰ : Matrix n n ℝ}
    {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef) (hE : E.PosSemidef)
    (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1) (hlam_k : 0 ≤ lam_k)
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) (hμℰ : ‖ℰ‖ < μ) :
    (posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).spectralCond ≤
      precondCondUpperBound lam_k μ ‖E‖ ‖ℰ‖ := by
  have hA : A.IsSymm := by
    rw [show A = (A + μ • 1) - μ • 1 by abel]
    exact hAμ.isHermitian.isSymm.sub (isSymm_one.smul μ)
  have hlo_pos : 0 < μ - ‖ℰ‖ := sub_pos.mpr hμℰ
  have hmax := maxEigenvalue_splitPrecondShifted_le hA hDecomp hÛ hlam_k hlam_μ hθ
  have hmin := le_minEigenvalue_splitPrecondShifted hA hE hDecomp hÛ hlam_k hlam_μ hθ
  have hnum_nn : 0 ≤ lam_k + μ + ‖E‖ + ‖ℰ‖ := by linarith [norm_nonneg E, norm_nonneg ℰ]
  rw [PosDef.spectralCond_def,
    isSymm_maxEigenvalue_congr_eq _ (isSymm_splitPrecondShifted hA Û θ lam_k μ) rfl,
    isSymm_minEigenvalue_congr_eq _ (isSymm_splitPrecondShifted hA Û θ lam_k μ) rfl]
  refine (div_le_div₀ hnum_nn hmax hlo_pos hmin).trans ?_
  rw [precondCondUpperBound_def]; field_simp [hlo_pos.ne']; ring_nf; rfl

/-- **Combined two-sided condition number bounds (`‖ℰ‖ < μ`)**. -/
theorem spectralCond_mem_Icc_precondCondBounds [Nonempty n] [Nonempty k] {A E ℰ : Matrix n n ℝ}
    (hA : A.IsSymm) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef)
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hlam_k : 0 ≤ lam_k) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) (hμℰ : ‖ℰ‖ < μ) :
    (posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).spectralCond ∈
      Set.Icc (precondCondLowerBound lam_k μ hA.minEigenvalue ‖ℰ‖)
        (precondCondUpperBound lam_k μ ‖E‖ ‖ℰ‖) :=
  ⟨precondCondLowerBound_le_spectralCond hA hAμ hE hDecomp hÛ hlam_μ hθ,
    spectralCond_le_precondCondUpperBound hAμ hE hDecomp hÛ hlam_k hlam_μ hθ hμℰ⟩

/-- **Unconditional general SPD condition number bound** for `A.PosSemidef` and
`(A + μ • 1).PosDef`, valid for all `0 < lam_k + μ`. -/
theorem spectralCond_le_precondCondSpdGeneralUpperBound_of_posSemidef [Nonempty n]
    {A E ℰ : Matrix n n ℝ} (hApsd : A.PosSemidef) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ}
    (hAμ : (A + μ • 1).PosDef) (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ)
    (hÛ : Ûᵀ * Û = 1) (hμ : 0 ≤ μ) (hlam_k : 0 ≤ lam_k) (hlam_μ : 0 < lam_k + μ)
    (hθ : ∀ i, lam_k ≤ θ i) :
    (posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).spectralCond ≤
      precondCondSpdGeneralUpperBound lam_k μ hApsd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ := by
  set hPD := posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ
  have hmax := maxEigenvalue_splitPrecondShifted_le hApsd.isHermitian.isSymm hDecomp hÛ hlam_k
    hlam_μ hθ
  have hinv_min := inv_minEigenvalue_splitPrecondShifted_le_general hApsd.isHermitian.isSymm
    hAμ hE hDecomp hÛ hμ hlam_μ hθ
  have hinv_nn : 0 ≤ (hPD.isHermitian.isSymm.minEigenvalue)⁻¹ :=
    inv_nonneg.mpr hPD.isSymm_minEigenvalue_pos.le
  have hnum_nn : 0 ≤ lam_k + μ + ‖E‖ + ‖ℰ‖ := by linarith [norm_nonneg E, norm_nonneg ℰ]
  rw [PosDef.spectralCond_def, div_eq_mul_inv, precondCondSpdGeneralUpperBound_def,
    isSymm_maxEigenvalue_congr_eq _
      (isSymm_splitPrecondShifted hApsd.isHermitian.isSymm Û θ lam_k μ) rfl]
  exact mul_le_mul hmax hinv_min hinv_nn hnum_nn

/-- **Unconditional general SPD condition number bound for `A.PosDef` and `0 ≤ μ`**. -/
theorem spectralCond_le_precondCondSpdGeneralUpperBound [Nonempty n]
    {A E ℰ : Matrix n n ℝ} (hApd : A.PosDef) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ}
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hμ : 0 ≤ μ) (hlam_k : 0 ≤ lam_k) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd hμ) hÛ hlam_μ hθ).spectralCond ≤
      precondCondSpdGeneralUpperBound lam_k μ hApd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ :=
  spectralCond_le_precondCondSpdGeneralUpperBound_of_posSemidef hApd.posSemidef
    (posDef_shifted_of_posDef hApd hμ) hE hDecomp hÛ hμ hlam_k hlam_μ hθ

/-- **Sharp repaired verbatim SPD condition number bound** for `A.PosSemidef` and
`(A + μ • 1).PosDef` under `1 ≤ lam_k + μ ∨ ℰ = 0`. -/
theorem spectralCond_le_precondCondSpdUpperBound_of_posSemidef [Nonempty n]
    {A E ℰ : Matrix n n ℝ} (hApsd : A.PosSemidef) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ}
    (hAμ : (A + μ • 1).PosDef) (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ)
    (hÛ : Ûᵀ * Û = 1) (hμ : 0 ≤ μ) (hlam_k : 0 ≤ lam_k) (hlam_μ : 0 < lam_k + μ)
    (hθ : ∀ i, lam_k ≤ θ i) (hscale : 1 ≤ lam_k + μ ∨ ℰ = 0) :
    (posDef_splitPrecondShifted hAμ hÛ hlam_μ hθ).spectralCond ≤
      precondCondSpdUpperBound lam_k μ hApsd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ := by
  refine (spectralCond_le_precondCondSpdGeneralUpperBound_of_posSemidef hApsd hAμ hE hDecomp hÛ
    hμ hlam_k hlam_μ hθ).trans ?_
  have hmin_pos : 0 < hApsd.isHermitian.isSymm.minEigenvalue + μ := by
    rw [← minEigenvalue_add_smul_one hApsd.isHermitian.isSymm μ hAμ.isHermitian.isSymm]
    exact hAμ.isSymm_minEigenvalue_pos
  exact (precondCondSpdGeneralUpperBound_le_iff hlam_μ hmin_pos (norm_nonneg E)
    (norm_nonneg ℰ)).mpr (hscale.imp id fun h0 ↦ by rw [h0, norm_zero])

/-- **Sharp repaired verbatim SPD condition number bound for `A.PosDef` and `0 ≤ μ`** under
`1 ≤ lam_k + μ ∨ ℰ = 0`. -/
theorem spectralCond_le_precondCondSpdUpperBound [Nonempty n]
    {A E ℰ : Matrix n n ℝ} (hApd : A.PosDef) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ}
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ) (hÛ : Ûᵀ * Û = 1)
    (hμ : 0 ≤ μ) (hlam_k : 0 ≤ lam_k) (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i)
    (hscale : 1 ≤ lam_k + μ ∨ ℰ = 0) :
    (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd hμ) hÛ hlam_μ hθ).spectralCond ≤
      precondCondSpdUpperBound lam_k μ hApd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ :=
  spectralCond_le_precondCondSpdUpperBound_of_posSemidef hApd.posSemidef
    (posDef_shifted_of_posDef hApd hμ) hE hDecomp hÛ hμ hlam_k hlam_μ hθ hscale

/-- **Exact-precision Frangella–Tropp–Udell two-sided specialization (`ℰ = 0`, `0 < μ`)**. -/
theorem spectralCond_exact_nystrom_mem_Icc [Nonempty n] [Nonempty k] {A E : Matrix n n ℝ}
    (hA : A.IsSymm) {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hAμ : (A + μ • 1).PosDef)
    (hE : E.PosSemidef) (hDecomp : A = Û * diagonal θ * Ûᵀ + E) (hÛ : Ûᵀ * Û = 1)
    (hlam_k : 0 ≤ lam_k) (hθ : ∀ i, lam_k ≤ θ i) (hμ : 0 < μ) :
    (posDef_splitPrecondShifted hAμ hÛ (by linarith) hθ).spectralCond ∈
      Set.Icc (max 1 ((lam_k + μ) / (μ + hA.minEigenvalue))) (1 + (lam_k + ‖E‖) / μ) := by
  have hmem := spectralCond_mem_Icc_precondCondBounds hA hAμ hE (ℰ := 0)
    (by simpa using hDecomp) hÛ hlam_k (by linarith) hθ (by simpa using hμ)
  simpa only [norm_zero, precondCondLowerBound_zero_err, precondCondUpperBound_zero_err] using hmem

/-- **Exact-precision Frangella–Tropp–Udell SPD specialization (`ℰ = 0`)**. -/
theorem spectralCond_exact_nystrom_spd_le [Nonempty n] {A E : Matrix n n ℝ} (hApd : A.PosDef)
    {Û : Matrix n k ℝ} {θ : k → ℝ} {lam_k μ : ℝ} (hE : E.PosSemidef)
    (hDecomp : A = Û * diagonal θ * Ûᵀ + E) (hÛ : Ûᵀ * Û = 1) (hμ : 0 ≤ μ) (hlam_k : 0 ≤ lam_k)
    (hlam_μ : 0 < lam_k + μ) (hθ : ∀ i, lam_k ≤ θ i) :
    (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd hμ) hÛ hlam_μ hθ).spectralCond ≤
      (lam_k + μ + ‖E‖) *
        (1 / (lam_k + μ) + 1 / (hApd.isHermitian.isSymm.minEigenvalue + μ)) := by
  have hle := spectralCond_le_precondCondSpdUpperBound hApd hE (ℰ := 0)
    (by simpa using hDecomp) hÛ hμ hlam_k hlam_μ hθ (Or.inr rfl)
  simpa only [norm_zero, precondCondSpdUpperBound_zero_err] using hle

end MainBounds

/-! ### 3. Concrete `Fin 2` and `Fin 3` Perturbed Witness and Counterexamples -/

section Witnesses

private lemma maxEigenvalue_diagonal_two {a b : ℝ} (hab : b ≤ a)
    (hS : (diagonal ![a, b]).IsSymm) : hS.maxEigenvalue = a := by
  refine le_antisymm (hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
  · simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (c 1)]
  · have hv : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by ext i; fin_cases i <;> simp [mulVec_diagonal])).2

private lemma minEigenvalue_diagonal_two {a b : ℝ} (hab : b ≤ a)
    (hS : (diagonal ![a, b]).IsSymm) : hS.minEigenvalue = b := by
  refine le_antisymm ?_ (hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · have hv : (![0, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num at this
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by ext i; fin_cases i <;> simp [mulVec_diagonal])).1
  · simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; nlinarith [sq_nonneg (c 0)]

private lemma minEigenvalue_diagonal_three {a b d : ℝ} (hab : a ≤ b) (had : a ≤ d)
    (hS : (diagonal ![a, b, d]).IsSymm) : hS.minEigenvalue = a := by
  refine le_antisymm ?_ (hS.le_minEigenvalue_of_forall_dotProduct_le fun c ↦ ?_)
  · have hv : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num at this
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by ext i; fin_cases i <;> simp [mulVec_diagonal])).1
  · simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]

private lemma maxEigenvalue_diagonal_three {a b d : ℝ} (hab : a ≤ b) (hdb : d ≤ b)
    (hS : (diagonal ![a, b, d]).IsSymm) : hS.maxEigenvalue = b := by
  refine le_antisymm (hS.maxEigenvalue_le_of_forall_le_dotProduct fun c ↦ ?_) ?_
  · simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 2)]
  · have hv : (![0, 1, 0] : Fin 3 → ℝ) ≠ 0 := fun h0 ↦ by have := congrFun h0 1; norm_num at this
    exact (hS.eigenvalue_mem_Icc_of_mulVec_eq_smul hv
      (by ext i; fin_cases i <;> simp [mulVec_diagonal])).2

private lemma norm_diagonal_two {a b : ℝ} : ‖diagonal ![a, b]‖ = max |a| |b| := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).mpr fun i ↦
    by fin_cases i <;> simp) (max_le (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 0)
      (by simpa using norm_le_pi_norm (![a, b] : Fin 2 → ℝ) 1))

private lemma norm_diagonal_three {a b c : ℝ} :
    ‖diagonal ![a, b, c]‖ = max |a| (max |b| |c|) := by
  rw [l2_opNorm_diagonal]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg a))).mpr fun i ↦
    by fin_cases i <;> simp) (max_le (by simpa using norm_le_pi_norm (![a, b, c] : Fin 3 → ℝ) 0)
      (max_le (by simpa using norm_le_pi_norm (![a, b, c] : Fin 3 → ℝ) 1)
        (by simpa using norm_le_pi_norm (![a, b, c] : Fin 3 → ℝ) 2)))

/-- **Perturbed mixed-precision witness on `Fin 2` (`E ≠ 0`, `ℰ ≠ 0`)**: strict chain
`1 < 11 / 3 = b_low < 13 / 3 = κ₂ < 21 / 2 = b_uppspd < 14 = b_upp`. -/
theorem exists_perturbed_precondCondBounds_witness_fin_two :
    ∃ (A E ℰ : Matrix (Fin 2) (Fin 2) ℝ) (Û : Matrix (Fin 2) (Fin 1) ℝ) (θ : Fin 1 → ℝ)
      (hApd : A.PosDef) (hÛ : Ûᵀ * Û = 1) (hθ : ∀ i, (10 : ℝ) ≤ θ i),
      E.PosSemidef ∧ A = Û * diagonal θ * Ûᵀ + E + ℰ ∧ E ≠ 0 ∧ ℰ ≠ 0 ∧ ‖ℰ‖ < 2 ∧
      precondCondLowerBound 10 2 hApd.isHermitian.isSymm.minEigenvalue ‖ℰ‖ = 11 / 3 ∧
      (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd (by norm_num : (0 : ℝ) ≤ 2))
        hÛ (by norm_num : (0 : ℝ) < 10 + 2) hθ).spectralCond = 13 / 3 ∧
      precondCondSpdUpperBound 10 2 hApd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ = 21 / 2 ∧
      precondCondUpperBound 10 2 ‖E‖ ‖ℰ‖ = 14 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![11, 1]
  let E : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![0, 1]
  let ℰ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 0]
  let Û : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]; let θ : Fin 1 → ℝ := ![10]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hE : E.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hÛ : Ûᵀ * Û = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Û, Matrix.mul_apply, Fin.sum_univ_two]
  have hθ : ∀ i, (10 : ℝ) ≤ θ i := fun i ↦ by fin_cases i; simp [θ]
  have hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, E, ℰ, Û, θ, vecMul, dotProduct]; norm_num
  have hE_ne : E ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h0; simp [E] at this
  have hℰ_ne : ℰ ≠ 0 := fun h0 ↦ by
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; simp [ℰ] at this
  have hE_norm : ‖E‖ = 1 := by
    rw [show E = diagonal ![0, 1] from rfl, norm_diagonal_two]; norm_num
  have hℰ_norm : ‖ℰ‖ = 1 := by
    rw [show ℰ = diagonal ![1, 0] from rfl, norm_diagonal_two]; norm_num
  have hA_min : hApd.isHermitian.isSymm.minEigenvalue = 1 :=
    minEigenvalue_diagonal_two (by norm_num) hApd.isHermitian.isSymm
  have hPinv_one : nystromLMPInv Û θ 10 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nystromLMPInv_def, spectralLMPInv_def, Û, θ, vecHead, Function.swap]; norm_num
  have hsplit_eq : splitPrecondShifted A Û θ 10 2 = diagonal ![13, 3] := by
    rw [splitPrecondShifted_def, hPinv_one, CFC.sqrt_one, Matrix.one_mul, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
  set hPD := posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd (by norm_num : (0 : ℝ) ≤ 2))
    hÛ (by norm_num : (0 : ℝ) < 10 + 2) hθ
  have hcond : hPD.spectralCond = 13 / 3 := by
    rw [PosDef.spectralCond_def,
      isSymm_maxEigenvalue_congr_eq _ (isSymm_diagonal ![13, 3]) hsplit_eq,
      isSymm_minEigenvalue_congr_eq _ (isSymm_diagonal ![13, 3]) hsplit_eq,
      maxEigenvalue_diagonal_two (by norm_num) _, minEigenvalue_diagonal_two (by norm_num) _]
  refine ⟨A, E, ℰ, Û, θ, hApd, hÛ, hθ, hE, hDecomp, hE_ne, hℰ_ne, by linarith, ?_, hcond, ?_, ?_⟩
  · rw [precondCondLowerBound_def, hA_min, hℰ_norm]; norm_num
  · rw [precondCondSpdUpperBound_def, hA_min, hE_norm, hℰ_norm]; norm_num
  · rw [precondCondUpperBound_def, hE_norm, hℰ_norm]; norm_num

/-- **Compiling `Fin 2` erratum counterexample**: when `0 < lam_k + μ < 1` (`IsLeast (Set.range θ)
(1 / 100)`) and `ℰ ≠ 0`, `(minEigenvalue)⁻¹ = 490 > 1139 / 10` and
`spectralCond = 49 > 1139 / 25 = b_uppspd`. -/
theorem exists_counterexample_precondCondSpdUpperBound_fin_two :
    ∃ (A E ℰ : Matrix (Fin 2) (Fin 2) ℝ) (Û : Matrix (Fin 2) (Fin 2) ℝ) (θ : Fin 2 → ℝ)
      (hApd : A.PosDef) (hÛ : Ûᵀ * Û = 1) (hθ : ∀ i, (1 / 100 : ℝ) ≤ θ i),
      StrictMono θ ∧ IsLeast (Set.range θ) (1 / 100 : ℝ) ∧ (∀ i, 0 < θ i) ∧
      E.PosSemidef ∧ ℰ.IsSymm ∧ A = Û * diagonal θ * Ûᵀ + E + ℰ ∧ E = 0 ∧
      ((posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd le_rfl)
        hÛ (by norm_num : (0 : ℝ) < 1 / 100 + 0) hθ).isHermitian.isSymm.minEigenvalue)⁻¹ >
          1 / (1 / 100 + 0) + (‖ℰ‖ + 1) / (hApd.isHermitian.isSymm.minEigenvalue + 0) ∧
      (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd le_rfl)
        hÛ (by norm_num : (0 : ℝ) < 1 / 100 + 0) hθ).spectralCond >
          precondCondSpdUpperBound (1 / 100) 0 hApd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1 / 10, 1 / 10]
  let E : Matrix (Fin 2) (Fin 2) ℝ := 0
  let ℰ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![9 / 100, -39 / 100]
  let Û : Matrix (Fin 2) (Fin 2) ℝ := 1; let θ : Fin 2 → ℝ := ![1 / 100, 49 / 100]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hÛ : Ûᵀ * Û = 1 := by simp [Û]
  have hθ : ∀ i, (1 / 100 : ℝ) ≤ θ i := fun i ↦ by fin_cases i <;> simp [θ]; norm_num
  have hθ_mono : StrictMono θ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [θ] at hab ⊢; norm_num
  have hθ_least : IsLeast (Set.range θ) (1 / 100 : ℝ) :=
    ⟨⟨0, by simp [θ]⟩, by rintro _ ⟨i, rfl⟩; exact hθ i⟩
  have hθ_pos : ∀ i, 0 < θ i := fun i ↦ by fin_cases i <;> simp [θ]
  have hDecomp : A = Û * diagonal θ * Ûᵀ + E + ℰ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, E, ℰ, Û, θ] <;> norm_num
  have hℰ_norm : ‖ℰ‖ = 39 / 100 := by
    rw [show ℰ = diagonal ![9 / 100, -39 / 100] from rfl, norm_diagonal_two]; norm_num
  have hA_min : hApd.isHermitian.isSymm.minEigenvalue = 1 / 10 :=
    minEigenvalue_diagonal_two (by norm_num) hApd.isHermitian.isSymm
  have hsqrt_eq : CFC.sqrt (nystromLMPInv Û θ (1 / 100) 0) = diagonal ![1, 1 / 7] := by
    have hd : ∀ i, 0 < θ i + 0 := fun i ↦ by fin_cases i <;> simp [θ]
    have hsq_fn : (fun i ↦ Real.sqrt (((1 / 100 : ℝ) + 0) * (θ i + 0)⁻¹)) = ![1, 1 / 7] := by
      ext i; fin_cases i
      · simp [θ]
      · change Real.sqrt ((1 / 100 + 0) * (49 / 100 + 0)⁻¹) = 1 / 7
        rw [show ((1 / 100 : ℝ) + 0) * (49 / 100 + 0)⁻¹ = (1 / 7) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
    rw [cfcSqrt_nystromLMPInv hÛ (by norm_num) hd, hsq_fn]; simp [Û]
  have hsplit_eq : splitPrecondShifted A Û θ (1 / 100) 0 = diagonal ![1 / 10, 1 / 490] := by
    rw [splitPrecondShifted_def, hsqrt_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  set hPD := posDef_splitPrecondShifted
    (posDef_shifted_of_posDef hApd le_rfl) hÛ (by norm_num : (0 : ℝ) < 1 / 100 + 0) hθ
  have hmin_split : hPD.isHermitian.isSymm.minEigenvalue = 1 / 490 := by
    rw [isSymm_minEigenvalue_congr_eq _ (isSymm_diagonal ![1 / 10, 1 / 490]) hsplit_eq]
    exact minEigenvalue_diagonal_two (by norm_num) _
  have hmax_split : hPD.isHermitian.isSymm.maxEigenvalue = 1 / 10 := by
    rw [isSymm_maxEigenvalue_congr_eq _ (isSymm_diagonal ![1 / 10, 1 / 490]) hsplit_eq]
    exact maxEigenvalue_diagonal_two (by norm_num) _
  refine ⟨A, E, ℰ, Û, θ, hApd, hÛ, hθ, hθ_mono, hθ_least, hθ_pos, PosSemidef.zero,
    isSymm_diagonal _, hDecomp, rfl, ?_, ?_⟩
  · rw [hmin_split, hA_min, hℰ_norm]; norm_num
  · rw [PosDef.spectralCond_def, hmax_split, hmin_split, precondCondSpdUpperBound_def,
      hA_min, show ‖E‖ = 0 from norm_zero, hℰ_norm]; norm_num

/-- **Compiling strict low-rank (`k = 2 < 3 = n`) erratum counterexample**: exhibits SPD
`A : Matrix (Fin 3) (Fin 3) ℝ` and rank-2 Nyström approximation with strictly decreasing positive
eigenvalues `θ = ![9 / 4, 1 / 1600]` (`IsLeast (Set.range θ) (1 / 1600)`) and exact residual
`E = A - (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ` where `spectralCond = 7200 > b_uppspd`. -/
theorem exists_counterexample_precondCondSpdUpperBound_low_rank :
    ∃ (A E ℰ : Matrix (Fin 3) (Fin 3) ℝ) (X Û : Matrix (Fin 3) (Fin 2) ℝ) (θ : Fin 2 → ℝ)
      (hApd : A.PosDef) (hÛ : Ûᵀ * Û = 1) (hθ : ∀ i, (1 / 1600 : ℝ) ≤ θ i),
      StrictAnti θ ∧ IsLeast (Set.range θ) (1 / 1600 : ℝ) ∧ (∀ i, 0 < θ i) ∧
      Fintype.card (Fin 2) < Fintype.card (Fin 3) ∧ E.PosSemidef ∧ ℰ.IsSymm ∧
      E = A - (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ ∧
      ℰ = (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ - Û * diagonal θ * Ûᵀ ∧
      A = Û * diagonal θ * Ûᵀ + E + ℰ ∧
      ((posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd le_rfl)
        hÛ (by norm_num : (0 : ℝ) < 1 / 1600 + 0) hθ).isHermitian.isSymm.minEigenvalue)⁻¹ >
          1 / (1 / 1600 + 0) + (‖ℰ‖ + 1) / (hApd.isHermitian.isSymm.minEigenvalue + 0) ∧
      (posDef_splitPrecondShifted (posDef_shifted_of_posDef hApd le_rfl)
        hÛ (by norm_num : (0 : ℝ) < 1 / 1600 + 0) hθ).spectralCond >
          precondCondSpdUpperBound (1 / 1600) 0 hApd.isHermitian.isSymm.minEigenvalue ‖E‖ ‖ℰ‖ := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![1 / 2, 1, 1 / 2]
  let X : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![0, 1], ![0, 0]]
  let Û : Matrix (Fin 3) (Fin 2) ℝ := X; let θ : Fin 2 → ℝ := ![9 / 4, 1 / 1600]
  let E : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![0, 0, 1 / 2]
  let ℰ : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![-7 / 4, 1599 / 1600, 0]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hE : E.PosSemidef := PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hÛ : Ûᵀ * Û = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Û, X, Matrix.mul_apply, Fin.sum_univ_three]
  have hθ : ∀ i, (1 / 1600 : ℝ) ≤ θ i := fun i ↦ by fin_cases i <;> simp [θ]; norm_num
  have hθ_anti : StrictAnti θ := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [θ] at hab ⊢; norm_num
  have hθ_least : IsLeast (Set.range θ) (1 / 1600 : ℝ) :=
    ⟨⟨1, by simp [θ]⟩, by rintro _ ⟨i, rfl⟩; exact hθ i⟩
  have hθ_pos : ∀ i, 0 < θ i := fun i ↦ by fin_cases i <;> simp [θ]
  have hXtAX : Xᵀ * A * X = diagonal ![1 / 2, 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply, Fin.sum_univ_three]
  have hAX : A * X = Matrix.of ![![(1 / 2 : ℝ), 0], ![0, 1], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply, Fin.sum_univ_three]
  have hpinv : (diagonal ![(1 / 2 : ℝ), 1]).pinv = diagonal ![2, 1] := by
    have hpd : (diagonal ![(1 / 2 : ℝ), 1]).PosDef :=
      PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
    rw [Matrix.IsUnit.pinv_eq_inv hpd.isUnit]; refine inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAN : (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ = diagonal ![1 / 2, 1, 0] := by
    rw [hXtAX, hpinv, hAX]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul, dotProduct]
  have hE_eq : E = A - (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ := by
    rw [hAN]; ext i j; fin_cases i <;> fin_cases j <;> simp [E, A]
  have hℰ_eq : ℰ = (A * X) * (Xᵀ * A * X).pinv * (A * X)ᵀ - Û * diagonal θ * Ûᵀ := by
    rw [hAN]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [ℰ, Û, X, θ, vecMul, dotProduct] <;> norm_num
  have hE_norm : ‖E‖ = 1 / 2 := by
    rw [show E = diagonal ![0, 0, 1 / 2] from rfl, norm_diagonal_three]; norm_num
  have hℰ_norm : ‖ℰ‖ = 7 / 4 := by
    rw [show ℰ = diagonal ![-7 / 4, 1599 / 1600, 0] from rfl, norm_diagonal_three]; norm_num
  have hA_min : hApd.isHermitian.isSymm.minEigenvalue = 1 / 2 :=
    minEigenvalue_diagonal_three (by norm_num) le_rfl hApd.isHermitian.isSymm
  have hsqrt_eq : CFC.sqrt (nystromLMPInv Û θ (1 / 1600) 0) = diagonal ![1 / 60, 1, 1] := by
    have hd : ∀ i, 0 < θ i + 0 := fun i ↦ by fin_cases i <;> simp [θ]
    have hsq_fn : (fun i ↦ Real.sqrt (((1 / 1600 : ℝ) + 0) * (θ i + 0)⁻¹)) = ![1 / 60, 1] := by
      ext i; fin_cases i
      · change Real.sqrt ((1 / 1600 + 0) * (9 / 4 + 0)⁻¹) = 1 / 60
        rw [show ((1 / 1600 : ℝ) + 0) * (9 / 4 + 0)⁻¹ = (1 / 60) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      · simp [θ]
    rw [cfcSqrt_nystromLMPInv hÛ (by norm_num) hd, hsq_fn]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Û, X, vecMul, dotProduct, vecHead, vecTail, Function.swap]
  have hsplit_eq :
      splitPrecondShifted A Û θ (1 / 1600) 0 = diagonal ![1 / 7200, 1, 1 / 2] := by
    rw [splitPrecondShifted_def, hsqrt_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_three]; norm_num
  set hPD := posDef_splitPrecondShifted
    (posDef_shifted_of_posDef hApd le_rfl) hÛ (by norm_num : (0 : ℝ) < 1 / 1600 + 0) hθ
  have hmin_split : hPD.isHermitian.isSymm.minEigenvalue = 1 / 7200 := by
    rw [isSymm_minEigenvalue_congr_eq _ (isSymm_diagonal ![1 / 7200, 1, 1 / 2]) hsplit_eq]
    exact minEigenvalue_diagonal_three (by norm_num) (by norm_num) _
  have hmax_split : hPD.isHermitian.isSymm.maxEigenvalue = 1 := by
    rw [isSymm_maxEigenvalue_congr_eq _ (isSymm_diagonal ![1 / 7200, 1, 1 / 2]) hsplit_eq]
    exact maxEigenvalue_diagonal_three (by norm_num) (by norm_num) _
  refine ⟨A, E, ℰ, X, Û, θ, hApd, hÛ, hθ, hθ_anti, hθ_least, hθ_pos, by simp, hE,
    isSymm_diagonal _, hE_eq, hℰ_eq, by rw [hE_eq, hℰ_eq]; abel, ?_, ?_⟩
  · rw [hmin_split, hA_min, hℰ_norm]; norm_num
  · rw [PosDef.spectralCond_def, hmax_split, hmin_split, precondCondSpdUpperBound_def,
      hA_min, hE_norm, hℰ_norm]; norm_num

end Witnesses

end Papers.arxiv_2205_13355
