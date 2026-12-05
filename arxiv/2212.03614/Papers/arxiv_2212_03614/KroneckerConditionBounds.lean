/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Voet, Espen Sande, Annalisa Buffa,
   "A mathematical theory for mass lumping and its generalization with applications to
   isogeometric analysis", arXiv:2212.03614 (v1), https://arxiv.org/abs/2212.03614, DOI:
   https://doi.org/10.1016/j.cma.2023.116033. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2212_03614.KroneckerApproximation

import PaperLib.Analysis.Matrix.HadamardProduct
import PaperLib.Analysis.Matrix.HermitianInverse

/-!
# Spectral Condition Number Bounds for NKP Preconditioning and Appendix Eigenfrequency Analysis

Formalization of the spectral condition-number bound (`th:cond_NKP_prec`) for the nearest Kronecker
product preconditioned mass matrix `\tilde{M}^{-1/2} M \tilde{M}^{-1/2}`, existence of a
sign-oriented ordered reduced SVD with symmetric positive-definite leading reshaped modes, a
concrete Kronecker rank-2 sharpness witness attaining `\kappa = (1 + \delta) / (1 - \delta)`, and
the Appendix eigenfrequency relative-error identity and spectral-equivalence bounds.

## Main declarations

- **NKP condition-number theorem**:
  `Papers.arxiv_2212_03614.cfcSqrt_kronecker`,
  `Papers.arxiv_2212_03614.cfcSqrt_smul`,
  `Papers.arxiv_2212_03614.cfcSqrt_inv_smul_kronecker`,
  `Papers.arxiv_2212_03614.isSymm_svdModes_of_sum_symm_kronecker`,
  `Papers.arxiv_2212_03614.exists_posDef_orderedReducedSVD`,
  `Papers.arxiv_2212_03614.pencilSpectralRadius`,
  `Papers.arxiv_2212_03614.nkpDelta`,
  `Papers.arxiv_2212_03614.abs_pencilEigenvalues_sub_one_le_nkpDelta`,
  `Papers.arxiv_2212_03614.l2CondNumber_nkp_precond_le`,
  `Papers.arxiv_2212_03614.nkp_cond_bound_rank_two_witness`.
- **Appendix eigenfrequency and spectral-equivalence analysis**:
  `Papers.arxiv_2212_03614.relative_eigenfrequency_error_identity`,
  `Papers.arxiv_2212_03614.spectral_equivalence_eigenvalue_and_freq_bounds`.

## Source correspondence

Corresponds to `Article.tex` (`arXiv:2212.03614v1`), Section 4.1
(`th:cond_NKP_prec`) and Appendix A:
- Theorem `\label{th:cond_NKP_prec}`: `isSymm_svdModes_of_sum_symm_kronecker`,
  `exists_posDef_orderedReducedSVD`, `nkpDelta`, `abs_pencilEigenvalues_sub_one_le_nkpDelta`,
  `l2CondNumber_nkp_precond_le`, `nkp_cond_bound_rank_two_witness`.
- Appendix eigenfrequency error decomposition & spectral equivalence:
  `relative_eigenfrequency_error_identity`, `spectral_equivalence_eigenvalue_and_freq_bounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_03614

open Matrix
open scoped ComplexOrder Kronecker InnerProductSpace MatrixOrder

/-! ### 1. Condition Number Bound for the NKP Preconditioner -/

section ConditionNumberBound

open scoped Matrix.Norms.L2Operator

/-- Matrix square root distributes over Kronecker products of positive-semidefinite matrices:
`(A \otimes B)^{1/2} = A^{1/2} \otimes B^{1/2}`. -/
theorem cfcSqrt_kronecker {n₁ n₂ : ℕ}
    {A : Matrix (Fin n₁) (Fin n₁) ℝ} {B : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    CFC.sqrt (A ⊗ₖ B) = CFC.sqrt A ⊗ₖ CFC.sqrt B := by
  have hA0 : (0 : Matrix (Fin n₁) (Fin n₁) ℝ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hB0 : (0 : Matrix (Fin n₂) (Fin n₂) ℝ) ≤ B := Matrix.nonneg_iff_posSemidef.mpr hB
  have hAB0 : (0 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) ≤ A ⊗ₖ B :=
    Matrix.nonneg_iff_posSemidef.mpr (hA.kronecker hB)
  have hsA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hsB : (CFC.sqrt B).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)
  have hsAB : (0 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) ≤ CFC.sqrt A ⊗ₖ CFC.sqrt B :=
    Matrix.nonneg_iff_posSemidef.mpr (hsA.kronecker hsB)
  refine (CFC.sqrt_eq_iff (A ⊗ₖ B) (CFC.sqrt A ⊗ₖ CFC.sqrt B) hAB0 hsAB).mpr ?_
  rw [← Matrix.mul_kronecker_mul, CFC.sqrt_mul_sqrt_self A hA0, CFC.sqrt_mul_sqrt_self B hB0]

/-- Matrix square root scales by `\sqrt{c}` for nonnegative scalars `c \ge 0`:
`(c A)^{1/2} = \sqrt{c} A^{1/2}`. -/
theorem cfcSqrt_smul {n : ℕ}
    {c : ℝ} (hc : 0 ≤ c) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    CFC.sqrt (c • A) = Real.sqrt c • CFC.sqrt A := by
  have hA0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA
  have hcA0 : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ c • A :=
    Matrix.nonneg_iff_posSemidef.mpr (hA.smul hc)
  have hsA : (CFC.sqrt A).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hscA : (0 : Matrix (Fin n) (Fin n) ℝ) ≤ Real.sqrt c • CFC.sqrt A :=
    Matrix.nonneg_iff_posSemidef.mpr (hsA.smul (Real.sqrt_nonneg c))
  refine (CFC.sqrt_eq_iff (c • A) (Real.sqrt c • CFC.sqrt A) hcA0 hscA).mpr ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc,
    CFC.sqrt_mul_sqrt_self A hA0]

/-- Inverse square root of a scaled Kronecker product `(c (A \otimes B))^{-1/2} =
c^{-1/2} (A^{-1/2} \otimes B^{-1/2})` for `c > 0` and SPD `A, B`. -/
theorem cfcSqrt_inv_smul_kronecker {n₁ n₂ : ℕ}
    {c : ℝ} (hc : 0 < c) {A : Matrix (Fin n₁) (Fin n₁) ℝ} {B : Matrix (Fin n₂) (Fin n₂) ℝ}
    (hA : A.PosDef) (hB : B.PosDef) :
    (CFC.sqrt (c • (A ⊗ₖ B)))⁻¹ =
      (Real.sqrt c)⁻¹ • ((CFC.sqrt A)⁻¹ ⊗ₖ (CFC.sqrt B)⁻¹) := by
  have hsq : CFC.sqrt (c • (A ⊗ₖ B)) = Real.sqrt c • (CFC.sqrt A ⊗ₖ CFC.sqrt B) := by
    have hAB_psd := hA.posSemidef.kronecker hB.posSemidef
    have hAB0 : (0 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) ≤ A ⊗ₖ B :=
      Matrix.nonneg_iff_posSemidef.mpr hAB_psd
    have hcAB0 : (0 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) ≤ c • (A ⊗ₖ B) :=
      Matrix.nonneg_iff_posSemidef.mpr (hAB_psd.smul hc.le)
    have hsAB : (CFC.sqrt (A ⊗ₖ B)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (A ⊗ₖ B))
    have hscAB : (0 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) ≤
        Real.sqrt c • CFC.sqrt (A ⊗ₖ B) :=
      Matrix.nonneg_iff_posSemidef.mpr (hsAB.smul (Real.sqrt_nonneg c))
    have h1 : CFC.sqrt (c • (A ⊗ₖ B)) = Real.sqrt c • CFC.sqrt (A ⊗ₖ B) := by
      refine (CFC.sqrt_eq_iff (c • (A ⊗ₖ B)) (Real.sqrt c • CFC.sqrt (A ⊗ₖ B)) hcAB0 hscAB).mpr ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hc.le,
        CFC.sqrt_mul_sqrt_self (A ⊗ₖ B) hAB0]
    rw [h1, cfcSqrt_kronecker hA.posSemidef hB.posSemidef]
  have hdetA : IsUnit (CFC.sqrt A).det := hA.posDef_cfcSqrt.2
  have hdetB : IsUnit (CFC.sqrt B).det := hB.posDef_cfcSqrt.2
  have hsc_ne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
  rw [hsq]
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hsc_ne, one_smul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv _ hdetA, Matrix.mul_nonsing_inv _ hdetB,
    Matrix.one_kronecker_one]

/-- **Symmetry of reshaped SVD modes** (Langville & Stewart 2004, Theorem 4.1): if
`M = \sum_{i=1}^r B_i \otimes C_i` with symmetric `B_i, C_i` and `D` is a compact SVD of
`\mathcal{R}(M)` with strictly positive singular value `D.s k > 0`, then both reshaped
singular-vector matrices `U_k = \mathrm{unvec}(u_k)` and `V_k = \mathrm{unvec}(v_k)` are
symmetric. -/
theorem isSymm_svdModes_of_sum_symm_kronecker {n₁ n₂ r r' : ℕ}
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ}
    {B : Fin r → Matrix (Fin n₁) (Fin n₁) ℝ} {C : Fin r → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB : ∀ i, (B i).IsSymm) (hC : ∀ i, (C i).IsSymm)
    (hM : M = ∑ i : Fin r, B i ⊗ₖ C i)
    {D : CompactSVD (n₁ * n₁) (n₂ * n₂) r'} (hD : D.IsCompactSVD (nkpRearrangeFlat M))
    (k : Fin r') (hk : 0 < D.s k) :
    (nkpUnvec n₁ (fun p ↦ D.U p k)).IsSymm ∧ (nkpUnvec n₂ (fun q ↦ D.V q k)).IsSymm := by
  have hRM : nkpRearrangeFlat M =
      ∑ i : Fin r, Matrix.vecMulVec (nkpVec ℝ n₁ n₁ (B i)) (nkpVec ℝ n₂ n₂ (C i)) := by
    rw [hM, nkpRearrangeFlat_sum]
    refine Finset.sum_congr rfl fun i _ ↦ nkpRearrangeFlat_kronecker (B i) (C i)
  have hUk_eq : nkpUnvec n₁ (fun p ↦ D.U p k) =
      ∑ i : Fin r, ((D.s k)⁻¹ * (nkpVec ℝ n₂ n₂ (C i) ⬝ᵥ (fun q ↦ D.V q k))) • B i := by
    have hmv := hD.mulVec_col_V k
    have hvec : (fun p ↦ D.U p k) =
        ∑ i : Fin r, ((D.s k)⁻¹ * (nkpVec ℝ n₂ n₂ (C i) ⬝ᵥ (fun q ↦ D.V q k))) •
          nkpVec ℝ n₁ n₁ (B i) := by
      have h1 : (fun p ↦ D.U p k) = (D.s k)⁻¹ • (nkpRearrangeFlat M *ᵥ (fun q ↦ D.V q k)) := by
        rw [hmv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      rw [h1, hRM, Matrix.sum_mulVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext p
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hvec, nkpUnvec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [nkpUnvec_smul, nkpUnvec_nkpVec]
  have hVk_eq : nkpUnvec n₂ (fun q ↦ D.V q k) =
      ∑ i : Fin r, ((D.s k)⁻¹ * (nkpVec ℝ n₁ n₁ (B i) ⬝ᵥ (fun p ↦ D.U p k))) • C i := by
    have hmv := hD.transpose_mulVec_col_U k
    have hRMt : (nkpRearrangeFlat M)ᵀ =
        ∑ i : Fin r, Matrix.vecMulVec (nkpVec ℝ n₂ n₂ (C i)) (nkpVec ℝ n₁ n₁ (B i)) := by
      rw [hRM, Matrix.transpose_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext q p
      simp [Matrix.vecMulVec_apply, mul_comm]
    have hvec : (fun q ↦ D.V q k) =
        ∑ i : Fin r, ((D.s k)⁻¹ * (nkpVec ℝ n₁ n₁ (B i) ⬝ᵥ (fun p ↦ D.U p k))) •
          nkpVec ℝ n₂ n₂ (C i) := by
      have h1 : (fun q ↦ D.V q k) = (D.s k)⁻¹ • ((nkpRearrangeFlat M)ᵀ *ᵥ (fun p ↦ D.U p k)) := by
        rw [hmv, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      rw [h1, hRMt, Matrix.sum_mulVec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext q
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hvec, nkpUnvec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [nkpUnvec_smul, nkpUnvec_nkpVec]
  constructor
  · rw [hUk_eq, Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hB i).eq]
  · rw [hVk_eq, Matrix.IsSymm, Matrix.transpose_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.transpose_smul, (hC i).eq]

/-- **Existence of a sign-oriented ordered reduced SVD**: every symmetric positive-definite matrix
`M` on `Fin n₁ × Fin n₂` (`0 < n₁, 0 < n₂`) of Kronecker rank `r = \mathrm{rank}(\mathcal{R}(M))`
has `0 < r` and admits an ordered reduced SVD `D : CompactSVD (n₁ * n₁) (n₂ * n₂) r` with strictly
positive nonincreasing singular values, symmetric positive-definite leading reshaped modes
`U_1, V_1`, exact agreement `\sigma_1 (U_1 \otimes V_1) = \mathrm{nkpRankOneApprox}(M)`, and global
nearest Kronecker product optimality. -/
theorem exists_posDef_orderedReducedSVD {n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    (hrank : (nkpRearrangeFlat M).rank = r) :
    ∃ (hr : 0 < r) (D : CompactSVD (n₁ * n₁) (n₂ * n₂) r),
      D.IsCompactSVD (nkpRearrangeFlat M) ∧
      Antitone D.s ∧
      (∀ i : Fin r, 0 < D.s i) ∧
      (nkpUnvec n₁ (fun p ↦ D.U p ⟨0, hr⟩)).PosDef ∧
      (nkpUnvec n₂ (fun q ↦ D.V q ⟨0, hr⟩)).PosDef ∧
      D.s ⟨0, hr⟩ •
        (nkpUnvec n₁ (fun p ↦ D.U p ⟨0, hr⟩) ⊗ₖ
          nkpUnvec n₂ (fun q ↦ D.V q ⟨0, hr⟩)) = nkpRankOneApprox M ∧
      IsNearestKroneckerPair M
        (Real.sqrt (D.s ⟨0, hr⟩) • nkpUnvec n₁ (fun p ↦ D.U p ⟨0, hr⟩))
        (Real.sqrt (D.s ⟨0, hr⟩) • nkpUnvec n₂ (fun q ↦ D.V q ⟨0, hr⟩)) := by
  have h0 : 0 < min (n₁ * n₁) (n₂ * n₂) := lt_min (Nat.mul_pos hn₁ hn₁) (Nat.mul_pos hn₂ hn₂)
  let A := nkpRearrangeFlat M
  let D₀ := Matrix.canonicalThinSVD A
  have hD₀ : D₀.IsOrderedThinSVD A := Matrix.isOrderedThinSVD_canonicalThinSVD A
  obtain ⟨hs₀_pos, hU₀_pd, hV₀_pd, hNKP₀⟩ :=
    orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ h0 hM hD₀.1 hD₀.2
  have hr : 0 < r := hrank ▸ (hD₀.singularValues_pos_iff_lt_rank ⟨0, h0⟩).mp hs₀_pos
  have hr_le : r ≤ min (n₁ * n₁) (n₂ * n₂) := by
    have hle := Finset.card_le_univ
      (Finset.univ.filter fun i : Fin (min (n₁ * n₁) (n₂ * n₂)) ↦ 0 < D₀.s i)
    rw [hD₀.card_pos_eq_rank, hrank, Fintype.card_fin] at hle
    exact hle
  let U₁₀ := nkpUnvec n₁ (fun p ↦ D₀.U p ⟨0, h0⟩)
  let V₁₀ := nkpUnvec n₂ (fun q ↦ D₀.V q ⟨0, h0⟩)
  let ε := nkpModeSign U₁₀
  let sgn : Fin r → ℝ := fun k ↦ if (k : ℕ) = 0 then ε else 1
  have hsgn_sq : ∀ k : Fin r, sgn k * sgn k = 1 := fun k ↦ by
    dsimp [sgn]; split_ifs
    · exact nkpModeSign_mul_self U₁₀
    · norm_num
  let D : CompactSVD (n₁ * n₁) (n₂ * n₂) r :=
    { U := Matrix.of fun p k ↦ sgn k * D₀.U p (Fin.castLE hr_le k)
      s := fun k ↦ D₀.s (Fin.castLE hr_le k)
      V := Matrix.of fun q k ↦ sgn k * D₀.V q (Fin.castLE hr_le k) }
  have hU_orth : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hdot := hD₀.1.dotProduct_col_U (Fin.castLE hr_le a) (Fin.castLE hr_le b)
    have hmul : (D.Uᵀ * D.U) a b =
        sgn a * sgn b *
          ((fun p ↦ D₀.U p (Fin.castLE hr_le a)) ⬝ᵥ (fun p ↦ D₀.U p (Fin.castLE hr_le b))) := by
      simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hmul, hdot]
    by_cases hab : a = b
    · subst hab; simp [hsgn_sq]
    · have hne : Fin.castLE hr_le a ≠ Fin.castLE hr_le b := fun h ↦
        hab ((Fin.castLE_injective hr_le) h)
      simp [hab, hne]
  have hV_orth : D.V.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hdot := hD₀.1.dotProduct_col_V (Fin.castLE hr_le a) (Fin.castLE hr_le b)
    have hmul : (D.Vᵀ * D.V) a b =
        sgn a * sgn b *
          ((fun q ↦ D₀.V q (Fin.castLE hr_le a)) ⬝ᵥ (fun q ↦ D₀.V q (Fin.castLE hr_le b))) := by
      simp only [D, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, dotProduct,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hmul, hdot]
    by_cases hab : a = b
    · subst hab; simp [hsgn_sq]
    · have hne : Fin.castLE hr_le a ≠ Fin.castLE hr_le b := fun h ↦
        hab ((Fin.castLE_injective hr_le) h)
      simp [hab, hne]
  have hs_pos : ∀ i : Fin r, 0 < D.s i := fun i ↦
    (hD₀.singularValues_pos_iff_lt_rank (Fin.castLE hr_le i)).mpr (hrank.symm ▸ i.isLt)
  have hD_anti : Antitone D.s := fun i j hij ↦ hD₀.2 (Fin.mk_le_mk.mpr hij)
  have hA_eval : A = D.eval := by
    rw [hD₀.1.eq_sum_smul_vecMulVec, CompactSVD.eval_eq_sum_vecMulVec]
    have hterm : ∀ k : Fin r,
        D.s k • Matrix.vecMulVec (fun p ↦ D.U p k) (fun q ↦ D.V q k) =
          D₀.s (Fin.castLE hr_le k) •
            Matrix.vecMulVec (fun p ↦ D₀.U p (Fin.castLE hr_le k))
              (fun q ↦ D₀.V q (Fin.castLE hr_le k)) := fun k ↦ by
      ext p q
      simp only [D, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.of_apply, smul_eq_mul]
      calc
        D₀.s (Fin.castLE hr_le k) *
            (sgn k * D₀.U p (Fin.castLE hr_le k) * (sgn k * D₀.V q (Fin.castLE hr_le k)))
            = D₀.s (Fin.castLE hr_le k) * (sgn k * sgn k) *
                (D₀.U p (Fin.castLE hr_le k) * D₀.V q (Fin.castLE hr_le k)) := by ring
        _ = D₀.s (Fin.castLE hr_le k) *
              (D₀.U p (Fin.castLE hr_le k) * D₀.V q (Fin.castLE hr_le k)) := by
              rw [hsgn_sq k, mul_one]
    simp_rw [hterm]
    rw [← Finset.sum_image (f := fun j ↦
        D₀.s j • Matrix.vecMulVec (fun p ↦ D₀.U p j) (fun q ↦ D₀.V q j))
      (fun a _ b _ h ↦ Fin.castLE_injective hr_le h)]
    refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_).symm
    have hj_ge : r ≤ (j : ℕ) := by
      by_contra hlt
      push Not at hlt
      exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)
    have hnot_pos : ¬ (0 < D₀.s j) := by
      rw [hD₀.singularValues_pos_iff_lt_rank, hrank]
      omega
    have hsj_zero : D₀.s j = 0 := le_antisymm (not_lt.mp hnot_pos) (hD₀.1.2.2.1 j)
    simp [hsj_zero]
  have hU0_eq : nkpUnvec n₁ (fun p ↦ D.U p ⟨0, hr⟩) = ε • U₁₀ := by
    have hcol : (fun p ↦ D.U p ⟨0, hr⟩) = ε • (fun p ↦ D₀.U p ⟨0, h0⟩) := by
      ext p; simp [D, sgn]
    rw [hcol, nkpUnvec_smul]
  have hV0_eq : nkpUnvec n₂ (fun q ↦ D.V q ⟨0, hr⟩) = ε • V₁₀ := by
    have hcol : (fun q ↦ D.V q ⟨0, hr⟩) = ε • (fun q ↦ D₀.V q ⟨0, h0⟩) := by
      ext q; simp [D, sgn]
    rw [hcol, nkpUnvec_smul]
  have hMt_eq : D.s ⟨0, hr⟩ •
      (nkpUnvec n₁ (fun p ↦ D.U p ⟨0, hr⟩) ⊗ₖ nkpUnvec n₂ (fun q ↦ D.V q ⟨0, hr⟩)) =
      nkpRankOneApprox M := by
    rw [hU0_eq, hV0_eq, nkpRankOneApprox_def, nkpFactorLeft_of_pos h0 M,
      nkpFactorRight_of_pos h0 M]
    change D₀.s ⟨0, h0⟩ • ((ε • U₁₀) ⊗ₖ (ε • V₁₀)) =
      ((ε * Real.sqrt (D₀.s ⟨0, h0⟩)) • U₁₀) ⊗ₖ ((ε * Real.sqrt (D₀.s ⟨0, h0⟩)) • V₁₀)
    have hlhs : D₀.s ⟨0, h0⟩ • ((ε • U₁₀) ⊗ₖ (ε • V₁₀)) =
        (D₀.s ⟨0, h0⟩ * (ε * ε)) • (U₁₀ ⊗ₖ V₁₀) := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul, mul_assoc]
    have hrhs : ((ε * Real.sqrt (D₀.s ⟨0, h0⟩)) • U₁₀) ⊗ₖ
        ((ε * Real.sqrt (D₀.s ⟨0, h0⟩)) • V₁₀) =
        ((ε * Real.sqrt (D₀.s ⟨0, h0⟩)) * (ε * Real.sqrt (D₀.s ⟨0, h0⟩))) • (U₁₀ ⊗ₖ V₁₀) := by
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
    rw [hlhs, hrhs]
    congr 1
    calc
      D₀.s ⟨0, h0⟩ * (ε * ε)
          = (Real.sqrt (D₀.s ⟨0, h0⟩) * Real.sqrt (D₀.s ⟨0, h0⟩)) * (ε * ε) := by
            rw [Real.mul_self_sqrt hs₀_pos.le]
      _ = (ε * Real.sqrt (D₀.s ⟨0, h0⟩)) * (ε * Real.sqrt (D₀.s ⟨0, h0⟩)) := by ring
  refine ⟨hr, D, ⟨hU_orth, hV_orth, fun i ↦ (hs_pos i).le, hA_eval⟩, hD_anti, hs_pos,
    by rw [hU0_eq]; exact hU₀_pd, by rw [hV0_eq]; exact hV₀_pd, hMt_eq, ?_⟩
  rw [hU0_eq, hV0_eq]
  exact hNKP₀

/-- Maximum absolute generalized eigenvalue `\max_k |\lambda_k(A, B)|` of a symmetric definite
pencil `(A, B)`. -/
def pencilSpectralRadius {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (hA : A.IsSymm) (hB : B.PosDef) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (Fintype.card ι) ↦
    |pencilEigenvalues A B hA hB k|

/-- Definitional unfolding of `pencilSpectralRadius`. -/
theorem pencilSpectralRadius_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℝ) (hA : A.IsSymm) (hB : B.PosDef) :
    pencilSpectralRadius A B hA hB =
      Finset.univ.sup' Finset.univ_nonempty fun k : Fin (Fintype.card ι) ↦
        |pencilEigenvalues A B hA hB k| := by rfl

/-- The spectral norm `\|B^{-1/2} A B^{-1/2}\|_2` equals `\max_k |\lambda_k(A, B)|`. -/
theorem l2_opNorm_pencilNormalized_eq_pencilSpectralRadius
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.PosDef) :
    ‖(CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹‖ = pencilSpectralRadius A B hA hB := by
  have hnorm_eq : Matrix.pencilNormalized A B (1 : Matrix ι ι ℝ) =
      (CFC.sqrt B)⁻¹ * A * (CFC.sqrt B)⁻¹ := by
    simp only [Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  let hH := Matrix.isHermitian_pencilNormalized (Matrix.isHermitian_iff_isSymm.mpr hA) B
    (1 : Matrix ι ι ℝ)
  rw [← hnorm_eq, hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, pencilSpectralRadius_def]
  have hlast_idx : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos Nat.one_pos
  have hmin : hH.minEigenvalue = pencilEigenvalues A B hA hB ⟨0, Fintype.card_pos⟩ := by
    rw [hH.minEigenvalue_def, pencilEigenvalues_def]
  have hmax : hH.maxEigenvalue =
      pencilEigenvalues A B hA hB ⟨Fintype.card ι - 1, hlast_idx⟩ := by
    rw [hH.maxEigenvalue_eq_eigenvaluesInc_last, pencilEigenvalues_def]
  rw [hmin, hmax]
  refine le_antisymm ?_ ?_
  · refine max_le ?_ ?_
    · exact Finset.le_sup' (f := fun k ↦ |pencilEigenvalues A B hA hB k|) (Finset.mem_univ _)
    · exact Finset.le_sup' (f := fun k ↦ |pencilEigenvalues A B hA hB k|) (Finset.mem_univ _)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
    have hlo :
        pencilEigenvalues A B hA hB ⟨0, Fintype.card_pos⟩ ≤ pencilEigenvalues A B hA hB k := by
      rw [pencilEigenvalues_def]
      exact hH.eigenvaluesInc_mono (Fin.zero_le k)
    have hhi : pencilEigenvalues A B hA hB k ≤
        pencilEigenvalues A B hA hB ⟨Fintype.card ι - 1, hlast_idx⟩ := by
      rw [pencilEigenvalues_def]
      exact hH.eigenvaluesInc_mono (Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt k.isLt))
    rw [abs_le, le_max_iff]
    constructor
    · rw [neg_le]
      have h1 : -pencilEigenvalues A B hA hB k ≤
          |pencilEigenvalues A B hA hB ⟨0, Fintype.card_pos⟩| :=
        (neg_le_neg hlo).trans (neg_le_abs _)
      exact le_max_of_le_left h1
    · exact Or.inr (hhi.trans (le_abs_self _))

/-- Perturbation parameter
`\delta = \sum_{i=2}^r \frac{\sigma_i}{\sigma_1} \max_k |\lambda_k(U_i, \varepsilon U_1)|
\max_k |\lambda_k(V_i, \varepsilon V_1)|` associated with an ordered compact SVD `D` of
`\mathcal{R}(M)` for SPD `M`, where `\varepsilon = \mathrm{nkpModeSign}(U_1)` orients the leading
modes `(\varepsilon U_1, \varepsilon V_1)` to be symmetric positive definite. -/
def nkpDelta {n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr : 0 < r)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    (D : CompactSVD (n₁ * n₁) (n₂ * n₂) r)
    (hD : D.IsCompactSVD (nkpRearrangeFlat M)) (hD_anti : Antitone D.s)
    (hU : ∀ k : Fin r, (nkpUnvec n₁ (fun p ↦ D.U p k)).IsSymm)
    (hV : ∀ k : Fin r, (nkpUnvec n₂ (fun q ↦ D.V q k)).IsSymm) : ℝ :=
  have : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  let z0 : Fin r := ⟨0, hr⟩
  let U₁ := nkpUnvec n₁ (fun p ↦ D.U p z0)
  let V₁ := nkpUnvec n₂ (fun q ↦ D.V q z0)
  let ε := nkpModeSign U₁
  let hpd := orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ hr hM hD hD_anti
  ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ (i : ℕ)),
    (D.s i / D.s z0) *
      pencilSpectralRadius (nkpUnvec n₁ (fun p ↦ D.U p i)) (ε • U₁) (hU i) hpd.2.1 *
      pencilSpectralRadius (nkpUnvec n₂ (fun q ↦ D.V q i)) (ε • V₁) (hV i) hpd.2.2.1

/-- Definitional unfolding of `nkpDelta`. -/
theorem nkpDelta_def {n₁ n₂ r : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr : 0 < r)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    (D : CompactSVD (n₁ * n₁) (n₂ * n₂) r)
    (hD : D.IsCompactSVD (nkpRearrangeFlat M)) (hD_anti : Antitone D.s)
    (hU : ∀ k : Fin r, (nkpUnvec n₁ (fun p ↦ D.U p k)).IsSymm)
    (hV : ∀ k : Fin r, (nkpUnvec n₂ (fun q ↦ D.V q k)).IsSymm) :
    have : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
    have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
    let z0 : Fin r := ⟨0, hr⟩
    let U₁ := nkpUnvec n₁ (fun p ↦ D.U p z0)
    let V₁ := nkpUnvec n₂ (fun q ↦ D.V q z0)
    let ε := nkpModeSign U₁
    let hpd := orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ hr hM hD hD_anti
    nkpDelta hn₁ hn₂ hr hM D hD hD_anti hU hV =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ (i : ℕ)),
        (D.s i / D.s z0) *
          pencilSpectralRadius (nkpUnvec n₁ (fun p ↦ D.U p i)) (ε • U₁) (hU i) hpd.2.1 *
          pencilSpectralRadius (nkpUnvec n₂ (fun q ↦ D.V q i)) (ε • V₁) (hV i) hpd.2.2.1 := by rfl

/-- Spectral-norm deviation estimate for the NKP-preconditioned mass matrix: for every generalized
eigenvalue `\lambda_k(M, \tilde{M})` with `\tilde{M} = \sigma_1 (U_1 \otimes V_1)`,
`|\lambda_k(M, \tilde{M}) - 1| \le \|\tilde{M}^{-1/2} M \tilde{M}^{-1/2} - I\|_2 \le \delta`. -/
theorem abs_pencilEigenvalues_sub_one_le_nkpDelta {n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr : 0 < r)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    {D : CompactSVD (n₁ * n₁) (n₂ * n₂) r}
    (hD : D.IsCompactSVD (nkpRearrangeFlat M)) (hD_anti : Antitone D.s)
    (hU : ∀ k : Fin r, (nkpUnvec n₁ (fun p ↦ D.U p k)).IsSymm)
    (hV : ∀ k : Fin r, (nkpUnvec n₂ (fun q ↦ D.V q k)).IsSymm) :
    let z0 : Fin r := ⟨0, hr⟩
    let U₁ := nkpUnvec n₁ (fun p ↦ D.U p z0)
    let V₁ := nkpUnvec n₂ (fun q ↦ D.V q z0)
    let ε := nkpModeSign U₁
    let hpd := orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ hr hM hD hD_anti
    let Mt := D.s z0 • (U₁ ⊗ₖ V₁)
    have hMt_eq : Mt = D.s z0 • ((ε • U₁) ⊗ₖ (ε • V₁)) := by
      dsimp only [Mt, ε, U₁, V₁, z0]
      congr 1
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, nkpModeSign_mul_self, one_smul]
    have hMt : Mt.PosDef := hMt_eq ▸ (hpd.2.1.kronecker hpd.2.2.1).smul hpd.1
    ‖(CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹ - 1‖ ≤ nkpDelta hn₁ hn₂ hr hM D hD hD_anti hU hV ∧
    ∀ k : Fin (Fintype.card (Fin n₁ × Fin n₂)),
      |pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k - 1| ≤
        ‖(CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹ - 1‖ := by
  have : Nonempty (Fin n₁) := ⟨⟨0, hn₁⟩⟩
  have : Nonempty (Fin n₂) := ⟨⟨0, hn₂⟩⟩
  have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
  let z0 : Fin r := ⟨0, hr⟩
  let U : Fin r → Matrix (Fin n₁) (Fin n₁) ℝ := fun k ↦ nkpUnvec n₁ (fun p ↦ D.U p k)
  let V : Fin r → Matrix (Fin n₂) (Fin n₂) ℝ := fun k ↦ nkpUnvec n₂ (fun q ↦ D.V q k)
  let U₁ := U z0
  let V₁ := V z0
  let ε := nkpModeSign U₁
  let hpd := orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ hr hM hD hD_anti
  have hs₀ : 0 < D.s z0 := hpd.1
  have hU₁_pd : (ε • U₁).PosDef := hpd.2.1
  have hV₁_pd : (ε • V₁).PosDef := hpd.2.2.1
  let Mt := D.s z0 • (U₁ ⊗ₖ V₁)
  have hMt_eq : Mt = D.s z0 • ((ε • U₁) ⊗ₖ (ε • V₁)) := by
    dsimp only [Mt, ε]
    congr 1
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, nkpModeSign_mul_self, one_smul]
  have hMt : Mt.PosDef := hMt_eq ▸ (hU₁_pd.kronecker hV₁_pd).smul hs₀
  have hM_sum : M = ∑ i : Fin r, D.s i • (U i ⊗ₖ V i) := by
    apply nkpRearrangeFlat_injective
    rw [hD.eq_sum_smul_vecMulVec, nkpRearrangeFlat_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nkpRearrangeFlat_smul, nkpRearrangeFlat_kronecker]
    simp [U, V]
  have hinv_sqrt : (CFC.sqrt Mt)⁻¹ =
      (Real.sqrt (D.s z0))⁻¹ • ((CFC.sqrt (ε • U₁))⁻¹ ⊗ₖ (CFC.sqrt (ε • V₁))⁻¹) := by
    rw [hMt_eq]
    exact cfcSqrt_inv_smul_kronecker hs₀ hU₁_pd hV₁_pd
  have hMt_inv_eq : (CFC.sqrt Mt)⁻¹ * Mt * (CFC.sqrt Mt)⁻¹ =
      (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) := by
    have hMt0 : (0 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) ≤ Mt :=
      Matrix.nonneg_iff_posSemidef.mpr hMt.posSemidef
    have hdet : IsUnit (CFC.sqrt Mt).det := hMt.posDef_cfcSqrt.2
    have hsq : CFC.sqrt Mt * CFC.sqrt Mt = Mt := CFC.sqrt_mul_sqrt_self Mt hMt0
    calc
      (CFC.sqrt Mt)⁻¹ * Mt * (CFC.sqrt Mt)⁻¹
          = (CFC.sqrt Mt)⁻¹ * (CFC.sqrt Mt * CFC.sqrt Mt) * (CFC.sqrt Mt)⁻¹ := by rw [hsq]
      _ = ((CFC.sqrt Mt)⁻¹ * CFC.sqrt Mt) * (CFC.sqrt Mt * (CFC.sqrt Mt)⁻¹) := by
            simp only [Matrix.mul_assoc]
      _ = 1 * 1 := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_nonsing_inv _ hdet]
      _ = 1 := Matrix.one_mul 1
  have htail_eq : (CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹ - 1 =
      ∑ i ∈ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ (i : ℕ)),
        (D.s i / D.s z0) •
          (((CFC.sqrt (ε • U₁))⁻¹ * U i * (CFC.sqrt (ε • U₁))⁻¹) ⊗ₖ
           ((CFC.sqrt (ε • V₁))⁻¹ * V i * (CFC.sqrt (ε • V₁))⁻¹)) := by
    have hsplit : Finset.univ =
        insert z0 (Finset.univ.filter (fun i : Fin r ↦ 1 ≤ (i : ℕ))) := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
      by_cases hi : (i : ℕ) = 0
      · left; exact Fin.ext hi
      · right; omega
    have hnotmem : z0 ∉ Finset.univ.filter (fun i : Fin r ↦ 1 ≤ (i : ℕ)) := by simp [z0]
    have hterm : ∀ i : Fin r,
        (CFC.sqrt Mt)⁻¹ * (D.s i • (U i ⊗ₖ V i)) * (CFC.sqrt Mt)⁻¹ =
          (D.s i / D.s z0) •
            (((CFC.sqrt (ε • U₁))⁻¹ * U i * (CFC.sqrt (ε • U₁))⁻¹) ⊗ₖ
             ((CFC.sqrt (ε • V₁))⁻¹ * V i * (CFC.sqrt (ε • V₁))⁻¹)) := by
      intro i
      let S := (CFC.sqrt (ε • U₁))⁻¹ ⊗ₖ (CFC.sqrt (ε • V₁))⁻¹
      have hsq : (Real.sqrt (D.s z0))⁻¹ * (Real.sqrt (D.s z0))⁻¹ = (D.s z0)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hs₀.le]
      calc
        (CFC.sqrt Mt)⁻¹ * (D.s i • (U i ⊗ₖ V i)) * (CFC.sqrt Mt)⁻¹
            = ((Real.sqrt (D.s z0))⁻¹ • S) * (D.s i • (U i ⊗ₖ V i)) *
                ((Real.sqrt (D.s z0))⁻¹ • S) := by rw [hinv_sqrt]
        _ = ((Real.sqrt (D.s z0))⁻¹ * D.s i * (Real.sqrt (D.s z0))⁻¹) •
              (S * (U i ⊗ₖ V i) * S) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
              congr 1; ring
        _ = (D.s i / D.s z0) • (S * (U i ⊗ₖ V i) * S) := by
              congr 1
              calc
                (Real.sqrt (D.s z0))⁻¹ * D.s i * (Real.sqrt (D.s z0))⁻¹
                    = ((Real.sqrt (D.s z0))⁻¹ * (Real.sqrt (D.s z0))⁻¹) * D.s i := by ring
                _ = (D.s z0)⁻¹ * D.s i := by rw [hsq]
                _ = D.s i / D.s z0 := by rw [div_eq_inv_mul]
        _ = (D.s i / D.s z0) •
              (((CFC.sqrt (ε • U₁))⁻¹ * U i * (CFC.sqrt (ε • U₁))⁻¹) ⊗ₖ
               ((CFC.sqrt (ε • V₁))⁻¹ * V i * (CFC.sqrt (ε • V₁))⁻¹)) := by
              dsimp [S]
              rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    conv_lhs => rw [hM_sum, hsplit, Finset.sum_insert hnotmem, Matrix.mul_add, Matrix.add_mul,
      hMt_inv_eq, Matrix.mul_sum, Matrix.sum_mul]
    rw [add_sub_cancel_left]
    exact Finset.sum_congr rfl fun i _ ↦ hterm i
  have hnorm_le : ‖(CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹ - 1‖ ≤
      nkpDelta hn₁ hn₂ hr hM D hD hD_anti hU hV := by
    rw [htail_eq, nkpDelta_def]
    refine (norm_sum_le _ _).trans ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hratio_nn : 0 ≤ D.s i / D.s z0 := div_nonneg (hD.2.2.1 i) hs₀.le
    rw [norm_smul, Real.norm_of_nonneg hratio_nn, Matrix.l2_opNorm_kronecker,
      l2_opNorm_pencilNormalized_eq_pencilSpectralRadius (hU i) hU₁_pd,
      l2_opNorm_pencilNormalized_eq_pencilSpectralRadius (hV i) hV₁_pd, mul_assoc]
  refine ⟨hnorm_le, fun k ↦ ?_⟩
  let P := (CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹
  have hP_eq : P = Matrix.pencilNormalized M Mt 1 := by
    simp only [P, Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hPh : P.IsHermitian := by
    rw [hP_eq]
    exact Matrix.isHermitian_pencilNormalized
      (Matrix.isHermitian_iff_isSymm.mpr hM.isHermitian.isSymm) Mt 1
  have hPsub_h : (P - 1).IsHermitian := hPh.sub Matrix.isHermitian_one
  have hlam_mem : ((pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k - 1 : ℝ) : ℂ) ∈
      pencilSpectrum (P - 1) 1 := by
    have hlam_spec : ((pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k : ℝ) : ℂ) ∈
        pencilSpectrum M Mt := by
      rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hM.isHermitian.isSymm hMt]
      exact ⟨_, ⟨k, rfl⟩, rfl⟩
    have hS : IsUnit (CFC.sqrt Mt)⁻¹ :=
      Matrix.isUnit_nonsing_inv_iff.mpr
        ((Matrix.isUnit_iff_isUnit_det _).mpr hMt.posDef_cfcSqrt.2)
    have hP_spec : pencilSpectrum P 1 = pencilSpectrum M Mt := by
      rw [← hMt_inv_eq]
      exact pencilSpectrum_mul_mul_eq hS hS
    rw [← hP_spec] at hlam_spec
    rw [mem_pencilSpectrum_iff] at hlam_spec ⊢
    convert hlam_spec using 2
    ext a b
    simp only [Matrix.sub_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, Complex.ofReal_sub, Complex.ofReal_one]
    split_ifs <;> ring
  rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hPsub_h.isSymm Matrix.PosDef.one] at hlam_mem
  obtain ⟨r_val, ⟨k', hk'⟩, hrc⟩ := hlam_mem
  have hr_eq : r_val = pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k - 1 :=
    Complex.ofReal_injective hrc
  rw [← hr_eq, ← hk']
  have h1 : pencilEigenvalues (P - 1) 1 hPsub_h.isSymm Matrix.PosDef.one k' =
      hPsub_h.eigenvaluesInc k' := by
    rw [pencilEigenvalues_def]
    refine congrFun (Matrix.IsHermitian.eigenvaluesInc_congr ?_ _ _) k'
    have hsq1 : CFC.sqrt (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) = 1 :=
      (CFC.sqrt_eq_iff (1 : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ) 1
        (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
        (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)).mpr (Matrix.mul_one 1)
    simp [Matrix.pencilNormalized_def, hsq1]
  rw [h1]
  have hmin_le : hPsub_h.minEigenvalue ≤ hPsub_h.eigenvaluesInc k' :=
    hPsub_h.minEigenvalue_le_eigenvaluesInc k'
  have hle_max : hPsub_h.eigenvaluesInc k' ≤ hPsub_h.maxEigenvalue :=
    hPsub_h.eigenvaluesInc_le_maxEigenvalue k'
  rw [hPsub_h.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, abs_le]
  exact ⟨le_trans (neg_le_neg (le_max_of_le_left (neg_le_abs _))) (by linarith),
    le_max_of_le_right (hle_max.trans (le_abs_self _))⟩

/-- **Condition-number bound for the nearest Kronecker product preconditioner**: let
`M = \sum_{i=1}^r B_i \otimes C_i` be symmetric positive definite with symmetric factors `B_i, C_i`,
let `D` be an ordered reduced SVD of `\mathcal{R}(M)` (`Antitone D.s`, `0 < D.s i`), and let
`\tilde{M} = \sigma_1 (U_1 \otimes V_1)` be the resulting nearest Kronecker product approximation.
If `\delta < 1`, then `\tilde{M}` is symmetric positive definite, globally minimizes
`\|M - X \otimes Y\|_F`, and the spectral condition number of `\tilde{M}^{-1/2} M \tilde{M}^{-1/2}`
satisfies
`\kappa(\tilde{M}^{-1/2} M \tilde{M}^{-1/2}) = \frac{\lambda_n(M, \tilde{M})}{\lambda_1(M,
\tilde{M})} \le \frac{1 + \delta}{1 - \delta}`. -/
theorem l2CondNumber_nkp_precond_le {n₁ n₂ r : ℕ}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hr : 0 < r)
    {M : Matrix (Fin n₁ × Fin n₂) (Fin n₁ × Fin n₂) ℝ} (hM : M.PosDef)
    {B : Fin r → Matrix (Fin n₁) (Fin n₁) ℝ} {C : Fin r → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hB : ∀ i, (B i).IsSymm) (hC : ∀ i, (C i).IsSymm)
    (hM_sum : M = ∑ i : Fin r, B i ⊗ₖ C i)
    {D : CompactSVD (n₁ * n₁) (n₂ * n₂) r}
    (hD : D.IsCompactSVD (nkpRearrangeFlat M)) (hD_anti : Antitone D.s)
    (hs_pos : ∀ i : Fin r, 0 < D.s i)
    (hδ_lt : nkpDelta hn₁ hn₂ hr hM D hD hD_anti
      (fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).1)
      (fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).2) < 1) :
    have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
    let z0 : Fin r := ⟨0, hr⟩
    let U₁ := nkpUnvec n₁ (fun p ↦ D.U p z0)
    let V₁ := nkpUnvec n₂ (fun q ↦ D.V q z0)
    let ε := nkpModeSign U₁
    let hpd := orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ hr hM hD hD_anti
    let hU := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).1
    let hV := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).2
    let δ := nkpDelta hn₁ hn₂ hr hM D hD hD_anti hU hV
    let Mt := D.s z0 • (U₁ ⊗ₖ V₁)
    have hMt_eq : Mt = D.s z0 • ((ε • U₁) ⊗ₖ (ε • V₁)) := by
      dsimp only [Mt, ε, U₁, V₁, z0]
      congr 1
      rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, nkpModeSign_mul_self, one_smul]
    have hMt : Mt.PosDef := hMt_eq ▸ (hpd.2.1.kronecker hpd.2.2.1).smul hpd.1
    let P := (CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹
    IsNearestKroneckerPair M (Real.sqrt (D.s z0) • (ε • U₁)) (Real.sqrt (D.s z0) • (ε • V₁)) ∧
    P.l2CondNumber =
      pencilEigenvalues M Mt hM.isHermitian.isSymm hMt
        ⟨Fintype.card (Fin n₁ × Fin n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
      pencilEigenvalues M Mt hM.isHermitian.isSymm hMt ⟨0, Fintype.card_pos⟩ ∧
    P.l2CondNumber ≤ (1 + δ) / (1 - δ) := by
  have : Nonempty (Fin n₁ × Fin n₂) := ⟨(⟨0, hn₁⟩, ⟨0, hn₂⟩)⟩
  let z0 : Fin r := ⟨0, hr⟩
  let U₁ := nkpUnvec n₁ (fun p ↦ D.U p z0)
  let V₁ := nkpUnvec n₂ (fun q ↦ D.V q z0)
  let ε := nkpModeSign U₁
  let hpd := orderedCompactSVD_posDef_and_nearestKronecker hn₁ hn₂ hr hM hD hD_anti
  let hU := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).1
  let hV := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).2
  let δ := nkpDelta hn₁ hn₂ hr hM D hD hD_anti hU hV
  let Mt := D.s z0 • (U₁ ⊗ₖ V₁)
  have hMt_eq : Mt = D.s z0 • ((ε • U₁) ⊗ₖ (ε • V₁)) := by
    dsimp only [Mt, ε, U₁, V₁, z0]
    congr 1
    rw [Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, nkpModeSign_mul_self, one_smul]
  have hMt : Mt.PosDef := hMt_eq ▸ (hpd.2.1.kronecker hpd.2.2.1).smul hpd.1
  let P := (CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹
  have hP_pd : P.PosDef := by
    have hinv_symm : ((CFC.sqrt Mt)⁻¹)ᵀ = (CFC.sqrt Mt)⁻¹ := by
      have hH := hMt.posDef_cfcSqrt.1.isHermitian.inv
      exact hH.isSymm.eq
    have hmul : P = (CFC.sqrt Mt)⁻¹ᴴ * M * (CFC.sqrt Mt)⁻¹ := by
      simp only [P, Matrix.conjTranspose_eq_transpose_of_trivial, hinv_symm]
    rw [hmul]
    exact hM.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_iff_isUnit.mpr
        (Matrix.isUnit_nonsing_inv_iff.mpr
          ((Matrix.isUnit_iff_isUnit_det _).mpr hMt.posDef_cfcSqrt.2)))
  have hP_eq : P = Matrix.pencilNormalized M Mt 1 := by
    simp only [P, Matrix.pencilNormalized_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hcond_eq : P.l2CondNumber =
      pencilEigenvalues M Mt hM.isHermitian.isSymm hMt
        ⟨Fintype.card (Fin n₁ × Fin n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
      pencilEigenvalues M Mt hM.isHermitian.isSymm hMt ⟨0, Fintype.card_pos⟩ := by
    rw [Matrix.l2CondNumber_def, hP_pd.l2_opNorm_mul_l2_opNorm_inv,
      hP_pd.isHermitian.maxEigenvalue_eq_eigenvaluesInc_last,
      hP_pd.isHermitian.minEigenvalue_def, pencilEigenvalues_def]
    have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr hP_eq hP_pd.isHermitian
      (Matrix.isHermitian_pencilNormalized
        (Matrix.isHermitian_iff_isSymm.mpr hM.isHermitian.isSymm) Mt 1)
    rw [hcongr]
  have hdev := abs_pencilEigenvalues_sub_one_le_nkpDelta hn₁ hn₂ hr hM hD hD_anti hU hV
  let k_min : Fin (Fintype.card (Fin n₁ × Fin n₂)) := ⟨0, Fintype.card_pos⟩
  let k_max : Fin (Fintype.card (Fin n₁ × Fin n₂)) :=
    ⟨Fintype.card (Fin n₁ × Fin n₂) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  have hmin_ge : 1 - δ ≤ pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k_min := by
    have h1 := (hdev.2 k_min).trans hdev.1
    rw [abs_le] at h1
    linarith
  have hmax_le : pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k_max ≤ 1 + δ := by
    have h1 := (hdev.2 k_max).trans hdev.1
    rw [abs_le] at h1
    linarith
  have h1mδ_pos : 0 < 1 - δ := sub_pos.mpr hδ_lt
  have hmin_pos : 0 < pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k_min :=
    lt_of_lt_of_le h1mδ_pos hmin_ge
  refine ⟨hpd.2.2.2, hcond_eq, ?_⟩
  rw [hcond_eq]
  calc
    pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k_max /
        pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k_min
        ≤ (1 + δ) / pencilEigenvalues M Mt hM.isHermitian.isSymm hMt k_min :=
          div_le_div_of_nonneg_right hmax_le hmin_pos.le
    _ ≤ (1 + δ) / (1 - δ) :=
          div_le_div_of_nonneg_left (by linarith [abs_nonneg (pencilEigenvalues M Mt
            hM.isHermitian.isSymm hMt k_min - 1), (hdev.2 k_min).trans hdev.1]) h1mδ_pos hmin_ge

/-- Sharpness and non-vacuity witness for `l2CondNumber_nkp_precond_le`: a concrete Kronecker
rank-2 symmetric positive-definite matrix `M = 4 (I_2 \otimes I_2) + (J \otimes J)` on
`Fin 2 × Fin 2` (with `J = \mathrm{diag}(1, -1)`) where `\sigma_1 = 8`, `\sigma_2 = 2`,
`\delta = 1/4 < 1`, and
`\kappa(\tilde{M}^{-1/2} M \tilde{M}^{-1/2}) = 5/3 = (1 + \delta) / (1 - \delta)`. -/
theorem nkp_cond_bound_rank_two_witness :
    ∃ (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) (hM : M.PosDef)
      (B C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ)
      (hB : ∀ i, (B i).IsSymm) (hC : ∀ i, (C i).IsSymm)
      (hM_sum : M = ∑ i : Fin 2, B i ⊗ₖ C i)
      (D : CompactSVD (2 * 2) (2 * 2) 2) (hD : D.IsCompactSVD (nkpRearrangeFlat M))
      (hD_anti : Antitone D.s) (hs_pos : ∀ i : Fin 2, 0 < D.s i),
      let hU := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).1
      let hV := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC hM_sum hD k (hs_pos k)).2
      let δ := nkpDelta (by decide) (by decide) (by decide) hM D hD hD_anti hU hV
      δ = 1 / 4 ∧ 0 < δ ∧ δ < 1 ∧
      let Mt := D.s ⟨0, by decide⟩ •
        (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩) ⊗ₖ nkpUnvec 2 (fun q ↦ D.V q ⟨0, by decide⟩))
      ((CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹).l2CondNumber = (1 + δ) / (1 - δ) := by
  let I₂ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let J₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, -1]
  let B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![((4 : ℝ) • I₂), J₂]
  let C : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ := ![I₂, J₂]
  let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := ∑ i : Fin 2, B i ⊗ₖ C i
  have hB : ∀ i, (B i).IsSymm := fun i ↦ by
    fin_cases i
    · simp [B, I₂, Matrix.IsSymm]
    · simp [B, J₂, Matrix.IsSymm]
  have hC : ∀ i, (C i).IsSymm := fun i ↦ by
    fin_cases i
    · simp [C, I₂, Matrix.IsSymm]
    · simp [C, J₂, Matrix.IsSymm]
  have hM_diag : M = Matrix.diagonal (fun p : Fin 2 × Fin 2 ↦
      if p.1 = p.2 then (5 : ℝ) else 3) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;>
      simp [M, B, C, I₂, J₂, Fin.sum_univ_two] <;> norm_num
  have hM : M.PosDef := by
    rw [hM_diag]
    refine Matrix.PosDef.diagonal fun p ↦ ?_
    split_ifs <;> norm_num
  let r2 : ℝ := 1 / Real.sqrt 2
  have hr2_sq : r2 * r2 = 1 / 2 := by
    dsimp [r2]
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  have hr2_pos : 0 < r2 := div_pos one_pos (Real.sqrt_pos.mpr (by norm_num))
  let Umat : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun p k ↦
      if k = 0 then
        if p = 0 ∨ p = 3 then r2 else 0
      else
        if p = 0 then r2 else if p = 3 then -r2 else 0
  let D : CompactSVD (2 * 2) (2 * 2) 2 := ⟨Umat, ![8, 2], Umat⟩
  have hU_orth : D.U.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [D, Umat, Matrix.mul_apply, Fin.sum_univ_four] <;>
      nlinarith [hr2_sq]
  have hM_eval : nkpRearrangeFlat M = D.eval := by
    ext p q
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨l, k⟩, rfl⟩ := finProdFinEquiv.surjective q
    rw [CompactSVD.eval_apply, nkpRearrangeFlat_def, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply, Equiv.symm_apply_apply, nkpRearrange_apply, hM_diag]
    fin_cases j <;> fin_cases i <;> fin_cases l <;> fin_cases k <;>
      simp [D, Umat, finProdFinEquiv, Fin.sum_univ_two] <;>
      nlinarith [hr2_sq]
  have hD : D.IsCompactSVD (nkpRearrangeFlat M) := by
    refine ⟨hU_orth, hU_orth, fun i ↦ ?_, hM_eval⟩
    fin_cases i <;> norm_num [D]
  have hD_anti : Antitone D.s := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [D] at hij ⊢
    norm_num
  have hs_pos : ∀ i : Fin 2, 0 < D.s i := fun i ↦ by fin_cases i <;> norm_num [D]
  have hU0_eq : nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩) = r2 • I₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Umat, I₂, nkpUnvec_apply, finProdFinEquiv]
  have hU1_eq : nkpUnvec 2 (fun p ↦ D.U p ⟨1, by decide⟩) = r2 • J₂ := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Umat, J₂, nkpUnvec_apply, finProdFinEquiv]
  have hU₁ : (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)).PosDef := by
    rw [hU0_eq]
    exact Matrix.PosDef.one.smul hr2_pos
  have hε_one : nkpModeSign (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) = 1 :=
    nkpModeSign_eq_of_posDef (by decide) (Or.inl rfl) (by simpa using hU₁)
  let hU := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC rfl hD k (hs_pos k)).1
  let hV := fun k ↦ (isSymm_svdModes_of_sum_symm_kronecker hB hC rfl hD k (hs_pos k)).2
  let hpd := orderedCompactSVD_posDef_and_nearestKronecker (by decide) (by decide) (by decide)
    hM hD hD_anti
  have hrad_eq : pencilSpectralRadius (nkpUnvec 2 (fun p ↦ D.U p ⟨1, by decide⟩))
      (nkpModeSign (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) •
        nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) (hU ⟨1, by decide⟩) hpd.2.1 = 1 := by
    rw [← l2_opNorm_pencilNormalized_eq_pencilSpectralRadius]
    have hmat_eq : (CFC.sqrt (nkpModeSign (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) •
          nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)))⁻¹ *
        nkpUnvec 2 (fun p ↦ D.U p ⟨1, by decide⟩) *
        (CFC.sqrt (nkpModeSign (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) •
          nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)))⁻¹ = J₂ := by
      rw [hε_one, one_smul]
      have hsq1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
        (CFC.sqrt_eq_iff (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
          (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
          (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)).mpr (Matrix.mul_one 1)
      have hsq : CFC.sqrt (r2 • I₂) = Real.sqrt r2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        have h := cfcSqrt_smul hr2_pos.le (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ))
        convert h.trans (by rw [hsq1]) using 1
      have hinv : (Real.sqrt r2 • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹ =
          (Real.sqrt r2)⁻¹ • 1 := by
        refine Matrix.inv_eq_right_inv ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr hr2_pos).ne', one_smul, Matrix.one_mul]
      rw [hU0_eq, hU1_eq, hsq, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, smul_smul]
      have hcoef : (Real.sqrt r2)⁻¹ * (Real.sqrt r2)⁻¹ * r2 = 1 := by
        have h1 : (Real.sqrt r2)⁻¹ * (Real.sqrt r2)⁻¹ = r2⁻¹ := by
          rw [← mul_inv, Real.mul_self_sqrt hr2_pos.le]
        rw [h1, inv_mul_cancel₀ hr2_pos.ne']
      rw [hcoef, one_smul]
    rw [hmat_eq]
    have hJ_herm : J₂.IsHermitian := by simp [J₂, Matrix.IsHermitian]
    rw [hJ_herm.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue]
    have hmin_le : -1 ≤ hJ_herm.minEigenvalue := by
      have hspec : ((hJ_herm.minEigenvalue : ℝ) : ℂ) ∈ pencilSpectrum J₂ 1 := by
        rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hJ_herm.isSymm Matrix.PosDef.one]
        refine ⟨hJ_herm.minEigenvalue, ⟨⟨0, by decide⟩, ?_⟩, rfl⟩
        rw [pencilEigenvalues_def, hJ_herm.minEigenvalue_def]
        refine congrFun (Matrix.IsHermitian.eigenvaluesInc_congr ?_ _ _) ⟨0, by decide⟩
        have hsq1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
          (CFC.sqrt_eq_iff (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
            (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
            (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)).mpr (Matrix.mul_one 1)
        simp [Matrix.pencilNormalized_def, hsq1]
      rw [mem_pencilSpectrum_iff] at hspec
      have hdet : (J₂.map Complex.ofRealHom -
          (hJ_herm.minEigenvalue : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom).det =
          (1 - (hJ_herm.minEigenvalue : ℂ)) * (-1 - (hJ_herm.minEigenvalue : ℂ)) := by
        simp [J₂, Matrix.det_fin_two]
      rw [hdet, mul_eq_zero] at hspec
      rcases hspec with h1 | h2
      · have : (hJ_herm.minEigenvalue : ℂ) = ((1 : ℝ) : ℂ) := by
          push_cast; linear_combination -h1
        have : hJ_herm.minEigenvalue = 1 := Complex.ofReal_injective this
        linarith
      · have : (hJ_herm.minEigenvalue : ℂ) = ((-1 : ℝ) : ℂ) := by
          push_cast; linear_combination -h2
        have : hJ_herm.minEigenvalue = -1 := Complex.ofReal_injective this
        linarith
    have hmax_le : hJ_herm.maxEigenvalue ≤ 1 := by
      have hspec : ((hJ_herm.maxEigenvalue : ℝ) : ℂ) ∈ pencilSpectrum J₂ 1 := by
        rw [pencilSpectrum_eq_ofReal_range_pencilEigenvalues hJ_herm.isSymm Matrix.PosDef.one]
        refine ⟨hJ_herm.maxEigenvalue, ⟨⟨1, by decide⟩, ?_⟩, rfl⟩
        rw [pencilEigenvalues_def, hJ_herm.maxEigenvalue_eq_eigenvaluesInc_last]
        refine congrFun (Matrix.IsHermitian.eigenvaluesInc_congr ?_ _ _) ⟨1, by decide⟩
        have hsq1 : CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 :=
          (CFC.sqrt_eq_iff (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
            (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)
            (Matrix.nonneg_iff_posSemidef.mpr Matrix.PosSemidef.one)).mpr (Matrix.mul_one 1)
        simp [Matrix.pencilNormalized_def, hsq1]
      rw [mem_pencilSpectrum_iff] at hspec
      have hdet : (J₂.map Complex.ofRealHom -
          (hJ_herm.maxEigenvalue : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom).det =
          (1 - (hJ_herm.maxEigenvalue : ℂ)) * (-1 - (hJ_herm.maxEigenvalue : ℂ)) := by
        simp [J₂, Matrix.det_fin_two]
      rw [hdet, mul_eq_zero] at hspec
      rcases hspec with h1 | h2
      · have : (hJ_herm.maxEigenvalue : ℂ) = ((1 : ℝ) : ℂ) := by
          push_cast; linear_combination -h1
        have : hJ_herm.maxEigenvalue = 1 := Complex.ofReal_injective this
        linarith
      · have : (hJ_herm.maxEigenvalue : ℂ) = ((-1 : ℝ) : ℂ) := by
          push_cast; linear_combination -h2
        have : hJ_herm.maxEigenvalue = -1 := Complex.ofReal_injective this
        linarith
    have hmax_ge : 1 ≤ hJ_herm.maxEigenvalue := by
      have h1 := hJ_herm.dotProduct_le_maxEigenvalue_mul (![1, 0])
      simp [J₂, dotProduct, Matrix.mulVec, Fin.sum_univ_two] at h1
      linarith
    have hmin_le_max := hJ_herm.minEigenvalue_le_maxEigenvalue
    have hmax_eq : hJ_herm.maxEigenvalue = 1 := le_antisymm hmax_le hmax_ge
    have habs_min : |hJ_herm.minEigenvalue| ≤ 1 := abs_le.mpr ⟨hmin_le, hmin_le_max.trans hmax_le⟩
    rw [hmax_eq, abs_one]
    exact max_eq_right habs_min
  have hδ_val : nkpDelta (by decide) (by decide) (by decide) hM D hD hD_anti hU hV = 1 / 4 := by
    rw [nkpDelta_def]
    have hfilt : Finset.univ.filter (fun i : Fin 2 ↦ 1 ≤ (i : ℕ)) = {⟨1, by decide⟩} := by
      decide
    rw [hfilt, Finset.sum_singleton]
    have hrad_U : pencilSpectralRadius (nkpUnvec 2 (fun p ↦ D.U p ⟨1, by decide⟩))
        (nkpModeSign (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) •
          nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩)) _ _ = 1 := hrad_eq
    change D.s ⟨1, by decide⟩ / D.s ⟨0, by decide⟩ * _ * _ = 1 / 4
    rw [hrad_U]
    norm_num [D]
  have hδ_lt : nkpDelta (by decide) (by decide) (by decide) hM D hD hD_anti hU hV < 1 := by
    rw [hδ_val]; norm_num
  have hres := l2CondNumber_nkp_precond_le (by decide) (by decide) (by decide) hM hB hC rfl
    hD hD_anti hs_pos hδ_lt
  let Mt := D.s ⟨0, by decide⟩ •
    (nkpUnvec 2 (fun p ↦ D.U p ⟨0, by decide⟩) ⊗ₖ nkpUnvec 2 (fun q ↦ D.V q ⟨0, by decide⟩))
  have hMt_four : Mt = (4 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    have hU0' : nkpUnvec 2 (fun p ↦ D.U p 0) = r2 • I₂ := hU0_eq
    dsimp [Mt]
    rw [hU0', Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, smul_smul]
    have h8 : D.s 0 * r2 * r2 = 4 := by
      change (8 : ℝ) * r2 * r2 = 4
      rw [mul_assoc, hr2_sq]; norm_num
    rw [h8]
    simp [I₂]
  have hMt_pd : Mt.PosDef := by
    rw [hMt_four]; exact Matrix.PosDef.one.smul (by norm_num)
  let x₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 1) then 1 else 0
  let y₀ : Fin 2 × Fin 2 → ℝ := fun p ↦ if p = (0, 0) then 1 else 0
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by have := congrFun h (0, 1); simp [x₀] at this
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by have := congrFun h (0, 0); simp [y₀] at this
  have hmin_le : pencilEigenvalues M Mt hM.isHermitian.isSymm hMt_pd ⟨0, by decide⟩ ≤ 3 / 4 := by
    refine
      (pencilEigenvalues_zero_le_rayleighPencil hM.isHermitian.isSymm hMt_pd hx₀_ne).trans_eq ?_
    rw [rayleighPencil_def, hM_diag, hMt_four]
    simp [x₀, dotProduct, Matrix.mulVec]
  have hmax_ge : 5 / 4 ≤ pencilEigenvalues M Mt hM.isHermitian.isSymm hMt_pd ⟨3, by decide⟩ := by
    refine (rayleighPencil_le_pencilEigenvalues_last hM.isHermitian.isSymm hMt_pd hy₀_ne).trans' ?_
    rw [rayleighPencil_def, hM_diag, hMt_four]
    simp [y₀, dotProduct, Matrix.mulVec]
  have hmin_pos : 0 < pencilEigenvalues M Mt hM.isHermitian.isSymm hMt_pd ⟨0, by decide⟩ :=
    posDef_pencilEigenvalues_pos hM hMt_pd ⟨0, by decide⟩
  have hcond_ge : 5 / 3 ≤ ((CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹).l2CondNumber := by
    rw [hres.2.1]
    have heq_min : pencilEigenvalues M Mt hM.isHermitian.isSymm _ ⟨0, Fintype.card_pos⟩ =
        pencilEigenvalues M Mt hM.isHermitian.isSymm hMt_pd ⟨0, by decide⟩ := rfl
    have heq_max : pencilEigenvalues M Mt hM.isHermitian.isSymm _
        ⟨Fintype.card (Fin 2 × Fin 2) - 1, _⟩ =
        pencilEigenvalues M Mt hM.isHermitian.isSymm hMt_pd ⟨3, by decide⟩ := rfl
    rw [heq_min, heq_max, le_div_iff₀ hmin_pos]
    linarith
  have hcond_eq : ((CFC.sqrt Mt)⁻¹ * M * (CFC.sqrt Mt)⁻¹).l2CondNumber =
      (1 + nkpDelta (by decide) (by decide) (by decide) hM D hD hD_anti hU hV) /
      (1 - nkpDelta (by decide) (by decide) (by decide) hM D hD hD_anti hU hV) := by
    refine le_antisymm ?_ ?_
    · convert hres.2.2 using 2
    · rw [hδ_val]
      linarith
  refine ⟨M, hM, B, C, hB, hC, rfl, D, hD, hD_anti, hs_pos, hδ_val,
    by rw [hδ_val]; norm_num, hδ_lt, ?_⟩
  convert hcond_eq using 1

end ConditionNumberBound

/-! ### 2. Appendix: Relative Eigenfrequency Error Identity and Spectral Equivalence -/

section AppendixAnalysis

/-- **Relative eigenfrequency error decomposition**: for nonzero exact frequency `\omega_1` and
discrete frequency `\omega_{h,1}`,
`\left|\frac{\omega_1 - \tilde{\omega}_{h,1}}{\omega_1}\right| =
\left|1 - \frac{\tilde{\omega}_{h,1}}{\omega_{h,1}} \frac{\omega_{h,1}}{\omega_1}\right| =
\left|1 - \frac{\tilde{\omega}_{h,1}}{\omega_{h,1}} + \left(1 - \frac{\omega_{h,1}}{\omega_1}
\right) - \left(1 - \frac{\tilde{\omega}_{h,1}}{\omega_{h,1}}\right)
\left(1 - \frac{\omega_{h,1}}{\omega_1}\right)\right|`. -/
theorem relative_eigenfrequency_error_identity {ω₁ ωh₁ ωth₁ : ℝ}
    (hω₁ : ω₁ ≠ 0) (hωh₁ : ωh₁ ≠ 0) :
    |(ω₁ - ωth₁) / ω₁| = |1 - (ωth₁ / ωh₁) * (ωh₁ / ω₁)| ∧
    |1 - (ωth₁ / ωh₁) * (ωh₁ / ω₁)| =
      |1 - ωth₁ / ωh₁ + (1 - ωh₁ / ω₁) - (1 - ωth₁ / ωh₁) * (1 - ωh₁ / ω₁)| := by
  constructor
  · congr 1
    field_simp [hω₁, hωh₁]
  · congr 1
    ring

/-- **Spectral-equivalence eigenvalue and eigenfrequency bounds**: if
`c_1 \tilde{M} \preceq M \preceq c_2 \tilde{M}` with `0 < c_1` for symmetric positive-definite
stiffness `K` and mass matrices `M, \tilde{M}`, then `0 < c_2` and for every mode `k`,
`c_1 \le \lambda_k(K, \tilde{M}) / \lambda_k(K, M) \le c_2` and the discrete eigenfrequencies
`\omega_{h,k} = \sqrt{\lambda_k(K, M)}`, `\tilde{\omega}_{h,k} = \sqrt{\lambda_k(K, \tilde{M})}`
satisfy `0 < \sqrt{c_1} \le \tilde{\omega}_{h,k} / \omega_{h,k} \le \sqrt{c_2}`. -/
theorem spectral_equivalence_eigenvalue_and_freq_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι]
    {K M Mt : Matrix ι ι ℝ} (hK : K.PosDef) (hM : M.PosDef) (hMt : Mt.PosDef)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlo : c₁ • Mt ≤ M) (hhi : M ≤ c₂ • Mt)
    (k : Fin (Fintype.card ι)) :
    let lam := pencilEigenvalues K M hK.isHermitian.isSymm hM k
    let lamt := pencilEigenvalues K Mt hK.isHermitian.isSymm hMt k
    0 < c₂ ∧
    c₁ ≤ lamt / lam ∧ lamt / lam ≤ c₂ ∧
    0 < Real.sqrt c₁ ∧
    Real.sqrt c₁ ≤ Real.sqrt lamt / Real.sqrt lam ∧
    Real.sqrt lamt / Real.sqrt lam ≤ Real.sqrt c₂ := by
  intro lam lamt
  have hdiv := pencilEigenvalues_div_bounds hK hM hMt k
  have hlamt_pos : 0 < lamt := posDef_pencilEigenvalues_pos hK hMt k
  have hmin_ge : c₁ ≤ pencilEigenvalues M Mt hM.isHermitian.isSymm hMt ⟨0, Fintype.card_pos⟩ := by
    obtain ⟨u, _, heig, -, -⟩ := exists_pencilEigenpairs_basis hM.isHermitian.isSymm hMt
    have hposMt : 0 < u ⟨0, Fintype.card_pos⟩ ⬝ᵥ Mt *ᵥ u ⟨0, Fintype.card_pos⟩ := by
      simpa only [star_trivial] using hMt.dotProduct_mulVec_pos (heig ⟨0, Fintype.card_pos⟩).ne_zero
    have hdiff : 0 ≤ u ⟨0, Fintype.card_pos⟩ ⬝ᵥ (M - c₁ • Mt) *ᵥ u ⟨0, Fintype.card_pos⟩ := by
      simpa only [star_trivial] using
        (Matrix.le_iff.mp hlo).dotProduct_mulVec_nonneg (u ⟨0, Fintype.card_pos⟩)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at hdiff
    rw [(heig ⟨0, Fintype.card_pos⟩).eq_rayleigh_div_of_posDef hMt, le_div_iff₀ hposMt]
    exact hdiff
  have hmax_le : pencilEigenvalues M Mt hM.isHermitian.isSymm hMt
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤ c₂ := by
    let last : Fin (Fintype.card ι) :=
      ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    obtain ⟨u, _, heig, -, -⟩ := exists_pencilEigenpairs_basis hM.isHermitian.isSymm hMt
    have hposMt : 0 < u last ⬝ᵥ Mt *ᵥ u last := by
      simpa only [star_trivial] using hMt.dotProduct_mulVec_pos (heig last).ne_zero
    have hdiff : 0 ≤ u last ⬝ᵥ (c₂ • Mt - M) *ᵥ u last := by
      simpa only [star_trivial] using (Matrix.le_iff.mp hhi).dotProduct_mulVec_nonneg (u last)
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      sub_nonneg] at hdiff
    rw [(heig last).eq_rayleigh_div_of_posDef hMt, div_le_iff₀ hposMt]
    exact hdiff
  have heig_lo : c₁ ≤ lamt / lam := hmin_ge.trans hdiv.1
  have heig_hi : lamt / lam ≤ c₂ := hdiv.2.trans hmax_le
  have hsqrt_div : Real.sqrt lamt / Real.sqrt lam = Real.sqrt (lamt / lam) :=
    (Real.sqrt_div hlamt_pos.le lam).symm
  refine ⟨hc₁.trans_le (heig_lo.trans heig_hi), heig_lo, heig_hi, Real.sqrt_pos.mpr hc₁, ?_, ?_⟩
  · rw [hsqrt_div]; exact Real.sqrt_le_sqrt heig_lo
  · rw [hsqrt_div]; exact Real.sqrt_le_sqrt heig_hi

end AppendixAnalysis

end Papers.arxiv_2212_03614
