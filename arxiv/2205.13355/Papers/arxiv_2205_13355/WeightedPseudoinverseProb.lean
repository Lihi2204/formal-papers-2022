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

public import Papers.arxiv_2205_13355.WeightedPseudoinverse

import PaperLib.Probability.RandomMatrix.GaussianSketchBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Gaussian and Partitioned-Spectrum Weighted Pseudoinverse Bounds

Supplementary probabilistic Gaussian tail bounds and partitioned-spectrum Gaussian bounds (with
mutual block independence of orthogonal eigenvector projections) for the weighted pseudoinverse
$X_A^{\dagger} = A X (X^T A X)^{\dagger}$ accompanying Section 2.2 of Erin Carson and Ieva
Daužickaitė, *Single-Pass Nyström Approximation in Mixed Precision* (`arXiv:2205.13355v3`,
`main_arxiv.tex`).

## Main declarations

- **Unconditional Gaussian probabilistic bound**:
  `measureReal_l2_opNorm_weightedPinv_gt_stdGaussianMatrix_le`.
- **Partitioned-spectrum eigenvector blocks & Gaussian bound**: `eigenvectorBlock`,
  `transpose_eigenvectorBlock_mul`, `transpose_eigenvectorBlock_mul_self`,
  `iIndepFun_eigenvectorBlock_transpose_mul_stdGaussianMatrix`,
  `sum_smul_eigenvectorBlock_le`, `sqrt_sum_mul_sq_singularValues_le`,
  `measureReal_l2_opNorm_weightedPinv_gt_partition_le`.
- **Non-vacuity & sharpness witnesses**:
  `exists_weightedPinv_deterministic_sharpness_fin_two`,
  `exists_weightedPinv_probabilistic_witness_fin_three`.
-/

public section

namespace Papers.arxiv_2205_13355

open Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

private lemma l2_opNorm_eq_singularValues_zero' {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) : ‖M‖ = (toEuclideanLin M).singularValues 0 :=
  LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero (toEuclideanLin M)

private lemma l2_opNorm_le_one_of_transpose_mul_self_eq_one {m k : Type*} [Fintype m]
    [Fintype k] [DecidableEq k] {V : Matrix m k ℝ} (hV : Vᵀ * V = 1) : ‖V‖ ≤ 1 := by
  have hsq : ‖V‖ * ‖V‖ = ‖(1 : Matrix k k ℝ)‖ := by
    simpa only [conjTranspose_eq_transpose_of_trivial, hV] using
      (l2_opNorm_conjTranspose_mul_self V).symm
  have h1 : ‖(1 : Matrix k k ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp
  nlinarith [norm_nonneg V]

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

private lemma transpose_mul_pinv_self_mul_transpose {k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix k n ℝ) : Mᵀ * (M * Mᵀ).pinv = M.pinv := by
  have hdual : (M * Mᵀ).pinv = M.pinvᵀ * M.pinv := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_self_mul_conjTranspose M
  have hsymm : Mᵀ * M.pinvᵀ = M.pinv * M := by
    rw [← transpose_mul, ← conjTranspose_eq_transpose_of_trivial, (isHermitian_pinv_mul M).eq]
  rw [hdual, ← Matrix.mul_assoc, hsymm, pinv_mul_self_mul_pinv]

private lemma submatrix_sortedEigenmatrix_transpose_mul {n k l : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (f : Fin k → Fin n) (g : Fin l → Fin n) :
    ((sortedEigenmatrix hA).submatrix id f)ᵀ * ((sortedEigenmatrix hA).submatrix id g) =
      ((sortedEigenmatrix hA)ᵀ * sortedEigenmatrix hA).submatrix f g := by
  ext i j; rw [Matrix.mul_apply, submatrix_apply, Matrix.mul_apply]; rfl

private lemma norm_toEuclideanLin_sq_eq_dotProduct {p m : Type*} [Fintype p] [Fintype m]
    [DecidableEq m] (B : Matrix p m ℝ) (x : EuclideanSpace ℝ m) :
    ‖toEuclideanLin B x‖ ^ 2 = dotProduct x.ofLp ((Bᵀ * B) *ᵥ x.ofLp) := by
  classical
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left,
    ← toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial,
    toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  simp only [toLpLin_apply, dotProduct_comm]

/-! ### 1. Unconditional Gaussian Probabilistic Bound -/

section GaussianWeightedPinvBounds

private lemma eq_topEigenvectors_mul_diagonal_of_rank_eq {n r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hrn : r ≤ n) (hr : A.rank = r) :
    A = topEigenvectors hA hrn *
        diagonal (fun i : Fin r ↦ (toEuclideanLin A).singularValues i) *
        (topEigenvectors hA hrn)ᵀ ∧
      ∀ i : Fin r, 0 < (toEuclideanLin A).singularValues i := by
  refine ⟨?_, fun i ↦ ?_⟩
  · conv_lhs => rw [sortedEigenmatrix_spec hA]
    rw [topEigenvectors_def]; ext a b; rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, transpose_apply, submatrix_apply, id_eq]
    have hzero : ∀ x : Fin n, ¬ (x : ℕ) < r →
        sortedEigenmatrix hA a x * (toEuclideanLin A).singularValues x *
          sortedEigenmatrix hA b x = 0 := fun x hx ↦ by
      have hσ0 : (toEuclideanLin A).singularValues x = 0 := by
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
          ← rank_eq_finrank_range_toEuclideanLin, hr]; omega
      rw [hσ0, mul_zero, zero_mul]
    rw [← Finset.sum_filter_of_ne (p := fun x : Fin n ↦ (x : ℕ) < r)
      fun x _ hne ↦ by_contra fun hnot ↦ hne (hzero x hnot)]
    refine Finset.sum_bij (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨Fin.castLE hrn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, by ext; rfl⟩)
      (fun _ _ ↦ rfl)
  · have hne : (toEuclideanLin A).singularValues i ≠ 0 := by
      rw [ne_eq, LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin, hr]; exact not_le_of_gt i.isLt
    exact lt_of_le_of_ne ((toEuclideanLin A).singularValues_nonneg _) hne.symm

private lemma weightedPinv_eq_mul_pinv_transpose_of_rank_eq {n r k : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (hrn : r ≤ n) (hr : A.rank = r)
    {X : Matrix (Fin n) (Fin k) ℝ}
    (hZ : (((topEigenvectors hA hrn)ᵀ * X) * ((topEigenvectors hA hrn)ᵀ * X)ᵀ).PosDef) :
    weightedPinv A X = topEigenvectors hA hrn * ((topEigenvectors hA hrn)ᵀ * X).pinvᵀ := by
  obtain ⟨hA_fac, hd_pos⟩ := eq_topEigenvectors_mul_diagonal_of_rank_eq hA hrn hr
  let Wpos := topEigenvectors hA hrn
  let Z := Wposᵀ * X
  let D : Matrix (Fin r) (Fin r) ℝ :=
    diagonal fun i : Fin r ↦ Real.sqrt ((toEuclideanLin A).singularValues i)
  have hD_pos : ∀ i : Fin r, 0 < Real.sqrt ((toEuclideanLin A).singularValues i) :=
    fun i ↦ Real.sqrt_pos.mpr (hd_pos i)
  have hD_unit : IsUnit D := isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦ (hD_pos i).ne'.isUnit)
  have hdetD : IsUnit D.det := (isUnit_iff_isUnit_det D).mp hD_unit
  have hDD : D * D = diagonal (fun i : Fin r ↦ (toEuclideanLin A).singularValues i) := by
    rw [diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i ↦ Real.mul_self_sqrt (hd_pos i).le)
  have hDt : Dᵀ = D := diagonal_transpose _
  let M : Matrix (Fin k) (Fin r) ℝ := Zᵀ * D
  have hMt : Mᵀ = D * Z := by simp [M, transpose_mul, hDt]
  have hAX : A * X = Wpos * D * Mᵀ := by
    rw [show A * X = (Wpos * (D * D) * Wposᵀ) * X by rw [hDD, ← hA_fac], hMt]
    simp only [Z, Matrix.mul_assoc]
  have hXAX : Xᵀ * A * X = M * Mᵀ := by
    rw [show Xᵀ * A * X = Xᵀ * (Wpos * (D * D) * Wposᵀ) * X by rw [hDD, ← hA_fac], hMt]
    have hZt : Zᵀ = Xᵀ * Wpos := by simp [Z, transpose_mul]
    simp only [M, hZt, Z, Matrix.mul_assoc]
  have hZt_inj : Function.Injective Zᵀ.mulVec := by
    rw [← isUnit_conjTranspose_mul_self_iff_mulVec_injective, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]; exact hZ.isUnit
  have h1_inj : Function.Injective ((1 : Matrix (Fin r) (Fin r) ℝ).vecMul) :=
    vecMul_injective_iff_isUnit.mpr isUnit_one
  have hM_pinv : M.pinv = D⁻¹ * Z.pinvᵀ := by
    have hmul := pinv_mul_mul_of_full_rank hZt_inj hD_unit h1_inj
    rw [Matrix.mul_one, pinv_one, Matrix.one_mul] at hmul
    have hp : Zᵀ.pinv = Z.pinvᵀ := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_conjTranspose Z
    exact hmul.trans (congrArg (D⁻¹ * ·) hp)
  rw [weightedPinv_def, hAX, hXAX, Matrix.mul_assoc (Wpos * D),
    transpose_mul_pinv_self_mul_transpose, hM_pinv, ← Matrix.mul_assoc (Wpos * D),
    Matrix.mul_assoc Wpos D D⁻¹, mul_nonsing_inv D hdetD, Matrix.mul_one]

/-- **Unconditional Gaussian probabilistic bound on `weightedPinv`**: for ALL `n k : ℕ`,
every symmetric positive semidefinite `A : Matrix (Fin n) (Fin n) ℝ`, and every `0 < α`,
`P(‖weightedPinv A X‖₂ > √(κ(A_k)) * √k / α) ≤ exp 1 * α` under `stdGaussianMatrix n k`. -/
theorem measureReal_l2_opNorm_weightedPinv_gt_stdGaussianMatrix_le
    {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {X | Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * Real.sqrt k / α <
          ‖weightedPinv A X‖} ≤
      Real.exp 1 * α := by
  let B_thr : ℝ := Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) * Real.sqrt k / α
  have hB_nn : 0 ≤ B_thr := by positivity
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hempty : {X : Matrix (Fin n) (Fin 0) ℝ | B_thr < ‖weightedPinv A X‖} = ∅ := by
      ext X; have h0 : weightedPinv A X = 0 := by ext _ j; exact Fin.elim0 j
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, h0, norm_zero]
      exact hB_nn
    rw [hempty, measureReal_empty]; positivity
  have hk1 : 1 ≤ k := hk_pos
  by_cases hA0 : A = 0
  · have hempty : {X : Matrix (Fin n) (Fin k) ℝ | B_thr < ‖weightedPinv A X‖} = ∅ := by
      ext X; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hA0,
        weightedPinv_zero_left, norm_zero]; exact hB_nn
    rw [hempty, measureReal_empty]; positivity
  by_cases hσA : 0 < (toEuclideanLin A).singularValues (k - 1)
  · have hk_lt_n : k - 1 < n := by
      have hlt : k - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) :=
        lt_of_not_ge fun hge ↦ hσA.ne' ((toEuclideanLin A).singularValues_of_finrank_le hge)
      rwa [finrank_euclideanSpace, Fintype.card_fin] at hlt
    have hkn : k ≤ n := by omega
    let W₁ := topEigenvectors hA hkn
    have hmp := TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
      (transpose_topEigenvectors_mul_self hA hkn)
    let S_G : Set (Matrix (Fin k) (Fin k) ℝ) :=
      {G | (toEuclideanLin G).singularValues (k - 1) < α / Real.sqrt k}
    have hSG_ms : MeasurableSet S_G :=
      measurableSet_lt (measurable_singularValues k k (k - 1)) measurable_const
    have hsub : {X : Matrix (Fin n) (Fin k) ℝ | B_thr < ‖weightedPinv A X‖} ⊆
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦ W₁ᵀ * X) ⁻¹' S_G := fun X hX ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S_G] at hX ⊢
      by_contra hge
      have hge' : α / Real.sqrt k ≤ (toEuclideanLin (W₁ᵀ * X)).singularValues (k - 1) :=
        not_lt.mp hge
      have hk_r : (0 : ℝ) < k := by exact_mod_cast hk1
      have hq_pos : 0 < α / Real.sqrt k := div_pos hα (Real.sqrt_pos.mpr hk_r)
      have hσW : 0 < (toEuclideanLin (W₁ᵀ * X)).singularValues (k - 1) := lt_of_lt_of_le hq_pos hge'
      have hdet_le := l2_opNorm_weightedPinv_le_of_topEigenvectors hk1 hkn hA hσA hσW
      have hstep : Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) /
          (toEuclideanLin (W₁ᵀ * X)).singularValues (k - 1) ≤ B_thr :=
        (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hq_pos hge').trans_eq
          (div_div_eq_mul_div _ _ _)
      exact not_le_of_gt hX (hdet_le.trans hstep)
    calc (TauCeti.Probability.stdGaussianMatrix n k).real {X | B_thr < ‖weightedPinv A X‖}
        ≤ (TauCeti.Probability.stdGaussianMatrix n k).real
            ((fun X : Matrix (Fin n) (Fin k) ℝ ↦ W₁ᵀ * X) ⁻¹' S_G) := measureReal_mono hsub
      _ = (TauCeti.Probability.stdGaussianMatrix k k).real S_G := by
          rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hSG_ms, hmp.map_eq]
      _ ≤ Real.exp 1 * α := measureReal_singularValues_pred_lt_stdGaussianMatrix_le hk1 hα.le
  · by_cases hexp1 : 1 ≤ Real.exp 1 * α
    · exact measureReal_le_one.trans hexp1
    have hexp_lt : Real.exp 1 * α < 1 := not_le.mp hexp1
    let r : ℕ := A.rank
    have hr1 : 1 ≤ r := by
      have h0 : 0 < (toEuclideanLin A).singularValues 0 := by
        rw [← l2_opNorm_eq_singularValues_zero' A]; exact norm_pos_iff.mpr hA0
      have hne : ¬ A.rank ≤ 0 := by
        rw [rank_eq_finrank_range_toEuclideanLin,
          ← LinearMap.singularValues_eq_zero_iff_le_finrank_range]; exact h0.ne'
      omega
    have hr_le : r ≤ k - 1 := by
      have h0 : (toEuclideanLin A).singularValues (k - 1) = 0 :=
        le_antisymm (not_lt.mp hσA) ((toEuclideanLin A).singularValues_nonneg _)
      rwa [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
        ← rank_eq_finrank_range_toEuclideanLin] at h0
    have hr_lt_k : r < k := by omega
    have hrn : r ≤ n := by simpa only [Fintype.card_fin] using A.rank_le_card_height
    let p : ℕ := k - r
    have hrp : r + p = k := by omega
    have htrunc : A.truncatedSVD k = A := truncatedSVD_eq_self_of_rank_le (by omega)
    have hcond_ge : 1 ≤ Real.sqrt (l2PinvCondNumber (A.truncatedSVD k)) :=
      Real.one_le_sqrt.mpr (by rw [htrunc]; exact one_le_l2PinvCondNumber_of_ne_zero hA0)
    have hk_r : (0 : ℝ) < k := by exact_mod_cast hk1
    have hB_ge : Real.sqrt k / α ≤ B_thr :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) hcond_ge) hα.le
    let Wpos := topEigenvectors hA hrn
    have hmp := TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
      (transpose_topEigenvectors_mul_self hA hrn)
    let q : ℝ := α / Real.sqrt k
    have hq_pos : 0 < q := div_pos hα (Real.sqrt_pos.mpr hk_r)
    let E_W : Set (selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ)) :=
      {W | (W : Matrix (Fin r) (Fin r) ℝ).PosDef ∧
        TauCeti.Probability.wishartMinEigenvalue W < q ^ 2}
    have hEW_ms : MeasurableSet E_W :=
      (TauCeti.isOpen_posDefMatrix r).measurableSet.inter
        (measurableSet_Iio.preimage (TauCeti.Probability.measurable_wishartMinEigenvalue r))
    let S_Z : Set (Matrix (Fin r) (Fin k) ℝ) :=
      TauCeti.Probability.gramSym ⁻¹' E_W ∪ {Z | ¬ (Z * Zᵀ).PosDef}
    have hsub : {X : Matrix (Fin n) (Fin k) ℝ | B_thr < ‖weightedPinv A X‖} ⊆
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦ Wposᵀ * X) ⁻¹' S_Z := fun X hX ↦ by
      simp only [Set.mem_ofPred_eq] at hX
      let Z := Wposᵀ * X
      by_cases hZ : (Z * Zᵀ).PosDef
      · refine Or.inl ⟨(TauCeti.Probability.coe_gramSym Z).symm ▸ hZ, ?_⟩
        have hwp := weightedPinv_eq_mul_pinv_transpose_of_rank_eq hA hrn rfl hZ
        have hW_le : ‖Wpos‖ ≤ 1 :=
          l2_opNorm_le_one_of_transpose_mul_self_eq_one
            (transpose_topEigenvectors_mul_self hA hrn)
        have hZt_norm : ‖Z.pinvᵀ‖ = ‖Z.pinv‖ := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using l2_opNorm_conjTranspose Z.pinv
        have hnorm_le : ‖weightedPinv A X‖ ≤
            (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
              (TauCeti.Probability.gramSym Z)))⁻¹ := by
          calc ‖weightedPinv A X‖ ≤ ‖Wpos‖ * ‖Z.pinvᵀ‖ := by rw [hwp]; exact l2_opNorm_mul _ _
            _ ≤ 1 * ‖Z.pinv‖ := by
                rw [hZt_norm]; exact mul_le_mul_of_nonneg_right hW_le (norm_nonneg _)
            _ = _ := by rw [one_mul, l2_opNorm_pinv_eq_inv_sqrt_wishartMinEigenvalue hr1 hZ]
        have hlt_inv : q⁻¹ < (Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
            (TauCeti.Probability.gramSym Z)))⁻¹ :=
          ((inv_div α (Real.sqrt k)).trans_le hB_ge).trans_lt (hX.trans_le hnorm_le)
        have hw_pos : 0 < Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
            (TauCeti.Probability.gramSym Z)) :=
          inv_pos.mp ((inv_pos.mpr hq_pos).trans hlt_inv)
        have hsqrt_lt : Real.sqrt (TauCeti.Probability.wishartMinEigenvalue
            (TauCeti.Probability.gramSym Z)) < q := (inv_lt_inv₀ hq_pos hw_pos).mp hlt_inv
        have hw_nn : 0 ≤ TauCeti.Probability.wishartMinEigenvalue
            (TauCeti.Probability.gramSym Z) := by
          by_contra hneg
          rw [Real.sqrt_eq_zero_of_nonpos (not_le.mp hneg).le] at hw_pos
          exact lt_irrefl 0 hw_pos
        simpa only [Real.sq_sqrt hw_nn] using
          pow_lt_pow_left₀ hsqrt_lt (Real.sqrt_nonneg _) two_ne_zero
      · exact Or.inr hZ
    have hSZ_ms : MeasurableSet S_Z := by
      have hpos_ms : MeasurableSet {Z : Matrix (Fin r) (Fin k) ℝ | (Z * Zᵀ).PosDef} := by
        rw [show {Z : Matrix (Fin r) (Fin k) ℝ | (Z * Zᵀ).PosDef} =
          TauCeti.Probability.gramSym ⁻¹' {W | (W : Matrix (Fin r) (Fin r) ℝ).PosDef} by
            ext Z; simp [TauCeti.Probability.coe_gramSym]]
        exact (TauCeti.isOpen_posDefMatrix r).measurableSet.preimage
          (TauCeti.Probability.measurable_gramSym r k)
      exact (hEW_ms.preimage (TauCeti.Probability.measurable_gramSym r k)).union hpos_ms.compl
    have hnull : (TauCeti.Probability.stdGaussianMatrix r k) {Z | ¬ (Z * Zᵀ).PosDef} = 0 :=
      mem_ae_iff.mp (TauCeti.Probability.ae_posDef_mul_transpose_stdGaussianMatrix hr_lt_k.le)
    have hmeas_Z : (TauCeti.Probability.stdGaussianMatrix r k) S_Z ≤
        (TauCeti.Probability.stdGaussianMatrix r k) (TauCeti.Probability.gramSym ⁻¹' E_W) :=
      (measure_union_le _ _).trans_eq (by rw [hnull, add_zero])
    have hreal_Z : (TauCeti.Probability.stdGaussianMatrix r k).real S_Z ≤
        ((TauCeti.Probability.stdGaussianMatrix r k).map
          (TauCeti.Probability.gramSym (k := r) (n := k))).real E_W := by
      rw [Measure.real, Measure.real,
        Measure.map_apply (TauCeti.Probability.measurable_gramSym r k) hEW_ms]
      exact ENNReal.toReal_mono (measure_ne_top _ _) hmeas_Z
    rw [TauCeti.Probability.map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure hr_lt_k.le,
      show (k : ℝ) = (r : ℝ) + p by exact_mod_cast hrp.symm] at hreal_Z
    have hwish := TauCeti.Probability.measureReal_minEigenvalue_lt_nonsingularWishartMeasure_le_pow
      (p := p) hr1 (sq_pos_of_pos hq_pos)
    have hrhs_le : (Real.exp 1 * Real.sqrt ((r : ℝ) + p) / ((p : ℝ) + 1) * Real.sqrt (q ^ 2)) ^
        (p + 1) ≤ Real.exp 1 * α := by
      rw [Real.sqrt_sq hq_pos.le, show (r : ℝ) + p = k by exact_mod_cast hrp,
        show Real.exp 1 * Real.sqrt k / ((p : ℝ) + 1) * q = Real.exp 1 * α / ((p : ℝ) + 1) by
          simp only [q]
          field_simp [(Real.sqrt_pos.mpr hk_r).ne', show (p : ℝ) + 1 ≠ 0 by positivity]]
      have hp1 : (1 : ℝ) ≤ (p : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p]
      exact (pow_le_pow_left₀ (by positivity) (div_le_self (by positivity) hp1) (p + 1)).trans
        (pow_le_of_le_one (by positivity) hexp_lt.le (Nat.succ_ne_zero p))
    calc (TauCeti.Probability.stdGaussianMatrix n k).real {X | B_thr < ‖weightedPinv A X‖}
        ≤ (TauCeti.Probability.stdGaussianMatrix n k).real
            ((fun X : Matrix (Fin n) (Fin k) ℝ ↦ Wposᵀ * X) ⁻¹' S_Z) := measureReal_mono hsub
      _ = (TauCeti.Probability.stdGaussianMatrix r k).real S_Z := by
          rw [Measure.real, Measure.real, ← Measure.map_apply hmp.measurable hSZ_ms, hmp.map_eq]
      _ ≤ Real.exp 1 * α := (hreal_Z.trans hwish).trans hrhs_le

end GaussianWeightedPinvBounds

/-! ### 2. Partitioned-Spectrum Eigenvector Blocks and Probabilistic Bound -/

section PartitionedSpectrumBounds

/-- The `i`-th `n × k` orthonormal eigenvector block `W_i` (`i : Fin j`) of a symmetric positive
semidefinite matrix `A : Matrix (Fin n) (Fin n) ℝ` when `j * k ≤ n`. -/
noncomputable def eigenvectorBlock {n k j : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hjk : j * k ≤ n) (i : Fin j) : Matrix (Fin n) (Fin k) ℝ :=
  (sortedEigenmatrix hA).submatrix id fun r : Fin k ↦
    ⟨i.1 * k + r.1, by nlinarith [i.isLt, r.isLt]⟩

/-- Definitional expansion of `eigenvectorBlock`. -/
theorem eigenvectorBlock_def {n k j : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hjk : j * k ≤ n) (i : Fin j) :
    eigenvectorBlock hA hjk i = (sortedEigenmatrix hA).submatrix id
      fun r : Fin k ↦ ⟨i.1 * k + r.1, by nlinarith [i.isLt, r.isLt]⟩ := by rfl

/-- Mutual block orthonormality `(eigenvectorBlock hA hjk i)ᵀ * eigenvectorBlock hA hjk i' =
if i = i' then 1 else 0`. -/
theorem transpose_eigenvectorBlock_mul {n k j : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hjk : j * k ≤ n) (i i' : Fin j) :
    (eigenvectorBlock hA hjk i)ᵀ * eigenvectorBlock hA hjk i' = if i = i' then 1 else 0 := by
  let f : Fin j → Fin k → Fin n := fun a r ↦ ⟨a.1 * k + r.1, by nlinarith [a.isLt, r.isLt]⟩
  rw [eigenvectorBlock_def, eigenvectorBlock_def, submatrix_sortedEigenmatrix_transpose_mul,
    transpose_sortedEigenmatrix_mul_self hA]
  ext r s; rw [submatrix_apply, Matrix.one_apply]
  by_cases hii : i = i'
  · subst hii
    have hrs : f i r = f i s ↔ r = s := by simp [f, Fin.ext_iff]
    rw [show (if i = i then (1 : Matrix (Fin k) (Fin k) ℝ) else 0) r s =
      if r = s then 1 else 0 by simp [Matrix.one_apply]]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hrs.mp h1) h2
    · exact absurd (hrs.mpr h3) h1
    · rfl
  · have hne : f i r ≠ f i' s := fun heq ↦ by
      have hval : i.1 * k + r.1 = i'.1 * k + s.1 := congrArg Fin.val heq
      rcases lt_or_gt_of_ne (fun h : i.1 = i'.1 ↦ hii (Fin.ext h)) with hlt | hgt
      · have h1 : (i.1 + 1) * k ≤ i'.1 * k := Nat.mul_le_mul_right k hlt
        nlinarith [r.isLt]
      · have h1 : (i'.1 + 1) * k ≤ i.1 * k := Nat.mul_le_mul_right k hgt
        nlinarith [s.isLt]
    rw [show (if i = i' then (1 : Matrix (Fin k) (Fin k) ℝ) else 0) r s = 0 by simp [hii]]
    split_ifs with h1
    · exact absurd h1 hne
    · rfl

@[simp, grind =]
theorem transpose_eigenvectorBlock_mul_self {n k j : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hjk : j * k ≤ n) (i : Fin j) :
    (eigenvectorBlock hA hjk i)ᵀ * eigenvectorBlock hA hjk i = 1 := by
  simpa using transpose_eigenvectorBlock_mul hA hjk i i

private def blockIdxEquiv {j k : ℕ} (hk : 1 ≤ k) : Fin j × Fin k ≃ Fin (j * k) where
  toFun p := ⟨p.1.1 * k + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
  invFun m := (⟨m.1 / k, Nat.div_lt_of_lt_mul (by linarith [m.isLt])⟩, ⟨m.1 % k, Nat.mod_lt _ hk⟩)
  left_inv p := by
    ext <;> dsimp only
    · rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv m := by ext; exact Nat.div_add_mod' m.1 k

/-- **Mutual Gaussian independence of the partitioned sketches `W_iᵀ * X`**: for `1 ≤ k`,
`j * k ≤ n`, and `X ~ stdGaussianMatrix n k`, the `k × k` blocks
`i ↦ (eigenvectorBlock hA hjk i)ᵀ * X` are mutually independent. -/
theorem iIndepFun_eigenvectorBlock_transpose_mul_stdGaussianMatrix
    {n k j : ℕ} (hk : 1 ≤ k) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hjk : j * k ≤ n) :
    iIndepFun
      (fun i : Fin j ↦ fun X : Matrix (Fin n) (Fin k) ℝ ↦ (eigenvectorBlock hA hjk i)ᵀ * X)
      (TauCeti.Probability.stdGaussianMatrix n k) := by
  let W_all := topEigenvectors hA hjk
  have hmp_all := TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
    (transpose_topEigenvectors_mul_self hA hjk)
  let e : Fin j × (Fin k × Fin k) ≃ Fin (j * k) × Fin k :=
    ((Equiv.prodAssoc (Fin j) (Fin k) (Fin k)).symm).trans
      ((blockIdxEquiv (j := j) hk).prodCongr (Equiv.refl (Fin k)))
  have hmp_reidx := (measurePreserving_piCongrLeft
    (fun _ : Fin (j * k) × Fin k ↦ gaussianReal 0 1) e).symm
    (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e)
  let cur : (Fin j × (Fin k × Fin k) → ℝ) → (Fin j → Fin k × Fin k → ℝ) := fun z i p ↦ z (i, p)
  let uncur : (Fin j → Fin k × Fin k → ℝ) → (Fin j × (Fin k × Fin k) → ℝ) := fun h q ↦ h q.1 q.2
  have hcur_meas : Measurable cur :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (i, p)
  have huncur_meas : Measurable uncur :=
    measurable_pi_iff.mpr fun q ↦ (measurable_pi_apply q.2).comp (measurable_pi_apply q.1)
  have huncur_map :
      (Measure.pi fun _ : Fin j ↦ Measure.pi fun _ : Fin k × Fin k ↦ gaussianReal 0 1).map uncur =
        Measure.pi fun _ : Fin j × (Fin k × Fin k) ↦ gaussianReal 0 1 := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply huncur_meas (MeasurableSet.univ_pi hs),
      show uncur ⁻¹' Set.univ.pi s =
        Set.univ.pi fun i : Fin j ↦ Set.univ.pi fun p : Fin k × Fin k ↦ s (i, p) by
        ext h; simp [uncur, Set.mem_pi], Measure.pi_pi]
    simp_rw [Measure.pi_pi, ← Fintype.prod_prod_type']
  have hcur_mp : MeasurePreserving cur
      (Measure.pi fun _ : Fin j × (Fin k × Fin k) ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin j ↦ Measure.pi fun _ : Fin k × Fin k ↦ gaussianReal 0 1) :=
    ⟨hcur_meas, by
      rw [← huncur_map, Measure.map_map hcur_meas huncur_meas,
        show cur ∘ uncur = id by funext h; ext i p; rfl, Measure.map_id]⟩
  have hmat_mp := MeasureTheory.measurePreserving_pi
    (fun _ : Fin j ↦ Measure.pi fun _ : Fin k × Fin k ↦ gaussianReal 0 1)
    (fun _ : Fin j ↦ TauCeti.Probability.stdGaussianMatrix k k)
    (fun _ ↦ TauCeti.Probability.measurePreserving_of_pi_stdGaussianMatrix k k)
  have hchain := hmat_mp.comp (hcur_mp.comp (hmp_reidx.comp
    ((TauCeti.Probability.measurePreserving_entry_stdGaussianMatrix (j * k) k).comp hmp_all)))
  have hfn_eq : (fun X : Matrix (Fin n) (Fin k) ℝ ↦ fun i : Fin j ↦
        (eigenvectorBlock hA hjk i)ᵀ * X) =
      (fun g i ↦ Matrix.of fun r c ↦ g i (r, c)) ∘ cur ∘
        (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e).symm ∘
        (fun Y : Matrix (Fin (j * k)) (Fin k) ℝ ↦ fun p : Fin (j * k) × Fin k ↦ Y p.1 p.2) ∘
        fun X : Matrix (Fin n) (Fin k) ℝ ↦ W_allᵀ * X := by
    funext X i; ext r c
    change ((eigenvectorBlock hA hjk i)ᵀ * X) r c =
      (Equiv.piCongrLeft (fun _ ↦ ℝ) e).symm (fun p ↦ (W_allᵀ * X) p.1 p.2) (i, (r, c))
    rw [Equiv.piCongrLeft_symm_apply]
    simp only [e, Equiv.trans_apply, Equiv.prodAssoc_symm_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, id_eq, blockIdxEquiv, Equiv.coe_fn_mk, W_all, topEigenvectors_def,
      eigenvectorBlock_def, Matrix.mul_apply, transpose_apply, submatrix_apply]; rfl
  have hmeas_i : ∀ i : Fin j,
      Measurable (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (eigenvectorBlock hA hjk i)ᵀ * X) :=
    fun _ ↦ (continuous_const.matrix_mul continuous_id).measurable
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hmeas_i i).aemeasurable, hfn_eq, hchain.map_eq]
  congr 1; funext i
  exact (TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
    (transpose_eigenvectorBlock_mul_self hA hjk i)).map_eq.symm

/-- Block-partitioned Loewner lower bound
`∑ i : Fin j, σ_{(i + 1) * k - 1}(A) • (W_i * W_iᵀ) ≤ A`. -/
theorem sum_smul_eigenvectorBlock_le {n k j : ℕ} (hk : 1 ≤ k) (hjk : j * k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ∑ i : Fin j, ((toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)) •
      (eigenvectorBlock hA hjk i * (eigenvectorBlock hA hjk i)ᵀ) ≤ A := by
  let W := sortedEigenmatrix hA
  let d_low : Fin n → ℝ := fun idx ↦
    if (idx : ℕ) < j * k then (toEuclideanLin A).singularValues (((idx : ℕ) / k + 1) * k - 1) else 0
  have hproj : ∑ i : Fin j, ((toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)) •
      (eigenvectorBlock hA hjk i * (eigenvectorBlock hA hjk i)ᵀ) = W * diagonal d_low * Wᵀ := by
    ext a b
    have hlhs : (∑ i : Fin j, ((toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)) •
        (eigenvectorBlock hA hjk i * (eigenvectorBlock hA hjk i)ᵀ)) a b =
        ∑ x : Fin j, ∑ r : Fin k, (toEuclideanLin A).singularValues ((x.1 + 1) * k - 1) *
          (W a ⟨x.1 * k + r.1, by nlinarith [x.isLt, r.isLt]⟩ *
            W b ⟨x.1 * k + r.1, by nlinarith [x.isLt, r.isLt]⟩) := by
      rw [Matrix.sum_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Finset.mul_sum]; rfl
    have hsplit : (W * diagonal d_low * Wᵀ) a b =
        ∑ x ∈ Finset.univ.filter (fun x : Fin n ↦ (x : ℕ) < j * k),
          (toEuclideanLin A).singularValues (((x : ℕ) / k + 1) * k - 1) * (W a x * W b x) := by
      have hm : (W * diagonal d_low * Wᵀ) a b = ∑ x : Fin n, d_low x * (W a x * W b x) := by
        rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [mul_diagonal, transpose_apply]; ring
      rw [hm, Finset.sum_filter]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [d_low]; split_ifs <;> ring
    rw [hlhs, ← Fintype.sum_prod_type', hsplit]
    let eqv := blockIdxEquiv (j := j) hk
    refine Finset.sum_bij (fun p _ ↦ Fin.castLE hjk (eqv p))
      (fun p _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eqv p).isLt⟩)
      (fun _ _ _ _ h ↦ eqv.injective (Fin.castLE_injective hjk h))
      (fun x hx ↦ ⟨eqv.symm ⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, by simp [eqv]⟩)
      (fun p _ ↦ ?_)
    have hdiv : (Fin.castLE hjk (eqv p) : ℕ) / k = p.1.1 := by
      change (p.1.1 * k + p.2.1) / k = p.1.1
      rw [add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt p.2.isLt, zero_add]
    rw [hdiv]; rfl
  rw [hproj]
  refine diag_lower_le_of_sortedEigenmatrix hA d_low fun idx ↦ ?_
  dsimp only [d_low]; split_ifs with hlt
  · refine (toEuclideanLin A).singularValues_antitone ?_
    have hmod : (idx : ℕ) % k < k := Nat.mod_lt _ hk
    have hdm := Nat.div_add_mod' (idx : ℕ) k
    have h1 : ((idx : ℕ) / k + 1) * k = (idx : ℕ) / k * k + k := Nat.succ_mul _ _
    omega
  · exact (toEuclideanLin A).singularValues_nonneg _

/-- **Deterministic partitioned singular-value lower bound**: for `1 ≤ k` and `j * k ≤ n`,
`√(∑_{i < j} σ_{(i+1)k - 1}(A) * σ_{k-1}(W_iᵀ * X)²) ≤ σ_{k-1}(Xᵀ * CFC.sqrt A)`. -/
theorem sqrt_sum_mul_sq_singularValues_le {n k j : ℕ} (hk : 1 ≤ k) (hjk : j * k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (X : Matrix (Fin n) (Fin k) ℝ) :
    Real.sqrt (∑ i : Fin j, (toEuclideanLin A).singularValues ((i.1 + 1) * k - 1) *
        (toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)).singularValues (k - 1) ^ 2) ≤
      (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (k - 1) := by
  let S := CFC.sqrt A
  have hSt : Sᵀ = S := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.eq
  have hadj : (toEuclideanLin (Xᵀ * S)).singularValues (k - 1) =
      (toEuclideanLin (S * X)).singularValues (k - 1) := by
    rw [show Xᵀ * S = (S * X)ᴴ by rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, hSt],
      toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
  rw [hadj]
  have hfin_k : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by
    rw [finrank_euclideanSpace, Fintype.card_fin]
  let idx_last : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin k))) := ⟨k - 1, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin k) := (toEuclideanLin (S * X)).rightSingularBasis idx_last
  have hx₀_norm : ‖x₀‖ = 1 := (toEuclideanLin (S * X)).rightSingularBasis.norm_eq_one idx_last
  have hx₀_act : ‖toEuclideanLin (S * X) x₀‖ = (toEuclideanLin (S * X)).singularValues (k - 1) :=
    (toEuclideanLin (S * X)).norm_apply_rightSingularBasis idx_last
  have hloew := Matrix.le_iff.mp (sum_smul_eigenvectorBlock_le hk hjk hA)
  have hquad_nn := (hloew.conjTranspose_mul_mul_same X).dotProduct_mulVec_nonneg x₀.ofLp
  have hSX_gram : (S * X)ᵀ * (S * X) = Xᵀ * A * X := by
    rw [transpose_mul, hSt, Matrix.mul_assoc, ← Matrix.mul_assoc S S X,
      CFC.sqrt_mul_sqrt_self A hA.nonneg, ← Matrix.mul_assoc]
  have hquad_eq : dotProduct x₀.ofLp
      ((Xᴴ * (A - ∑ i : Fin j, ((toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)) •
        (eigenvectorBlock hA hjk i * (eigenvectorBlock hA hjk i)ᵀ)) * X) *ᵥ x₀.ofLp) =
      ‖toEuclideanLin (S * X) x₀‖ ^ 2 -
        ∑ i : Fin j, (toEuclideanLin A).singularValues ((i.1 + 1) * k - 1) *
          ‖toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X) x₀‖ ^ 2 := by
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_sub, Matrix.sub_mul, sub_mulVec,
      dotProduct_sub, ← hSX_gram, ← norm_toEuclideanLin_sq_eq_dotProduct]
    congr 1; rw [Matrix.mul_sum, Matrix.sum_mul, sum_mulVec, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hblk : Xᵀ * (((toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)) •
        (eigenvectorBlock hA hjk i * (eigenvectorBlock hA hjk i)ᵀ)) * X =
        ((toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)) •
          (((eigenvectorBlock hA hjk i)ᵀ * X)ᵀ * ((eigenvectorBlock hA hjk i)ᵀ * X)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, transpose_mul, transpose_transpose]
      simp only [Matrix.mul_assoc]
    rw [hblk, smul_mulVec, dotProduct_smul, smul_eq_mul, ← norm_toEuclideanLin_sq_eq_dotProduct]
  rw [star_trivial, hquad_eq, sub_nonneg] at hquad_nn
  have hmin_le : ∀ i : Fin j,
      (toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)).singularValues (k - 1) ^ 2 ≤
        ‖toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X) x₀‖ ^ 2 := fun i ↦ by
    let T_i := toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)
    have hmem : x₀ ∈ T_i.rightSingularBasis.spanIndices {m | (m : ℕ) ≤ k - 1} := by
      rw [T_i.rightSingularBasis.mem_spanIndices_iff]; intro idx hidx
      exact absurd (Nat.le_pred_of_lt (lt_of_lt_of_eq idx.isLt hfin_k)) hidx
    have h1 := T_i.singularValues_mul_norm_le_norm_apply hmem
    rw [hx₀_norm, mul_one] at h1
    exact pow_le_pow_left₀ (T_i.singularValues_nonneg _) h1 2
  have hsum_le : ∑ i : Fin j, (toEuclideanLin A).singularValues ((i.1 + 1) * k - 1) *
        (toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)).singularValues (k - 1) ^ 2 ≤
      ((toEuclideanLin (S * X)).singularValues (k - 1)) ^ 2 := by
    rw [← hx₀_act]
    exact (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmin_le i)
      ((toEuclideanLin A).singularValues_nonneg _)).trans hquad_nn
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq
    (Real.sqrt_sq ((toEuclideanLin (S * X)).singularValues_nonneg _))

/-- **Partitioned-spectrum Gaussian probabilistic bound on `weightedPinv`**: for `1 ≤ k`,
`1 ≤ j`, `j * k ≤ n`, PSD `A` with `0 < σ_{j*k - 1}(A)`, and `0 < α`,
`P(‖weightedPinv A X‖₂ > √‖A‖ * √k / (α * √(∑_{i < j} σ_{(i+1)k - 1}(A)))) ≤ j * exp 1 * α`. -/
theorem measureReal_l2_opNorm_weightedPinv_gt_partition_le
    {n k j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) (hjk : j * k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hσ : 0 < (toEuclideanLin A).singularValues (j * k - 1)) {α : ℝ} (hα : 0 < α) :
    (TauCeti.Probability.stdGaussianMatrix n k).real
        {X | Real.sqrt ‖A‖ * Real.sqrt k /
            (α * Real.sqrt (∑ i : Fin j, (toEuclideanLin A).singularValues ((i.1 + 1) * k - 1))) <
          ‖weightedPinv A X‖} ≤
      (j : ℝ) * Real.exp 1 * α := by
  let S_lam : ℝ := ∑ i : Fin j, (toEuclideanLin A).singularValues ((i.1 + 1) * k - 1)
  have hS_pos : 0 < S_lam := by
    let i_last : Fin j := ⟨j - 1, by omega⟩
    have hlast_eq : (i_last.1 + 1) * k - 1 = j * k - 1 := by
      change (j - 1 + 1) * k - 1 = j * k - 1; rw [Nat.sub_add_cancel hj]
    exact lt_of_lt_of_le (hlast_eq.symm ▸ hσ)
      (Finset.single_le_sum (fun i _ ↦ (toEuclideanLin A).singularValues_nonneg _)
        (Finset.mem_univ i_last))
  have hk_r : (0 : ℝ) < k := by exact_mod_cast hk
  let q : ℝ := α / Real.sqrt k
  have hq_pos : 0 < q := div_pos hα (Real.sqrt_pos.mpr hk_r)
  let E_bad : Fin j → Set (Matrix (Fin n) (Fin k) ℝ) := fun i ↦
    {X | (toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)).singularValues (k - 1) < q}
  have hsub : {X : Matrix (Fin n) (Fin k) ℝ |
        Real.sqrt ‖A‖ * Real.sqrt k / (α * Real.sqrt S_lam) < ‖weightedPinv A X‖} ⊆
      ⋃ i : Fin j, E_bad i := fun X hX ↦ by
    simp only [Set.mem_ofPred_eq] at hX; by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    have hall : ∀ i : Fin j,
        q ^ 2 ≤ (toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)).singularValues (k - 1) ^ 2 :=
      fun i ↦ pow_le_pow_left₀ hq_pos.le (not_lt.mp (hnot i)) 2
    have hsum_ge : q ^ 2 * S_lam ≤
        ∑ i : Fin j, (toEuclideanLin A).singularValues ((i.1 + 1) * k - 1) *
          (toEuclideanLin ((eigenvectorBlock hA hjk i)ᵀ * X)).singularValues (k - 1) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [mul_comm (q ^ 2)]
      exact mul_le_mul_of_nonneg_left (hall i) ((toEuclideanLin A).singularValues_nonneg _)
    have hσM_ge : q * Real.sqrt S_lam ≤
        (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (k - 1) := by
      calc q * Real.sqrt S_lam = Real.sqrt (q ^ 2 * S_lam) := by
            rw [Real.sqrt_mul (sq_nonneg q), Real.sqrt_sq hq_pos.le]
        _ ≤ _ := (Real.sqrt_le_sqrt hsum_ge).trans (sqrt_sum_mul_sq_singularValues_le hk hjk hA X)
    have hqS_pos : 0 < q * Real.sqrt S_lam := mul_pos hq_pos (Real.sqrt_pos.mpr hS_pos)
    have hσM_pos : 0 <
        (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (Fintype.card (Fin k) - 1) := by
      rw [Fintype.card_fin]; exact lt_of_lt_of_le hqS_pos hσM_ge
    have hwp_le := l2_opNorm_weightedPinv_le_sqrt_opNorm_div hA
      (by rw [Fintype.card_fin]; exact hk) hσM_pos
    rw [Fintype.card_fin] at hwp_le
    have hstep : Real.sqrt ‖A‖ / (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues (k - 1) ≤
        Real.sqrt ‖A‖ * Real.sqrt k / (α * Real.sqrt S_lam) :=
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hqS_pos hσM_ge).trans_eq <| by
        simp only [q]
        field_simp [hα.ne', (Real.sqrt_pos.mpr hk_r).ne', (Real.sqrt_pos.mpr hS_pos).ne']
    exact not_le_of_gt hX (hwp_le.trans hstep)
  have hterm : ∀ i : Fin j,
      (TauCeti.Probability.stdGaussianMatrix n k).real (E_bad i) ≤ Real.exp 1 * α := fun i ↦ by
    have hmp := TauCeti.Probability.measurePreserving_transpose_mul_stdGaussianMatrix (n := k)
      (transpose_eigenvectorBlock_mul_self hA hjk i)
    let S_G : Set (Matrix (Fin k) (Fin k) ℝ) := {G | (toEuclideanLin G).singularValues (k - 1) < q}
    have hSG_ms : MeasurableSet S_G :=
      measurableSet_lt (measurable_singularValues k k (k - 1)) measurable_const
    have hpre : E_bad i =
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦ (eigenvectorBlock hA hjk i)ᵀ * X) ⁻¹' S_G := rfl
    rw [hpre, Measure.real, ← Measure.map_apply hmp.measurable hSG_ms, hmp.map_eq, ← Measure.real]
    exact measureReal_singularValues_pred_lt_stdGaussianMatrix_le hk hα.le
  calc (TauCeti.Probability.stdGaussianMatrix n k).real _
      ≤ ∑ i : Fin j, (TauCeti.Probability.stdGaussianMatrix n k).real (E_bad i) :=
        (measureReal_mono hsub).trans (measureReal_iUnion_fintype_le E_bad)
    _ ≤ ∑ _ : Fin j, (Real.exp 1 * α) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (j : ℝ) * Real.exp 1 * α := by simp [mul_assoc]

end PartitionedSpectrumBounds

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- **Deterministic equality witness for `weightedPinv`**: at `A = diagonal ![4, 1]` and
`X = !![1; 0]`, `weightedPinv A X = !![1; 0]`, `‖weightedPinv A X‖ = 1`, and equality holds in
`l2_opNorm_weightedPinv_le_sqrt_cond_mul_gapRatio` (`1 = √1 * (2 / 2)`). -/
theorem exists_weightedPinv_deterministic_sharpness_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (X : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ 0 < (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues 0 ∧
      ‖weightedPinv A X‖ = 1 ∧
      ‖weightedPinv A X‖ =
        Real.sqrt (l2PinvCondNumber (A.truncatedSVD 1)) * weightedPinvGapRatio A X 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![(4 : ℝ), 1]
  let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hXAX : Xᵀ * A * X = Matrix.of ![![(4 : ℝ)]] := by
    ext i j; fin_cases i; fin_cases j; simp [A, X, Matrix.mul_apply, Fin.sum_univ_two]
  have h4_unit : IsUnit (Matrix.of ![![(4 : ℝ)]]) := by rw [isUnit_iff_isUnit_det]; simp
  have h4_inv : (Matrix.of ![![(4 : ℝ)]])⁻¹ = Matrix.of ![![(1 / 4 : ℝ)]] := by
    refine inv_eq_right_inv ?_; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply]
  have hwp : weightedPinv A X = X := by
    rw [weightedPinv_eq_mul_inv (hXAX ▸ h4_unit), hXAX, h4_inv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, X, Matrix.mul_apply, Fin.sum_univ_two]
  have hXtX : Xᵀ * X = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hX_norm : ‖X‖ = 1 := by
    have hsq : ‖X‖ * ‖X‖ = ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ := by
      simpa only [conjTranspose_eq_transpose_of_trivial, hXtX] using
        (l2_opNorm_conjTranspose_mul_self X).symm
    have h1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
      rw [← diagonal_one, l2_opNorm_diagonal]; simp
    nlinarith [norm_nonneg X]
  have hwp_norm : ‖weightedPinv A X‖ = 1 := by rw [hwp, hX_norm]
  have hS : CFC.sqrt A = diagonal ![(2 : ℝ), 1] := by
    have hd2 : (diagonal ![(2 : ℝ), 1]).PosSemidef :=
      PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
    refine (CFC.sqrt_eq_iff A (diagonal ![(2 : ℝ), 1]) hApd.posSemidef.nonneg hd2.nonneg).mpr ?_
    rw [diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num
  have hMX : Xᵀ * CFC.sqrt A = Matrix.of ![![(2 : ℝ), 0]] := by
    rw [hS]; ext i j; fin_cases i; fin_cases j <;> simp [X, Matrix.mul_apply, Fin.sum_univ_two]
  have hMXt : (Xᵀ * CFC.sqrt A) * (Xᵀ * CFC.sqrt A)ᵀ = Matrix.of ![![(4 : ℝ)]] := by
    rw [hMX]; ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hM_sv : (toEuclideanLin (Xᵀ * CFC.sqrt A)).singularValues 0 = 2 := by
    have h4_norm : ‖Matrix.of ![![(4 : ℝ)]]‖ = 4 := by
      rw [show Matrix.of ![![(4 : ℝ)]] = diagonal ![(4 : ℝ)] by
        ext i j; fin_cases i; fin_cases j; rfl, l2_opNorm_diagonal]
      simp [Pi.norm_def]
    have hsq : ‖Xᵀ * CFC.sqrt A‖ * ‖Xᵀ * CFC.sqrt A‖ = ‖Matrix.of ![![(4 : ℝ)]]‖ := by
      rw [← l2_opNorm_conjTranspose (Xᵀ * CFC.sqrt A), ← l2_opNorm_conjTranspose_mul_self,
        conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial, hMXt]
    rw [h4_norm] at hsq
    rw [← l2_opNorm_eq_singularValues_zero']; nlinarith [norm_nonneg (Xᵀ * CFC.sqrt A)]
  have hA_sv : ∀ i : Fin 2,
      (toEuclideanLin A).singularValues i = (![(4 : ℝ), 1] : Fin 2 → ℝ) i := fun i ↦
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A _
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢) 1 1 (by simp [A]) i
  have hA_sv0 : (toEuclideanLin A).singularValues 0 = 4 := by simpa using hA_sv ⟨0, by decide⟩
  have hcond : l2PinvCondNumber (A.truncatedSVD 1) = 1 := by
    rw [l2PinvCondNumber_truncatedSVD (by decide) (by rw [hA_sv0]; norm_num),
      l2_opNorm_eq_singularValues_zero' A, hA_sv0]; norm_num
  refine ⟨A, X, hApd, by rw [hM_sv]; norm_num, hwp_norm, ?_⟩
  rw [hwp_norm, hcond, weightedPinvGapRatio_def, hA_sv0, hM_sv]
  norm_num [show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num]

/-- **Nontrivial probabilistic weighted-pseudoinverse witness** on `Fin 3 × Fin 2`:
for `A = diagonal ![4, 2, 1]`, `k = 2`, and `α = 1 / 4` (`exp 1 * (1 / 4) < 1`),
`P(‖weightedPinv A X‖₂ > 8) ≤ exp 1 / 4 < 1`. -/
theorem exists_weightedPinv_probabilistic_witness_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ), A.PosDef ∧ Real.exp 1 * (1 / 4 : ℝ) < 1 ∧
      (TauCeti.Probability.stdGaussianMatrix 3 2).real
          {X : Matrix (Fin 3) (Fin 2) ℝ | (8 : ℝ) < ‖weightedPinv A X‖} ≤
        Real.exp 1 * (1 / 4 : ℝ) := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := diagonal ![(4 : ℝ), 2, 1]
  have hApd : A.PosDef := PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hexp : Real.exp 1 * (1 / 4 : ℝ) < 1 := by linarith [Real.exp_one_lt_d9]
  have hA_sv : ∀ i : Fin 3,
      (toEuclideanLin A).singularValues i = (![(4 : ℝ), 2, 1] : Fin 3 → ℝ) i := fun i ↦
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary A _
      (fun j ↦ by fin_cases j <;> norm_num)
      (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp at hab ⊢; norm_num) 1 1 (by simp [A]) i
  have h1 : (toEuclideanLin A).singularValues 1 = 2 := by simpa using hA_sv ⟨1, by decide⟩
  have h0 : (toEuclideanLin A).singularValues 0 = 4 := by simpa using hA_sv ⟨0, by decide⟩
  have hcond : l2PinvCondNumber (A.truncatedSVD 2) = 2 := by
    rw [l2PinvCondNumber_truncatedSVD (by decide) (by rw [h1]; norm_num),
      l2_opNorm_eq_singularValues_zero' A, h0, h1]; norm_num
  have hprob := measureReal_l2_opNorm_weightedPinv_gt_stdGaussianMatrix_le hApd.posSemidef
    (k := 2) (α := 1 / 4) (by norm_num)
  have hthr :
      Real.sqrt (l2PinvCondNumber (A.truncatedSVD 2)) * Real.sqrt (2 : ℕ) / (1 / 4 : ℝ) = 8 := by
    rw [hcond, Nat.cast_ofNat]
    calc Real.sqrt 2 * Real.sqrt 2 / (1 / 4 : ℝ) = (Real.sqrt 2 ^ 2) * 4 := by rw [sq]; ring
      _ = 8 := by norm_num
  refine ⟨A, hApd, hexp, ?_⟩
  rwa [hthr] at hprob

end Witnesses

end Papers.arxiv_2205_13355
