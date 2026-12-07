module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giulia Ferrandi, Igor V. Kravchenko,
   Michiel E. Hochstenbach, M. Rosário Oliveira, "On the trace ratio method and Fisher's
   discriminant analysis for robust multigroup classification", arXiv:2211.08120v2,
   https://arxiv.org/abs/2211.08120. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Multivariate.MahalanobisCalibration
public import Papers.arxiv_2211_08120.BayesDiscriminant
public import Papers.arxiv_2211_08120.FisherDiscriminant
public import Papers.arxiv_2211_08120.ScatterMatrices
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Reduced-Rank Linear Discriminant Analysis and Constrained Gaussian MLE

Full-rank equivalence between classical LDA and projected Euclidean classification onto Fisher's
discriminant directions, reduced-rank mean and covariance estimators with algebraic Mahalanobis
decomposition, global constrained Gaussian maximum-likelihood optimality (Hastie–Tibshirani 1996,
Proposition 1), and non-degenerate counterexamples establishing that replacing the within-class
scatter `W` by the unbiased pooled covariance `S_pooled` strictly fails to maximize the Gaussian
log-likelihood, formalized in `namespace Papers.«arxiv-2211.08120»` under standard Lean axioms.

## Main declarations
- **Full-rank FDA–LDA equivalence**: `inv_eq_add_of_block_orth`,
  `transpose_mulVec_sub_overallMean_eq_zero`, `mahalanobisSq_eq_fda_add_perp_of_block_orth`,
  `isMinOn_ldaScore_iff_projectedEuclideanScore_of_block_orth`,
  `samplePooledCov_genEigenbasis_blocks`, `mahalanobisSq_samplePooledCov_eq_fda_add_perp`,
  `isMinOn_ldaScore_samplePooledCov_iff`.
- **Gaussian log-likelihood & reduced-rank estimators**: `gaussianSampleLogLik`,
  `gaussianSampleLogLik_def`, `gaussianSampleLogLik_eq`, `reducedRankMeanEst`,
  `reducedRankMeanEst_def`, `reducedRankCovEst`, `reducedRankCovEst_def`,
  `reducedRankMeanEst_smul_eq`, `posDef_reducedRankCovEst`, `reducedRankCovEst_mul_right`,
  `inv_reducedRankCovEst_mul`, `mahalanobisSq_reducedRankCovEst_eq`,
  `isMinOn_ldaScore_reducedRankCovEst_iff`.
- **Constrained Gaussian MLE optimality & counterexamples**:
  `exists_subspace_reducedRankMeanEst`, `det_reducedRankCovEst_mle`,
  `gaussianSampleLogLik_le_reducedRank_mle`, `gaussianSampleLogLik_samplePooledCov_lt_mle`,
  `errata_prop_eulowrank_spooled_not_mle`, `errata_prop_eulowrank_spooled_not_mle_strict_rank`.

## Source correspondence
Corresponds to `arXiv:2211.08120v2` (`RobTRatios_v2.tex`), Section 2.2:
- `\label{prop:eulda}`: `mahalanobisSq_eq_fda_add_perp_of_block_orth`,
  `isMinOn_ldaScore_iff_projectedEuclideanScore_of_block_orth`,
  `samplePooledCov_genEigenbasis_blocks`, `mahalanobisSq_samplePooledCov_eq_fda_add_perp`,
  `isMinOn_ldaScore_samplePooledCov_iff`
- `\label{prop:eulowrank}`: `reducedRankMeanEst`, `reducedRankCovEst`,
  `mahalanobisSq_reducedRankCovEst_eq`, `isMinOn_ldaScore_reducedRankCovEst_iff`,
  `exists_subspace_reducedRankMeanEst`, `gaussianSampleLogLik_le_reducedRank_mle`,
  `gaussianSampleLogLik_samplePooledCov_lt_mle`, `errata_prop_eulowrank_spooled_not_mle`,
  `errata_prop_eulowrank_spooled_not_mle_strict_rank`

## Formalization notes
- `RobTRatios_v2.tex` (`\label{prop:eulowrank}`): the stated constrained Gaussian MLE covariance
  estimator uses `S_pooled` instead of the within-class scatter `W = ((N - g) / N) S_pooled`.
  The algebraic Mahalanobis decomposition holds for both `S_pooled` and `W`, whereas the
  constrained Gaussian MLE is attained uniquely at `W` and strictly fails at `S_pooled`
  (`gaussianSampleLogLik_le_reducedRank_mle`, `gaussianSampleLogLik_samplePooledCov_lt_mle`,
  `errata_prop_eulowrank_spooled_not_mle`, `errata_prop_eulowrank_spooled_not_mle_strict_rank`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_08120

open Matrix ProbabilityTheory
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

private lemma posSemidef_vecMulVec_self {m : ℕ} (u : Fin m → ℝ) : (vecMulVec u u).PosSemidef := by
  simpa only [star_trivial] using posSemidef_vecMulVec_self_star u

private lemma mul_vecMulVec_mul_transpose {m n : Type*} [Fintype n] (A : Matrix m n ℝ)
    (u : n → ℝ) : A * vecMulVec u u * Aᵀ = vecMulVec (A *ᵥ u) (A *ᵥ u) := by
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma symm_mul_vecMulVec_mul {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA : Aᵀ = A) (u : Fin m → ℝ) :
    A * vecMulVec u u * A = vecMulVec (A *ᵥ u) (A *ᵥ u) := by
  have h := mul_vecMulVec_mul_transpose A u
  rwa [hA] at h

private lemma trace_mul_vecMulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ) :
    (M * vecMulVec u u).trace = u ⬝ᵥ (M *ᵥ u) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private lemma sum_centered_group_aux {g p : ℕ} {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) {j : Fin g} (hj : 0 < n j) :
    ∑ h : Fin (n j), (x j h - sampleGroupMean x j) = 0 := by
  have hnj : (n j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
  ext i
  simp only [Finset.sum_apply, Pi.sub_apply, sampleGroupMean_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Pi.zero_apply]
  field_simp [hnj]; ring

private lemma sum_weighted_centered_means_aux {g p : ℕ} {n : Fin g → ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hN : 0 < ∑ j : Fin g, n j) :
    ∑ j : Fin g, (n j : ℝ) • (sampleGroupMean x j - sampleOverallMean x) = 0 := by
  have hN_ne : (∑ j : Fin g, (n j : ℝ)) ≠ 0 := by rw [← Nat.cast_sum]; exact_mod_cast hN.ne'
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, sampleOverallMean_def, Pi.zero_apply,
    div_mul_eq_mul_div, ← Finset.sum_div]
  rw [mul_div_cancel₀ _ hN_ne, sub_self]

private lemma sqrt_inv_isSymm_aux {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    ((CFC.sqrt M)⁻¹)ᵀ = (CFC.sqrt M)⁻¹ := by
  rw [transpose_nonsing_inv]
  exact congrArg Inv.inv (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq)

private lemma sqrt_isSymm_aux {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ) :
    (CFC.sqrt M)ᵀ = CFC.sqrt M := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq

private lemma sqrt_det_sq {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef) :
    (CFC.sqrt M).det * (CFC.sqrt M).det = M.det ∧ IsUnit (CFC.sqrt M).det := by
  have hsq : CFC.sqrt M * CFC.sqrt M = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  have hdet : (CFC.sqrt M).det * (CFC.sqrt M).det = M.det := by rw [← det_mul, hsq]
  have hu := (isUnit_iff_isUnit_det _).mp
    (IsStrictlyPositive.isUnit_cfcSqrt M hM.isStrictlyPositive)
  exact ⟨hdet, hu⟩

private lemma fromCols_transpose_mul_mul_eq_one {p a b : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.IsSymm) {A : Matrix (Fin p) (Fin a) ℝ} {B : Matrix (Fin p) (Fin b) ℝ}
    (hA : Aᵀ * S * A = 1) (hB : Bᵀ * S * B = 1) (hBA : Bᵀ * S * A = 0) :
    (Matrix.fromCols A B)ᵀ * S * Matrix.fromCols A B = 1 := by
  have hAB : Aᵀ * S * B = 0 := by
    have h := congrArg Matrix.transpose hBA
    simpa only [transpose_mul, transpose_transpose, transpose_zero, hS.eq, Matrix.mul_assoc] using h
  ext (i | i) (j | j)
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hA i j
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hAB i j
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hBA i j
  · simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun₂ hB i j

private lemma sum_n_pos {g : ℕ} {n : Fin g → ℕ} (hg : 0 < g) (hn : ∀ j, 0 < n j) :
    0 < ∑ j : Fin g, n j :=
  lt_of_lt_of_le (hn (⟨0, hg⟩ : Fin g))
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hg⟩ : Fin g)))

private lemma samplePooledCov_scale_pos {g : ℕ} {n : Fin g → ℕ}
    (hg : 0 < g) (hn : ∀ j, 2 ≤ n j) :
    0 < (((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ)) / ((∑ j : Fin g, n j : ℕ) : ℝ) := by
  have hsum : 2 * g ≤ ∑ j : Fin g, n j := by
    calc 2 * g = ∑ _j : Fin g, 2 := by simp [mul_comm]
      _ ≤ ∑ j : Fin g, n j := Finset.sum_le_sum fun j _ ↦ hn j
  have hsum_r : (2 * g : ℝ) ≤ ((∑ j : Fin g, n j : ℕ) : ℝ) := by exact_mod_cast hsum
  have hg_r : (0 : ℝ) < g := by exact_mod_cast hg
  exact div_pos (by linarith) (by linarith)

/-! ### 1. Full-Rank FDA–LDA Equivalence (Proposition 2) -/

section FullRankEquivalence

variable {g p r : ℕ} {n : Fin g → ℕ}

/-- If `V_FDA ∈ ℝ^{p × r}` and `V_perp ∈ ℝ^{p × (p - r)}` (`r ≤ p`) form an `S`-orthonormal
block basis for a symmetric matrix `S`, then `S⁻¹ = V_FDA V_FDAᵀ + V_perp V_perpᵀ`. -/
theorem inv_eq_add_of_block_orth (hr : r ≤ p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    {V_FDA : Matrix (Fin p) (Fin r) ℝ} {V_perp : Matrix (Fin p) (Fin (p - r)) ℝ}
    (hV_FDA : V_FDAᵀ * S * V_FDA = 1) (hV_perp : V_perpᵀ * S * V_perp = 1)
    (hV_orth : V_perpᵀ * S * V_FDA = 0) :
    S⁻¹ = V_FDA * V_FDAᵀ + V_perp * V_perpᵀ := by
  let e : Fin r ⊕ Fin (p - r) ≃ Fin p := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  let Q : Matrix (Fin p) (Fin r ⊕ Fin (p - r)) ℝ := Matrix.fromCols V_FDA V_perp
  let V : Matrix (Fin p) (Fin p) ℝ := Q.submatrix id e.symm
  have hQtSQ : Qᵀ * S * Q = 1 :=
    fromCols_transpose_mul_mul_eq_one hS hV_FDA hV_perp hV_orth
  have hVtSV : Vᵀ * S * V = 1 := by
    ext a b
    have h1 : (Vᵀ * S * V) a b = (Qᵀ * S * Q) (e.symm a) (e.symm b) := by
      simp [V, Matrix.mul_apply]
    rw [h1, hQtSQ]; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have hV_det : IsUnit V.det := by
    have hdet := congrArg Matrix.det hVtSV
    rw [det_mul, det_mul, det_transpose, det_one] at hdet
    exact IsUnit.of_mul_eq_one (S.det * V.det) (by linear_combination hdet)
  have hS_inv : S⁻¹ = V * Vᵀ := by
    refine inv_eq_left_inv ?_
    calc (V * Vᵀ) * S
        = (V * (Vᵀ * S * V)) * V⁻¹ := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv V hV_det, Matrix.mul_one]
      _ = 1 := by rw [hVtSV, Matrix.mul_one, mul_nonsing_inv V hV_det]
  rw [hS_inv]
  ext a b
  have hsum : ∑ c : Fin p, Q a (e.symm c) * Q b (e.symm c) =
      ∑ c : Fin r ⊕ Fin (p - r), Q a c * Q b c :=
    Equiv.sum_comp e.symm (fun c ↦ Q a c * Q b c)
  simp only [Matrix.mul_apply, Matrix.add_apply, transpose_apply, V, submatrix_apply, id_eq]
  rw [hsum, Fintype.sum_sum_type]; simp [Q]

/-- If `B * V_perp = 0` for the classical between-class scatter matrix `B` and every group is
nonempty, then `V_perpᵀ (x̄_i - x̄) = 0` for all `i : Fin g`. -/
theorem transpose_mulVec_sub_overallMean_eq_zero {m : ℕ}
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 0 < n j)
    {V_perp : Matrix (Fin p) (Fin m) ℝ} (hB_perp : classicalBetweenScatter x * V_perp = 0)
    (i : Fin g) :
    V_perpᵀ *ᵥ (sampleGroupMean x i - sampleOverallMean x) = 0 := by
  have hN_pos : 0 < ∑ j : Fin g, (n j : ℝ) := by
    rw [← Nat.cast_sum]; exact_mod_cast sum_n_pos hg hn
  have htr0 : (V_perpᵀ * classicalBetweenScatter x * V_perp).trace = 0 := by
    rw [Matrix.mul_assoc, hB_perp, Matrix.mul_zero, trace_zero]
  have htr_vec (u : Fin p → ℝ) :
      (V_perpᵀ * vecMulVec u u * V_perp).trace = ∑ l : Fin m, (V_perpᵀ *ᵥ u) l ^ 2 := by
    have h1 : V_perpᵀ * vecMulVec u u * V_perp = vecMulVec (V_perpᵀ *ᵥ u) (V_perpᵀ *ᵥ u) := by
      simpa only [transpose_transpose] using mul_vecMulVec_mul_transpose V_perpᵀ u
    rw [h1, trace_vecMulVec, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ (sq _).symm
  have htr_expand : (V_perpᵀ * classicalBetweenScatter x * V_perp).trace =
      (∑ j : Fin g, (n j : ℝ))⁻¹ * ∑ j : Fin g, (n j : ℝ) *
        ∑ l : Fin m, (V_perpᵀ *ᵥ (sampleGroupMean x j - sampleOverallMean x)) l ^ 2 := by
    rw [classicalBetweenScatter_def, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
      Matrix.mul_sum, Matrix.sum_mul, trace_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, htr_vec]
  rw [htr_expand] at htr0
  have hsum0 : ∑ j : Fin g, (n j : ℝ) *
      ∑ l : Fin m, (V_perpᵀ *ᵥ (sampleGroupMean x j - sampleOverallMean x)) l ^ 2 = 0 :=
    (mul_eq_zero.mp htr0).resolve_left (inv_ne_zero hN_pos.ne')
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
  have hsq0 : ∑ l : Fin m, (V_perpᵀ *ᵥ (sampleGroupMean x i - sampleOverallMean x)) l ^ 2 = 0 :=
    (mul_eq_zero.mp hterm0).resolve_left (by exact_mod_cast (hn i).ne')
  ext l
  exact sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsq0 l (Finset.mem_univ l))

/-- **General Mahalanobis decomposition onto `V_FDA` and `V_perp`**: for any `S`-orthonormal block
basis `[V_FDA  V_perp]` with `B * V_perp = 0`, the squared Mahalanobis distance splits as
`‖V_FDAᵀ (z - x̄_i)‖₂² + ‖V_perpᵀ (z - x̄)‖₂²`, where the second term is independent of `i`. -/
theorem mahalanobisSq_eq_fda_add_perp_of_block_orth (hr : r ≤ p)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 0 < n j)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    {V_FDA : Matrix (Fin p) (Fin r) ℝ} {V_perp : Matrix (Fin p) (Fin (p - r)) ℝ}
    (hV_FDA : V_FDAᵀ * S * V_FDA = 1) (hV_perp : V_perpᵀ * S * V_perp = 1)
    (hV_orth : V_perpᵀ * S * V_FDA = 0) (hB_perp : classicalBetweenScatter x * V_perp = 0)
    (z : Fin p → ℝ) (i : Fin g) :
    ProbabilityTheory.mahalanobisSq (WithLp.toLp 2 (sampleGroupMean x i)) S (WithLp.toLp 2 z) =
      (V_FDAᵀ *ᵥ (z - sampleGroupMean x i)) ⬝ᵥ (V_FDAᵀ *ᵥ (z - sampleGroupMean x i)) +
        (V_perpᵀ *ᵥ (z - sampleOverallMean x)) ⬝ᵥ (V_perpᵀ *ᵥ (z - sampleOverallMean x)) := by
  have hinv := inv_eq_add_of_block_orth hr hS hV_FDA hV_perp hV_orth
  have hperp0 := transpose_mulVec_sub_overallMean_eq_zero x hg hn hB_perp i
  have hquad {m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) (u : Fin p → ℝ) :
      u ⬝ᵥ ((A * Aᵀ) *ᵥ u) = (Aᵀ *ᵥ u) ⬝ᵥ (Aᵀ *ᵥ u) := by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  have hshift : V_perpᵀ *ᵥ (z - sampleGroupMean x i) = V_perpᵀ *ᵥ (z - sampleOverallMean x) := by
    have hsub : z - sampleGroupMean x i =
        (z - sampleOverallMean x) - (sampleGroupMean x i - sampleOverallMean x) := by abel
    rw [hsub, mulVec_sub, hperp0, sub_zero]
  rw [mahalanobisSq_toLp, hinv, add_mulVec, dotProduct_add, hquad V_FDA, hquad V_perp, hshift]

/-- **General `argmin` equivalence (Proposition 2)**: for any `S`-orthonormal block basis
`[V_FDA  V_perp]` with `B * V_perp = 0` and any prior weights `w`, minimizing `ldaScore` is
equivalent to minimizing `projectedEuclideanScore` onto `V_FDA`. -/
theorem isMinOn_ldaScore_iff_projectedEuclideanScore_of_block_orth (hr : r ≤ p)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 0 < n j)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    {V_FDA : Matrix (Fin p) (Fin r) ℝ} {V_perp : Matrix (Fin p) (Fin (p - r)) ℝ}
    (hV_FDA : V_FDAᵀ * S * V_FDA = 1) (hV_perp : V_perpᵀ * S * V_perp = 1)
    (hV_orth : V_perpᵀ * S * V_FDA = 0) (hB_perp : classicalBetweenScatter x * V_perp = 0)
    (w : Fin g → ℝ) (z : Fin p → ℝ) (j : Fin g) :
    IsMinOn (ldaScore w (fun i ↦ WithLp.toLp 2 (sampleGroupMean x i)) S (WithLp.toLp 2 z))
        Set.univ j ↔
      IsMinOn (projectedEuclideanScore w V_FDA (sampleGroupMean x) z) Set.univ j := by
  have hdiff (i : Fin g) :
      ldaScore w (fun l ↦ WithLp.toLp 2 (sampleGroupMean x l)) S (WithLp.toLp 2 z) i =
        projectedEuclideanScore w V_FDA (sampleGroupMean x) z i +
          (V_perpᵀ *ᵥ (z - sampleOverallMean x)) ⬝ᵥ (V_perpᵀ *ᵥ (z - sampleOverallMean x)) := by
    rw [ldaScore_def, projectedEuclideanScore_eq_dotProduct,
      mahalanobisSq_eq_fda_add_perp_of_block_orth hr x hg hn hS hV_FDA hV_perp hV_orth hB_perp z i]
    ring
  simp only [isMinOn_univ_iff, hdiff, add_le_add_iff_right]

/-- Block `S_pooled`-orthonormality, inverse decomposition, and nullity `B * V_perp = 0` for the
canonical generalized eigenbasis split `[V_FDA  V_perp]` at `r = rank B`. -/
theorem samplePooledCov_genEigenbasis_blocks (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hg : 0 < g) (hn : ∀ j, 2 ≤ n j) (hW : (classicalWithinScatter x).PosDef) :
    let B := classicalBetweenScatter x
    let S := samplePooledCov x
    let r := B.rank
    let c := (((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ)) / ((∑ j : Fin g, n j : ℕ) : ℝ)
    let V_full := Real.sqrt c • genEigenvectorMat (isSymm_classicalBetweenScatter x) hW
    let hr : r ≤ p := B.rank_le_height
    let V_FDA := V_full.submatrix id (Fin.castLE hr)
    let V_perp := V_full.submatrix id (fun j : Fin (p - r) ↦ ⟨r + j.1, by omega⟩)
    V_FDAᵀ * S * V_FDA = 1 ∧ V_perpᵀ * S * V_perp = 1 ∧ V_perpᵀ * S * V_FDA = 0 ∧
      S⁻¹ = V_FDA * V_FDAᵀ + V_perp * V_perpᵀ ∧ B * V_perp = 0 ∧
      ∀ i : Fin g, V_perpᵀ *ᵥ (sampleGroupMean x i - sampleOverallMean x) = 0 := by
  intro B S r c V_full hr V_FDA V_perp
  have hc : 0 < c := samplePooledCov_scale_pos hg hn
  have hWS : classicalWithinScatter x = c • S :=
    classicalWithinScatter_eq_smul_samplePooledCov x hg hn
  obtain ⟨hFull, heig⟩ := isPencilEigenbasis_scaled_genEigenvectorMat
    (isSymm_classicalBetweenScatter x) hW hc hWS
  have hS_symm : S.IsSymm := by
    have hS_eq : S = c⁻¹ • classicalWithinScatter x := by
      rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hS_eq]; exact (isSymm_classicalWithinScatter x).smul c⁻¹
  have hsub_entry {m₁ m₂ : ℕ} (f₁ : Fin m₁ → Fin p) (f₂ : Fin m₂ → Fin p)
      (a : Fin m₁) (b : Fin m₂) :
      ((V_full.submatrix id f₁)ᵀ * S * (V_full.submatrix id f₂)) a b =
        (V_fullᵀ * S * V_full) (f₁ a) (f₂ b) := by simp [Matrix.mul_apply]
  have h1 : V_FDAᵀ * S * V_FDA = 1 := by
    ext a b; rw [hsub_entry, hFull]; simp [Matrix.one_apply, (Fin.castLE_injective hr).eq_iff]
  have h2 : V_perpᵀ * S * V_perp = 1 := by
    ext a b; rw [hsub_entry, hFull]; simp [Matrix.one_apply, Fin.ext_iff]
  have h3 : V_perpᵀ * S * V_FDA = 0 := by
    ext a b; rw [hsub_entry, hFull, Matrix.one_apply, Matrix.zero_apply]
    have hne : (⟨r + a.1, by omega⟩ : Fin p) ≠ Fin.castLE hr b := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [hne]
  have h4 : S⁻¹ = V_FDA * V_FDAᵀ + V_perp * V_perpᵀ :=
    inv_eq_add_of_block_orth hr hS_symm h1 h2 h3
  have h5 : B * V_perp = 0 := by
    ext a b
    have hcol := (heig ⟨r + b.1, by omega⟩).mulVec_eq
    have hlam0 : genEigenvalues (isSymm_classicalBetweenScatter x) hW ⟨r + b.1, by omega⟩ = 0 :=
      (genEigenvalues_eq_zero_iff_rank_le (posSemidef_classicalBetweenScatter x) hW _).mpr
        (by dsimp only [r, B]; omega)
    rw [hlam0, zero_smul] at hcol
    have ha := congrFun hcol a
    simp only [mulVec, dotProduct, Pi.zero_apply] at ha
    simpa only [B, V_full, V_perp, Matrix.mul_apply, submatrix_apply, id_eq, Matrix.zero_apply]
      using ha
  exact ⟨h1, h2, h3, h4, h5,
    transpose_mulVec_sub_overallMean_eq_zero x hg (fun j ↦ by have := hn j; omega) h5⟩

/-- **Exact Mahalanobis decomposition for `samplePooledCov`**: with the canonical `S_pooled`-scaled
generalized eigenbasis split `[V_FDA  V_perp]` at `r = rank B`,
`‖z - x̄_i‖_{S_pooled⁻¹}² = ‖V_FDAᵀ (z - x̄_i)‖₂² + ‖V_perpᵀ (z - x̄)‖₂²`. -/
theorem mahalanobisSq_samplePooledCov_eq_fda_add_perp
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 2 ≤ n j)
    (hW : (classicalWithinScatter x).PosDef) (z : Fin p → ℝ) (i : Fin g) :
    let B := classicalBetweenScatter x
    let S := samplePooledCov x
    let r := B.rank
    let c := (((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ)) / ((∑ j : Fin g, n j : ℕ) : ℝ)
    let V_full := Real.sqrt c • genEigenvectorMat (isSymm_classicalBetweenScatter x) hW
    let hr : r ≤ p := B.rank_le_height
    let V_FDA := V_full.submatrix id (Fin.castLE hr)
    let V_perp := V_full.submatrix id (fun j : Fin (p - r) ↦ ⟨r + j.1, by omega⟩)
    ProbabilityTheory.mahalanobisSq (WithLp.toLp 2 (sampleGroupMean x i)) S (WithLp.toLp 2 z) =
      (V_FDAᵀ *ᵥ (z - sampleGroupMean x i)) ⬝ᵥ (V_FDAᵀ *ᵥ (z - sampleGroupMean x i)) +
        (V_perpᵀ *ᵥ (z - sampleOverallMean x)) ⬝ᵥ (V_perpᵀ *ᵥ (z - sampleOverallMean x)) := by
  intro B S r c V_full hr V_FDA V_perp
  obtain ⟨h1, h2, h3, -, h5, -⟩ := samplePooledCov_genEigenbasis_blocks x hg hn hW
  have hc : 0 < c := samplePooledCov_scale_pos hg hn
  have hS_symm : S.IsSymm := by
    have hWS := classicalWithinScatter_eq_smul_samplePooledCov x hg hn
    have hS_eq : S = c⁻¹ • classicalWithinScatter x := by
      rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hS_eq]; exact (isSymm_classicalWithinScatter x).smul c⁻¹
  exact mahalanobisSq_eq_fda_add_perp_of_block_orth hr x hg
    (fun j ↦ by have := hn j; omega) hS_symm h1 h2 h3 h5 z i

/-- **Canonical Proposition 2 (`argmin` equivalence for `samplePooledCov`)**: with the first
`r = rank B` columns `V_FDA` of the `S_pooled`-scaled generalized eigenbasis, minimizing classical
sample LDA score is equivalent to minimizing `projectedEuclideanScore` onto `V_FDA`. -/
theorem isMinOn_ldaScore_samplePooledCov_iff (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hg : 0 < g) (hn : ∀ j, 2 ≤ n j) (hW : (classicalWithinScatter x).PosDef)
    (z : Fin p → ℝ) (j : Fin g) :
    let B := classicalBetweenScatter x
    let S := samplePooledCov x
    let c := (((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ)) / ((∑ j : Fin g, n j : ℕ) : ℝ)
    let V_full := Real.sqrt c • genEigenvectorMat (isSymm_classicalBetweenScatter x) hW
    let V_FDA := V_full.submatrix id (Fin.castLE B.rank_le_height)
    let w : Fin g → ℝ := fun i ↦ (n i : ℝ) / ∑ l : Fin g, (n l : ℝ)
    IsMinOn (ldaScore w (fun i ↦ WithLp.toLp 2 (sampleGroupMean x i)) S (WithLp.toLp 2 z))
        Set.univ j ↔
      IsMinOn (projectedEuclideanScore w V_FDA (sampleGroupMean x) z) Set.univ j := by
  intro B S c V_full V_FDA w
  obtain ⟨h1, h2, h3, -, h5, -⟩ := samplePooledCov_genEigenbasis_blocks x hg hn hW
  have hc : 0 < c := samplePooledCov_scale_pos hg hn
  have hS_symm : S.IsSymm := by
    have hWS := classicalWithinScatter_eq_smul_samplePooledCov x hg hn
    have hS_eq : S = c⁻¹ • classicalWithinScatter x := by
      rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [hS_eq]; exact (isSymm_classicalWithinScatter x).smul c⁻¹
  exact isMinOn_ldaScore_iff_projectedEuclideanScore_of_block_orth B.rank_le_height x hg
    (fun l ↦ by have := hn l; omega) hS_symm h1 h2 h3 h5 w z j

end FullRankEquivalence

/-! ### 2. Gaussian Sample Log-Likelihood and Reduced-Rank Estimators -/

section ReducedRankEstimators

variable {g p k : ℕ} {n : Fin g → ℕ}

/-- Exact multivariate normal sample log-likelihood
`∑ j, ∑ h, log f(x_{jh}; μ_j, S)` for a multigroup sample `x`, group means `μ`, and common
covariance matrix `S`. -/
def gaussianSampleLogLik (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (μ : Fin g → Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  ∑ j : Fin g, ∑ h : Fin (n j),
    Real.log (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (μ j)) S
      (WithLp.toLp 2 (x j h)))

/-- Definitional unfolding of `gaussianSampleLogLik`. -/
theorem gaussianSampleLogLik_def (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (μ : Fin g → Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) :
    gaussianSampleLogLik x μ S = ∑ j : Fin g, ∑ h : Fin (n j),
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (μ j)) S
        (WithLp.toLp 2 (x j h))) := by
  rfl

/-- Exact trace expansion of `gaussianSampleLogLik` for positive-definite `S`:
`ℓ(μ, S) = -(N p / 2) log(2π) - (N / 2) (log det S + tr(S⁻¹ M(μ)))`, where
`M(μ) = W + N⁻¹ ∑ j, n_j (x̄_j - μ_j)(x̄_j - μ_j)ᵀ`. -/
theorem gaussianSampleLogLik_eq (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hg : 0 < g) (hn : ∀ j, 0 < n j) (μ : Fin g → Fin p → ℝ)
    {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef) :
    let N : ℝ := ((∑ j : Fin g, n j : ℕ) : ℝ)
    let M : Matrix (Fin p) (Fin p) ℝ := classicalWithinScatter x +
      N⁻¹ • ∑ j : Fin g, (n j : ℝ) • vecMulVec (sampleGroupMean x j - μ j)
        (sampleGroupMean x j - μ j)
    gaussianSampleLogLik x μ S =
      -(N * (p : ℝ) / 2) * Real.log (2 * Real.pi) -
        (N / 2) * (Real.log S.det + (S⁻¹ * M).trace) := by
  intro N M
  have hN_pos : 0 < N := Nat.cast_pos.mpr (sum_n_pos hg hn)
  have hlog_pt (j : Fin g) (h : Fin (n j)) :
      Real.log (TauCeti.Probability.multivariateGaussianPDFReal (WithLp.toLp 2 (μ j)) S
          (WithLp.toLp 2 (x j h))) =
        -((p : ℝ) / 2) * Real.log (2 * Real.pi) - (1 / 2) * Real.log S.det -
          (1 / 2) * ((x j h - μ j) ⬝ᵥ (S⁻¹ *ᵥ (x j h - μ j))) := by
    have h1 := log_mul_multivariateGaussianPDFReal (fun _ : Fin 1 ↦ (1 : ℝ))
      (fun _ ↦ WithLp.toLp 2 (μ j)) (fun _ ↦ S) (i := 0) zero_lt_one hS (WithLp.toLp 2 (x j h))
    simp only [one_mul, qdaScore_def, Real.log_one, mul_zero, sub_zero, mahalanobisSq_toLp] at h1
    linarith
  have hscatter : ∑ j : Fin g, ∑ h : Fin (n j), vecMulVec (x j h - μ j) (x j h - μ j) =
      N • M := by
    dsimp only [M]
    rw [classicalWithinScatter_def, ← Nat.cast_sum, ← smul_add, smul_smul,
      mul_inv_cancel₀ hN_pos.ne', one_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext a b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.sub_apply,
      smul_eq_mul]
    have hzero (c : Fin p) : ∑ h : Fin (n j), (x j h c - sampleGroupMean x j c) = 0 := by
      simpa only [Finset.sum_apply, Pi.sub_apply, Pi.zero_apply] using
        congrFun (sum_centered_group_aux x (hn j)) c
    have hexpand (h : Fin (n j)) :
        (x j h a - μ j a) * (x j h b - μ j b) =
          (x j h a - sampleGroupMean x j a) * (x j h b - sampleGroupMean x j b) +
          (sampleGroupMean x j a - μ j a) * (sampleGroupMean x j b - μ j b) +
          (x j h a - sampleGroupMean x j a) * (sampleGroupMean x j b - μ j b) +
          (sampleGroupMean x j a - μ j a) * (x j h b - sampleGroupMean x j b) := by ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, hzero, zero_mul, mul_zero, add_zero]
  have hquad_sum : ∑ j : Fin g, ∑ h : Fin (n j), (x j h - μ j) ⬝ᵥ (S⁻¹ *ᵥ (x j h - μ j)) =
      N * (S⁻¹ * M).trace := by
    calc ∑ j : Fin g, ∑ h : Fin (n j), (x j h - μ j) ⬝ᵥ (S⁻¹ *ᵥ (x j h - μ j))
        = ∑ j : Fin g, ∑ h : Fin (n j), (S⁻¹ * vecMulVec (x j h - μ j) (x j h - μ j)).trace := by
          simp_rw [trace_mul_vecMulVec]
      _ = (S⁻¹ * ∑ j : Fin g, ∑ h : Fin (n j), vecMulVec (x j h - μ j) (x j h - μ j)).trace := by
          simp only [Matrix.mul_sum, trace_sum]
      _ = N * (S⁻¹ * M).trace := by rw [hscatter, Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [gaussianSampleLogLik_def]
  simp_rw [hlog_pt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, ← Nat.cast_sum, hquad_sum]
  ring

/-- Reduced-rank group mean estimator
`μ̂_i = (S V Vᵀ) x̄_i + (I - S V Vᵀ) x̄` associated with a matrix `S` and projection `V`. -/
def reducedRankMeanEst (S : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin k) ℝ)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (i : Fin g) : Fin p → ℝ :=
  (S * V * Vᵀ) *ᵥ sampleGroupMean x i + (1 - S * V * Vᵀ) *ᵥ sampleOverallMean x

/-- Definitional unfolding of `reducedRankMeanEst`. -/
theorem reducedRankMeanEst_def (S : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin k) ℝ)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (i : Fin g) :
    reducedRankMeanEst S V x i =
      (S * V * Vᵀ) *ᵥ sampleGroupMean x i + (1 - S * V * Vᵀ) *ᵥ sampleOverallMean x := by
  rfl

/-- Reduced-rank common covariance estimator
`S_hat = S + (I - S V Vᵀ) B (I - S V Vᵀ)ᵀ` associated with `S`, `B`, and `V`. -/
def reducedRankCovEst (S B : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin k) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  S + (1 - S * V * Vᵀ) * B * (1 - S * V * Vᵀ)ᵀ

/-- Definitional unfolding of `reducedRankCovEst`. -/
theorem reducedRankCovEst_def (S B : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin k) ℝ) :
    reducedRankCovEst S B V = S + (1 - S * V * Vᵀ) * B * (1 - S * V * Vᵀ)ᵀ := by
  rfl

/-- **Scale invariance of the oblique projector and centroid estimator**: if `W = c • S` (`c > 0`)
and `V_S = √c • V_W`, then `S V_S V_Sᵀ = W V_W V_Wᵀ` and
`reducedRankMeanEst S V_S x i = reducedRankMeanEst W V_W x i`. -/
theorem reducedRankMeanEst_smul_eq {W S : Matrix (Fin p) (Fin p) ℝ} {c : ℝ} (hc : 0 < c)
    (hWS : W = c • S) (V_W : Matrix (Fin p) (Fin k) ℝ)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    S * (Real.sqrt c • V_W) * (Real.sqrt c • V_W)ᵀ = W * V_W * V_Wᵀ ∧
      ∀ i : Fin g, reducedRankMeanEst S (Real.sqrt c • V_W) x i =
        reducedRankMeanEst W V_W x i := by
  have hS : S = c⁻¹ • W := by rw [hWS, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  have hproj : S * (Real.sqrt c • V_W) * (Real.sqrt c • V_W)ᵀ = W * V_W * V_Wᵀ := by
    simp only [hS, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    rw [← mul_assoc, Real.mul_self_sqrt hc.le, mul_inv_cancel₀ hc.ne', one_smul]
  exact ⟨hproj, fun i ↦ by rw [reducedRankMeanEst_def, reducedRankMeanEst_def, hproj]⟩

/-- For any positive-definite `S` and positive-semidefinite `B`, `reducedRankCovEst S B V` is
positive definite. -/
theorem posDef_reducedRankCovEst {S B : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hB : B.PosSemidef) (V : Matrix (Fin p) (Fin k) ℝ) :
    (reducedRankCovEst S B V).PosDef := by
  rw [reducedRankCovEst_def]
  exact hS.add_posSemidef (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hB.mul_mul_conjTranspose_same (1 - S * V * Vᵀ))

/-- For symmetric `S` and `Vᵀ S V = I_k`, `reducedRankCovEst S B V * V = S * V`. -/
theorem reducedRankCovEst_mul_right {S B : Matrix (Fin p) (Fin p) ℝ} (hS : S.IsSymm)
    {V : Matrix (Fin p) (Fin k) ℝ} (hV : Vᵀ * S * V = 1) :
    reducedRankCovEst S B V * V = S * V := by
  have hQtV : (1 - S * V * Vᵀ)ᵀ * V = 0 := by
    rw [transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose, hS.eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc V (Vᵀ * S) V, hV, Matrix.mul_one, sub_self]
  rw [reducedRankCovEst_def, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, hQtV,
    Matrix.mul_zero, Matrix.mul_zero, add_zero]

/-- For `S.PosDef`, `B.PosSemidef`, and `Vᵀ S V = I_k`,
`(reducedRankCovEst S B V)⁻¹ * (S * V) = V`. -/
theorem inv_reducedRankCovEst_mul {S B : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hB : B.PosSemidef) {V : Matrix (Fin p) (Fin k) ℝ} (hV : Vᵀ * S * V = 1) :
    (reducedRankCovEst S B V)⁻¹ * (S * V) = V := by
  have hdet : IsUnit (reducedRankCovEst S B V).det :=
    isUnit_iff_ne_zero.mpr (posDef_reducedRankCovEst hS hB V).det_pos.ne'
  rw [← reducedRankCovEst_mul_right hS.isHermitian.isSymm hV, ← Matrix.mul_assoc,
    nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- **Algebraic Mahalanobis decomposition for reduced-rank LDA** (holds for any `S.PosDef`,
`B.PosSemidef`, and `Vᵀ S V = I_k`, hence for both `S = W` and `S = S_pooled`):
`‖z - μ̂_i‖_{S_hat⁻¹}² = ‖Vᵀ (z - x̄_i)‖₂² + (z - x̄)ᵀ (S_hat⁻¹ - V Vᵀ) (z - x̄)`. -/
theorem mahalanobisSq_reducedRankCovEst_eq {S B : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hB : B.PosSemidef) {V : Matrix (Fin p) (Fin k) ℝ} (hV : Vᵀ * S * V = 1)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (z : Fin p → ℝ) (i : Fin g) :
    let Shat := reducedRankCovEst S B V
    ProbabilityTheory.mahalanobisSq (WithLp.toLp 2 (reducedRankMeanEst S V x i)) Shat
        (WithLp.toLp 2 z) =
      (Vᵀ *ᵥ (z - sampleGroupMean x i)) ⬝ᵥ (Vᵀ *ᵥ (z - sampleGroupMean x i)) +
        (z - sampleOverallMean x) ⬝ᵥ ((Shat⁻¹ - V * Vᵀ) *ᵥ (z - sampleOverallMean x)) := by
  intro Shat
  let u : Fin p → ℝ := z - sampleOverallMean x
  let d : Fin p → ℝ := sampleGroupMean x i - sampleOverallMean x
  have hsymm_dot {M : Matrix (Fin p) (Fin p) ℝ} (hM : Mᵀ = M) (a b : Fin p → ℝ) :
      a ⬝ᵥ (M *ᵥ b) = b ⬝ᵥ (M *ᵥ a) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hM, dotProduct_comm]
  have hS_inv_symm : Shat⁻¹ᵀ = Shat⁻¹ :=
    (posDef_reducedRankCovEst hS hB V).inv.isHermitian.isSymm.eq
  have hS_inv_SV : Shat⁻¹ * (S * V) = V := inv_reducedRankCovEst_mul hS hB hV
  have hdiff : z - reducedRankMeanEst S V x i = u - (S * V * Vᵀ) *ᵥ d := by
    rw [reducedRankMeanEst_def, sub_mulVec, one_mulVec]
    dsimp only [u, d]; rw [mulVec_sub]; abel
  have hS_inv_Pd : Shat⁻¹ *ᵥ ((S * V * Vᵀ) *ᵥ d) = (V * Vᵀ) *ᵥ d := by
    rw [mulVec_mulVec, ← Matrix.mul_assoc Shat⁻¹ (S * V) Vᵀ, hS_inv_SV]
  have hcross : ((S * V * Vᵀ) *ᵥ d) ⬝ᵥ (Shat⁻¹ *ᵥ u) = u ⬝ᵥ ((V * Vᵀ) *ᵥ d) := by
    rw [hsymm_dot hS_inv_symm, hS_inv_Pd]
  have hthird : ((S * V * Vᵀ) *ᵥ d) ⬝ᵥ ((V * Vᵀ) *ᵥ d) = d ⬝ᵥ ((V * Vᵀ) *ᵥ d) := by
    have hM : (S * V * Vᵀ)ᵀ * (V * Vᵀ) = V * Vᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, hS.isHermitian.isSymm.eq]
      calc V * (Vᵀ * S) * (V * Vᵀ)
          = V * (Vᵀ * S * V) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * Vᵀ := by rw [hV, Matrix.mul_one]
    calc ((S * V * Vᵀ) *ᵥ d) ⬝ᵥ ((V * Vᵀ) *ᵥ d)
        = ((V * Vᵀ) *ᵥ d) ⬝ᵥ ((S * V * Vᵀ) *ᵥ d) := dotProduct_comm _ _
      _ = ((S * V * Vᵀ)ᵀ *ᵥ ((V * Vᵀ) *ᵥ d)) ⬝ᵥ d := by
            rw [dotProduct_mulVec, ← mulVec_transpose]
      _ = d ⬝ᵥ ((V * Vᵀ) *ᵥ d) := by rw [mulVec_mulVec, hM, dotProduct_comm]
  have hVV_symm : (V * Vᵀ)ᵀ = V * Vᵀ := by rw [transpose_mul, transpose_transpose]
  have hud : u - d = z - sampleGroupMean x i := by dsimp only [u, d]; abel
  have hVV_quad : (Vᵀ *ᵥ (z - sampleGroupMean x i)) ⬝ᵥ (Vᵀ *ᵥ (z - sampleGroupMean x i)) =
      (u - d) ⬝ᵥ ((V * Vᵀ) *ᵥ (u - d)) := by
    rw [← hud, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, transpose_transpose,
      dotProduct_comm]
  have hdu : d ⬝ᵥ ((V * Vᵀ) *ᵥ u) = u ⬝ᵥ ((V * Vᵀ) *ᵥ d) := hsymm_dot hVV_symm d u
  have hLHS : (u - (S * V * Vᵀ) *ᵥ d) ⬝ᵥ (Shat⁻¹ *ᵥ (u - (S * V * Vᵀ) *ᵥ d)) =
      u ⬝ᵥ (Shat⁻¹ *ᵥ u) - 2 * (u ⬝ᵥ ((V * Vᵀ) *ᵥ d)) + d ⬝ᵥ ((V * Vᵀ) *ᵥ d) := by
    rw [mulVec_sub (A := Shat⁻¹), hS_inv_Pd, sub_dotProduct u, dotProduct_sub u,
      dotProduct_sub ((S * V * Vᵀ) *ᵥ d), hcross, hthird]
    ring
  have hRHS1 : (u - d) ⬝ᵥ ((V * Vᵀ) *ᵥ (u - d)) =
      u ⬝ᵥ ((V * Vᵀ) *ᵥ u) - 2 * (u ⬝ᵥ ((V * Vᵀ) *ᵥ d)) + d ⬝ᵥ ((V * Vᵀ) *ᵥ d) := by
    rw [mulVec_sub (A := V * Vᵀ) u d, sub_dotProduct u d, dotProduct_sub u, dotProduct_sub d, hdu]
    ring
  have hRHS2 : u ⬝ᵥ ((Shat⁻¹ - V * Vᵀ) *ᵥ u) = u ⬝ᵥ (Shat⁻¹ *ᵥ u) - u ⬝ᵥ ((V * Vᵀ) *ᵥ u) := by
    rw [sub_mulVec Shat⁻¹ (V * Vᵀ) u, dotProduct_sub u]
  rw [mahalanobisSq_toLp, hdiff, hLHS, hVV_quad, hRHS1]
  change _ = _ + u ⬝ᵥ ((Shat⁻¹ - V * Vᵀ) *ᵥ u)
  rw [hRHS2]
  ring

/-- **`argmin` equivalence for reduced-rank LDA**: for any `S.PosDef`, `B.PosSemidef`,
`Vᵀ S V = I_k`, and prior weights `w`, minimizing `ldaScore` under `(μ̂_i, S_hat)` is equivalent to
minimizing `projectedEuclideanScore` onto `V`. -/
theorem isMinOn_ldaScore_reducedRankCovEst_iff {S B : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hB : B.PosSemidef) {V : Matrix (Fin p) (Fin k) ℝ} (hV : Vᵀ * S * V = 1)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (w : Fin g → ℝ) (z : Fin p → ℝ) (j : Fin g) :
    IsMinOn (ldaScore w (fun i ↦ WithLp.toLp 2 (reducedRankMeanEst S V x i))
          (reducedRankCovEst S B V) (WithLp.toLp 2 z)) Set.univ j ↔
      IsMinOn (projectedEuclideanScore w V (sampleGroupMean x) z) Set.univ j := by
  have hdiff (i : Fin g) :
      ldaScore w (fun l ↦ WithLp.toLp 2 (reducedRankMeanEst S V x l))
          (reducedRankCovEst S B V) (WithLp.toLp 2 z) i =
        projectedEuclideanScore w V (sampleGroupMean x) z i +
          (z - sampleOverallMean x) ⬝ᵥ
            (((reducedRankCovEst S B V)⁻¹ - V * Vᵀ) *ᵥ (z - sampleOverallMean x)) := by
    rw [ldaScore_def, projectedEuclideanScore_eq_dotProduct,
      mahalanobisSq_reducedRankCovEst_eq hS hB hV x z i]
    ring
  simp only [isMinOn_univ_iff, hdiff, add_le_add_iff_right]

/-- The reduced-rank centroid estimators `μ̂_i = reducedRankMeanEst S V x i` lie in a
`k`-dimensional affine subspace of `ℝ^p` anchored at `sampleOverallMean x`. -/
theorem exists_subspace_reducedRankMeanEst (S : Matrix (Fin p) (Fin p) ℝ)
    (V : Matrix (Fin p) (Fin k) ℝ) (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) :
    ∃ (m₀ : Fin p → ℝ) (L : Submodule ℝ (Fin p → ℝ)),
      Module.finrank ℝ L ≤ k ∧ ∀ i : Fin g, reducedRankMeanEst S V x i - m₀ ∈ L := by
  refine ⟨sampleOverallMean x, LinearMap.range (S * V).mulVecLin, ?_, fun i ↦ ?_⟩
  · change (S * V).rank ≤ k; exact (S * V).rank_le_width
  · refine ⟨Vᵀ *ᵥ (sampleGroupMean x i - sampleOverallMean x), ?_⟩
    rw [mulVecLin_apply, mulVec_mulVec, reducedRankMeanEst_def, sub_mulVec, one_mulVec, mulVec_sub]
    abel

end ReducedRankEstimators

/-! ### 3. Global Constrained Gaussian MLE (Hastie–Tibshirani 1996, Prop. 1) & Errata Witness -/

section ConstrainedMLE

variable {g p k : ℕ} {n : Fin g → ℕ}

private lemma det_one_add_block_le (hk : k ≤ p) {C : Matrix (Fin p) (Fin p) ℝ} (hC : C.PosSemidef)
    {U₂ : Matrix (Fin p) (Fin (p - k)) ℝ} {U₁ : Matrix (Fin p) (Fin k) ℝ}
    (hU₂ : U₂ᵀ * U₂ = 1) (hU₁ : U₁ᵀ * U₁ = 1) (hU₂₁ : U₂ᵀ * U₁ = 0) :
    (1 + U₂ᵀ * C * U₂).det ≤ (1 + C).det := by
  let e : Fin (p - k) ⊕ Fin k ≃ Fin p := finSumFinEquiv.trans (finCongr (Nat.sub_add_cancel hk))
  let Q : Matrix (Fin p) (Fin (p - k) ⊕ Fin k) ℝ := Matrix.fromCols U₂ U₁
  let Qsq : Matrix (Fin p) (Fin p) ℝ := Q.submatrix id e.symm
  have hU₁₂ : U₁ᵀ * U₂ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose hU₂₁
  have hQtQ : Qᵀ * Q = 1 := by
    simpa only [Matrix.mul_one] using fromCols_transpose_mul_mul_eq_one isSymm_one
      (by simpa using hU₂) (by simpa using hU₁) (by simpa using hU₁₂)
  have hQsq_orth : Qsqᵀ * Qsq = 1 := by
    ext a b
    have h1 : (Qsqᵀ * Qsq) a b = (Qᵀ * Q) (e.symm a) (e.symm b) := by simp [Qsq, Matrix.mul_apply]
    rw [h1, hQtQ]; simp [Matrix.one_apply, e.symm.injective.eq_iff]
  have hdet_Qsq : Qsq.det * Qsq.det = 1 := by
    have h := congrArg Matrix.det hQsq_orth; rwa [det_mul, det_transpose, det_one] at h
  have hdet_eq : (Qᵀ * (1 + C) * Q).det = (1 + C).det := by
    have hsub : (Qᵀ * (1 + C) * Q).submatrix e.symm e.symm = Qsqᵀ * (1 + C) * Qsq := by
      ext a b; simp [Qsq, Matrix.mul_apply]
    rw [← det_submatrix_equiv_self e.symm (Qᵀ * (1 + C) * Q), hsub, det_mul, det_mul,
      det_transpose]
    calc Qsq.det * (1 + C).det * Qsq.det = (Qsq.det * Qsq.det) * (1 + C).det := by ring
      _ = (1 + C).det := by rw [hdet_Qsq, one_mul]
  let C₂₂ := U₂ᵀ * C * U₂
  let C₂₁ := U₂ᵀ * C * U₁
  let C₁₁ := U₁ᵀ * C * U₁
  have hC₁₂ : U₁ᵀ * C * U₂ = C₂₁ᴴ := by
    simp only [C₂₁, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
      hC.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hQtCQ : Qᵀ * C * Q = fromBlocks C₂₂ C₂₁ C₂₁ᴴ C₁₁ := by
    ext (i | i) (j | j)
    · simp [Q, C₂₂, Matrix.mul_apply]
    · simp [Q, C₂₁, Matrix.mul_apply]
    · rw [fromBlocks_apply₂₁, ← hC₁₂]; simp [Q, Matrix.mul_apply]
    · simp [Q, C₁₁, Matrix.mul_apply]
  have hQt1CQ : Qᵀ * (1 + C) * Q = fromBlocks (1 + C₂₂) C₂₁ C₂₁ᴴ (1 + C₁₁) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hQtQ, hQtCQ]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hPSD_Q : (fromBlocks C₂₂ C₂₁ C₂₁ᴴ C₁₁).PosSemidef := by
    rw [← hQtCQ]; simpa only [conjTranspose_eq_transpose_of_trivial] using
      hC.conjTranspose_mul_mul_same Q
  have hPSD_pad : (fromBlocks (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) 0 0
      (0 : Matrix (Fin k) (Fin k) ℝ)).PosSemidef := by
    let P : Matrix (Fin (p - k)) (Fin (p - k) ⊕ Fin k) ℝ := fromCols 1 0
    have hmul : Pᴴ * (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) * P =
        fromBlocks (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) 0 0 0 := by
      ext (i | i) (j | j) <;> simp [P, Matrix.mul_apply, Matrix.one_apply, eq_comm]
    rw [← hmul]; exact PosSemidef.one.conjTranspose_mul_mul_same P
  have hPSD_shift : (fromBlocks (1 + C₂₂) C₂₁ C₂₁ᴴ C₁₁).PosSemidef := by
    convert hPSD_pad.add hPSD_Q using 1; ext (i | i) (j | j) <;> simp
  have hA₂ : (1 + C₂₂).PosDef := PosDef.one.add_posSemidef (by
    simpa only [C₂₂, conjTranspose_eq_transpose_of_trivial] using hC.conjTranspose_mul_mul_same U₂)
  let _ : Invertible (1 + C₂₂) := hA₂.isUnit.invertible
  have hSchur : (C₁₁ - C₂₁ᴴ * (1 + C₂₂)⁻¹ * C₂₁).PosSemidef :=
    (hA₂.fromBlocks₁₁ C₂₁ C₁₁).mp hPSD_shift
  have hdet_block : (Qᵀ * (1 + C) * Q).det =
      (1 + C₂₂).det * (1 + (C₁₁ - C₂₁ᴴ * (1 + C₂₂)⁻¹ * C₂₁)).det := by
    rw [hQt1CQ, det_fromBlocks₁₁, invOf_eq_nonsing_inv]; congr 2; abel
  rw [← hdet_eq, hdet_block]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hSchur.one_le_det_one_add hA₂.det_pos.le

private lemma prod_one_add_genEigenvalues_le_det_compression (hk : k ≤ p)
    {B W : Matrix (Fin p) (Fin p) ℝ} (hB : B.PosSemidef) (hW : W.PosDef)
    {U₂ : Matrix (Fin p) (Fin (p - k)) ℝ} (hU₂ : U₂ᵀ * U₂ = 1) :
    ∏ j : Fin (p - k), (1 + genEigenvalues hB.isHermitian.isSymm hW ⟨k + j.1, by omega⟩) ≤
      (1 + U₂ᵀ * whitenedMat B hW * U₂).det := by
  let Btilde := whitenedMat B hW
  have hBt : Btilde.IsHermitian := isHermitian_whitenedMat hB.isHermitian.isSymm hW
  let A := (1 : Matrix (Fin p) (Fin p) ℝ) + Btilde
  let A₂ := (1 : Matrix (Fin (p - k)) (Fin (p - k)) ℝ) + U₂ᵀ * Btilde * U₂
  have hA : A.IsHermitian := isHermitian_one.add hBt
  have hA₂ : A₂.IsHermitian := isHermitian_one.add (by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      isHermitian_conjTranspose_mul_mul U₂ hBt)
  have hT : A.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hS : A₂.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA₂
  have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  have hF : Module.finrank ℝ (EuclideanSpace ℝ (Fin (p - k))) = p - k := finrank_euclideanSpace_fin
  have h1_lin {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
      (1 : Matrix (Fin m) (Fin m) ℝ).toEuclideanLin v = v := by
    ext i; simp [Matrix.toEuclideanLin]
  let ι : EuclideanSpace ℝ (Fin (p - k)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin p) :=
    { toLinearMap := U₂.toEuclideanLin
      norm_map' := fun y ↦ by
        refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
        rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
        have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin U₂ (1 : Matrix (Fin p) (Fin p) ℝ) y
        simpa only [conjTranspose_eq_transpose_of_trivial, Matrix.mul_one, hU₂, h1_lin] using h1 }
  have hST : ∀ y : EuclideanSpace ℝ (Fin (p - k)),
      ⟪A₂.toEuclideanLin y, y⟫ = ⟪A.toEuclideanLin (ι y), ι y⟫ := fun y ↦ by
    have h1 := Matrix.inner_toEuclideanLin_toEuclideanLin U₂ Btilde y
    have h2 : ⟪ι y, ι y⟫ = ⟪y, y⟫ := ι.inner_map_map y y
    have hsym : ⟪(U₂ᵀ * Btilde * U₂).toEuclideanLin y, y⟫ =
        ⟪y, (U₂ᵀ * Btilde * U₂).toEuclideanLin y⟫ := real_inner_comm _ _
    have hsym2 : ⟪Btilde.toEuclideanLin (ι y), ι y⟫ = ⟪ι y, Btilde.toEuclideanLin (ι y)⟫ :=
      real_inner_comm _ _
    simp only [A, A₂, map_add, LinearMap.add_apply, h1_lin, inner_add_left, hsym, hsym2]
    rw [h2]; congr 1
    change ⟪y, (U₂ᵀ * Btilde * U₂).toEuclideanLin y⟫ =
      ⟪U₂.toEuclideanLin y, Btilde.toEuclideanLin (U₂.toEuclideanLin y)⟫
    simpa only [conjTranspose_eq_transpose_of_trivial] using h1.symm
  let e : Fin p ≃ Fin p := (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  let w : OrthonormalBasis (Fin p) ℝ (EuclideanSpace ℝ (Fin p)) :=
    hBt.eigenvectorBasis.reindex e.symm
  have hw : ∀ i : Fin p,
      A.toEuclideanLin (w i) = (1 + genEigenvalues hB.isHermitian.isSymm hW i) • w i := by
    intro i
    have hwi : w i = hBt.eigenvectorBasis (e i) := by simp [w, OrthonormalBasis.reindex_apply]
    rw [hwi, show A = 1 + Btilde from rfl, map_add, LinearMap.add_apply, h1_lin,
      hBt.toEuclideanLin_eigenvectorBasis (e i), add_smul, one_smul]
    congr 2
    simp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
      IsHermitian.eigenvalues, Equiv.symm_apply_apply, genEigenvalues_def, Btilde,
      RCLike.ofReal_real_eq_id, id_eq]
  have hanti : Antitone (fun i : Fin p ↦ 1 + genEigenvalues hB.isHermitian.isSymm hW i) :=
    fun _ _ hij ↦ by linarith [genEigenvalues_antitone hB.isHermitian.isSymm hW hij]
  have hTeig := hT.eigenvalues_eq_of_eigenbasis hE w hanti hw
  have hdet_A₂ : A₂.det = ∏ j : Fin (p - k), hS.eigenvalues hF j := by
    simpa using (LinearMap.det_toLpLin 2 A₂).symm.trans (hS.det_eq_prod_eigenvalues hF)
  rw [hdet_A₂]
  refine Finset.prod_le_prod₀
    (fun (j : Fin (p - k)) _ ↦ by linarith [genEigenvalues_nonneg hB hW ⟨k + j.1, by omega⟩])
    (fun (j : Fin (p - k)) _ ↦ ?_)
  have hinter := hT.eigenvalues_le_eigenvalues_of_isometry' hS hE hF ι hST (Nat.sub_le p k) j
  rw [hTeig] at hinter
  have hidx : Fin.cast (Nat.add_sub_of_le (Nat.sub_le p k)) (j.addNat (p - (p - k))) =
      (⟨k + j.1, by omega⟩ : Fin p) := by ext; simp only [Fin.val_cast, Fin.val_addNat]; omega
  rwa [hidx] at hinter

private lemma exists_orth_blocks_killing_subspace (hk : k ≤ p)
    (Rinv : Matrix (Fin p) (Fin p) ℝ) (L : Submodule ℝ (Fin p → ℝ)) (hL : Module.finrank ℝ L ≤ k) :
    ∃ (U₂ : Matrix (Fin p) (Fin (p - k)) ℝ) (U₁ : Matrix (Fin p) (Fin k) ℝ),
      U₂ᵀ * U₂ = 1 ∧ U₁ᵀ * U₁ = 1 ∧ U₂ᵀ * U₁ = 0 ∧
      ∀ v ∈ L, U₂ᵀ *ᵥ (Rinv *ᵥ v) = 0 := by
  let φ : (Fin p → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin p) :=
    (WithLp.linearEquiv 2 ℝ (Fin p → ℝ)).symm.toLinearMap.comp Rinv.mulVecLin
  let Ltilde : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := L.map φ
  have hLtilde_dim : Module.finrank ℝ Ltilde ≤ k := (Submodule.finrank_map_le φ L).trans hL
  have hperp_dim : p - k ≤ Module.finrank ℝ Ltildeᗮ := by
    have hadd := Submodule.finrank_add_finrank_orthogonal Ltilde
    rw [finrank_euclideanSpace_fin] at hadd; omega
  let b_perp := stdOrthonormalBasis ℝ Ltildeᗮ
  let e₂ : Fin (p - k) → EuclideanSpace ℝ (Fin p) := fun j ↦ (b_perp (Fin.castLE hperp_dim j) : _)
  have he₂_orth : Orthonormal ℝ e₂ := by
    rw [orthonormal_iff_ite]; intro i j
    change ⟪b_perp (Fin.castLE hperp_dim i), b_perp (Fin.castLE hperp_dim j)⟫ = _
    simp only [orthonormal_iff_ite.mp b_perp.orthonormal, (Fin.castLE_injective hperp_dim).eq_iff]
  let K₂ : Submodule ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.span ℝ (Set.range e₂)
  have hK₂_dim : Module.finrank ℝ K₂ = p - k := by
    rw [finrank_span_eq_card he₂_orth.linearIndependent, Fintype.card_fin]
  have hK₂_perp_dim : Module.finrank ℝ K₂ᗮ = k := by
    have hadd := Submodule.finrank_add_finrank_orthogonal K₂
    rw [finrank_euclideanSpace_fin, hK₂_dim] at hadd; omega
  let b₁ := (stdOrthonormalBasis ℝ K₂ᗮ).reindex (finCongr hK₂_perp_dim)
  let e₁ : Fin k → EuclideanSpace ℝ (Fin p) := fun j ↦ (b₁ j : _)
  let U₂ : Matrix (Fin p) (Fin (p - k)) ℝ := Matrix.of fun a j ↦ e₂ j a
  let U₁ : Matrix (Fin p) (Fin k) ℝ := Matrix.of fun a j ↦ e₁ j a
  have hdot_eq (u v : EuclideanSpace ℝ (Fin p)) : ∑ a : Fin p, u a * v a = ⟪u, v⟫ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  refine ⟨U₂, U₁, ?_, ?_, ?_, fun v hv ↦ ?_⟩
  · ext i j
    have hinner : (U₂ᵀ * U₂) i j = ⟪e₂ i, e₂ j⟫ := by
      simp only [U₂, Matrix.mul_apply, transpose_apply, of_apply]; exact hdot_eq _ _
    rw [hinner, orthonormal_iff_ite.mp he₂_orth, Matrix.one_apply]
  · ext i j
    have hinner : (U₁ᵀ * U₁) i j = ⟪b₁ i, b₁ j⟫ := by
      simp only [U₁, Matrix.mul_apply, transpose_apply, of_apply]; exact hdot_eq (e₁ i) (e₁ j)
    rw [hinner, orthonormal_iff_ite.mp b₁.orthonormal, Matrix.one_apply]
  · ext i j
    have hinner : (U₂ᵀ * U₁) i j = ⟪e₂ i, e₁ j⟫ := by
      simp only [U₂, U₁, Matrix.mul_apply, transpose_apply, of_apply]; exact hdot_eq _ _
    rw [hinner, Matrix.zero_apply]
    exact (b₁ j).2 (e₂ i) (Submodule.subset_span ⟨i, rfl⟩)
  · ext j
    have hinner : (U₂ᵀ *ᵥ (Rinv *ᵥ v)) j = ⟪φ v, e₂ j⟫ := by
      rw [real_inner_comm, ← hdot_eq]; rfl
    rw [hinner, Pi.zero_apply]
    exact (b_perp (Fin.castLE hperp_dim j)).2 (φ v) (Submodule.mem_map_of_mem hv)

private lemma scatter_at_reducedRankMeanEst (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (W : Matrix (Fin p) (Fin p) ℝ) (V : Matrix (Fin p) (Fin k) ℝ) :
    let N : ℝ := ((∑ j : Fin g, n j : ℕ) : ℝ)
    W + N⁻¹ • ∑ j : Fin g, (n j : ℝ) •
      vecMulVec (sampleGroupMean x j - reducedRankMeanEst W V x j)
        (sampleGroupMean x j - reducedRankMeanEst W V x j) =
      reducedRankCovEst W (classicalBetweenScatter x) V := by
  intro N
  have hdiff (j : Fin g) :
      sampleGroupMean x j - reducedRankMeanEst W V x j =
        (1 - W * V * Vᵀ) *ᵥ (sampleGroupMean x j - sampleOverallMean x) := by
    rw [reducedRankMeanEst_def, mulVec_sub, sub_mulVec, sub_mulVec, one_mulVec, one_mulVec]; abel
  simp_rw [hdiff, ← mul_vecMulVec_mul_transpose (1 - W * V * Vᵀ)]
  rw [reducedRankCovEst_def]; congr 1
  rw [classicalBetweenScatter_def, ← Nat.cast_sum, Matrix.mul_smul, Matrix.smul_mul]
  congr 1; rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]

private lemma proj_scatter_loewner_ge (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ))
    (hg : 0 < g) (hn : ∀ j, 0 < n j) {W : Matrix (Fin p) (Fin p) ℝ} (hW : W.PosDef)
    {m : ℕ} (U₂ : Matrix (Fin p) (Fin m) ℝ) {μ : Fin g → Fin p → ℝ} {m₀ : Fin p → ℝ}
    (hkill : ∀ j : Fin g, U₂ᵀ *ᵥ ((CFC.sqrt W)⁻¹ *ᵥ (μ j - m₀)) = 0) :
    let N : ℝ := ((∑ j : Fin g, n j : ℕ) : ℝ)
    let Rinv := (CFC.sqrt W)⁻¹
    let C := N⁻¹ • ∑ j : Fin g, (n j : ℝ) •
      vecMulVec (Rinv *ᵥ (sampleGroupMean x j - μ j)) (Rinv *ᵥ (sampleGroupMean x j - μ j))
    1 + U₂ᵀ * whitenedMat (classicalBetweenScatter x) hW * U₂ ≤ 1 + U₂ᵀ * C * U₂ := by
  intro N Rinv C
  have hN_nat : 0 < ∑ j : Fin g, n j := sum_n_pos hg hn
  have hN_pos : 0 < N := Nat.cast_pos.mpr hN_nat
  have hR_inv_symm : Rinvᵀ = Rinv := sqrt_inv_isSymm_aux W
  have hproj_eq (j : Fin g) :
      U₂ᵀ *ᵥ (Rinv *ᵥ (sampleGroupMean x j - μ j)) =
        U₂ᵀ *ᵥ (Rinv *ᵥ (sampleGroupMean x j - m₀)) := by
    have hsub : sampleGroupMean x j - μ j = (sampleGroupMean x j - m₀) - (μ j - m₀) := by abel
    rw [hsub, mulVec_sub, mulVec_sub, hkill j, sub_zero]
  let u : Fin g → Fin m → ℝ := fun j ↦ U₂ᵀ *ᵥ (Rinv *ᵥ sampleGroupMean x j)
  let ubar : Fin m → ℝ := U₂ᵀ *ᵥ (Rinv *ᵥ sampleOverallMean x)
  let c₀ : Fin m → ℝ := U₂ᵀ *ᵥ (Rinv *ᵥ m₀)
  have hsum_u : ∑ j : Fin g, (n j : ℝ) • (u j - ubar) = 0 := by
    have hlin : ∑ j : Fin g, (n j : ℝ) • (u j - ubar) =
        U₂ᵀ *ᵥ (Rinv *ᵥ ∑ j : Fin g, (n j : ℝ) • (sampleGroupMean x j - sampleOverallMean x)) := by
      simp only [u, ubar, mulVec_sum, mulVec_smul, mulVec_sub]
    rw [hlin, sum_weighted_centered_means_aux x hN_nat, mulVec_zero, mulVec_zero]
  have hLHS : U₂ᵀ * C * U₂ = N⁻¹ • ∑ j : Fin g, (n j : ℝ) • vecMulVec (u j - c₀) (u j - c₀) := by
    dsimp only [C]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    have hm := mul_vecMulVec_mul_transpose U₂ᵀ (Rinv *ᵥ (sampleGroupMean x j - μ j))
    rw [transpose_transpose, hproj_eq j] at hm
    rw [hm]; simp only [u, c₀, mulVec_sub]
  have hRHS_B : U₂ᵀ * whitenedMat (classicalBetweenScatter x) hW * U₂ =
      N⁻¹ • ∑ j : Fin g, (n j : ℝ) • vecMulVec (u j - ubar) (u j - ubar) := by
    rw [whitenedMat_def, classicalBetweenScatter_def, ← Nat.cast_sum]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    have h1 := symm_mul_vecMulVec_mul hR_inv_symm (sampleGroupMean x j - sampleOverallMean x)
    rw [h1]
    have hm := mul_vecMulVec_mul_transpose U₂ᵀ (Rinv *ᵥ (sampleGroupMean x j - sampleOverallMean x))
    rw [transpose_transpose] at hm; rw [hm]; simp only [u, ubar, mulVec_sub]
  have hC_proj : U₂ᵀ * C * U₂ =
      U₂ᵀ * whitenedMat (classicalBetweenScatter x) hW * U₂ +
        vecMulVec (ubar - c₀) (ubar - c₀) := by
    rw [hLHS, hRHS_B]; ext a b
    have hzero (d_idx : Fin m) : ∑ j : Fin g, (n j : ℝ) * (u j d_idx - ubar d_idx) = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.zero_apply] using
        congrFun hsum_u d_idx
    have hexp (j : Fin g) :
        (n j : ℝ) * ((u j a - c₀ a) * (u j b - c₀ b)) =
          (n j : ℝ) * ((u j a - ubar a) * (u j b - ubar b)) +
          (n j : ℝ) * ((ubar a - c₀ a) * (ubar b - c₀ b)) +
          ((n j : ℝ) * (u j a - ubar a)) * (ubar b - c₀ b) +
          (ubar a - c₀ a) * ((n j : ℝ) * (u j b - ubar b)) := by ring
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, vecMulVec_apply,
      Pi.sub_apply, smul_eq_mul]
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hzero,
      zero_mul, mul_zero, add_zero]
    rw [← Nat.cast_sum]
    have hN_ne : N ≠ 0 := hN_pos.ne'
    dsimp only [N] at hN_ne ⊢
    field_simp [hN_ne]
  rw [Matrix.le_iff]
  convert posSemidef_vecMulVec_self (ubar - c₀) using 1
  rw [hC_proj]; abel

private lemma orth_proj_diag_submatrix (hk : k ≤ p) {U : Matrix (Fin p) (Fin p) ℝ}
    (hUtU : Uᵀ * U = 1) :
    let U₁ : Matrix (Fin p) (Fin k) ℝ := U.submatrix id (Fin.castLE hk)
    Uᵀ * (1 - U₁ * U₁ᵀ) * U = diagonal (fun i : Fin p ↦ if (i : ℕ) < k then (0 : ℝ) else 1) := by
  intro U₁
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUtU]
  have hUtU1 (i : Fin p) (l : Fin k) :
      (Uᵀ * U₁) i l = if i = Fin.castLE hk l then (1 : ℝ) else 0 := by
    have h1 : (Uᵀ * U₁) i l = (Uᵀ * U) i (Fin.castLE hk l) := by simp [U₁, Matrix.mul_apply]
    rw [h1, hUtU, Matrix.one_apply]
  have hU1tU : U₁ᵀ * U = (Uᵀ * U₁)ᵀ := by rw [transpose_mul, transpose_transpose]
  ext i j
  have hprod : (Uᵀ * (U₁ * U₁ᵀ) * U) i j = if i = j ∧ (i : ℕ) < k then (1 : ℝ) else 0 := by
    rw [show Uᵀ * (U₁ * U₁ᵀ) * U = (Uᵀ * U₁) * (U₁ᵀ * U) by simp only [Matrix.mul_assoc],
      hU1tU, Matrix.mul_apply]
    simp_rw [transpose_apply, hUtU1]
    by_cases hi : (i : ℕ) < k
    · rw [Finset.sum_eq_single (⟨i.1, hi⟩ : Fin k)]
      · by_cases hij : i = j
        · subst hij; simp [hi]
        · simp [hij, Ne.symm hij]
      · intro l _ hl
        have hne : i ≠ Fin.castLE hk l := fun h ↦ hl (by ext; exact (congrArg Fin.val h).symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hzero : ∀ l : Fin k, i ≠ Fin.castLE hk l := fun l h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [hi, hzero]
  rw [Matrix.sub_apply, Matrix.one_apply, hprod, diagonal_apply]
  by_cases hij : i = j
  · subst hij; by_cases hi : (i : ℕ) < k <;> simp [hi]
  · simp [hij]

/-- Determinant identity for the constrained Gaussian MLE covariance matrix
`S_hat_MLE = W + (I - W Ṽ Ṽᵀ) B (I - W Ṽ Ṽᵀ)ᵀ`:
`det S_hat_MLE = det W · ∏_{j : Fin (p - k)} (1 + λ_{k + j}(B, W))`. -/
theorem det_reducedRankCovEst_mle (hk : k ≤ p) {B W : Matrix (Fin p) (Fin p) ℝ}
    (hB : B.IsSymm) (hW : W.PosDef) :
    let V_tilde := (genEigenvectorMat hB hW).submatrix id (Fin.castLE hk)
    (reducedRankCovEst W B V_tilde).det =
      W.det * ∏ j : Fin (p - k), (1 + genEigenvalues hB hW ⟨k + j.1, by omega⟩) := by
  intro V_tilde
  let hM := isHermitian_whitenedMat hB hW
  let e : Fin p ≃ Fin p := (Fin.castOrderIso (Fintype.card_fin p).symm).toEquiv.trans
    (Fintype.equivOfCardEq (Fintype.card_fin _))
  let U : Matrix (Fin p) (Fin p) ℝ :=
    (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ).submatrix id e
  let R := CFC.sqrt W
  have hR_sq : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  obtain ⟨hR_det_sq, hR_det⟩ := sqrt_det_sq hW
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := sqrt_inv_isSymm_aux W
  have hR_symm : Rᵀ = R := sqrt_isSymm_aux W
  have hQ_unit : (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      mem_unitaryGroup_iff'.mp hM.eigenvectorUnitary.property
  have hUtU : Uᵀ * U = 1 := by
    ext i j
    have h1 : (Uᵀ * U) i j = ((hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ *
        (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)) (e i) (e j) := by
      simp [U, Matrix.mul_apply]
    rw [h1, hQ_unit]; simp [Matrix.one_apply, e.injective.eq_iff]
  have hU_det_sq : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hUtU; rwa [det_mul, det_transpose, det_one] at h
  have hUUt : U * Uᵀ = 1 := by
    have hU_det : IsUnit U.det := IsUnit.of_mul_eq_one U.det hU_det_sq
    rw [← inv_eq_left_inv hUtU, mul_nonsing_inv U hU_det]
  have hUdiag : Uᵀ * whitenedMat B hW * U = diagonal (genEigenvalues hB hW) := by
    have hQdiag : (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * whitenedMat B hW *
        (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ) = diagonal hM.eigenvalues := by
      simpa only [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, transpose_transpose,
        RCLike.ofReal_real_eq_id, Function.id_comp, Matrix.mul_assoc] using
        hM.conjStarAlgAut_star_eigenvectorUnitary
    ext i j
    have h1 : (Uᵀ * whitenedMat B hW * U) i j =
        ((hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)ᵀ * whitenedMat B hW *
          (hM.eigenvectorUnitary : Matrix (Fin p) (Fin p) ℝ)) (e i) (e j) := by
      simp [U, Matrix.mul_apply]
    rw [h1, hQdiag, diagonal_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, e, Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
        IsHermitian.eigenvalues, Equiv.symm_apply_apply, genEigenvalues_def]
    · simp [hij, e.injective.ne hij]
  let U₁ : Matrix (Fin p) (Fin k) ℝ := U.submatrix id (Fin.castLE hk)
  have hV_eq : V_tilde = R⁻¹ * U₁ := by
    dsimp only [V_tilde, U₁, U, R, hM, e]
    rw [genEigenvectorMat_def]
    ext a b; simp [Matrix.mul_apply]
  have hproj : R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R = 1 - U₁ * U₁ᵀ := by
    rw [hV_eq, transpose_mul, hR_inv_symm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      nonsing_inv_mul R hR_det]
    congr 1
    calc R⁻¹ * (W * (R⁻¹ * U₁) * (U₁ᵀ * R⁻¹)) * R
        = (R⁻¹ * R * R * R⁻¹) * (U₁ * U₁ᵀ) * (R⁻¹ * R) := by
          rw [← hR_sq]; simp only [Matrix.mul_assoc]
      _ = U₁ * U₁ᵀ := by
          rw [nonsing_inv_mul R hR_det, Matrix.one_mul, mul_nonsing_inv R hR_det,
            Matrix.one_mul, Matrix.mul_one]
  let P_diag := diagonal (fun i : Fin p ↦ if (i : ℕ) < k then (0 : ℝ) else 1)
  have hU_mul_P : Uᵀ * (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R) * U = P_diag := by
    rw [hproj]; exact orth_proj_diag_submatrix hk hUtU
  have hP_symm : Uᵀ * (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R)ᵀ * U = P_diag := by
    simpa only [P_diag, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
      using congrArg Matrix.transpose hU_mul_P
  have hwhiten : R⁻¹ * reducedRankCovEst W B V_tilde * R⁻¹ =
      1 + (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R) * whitenedMat B hW *
        (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R)ᵀ := by
    rw [reducedRankCovEst_def, Matrix.mul_add, Matrix.add_mul]
    have h1 : R⁻¹ * W * R⁻¹ = 1 := by
      rw [← hR_sq, ← Matrix.mul_assoc, nonsing_inv_mul R hR_det, Matrix.one_mul,
        mul_nonsing_inv R hR_det]
    rw [h1, whitenedMat_def, transpose_mul, transpose_mul, hR_symm, hR_inv_symm]
    congr 1
    calc R⁻¹ * ((1 - W * V_tilde * V_tildeᵀ) * B * (1 - W * V_tilde * V_tildeᵀ)ᵀ) * R⁻¹
        = R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * (R * R⁻¹) * B * (R⁻¹ * R) *
            (1 - W * V_tilde * V_tildeᵀ)ᵀ * R⁻¹ := by
          rw [mul_nonsing_inv R hR_det, nonsing_inv_mul R hR_det]
          simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R * (R⁻¹ * B * R⁻¹) *
            (R * ((1 - W * V_tilde * V_tildeᵀ)ᵀ * R⁻¹)) := by simp only [Matrix.mul_assoc]
  have hdiag_tot : Uᵀ * (R⁻¹ * reducedRankCovEst W B V_tilde * R⁻¹) * U =
      diagonal (fun i : Fin p ↦ if (i : ℕ) < k then (1 : ℝ) else 1 + genEigenvalues hB hW i) := by
    rw [hwhiten, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, hUtU]
    have hmid : Uᵀ * ((R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R) * whitenedMat B hW *
          (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R)ᵀ) * U =
        P_diag * diagonal (genEigenvalues hB hW) * P_diag := by
      calc Uᵀ * ((R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R) * whitenedMat B hW *
              (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R)ᵀ) * U
          = (Uᵀ * (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R) * (U * Uᵀ)) * whitenedMat B hW *
              ((U * Uᵀ) * (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R)ᵀ * U) := by
            rw [hUUt, Matrix.mul_one, Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (Uᵀ * (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R) * U) *
              (Uᵀ * whitenedMat B hW * U) *
              (Uᵀ * (R⁻¹ * (1 - W * V_tilde * V_tildeᵀ) * R)ᵀ * U) := by
            simp only [Matrix.mul_assoc]
        _ = P_diag * diagonal (genEigenvalues hB hW) * P_diag := by
            rw [hU_mul_P, hUdiag, hP_symm]
    rw [hmid]; ext i j
    simp only [P_diag, diagonal_mul_diagonal, Matrix.add_apply, Matrix.one_apply, diagonal_apply]
    by_cases hij : i = j
    · subst hij; by_cases hi : (i : ℕ) < k <;> simp [hi]
    · simp [hij]
  have hdet_diag : (Uᵀ * (R⁻¹ * reducedRankCovEst W B V_tilde * R⁻¹) * U).det =
      ∏ j : Fin (p - k), (1 + genEigenvalues hB hW ⟨k + j.1, by omega⟩) := by
    rw [hdiag_tot, det_diagonal]
    let e_split : Fin k ⊕ Fin (p - k) ≃ Fin p :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
    rw [← Equiv.prod_comp e_split, Fintype.prod_sum_type]
    have hleft : ∏ i : Fin k, (if (e_split (Sum.inl i) : ℕ) < k then (1 : ℝ)
        else 1 + genEigenvalues hB hW (e_split (Sum.inl i))) = 1 :=
      Finset.prod_eq_one fun i _ ↦ by simp [e_split, i.2]
    rw [hleft, one_mul]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hge : ¬ (e_split (Sum.inr j) : ℕ) < k := by simp [e_split]
    have hval : e_split (Sum.inr j) = ⟨k + j.1, by omega⟩ := by ext; simp [e_split]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge, hval]
  have hdet_lhs : (Uᵀ * (R⁻¹ * reducedRankCovEst W B V_tilde * R⁻¹) * U).det =
      W.det⁻¹ * (reducedRankCovEst W B V_tilde).det := by
    rw [det_mul, det_mul, det_transpose, det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv']
    calc U.det * (R.det⁻¹ * (reducedRankCovEst W B V_tilde).det * R.det⁻¹) * U.det
        = (U.det * U.det) * ((R.det * R.det)⁻¹ * (reducedRankCovEst W B V_tilde).det) := by
          rw [mul_inv]; ring
      _ = W.det⁻¹ * (reducedRankCovEst W B V_tilde).det := by rw [hU_det_sq, hR_det_sq, one_mul]
  rw [hdet_lhs] at hdet_diag
  calc (reducedRankCovEst W B V_tilde).det
      = W.det * (W.det⁻¹ * (reducedRankCovEst W B V_tilde).det) := by
        rw [← mul_assoc, mul_inv_cancel₀ hW.det_pos.ne', one_mul]
    _ = W.det * ∏ j : Fin (p - k), (1 + genEigenvalues hB hW ⟨k + j.1, by omega⟩) := by
        rw [hdet_diag]

/-- **Repaired Global Constrained Gaussian MLE Theorem (Hastie–Tibshirani 1996, Proposition 1)**:
With `W = classicalWithinScatter x` (`W.PosDef`), `B = classicalBetweenScatter x`, and `Ṽ` the
first `k ≤ p` columns of `genEigenvectorMat`, the constrained estimators
`μ̂ = reducedRankMeanEst W Ṽ x` and `S_hat_MLE = reducedRankCovEst W B Ṽ` globally maximize the
exact multivariate Gaussian sample log-likelihood over all `S.PosDef` and all group means `μ`
lying in a `k`-dimensional affine subspace of `ℝ^p`. -/
theorem gaussianSampleLogLik_le_reducedRank_mle (hk : k ≤ p)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 0 < n j)
    (hW : (classicalWithinScatter x).PosDef)
    {μ : Fin g → Fin p → ℝ} {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosDef)
    (hμ : ∃ (m₀ : Fin p → ℝ) (L : Submodule ℝ (Fin p → ℝ)),
      Module.finrank ℝ L ≤ k ∧ ∀ i : Fin g, μ i - m₀ ∈ L) :
    let W := classicalWithinScatter x
    let B := classicalBetweenScatter x
    let V_tilde := (genEigenvectorMat (isSymm_classicalBetweenScatter x) hW).submatrix
      id (Fin.castLE hk)
    gaussianSampleLogLik x μ S ≤
      gaussianSampleLogLik x (reducedRankMeanEst W V_tilde x) (reducedRankCovEst W B V_tilde) := by
  intro W B V_tilde
  have hB_psd : B.PosSemidef := posSemidef_classicalBetweenScatter x
  let N : ℝ := ((∑ j : Fin g, n j : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (sum_n_pos hg hn)
  let M : Matrix (Fin p) (Fin p) ℝ := W + N⁻¹ • ∑ j : Fin g, (n j : ℝ) •
    vecMulVec (sampleGroupMean x j - μ j) (sampleGroupMean x j - μ j)
  have hM_pd : M.PosDef := hW.add_posSemidef <|
    (posSemidef_sum _ fun j _ ↦ (posSemidef_vecMulVec_self _).smul (Nat.cast_nonneg _)).smul
      (inv_nonneg.mpr hN_pos.le)
  let Shat := reducedRankCovEst W B V_tilde
  have hShat_pd : Shat.PosDef := posDef_reducedRankCovEst hW hB_psd V_tilde
  rw [gaussianSampleLogLik_eq x hg hn μ hS,
    gaussianSampleLogLik_eq x hg hn (reducedRankMeanEst W V_tilde x) hShat_pd,
    scatter_at_reducedRankMeanEst x W V_tilde,
    nonsing_inv_mul Shat (isUnit_iff_ne_zero.mpr hShat_pd.det_pos.ne'), trace_one, Fintype.card_fin]
  have hstep_a : Real.log M.det + (p : ℝ) ≤ Real.log S.det + (S⁻¹ * M).trace := by
    have h1 := Matrix.log_det_le_add_trace_mul_sub hS hM_pd
    have h2 := Matrix.trace_inv_mul_sub_self hS.det_pos.ne' M
    rw [Fintype.card_fin] at h2; linarith
  suffices hdet_le : Shat.det ≤ M.det by
    have hlog_le : Real.log Shat.det ≤ Real.log M.det := Real.log_le_log hShat_pd.det_pos hdet_le
    nlinarith
  let R := CFC.sqrt W
  have hR_sq : R * R = W := CFC.sqrt_mul_sqrt_self W hW.posSemidef.nonneg
  obtain ⟨hR_det_sq, hR_det⟩ := sqrt_det_sq hW
  have hR_inv_symm : (R⁻¹)ᵀ = R⁻¹ := sqrt_inv_isSymm_aux W
  let C : Matrix (Fin p) (Fin p) ℝ := N⁻¹ • ∑ j : Fin g, (n j : ℝ) •
    vecMulVec (R⁻¹ *ᵥ (sampleGroupMean x j - μ j)) (R⁻¹ *ᵥ (sampleGroupMean x j - μ j))
  have hC_psd : C.PosSemidef :=
    (posSemidef_sum _ fun j _ ↦ (posSemidef_vecMulVec_self _).smul (Nat.cast_nonneg _)).smul
      (inv_nonneg.mpr hN_pos.le)
  have hRMR : R⁻¹ * M * R⁻¹ = 1 + C := by
    dsimp only [M, C]
    rw [Matrix.mul_add, Matrix.add_mul]
    have h1 : R⁻¹ * W * R⁻¹ = 1 := by
      rw [← hR_sq, ← Matrix.mul_assoc, nonsing_inv_mul R hR_det, Matrix.one_mul,
        mul_nonsing_inv R hR_det]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]; congr 1
    exact symm_mul_vecMulVec_mul hR_inv_symm _
  have hM_det : M.det = W.det * (1 + C).det := by
    have h := congrArg Matrix.det hRMR
    rw [det_mul, det_mul, det_nonsing_inv, Ring.inverse_eq_inv'] at h
    calc M.det = (R.det * R.det) * (R.det⁻¹ * M.det * R.det⁻¹) := by
          have hr0 : R.det ≠ 0 := isUnit_iff_ne_zero.mp hR_det
          field_simp [hr0]
      _ = W.det * (1 + C).det := by rw [hR_det_sq, h]
  obtain ⟨m₀, L, hL_dim, hμ_mem⟩ := hμ
  obtain ⟨U₂, U₁, hU₂, hU₁, hU₂₁, hU₂_kill⟩ :=
    exists_orth_blocks_killing_subspace hk R⁻¹ L hL_dim
  have hloewner := proj_scatter_loewner_ge x hg hn hW U₂ (m₀ := m₀)
    (fun j ↦ hU₂_kill _ (hμ_mem j))
  have h1B_psd : (1 + U₂ᵀ * whitenedMat B hW * U₂).PosSemidef :=
    PosSemidef.one.add (by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_whitenedMat hB_psd hW).conjTranspose_mul_mul_same U₂)
  rw [det_reducedRankCovEst_mle hk (isSymm_classicalBetweenScatter x) hW, hM_det]
  refine mul_le_mul_of_nonneg_left ?_ hW.det_pos.le
  exact (prod_one_add_genEigenvalues_le_det_compression hk hB_psd hW hU₂).trans
    ((h1B_psd.det_le_det hloewner).trans (det_one_add_block_le hk hC_psd hU₂ hU₁ hU₂₁))

/-- **Strict failure of `S_pooled` as constrained Gaussian MLE**: whenever `0 < p`, `0 < g`,
`∀ j, 2 ≤ n j`, `W.PosDef`, and `k ≤ p`, the `S_pooled`-based covariance estimator
`S_paper = reducedRankCovEst S_pooled B V_S` gives strictly smaller Gaussian sample log-likelihood
than the MLE `S_mle = reducedRankCovEst W B Ṽ` at their common centroid estimator `μ̂`. -/
theorem gaussianSampleLogLik_samplePooledCov_lt_mle (hp : 0 < p) (hk : k ≤ p)
    (x : (j : Fin g) → Fin (n j) → (Fin p → ℝ)) (hg : 0 < g) (hn : ∀ j, 2 ≤ n j)
    (hW : (classicalWithinScatter x).PosDef) :
    let W := classicalWithinScatter x
    let B := classicalBetweenScatter x
    let S := samplePooledCov x
    let c := (((∑ j : Fin g, n j : ℕ) : ℝ) - (g : ℝ)) / ((∑ j : Fin g, n j : ℕ) : ℝ)
    let V_tilde := (genEigenvectorMat (isSymm_classicalBetweenScatter x) hW).submatrix
      id (Fin.castLE hk)
    let V_S := Real.sqrt c • V_tilde
    let μhat := reducedRankMeanEst S V_S x
    gaussianSampleLogLik x μhat (reducedRankCovEst S B V_S) <
      gaussianSampleLogLik x μhat (reducedRankCovEst W B V_tilde) := by
  intro W B S c V_tilde V_S μhat
  have hc_pos : 0 < c := samplePooledCov_scale_pos hg hn
  have hWS : W = c • S := classicalWithinScatter_eq_smul_samplePooledCov x hg hn
  have hS_pd : S.PosDef := by
    have hS_eq : S = c⁻¹ • W := by rw [hWS, smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]
    rw [hS_eq]; exact hW.smul (inv_pos.mpr hc_pos)
  obtain ⟨hproj, hμ_eq⟩ := reducedRankMeanEst_smul_eq hc_pos hWS V_tilde x
  have hB_psd : B.PosSemidef := posSemidef_classicalBetweenScatter x
  let S_paper := reducedRankCovEst S B V_S
  let S_mle := reducedRankCovEst W B V_tilde
  have hS_paper_pd : S_paper.PosDef := posDef_reducedRankCovEst hS_pd hB_psd V_S
  have hS_mle_pd : S_mle.PosDef := posDef_reducedRankCovEst hW hB_psd V_tilde
  have hn_pos : ∀ j, 0 < n j := fun j ↦ by have := hn j; omega
  let N : ℝ := ((∑ j : Fin g, n j : ℕ) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr (sum_n_pos hg hn_pos)
  have hc_lt_one : c < 1 := by
    have hg_pos : (0 : ℝ) < g := by exact_mod_cast hg
    rw [show c = (N - (g : ℝ)) / N from rfl, div_lt_one hN_pos]; linarith
  have hne : S_paper ≠ S_mle := by
    intro heq
    have hSW : S = W := by
      have h1 : S + (1 - S * V_S * V_Sᵀ) * B * (1 - S * V_S * V_Sᵀ)ᵀ =
          W + (1 - W * V_tilde * V_tildeᵀ) * B * (1 - W * V_tilde * V_tildeᵀ)ᵀ := heq
      rw [hproj] at h1; exact add_right_cancel h1
    have hW0 : (1 - c) • W = 0 := by
      rw [sub_smul, one_smul, sub_eq_zero]
      simpa only [hSW] using hWS
    have hW_zero : classicalWithinScatter x = 0 :=
      (smul_eq_zero.mp hW0).resolve_left (sub_ne_zero.mpr hc_lt_one.ne')
    have hpos := hW.dotProduct_mulVec_pos (x := Pi.single (⟨0, hp⟩ : Fin p) (1 : ℝ))
      (fun h ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h ⟨0, hp⟩))
    rw [hW_zero, zero_mulVec, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hμ_fun : μhat = reducedRankMeanEst W V_tilde x := funext hμ_eq
  rw [hμ_fun, gaussianSampleLogLik_eq x hg hn_pos (reducedRankMeanEst W V_tilde x) hS_paper_pd,
    gaussianSampleLogLik_eq x hg hn_pos (reducedRankMeanEst W V_tilde x) hS_mle_pd,
    scatter_at_reducedRankMeanEst x W V_tilde,
    nonsing_inv_mul S_mle (isUnit_iff_ne_zero.mpr hS_mle_pd.det_pos.ne'), trace_one,
    Fintype.card_fin]
  have hstrict := Matrix.log_det_lt_add_trace_mul_sub hS_paper_pd hS_mle_pd hne
  have htr := Matrix.trace_inv_mul_sub_self hS_paper_pd.det_pos.ne' S_mle
  rw [Fintype.card_fin] at htr
  nlinarith

/-- **Compiling non-degenerate counterexample (`g = 2, p = 2, n = ![2, 2], k = 1 = rank B`)**:
explicit 2-group, 2-dimensional sample satisfying `W = (1/2) I_2` (`PosDef`), `S_pooled = I_2`
(`PosDef`), and `rank B = 1`, where the `S_pooled`-based covariance estimator strictly fails to
maximize the constrained Gaussian sample log-likelihood. -/
theorem errata_prop_eulowrank_spooled_not_mle :
    ∃ (n : Fin 2 → ℕ) (x : (j : Fin 2) → Fin (n j) → (Fin 2 → ℝ))
      (hW : (classicalWithinScatter x).PosDef),
      n 0 = 2 ∧ n 1 = 2 ∧ (samplePooledCov x).PosDef ∧
      (classicalBetweenScatter x).rank = 1 ∧
      let c := (((∑ j : Fin 2, n j : ℕ) : ℝ) - (2 : ℝ)) / ((∑ j : Fin 2, n j : ℕ) : ℝ)
      let V_tilde := (genEigenvectorMat (isSymm_classicalBetweenScatter x) hW).submatrix
        id (Fin.castLE (by omega : 1 ≤ 2))
      let V_S := Real.sqrt c • V_tilde
      let μhat := reducedRankMeanEst (samplePooledCov x) V_S x
      gaussianSampleLogLik x μhat
          (reducedRankCovEst (samplePooledCov x) (classicalBetweenScatter x) V_S) <
        gaussianSampleLogLik x μhat
          (reducedRankCovEst (classicalWithinScatter x) (classicalBetweenScatter x) V_tilde) := by
  let n : Fin 2 → ℕ := fun _ ↦ 2
  let x : (j : Fin 2) → Fin (n j) → (Fin 2 → ℝ) := fun j h ↦
    match j.1, h.1 with
    | 0, 0 => ![-2, 0]
    | 0, 1 => ![0, 0]
    | 1, 0 => ![1, -1]
    | _, _ => ![1, 1]
  have hmean0 : sampleGroupMean x 0 = ![-1, 0] := by
    ext i; fin_cases i <;> simp [sampleGroupMean_apply, n, Fin.sum_univ_two, x]
  have hmean1 : sampleGroupMean x 1 = ![1, 0] := by
    ext i; fin_cases i <;> simp [sampleGroupMean_apply, n, Fin.sum_univ_two, x]; norm_num
  have hoverall : sampleOverallMean x = ![0, 0] := by
    rw [sampleOverallMean_def, Fin.sum_univ_two, hmean0, hmean1]
    ext i; fin_cases i <;> simp [n]
  have hW_eq : classicalWithinScatter x = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [classicalWithinScatter_def, Fin.sum_univ_two, Fin.sum_univ_two, hmean0, hmean1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, n, Fin.sum_univ_two] <;> norm_num
  have hW : (classicalWithinScatter x).PosDef := by
    rw [hW_eq]; exact PosDef.one.smul (by norm_num)
  have hS_eq : samplePooledCov x = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hWS := classicalWithinScatter_eq_smul_samplePooledCov x (by omega) (fun _ ↦ le_rfl)
    have hc : ((((∑ j : Fin 2, n j : ℕ) : ℝ) - ((2 : ℕ) : ℝ)) /
        ((∑ j : Fin 2, n j : ℕ) : ℝ)) = 1 / 2 := by
      simp [n]; norm_num
    rw [hW_eq, hc] at hWS
    exact smul_right_injective _ (by norm_num : (1 / 2 : ℝ) ≠ 0) hWS.symm
  have hB_eq : classicalBetweenScatter x = diagonal ![1, 0] := by
    rw [classicalBetweenScatter_def, Fin.sum_univ_two, Fin.sum_univ_two,
      hmean0, hmean1, hoverall]
    ext i j; fin_cases i <;> fin_cases j <;> simp [n]
  have hB_rank : (classicalBetweenScatter x).rank = 1 := by
    rw [hB_eq]
    have hle : (diagonal (![1, 0] : Fin 2 → ℝ)).rank ≤ 1 := by
      let u0 : Fin 2 → ℝ := ![1, 0]
      have hsub : LinearMap.range (diagonal u0).mulVecLin ≤ Submodule.span ℝ {u0} := by
        rintro _ ⟨v, rfl⟩; rw [Submodule.mem_span_singleton]; refine ⟨v 0, ?_⟩
        ext i; fin_cases i <;> simp [u0, mulVec_diagonal]
      exact (Submodule.finrank_mono hsub).trans ((finrank_span_le_card _).trans (by simp))
    have hge : 1 ≤ (diagonal (![1, 0] : Fin 2 → ℝ)).rank := by
      have hne : LinearMap.range (diagonal (![1, 0] : Fin 2 → ℝ)).mulVecLin ≠ ⊥ := by
        intro hbot
        have hmem : (diagonal (![1, 0] : Fin 2 → ℝ)).mulVecLin ![1, 0] ∈ (⊥ : Submodule ℝ _) :=
          hbot ▸ LinearMap.mem_range_self _ _
        rw [Submodule.mem_bot] at hmem
        exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [mulVec_diagonal] using congrFun hmem 0)
      exact Nat.one_le_iff_ne_zero.mpr (Module.finrank_pos_iff.mpr
        (by rw [nontrivial_iff_exists_ne 0]; obtain ⟨v, hv, hv0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot hne; exact ⟨⟨v, hv⟩, by simpa⟩)).ne'
    omega
  refine ⟨n, x, hW, rfl, rfl, hS_eq ▸ PosDef.one, hB_rank, ?_⟩
  exact gaussianSampleLogLik_samplePooledCov_lt_mle (by omega) (by omega) x (by omega)
    (fun _ ↦ le_rfl) hW

/-- **Strict reduced-rank counterexample (`g = 3, p = 2, n = ![2, 2, 2], k = 1 < 2 = rank B`)**:
explicit 3-group, 2-dimensional sample with `W = diag(1/3, 2/3)` (`PosDef`),
`S_pooled = diag(2/3, 4/3)` (`PosDef`), and `rank B = 2 > 1 = k`, where the `S_pooled`-based
covariance estimator strictly fails to maximize the constrained Gaussian sample log-likelihood
under the strict `k < rank B` hypothesis. -/
theorem errata_prop_eulowrank_spooled_not_mle_strict_rank :
    ∃ (n : Fin 3 → ℕ) (x : (j : Fin 3) → Fin (n j) → (Fin 2 → ℝ))
      (hW : (classicalWithinScatter x).PosDef),
      (∀ j, n j = 2) ∧ (samplePooledCov x).PosDef ∧
      (classicalBetweenScatter x).rank = 2 ∧
      let c := (((∑ j : Fin 3, n j : ℕ) : ℝ) - (3 : ℝ)) / ((∑ j : Fin 3, n j : ℕ) : ℝ)
      let V_tilde := (genEigenvectorMat (isSymm_classicalBetweenScatter x) hW).submatrix
        id (Fin.castLE (by omega : 1 ≤ 2))
      let V_S := Real.sqrt c • V_tilde
      let μhat := reducedRankMeanEst (samplePooledCov x) V_S x
      gaussianSampleLogLik x μhat
          (reducedRankCovEst (samplePooledCov x) (classicalBetweenScatter x) V_S) <
        gaussianSampleLogLik x μhat
          (reducedRankCovEst (classicalWithinScatter x) (classicalBetweenScatter x) V_tilde) := by
  let n : Fin 3 → ℕ := fun _ ↦ 2
  let x : (j : Fin 3) → Fin (n j) → (Fin 2 → ℝ) := fun j h ↦
    match j.1, h.1 with
    | 0, 0 => ![-1, 0]
    | 0, 1 => ![1, 0]
    | 1, 0 => ![3, -1]
    | 1, 1 => ![3, 1]
    | 2, 0 => ![0, 2]
    | _, _ => ![0, 4]
  have hmean0 : sampleGroupMean x 0 = ![0, 0] := by
    ext i; fin_cases i <;> simp [sampleGroupMean_apply, n, Fin.sum_univ_two, x]
  have hmean1 : sampleGroupMean x 1 = ![3, 0] := by
    ext i; fin_cases i <;> simp [sampleGroupMean_apply, n, Fin.sum_univ_two, x]; norm_num
  have hmean2 : sampleGroupMean x 2 = ![0, 3] := by
    ext i; fin_cases i <;> simp [sampleGroupMean_apply, n, Fin.sum_univ_two, x]; norm_num
  have hoverall : sampleOverallMean x = ![1, 1] := by
    rw [sampleOverallMean_def, Fin.sum_univ_three, hmean0, hmean1, hmean2]
    ext i; fin_cases i <;> simp [n] <;> norm_num
  have hW_eq : classicalWithinScatter x = diagonal ![1 / 3, 2 / 3] := by
    rw [classicalWithinScatter_def, Fin.sum_univ_three, Fin.sum_univ_three,
      hmean0, hmean1, hmean2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x, n, Fin.sum_univ_two] <;> norm_num
  have hW : (classicalWithinScatter x).PosDef := by
    rw [hW_eq]; exact PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hS_pd : (samplePooledCov x).PosDef := by
    have hWS := classicalWithinScatter_eq_smul_samplePooledCov x (by omega) (fun _ ↦ le_rfl)
    have hc : ((((∑ j : Fin 3, n j : ℕ) : ℝ) - ((3 : ℕ) : ℝ)) /
        ((∑ j : Fin 3, n j : ℕ) : ℝ)) = 1 / 2 := by
      simp [n]; norm_num
    rw [hc] at hWS
    have hS_eq : samplePooledCov x = (2 : ℝ) • classicalWithinScatter x := by
      rw [hWS, smul_smul]; norm_num
    rw [hS_eq]; exact hW.smul (by norm_num)
  have hB_det : (classicalBetweenScatter x).det ≠ 0 := by
    have hB_eq : classicalBetweenScatter x =
        Matrix.of fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else -1 := by
      rw [classicalBetweenScatter_def, Fin.sum_univ_three, Fin.sum_univ_three,
        hmean0, hmean1, hmean2, hoverall]
      ext i j; fin_cases i <;> fin_cases j <;> simp [n] <;> norm_num
    rw [hB_eq, det_fin_two]; norm_num
  have hB_rank : (classicalBetweenScatter x).rank = 2 := by
    have hinj : Function.Injective (classicalBetweenScatter x).mulVec := fun u v huv ↦ by
      have h := congrArg ((classicalBetweenScatter x)⁻¹ *ᵥ ·) huv
      simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB_det),
        one_mulVec] using h
    simpa only [Fintype.card_fin] using
      (Matrix.rank_eq_card_iff_mulVec_injective (classicalBetweenScatter x)).mpr hinj
  refine ⟨n, x, hW, fun _ ↦ rfl, hS_pd, hB_rank, ?_⟩
  exact gaussianSampleLogLik_samplePooledCov_lt_mle (by omega) (by omega) x (by omega)
    (fun _ ↦ le_rfl) hW

end ConstrainedMLE

end Papers.arxiv_2211_08120
