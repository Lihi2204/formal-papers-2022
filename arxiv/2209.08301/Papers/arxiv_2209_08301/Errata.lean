module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_08301.CorollariesXY

import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Probability.RandomMatrix.WishartMoments
import TauCeti.LinearAlgebra.Matrix.Cholesky.Coordinates
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Cholesky
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Inv
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.PosDef

/-!
# Source Discrepancies and Counterexamples for `arXiv:2209.08301`

Formalizes concrete, canonical-carrier counterexamples documenting the compiled-source
discrepancies in Section 2 of `arXiv:2209.08301` (`main.tex`)
that required repairs in the formalization.

## Main declarations

* `Papers.arxiv_2209_08301.erratum1Regression`,
  `Papers.arxiv_2209_08301.erratum1_step1_improper`,
  `Papers.arxiv_2209_08301.erratum1_posterior_improper`: Section 2 permits `a₀ ∈ (0, ∞)`
  (`main.tex:204`), omitting `(m : ℝ) - 1 < n + a₀`; at `m = 3, n = 1, a₀ = 1`, `step1Measure` is
  zero and the joint posterior normalizing constant is `⊤`.
* `Papers.arxiv_2209_08301.erratum2Regression`,
  `Papers.arxiv_2209_08301.erratum2_classicalXYStep3Cov_literal_ne`: Corollary 4 Step 3
  covariance omits `⁻¹` on `Σ_t` (`main.tex:1019`), disagreeing with `classicalXYStep3Cov` and
  changing the Gaussian conditional distribution.
* `Papers.arxiv_2209_08301.erratum3_xyStep2_dim`,
  `Papers.arxiv_2209_08301.erratum3_step2_kronecker_perm`: Section 2.2 Step 2 writes
  `N_{p+q}` instead of dimension `m * (n + q + p)` (`main.tex:899, 1001`), and omitting
  `vecStackEquiv` conjugation in `Σ⁻¹ ⊗ [M, A]ᵀ [M, A]` (`main.tex:258`) gives the wrong
  quadratic form on stacked `(θ, β)^T` coordinates.
* `Papers.arxiv_2209_08301.erratum4_transpose_mismatch`,
  `Papers.arxiv_2209_08301.erratum4_wishart_second_moment_coeff`: Theorem 1's proof writes
  `E Eᵀ + B₀` instead of `Eᵀ E + B₀` (`main.tex:642, 649`) and bounds
  `ν tr(S⁻¹)² + ν(ν+1) tr(S⁻²)` by `ν(ν+1) tr(B₀⁻¹)²` instead of `ν(ν+2) tr(B₀⁻¹)²`
  (`main.tex:654`).

## Source correspondence

`main.tex` (`arXiv:2209.08301`), lines `204, 258, 642, 649,
654, 899, 1001, 1019`.

## Formalization notes

Documents all verified statement and proof discrepancies in Section 2 of `arXiv:2209.08301`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_08301

/-! ### 1. Erratum 1 (`main.tex:204`): Missing `(m : ℝ) - 1 < n + a₀` Threshold -/

section Erratum1

/-- Parameter bundle (`m = 3, n = 1, p = 1, q = 1, a₀ = 1`) satisfying `0 < a₀` (`main.tex:204`)
and SPD covariances `B₀ = 1, C₀ = 1, D₀ = 1`, while violating `(m : ℝ) - 1 < n + a₀`. -/
def erratum1Regression : GeneralEIVRegression 3 1 1 1 where
  a₀ := 1
  B₀ := 1
  c₀ := 0
  C₀ := 1
  d := fun _ ↦ 0
  D := fun _ ↦ 1
  R := 0
  M := 0

private lemma lintegral_inv_Ioc_zero_one :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ = ⊤ := by
  rw [eq_top_iff]
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ := by
    intro N
    let I : ℕ → Set ℝ := fun k ↦ Set.Ioc ((2 : ℝ) ^ (-(k + 1 : ℤ))) ((2 : ℝ) ^ (-(k : ℤ)))
    have hI_meas : ∀ k, MeasurableSet (I k) := fun _ ↦ measurableSet_Ioc
    have hI_sub : ∀ k, I k ⊆ Set.Ioc (0 : ℝ) 1 := fun k t ht ↦ by
      refine ⟨lt_trans (by positivity) ht.1, ht.2.trans ?_⟩
      simpa using (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr
        (by omega : -(k : ℤ) ≤ 0)
    have hI_disj : Pairwise fun j k ↦ Disjoint (I j) (I k) := by
      have hlt : ∀ {a b : ℕ}, a < b → Disjoint (I a) (I b) := fun {a b} hab ↦ by
        rw [Set.disjoint_iff]
        intro t ⟨hta, htb⟩
        have hle : (2 : ℝ) ^ (-(b : ℤ)) ≤ (2 : ℝ) ^ (-(a + 1 : ℤ)) :=
          (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
        linarith [hta.1, htb.2]
      intro j k hjk
      rcases lt_or_gt_of_ne hjk with h | h
      · exact hlt h
      · exact (hlt h).symm
    have hsum_le : ∑ k ∈ Finset.range N, ∫⁻ t in I k, ENNReal.ofReal t⁻¹ ≤
        ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ := by
      have hU : (⋃ k ∈ Finset.range N, I k) ⊆ Set.Ioc (0 : ℝ) 1 :=
        Set.iUnion₂_subset fun k _ ↦ hI_sub k
      calc ∑ k ∈ Finset.range N, ∫⁻ t in I k, ENNReal.ofReal t⁻¹
          = ∫⁻ t in ⋃ k ∈ Finset.range N, I k, ENNReal.ofReal t⁻¹ := by
            rw [lintegral_biUnion_finset (fun j _ k _ hne ↦ hI_disj hne) (fun k _ ↦ hI_meas k)]
        _ ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ := lintegral_mono_set hU
    refine le_trans ?_ hsum_le
    calc (N : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ)
        = ∑ _k ∈ Finset.range N, ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ t in I k, ENNReal.ofReal t⁻¹ := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have hpt : ∀ t ∈ I k, ENNReal.ofReal ((2 : ℝ) ^ (k : ℤ)) ≤ ENNReal.ofReal t⁻¹ := by
            intro t ht
            refine ENNReal.ofReal_le_ofReal ?_
            have ht0 : 0 < t := lt_trans (by positivity) ht.1
            have hinv : ((2 : ℝ) ^ (-(k : ℤ)))⁻¹ ≤ t⁻¹ := inv_anti₀ ht0 ht.2
            simpa [zpow_neg] using hinv
          have hvol : volume (I k) = ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1 : ℤ))) := by
            rw [Real.volume_Ioc]
            congr 1
            have h2pow : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
              rw [show (-(k : ℤ)) = 1 + (-(k + 1 : ℤ)) by ring, zpow_add₀ (by norm_num), zpow_one]
            linarith
          calc ENNReal.ofReal (1 / 2 : ℝ)
              = ENNReal.ofReal ((2 : ℝ) ^ (k : ℤ)) *
                  ENNReal.ofReal ((2 : ℝ) ^ (-(k + 1 : ℤ))) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1
                rw [← zpow_add₀ (by norm_num), show (k : ℤ) + -(k + 1 : ℤ) = -1 by ring,
                  zpow_neg_one, one_div]
            _ = ∫⁻ _ in I k, ENNReal.ofReal ((2 : ℝ) ^ (k : ℤ)) := by
                rw [setLIntegral_const, hvol]
            _ ≤ ∫⁻ t in I k, ENNReal.ofReal t⁻¹ := setLIntegral_mono_ae' (hI_meas k)
                (ae_of_all _ fun t ht ↦ hpt t ht)
  by_contra hlt
  have hlt_top : (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹) < ⊤ :=
    lt_top_iff_ne_top.mpr fun h ↦ hlt (le_of_eq h.symm)
  obtain ⟨M, hM⟩ := exists_nat_gt
    ((∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹).toReal * 2)
  have h1 := hbound (2 * M)
  have h2 : (M : ℝ≥0∞) ≤ ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ := by
    have heq : ((2 * M : ℕ) : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = (M : ℝ≥0∞) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, mul_right_comm,
        show (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 1 by
          rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
          simp,
        one_mul]
    exact heq ▸ h1
  have h3 : (M : ℝ) ≤ (∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹).toReal := by
    have := ENNReal.toReal_mono hlt_top.ne h2
    simpa using this
  linarith

private lemma residual_gram_trace_le_of_box {A : Matrix (Fin 1) (Fin 1) ℝ}
    {θβ : EuclideanSpace ℝ (ThetaBetaIndex 3 1 1)}
    (hA : ∀ i j, |A i j| ≤ 1) (hθβ : ‖θβ‖ < 1) {cov : Matrix (Fin 3) (Fin 3) ℝ}
    (hcov : cov.PosDef) :
    ((generalResidual erratum1Regression A θβ)ᵀ *
        generalResidual erratum1Regression A θβ * cov⁻¹).trace ≤ 3 * cov⁻¹.trace := by
  set E := generalResidual erratum1Regression A θβ
  have hE_ent : ∀ i k, |E i k| ≤ 1 := fun i k ↦ by
    fin_cases i
    simp only [E, generalResidual_def, erratum1Regression, Matrix.zero_mul, sub_zero, zero_sub,
      Matrix.neg_apply, abs_neg, Matrix.mul_apply, Fin.sum_univ_one]
    rw [abs_mul, extractBeta_apply]
    have hθβ_k : |θβ (Sum.inr (k, 0))| ≤ 1 := (PiLp.norm_apply_le θβ _).trans hθβ.le
    exact (mul_le_mul (hA _ 0) hθβ_k (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hE_sum : ∑ i : Fin 1, ∑ k : Fin 3, (E i k) ^ 2 ≤ 3 := by
    calc ∑ i : Fin 1, ∑ k : Fin 3, (E i k) ^ 2
        ≤ ∑ _i : Fin 1, ∑ _k : Fin 3, (1 : ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦
            sq_le_sq' (by linarith [(abs_le.mp (hE_ent i k)).1])
              (by linarith [(abs_le.mp (hE_ent i k)).2])
      _ = 3 := by simp
  have hloew : Eᵀ * E ≤ (3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (by
        refine Matrix.IsHermitian.sub
          (Matrix.IsHermitian.smul Matrix.isHermitian_one (isSelfAdjoint_iff.mpr rfl)) ?_
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          (Matrix.posSemidef_conjTranspose_mul_self E).isHermitian)
      fun x ↦ ?_
    have h1 : x ⬝ᵥ (Eᵀ * E) *ᵥ x = ∑ i : Fin 1, (∑ k : Fin 3, E i k * x k) ^ 2 := by
      have hmul : (Eᵀ * E) *ᵥ x = Eᵀ *ᵥ (E *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, Matrix.mulVec, sq]
    have hcs : ∑ i : Fin 1, (∑ k : Fin 3, E i k * x k) ^ 2 ≤
        (∑ i : Fin 1, ∑ k : Fin 3, (E i k) ^ 2) * (∑ k : Fin 3, x k ^ 2) := by
      calc ∑ i : Fin 1, (∑ k : Fin 3, E i k * x k) ^ 2
          ≤ ∑ i : Fin 1, (∑ k : Fin 3, (E i k) ^ 2) * (∑ k : Fin 3, x k ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) x
        _ = _ := (Finset.sum_mul _ _ _).symm
    have hxx : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (x k)
    have h2 : x ⬝ᵥ (Eᵀ * E) *ᵥ x ≤ 3 * (x ⬝ᵥ x) := by
      calc x ⬝ᵥ (Eᵀ * E) *ᵥ x ≤
            (∑ i : Fin 1, ∑ k : Fin 3, (E i k) ^ 2) * (∑ k : Fin 3, x k ^ 2) := h1 ▸ hcs
        _ = (∑ i : Fin 1, ∑ k : Fin 3, (E i k) ^ 2) * (x ⬝ᵥ x) := by
            congr 1; simp [dotProduct, sq]
        _ ≤ 3 * (x ⬝ᵥ x) := mul_le_mul_of_nonneg_right hE_sum hxx
    have hsub : star x ⬝ᵥ ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Eᵀ * E) *ᵥ x =
        3 * (x ⬝ᵥ x) - x ⬝ᵥ (Eᵀ * E) *ᵥ x := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul]
    rw [hsub]
    linarith
  have hpsd : ((3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) - Eᵀ * E).PosSemidef :=
    Matrix.le_iff.mp hloew
  have htr0 := hpsd.trace_mul_nonneg hcov.inv.posSemidef
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul] at htr0
  linarith

/-- **Erratum 1a (`main.tex:204`)**: although `erratum1Regression` satisfies `0 < a₀` (`1 > 0`)
and has SPD `B₀, C₀, D_i`, `n + a₀ = 2 ≤ 3 - 1 = m - 1` makes the Step 1 conditional `step1Measure`
identically `0` (not a probability measure) and `step1Kernel` not a Markov kernel. -/
theorem erratum1_step1_improper :
    0 < erratum1Regression.a₀ ∧ erratum1Regression.B₀.PosDef ∧ erratum1Regression.C₀.PosDef ∧
      (∀ i, (erratum1Regression.D i).PosDef) ∧
      (∀ x : EIVFirstCoord 1 1 3 1, step1Measure erratum1Regression x = 0 ∧
        ¬ IsProbabilityMeasure (step1Measure erratum1Regression x)) ∧
      ¬ IsMarkovKernel (step1Kernel erratum1Regression) := by
  refine ⟨by norm_num [erratum1Regression], by simp [erratum1Regression, Matrix.PosDef.one],
    by simp [erratum1Regression, Matrix.PosDef.one],
    fun _ ↦ by simp [erratum1Regression, Matrix.PosDef.one],
    fun x ↦ ?_, fun hk ↦ ?_⟩
  · have hzero : step1Measure erratum1Regression x = 0 := by
      change step1Kernel erratum1Regression x = 0
      rw [step1Kernel_apply]
      exact inverseWishartMeasure_of_le (step1Scale erratum1Regression x)
        (by norm_num [erratum1Regression])
    refine ⟨hzero, fun hprob ↦ ?_⟩
    have h1 : step1Measure erratum1Regression x Set.univ = 1 := hprob.measure_univ
    rw [hzero, FunLike.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1
  · have hprob := hk.isProbabilityMeasure 0
    have hzero : step1Kernel erratum1Regression 0 = 0 := by
      rw [step1Kernel_apply]
      exact inverseWishartMeasure_of_le (step1Scale erratum1Regression 0)
        (by norm_num [erratum1Regression])
    have h1 : step1Kernel erratum1Regression 0 Set.univ = 1 := hprob.measure_univ
    rw [hzero, FunLike.coe_zero, Pi.zero_apply] at h1
    exact zero_ne_one h1

/-- **Erratum 1b (`main.tex:204`)**: on `erratum1Regression` (`m = 3, n = 1, a₀ = 1`), the joint
posterior normalizing constant `generalNormalizingConst erratum1Regression` diverges (`= ⊤`), so the
normalized posterior `generalPosterior erratum1Regression` collapses to `0` and is not a probability
measure. -/
theorem erratum1_posterior_improper :
    generalNormalizingConst erratum1Regression = ⊤ ∧
      generalPosterior erratum1Regression = 0 ∧
      ¬ IsProbabilityMeasure (generalPosterior erratum1Regression) := by
  have hZ : generalNormalizingConst erratum1Regression = ⊤ := by
    let S_A : Set (Matrix (Fin 1) (Fin 1) ℝ) :=
      (Matrix.ofMeasurableEquiv (Fin 1) (Fin 1) ℝ) ''
        (Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Set.Icc (-1 : ℝ) 1)
    let S_θβ : Set (EuclideanSpace ℝ (ThetaBetaIndex 3 1 1)) := Metric.ball 0 1
    have hSA_meas : MeasurableSet S_A :=
      (Matrix.ofMeasurableEquiv (Fin 1) (Fin 1) ℝ).measurableSet_image.mpr
        (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
    have hSθβ_meas : MeasurableSet S_θβ := measurableSet_ball
    have hvolA : 0 < (volume : Measure (Matrix (Fin 1) (Fin 1) ℝ)) S_A := by
      rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin 1) (Fin 1) ℝ).map_eq,
        Measure.map_apply (Matrix.ofMeasurableEquiv (Fin 1) (Fin 1) ℝ).measurable hSA_meas,
        MeasurableEquiv.preimage_image, volume_pi, Measure.pi_pi, pos_iff_ne_zero]
      refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
      rw [volume_pi, Measure.pi_pi]
      refine Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ?_
      rw [Real.volume_Icc]
      simp
    have hvolθβ : 0 < (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex 3 1 1))) S_θβ :=
      Metric.measure_ball_pos volume 0 zero_lt_one
    let s_pd : Set (SymMat 3) := {cov | (cov : Matrix (Fin 3) (Fin 3) ℝ).PosDef}
    have hs_pd : MeasurableSet s_pd := measurableSet_posDefMatrix 3
    let fcov : SymMat 3 → ℝ≥0∞ := fun cov ↦
      ENNReal.ofReal ((cov : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-3 : ℝ) *
        Real.exp (-2 * (cov : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace))
    have hfcov_meas : Measurable fcov := by
      refine ENNReal.measurable_ofReal.comp ?_
      have hc : Measurable fun cov : SymMat 3 ↦ (cov : Matrix (Fin 3) (Fin 3) ℝ) :=
        measurable_subtype_coe
      have hdet : Measurable fun cov : SymMat 3 ↦ (cov : Matrix (Fin 3) (Fin 3) ℝ).det :=
        (Continuous.matrix_det continuous_id).measurable.comp hc
      have htr : Measurable fun cov : SymMat 3 ↦ (cov : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace := by
        have hinv := measurable_matrix_inv.comp hc
        simp only [Matrix.trace, Matrix.diag_apply]
        exact Finset.measurable_sum _ fun i _ ↦ hinv.eval_matrix
      exact (hdet.pow_const (-3 : ℝ)).mul (Real.measurable_exp.comp (measurable_const.mul htr))
    have hpt : ∀ z : EIVSpace 1 1 3 1,
        (S_A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.1 *
          S_θβ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.2) *
          (ENNReal.ofReal (Real.exp (-1)) * (s_pd.indicator fcov z.2)) ≤
        generalUnnormalizedDensity erratum1Regression z := fun z ↦ by
      by_cases hA : z.1.1 ∈ S_A
      · by_cases hθβ : z.1.2 ∈ S_θβ
        · by_cases hcov : z.2 ∈ s_pd
          · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hθβ, Set.indicator_of_mem hcov,
              mul_one, one_mul]
            have hA_ent : ∀ i j, |z.1.1 i j| ≤ 1 := fun i j ↦ by
              rcases hA with ⟨f, hf, hfeq⟩
              have hmem := hf i (Set.mem_univ i) j (Set.mem_univ j)
              have hAi : z.1.1 i j = f i j := by rw [← hfeq]; rfl
              rw [← hAi, Set.mem_Icc] at hmem
              exact abs_le.mpr ⟨by linarith, by linarith⟩
            have hθβ_norm : ‖z.1.2‖ < 1 := by simpa [S_θβ] using hθβ
            have hlik := residual_gram_trace_le_of_box hA_ent hθβ_norm hcov
            have hA_quad : ∑ i : Fin 1, ⟪WithLp.toLp 2 (z.1.1 i) - erratum1Regression.d i,
                (erratum1Regression.D i)⁻¹.toEuclideanLin
                  (WithLp.toLp 2 (z.1.1 i) - erratum1Regression.d i)⟫_ℝ ≤ 1 := by
              have h00 := abs_le.mp (hA_ent 0 0)
              simp only [erratum1Regression, sub_zero, inv_one, Matrix.toLpLin_one,
                LinearMap.id_apply, Fin.sum_univ_one, Fin.isValue, real_inner_self_eq_norm_sq,
                EuclideanSpace.real_norm_sq_eq]
              change z.1.1 0 0 ^ 2 ≤ 1
              nlinarith [h00.1, h00.2]
            have hθβ_quad : ⟪z.1.2 - erratum1Regression.c₀,
                erratum1Regression.C₀⁻¹.toEuclideanLin (z.1.2 - erratum1Regression.c₀)⟫_ℝ ≤ 1 := by
              simp only [erratum1Regression, sub_zero, inv_one, Matrix.toLpLin_one,
                LinearMap.id_apply, real_inner_self_eq_norm_sq]
              nlinarith [norm_nonneg z.1.2]
            rw [generalUnnormalizedDensity_def, generalUnnormalizedDensityReal_of_posDef _ hcov,
              ← ENNReal.ofReal_mul (Real.exp_pos (-1)).le]
            refine ENNReal.ofReal_le_ofReal ?_
            have hexp1 : -(((1 : ℕ) : ℝ) + erratum1Regression.a₀ + 1 + ((3 : ℕ) : ℝ)) / 2 = -3 := by
              norm_num [erratum1Regression]
            have hB0 : ((z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * erratum1Regression.B₀).trace =
                (z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace := by
              simp [erratum1Regression]
            have hdet_nn : 0 ≤ (z.2 : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-3 : ℝ) :=
              Real.rpow_nonneg hcov.det_pos.le _
            have hexp_all :
                Real.exp (-1) * Real.exp (-2 * (z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace) ≤
                  Real.exp (-(1 / 2 : ℝ) * (z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace) *
                    Real.exp (-(1 / 2 : ℝ) * ((generalResidual erratum1Regression z.1.1 z.1.2)ᵀ *
                      generalResidual erratum1Regression z.1.1 z.1.2 *
                      (z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹).trace) *
                    Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin 1,
                      ⟪WithLp.toLp 2 (z.1.1 i) - erratum1Regression.d i,
                        (erratum1Regression.D i)⁻¹.toEuclideanLin
                          (WithLp.toLp 2 (z.1.1 i) - erratum1Regression.d i)⟫_ℝ) *
                    Real.exp (-(1 / 2 : ℝ) * ⟪z.1.2 - erratum1Regression.c₀,
                      erratum1Regression.C₀⁻¹.toEuclideanLin
                        (z.1.2 - erratum1Regression.c₀)⟫_ℝ) := by
              rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by linarith)
            rw [hexp1, hB0]
            calc Real.exp (-1) *
                  ((z.2 : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-3 : ℝ) *
                    Real.exp (-2 * (z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace))
                = (z.2 : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-3 : ℝ) *
                    (Real.exp (-1) *
                      Real.exp (-2 * (z.2 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹.trace)) := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_left hexp_all hdet_nn
              _ = _ := by ring
          · simp [Set.indicator_of_notMem hcov]
        · simp [Set.indicator_of_notMem hθβ]
      · simp [Set.indicator_of_notMem hA]
    have hcov_inf : ∫⁻ cov in s_pd, fcov cov ∂symmetricLebesgue 3 = ⊤ := by
      let hW : SymMat 3 → ℝ≥0∞ := fun W ↦
        ENNReal.ofReal ((W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (3 : ℝ) *
          Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace))
      have hhW_meas : Measurable hW := by
        refine ENNReal.measurable_ofReal.comp ?_
        have hc : Measurable fun W : SymMat 3 ↦ (W : Matrix (Fin 3) (Fin 3) ℝ) :=
          measurable_subtype_coe
        have hdet : Measurable fun W : SymMat 3 ↦ (W : Matrix (Fin 3) (Fin 3) ℝ).det :=
          (Continuous.matrix_det continuous_id).measurable.comp hc
        have htr : Measurable fun W : SymMat 3 ↦ (W : Matrix (Fin 3) (Fin 3) ℝ).trace := by
          simp only [Matrix.trace, Matrix.diag_apply]
          exact Finset.measurable_sum _ fun i _ ↦ hc.eval_matrix
        exact (hdet.pow_const (3 : ℝ)).mul (Real.measurable_exp.comp (measurable_const.mul htr))
      have hinv_eq : ∫⁻ cov in s_pd, fcov cov ∂symmetricLebesgue 3 =
          ∫⁻ W in s_pd, ENNReal.ofReal ((W : Matrix (Fin 3) (Fin 3) ℝ).det⁻¹ *
            Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace)) ∂symmetricLebesgue 3 := by
        have h1 : ∫⁻ cov in s_pd, hW (symmetricInv cov) ∂symmetricLebesgue 3 =
            ∫⁻ W in s_pd, ENNReal.ofReal ((W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-((3 : ℝ) + 1))) *
              hW W ∂symmetricLebesgue 3 := by
          rw [← lintegral_map hhW_meas measurable_symmetricInv,
            map_symmetricInv_symmetricLebesgue 3,
            lintegral_withDensity_eq_lintegral_mul _ (by
              refine ENNReal.measurable_ofReal.comp ?_
              exact ((Continuous.matrix_det continuous_id).measurable.comp
                measurable_subtype_coe).pow_const _) hhW_meas]
          refine setLIntegral_congr_fun hs_pd fun W _ ↦ ?_
          simp only [Pi.mul_apply, Nat.cast_ofNat]
        have hLHS : ∫⁻ cov in s_pd, fcov cov ∂symmetricLebesgue 3 =
            ∫⁻ cov in s_pd, hW (symmetricInv cov) ∂symmetricLebesgue 3 := by
          refine setLIntegral_congr_fun hs_pd fun cov hcov ↦ ?_
          dsimp only [fcov, hW]
          rw [coe_symmetricInv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
            Real.inv_rpow hcov.det_pos.le, ← Real.rpow_neg hcov.det_pos.le]
        have hRHS : ∫⁻ W in s_pd,
              ENNReal.ofReal ((W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-((3 : ℝ) + 1))) *
              hW W ∂symmetricLebesgue 3 =
            ∫⁻ W in s_pd, ENNReal.ofReal ((W : Matrix (Fin 3) (Fin 3) ℝ).det⁻¹ *
              Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace)) ∂symmetricLebesgue 3 := by
          refine setLIntegral_congr_fun hs_pd fun W hWpd ↦ ?_
          dsimp only [hW]
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hWpd.det_pos.le _)]
          congr 1
          have hdet_pos : 0 < (W : Matrix (Fin 3) (Fin 3) ℝ).det := hWpd.det_pos
          calc (W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-((3 : ℝ) + 1)) *
                ((W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (3 : ℝ) *
                  Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace))
              = ((W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-4 : ℝ) *
                  (W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (3 : ℝ)) *
                  Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace) := by norm_num; ring
            _ = (W : Matrix (Fin 3) (Fin 3) ℝ).det ^ (-1 : ℝ) *
                  Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace) := by
                rw [← Real.rpow_add hdet_pos]; norm_num
            _ = (W : Matrix (Fin 3) (Fin 3) ℝ).det⁻¹ *
                  Real.exp (-2 * (W : Matrix (Fin 3) (Fin 3) ℝ).trace) := by
                rw [Real.rpow_neg_one]
        rw [hLHS, h1, hRHS]
      rw [hinv_eq]
      rw [setLIntegral_posDef_symmetricLebesgue 3 _]
      let i₀ : lowerTriangle 3 := ⟨(0, 0), le_rfl⟩
      let i₁ : lowerTriangle 3 := ⟨(1, 1), le_rfl⟩
      let i₂ : lowerTriangle 3 := ⟨(2, 2), le_rfl⟩
      let boxCoord : lowerTriangle 3 → Set ℝ := fun ij ↦
        if ij = i₀ ∨ ij = i₁ then Set.Icc (1 : ℝ) 2
        else if ij = i₂ then Set.Ioc (0 : ℝ) 1
        else Set.Icc (-1 : ℝ) 1
      let S_box : Set (lowerTriangle 3 → ℝ) := Set.univ.pi boxCoord
      have hSbox_sub : S_box ⊆ posDiagLowerRegion 3 := fun x hx ↦ by
        rw [mem_posDiagLowerRegion]
        intro i
        fin_cases i
        · have hmem := hx i₀ (Set.mem_univ i₀)
          simp only [boxCoord, true_or, ↓reduceIte, Set.mem_Icc] at hmem
          exact lt_of_lt_of_le zero_lt_one hmem.1
        · have hmem := hx i₁ (Set.mem_univ i₁)
          simp only [boxCoord, or_true, ↓reduceIte, Set.mem_Icc] at hmem
          exact lt_of_lt_of_le zero_lt_one hmem.1
        · have hmem := hx i₂ (Set.mem_univ i₂)
          have h20 : i₂ ≠ i₀ := by decide
          have h21 : i₂ ≠ i₁ := by decide
          simp only [boxCoord, h20, h21, or_self, ↓reduceIte, Set.mem_Ioc] at hmem
          exact hmem.1
      have hSbox_meas : MeasurableSet S_box := MeasurableSet.univ_pi fun ij ↦ by
        dsimp only [boxCoord]
        split_ifs <;> first | exact measurableSet_Icc | exact measurableSet_Ioc
      have hbox_le :
          ∫⁻ x in S_box, ENNReal.ofReal (8 * Real.exp (-48)) * ENNReal.ofReal (x i₂)⁻¹ ≤
            ∫⁻ x in posDiagLowerRegion 3, choleskyJacobianDensity 3 x *
              ENNReal.ofReal ((lowerTriangleGram 3 x : Matrix (Fin 3) (Fin 3) ℝ).det⁻¹ *
                Real.exp (-2 * (lowerTriangleGram 3 x : Matrix (Fin 3) (Fin 3) ℝ).trace)) := by
        refine le_trans ?_ (lintegral_mono_set hSbox_sub)
        refine setLIntegral_mono_ae' hSbox_meas (ae_of_all _ fun x hx ↦ ?_)
        have h0m := hx i₀ (Set.mem_univ i₀)
        simp only [boxCoord, true_or, ↓reduceIte, Set.mem_Icc] at h0m
        have h1m := hx i₁ (Set.mem_univ i₁)
        simp only [boxCoord, or_true, ↓reduceIte, Set.mem_Icc] at h1m
        have h2m := hx i₂ (Set.mem_univ i₂)
        have h20 : i₂ ≠ i₀ := by decide
        have h21 : i₂ ≠ i₁ := by decide
        simp only [boxCoord, h20, h21, or_self, ↓reduceIte, Set.mem_Ioc] at h2m
        have hall : ∀ ij : lowerTriangle 3, (x ij) ^ 2 ≤ 4 := fun ij ↦ by
          have hm := hx ij (Set.mem_univ ij)
          dsimp only [boxCoord] at hm
          split_ifs at hm
          · rw [Set.mem_Icc] at hm; nlinarith [hm.1, hm.2]
          · rw [Set.mem_Ioc] at hm; nlinarith [hm.1, hm.2]
          · rw [Set.mem_Icc] at hm; nlinarith [hm.1, hm.2]
        have htr : (lowerTriangleGram 3 x : Matrix (Fin 3) (Fin 3) ℝ).trace ≤ 24 := by
          rw [coe_lowerTriangleGram, trace_lowerTriangleMatrix_mul_transpose]
          calc ∑ ij : lowerTriangle 3, x ij ^ 2
              ≤ ∑ _ij : lowerTriangle 3, (4 : ℝ) := Finset.sum_le_sum fun ij _ ↦ hall ij
            _ = (Fintype.card (lowerTriangle 3) : ℝ) * 4 := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            _ = 24 := by
                have hcard : Fintype.card (lowerTriangle 3) = 6 := by decide
                rw [hcard]; norm_num
        have hdet_eq : (lowerTriangleGram 3 x : Matrix (Fin 3) (Fin 3) ℝ).det =
            (x i₀ * x i₁ * x i₂) ^ 2 := by
          rw [coe_lowerTriangleGram, Matrix.det_mul, Matrix.det_transpose,
            det_lowerTriangleMatrix, Fin.prod_univ_three]
          ring
        have hjac_eq : choleskyJacobianDensity 3 x =
            ENNReal.ofReal (8 * x i₀ ^ 3 * x i₁ ^ 2 * x i₂) := by
          rw [choleskyJacobianDensity_def, Fin.prod_univ_three]
          congr 1
          norm_num
          ring
        have hprod_nn : 0 ≤ 8 * x i₀ ^ 3 * x i₁ ^ 2 * x i₂ := by
          have := h0m.1; have := h1m.1; have := h2m.1
          positivity
        rw [hjac_eq, ← ENNReal.ofReal_mul hprod_nn, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hx0_ne : x i₀ ≠ 0 := by linarith [h0m.1]
        have hx1_ne : x i₁ ≠ 0 := by linarith [h1m.1]
        have hx2_ne : x i₂ ≠ 0 := h2m.1.ne'
        have hexp : Real.exp (-48) ≤
            Real.exp (-2 * (lowerTriangleGram 3 x : Matrix (Fin 3) (Fin 3) ℝ).trace) :=
          Real.exp_le_exp.mpr (by linarith)
        have hsimp : (8 * x i₀ ^ 3 * x i₁ ^ 2 * x i₂) * ((x i₀ * x i₁ * x i₂) ^ 2)⁻¹ =
            8 * x i₀ * (x i₂)⁻¹ := by
          field_simp
        rw [hdet_eq, ← mul_assoc, hsimp]
        have hx0_nn : 0 ≤ x i₀ := by linarith [h0m.1]
        have h2inv : 0 ≤ (x i₂)⁻¹ := (inv_pos.mpr h2m.1).le
        have h8x0 : 8 * (x i₂)⁻¹ ≤ 8 * x i₀ * (x i₂)⁻¹ := by
          nlinarith [h0m.1]
        calc (8 * Real.exp (-48)) * (x i₂)⁻¹ = (8 * (x i₂)⁻¹) * Real.exp (-48) := by ring
          _ ≤ (8 * x i₀ * (x i₂)⁻¹) *
                Real.exp (-2 * (lowerTriangleGram 3 x : Matrix (Fin 3) (Fin 3) ℝ).trace) :=
              mul_le_mul h8x0 hexp (Real.exp_pos (-48)).le
                (mul_nonneg (mul_nonneg (by norm_num) hx0_nn) h2inv)
      let e := Equiv.piSplitAt i₂ (fun _ : lowerTriangle 3 ↦ ℝ)
      let S_rest : Set ({j : lowerTriangle 3 // j ≠ i₂} → ℝ) :=
        Set.univ.pi fun j ↦ boxCoord j.1
      have hSrest_meas : MeasurableSet S_rest := MeasurableSet.univ_pi fun j ↦ by
        dsimp only [boxCoord]
        split_ifs <;> first | exact measurableSet_Icc | exact measurableSet_Ioc
      have hvol_rest : 0 < (volume : Measure ({j : lowerTriangle 3 // j ≠ i₂} → ℝ)) S_rest := by
        rw [volume_pi, Measure.pi_pi, pos_iff_ne_zero]
        refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
        dsimp only [boxCoord]
        split_ifs with h1 h2
        · rw [Real.volume_Icc]; norm_num
        · exfalso; exact j.2 h2
        · rw [Real.volume_Icc]; norm_num
      have hmp := measurePreserving_piSplitAt (fun _ : lowerTriangle 3 ↦ (volume : Measure ℝ)) i₂
      have hpre : e ⁻¹' (Set.Ioc (0 : ℝ) 1 ×ˢ S_rest) = S_box := by
        ext x
        simp only [Set.mem_preimage, Set.mem_prod, e, Equiv.piSplitAt_apply, S_rest, S_box,
          Set.mem_pi, Set.mem_univ, forall_true_left]
        constructor
        · rintro ⟨hx2, hxrest⟩ ij
          by_cases hij : ij = i₂
          · subst hij
            have h20 : i₂ ≠ i₀ := by decide
            have h21 : i₂ ≠ i₁ := by decide
            simpa [boxCoord, h20, h21, Set.mem_Ioc] using hx2
          · exact hxrest ⟨ij, hij⟩
        · intro hx
          refine ⟨?_, fun j ↦ hx j.1⟩
          have hm := hx i₂
          have h20 : i₂ ≠ i₀ := by decide
          have h21 : i₂ ≠ i₁ := by decide
          simpa [boxCoord, h20, h21] using hm
      have hfac : ∫⁻ x in S_box, ENNReal.ofReal (x i₂)⁻¹ =
          (volume : Measure ({j : lowerTriangle 3 // j ≠ i₂} → ℝ)) S_rest *
            ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ := by
        let F : ℝ × ({j : lowerTriangle 3 // j ≠ i₂} → ℝ) → ℝ≥0∞ := fun p ↦
          (Set.Ioc (0 : ℝ) 1 ×ˢ S_rest).indicator (fun p ↦ ENNReal.ofReal p.1⁻¹) p
        have hF_meas : Measurable F :=
          (ENNReal.measurable_ofReal.comp measurable_fst.inv).indicator
            (measurableSet_Ioc.prod hSrest_meas)
        have hcomp : (fun x : lowerTriangle 3 → ℝ ↦ F (e x)) =
            S_box.indicator (fun x ↦ ENNReal.ofReal (x i₂)⁻¹) := by
          ext x
          by_cases hx : x ∈ S_box
          · have hx' : e x ∈ Set.Ioc (0 : ℝ) 1 ×ˢ S_rest := by
              rw [← hpre] at hx; exact hx
            dsimp only [F]
            rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
            rfl
          · have hx' : e x ∉ Set.Ioc (0 : ℝ) 1 ×ˢ S_rest := by
              rw [← hpre] at hx; exact hx
            dsimp only [F]
            rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
        calc ∫⁻ x in S_box, ENNReal.ofReal (x i₂)⁻¹
            = ∫⁻ x, S_box.indicator (fun x ↦ ENNReal.ofReal (x i₂)⁻¹) x := by
              rw [lintegral_indicator hSbox_meas]
          _ = ∫⁻ x, F (e x) := by rw [← hcomp]
          _ = ∫⁻ p, F p ∂((volume : Measure ℝ).prod
                (Measure.pi fun _ : {j : lowerTriangle 3 // j ≠ i₂} ↦ (volume : Measure ℝ))) :=
              hmp.lintegral_comp hF_meas
          _ = ∫⁻ t : ℝ, ∫⁻ r : {j : lowerTriangle 3 // j ≠ i₂} → ℝ,
                F (t, r) ∂volume ∂volume := by
              rw [← volume_pi]
              exact lintegral_prod F hF_meas.aemeasurable
          _ = ∫⁻ t in Set.Ioc (0 : ℝ) 1,
                ENNReal.ofReal t⁻¹ * (volume S_rest) := by
              rw [← lintegral_indicator measurableSet_Ioc]
              refine lintegral_congr fun t ↦ ?_
              by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
              · rw [Set.indicator_of_mem ht]
                have hFt : (fun r ↦ F (t, r)) =
                    fun r ↦ S_rest.indicator (fun _ ↦ ENNReal.ofReal t⁻¹) r := by
                  ext r
                  by_cases hr : r ∈ S_rest <;> simp [F, ht, hr]
                rw [hFt, lintegral_indicator hSrest_meas, setLIntegral_const]
              · have hFt : (fun r ↦ F (t, r)) = fun _ ↦ 0 := by
                  ext r; simp [F, ht]
                rw [Set.indicator_of_notMem ht, hFt, lintegral_zero]
          _ = (volume : Measure ({j : lowerTriangle 3 // j ≠ i₂} → ℝ)) S_rest *
                ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal t⁻¹ := by
              rw [lintegral_mul_const (f := fun t : ℝ ↦ ENNReal.ofReal t⁻¹) _
                (ENNReal.measurable_ofReal.comp measurable_inv), mul_comm]
      have hSbox_top :
          ∫⁻ x in S_box, ENNReal.ofReal (8 * Real.exp (-48)) * ENNReal.ofReal (x i₂)⁻¹ = ⊤ := by
        rw [lintegral_const_mul (f := fun x : lowerTriangle 3 → ℝ ↦ ENNReal.ofReal (x i₂)⁻¹) _
          ((ENNReal.measurable_ofReal.comp measurable_inv).comp (measurable_pi_apply i₂)),
          hfac, lintegral_inv_Ioc_zero_one, ENNReal.mul_top hvol_rest.ne',
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
      exact top_le_iff.mp (hSbox_top.symm.trans_le hbox_le)
    have hfull_top :
        ∫⁻ z : EIVSpace 1 1 3 1,
          (S_A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.1 *
            S_θβ.indicator (fun _ ↦ (1 : ℝ≥0∞)) z.1.2) *
          (ENNReal.ofReal (Real.exp (-1)) * s_pd.indicator fcov z.2)
          ∂generalRefMeasure 3 1 1 1 = ⊤ := by
      let gA : Matrix (Fin 1) (Fin 1) ℝ → ℝ≥0∞ := S_A.indicator 1
      let gθβ : EuclideanSpace ℝ (ThetaBetaIndex 3 1 1) → ℝ≥0∞ := S_θβ.indicator 1
      let gcov : SymMat 3 → ℝ≥0∞ := fun cov ↦
        ENNReal.ofReal (Real.exp (-1)) * s_pd.indicator fcov cov
      have hgA_meas : Measurable gA := measurable_const.indicator hSA_meas
      have hgθβ_meas : Measurable gθβ := measurable_const.indicator hSθβ_meas
      have hgcov_meas : Measurable gcov :=
        measurable_const.mul (hfcov_meas.indicator hs_pd)
      change ∫⁻ z : EIVSpace 1 1 3 1, (gA z.1.1 * gθβ z.1.2) * gcov z.2
          ∂generalRefMeasure 3 1 1 1 = ⊤
      rw [generalRefMeasure_def, lintegral_prod
        (fun z : EIVSpace 1 1 3 1 ↦ (gA z.1.1 * gθβ z.1.2) * gcov z.2)
        (((hgA_meas.comp (measurable_fst.comp measurable_fst)).mul
          (hgθβ_meas.comp (measurable_snd.comp measurable_fst))).mul
          (hgcov_meas.comp measurable_snd)).aemeasurable]
      have hcovInt : ∫⁻ cov : SymMat 3, gcov cov ∂symmetricLebesgue 3 = ⊤ := by
        dsimp only [gcov]
        rw [lintegral_const_mul _ (hfcov_meas.indicator hs_pd),
          lintegral_indicator hs_pd, hcov_inf,
          ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.exp_pos (-1))).ne']
      have hin : ∀ x : EIVFirstCoord 1 1 3 1,
          ∫⁻ y : SymMat 3, (gA x.1 * gθβ x.2) * gcov y ∂symmetricLebesgue 3 =
            (gA x.1 * gθβ x.2) * ⊤ := fun x ↦ by
        rw [lintegral_const_mul _ hgcov_meas, hcovInt]
      simp_rw [hin]
      rw [lintegral_prod (fun x : EIVFirstCoord 1 1 3 1 ↦ (gA x.1 * gθβ x.2) * ⊤)
        (((hgA_meas.comp measurable_fst).mul (hgθβ_meas.comp measurable_snd)).mul
          measurable_const).aemeasurable]
      have hinA : ∀ A : Matrix (Fin 1) (Fin 1) ℝ,
          ∫⁻ θβ : EuclideanSpace ℝ (ThetaBetaIndex 3 1 1), (gA A * gθβ θβ) * ⊤ =
            (gA A * ⊤) *
              (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex 3 1 1))) S_θβ := fun A ↦ by
        have hfun : (fun θβ ↦ (gA A * gθβ θβ) * ⊤) = fun θβ ↦ (gA A * ⊤) * gθβ θβ := by
          ext θβ; ring
        rw [hfun, lintegral_const_mul _ hgθβ_meas, lintegral_indicator_one hSθβ_meas]
      simp_rw [hinA]
      have hfunA : (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦
          (gA A * ⊤) * (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex 3 1 1))) S_θβ) =
          fun A ↦ (⊤ * (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex 3 1 1))) S_θβ) *
            gA A := by
        ext A; ring
      rw [hfunA, lintegral_const_mul _ hgA_meas, lintegral_indicator_one hSA_meas,
        ENNReal.top_mul hvolθβ.ne', ENNReal.top_mul hvolA.ne']
    rw [generalNormalizingConst_def]
    exact top_le_iff.mp (hfull_top.symm.trans_le (lintegral_mono hpt))
  have hpost0 : generalPosterior erratum1Regression = 0 := by
    rw [generalPosterior_def, hZ, ENNReal.inv_top]
    simp
  refine ⟨hZ, hpost0, fun hprob ↦ ?_⟩
  have h1 : generalPosterior erratum1Regression Set.univ = 1 := hprob.measure_univ
  rw [hpost0, FunLike.coe_zero, Pi.zero_apply] at h1
  exact zero_ne_one h1

end Erratum1

/-! ### 2. Erratum 2 (`main.tex:1019`): Missing Inverse on `Σ_t` in Corollary 4 Step 3 -/

section Erratum2

/-- Concrete `1 × 1` `ClassicalXYRegression` instance witnessing `Erratum 2` (`main.tex:1019`). -/
def erratum2Regression : ClassicalXYRegression 1 1 1 1 where
  a₀ := 1
  B₀ := 1
  j₀ := 0
  J₀ := 1
  X := fun _ ↦ 0
  V := fun _ ↦ 1
  k := fun _ ↦ 0
  K := fun _ ↦ 1
  Y := 0
  U := fun _ ↦ 1
  Z := 0

/-- Literal Step 3 covariance formula `(B Σ Bᵀ + V_i⁻¹ + K_i⁻¹)⁻¹` written in `main.tex:1019`
(omitting `⁻¹` on `Σ`). -/
def classicalXYStep3CovLiteral {m n p q : ℕ} (P : ClassicalXYRegression m n p q)
    (νθβ : Matrix (Fin n) (Fin m) ℝ × EuclideanSpace ℝ (ThetaBetaIndex m q p))
    (cov : SymMat m) (i : Fin n) : Matrix (Fin p) (Fin p) ℝ :=
  (extractBeta νθβ.2 * (cov : Matrix (Fin m) (Fin m) ℝ) * (extractBeta νθβ.2)ᵀ +
    (P.V i)⁻¹ + (P.K i)⁻¹)⁻¹

/-- **Erratum 2 (`main.tex:1019`)**: at `m = n = p = q = 1` with SPD `Σ = 2 • 1`, `B = 1`, `V = 1`,
`K = 1`, the literal covariance `(B Σ Bᵀ + V⁻¹ + K⁻¹)⁻¹ = 1/4 • 1` differs from the true
conditional covariance `classicalXYStep3Cov = 2/5 • 1`, and yields a different Step 3 Gaussian
law. -/
theorem erratum2_classicalXYStep3Cov_literal_ne :
    let cov : SymMat 1 := ⟨(2 : ℝ) • 1, IsSelfAdjoint.smul (by simp)
      (IsSelfAdjoint.one (Matrix (Fin 1) (Fin 1) ℝ))⟩
    let θβ : EuclideanSpace ℝ (ThetaBetaIndex 1 1 1) :=
      WithLp.toLp 2 (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
    (cov : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      classicalXYStep3CovLiteral erratum2Regression (0, θβ) cov 0 = (1 / 4 : ℝ) • 1 ∧
      classicalXYStep3Cov erratum2Regression (0, θβ) cov 0 = (2 / 5 : ℝ) • 1 ∧
      classicalXYStep3CovLiteral erratum2Regression (0, θβ) cov 0 ≠
        classicalXYStep3Cov erratum2Regression (0, θβ) cov 0 ∧
      multivariateGaussian 0 (classicalXYStep3CovLiteral erratum2Regression (0, θβ) cov 0) ≠
        multivariateGaussian 0 (classicalXYStep3Cov erratum2Regression (0, θβ) cov 0) := by
  intro cov θβ
  have hcov : (cov : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hB : extractBeta θβ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext l k
    fin_cases l; fin_cases k
    simp [extractBeta_apply, θβ]
  have hlit : classicalXYStep3CovLiteral erratum2Regression (0, θβ) cov 0 = (1 / 4 : ℝ) • 1 := by
    have hV0 : erratum2Regression.V 0 = 1 := rfl
    have hK0 : erratum2Regression.K 0 = 1 := rfl
    have hcov_coe : (cov : Matrix (Fin 1) (Fin 1) ℝ) = (2 : ℝ) • 1 := rfl
    rw [classicalXYStep3CovLiteral, hB, hV0, hK0, hcov_coe]
    have hmul : (((1 : Matrix (Fin 1) (Fin 1) ℝ) * ((2 : ℝ) • 1) * 1ᵀ + 1⁻¹ + 1⁻¹) :
        Matrix (Fin 1) (Fin 1) ℝ) * ((1 / 4 : ℝ) • 1) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
      norm_num
    exact Matrix.inv_eq_right_inv hmul
  have htrue : classicalXYStep3Cov erratum2Regression (0, θβ) cov 0 = (2 / 5 : ℝ) • 1 := by
    have hV0 : erratum2Regression.V 0 = 1 := rfl
    have hK0 : erratum2Regression.K 0 = 1 := rfl
    have hcovInv : (cov : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ = (1 / 2 : ℝ) • 1 :=
      Matrix.inv_eq_right_inv (by ext i j; fin_cases i; fin_cases j; simp [cov])
    rw [classicalXYStep3Cov_def, hB, hV0, hK0, hcovInv]
    have hmul : (((1 : Matrix (Fin 1) (Fin 1) ℝ) * ((1 / 2 : ℝ) • 1) * 1ᵀ + 1⁻¹ + 1⁻¹) :
        Matrix (Fin 1) (Fin 1) ℝ) * ((2 / 5 : ℝ) • 1) = 1 := by
      ext i j
      fin_cases i; fin_cases j
      simp
      norm_num
    exact Matrix.inv_eq_right_inv hmul
  have hne : classicalXYStep3CovLiteral erratum2Regression (0, θβ) cov 0 ≠
      classicalXYStep3Cov erratum2Regression (0, θβ) cov 0 := by
    rw [hlit, htrue]
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) h
    simp at h00
    norm_num at h00
  have hlaw :
      multivariateGaussian 0 (classicalXYStep3CovLiteral erratum2Regression (0, θβ) cov 0) ≠
        multivariateGaussian 0 (classicalXYStep3Cov erratum2Regression (0, θβ) cov 0) := by
    rw [hlit, htrue]
    intro h
    have hpd1 : ((1 / 4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    have hpd2 : ((2 / 5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef :=
      Matrix.PosDef.one.smul (by norm_num)
    have hcov_eq := congrArg covMatrix h
    rw [covMatrix_multivariateGaussian 0 hpd1.posSemidef,
      covMatrix_multivariateGaussian 0 hpd2.posSemidef] at hcov_eq
    have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) hcov_eq
    simp at h00
    norm_num at h00
  exact ⟨hcov, hlit, htrue, hne, hlaw⟩

end Erratum2

/-! ### 3. Erratum 3 (`main.tex:899, 1001, 258`): XY Step 2 Dimension and Kronecker Ordering -/

section Erratum3

/-- **Erratum 3a (`main.tex:899, 1001`)**: the latent-plus-regression vector `(ν_t, θ_t, β_t)^T`
in Section 2.2 Step 2 lives in dimension `m * (n + q + p)`, strictly larger than `p + q` whenever
`1 ≤ m` and `1 ≤ n`; at `(m, n, p, q) = (1, 1, 1, 1)`, `Fintype.card (XYThetaBetaIndex 1 1 1 1)`
equals `3`, not `2`. -/
theorem erratum3_xyStep2_dim :
    (∀ m n p q : ℕ, Fintype.card (XYThetaBetaIndex m n q p) = m * (n + q + p)) ∧
      (∀ m n p q : ℕ, 1 ≤ m → 1 ≤ n → p + q < Fintype.card (XYThetaBetaIndex m n q p)) ∧
      Fintype.card (XYThetaBetaIndex 1 1 1 1) = 3 ∧
      Fintype.card (XYThetaBetaIndex 1 1 1 1) ≠ 1 + 1 := by
  have hcard : ∀ m n p q : ℕ, Fintype.card (XYThetaBetaIndex m n q p) = m * (n + q + p) := by
    intro m n p q
    change Fintype.card ((Fin m × Fin n) ⊕ ((Fin m × Fin q) ⊕ (Fin m × Fin p))) = m * (n + q + p)
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  refine ⟨hcard, fun m n p q hm hn ↦ ?_, by rw [hcard], by rw [hcard]; decide⟩
  rw [hcard]
  have h1 : n + q + p ≤ m * (n + q + p) := Nat.le_mul_of_pos_left _ hm
  omega

/-- **Erratum 3b (`main.tex:258, 265`)**: when `m = 2, n = 1, p = 1, q = 1, a₀ = 2`, the stacked
vector `θβ = (θ, β)^T = ((1, 0), (1, 0))` (so `Θ = [1, 0]`, `B = [1, 0]`) has true likelihood
quadratic form `((M Θ + A B)ᵀ (M Θ + A B) Σ⁻¹).trace = 9` for `M = 1, A = 2, Σ = I₂`. Conjugating
`Σ⁻¹ ⊗ [M, A]ᵀ [M, A]` by `vecStackEquiv 2 1 1` (`step2Gram`) reproduces `9`, whereas indexing
`Σ⁻¹ ⊗ [M, A]ᵀ [M, A]` directly in stacked block order yields `2 ≠ 9`. -/
theorem erratum3_step2_kronecker_perm :
    let P : GeneralEIVRegression 2 1 1 1 :=
      { a₀ := 2, B₀ := 1, c₀ := 0, C₀ := 1, d := fun _ ↦ 0, D := fun _ ↦ 1, R := 0, M := 1 }
    let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    let cov : SymMat 2 := ⟨1, IsSelfAdjoint.one (Matrix (Fin 2) (Fin 2) ℝ)⟩
    let θβ : EuclideanSpace ℝ (ThetaBetaIndex 2 1 1) :=
      WithLp.toLp 2 (Sum.elim (fun p ↦ if p.1 = 0 then 1 else 0)
        (fun p ↦ if p.1 = 0 then 1 else 0))
    let unperm : ThetaBetaIndex 2 1 1 ≃ Fin 2 × (Fin 1 ⊕ Fin 1) :=
      { toFun := fun u ↦ match u with
          | Sum.inl (k, j) => if k = 0 then (0, Sum.inl j) else (0, Sum.inr j)
          | Sum.inr (k, l) => if k = 0 then (1, Sum.inl l) else (1, Sum.inr l)
        invFun := fun p ↦ match p with
          | (0, Sum.inl j) => Sum.inl (0, j)
          | (0, Sum.inr j) => Sum.inl (1, j)
          | (1, Sum.inl l) => Sum.inr (0, l)
          | (1, Sum.inr l) => Sum.inr (1, l)
        left_inv := fun u ↦ by rcases u with ⟨k, j⟩ | ⟨k, l⟩ <;> fin_cases k <;> rfl
        right_inv := fun p ↦ by
          rcases p with ⟨k, j | l⟩ <;> fin_cases k <;> rfl }
    let rawKron := (cov : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ ⊗ₖ ((designMat P A)ᵀ * designMat P A)
    let unpermMat := rawKron.submatrix unperm unperm
    θβ.ofLp ⬝ᵥ step2Gram P A cov *ᵥ θβ.ofLp = 9 ∧
      ((P.M * extractTheta θβ + A * extractBeta θβ)ᵀ *
        (P.M * extractTheta θβ + A * extractBeta θβ) *
        (cov : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).trace = 9 ∧
      θβ.ofLp ⬝ᵥ unpermMat *ᵥ θβ.ofLp = 2 ∧
      θβ.ofLp ⬝ᵥ unpermMat *ᵥ θβ.ofLp ≠ θβ.ofLp ⬝ᵥ step2Gram P A cov *ᵥ θβ.ofLp := by
  intro P A cov θβ unperm rawKron unpermMat
  have hstep2 : θβ.ofLp ⬝ᵥ step2Gram P A cov *ᵥ θβ.ofLp = 9 := by
    simp only [step2Gram_def, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply, designMat_def, Matrix.fromCols,
      θβ, P, A, cov]
    norm_num [vecStackEquiv_inl, vecStackEquiv_inr]
  have hlik : ((P.M * extractTheta θβ + A * extractBeta θβ)ᵀ *
      (P.M * extractTheta θβ + A * extractBeta θβ) *
      (cov : Matrix (Fin 2) (Fin 2) ℝ)⁻¹).trace = 9 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.add_apply, Fin.sum_univ_two, Fin.sum_univ_one, extractTheta_apply,
      extractBeta_apply, θβ, P, A, cov]
    norm_num
  have hunperm : θβ.ofLp ⬝ᵥ unpermMat *ᵥ θβ.ofLp = 2 := by
    simp only [unpermMat, rawKron, dotProduct, Matrix.mulVec, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_one, Matrix.mul_apply, Matrix.transpose_apply, designMat_def, Matrix.fromCols,
      θβ, P, A, cov, unperm]
    norm_num
  refine ⟨hstep2, hlik, hunperm, ?_⟩
  rw [hunperm, hstep2]
  norm_num

end Erratum3

/-! ### 4. Erratum 4 (`main.tex:642, 649, 654`): Proof Transposition & Wishart Factor -/

section Erratum4

/-- **Erratum 4a (`main.tex:642, 649`)**: in the proof of Theorem 1, `main.tex:642, 649` writes
`(R - M Θ₀ - A₀ B₀)(R - M Θ₀ - A₀ B₀)ᵀ + B₀` instead of `Eᵀ E + B₀`. On a concrete
`GeneralEIVRegression 2 2 1 1` instance (`n = m = 2, a₀ = 2, B₀ = 1, C₀ = 1, D_i = 1, R = e₀ e₁ᵀ`)
satisfying all standing hypotheses, the residual `E = generalResidual P 0 0` satisfies
`E * Eᵀ + P.B₀ ≠ Eᵀ * E + P.B₀` (and when `n ≠ m`, `E * Eᵀ` has dimension `n × n` rather than
`m × m`). -/
theorem erratum4_transpose_mismatch :
    let P : GeneralEIVRegression 2 2 1 1 :=
      { a₀ := 2, B₀ := 1, c₀ := 0, C₀ := 1, d := fun _ ↦ 0, D := fun _ ↦ 1,
        R := Matrix.single 0 1 1, M := 0 }
    let E : Matrix (Fin 2) (Fin 2) ℝ := generalResidual P 0 0
    (2 : ℝ) ≤ P.a₀ ∧ P.B₀.PosDef ∧ P.C₀.PosDef ∧ (∀ i, (P.D i).PosDef) ∧
      E * Eᵀ + P.B₀ ≠ Eᵀ * E + P.B₀ := by
  intro P E
  refine ⟨by norm_num [P], by simp [P, Matrix.PosDef.one], by simp [P, Matrix.PosDef.one],
    fun _ ↦ by simp [P, Matrix.PosDef.one], fun h ↦ ?_⟩
  have hE : E = Matrix.single 0 1 1 := by
    ext i j
    simp [E, generalResidual_def, P]
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
  rw [hE] at h00
  simp only [P, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
    Fin.sum_univ_two, Matrix.single_apply] at h00
  norm_num at h00

/-- Concrete `2 × 2` parameter bundle (`m = 2, n = 1, p = 1, q = 1, a₀ = 2`) with diagonal SPD
`B₀ = diag(1, 10)` witnessing `Erratum 4b` (`main.tex:654`). -/
def erratum4Regression : GeneralEIVRegression 2 1 1 1 where
  a₀ := 2
  B₀ := Matrix.diagonal ![1, 10]
  c₀ := 0
  C₀ := 1
  d := fun _ ↦ 0
  D := fun _ ↦ 1
  R := 0
  M := 0

/-- **Erratum 4b (`main.tex:654`)**: with `m = 2, n = 1, a₀ = 2` (`ν = n + a₀ = 3`) and SPD
`B₀ = diag(1, 10)`, at `x = (0, 0)` the Step 1 scale is `S = B₀`, and the exact Wishart
second-moment trace expectation `ν tr(S⁻¹)² + ν(ν+1) tr(S⁻²) = 15.75` strictly exceeds the bound
`ν(ν+1) tr(B₀⁻¹)² = 14.52` written in `main.tex:654` (requiring the repaired factor
`ν(ν+2) tr(B₀⁻¹)² = 18.15`). -/
theorem erratum4_wishart_second_moment_coeff :
    let x : EIVFirstCoord 1 1 2 1 := (0, 0)
    let S : Matrix (Fin 2) (Fin 2) ℝ := step1Scale erratum4Regression x
    erratum4Regression.B₀.PosDef ∧
      (2 : ℝ) - 1 < (1 : ℝ) + erratum4Regression.a₀ ∧
      S = erratum4Regression.B₀ ∧
      ((1 : ℝ) + erratum4Regression.a₀) * ((1 : ℝ) + erratum4Regression.a₀ + 1) *
          (erratum4Regression.B₀⁻¹).trace ^ 2 <
        ∫ W : SymMat 2,
          ((W : Matrix (Fin 2) (Fin 2) ℝ) * (W : Matrix (Fin 2) (Fin 2) ℝ)).trace
            ∂nonsingularWishartMeasure ((1 : ℝ) + erratum4Regression.a₀) S⁻¹ := by
  intro x S
  have hB₀ : erratum4Regression.B₀.PosDef := by
    rw [erratum4Regression, Matrix.posDef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num
  have ha₀ : (2 : ℝ) - 1 < (1 : ℝ) + erratum4Regression.a₀ := by norm_num [erratum4Regression]
  have hS_eq : S = erratum4Regression.B₀ := by
    dsimp only [S]
    rw [step1Scale_def]
    have hres : generalResidual erratum4Regression x.1 x.2 = 0 := by
      ext i k
      simp [x, generalResidual_def, erratum4Regression]
    rw [hres, Matrix.transpose_zero, Matrix.zero_mul, zero_add]
  have hB₀_inv : erratum4Regression.B₀⁻¹ = Matrix.diagonal ![1, (1 / 10 : ℝ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [erratum4Regression]
  have htr1 : (erratum4Regression.B₀⁻¹).trace = 11 / 10 := by
    rw [hB₀_inv]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have htr2 : (erratum4Regression.B₀⁻¹ * erratum4Regression.B₀⁻¹).trace = 101 / 100 := by
    rw [hB₀_inv]
    simp [Matrix.trace, Fin.sum_univ_two]
    norm_num
  have hW := integral_trace_sq_nonsingularWishartMeasure (p := 2)
    (n := (1 : ℝ) + erratum4Regression.a₀) (S := S⁻¹) (hS := (hS_eq ▸ hB₀).inv) (hn := ha₀)
  refine ⟨hB₀, ha₀, hS_eq, ?_⟩
  rw [hW, hS_eq, htr1, htr2]
  norm_num [erratum4Regression]

end Erratum4

end Papers.arxiv_2209_08301
