module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.FlipRandomization
public import Papers.arxiv_2206_02455.KnownFlipLowerThm2
public import Papers.arxiv_2206_02455.KnownFlipUpperThm1

/-!
# Known-Flip Minimax Upper Bounds and Remark 1

Unconditional `k = 1` PCA bounds, local minimax risk upper bounds across low- and high-dimensional
regimes, Remark 1 (`δ ≤ 1 / n`), and global minimax upper bounds for *Mean Estimation in
High-Dimensional Binary Markov Gaussian Mixture Models* (`arXiv:2206.02455`) under standard Lean
axioms, building on `FlipRandomization`:

1. **Unconditional `k = 1` PCA bound**: `integral_signLoss_pcaEstimator_one_le` for all
   `δ ∈ [0, 1]` and `θ ≠ 0` (using `gainSecondMoment 1 δ = 1`, where block-gain variance vanishes).
2. **Local and global minimax upper bounds**: `localMinimaxRisk_le_lowDim` (`d ≤ δ * n`),
   `localMinimaxRisk_le_highDim` (`δ * n ≤ d`), `remark1_localMinimaxRisk_le_glm` (`δ ≤ 1 / n`),
   `globalMinimaxRisk_highFlip_le_betaRate` (`1 / 16 ≤ δ ≤ 1 / 2`), `globalMinimaxRisk_le_betaRate`
   (`t ≤ √(δ * d)`), and `globalMinimaxRisk_one_le_betaRate` (`1 ≤ δ * d`).

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section 1.1 and Eq. `\eqref{eq: minimax loss at low dimension Markov contribution statement}`:
    `localMinimaxRisk_le_lowDim`, `localMinimaxRisk_le_highDim`, `globalMinimaxRisk_le_betaRate`,
    `globalMinimaxRisk_one_le_betaRate`.
  - Section 1.1 data-processing argument and Appendix A.1, Remark
    `\ref{rk:remark-delta-at-least-1-over-n}`: `remark1_localMinimaxRisk_le_glm`.

## Formalization Notes

None for the minimax upper bounds and Remark 1 formalized in this module.
-/

public section

open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2206_02455

private lemma localMinimaxRisk_eq (n d : ℕ) (δ t : ℝ) :
    localMinimaxRisk n d δ t = (localMinimaxERisk n d δ t).toReal := rfl

private lemma globalMinimaxRisk_eq (n d : ℕ) (δ t : ℝ) :
    globalMinimaxRisk n d δ t =
      (⨅ (κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (_ : IsMarkovKernel κ),
        ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ ≤ t},
          ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x))
            ∂(gaussianMarkovMeasure n d δ θ.1)).toReal := rfl

/-! ### 1. Unconditional `k = 1` PCA Expectation Bound -/

section PcaOneBlock

private lemma norm_pcaEstimator_one_sq_le {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (X : Fin (1 * n) → EuclideanSpace ℝ (Fin d)) :
    ‖pcaEstimator 1 n δ X‖ ^ 2 ≤
      |maxEigenval (empBlockCov 1 n X) - (gainSecondMoment 1 δ * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| +
        ‖θ‖ ^ 2 := by
  have hξ : gainSecondMoment 1 δ = 1 := gainSecondMoment_one δ
  rw [norm_pcaEstimator_sq_eq hd (by rw [hξ]; exact zero_lt_one) X, hξ, div_one]
  refine max_le ?_ (by positivity)
  have h1 := le_abs_self
    (maxEigenval (empBlockCov 1 n X) - (1 * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹))
  linarith

private lemma abs_norm_pcaEstimator_one_sub_le {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0)
    (X : Fin (1 * n) → EuclideanSpace ℝ (Fin d)) :
    |‖pcaEstimator 1 n δ X‖ - ‖θ‖| ≤
      |maxEigenval (empBlockCov 1 n X) - (gainSecondMoment 1 δ * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| /
        ‖θ‖ := by
  have hξ : gainSecondMoment 1 δ = 1 := gainSecondMoment_one δ
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hsum_pos : 0 < ‖pcaEstimator 1 n δ X‖ + ‖θ‖ := by
    linarith [norm_nonneg (pcaEstimator 1 n δ X)]
  have hdiff : |‖pcaEstimator 1 n δ X‖ - ‖θ‖| =
      |‖pcaEstimator 1 n δ X‖ ^ 2 - ‖θ‖ ^ 2| / (‖pcaEstimator 1 n δ X‖ + ‖θ‖) := by
    have hsq : ‖pcaEstimator 1 n δ X‖ ^ 2 - ‖θ‖ ^ 2 =
        (‖pcaEstimator 1 n δ X‖ - ‖θ‖) * (‖pcaEstimator 1 n δ X‖ + ‖θ‖) := by ring
    rw [hsq, abs_mul, abs_of_pos hsum_pos, mul_div_cancel_right₀ _ hsum_pos.ne']
  rw [hdiff, norm_pcaEstimator_sq_eq hd (by rw [hξ]; exact zero_lt_one) X, hξ, div_one]
  have hnum : |max (maxEigenval (empBlockCov 1 n X) - ((1 : ℕ) : ℝ)⁻¹) 0 - ‖θ‖ ^ 2| ≤
      |maxEigenval (empBlockCov 1 n X) - (1 * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| := by
    rw [abs_le]
    rcases le_total (maxEigenval (empBlockCov 1 n X) - ((1 : ℕ) : ℝ)⁻¹) 0 with hle | hge
    · rw [max_eq_right hle]
      have h1 : -(maxEigenval (empBlockCov 1 n X) - (1 * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)) ≤
          |maxEigenval (empBlockCov 1 n X) - (1 * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| := neg_le_abs _
      constructor <;> linarith [abs_nonneg
        (maxEigenval (empBlockCov 1 n X) - (1 * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)), sq_nonneg ‖θ‖]
    · rw [max_eq_left hge]
      have hid : maxEigenval (empBlockCov 1 n X) - ((1 : ℕ) : ℝ)⁻¹ - ‖θ‖ ^ 2 =
          maxEigenval (empBlockCov 1 n X) - (1 * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹) := by ring
      rw [hid]
      exact ⟨neg_abs_le _, le_abs_self _⟩
  exact (div_le_div_of_nonneg_left (abs_nonneg _) hθ_pos
    (by linarith [norm_nonneg (pcaEstimator 1 n δ X)])).trans
    (div_le_div_of_nonneg_right hnum hθ_pos.le)

private lemma integrable_norm_pcaEstimator_one_sq {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖pcaEstimator 1 n δ x‖ ^ 2) (gaussianMarkovMeasure (1 * n) d δ θ) := by
  have hm : Measurable (fun x : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
      ‖pcaEstimator 1 n δ x‖ ^ 2) :=
    (measurable_norm.comp (measurable_pcaEstimator δ)).pow_const 2
  rw [gaussianMarkovMeasure_def,
    integrable_map_measure hm.aestronglyMeasurable (measurable_gaussianMarkovSample θ).aemeasurable]
  have hint_err := integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := n) zero_lt_one δ θ
  refine Integrable.mono' (hint_err.add (integrable_const (‖θ‖ ^ 2)))
    (hm.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable (ae_of_all _ fun sz ↦ ?_)
  dsimp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_pcaEstimator_one_sq_le hd δ θ (gaussianMarkovSample θ sz)
  have h2 : |maxEigenval (empBlockCov 1 n (gaussianMarkovSample θ sz)) -
      (gainSecondMoment 1 δ * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| ≤
      ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ := by
    rw [← maxEigenval_popBlockCov hd 1 δ θ]
    exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov 1 n _)
      (isHermitian_popBlockCov 1 δ θ)
  linarith

private lemma integrable_norm_pcaEstimator_one {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ ‖pcaEstimator 1 n δ x‖) (gaussianMarkovMeasure (1 * n) d δ θ) := by
  have hm : Measurable (fun x : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
      ‖pcaEstimator 1 n δ x‖) := measurable_norm.comp (measurable_pcaEstimator δ)
  refine Integrable.mono'
    ((integrable_norm_pcaEstimator_one_sq hd δ θ).add (integrable_const (1 : ℝ)))
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  nlinarith [sq_nonneg (‖pcaEstimator 1 n δ x‖ - 1)]

private lemma integrable_signLoss_pcaEstimator_one {d n : ℕ} (hd : 1 ≤ d) (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ signLoss (pcaEstimator 1 n δ x) θ)
      (gaussianMarkovMeasure (1 * n) d δ θ) := by
  have hm : Measurable (fun x : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
      signLoss (pcaEstimator 1 n δ x) θ) := by
    simp only [signLoss_def]
    exact (measurable_norm.comp ((measurable_pcaEstimator δ).sub measurable_const)).min
      (measurable_norm.comp ((measurable_pcaEstimator δ).add measurable_const))
  refine Integrable.mono'
    ((integrable_norm_pcaEstimator_one hd δ θ).add (integrable_const ‖θ‖))
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (signLoss_nonneg _ _)]
  exact signLoss_le_add_norm _ _

private lemma integral_opNorm_empBlockCov_one_sub_le {d n : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (δ : ℝ) (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ sz, ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖
        ∂(gaussianMarkovJointMeasure (1 * n) d δ) ≤
      2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ + 13 * Real.sqrt ((d : ℝ) / n) +
        10 * ((d : ℝ) / n) := by
  let P := gaussianMarkovJointMeasure (1 * n) d δ
  let g2 : (Fin (1 * n + 1) → Bool) × (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ 2 * ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
      (blockSignGain 1 n sz.1 i) • blockNoiseAvg 1 n sz.2 i‖ * ‖θ‖
  let g3 : (Fin (1 * n + 1) → Bool) × (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
      Matrix.vecMulVec (blockNoiseAvg 1 n sz.2 i).ofLp (blockNoiseAvg 1 n sz.2 i).ofLp -
        (((1 : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖
  have hg3_int : Integrable g3 P := by
    have h0 := integrable_opNorm_empBlockCov_sub_popBlockCov (d := d) (ℓ := n) zero_lt_one δ 0
    have heq : ∀ sz : (Fin (1 * n + 1) → Bool) × (Fin (1 * n) → EuclideanSpace ℝ (Fin d)),
        ‖empBlockCov 1 n (gaussianMarkovSample 0 sz) - popBlockCov 1 δ 0‖ = g3 sz := fun sz ↦ by
      congr 1; ext a b
      simp [empBlockCov_def, popBlockCov_eq_vecMulVec, blockSampleAvg_gaussianMarkovSample]
    simp_rw [heq] at h0; exact h0
  have hcross_int : Integrable (fun sz : (Fin (1 * n + 1) → Bool) ×
      (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ↦
      ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
        (blockSignGain 1 n sz.1 i) • blockNoiseAvg 1 n sz.2 i‖) P := by
    have hdom : Integrable (fun sz : (Fin (1 * n + 1) → Bool) ×
        (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ↦
        (n : ℝ)⁻¹ * ∑ i : Fin n, ‖sz.2 (blockIndex (k := 1) (ℓ := n) i 0)‖) P :=
      (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_norm_sq_stdGaussian_eval δ (blockIndex (k := 1) (ℓ := n) i 0)).const_mul _
    have hm : Measurable (fun sz : (Fin (1 * n + 1) → Bool) ×
        (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ↦
        ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
          (blockSignGain 1 n sz.1 i) • blockNoiseAvg 1 n sz.2 i‖) := by
      have hsum : Measurable (fun sz : (Fin (1 * n + 1) → Bool) ×
          (Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ↦
          ∑ i : Fin n, (blockSignGain 1 n sz.1 i) • blockNoiseAvg 1 n sz.2 i) :=
        Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦
          ((measurable_blockSignGain 1 n i).comp measurable_fst).smul
            ((measurable_blockNoiseAvg i).comp measurable_snd)
      exact measurable_norm.comp (hsum.const_smul ((n : ℝ)⁻¹))
    refine Integrable.mono' hdom hm.aestronglyMeasurable (ae_of_all _ fun sz ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_))
      (by positivity)
    rw [norm_smul, Real.norm_eq_abs, blockNoiseAvg_def, Fin.sum_univ_one, Nat.cast_one, inv_one,
      one_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_blockSignGain_le_one sz.1 i)
  have hg2_int : Integrable g2 P := (hcross_int.const_mul 2).mul_const ‖θ‖
  have hpt : ∀ sz : (Fin (1 * n + 1) → Bool) × (Fin (1 * n) → EuclideanSpace ℝ (Fin d)),
      ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ ≤ g2 sz + g3 sz := by
    intro sz
    have h0 := l2_opNorm_empBlockCov_sub_popBlockCov_le 1 n δ θ sz
    have hgain1 : ((n : ℝ)⁻¹) * ∑ i : Fin n, (blockSignGain 1 n sz.1 i) ^ 2 = 1 := by
      have hsq1 : ∀ i : Fin n, (blockSignGain 1 n sz.1 i) ^ 2 = 1 := fun i ↦ by
        rw [blockSignGain_def, Fin.sum_univ_one, Nat.cast_one, inv_one, one_mul, signVal_sq]
      simp_rw [hsq1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
    rw [hgain1, gainSecondMoment_one δ, sub_self, abs_zero, zero_mul, zero_add] at h0
    exact h0
  have hmono := integral_mono
    (integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := n) zero_lt_one δ θ)
    (hg2_int.add hg3_int) hpt
  change ∫ sz, ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ ∂P ≤
    ∫ sz, (g2 sz + g3 sz) ∂P at hmono
  rw [integral_add hg2_int hg3_int] at hmono
  have hi2 : ∫ sz, g2 sz ∂P ≤ 2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ := by
    have heq : ∫ sz, g2 sz ∂P =
        2 * (∫ sz, ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
          (blockSignGain 1 n sz.1 i) • blockNoiseAvg 1 n sz.2 i‖ ∂P) * ‖θ‖ := by
      dsimp only [g2]; rw [integral_mul_const, integral_const_mul]
    rw [heq]
    have hc := integral_norm_empCross_le (d := d) (k := 1) (ℓ := n) zero_lt_one hn δ
    simp only [Nat.cast_one, one_mul] at hc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc zero_le_two) (norm_nonneg θ)
  have hi3 : ∫ sz, g3 sz ∂P ≤ 13 * Real.sqrt ((d : ℝ) / n) + 10 * ((d : ℝ) / n) := by
    have heq : ∫ sz, g3 sz ∂P =
        ∫ z, ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
          Matrix.vecMulVec (blockNoiseAvg 1 n z i).ofLp (blockNoiseAvg 1 n z i).ofLp -
            (((1 : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖
          ∂(stdGaussianNoiseMeasure (1 * n) d) := by
      dsimp only [P, g3]; rw [gaussianMarkovJointMeasure_def]
      have hsnd : stdGaussianNoiseMeasure (1 * n) d =
          ((markovSignMeasure (1 * n) δ).prod (stdGaussianNoiseMeasure (1 * n) d)).map
            Prod.snd := by
        rw [Measure.map_snd_prod, measure_univ, one_smul]
      conv_rhs => rw [hsnd]
      have hm_z : Measurable (fun z : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
          ‖((n : ℝ)⁻¹) • ∑ i : Fin n,
            Matrix.vecMulVec (blockNoiseAvg 1 n z i).ofLp (blockNoiseAvg 1 n z i).ofLp -
              (((1 : ℕ) : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖) := by
        have hsum : Measurable (fun z : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
            ∑ i : Fin n,
              Matrix.vecMulVec (blockNoiseAvg 1 n z i).ofLp
                (blockNoiseAvg 1 n z i).ofLp) := by
          refine Finset.measurable_sum (Finset.univ : Finset (Fin n)) fun i _ ↦ ?_
          refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
          have hc (m : Fin d) : Measurable (fun z : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
              (blockNoiseAvg 1 n z i).ofLp m) :=
            (EuclideanSpace.proj m).continuous.measurable.comp (measurable_blockNoiseAvg i)
          exact (hc r).mul (hc c)
        exact measurable_norm.comp ((hsum.const_smul ((n : ℝ)⁻¹)).sub measurable_const)
      exact (integral_map measurable_snd.aemeasurable hm_z.aestronglyMeasurable).symm
    rw [heq]
    have hn_bd := integral_opNorm_empNoise_sub_le (d := d) (k := 1) (ℓ := n) zero_lt_one hn hd
    simp only [Nat.cast_one, one_mul, mul_one] at hn_bd
    linarith [show 10 * (d : ℝ) / (n : ℝ) = 10 * ((d : ℝ) / n) by ring]
  exact (hmono.trans (add_le_add hi2 hi3)).trans_eq (by ring)

/-- Unconditional `k = 1` PCA expectation bound for all `δ ∈ [0, 1]` and `θ ≠ 0`:
since `gainSecondMoment 1 δ = 1` and `(blockSignGain 1 n s i)^2 = 1` identically, the
block-gain variance term vanishes. -/
theorem integral_signLoss_pcaEstimator_one_le {d n : ℕ} (hn : 0 < n) (hd : 1 ≤ d)
    (δ : ℝ) {θ : EuclideanSpace ℝ (Fin d)} (hθ : θ ≠ 0) :
    ∫ x, signLoss (pcaEstimator 1 n δ x) θ ∂(gaussianMarkovMeasure (1 * n) d δ θ) ≤
      20 * Real.sqrt ((d : ℝ) / n) + (130 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) +
        (100 / ‖θ‖) * ((d : ℝ) / n) := by
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hm : Measurable (fun x : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
      signLoss (pcaEstimator 1 n δ x) θ) := by
    simp only [signLoss_def]
    exact (measurable_norm.comp ((measurable_pcaEstimator δ).sub measurable_const)).min
      (measurable_norm.comp ((measurable_pcaEstimator δ).add measurable_const))
  rw [gaussianMarkovMeasure_def,
    integral_map (measurable_gaussianMarkovSample θ).aemeasurable hm.aestronglyMeasurable]
  have hint_lhs : Integrable (fun sz ↦
      signLoss (pcaEstimator 1 n δ (gaussianMarkovSample θ sz)) θ)
      (gaussianMarkovJointMeasure (1 * n) d δ) :=
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_gaussianMarkovSample θ).aemeasurable).mp
      (integrable_signLoss_pcaEstimator_one hd δ θ)
  have hint_err := integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := n) zero_lt_one δ θ
  have hpt : ∀ sz : (Fin (1 * n + 1) → Bool) × (Fin (1 * n) → EuclideanSpace ℝ (Fin d)),
      signLoss (pcaEstimator 1 n δ (gaussianMarkovSample θ sz)) θ ≤
        (5 / ‖θ‖) * ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ := by
    intro sz
    have h1 := signLoss_pcaEstimator_le hd δ θ (gaussianMarkovSample θ sz)
    have h2 := abs_norm_pcaEstimator_one_sub_le hd δ hθ (gaussianMarkovSample θ sz)
    have hev : |maxEigenval (empBlockCov 1 n (gaussianMarkovSample θ sz)) -
        (gainSecondMoment 1 δ * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| ≤
        ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ := by
      rw [← maxEigenval_popBlockCov hd 1 δ θ]
      exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov 1 n _)
        (isHermitian_popBlockCov 1 δ θ)
    have h3 := signLoss_maxEigenvec_popBlockCov_le (k := 1) hd δ hθ
      (by rw [gainSecondMoment_one]; exact zero_lt_one)
      (isHermitian_empBlockCov 1 n (gaussianMarkovSample θ sz))
    rw [gainSecondMoment_one, one_mul (‖θ‖ ^ 2)] at h3
    have hnorm_le : |‖pcaEstimator 1 n δ (gaussianMarkovSample θ sz)‖ - ‖θ‖| ≤
        (1 / ‖θ‖) * ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ :=
      h2.trans ((div_le_div_of_nonneg_right hev hθ_pos.le).trans_eq (by ring))
    have hdir_le : ‖θ‖ * signLoss (maxEigenvec (empBlockCov 1 n (gaussianMarkovSample θ sz)))
        (‖θ‖⁻¹ • θ) ≤
        (4 / ‖θ‖) * ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ := by
      refine (mul_le_mul_of_nonneg_left h3 hθ_pos.le).trans_eq ?_
      field_simp [hθ_pos.ne']
    calc signLoss (pcaEstimator 1 n δ (gaussianMarkovSample θ sz)) θ
        ≤ |‖pcaEstimator 1 n δ (gaussianMarkovSample θ sz)‖ - ‖θ‖| +
          ‖θ‖ * signLoss (maxEigenvec (empBlockCov 1 n (gaussianMarkovSample θ sz)))
            (‖θ‖⁻¹ • θ) := h1
      _ ≤ (1 / ‖θ‖) * ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ +
          (4 / ‖θ‖) * ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ :=
          add_le_add hnorm_le hdir_le
      _ = (5 / ‖θ‖) * ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖ := by
          ring
  have hmono : ∫ sz, signLoss (pcaEstimator 1 n δ (gaussianMarkovSample θ sz)) θ
        ∂(gaussianMarkovJointMeasure (1 * n) d δ) ≤
      (5 / ‖θ‖) * ∫ sz, ‖empBlockCov 1 n (gaussianMarkovSample θ sz) - popBlockCov 1 δ θ‖
        ∂(gaussianMarkovJointMeasure (1 * n) d δ) := by
    rw [← integral_const_mul]
    exact integral_mono hint_lhs (hint_err.const_mul _) hpt
  have hop := integral_opNorm_empBlockCov_one_sub_le hn hd δ θ
  have h5 : (5 / ‖θ‖) * (2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ + 13 * Real.sqrt ((d : ℝ) / n) +
      10 * ((d : ℝ) / n)) =
      10 * Real.sqrt ((d : ℝ) / n) + (65 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) +
        (50 / ‖θ‖) * ((d : ℝ) / n) := by
    field_simp [hθ_pos.ne']; ring
  calc ∫ sz, signLoss (pcaEstimator 1 n δ (gaussianMarkovSample θ sz)) θ
        ∂(gaussianMarkovJointMeasure (1 * n) d δ)
      ≤ (5 / ‖θ‖) * (2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ + 13 * Real.sqrt ((d : ℝ) / n) +
          10 * ((d : ℝ) / n)) :=
        hmono.trans (mul_le_mul_of_nonneg_left hop (by positivity))
    _ = 10 * Real.sqrt ((d : ℝ) / n) + (65 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) +
          (50 / ‖θ‖) * ((d : ℝ) / n) := h5
    _ ≤ 20 * Real.sqrt ((d : ℝ) / n) + (130 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) +
          (100 / ‖θ‖) * ((d : ℝ) / n) := by gcongr <;> norm_num

end PcaOneBlock

/-! ### 2. Local and Global Minimax Upper Bounds and Remark 1 -/

section MinimaxUpperBounds

private lemma div_le_sqrt_div {a b : ℕ} (hab : a ≤ b) :
    (a : ℝ) / b ≤ Real.sqrt ((a : ℝ) / b) := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · have hx0 : 0 ≤ (a : ℝ) / b := by positivity
    have hx1 : (a : ℝ) / b ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hab) (by positivity)
    exact Real.le_sqrt_of_sq_le (by nlinarith)

private lemma betaRate_le_one {n d : ℕ} (hdn : d ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    betaRate n d δ ≤ 1 := by
  rw [betaRate_def]
  refine max_le (Real.sqrt_le_one.mpr ?_) (Real.rpow_le_one (by positivity) ?_ (by norm_num))
  · exact div_le_one_of_le₀ (by exact_mod_cast hdn) (Nat.cast_nonneg n)
  · have h1 : (d : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hdn) (Nat.cast_nonneg n)
    rw [mul_div_assoc]
    exact (mul_le_mul hδ1 h1 (by positivity) zero_le_one).trans_eq (mul_one 1)

private lemma betaRate_mono_n_half {n m d : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hm : (n : ℝ) ≤ 2 * m) (hm_pos : 0 < m) :
    betaRate m d δ ≤ Real.sqrt 2 * betaRate n d δ := by
  have hm_r : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_m : (d : ℝ) / m ≤ 2 * ((d : ℝ) / n) := by
    rw [div_le_iff₀ hm_r]
    calc (d : ℝ) = ((d : ℝ) / n) * n := by field_simp [hn_r.ne']
      _ ≤ ((d : ℝ) / n) * (2 * m) := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = 2 * ((d : ℝ) / n) * m := by ring
  have h1 : Real.sqrt ((d : ℝ) / m) ≤ Real.sqrt 2 * Real.sqrt ((d : ℝ) / n) :=
    (Real.sqrt_le_sqrt hdn_m).trans_eq (Real.sqrt_mul zero_le_two _)
  have hδdn_m : δ * (d : ℝ) / m ≤ 2 * (δ * (d : ℝ) / n) := by
    rw [show δ * (d : ℝ) / m = δ * ((d : ℝ) / m) by ring,
      show δ * (d : ℝ) / n = δ * ((d : ℝ) / n) by ring]
    nlinarith
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 4) ≤ Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : ((δ * (d : ℝ)) / m) ^ ((1 : ℝ) / 4) ≤
      Real.sqrt 2 * ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4) := by
    have hr := Real.rpow_le_rpow (by positivity) hδdn_m (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg (by positivity) _))
  rw [betaRate_def, betaRate_def]
  exact max_le (h1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg 2)))
    (h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg 2)))

private lemma floor_inv_eight_bounds {x : ℝ} (hx0 : 0 < x) (hx_lt : x < 1 / 16) :
    2 ≤ Nat.floor (1 / (8 * x)) ∧
      1 / (16 * x) ≤ (Nat.floor (1 / (8 * x)) : ℝ) ∧
      (Nat.floor (1 / (8 * x)) : ℝ) ≤ 1 / (8 * x) := by
  have hgt2 : (2 : ℝ) < 1 / (8 * x) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hk2 : 2 ≤ Nat.floor (1 / (8 * x)) := Nat.le_floor hgt2.le
  have hk_le : (Nat.floor (1 / (8 * x)) : ℝ) ≤ 1 / (8 * x) := Nat.floor_le (by positivity)
  have hk_lt : 1 / (8 * x) < (Nat.floor (1 / (8 * x)) : ℝ) + 1 := Nat.lt_floor_add_one _
  have h16 : 1 / (16 * x) ≤ (Nat.floor (1 / (8 * x)) : ℝ) := by
    have hk_r : (2 : ℝ) ≤ Nat.floor (1 / (8 * x)) := by exact_mod_cast hk2
    have h2k : 1 / (8 * x) < 2 * (Nat.floor (1 / (8 * x)) : ℝ) := by linarith
    have hhalf : (1 / (8 * x)) / 2 ≤ (Nat.floor (1 / (8 * x)) : ℝ) := by linarith
    exact hhalf.trans_eq' (by field_simp [hx0.ne']; ring)
  exact ⟨hk2, h16, hk_le⟩

private lemma nat_le_two_mul_block {n k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hdef : ℓ = n / k) :
    (n : ℝ) ≤ 2 * ((k : ℝ) * ℓ) := by
  subst hdef
  have hlt : n < k * (n / k + 1) := Nat.lt_mul_div_succ n hk
  have hle : n ≤ 2 * (k * (n / k)) := by nlinarith
  exact_mod_cast hle

private lemma twenty_sqrt_div_le_thirty {d n : ℕ} {m : ℝ}
    (hinv_m : 1 / m ≤ 2 / (n : ℝ)) :
    20 * Real.sqrt ((d : ℝ) / m) ≤ 30 * Real.sqrt ((d : ℝ) / n) := by
  have h_in : (d : ℝ) / m ≤ 2 * ((d : ℝ) / n) := by
    calc (d : ℝ) / m = (d : ℝ) * (1 / m) := by ring
      _ ≤ (d : ℝ) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_m (Nat.cast_nonneg d)
      _ = 2 * ((d : ℝ) / n) := by ring
  have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  calc 20 * Real.sqrt ((d : ℝ) / m) ≤ 20 * Real.sqrt (2 * ((d : ℝ) / n)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h_in) (by norm_num)
    _ = 20 * (Real.sqrt 2 * Real.sqrt ((d : ℝ) / n)) := by rw [Real.sqrt_mul zero_le_two]
    _ ≤ 20 * ((3 / 2 : ℝ) * Real.sqrt ((d : ℝ) / n)) := by gcongr
    _ = 30 * Real.sqrt ((d : ℝ) / n) := by ring

private lemma localMinimaxRisk_highSNR_le {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {δ t : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (ht0 : 0 < t) (ht_δ : δ ≤ t ^ 2)
    (ht_dn : (d : ℝ) / n ≤ t ^ 2) :
    localMinimaxRisk n d δ t ≤ 3700 * Real.sqrt ((d : ℝ) / n) := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdn_le_sq : (d : ℝ) / n ≤ Real.sqrt ((d : ℝ) / n) := div_le_sqrt_div hdn
  by_cases ht16 : 1 / 16 ≤ t
  · refine localMinimaxRisk_le_of_prefix_estimator (m := 1 * n) (by omega) hδ0
      (hδ1.trans (by norm_num)) (by positivity) (pcaEstimator 1 n δ)
      (measurable_pcaEstimator δ) (fun θ _ ↦ integrable_signLoss_pcaEstimator_one hd δ θ)
      fun θ hθt ↦ ?_
    have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (hθt ▸ ht0)
    have h1 := integral_signLoss_pcaEstimator_one_le hn hd δ hθ_ne
    rw [hθt] at h1
    have hinv : 1 / t ≤ 16 := (one_div_le ht0 (by norm_num)).mpr ht16
    have h2 : (130 / t) * Real.sqrt ((d : ℝ) / n) ≤ 2080 * Real.sqrt ((d : ℝ) / n) := by
      have : 130 / t ≤ 2080 := by
        calc 130 / t = 130 * (1 / t) := by ring
          _ ≤ 130 * 16 := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 2080 := by norm_num
      exact mul_le_mul_of_nonneg_right this (Real.sqrt_nonneg _)
    have h3 : (100 / t) * ((d : ℝ) / n) ≤ 1600 * Real.sqrt ((d : ℝ) / n) := by
      have h100 : 100 / t ≤ 1600 := by
        calc 100 / t = 100 * (1 / t) := by ring
          _ ≤ 100 * 16 := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 1600 := by norm_num
      calc (100 / t) * ((d : ℝ) / n) ≤ 1600 * ((d : ℝ) / n) :=
            mul_le_mul_of_nonneg_right h100 (by positivity)
        _ ≤ 1600 * Real.sqrt ((d : ℝ) / n) := mul_le_mul_of_nonneg_left hdn_le_sq (by norm_num)
    linarith
  · push Not at ht16
    have ht2_lt : t ^ 2 < 1 / 16 := by nlinarith
    obtain ⟨hk2, hk_lo, hk_hi⟩ := floor_inv_eight_bounds (sq_pos_of_pos ht0) ht2_lt
    let k : ℕ := Nat.floor (1 / (8 * t ^ 2))
    let ℓ : ℕ := n / k
    have hk : 0 < k := by omega
    have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk_n8 : (k : ℝ) ≤ (n : ℝ) / 8 := by
      have h1n : (1 : ℝ) / n ≤ (d : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast hd) hn_r.le
      have h1t : (1 : ℝ) / n ≤ t ^ 2 := h1n.trans ht_dn
      have h8t : 1 / (8 * t ^ 2) ≤ (n : ℝ) / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1 ≤ t ^ 2 * (n : ℝ) := (div_le_iff₀ hn_r).mp h1t
        linarith
      exact hk_hi.trans h8t
    have h8k_le_n : 8 * k ≤ n := by exact_mod_cast (by linarith : (8 : ℝ) * k ≤ n)
    have hℓ8 : 8 ≤ ℓ := Nat.le_div_iff_mul_le hk |>.mpr (by omega)
    have hℓ : 0 < ℓ := by omega
    have hm_le : k * ℓ ≤ n := Nat.mul_div_le n k
    have hn_le_2m : (n : ℝ) ≤ 2 * ((k : ℝ) * ℓ) := nat_le_two_mul_block hk hℓ rfl
    have hkδ : 8 * δ * (k : ℝ) ≤ 1 := by
      calc 8 * δ * (k : ℝ) ≤ 8 * t ^ 2 * (k : ℝ) := by gcongr
        _ ≤ 8 * t ^ 2 * (1 / (8 * t ^ 2)) := mul_le_mul_of_nonneg_left hk_hi (by positivity)
        _ = 1 := mul_one_div_cancel (by positivity)
    refine localMinimaxRisk_le_of_prefix_estimator (m := k * ℓ) hm_le hδ0
      (hδ1.trans (by norm_num)) (by positivity) (pcaEstimator k ℓ δ) (measurable_pcaEstimator δ)
      (fun θ _ ↦ integrable_signLoss_pcaEstimator hk hd hδ0 (hδ1.trans (by norm_num)) hkδ θ)
      fun θ hθt ↦ ?_
    have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (hθt ▸ ht0)
    have hten := integral_signLoss_pcaEstimator_le_ten_psiRate hk hℓ hd hδ0
      (hδ1.trans (by norm_num)) hkδ hθ_ne
    rw [hθt, psiRate_def] at hten
    set m : ℝ := (k : ℝ) * ℓ
    have hm_pos : 0 < m := by positivity
    have hinv_m : 1 / m ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_r]; linarith
    have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hterm1 : 20 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t ≤ 4 * Real.sqrt ((d : ℝ) / n) := by
      have h_in : δ * (k : ℝ) ^ 2 / m * t ^ 2 ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
        have hk_t2 : (k : ℝ) * t ^ 2 ≤ 1 / 8 := by
          have := mul_le_mul_of_nonneg_right hk_hi (sq_nonneg t)
          rwa [show 1 / (8 * t ^ 2) * t ^ 2 = 1 / 8 by field_simp [ht0.ne']] at this
        calc δ * (k : ℝ) ^ 2 / m * t ^ 2 ≤ t ^ 2 * (k : ℝ) ^ 2 / m * t ^ 2 := by gcongr
          _ = ((k : ℝ) * t ^ 2) ^ 2 * (1 / m) := by ring
          _ ≤ (1 / 8 : ℝ) ^ 2 * (2 / (n : ℝ)) := by gcongr
          _ ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
              have h1n : (1 : ℝ) / n ≤ (d : ℝ) / n :=
                div_le_div_of_nonneg_right hd_ge1 hn_r.le
              calc (1 / 8 : ℝ) ^ 2 * (2 / (n : ℝ))
                  = (1 / 32 : ℝ) * ((1 : ℝ) / n) := by ring
                _ ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
                    linarith [show (0 : ℝ) ≤ 1 / n by positivity]
      have hsq : Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t ≤ (1 / 5 : ℝ) * Real.sqrt ((d : ℝ) / n) := by
        rw [← Real.sqrt_sq ht0.le, ← Real.sqrt_mul (by positivity)]
        refine (Real.sqrt_le_sqrt h_in).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt (1 / 25 : ℝ) = 1 / 5 by
            rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hterm2 : 20 * Real.sqrt ((d : ℝ) / m) ≤ 30 * Real.sqrt ((d : ℝ) / n) :=
      twenty_sqrt_div_le_thirty hinv_m
    have hterm3 : 130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / t ≤
        780 * Real.sqrt ((d : ℝ) / n) := by
      have hinv_k : 1 / (k : ℝ) ≤ 16 * t ^ 2 := by
        rw [div_le_iff₀ hk_r]
        have h1 := mul_le_mul_of_nonneg_right hk_lo (by positivity : 0 ≤ 16 * t ^ 2)
        rw [one_div_mul_cancel (by positivity)] at h1
        linarith
      have h_in : (d : ℝ) / (m * (k : ℝ)) ≤ 32 * t ^ 2 * ((d : ℝ) / n) := by
        calc (d : ℝ) / (m * (k : ℝ)) = (d : ℝ) * (1 / m) * (1 / (k : ℝ)) := by ring
          _ ≤ (d : ℝ) * (2 / (n : ℝ)) * (16 * t ^ 2) := by gcongr
          _ = 32 * t ^ 2 * ((d : ℝ) / n) := by ring
      have hsq : Real.sqrt ((d : ℝ) / (m * (k : ℝ))) ≤ 6 * t * Real.sqrt ((d : ℝ) / n) := by
        have h32 : Real.sqrt 32 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
        calc Real.sqrt ((d : ℝ) / (m * (k : ℝ)))
            ≤ Real.sqrt (32 * t ^ 2 * ((d : ℝ) / n)) := Real.sqrt_le_sqrt h_in
          _ = Real.sqrt 32 * t * Real.sqrt ((d : ℝ) / n) := by
              rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_sq ht0.le]
          _ ≤ 6 * t * Real.sqrt ((d : ℝ) / n) := by gcongr
      calc 130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / t
          ≤ 130 * (6 * t * Real.sqrt ((d : ℝ) / n)) / t := by gcongr
        _ = 780 * Real.sqrt ((d : ℝ) / n) := by field_simp [ht0.ne']; ring
    have hterm4 : 100 * ((d : ℝ) / m) / t ≤ 200 * Real.sqrt ((d : ℝ) / n) := by
      have hdn_t : (d : ℝ) / n ≤ t * Real.sqrt ((d : ℝ) / n) := by
        have hsq : ((d : ℝ) / n) ^ 2 ≤ (t * Real.sqrt ((d : ℝ) / n)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
          nlinarith [ht_dn, show (0 : ℝ) ≤ (d : ℝ) / n by positivity]
        exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
      have h_in : (d : ℝ) / m ≤ 2 * t * Real.sqrt ((d : ℝ) / n) := by
        calc (d : ℝ) / m = (d : ℝ) * (1 / m) := by ring
          _ ≤ (d : ℝ) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_m (Nat.cast_nonneg d)
          _ = 2 * ((d : ℝ) / n) := by ring
          _ ≤ 2 * (t * Real.sqrt ((d : ℝ) / n)) := mul_le_mul_of_nonneg_left hdn_t zero_le_two
          _ = 2 * t * Real.sqrt ((d : ℝ) / n) := by ring
      calc 100 * ((d : ℝ) / m) / t ≤ 100 * (2 * t * Real.sqrt ((d : ℝ) / n)) / t := by gcongr
        _ = 200 * Real.sqrt ((d : ℝ) / n) := by field_simp [ht0.ne']; ring
    have hexp : 10 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t ^ 2 +
        2 * Real.sqrt ((d : ℝ) / m) * t +
        13 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) + 10 * (d : ℝ) / m) / t =
        20 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t + 20 * Real.sqrt ((d : ℝ) / m) +
          130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / t + 100 * ((d : ℝ) / m) / t := by
      field_simp [ht0.ne']; ring
    rw [hexp] at hten
    have hr0 : 0 ≤ Real.sqrt ((d : ℝ) / n) := Real.sqrt_nonneg _
    linarith

/-- Local minimax upper bound in the low-dimensional regime `1 ≤ d ≤ δ * n` (`d ≤ n`,
`0 ≤ δ ≤ 1 / 2`, `0 ≤ t`, Eq. `(5)`): `localMinimaxRisk n d δ t ≤ 3700 * thm2LocalRate n d δ t`,
matching Theorem 2's lower bound up to `√(log n)`. -/
theorem localMinimaxRisk_le_lowDim {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {δ t : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hlow : (d : ℝ) ≤ δ * n) (ht0 : 0 ≤ t) :
    localMinimaxRisk n d δ t ≤ 3700 * thm2LocalRate n d δ t := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hd_r : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hδ_pos : 0 < δ := by nlinarith
  have h1n_le_δ : 1 / (n : ℝ) ≤ δ := by rw [div_le_iff₀ hn_r]; linarith
  by_cases ht1 : t ≤ (δ * (d : ℝ) / n) ^ ((1 : ℝ) / 4)
  · rw [thm2LocalRate_def, ite_eq_left_iff.mpr fun h ↦ absurd ht1 h]
    have h0 : localMinimaxRisk n d δ t ≤ t := by
      rw [localMinimaxRisk_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (localMinimaxERisk_le_ofReal n d δ t)).trans_eq (ENNReal.toReal_ofReal ht0)
    linarith
  · have ht_pos : 0 < t := lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) (not_le.mp ht1)
    by_cases ht2 : t ≤ Real.sqrt δ
    · rw [thm2LocalRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht1,
        ite_eq_left_iff.mpr fun h ↦ absurd ht2 h]
      have hdn_le : (d : ℝ) / n ≤ Real.sqrt (δ * (d : ℝ) / n) := by
        have hsq : ((d : ℝ) / n) ^ 2 ≤ δ * (d : ℝ) / n := by
          rw [div_pow, div_le_div_iff₀ (pow_pos hn_r 2) hn_r]
          have : (d : ℝ) ^ 2 ≤ δ * (d : ℝ) * n := by
            calc (d : ℝ) ^ 2 = (d : ℝ) * d := sq _
              _ ≤ (δ * n) * d := mul_le_mul_of_nonneg_right hlow (by positivity)
              _ = δ * (d : ℝ) * n := by ring
          nlinarith
        exact Real.le_sqrt_of_sq_le hsq
      have h1_le_inv_t : 1 ≤ Real.sqrt δ / t := (one_le_div ht_pos).mpr ht2
      have hsqrt_dn_le : Real.sqrt ((d : ℝ) / n) ≤ t⁻¹ * Real.sqrt (δ * (d : ℝ) / n) := by
        have heq : Real.sqrt (δ * (d : ℝ) / n) = Real.sqrt δ * Real.sqrt ((d : ℝ) / n) := by
          rw [show δ * (d : ℝ) / n = δ * ((d : ℝ) / n) by ring, Real.sqrt_mul hδ0]
        calc Real.sqrt ((d : ℝ) / n) ≤ (Real.sqrt δ / t) * Real.sqrt ((d : ℝ) / n) :=
              le_mul_of_one_le_left (Real.sqrt_nonneg _) h1_le_inv_t
          _ = t⁻¹ * Real.sqrt (δ * (d : ℝ) / n) := by rw [heq]; ring
      by_cases hδ16 : 1 / 16 ≤ δ
      · refine localMinimaxRisk_le_of_prefix_estimator (m := 1 * n) (by omega) hδ0
          (hδ1.trans (by norm_num)) (by positivity) (pcaEstimator 1 n δ)
          (measurable_pcaEstimator δ) (fun θ _ ↦ integrable_signLoss_pcaEstimator_one hd δ θ)
          fun θ hθt ↦ ?_
        have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (hθt ▸ ht_pos)
        have h1 := integral_signLoss_pcaEstimator_one_le hn hd δ hθ_ne
        rw [hθt] at h1
        have h4 : Real.sqrt ((d : ℝ) / n) ≤ 4 * Real.sqrt (δ * (d : ℝ) / n) := by
          have h14 : 1 ≤ 4 * Real.sqrt δ := by
            have : (1 / 4 : ℝ) ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by linarith)
            linarith
          have heq : Real.sqrt (δ * (d : ℝ) / n) = Real.sqrt δ * Real.sqrt ((d : ℝ) / n) := by
            rw [show δ * (d : ℝ) / n = δ * ((d : ℝ) / n) by ring, Real.sqrt_mul hδ0]
          calc Real.sqrt ((d : ℝ) / n) ≤ (4 * Real.sqrt δ) * Real.sqrt ((d : ℝ) / n) :=
                le_mul_of_one_le_left (Real.sqrt_nonneg _) h14
            _ = 4 * Real.sqrt (δ * (d : ℝ) / n) := by rw [heq]; ring
        have hp1 : 20 * Real.sqrt ((d : ℝ) / n) ≤ 20 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left hsqrt_dn_le (by norm_num)
        have hp2 : (130 / t) * Real.sqrt ((d : ℝ) / n) ≤
            520 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by
          calc (130 / t) * Real.sqrt ((d : ℝ) / n)
              ≤ (130 / t) * (4 * Real.sqrt (δ * (d : ℝ) / n)) := by gcongr
            _ = 520 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by ring
        have hp3 : (100 / t) * ((d : ℝ) / n) ≤ 100 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by
          calc (100 / t) * ((d : ℝ) / n) ≤ (100 / t) * Real.sqrt (δ * (d : ℝ) / n) := by gcongr
            _ = 100 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by ring
        have hr0 : 0 ≤ t⁻¹ * Real.sqrt (δ * (d : ℝ) / n) := by positivity
        linarith
      · push Not at hδ16
        obtain ⟨hk2, hk_lo, hk_hi⟩ := floor_inv_eight_bounds hδ_pos hδ16
        let k : ℕ := Nat.floor (1 / (8 * δ))
        let ℓ : ℕ := n / k
        have hk : 0 < k := by omega
        have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have h8k_le_n : 8 * k ≤ n := by
          have : (k : ℝ) ≤ (n : ℝ) / 8 :=
            hk_hi.trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
          exact_mod_cast (by linarith : (8 : ℝ) * k ≤ n)
        have hℓ8 : 8 ≤ ℓ := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        have hℓ : 0 < ℓ := by omega
        have hm_le : k * ℓ ≤ n := Nat.mul_div_le n k
        have hn_le_2m : (n : ℝ) ≤ 2 * ((k : ℝ) * ℓ) := nat_le_two_mul_block hk hℓ rfl
        have hkδ : 8 * δ * (k : ℝ) ≤ 1 := by
          calc 8 * δ * (k : ℝ) ≤ 8 * δ * (1 / (8 * δ)) :=
                mul_le_mul_of_nonneg_left hk_hi (by positivity)
            _ = 1 := mul_one_div_cancel (by positivity)
        refine localMinimaxRisk_le_of_prefix_estimator (m := k * ℓ) hm_le hδ0
          (hδ1.trans (by norm_num)) (by positivity) (pcaEstimator k ℓ δ)
          (measurable_pcaEstimator δ)
          (fun θ _ ↦ integrable_signLoss_pcaEstimator hk hd hδ0 (hδ1.trans (by norm_num)) hkδ θ)
          fun θ hθt ↦ ?_
        have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (hθt ▸ ht_pos)
        have hten := integral_signLoss_pcaEstimator_le_ten_psiRate hk hℓ hd hδ0
          (hδ1.trans (by norm_num)) hkδ hθ_ne
        rw [hθt, psiRate_def] at hten
        set m : ℝ := (k : ℝ) * ℓ
        have hm_pos : 0 < m := by positivity
        have hinv_m : 1 / m ≤ 2 / (n : ℝ) := by
          rw [div_le_div_iff₀ hm_pos hn_r]; linarith
        have hterm1 : 20 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t ≤
            4 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by
          have h_in : δ * (k : ℝ) ^ 2 / m * t ^ 2 ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
            have hk_δ : (k : ℝ) * δ ≤ 1 / 8 := by
              have := mul_le_mul_of_nonneg_right hk_hi hδ0
              rwa [show 1 / (8 * δ) * δ = 1 / 8 by field_simp [hδ_pos.ne']] at this
            have ht_sq : t ^ 2 ≤ δ :=
              ((sq_le_sq₀ ht_pos.le (Real.sqrt_nonneg δ)).mpr ht2).trans_eq (Real.sq_sqrt hδ0)
            calc δ * (k : ℝ) ^ 2 / m * t ^ 2 ≤ δ * (k : ℝ) ^ 2 * (2 / (n : ℝ)) * δ := by
                  have := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hinv_m (by positivity : 0 ≤ δ * (k : ℝ) ^ 2))
                    (sq_nonneg t)
                  calc δ * (k : ℝ) ^ 2 / m * t ^ 2 = δ * (k : ℝ) ^ 2 * (1 / m) * t ^ 2 := by ring
                    _ ≤ δ * (k : ℝ) ^ 2 * (2 / (n : ℝ)) * t ^ 2 := this
                    _ ≤ δ * (k : ℝ) ^ 2 * (2 / (n : ℝ)) * δ := by gcongr
              _ = 2 * ((k : ℝ) * δ) ^ 2 / n := by ring
              _ ≤ 2 * (1 / 8 : ℝ) ^ 2 / n := by gcongr
              _ ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
                  have h1n : (1 : ℝ) / n ≤ (d : ℝ) / n :=
                    div_le_div_of_nonneg_right hd_r hn_r.le
                  calc 2 * (1 / 8 : ℝ) ^ 2 / n = (1 / 32 : ℝ) * ((1 : ℝ) / n) := by ring
                    _ ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
                        linarith [show (0 : ℝ) ≤ 1 / n by positivity]
          have hsq : Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t ≤
              (1 / 5 : ℝ) * Real.sqrt ((d : ℝ) / n) := by
            rw [← Real.sqrt_sq ht_pos.le, ← Real.sqrt_mul (by positivity)]
            refine (Real.sqrt_le_sqrt h_in).trans_eq ?_
            rw [Real.sqrt_mul (by norm_num),
              show Real.sqrt (1 / 25 : ℝ) = 1 / 5 by
                rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have h4 := mul_le_mul_of_nonneg_left hsqrt_dn_le (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        have hterm2 : 20 * Real.sqrt ((d : ℝ) / m) ≤
            30 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) :=
          (twenty_sqrt_div_le_thirty hinv_m).trans
            (mul_le_mul_of_nonneg_left hsqrt_dn_le (by norm_num))
        have hterm3 : 130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / t ≤
            780 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by
          have hinv_k : 1 / (k : ℝ) ≤ 16 * δ := by
            rw [div_le_iff₀ hk_r]
            have h1 := mul_le_mul_of_nonneg_right hk_lo (by positivity : 0 ≤ 16 * δ)
            rw [one_div_mul_cancel (by positivity)] at h1
            linarith
          have h_in : (d : ℝ) / (m * (k : ℝ)) ≤ 32 * (δ * (d : ℝ) / n) := by
            calc (d : ℝ) / (m * (k : ℝ)) = (d : ℝ) * (1 / m) * (1 / (k : ℝ)) := by ring
              _ ≤ (d : ℝ) * (2 / (n : ℝ)) * (16 * δ) := by gcongr
              _ = 32 * (δ * (d : ℝ) / n) := by ring
          have h32 : Real.sqrt 32 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hsq : Real.sqrt ((d : ℝ) / (m * (k : ℝ))) ≤ 6 * Real.sqrt (δ * (d : ℝ) / n) := by
            calc Real.sqrt ((d : ℝ) / (m * (k : ℝ))) ≤ Real.sqrt (32 * (δ * (d : ℝ) / n)) :=
                  Real.sqrt_le_sqrt h_in
              _ = Real.sqrt 32 * Real.sqrt (δ * (d : ℝ) / n) := Real.sqrt_mul (by positivity) _
              _ ≤ 6 * Real.sqrt (δ * (d : ℝ) / n) :=
                  mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg _)
          calc 130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / t
              ≤ 130 * (6 * Real.sqrt (δ * (d : ℝ) / n)) / t := by gcongr
            _ = 780 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by ring
        have hterm4 : 100 * ((d : ℝ) / m) / t ≤ 200 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by
          have h_in : (d : ℝ) / m ≤ 2 * Real.sqrt (δ * (d : ℝ) / n) := by
            calc (d : ℝ) / m = (d : ℝ) * (1 / m) := by ring
              _ ≤ (d : ℝ) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_m (Nat.cast_nonneg d)
              _ = 2 * ((d : ℝ) / n) := by ring
              _ ≤ 2 * Real.sqrt (δ * (d : ℝ) / n) := mul_le_mul_of_nonneg_left hdn_le zero_le_two
          calc 100 * ((d : ℝ) / m) / t ≤ 100 * (2 * Real.sqrt (δ * (d : ℝ) / n)) / t := by gcongr
            _ = 200 * (t⁻¹ * Real.sqrt (δ * (d : ℝ) / n)) := by ring
        have hexp : 10 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t ^ 2 +
            2 * Real.sqrt ((d : ℝ) / m) * t +
            13 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) + 10 * (d : ℝ) / m) / t =
            20 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * t + 20 * Real.sqrt ((d : ℝ) / m) +
              130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / t + 100 * ((d : ℝ) / m) / t := by
          field_simp [ht_pos.ne']; ring
        rw [hexp] at hten
        have hr0 : 0 ≤ t⁻¹ * Real.sqrt (δ * (d : ℝ) / n) := by positivity
        linarith
    · push Not at ht2
      rw [thm2LocalRate_def, ite_eq_right_iff.mpr fun h ↦ absurd h ht1,
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ht2)]
      have ht_δ : δ ≤ t ^ 2 :=
        (Real.sq_sqrt hδ0).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg δ) ht2.le 2)
      have ht_dn : (d : ℝ) / n ≤ t ^ 2 :=
        ((div_le_iff₀ hn_r).mpr hlow).trans ht_δ
      exact localMinimaxRisk_highSNR_le hd hdn hδ0 hδ1 ht_pos ht_δ ht_dn

/-- Local minimax upper bound in the high-dimensional regime `δ * n ≤ d ≤ n` (`1 ≤ d`,
`0 ≤ δ ≤ 1 / 2`, `0 ≤ t`): `localMinimaxRisk n d δ t ≤ 3700 * min t √(d / n)`. -/
theorem localMinimaxRisk_le_highDim {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {δ t : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hhigh : δ * n ≤ d) (ht0 : 0 ≤ t) :
    localMinimaxRisk n d δ t ≤ 3700 * min t (Real.sqrt ((d : ℝ) / n)) := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases ht_dn : t ≤ Real.sqrt ((d : ℝ) / n)
  · rw [min_eq_left ht_dn]
    have h0 : localMinimaxRisk n d δ t ≤ t := by
      rw [localMinimaxRisk_eq]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (localMinimaxERisk_le_ofReal n d δ t)).trans_eq (ENNReal.toReal_ofReal ht0)
    linarith
  · push Not at ht_dn
    rw [min_eq_right ht_dn.le]
    have ht_pos : 0 < t := lt_of_le_of_lt (Real.sqrt_nonneg _) ht_dn
    have hdn_lt : (d : ℝ) / n ≤ t ^ 2 :=
      (Real.sq_sqrt (by positivity : 0 ≤ (d : ℝ) / n)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) ht_dn.le 2)
    have hδ_le_t2 : δ ≤ t ^ 2 := ((le_div_iff₀ hn_r).mpr hhigh).trans hdn_lt
    exact localMinimaxRisk_highSNR_le hd hdn hδ0 hδ1 ht_pos hδ_le_t2 hdn_lt

/-- Remark 1 (`\ref{rk:remark-delta-at-least-1-over-n}`): whenever `δ ≤ 1 / n` (`2 ≤ n`,
`1 ≤ d ≤ n`), artificially randomizing signs up to `δ' = 1 / n ≤ 1 / 2` via
`localMinimaxRisk_mono_flip` and applying `localMinimaxRisk_le_highDim` recovers the GLM rate
`localMinimaxRisk n d δ t ≤ 3700 * min t √(d / n)`. -/
theorem remark1_localMinimaxRisk_le_glm {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d) (hdn : d ≤ n)
    {δ t : ℝ} (hδ0 : 0 ≤ δ) (hδn : δ ≤ 1 / (n : ℝ)) (ht0 : 0 ≤ t) :
    localMinimaxRisk n d δ t ≤ 3700 * min t (Real.sqrt ((d : ℝ) / n)) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have h1n_half : 1 / (n : ℝ) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hn2
  have hhigh : (1 / (n : ℝ)) * n ≤ (d : ℝ) := by
    rw [one_div_mul_cancel hn_pos.ne']
    exact_mod_cast hd
  exact (localMinimaxRisk_mono_flip n d hδ0 hδn h1n_half t).trans
    (localMinimaxRisk_le_highDim hd hdn (by positivity) h1n_half hhigh ht0)

/-- Global minimax upper bound in the non-trivial flip regime `1 / 16 ≤ δ ≤ 1 / 2` (including
GMM `δ = 1 / 2`) across all ball radii `t : ℝ`, achieved unconditionally by `pcaEstimator 1 n δ`. -/
theorem globalMinimaxRisk_highFlip_le_betaRate {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {δ : ℝ} (hδ_lo : 1 / 16 ≤ δ) (hδ1 : δ ≤ 1 / 2) (t : ℝ) :
    globalMinimaxRisk n d δ t ≤ 940 * betaRate n d δ := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hδ0 : 0 ≤ δ := by linarith
  have hδ_le1 : δ ≤ 1 := hδ1.trans (by norm_num)
  have hβ_le1 : betaRate n d δ ≤ 1 := betaRate_le_one hdn hδ0 hδ_le1
  have hβ_nn : 0 ≤ betaRate n d δ := betaRate_nonneg n d δ
  have hsqrt_le : Real.sqrt ((d : ℝ) / n) ≤ 4 * Real.sqrt (δ * (d : ℝ) / n) := by
    have h14 : 1 ≤ 4 * Real.sqrt δ := by
      have : (1 / 4 : ℝ) ≤ Real.sqrt δ := Real.le_sqrt_of_sq_le (by linarith)
      linarith
    have heq : Real.sqrt (δ * (d : ℝ) / n) = Real.sqrt δ * Real.sqrt ((d : ℝ) / n) := by
      rw [show δ * (d : ℝ) / n = δ * ((d : ℝ) / n) by ring, Real.sqrt_mul hδ0]
    calc Real.sqrt ((d : ℝ) / n) ≤ (4 * Real.sqrt δ) * Real.sqrt ((d : ℝ) / n) :=
          le_mul_of_one_le_left (Real.sqrt_nonneg _) h14
      _ = 4 * Real.sqrt (δ * (d : ℝ) / n) := by rw [heq]; ring
  refine globalMinimaxRisk_le_of_prefix_estimator (m := 1 * n) (by omega) hδ0 hδ_le1
    (by positivity) (pcaEstimator 1 n δ) (measurable_pcaEstimator δ)
    (fun θ _ ↦ integrable_signLoss_pcaEstimator_one hd δ θ) fun θ _ ↦ ?_
  by_cases hlow : ‖θ‖ ≤ betaRate n d δ
  · let μ := gaussianMarkovMeasure (1 * n) d δ θ
    have hsq_int : ∫ x, ‖pcaEstimator 1 n δ x‖ ^ 2 ∂μ ≤ 101 * betaRate n d δ ^ 2 := by
      have hm_ev : Measurable (fun x : Fin (1 * n) → EuclideanSpace ℝ (Fin d) ↦
          |maxEigenval (empBlockCov 1 n x) - (gainSecondMoment 1 δ * ‖θ‖ ^ 2 +
            ((1 : ℕ) : ℝ)⁻¹)|) :=
        continuous_abs.measurable.comp
          ((measurable_maxEigenval.comp measurable_empBlockCov).sub measurable_const)
      have hint_err := integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := n) zero_lt_one δ θ
      have hint_ev : Integrable (fun x ↦
          |maxEigenval (empBlockCov 1 n x) - (gainSecondMoment 1 δ * ‖θ‖ ^ 2 +
            ((1 : ℕ) : ℝ)⁻¹)|) μ := by
        change Integrable _ (gaussianMarkovMeasure (1 * n) d δ θ)
        rw [gaussianMarkovMeasure_def,
          integrable_map_measure hm_ev.aestronglyMeasurable
            (measurable_gaussianMarkovSample θ).aemeasurable]
        refine Integrable.mono' hint_err
          (hm_ev.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
          (ae_of_all _ fun sz ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (abs_nonneg _), ← maxEigenval_popBlockCov hd 1 δ θ]
        exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov 1 n _)
          (isHermitian_popBlockCov 1 δ θ)
      have hmono := integral_mono (integrable_norm_pcaEstimator_one_sq hd δ θ)
        (hint_ev.add (integrable_const (‖θ‖ ^ 2)))
        (fun x ↦ norm_pcaEstimator_one_sq_le hd δ θ x)
      change ∫ x, ‖pcaEstimator 1 n δ x‖ ^ 2 ∂μ ≤
        ∫ x, (|maxEigenval (empBlockCov 1 n x) - (gainSecondMoment 1 δ * ‖θ‖ ^ 2 +
          ((1 : ℕ) : ℝ)⁻¹)| + ‖θ‖ ^ 2) ∂μ at hmono
      rw [integral_add hint_ev (integrable_const _), integral_const, probReal_univ, one_smul]
        at hmono
      have hev : ∫ x, |maxEigenval (empBlockCov 1 n x) -
            (gainSecondMoment 1 δ * ‖θ‖ ^ 2 + ((1 : ℕ) : ℝ)⁻¹)| ∂μ ≤
          2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ + 13 * Real.sqrt ((d : ℝ) / n) +
            10 * ((d : ℝ) / n) := by
        change ∫ x, _ ∂(gaussianMarkovMeasure (1 * n) d δ θ) ≤ _
        rw [gaussianMarkovMeasure_def,
          integral_map (measurable_gaussianMarkovSample θ).aemeasurable
            hm_ev.aestronglyMeasurable]
        refine (integral_mono ?_ hint_err fun sz ↦ ?_).trans
          (integral_opNorm_empBlockCov_one_sub_le hn hd δ θ)
        · exact Integrable.mono' hint_err
            (hm_ev.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
            (ae_of_all _ fun sz ↦ by
              rw [Real.norm_of_nonneg (abs_nonneg _), ← maxEigenval_popBlockCov hd 1 δ θ]
              exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov 1 n _)
                (isHermitian_popBlockCov 1 δ θ))
        · rw [← maxEigenval_popBlockCov hd 1 δ θ]
          exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov 1 n _)
            (isHermitian_popBlockCov 1 δ θ)
      have hθ1 : ‖θ‖ ≤ 1 := hlow.trans hβ_le1
      have hdn_le := div_le_sqrt_div hdn
      have h25 : 2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ + 13 * Real.sqrt ((d : ℝ) / n) +
          10 * ((d : ℝ) / n) ≤ 25 * Real.sqrt ((d : ℝ) / n) := by
        nlinarith [Real.sqrt_nonneg ((d : ℝ) / n)]
      have hβsq : Real.sqrt (δ * (d : ℝ) / n) ≤ betaRate n d δ ^ 2 := by
        rw [betaRate_sq_eq hδ0]; exact le_max_right _ _
      have hθ_sq : ‖θ‖ ^ 2 ≤ betaRate n d δ ^ 2 := pow_le_pow_left₀ (norm_nonneg θ) hlow 2
      linarith
    have hcs : (∫ x, ‖pcaEstimator 1 n δ x‖ ∂μ) ^ 2 ≤ ∫ x, ‖pcaEstimator 1 n δ x‖ ^ 2 ∂μ := by
      have hf_int := integrable_norm_pcaEstimator_one (n := n) hd δ θ
      have hf2_int := integrable_norm_pcaEstimator_one_sq (n := n) hd δ θ
      set m : ℝ := ∫ x, ‖pcaEstimator 1 n δ x‖ ∂μ
      have hnonneg : 0 ≤ ∫ x, (‖pcaEstimator 1 n δ x‖ - m) ^ 2 ∂μ :=
        integral_nonneg fun _ ↦ sq_nonneg _
      have hexpand : ∀ x : Fin (1 * n) → EuclideanSpace ℝ (Fin d),
          (‖pcaEstimator 1 n δ x‖ - m) ^ 2 =
            (‖pcaEstimator 1 n δ x‖ ^ 2 - (2 * m) * ‖pcaEstimator 1 n δ x‖) + m ^ 2 :=
        fun _ ↦ by ring
      simp_rw [hexpand] at hnonneg
      have hsub_int : Integrable (fun x ↦ ‖pcaEstimator 1 n δ x‖ ^ 2 -
          (2 * m) * ‖pcaEstimator 1 n δ x‖) μ := hf2_int.sub (hf_int.const_mul (2 * m))
      rw [integral_add hsub_int (integrable_const (m ^ 2)),
        integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
        probReal_univ, one_smul] at hnonneg
      linarith
    have hnorm_int : ∫ x, ‖pcaEstimator 1 n δ x‖ ∂μ ≤ 11 * betaRate n d δ := by
      have h11 : 101 * betaRate n d δ ^ 2 ≤ (11 * betaRate n d δ) ^ 2 := by
        nlinarith [sq_nonneg (betaRate n d δ)]
      have hint0 : 0 ≤ ∫ x, ‖pcaEstimator 1 n δ x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
      exact (sq_le_sq₀ hint0 (by positivity)).mp (hcs.trans (hsq_int.trans h11))
    have htri : ∫ x, signLoss (pcaEstimator 1 n δ x) θ ∂μ ≤
        ∫ x, ‖pcaEstimator 1 n δ x‖ ∂μ + ‖θ‖ := by
      have hn_int := integrable_norm_pcaEstimator_one (n := n) hd δ θ
      have hmono := integral_mono (integrable_signLoss_pcaEstimator_one (n := n) hd δ θ)
        (hn_int.add (integrable_const ‖θ‖)) (fun x ↦ signLoss_le_add_norm _ _)
      change ∫ x, signLoss (pcaEstimator 1 n δ x) θ ∂μ ≤
        ∫ x, (‖pcaEstimator 1 n δ x‖ + ‖θ‖) ∂μ at hmono
      rw [integral_add hn_int (integrable_const ‖θ‖), integral_const, probReal_univ, one_smul]
        at hmono
      exact hmono
    linarith
  · push Not at hlow
    have hθ_pos : 0 < ‖θ‖ := lt_of_le_of_lt hβ_nn hlow
    have hθ_ne : θ ≠ 0 := norm_pos_iff.mp hθ_pos
    have h1 := integral_signLoss_pcaEstimator_one_le hn hd δ hθ_ne
    have hdn_le := div_le_sqrt_div hdn
    have hb_ge1 : Real.sqrt ((d : ℝ) / n) ≤ betaRate n d δ := by
      rw [betaRate_def]; exact le_max_left _ _
    have hb_ge2 : ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4) ≤ betaRate n d δ := by
      rw [betaRate_def]; exact le_max_right _ _
    have hinv_b : (1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / n) ≤ betaRate n d δ := by
      have hq : Real.sqrt (δ * (d : ℝ) / n) = (((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)) ^ 2 := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow]
        congr 1; norm_num
      have hb2_pos : 0 < ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4) := by positivity
      have hlt : ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4) ≤ ‖θ‖ := hb_ge2.trans hlow.le
      calc (1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / n)
          ≤ (1 / ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)) *
              (((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)) ^ 2 := by
            rw [hq]; gcongr
        _ = ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4) := by field_simp [hb2_pos.ne']
        _ ≤ betaRate n d δ := hb_ge2
    have h2 : (130 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) ≤ 520 * betaRate n d δ := by
      calc (130 / ‖θ‖) * Real.sqrt ((d : ℝ) / n)
          ≤ (130 / ‖θ‖) * (4 * Real.sqrt (δ * (d : ℝ) / n)) := by gcongr
        _ = 520 * ((1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / n)) := by ring
        _ ≤ 520 * betaRate n d δ := mul_le_mul_of_nonneg_left hinv_b (by norm_num)
    have h3 : (100 / ‖θ‖) * ((d : ℝ) / n) ≤ 400 * betaRate n d δ := by
      calc (100 / ‖θ‖) * ((d : ℝ) / n) ≤ (100 / ‖θ‖) * Real.sqrt ((d : ℝ) / n) := by gcongr
        _ ≤ (100 / ‖θ‖) * (4 * Real.sqrt (δ * (d : ℝ) / n)) := by gcongr
        _ = 400 * ((1 / ‖θ‖) * Real.sqrt (δ * (d : ℝ) / n)) := by ring
        _ ≤ 400 * betaRate n d δ := mul_le_mul_of_nonneg_left hinv_b (by norm_num)
    linarith

private lemma lem9_pcaEstimator_expectation_floor_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) {δ : ℝ} (hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ) (hδ1 : δ ≤ 1)
    (hk_lo : 1 / (16 * δ) ≤ (k : ℝ)) (hk_hi : (k : ℝ) ≤ 1 / (8 * δ))
    {θ : EuclideanSpace ℝ (Fin d)} (hθ : ‖θ‖ ≤ betaRate (k * ℓ) d δ) :
    ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂(gaussianMarkovMeasure (k * ℓ) d δ θ) ≤
      12 * betaRate (k * ℓ) d δ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hn_pos : (0 : ℝ) < (k : ℝ) * ℓ := mul_pos hk_pos hℓ_pos
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_low
  have hkδ : 8 * δ * (k : ℝ) ≤ 1 := by
    calc 8 * δ * (k : ℝ) ≤ 8 * δ * (1 / (8 * δ)) :=
          mul_le_mul_of_nonneg_left hk_hi (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  set n : ℝ := (k : ℝ) * ℓ
  set a : ℝ := Real.sqrt ((d : ℝ) / n)
  set b : ℝ := ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have ha_sq : a ^ 2 = (d : ℝ) / n := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = Real.sqrt (δ * (d : ℝ) / n) := rpow_quarter_sq (by positivity)
  have hβ_eq : betaRate (k * ℓ) d δ = max a b := by rw [betaRate_def]; push_cast; rfl
  have hβ_sq : betaRate (k * ℓ) d δ ^ 2 = max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) := by
    simpa [n] using betaRate_sq_eq (n := k * ℓ) (d := d) hδ0
  have ht_add : ‖θ‖ ≤ a + b := hθ.trans (by rw [hβ_eq]; exact max_le (by linarith) (by linarith))
  have ht_sq : ‖θ‖ ^ 2 ≤ 2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n) := by
    have h1 : ‖θ‖ ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ (norm_nonneg θ) ht_add 2
    have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    rw [ha_sq, hb_sq] at h2
    exact h1.trans h2
  have hterm1_coeff : Real.sqrt (δ * (k : ℝ) ^ 2 / n) ≤ 1 / (8 * Real.sqrt (δ * n)) := by
    have h1 : δ * (k : ℝ) ^ 2 / n ≤ 1 / (64 * (δ * n)) := by
      have hhk : δ * (k : ℝ) ^ 2 ≤ 1 / (64 * δ) := by
        calc δ * (k : ℝ) ^ 2 ≤ δ * (1 / (8 * δ)) ^ 2 := by gcongr
          _ = 1 / (64 * δ) := by field_simp [hδ_pos.ne']; ring
      calc δ * (k : ℝ) ^ 2 / n ≤ (1 / (64 * δ)) / n := div_le_div_of_nonneg_right hhk hn_pos.le
        _ = 1 / (64 * (δ * n)) := by ring
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64),
      show Real.sqrt 64 = 8 by rw [show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hterm1 : 4 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * ‖θ‖ ^ 2 ≤ 2 * ((d : ℝ) / n) := by
    have hmul : 4 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * ‖θ‖ ^ 2 ≤
        (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n)) := by
      have hc : 4 * (1 / (8 * Real.sqrt (δ * n))) = 1 / (2 * Real.sqrt (δ * n)) := by ring
      calc 4 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * ‖θ‖ ^ 2
          ≤ 4 * (1 / (8 * Real.sqrt (δ * n))) * ‖θ‖ ^ 2 := by gcongr
        _ = (1 / (2 * Real.sqrt (δ * n))) * ‖θ‖ ^ 2 := by rw [hc]
        _ ≤ (1 / (2 * Real.sqrt (δ * n))) *
              (2 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n)) := by gcongr
    have hδn1 : 1 ≤ Real.sqrt (δ * n) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by
        have h := mul_le_mul_of_nonneg_right hδ_low hn_pos.le
        rwa [one_div_mul_cancel hn_pos.ne'] at h)
    have hp1 : (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n)) ≤ (d : ℝ) / n := by
      have heq : (1 / (2 * Real.sqrt (δ * n))) * (2 * ((d : ℝ) / n)) =
          ((d : ℝ) / n) / Real.sqrt (δ * n) := by ring
      rw [heq]; exact div_le_self (by positivity) hδn1
    have hp2 : (1 / (2 * Real.sqrt (δ * n))) * (2 * Real.sqrt (δ * (d : ℝ) / n)) ≤ (d : ℝ) / n := by
      have hsq_eq : Real.sqrt (δ * (d : ℝ) / n) =
          Real.sqrt (δ * n) * (Real.sqrt (d : ℝ) / n) := by
        rw [show δ * (d : ℝ) / n = (δ * n) * ((d : ℝ) / n ^ 2) by field_simp [hn_pos.ne'],
          Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le]
      rw [hsq_eq]
      have hcancel : (1 / (2 * Real.sqrt (δ * n))) *
          (2 * (Real.sqrt (δ * n) * (Real.sqrt (d : ℝ) / n))) = Real.sqrt (d : ℝ) / n := by
        have hs : Real.sqrt (δ * n) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        field_simp [hs]
      rw [hcancel]
      have hsd : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
        rw [Real.sqrt_le_iff]; exact ⟨by positivity, by nlinarith⟩
      exact div_le_div_of_nonneg_right hsd hn_pos.le
    linarith
  have hterm2 : 4 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ ≤
      6 * ((d : ℝ) / n) + 2 * Real.sqrt (δ * (d : ℝ) / n) := by
    have hmul : 4 * a * ‖θ‖ ≤ 4 * a * (a + b) := mul_le_mul_of_nonneg_left ht_add (by positivity)
    have ham : 4 * a * b ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
    change 4 * a * ‖θ‖ ≤ _
    have hexp : 4 * a * (a + b) = 4 * a ^ 2 + 4 * a * b := by ring
    linarith
  have hterm3 : 26 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) ≤ 104 * Real.sqrt (δ * (d : ℝ) / n) := by
    have hinner : (d : ℝ) / (n * (k : ℝ)) ≤ 16 * (δ * (d : ℝ) / n) := by
      have h1k : 1 / (k : ℝ) ≤ 16 * δ := by
        rw [div_le_iff₀ hk_pos]
        have h1 := mul_le_mul_of_nonneg_right hk_lo (by positivity : 0 ≤ 16 * δ)
        rw [one_div_mul_cancel (by positivity)] at h1
        linarith
      calc (d : ℝ) / (n * (k : ℝ)) = ((d : ℝ) / n) * (1 / (k : ℝ)) := by ring
        _ ≤ ((d : ℝ) / n) * (16 * δ) := by gcongr
        _ = 16 * (δ * (d : ℝ) / n) := by ring
    calc 26 * Real.sqrt ((d : ℝ) / (n * (k : ℝ)))
        ≤ 26 * Real.sqrt (16 * (δ * (d : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinner) (by norm_num)
      _ = 26 * (4 * Real.sqrt (δ * (d : ℝ) / n)) := by
          rw [Real.sqrt_mul (by norm_num), show Real.sqrt 16 = 4 by
            rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ = 104 * Real.sqrt (δ * (d : ℝ) / n) := by ring
  have hpsi : 2 * psiRate d k ℓ δ ‖θ‖ + 2 * ‖θ‖ ^ 2 ≤
      142 * betaRate (k * ℓ) d δ ^ 2 := by
    rw [psiRate_def, hβ_sq]
    change 2 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / n) * ‖θ‖ ^ 2 +
        2 * Real.sqrt ((d : ℝ) / n) * ‖θ‖ + 13 * Real.sqrt ((d : ℝ) / (n * (k : ℝ))) +
        10 * (d : ℝ) / n) + 2 * ‖θ‖ ^ 2 ≤ _
    have h10 : 10 * (d : ℝ) / n = 10 * ((d : ℝ) / n) := mul_div_assoc _ _ _
    have hm1 : (d : ℝ) / n ≤ max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) := le_max_left _ _
    have hm2 : Real.sqrt (δ * (d : ℝ) / n) ≤ max ((d : ℝ) / n) (Real.sqrt (δ * (d : ℝ) / n)) :=
      le_max_right _ _
    linarith
  let μ := gaussianMarkovMeasure (k * ℓ) d δ θ
  have hsq_int : ∫ x, ‖pcaEstimator k ℓ δ x‖ ^ 2 ∂μ ≤ 142 * betaRate (k * ℓ) d δ ^ 2 := by
    have hm_ev : Measurable (fun x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦
        |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) :=
      continuous_abs.measurable.comp
        ((measurable_maxEigenval.comp measurable_empBlockCov).sub measurable_const)
    have hint_ev : Integrable (fun x ↦
        |maxEigenval (empBlockCov k ℓ x) - (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)|) μ := by
      change Integrable _ (gaussianMarkovMeasure (k * ℓ) d δ θ)
      rw [gaussianMarkovMeasure_def,
        integrable_map_measure hm_ev.aestronglyMeasurable
          (measurable_gaussianMarkovSample θ).aemeasurable]
      refine Integrable.mono' (integrable_opNorm_empBlockCov_sub_popBlockCov (ℓ := ℓ) hk δ θ)
        (hm_ev.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
        (ae_of_all _ fun sz ↦ ?_)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (abs_nonneg _), ← maxEigenval_popBlockCov hd k δ θ]
      exact abs_maxEigenval_sub_maxEigenval_le (isHermitian_empBlockCov k ℓ _)
        (isHermitian_popBlockCov k δ θ)
    have hmono := integral_mono (integrable_norm_pcaEstimator_sq hk hd hδ0 hδ1 hkδ θ)
      ((hint_ev.const_mul 2).add (integrable_const (2 * ‖θ‖ ^ 2)))
      (fun x ↦ norm_pcaEstimator_sq_le hk hd hδ0 hδ1 hkδ θ x)
    change ∫ x, ‖pcaEstimator k ℓ δ x‖ ^ 2 ∂μ ≤
      ∫ x, (2 * |maxEigenval (empBlockCov k ℓ x) -
        (gainSecondMoment k δ * ‖θ‖ ^ 2 + (k : ℝ)⁻¹)| + 2 * ‖θ‖ ^ 2) ∂μ at hmono
    rw [integral_add (hint_ev.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul] at hmono
    have hev := integral_abs_maxEigenval_empBlockCov_sub_le hk hℓ hd hδ0 hδ1 θ
    exact hmono.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hev zero_le_two) _).trans hpsi)
  have hcs : (∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ) ^ 2 ≤ ∫ x, ‖pcaEstimator k ℓ δ x‖ ^ 2 ∂μ := by
    have hf_int := integrable_norm_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ θ
    have hf2_int := integrable_norm_pcaEstimator_sq (ℓ := ℓ) hk hd hδ0 hδ1 hkδ θ
    set m : ℝ := ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ
    have hnonneg : 0 ≤ ∫ x, (‖pcaEstimator k ℓ δ x‖ - m) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexpand : ∀ x : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d),
        (‖pcaEstimator k ℓ δ x‖ - m) ^ 2 =
          (‖pcaEstimator k ℓ δ x‖ ^ 2 - (2 * m) * ‖pcaEstimator k ℓ δ x‖) + m ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hexpand] at hnonneg
    have hsub_int : Integrable (fun x ↦ ‖pcaEstimator k ℓ δ x‖ ^ 2 -
        (2 * m) * ‖pcaEstimator k ℓ δ x‖) μ := hf2_int.sub (hf_int.const_mul (2 * m))
    rw [integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hf2_int (hf_int.const_mul (2 * m)), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hnonneg
    linarith
  have hβ0 : 0 ≤ betaRate (k * ℓ) d δ := betaRate_nonneg _ _ _
  have h12 : 142 * betaRate (k * ℓ) d δ ^ 2 ≤ (12 * betaRate (k * ℓ) d δ) ^ 2 := by
    nlinarith [sq_nonneg (betaRate (k * ℓ) d δ)]
  have hint0 : 0 ≤ ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  exact (sq_le_sq₀ hint0 (by positivity)).mp (hcs.trans (hsq_int.trans h12))

private lemma globalMinimaxRisk_midFlip_le_betaRate {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n)
    {δ : ℝ} (hδ_lo : 2 / (n : ℝ) ≤ δ) (hδ_lt : δ < 1 / 16) {t : ℝ}
    (ht_le : t ≤ Real.sqrt (δ * (d : ℝ))) :
    globalMinimaxRisk n d δ t ≤ 1014 * betaRate n d δ := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hδ_pos : 0 < δ := lt_of_lt_of_le (by positivity) hδ_lo
  have hδ0 : 0 ≤ δ := hδ_pos.le
  have hδ1 : δ ≤ 1 := by linarith
  obtain ⟨hk2, hk_lo, hk_hi⟩ := floor_inv_eight_bounds hδ_pos hδ_lt
  let k : ℕ := Nat.floor (1 / (8 * δ))
  let ℓ : ℕ := n / k
  have hk : 0 < k := by omega
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk_n16 : (k : ℝ) ≤ (n : ℝ) / 16 := by
    have h8δ : 1 / (8 * δ) ≤ (n : ℝ) / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h2 : 2 ≤ δ * (n : ℝ) := (div_le_iff₀ hn_r).mp hδ_lo
      linarith
    exact hk_hi.trans h8δ
  have h16k_le_n : 16 * k ≤ n := by exact_mod_cast (by linarith : (16 : ℝ) * k ≤ n)
  have hℓ16 : 16 ≤ ℓ := (Nat.le_div_iff_mul_le hk).mpr (by omega)
  have hℓ : 0 < ℓ := by omega
  have hm_pos_nat : 0 < k * ℓ := Nat.mul_pos hk hℓ
  have hm_le : k * ℓ ≤ n := Nat.mul_div_le n k
  have hn_le_2m : (n : ℝ) ≤ 2 * ((k : ℝ) * ℓ) := nat_le_two_mul_block hk hℓ rfl
  have hn_le_2m_nat : (n : ℝ) ≤ 2 * ((k * ℓ : ℕ) : ℝ) := by
    push_cast; exact hn_le_2m
  have hδ_low : 1 / ((k : ℝ) * ℓ) ≤ δ := by
    set m : ℝ := (k : ℝ) * ℓ
    have hm_pos : 0 < m := by positivity
    have hm_le2n : 1 / m ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_r]; linarith
    exact hm_le2n.trans hδ_lo
  have hkδ : 8 * δ * (k : ℝ) ≤ 1 := by
    calc 8 * δ * (k : ℝ) ≤ 8 * δ * (1 / (8 * δ)) :=
          mul_le_mul_of_nonneg_left hk_hi (by positivity)
      _ = 1 := mul_one_div_cancel (by positivity)
  have hβ_nn : 0 ≤ betaRate n d δ := betaRate_nonneg n d δ
  refine globalMinimaxRisk_le_of_prefix_estimator (m := k * ℓ) hm_le hδ0 hδ1 (by positivity)
    (pcaEstimator k ℓ δ) (measurable_pcaEstimator δ)
    (fun θ _ ↦ integrable_signLoss_pcaEstimator hk hd hδ0 hδ1 hkδ θ) fun θ hθt ↦ ?_
  by_cases hlow : ‖θ‖ ≤ betaRate (k * ℓ) d δ
  · let μ := gaussianMarkovMeasure (k * ℓ) d δ θ
    have hlem9 := lem9_pcaEstimator_expectation_floor_le hk hℓ hd hδ_low hδ1 hk_lo hk_hi hlow
    have htri : ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂μ ≤
        ∫ x, ‖pcaEstimator k ℓ δ x‖ ∂μ + ‖θ‖ := by
      have hn_int := integrable_norm_pcaEstimator (ℓ := ℓ) hk hd hδ0 hδ1 hkδ θ
      have hmono := integral_mono (integrable_signLoss_pcaEstimator hk hd hδ0 hδ1 hkδ θ)
        (hn_int.add (integrable_const ‖θ‖)) (fun x ↦ signLoss_le_add_norm _ _)
      change ∫ x, signLoss (pcaEstimator k ℓ δ x) θ ∂μ ≤
        ∫ x, (‖pcaEstimator k ℓ δ x‖ + ‖θ‖) ∂μ at hmono
      rw [integral_add hn_int (integrable_const ‖θ‖), integral_const, probReal_univ, one_smul]
        at hmono
      exact hmono
    have hβ_m : betaRate (k * ℓ) d δ ≤ Real.sqrt 2 * betaRate n d δ :=
      betaRate_mono_n_half hn hδ0 hn_le_2m_nat hm_pos_nat
    have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hβ_le : betaRate (k * ℓ) d δ ≤ (3 / 2 : ℝ) * betaRate n d δ :=
      hβ_m.trans (mul_le_mul_of_nonneg_right hsqrt2 hβ_nn)
    linarith
  · push Not at hlow
    have hθ_ne : θ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (betaRate_nonneg _ _ _) hlow)
    have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ_ne
    have hten := integral_signLoss_pcaEstimator_le_ten_psiRate hk hℓ hd hδ0 hδ1 hkδ hθ_ne
    rw [psiRate_def] at hten
    set m : ℝ := (k : ℝ) * ℓ
    have hm_pos : 0 < m := by positivity
    have hm_nat_pos : (0 : ℝ) < ((k * ℓ : ℕ) : ℝ) := by positivity
    have hinv_m : 1 / m ≤ 2 / (n : ℝ) := by
      rw [div_le_div_iff₀ hm_pos hn_r]; linarith
    set a : ℝ := Real.sqrt ((d : ℝ) / n)
    set b : ℝ := ((δ * (d : ℝ)) / n) ^ ((1 : ℝ) / 4)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have ha_le_βn : a ≤ betaRate n d δ := by rw [betaRate_def]; exact le_max_left _ _
    have hb_le_βn : b ≤ betaRate n d δ := by rw [betaRate_def]; exact le_max_right _ _
    have ha_le_βm : a ≤ betaRate (k * ℓ) d δ := by
      rw [betaRate_def]
      refine le_trans ?_ (le_max_left _ _)
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hm_nat_pos
        (by exact_mod_cast hm_le))
    have hb_le_βm : b ≤ betaRate (k * ℓ) d δ := by
      rw [betaRate_def]
      refine le_trans ?_ (le_max_right _ _)
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      exact div_le_div_of_nonneg_left (by positivity) hm_nat_pos (by exact_mod_cast hm_le)
    have ha_lt_θ : a < ‖θ‖ := ha_le_βm.trans_lt hlow
    have hb_lt_θ : b < ‖θ‖ := hb_le_βm.trans_lt hlow
    have hθ_le_sd : ‖θ‖ ≤ Real.sqrt (δ * (d : ℝ)) := hθt.trans ht_le
    have hterm1 : 20 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * ‖θ‖ ≤ 4 * a := by
      have hk_δ : (k : ℝ) * δ ≤ 1 / 8 := by
        have h1 := mul_le_mul_of_nonneg_right hk_hi hδ0
        rwa [show 1 / (8 * δ) * δ = 1 / 8 by field_simp [hδ_pos.ne']] at h1
      have hθ_sq : ‖θ‖ ^ 2 ≤ δ * (d : ℝ) :=
        ((sq_le_sq₀ hθ_pos.le (Real.sqrt_nonneg _)).mpr hθ_le_sd).trans_eq
          (Real.sq_sqrt (by positivity))
      have h_in : δ * (k : ℝ) ^ 2 / m * ‖θ‖ ^ 2 ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
        calc δ * (k : ℝ) ^ 2 / m * ‖θ‖ ^ 2
            = δ * (k : ℝ) ^ 2 * (1 / m) * ‖θ‖ ^ 2 := by ring
          _ ≤ δ * (k : ℝ) ^ 2 * (2 / (n : ℝ)) * (δ * (d : ℝ)) := by gcongr
          _ = 2 * ((k : ℝ) * δ) ^ 2 * ((d : ℝ) / n) := by ring
          _ ≤ 2 * (1 / 8 : ℝ) ^ 2 * ((d : ℝ) / n) := by gcongr
          _ ≤ (1 / 25 : ℝ) * ((d : ℝ) / n) := by
              have hdn0 : 0 ≤ (d : ℝ) / n := by positivity
              linarith
      have hsq : Real.sqrt (δ * (k : ℝ) ^ 2 / m) * ‖θ‖ ≤ (1 / 5 : ℝ) * a := by
        rw [← Real.sqrt_sq hθ_pos.le, ← Real.sqrt_mul (by positivity)]
        refine (Real.sqrt_le_sqrt h_in).trans_eq ?_
        rw [Real.sqrt_mul (by norm_num),
          show Real.sqrt (1 / 25 : ℝ) = 1 / 5 by
            rw [show (1 / 25 : ℝ) = (1 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      linarith
    have hterm2 : 20 * Real.sqrt ((d : ℝ) / m) ≤ 30 * a := twenty_sqrt_div_le_thirty hinv_m
    have hterm3 : 130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / ‖θ‖ ≤ 780 * b := by
      have hinv_k : 1 / (k : ℝ) ≤ 16 * δ := by
        rw [div_le_iff₀ hk_r]
        have h1 := mul_le_mul_of_nonneg_right hk_lo (by positivity : 0 ≤ 16 * δ)
        rw [one_div_mul_cancel (by positivity)] at h1
        linarith
      have h_in : (d : ℝ) / (m * (k : ℝ)) ≤ 32 * (δ * (d : ℝ) / n) := by
        calc (d : ℝ) / (m * (k : ℝ)) = (d : ℝ) * (1 / m) * (1 / (k : ℝ)) := by ring
          _ ≤ (d : ℝ) * (2 / (n : ℝ)) * (16 * δ) := by gcongr
          _ = 32 * (δ * (d : ℝ) / n) := by ring
      have h32 : Real.sqrt 32 ≤ 6 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hsq : Real.sqrt ((d : ℝ) / (m * (k : ℝ))) ≤ 6 * b ^ 2 := by
        rw [rpow_quarter_sq (by positivity)]
        calc Real.sqrt ((d : ℝ) / (m * (k : ℝ))) ≤ Real.sqrt (32 * (δ * (d : ℝ) / n)) :=
              Real.sqrt_le_sqrt h_in
          _ = Real.sqrt 32 * Real.sqrt (δ * (d : ℝ) / n) := Real.sqrt_mul (by positivity) _
          _ ≤ 6 * Real.sqrt (δ * (d : ℝ) / n) := by gcongr
      calc 130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / ‖θ‖
          ≤ 130 * (6 * b ^ 2) / ‖θ‖ := by gcongr
        _ ≤ 130 * (6 * b ^ 2) / b := by gcongr
        _ = 780 * b := by field_simp [hb_pos.ne']; ring
    have hterm4 : 100 * ((d : ℝ) / m) / ‖θ‖ ≤ 200 * a := by
      have h_in : (d : ℝ) / m ≤ 2 * a ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
        calc (d : ℝ) / m = (d : ℝ) * (1 / m) := by ring
          _ ≤ (d : ℝ) * (2 / (n : ℝ)) := mul_le_mul_of_nonneg_left hinv_m (Nat.cast_nonneg d)
          _ = 2 * ((d : ℝ) / n) := by ring
      calc 100 * ((d : ℝ) / m) / ‖θ‖
          ≤ 100 * (2 * a ^ 2) / ‖θ‖ := by gcongr
        _ ≤ 100 * (2 * a ^ 2) / a := by gcongr
        _ = 200 * a := by field_simp [ha_pos.ne']; ring
    have hexp : 10 * (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * ‖θ‖ ^ 2 +
        2 * Real.sqrt ((d : ℝ) / m) * ‖θ‖ +
        13 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) + 10 * (d : ℝ) / m) / ‖θ‖ =
        20 * Real.sqrt (δ * (k : ℝ) ^ 2 / m) * ‖θ‖ + 20 * Real.sqrt ((d : ℝ) / m) +
          130 * Real.sqrt ((d : ℝ) / (m * (k : ℝ))) / ‖θ‖ + 100 * ((d : ℝ) / m) / ‖θ‖ := by
      field_simp [hθ_pos.ne']; ring
    rw [hexp] at hten
    linarith

/-- Global minimax upper bound across the full bounded-signal regime `‖θ‖ ≤ √(δ * d)`
(`1 ≤ d ≤ n`, `0 ≤ δ ≤ 1 / 2`): `globalMinimaxRisk n d δ t ≤ 3700 * betaRate n d δ`. -/
theorem globalMinimaxRisk_le_betaRate {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) {t : ℝ} (ht_le : t ≤ Real.sqrt (δ * (d : ℝ))) :
    globalMinimaxRisk n d δ t ≤ 3700 * betaRate n d δ := by
  have hn : 0 < n := lt_of_lt_of_le hd hdn
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hβ_nn : 0 ≤ betaRate n d δ := betaRate_nonneg n d δ
  by_cases ht0 : t ≤ 0
  · have h0 : globalMinimaxRisk n d δ t ≤ 0 := by
      rw [globalMinimaxRisk_eq]
      have hof : (ENNReal.ofReal t).toReal = 0 := by
        rw [ENNReal.ofReal_eq_zero.mpr ht0]; simp
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (globalMinimaxERisk_le_ofReal n d δ t)).trans_eq hof
    linarith
  · push Not at ht0
    by_cases hδ_lo : 1 / 16 ≤ δ
    · exact (globalMinimaxRisk_highFlip_le_betaRate hd hdn hδ_lo hδ1 t).trans
        (by linarith)
    · push Not at hδ_lo
      by_cases hn32 : n ≤ 32
      · have hmono := globalMinimaxRisk_mono_flip n d hδ0 (by linarith)
          (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2) t
        have hhi := globalMinimaxRisk_highFlip_le_betaRate hd hdn (le_refl _)
          (by norm_num : (1 / 16 : ℝ) ≤ 1 / 2) t
        have hβ16 : betaRate n d (1 / 16) ≤ 2 * Real.sqrt ((d : ℝ) / n) := by
          rw [betaRate_def]
          refine max_le (by linarith [Real.sqrt_nonneg ((d : ℝ) / n)]) ?_
          have h1n : (1 : ℝ) ≤ 32 * ((d : ℝ) / n) := by
            have hn_le : (n : ℝ) ≤ 32 * (d : ℝ) := by
              have h1 : (n : ℝ) ≤ 32 := by exact_mod_cast hn32
              have h2 : (1 : ℝ) ≤ d := by exact_mod_cast hd
              nlinarith
            rw [mul_div_assoc', le_div_iff₀ hn_r]
            linarith
          have h_in : (1 / 16 : ℝ) * (d : ℝ) / n ≤ (4 * ((d : ℝ) / n)) ^ 2 := by
            have hdn0 : 0 ≤ (d : ℝ) / n := by positivity
            calc (1 / 16 : ℝ) * (d : ℝ) / n
                = (1 / 16 : ℝ) * 1 * ((d : ℝ) / n) := by ring
              _ ≤ (1 / 16 : ℝ) * (32 * ((d : ℝ) / n)) * ((d : ℝ) / n) := by gcongr
              _ = 2 * ((d : ℝ) / n) ^ 2 := by ring
              _ ≤ (4 * ((d : ℝ) / n)) ^ 2 := by nlinarith [sq_nonneg ((d : ℝ) / n)]
          have hsq := (Real.sqrt_le_sqrt h_in).trans_eq (Real.sqrt_sq (by positivity))
          rw [← rpow_quarter_sq (by positivity)] at hsq
          exact (sq_le_sq₀ (Real.rpow_nonneg (by positivity) _) (by positivity)).mp
            (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))
        have hsqrt_β : Real.sqrt ((d : ℝ) / n) ≤ betaRate n d δ := by
          rw [betaRate_def]; exact le_max_left _ _
        linarith
      · push Not at hn32
        by_cases hδ2n : 2 / (n : ℝ) ≤ δ
        · exact (globalMinimaxRisk_midFlip_le_betaRate hd hdn hδ2n hδ_lo ht_le).trans
            (by linarith)
        · push Not at hδ2n
          set δ' : ℝ := 2 / (n : ℝ)
          have hn33 : (33 : ℝ) ≤ n := by exact_mod_cast hn32
          have hδ'_lt : δ' < 1 / 16 := by
            dsimp [δ']
            rw [div_lt_iff₀ hn_r]
            linarith
          have hδ'_half : δ' ≤ 1 / 2 := by linarith
          have ht_le' : t ≤ Real.sqrt (δ' * (d : ℝ)) :=
            ht_le.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hδ2n.le (Nat.cast_nonneg d)))
          have hmono := globalMinimaxRisk_mono_flip n d hδ0 hδ2n.le hδ'_half t
          have hmid := globalMinimaxRisk_midFlip_le_betaRate hd hdn (le_refl δ') hδ'_lt ht_le'
          have hβ2n : betaRate n d δ' ≤ 2 * Real.sqrt ((d : ℝ) / n) := by
            rw [betaRate_def]
            refine max_le (by linarith [Real.sqrt_nonneg ((d : ℝ) / n)]) ?_
            have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
            have h_in : δ' * (d : ℝ) / n ≤ (4 * ((d : ℝ) / n)) ^ 2 := by
              dsimp [δ']
              have hdn0 : 0 ≤ (d : ℝ) / n := by positivity
              have h2d : 2 * (d : ℝ) ≤ 16 * (d : ℝ) ^ 2 := by nlinarith
              calc (2 / (n : ℝ)) * (d : ℝ) / n
                  = (2 * (d : ℝ)) / (n : ℝ) ^ 2 := by ring
                _ ≤ (16 * (d : ℝ) ^ 2) / (n : ℝ) ^ 2 :=
                    div_le_div_of_nonneg_right h2d (sq_nonneg _)
                _ = (4 * ((d : ℝ) / n)) ^ 2 := by ring
            have hsq := (Real.sqrt_le_sqrt h_in).trans_eq (Real.sqrt_sq (by positivity))
            rw [← rpow_quarter_sq (by positivity)] at hsq
            exact (sq_le_sq₀ (Real.rpow_nonneg (by positivity) _) (by positivity)).mp
              (hsq.trans_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))
          have hsqrt_β : Real.sqrt ((d : ℝ) / n) ≤ betaRate n d δ := by
            rw [betaRate_def]; exact le_max_left _ _
          linarith

/-- Global minimax upper bound on the unit ball `‖θ‖ ≤ 1` when `1 ≤ δ * d` (`1 ≤ d ≤ n`,
`0 ≤ δ ≤ 1 / 2`): `globalMinimaxRisk n d δ t ≤ 3700 * betaRate n d δ` for all `t ≤ 1`. -/
theorem globalMinimaxRisk_one_le_betaRate {n d : ℕ} (hd : 1 ≤ d) (hdn : d ≤ n) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) (hδd : 1 ≤ δ * (d : ℝ)) {t : ℝ} (ht1 : t ≤ 1) :
    globalMinimaxRisk n d δ t ≤ 3700 * betaRate n d δ :=
  globalMinimaxRisk_le_betaRate hd hdn hδ0 hδ1 (ht1.trans (Real.le_sqrt_of_sq_le (by linarith)))

end MinimaxUpperBounds

end Papers.arxiv_2206_02455
