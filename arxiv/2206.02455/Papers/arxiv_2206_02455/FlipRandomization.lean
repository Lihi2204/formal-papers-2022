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

public import Papers.arxiv_2206_02455.KnownFlipUpperPrep

import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.Composition.Comp

/-!
# Prefix Marginals, GLM Sample-Mean Bound, and Sign-Randomization Monotonicity

Prefix-marginal invariance, GLM (`δ = 0`) sample-mean upper bounds, and data-processing
monotonicity in the flip probability `δ` via Markov sign randomization for *Mean Estimation in
High-Dimensional Binary Markov Gaussian Mixture Models* (`arXiv:2206.02455`) under standard Lean
axioms:

1. **Prefix marginal invariance**: `gaussianMarkovMeasure_map_take` shows that restricting to the
   first `m ≤ n` samples yields `gaussianMarkovMeasure m d δ θ`, enabling block PCA estimators of
   arbitrary block size `k` without requiring `k ∣ n`, together with prefix-estimator minimax risk
   bridges `localMinimaxRisk_le_of_prefix_estimator` and `globalMinimaxRisk_le_of_prefix_estimator`.
2. **GLM upper bound (`δ = 0`)**: `empMeanEstimator`, `integral_signLoss_empMeanEstimator_zero_le`,
   `glm_localMinimaxRisk_le`, and `globalMinimaxRisk_zero_le`.
3. **Sign-randomization kernel and monotonicity (Remark 1)**: `flipRandomizationKernel`,
   `gaussianMarkovMeasure_bind_flipRandomizationKernel`, `localMinimaxERisk_mono_flip`,
   `localMinimaxRisk_mono_flip`, and `globalMinimaxRisk_mono_flip` for `0 ≤ δ ≤ δ' ≤ 1 / 2`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Eq. `\eqref{eq: minimax rates -- Gaussian location model}` (`δ = 0`): `empMeanEstimator`,
    `integral_signLoss_empMeanEstimator_zero_le`, `glm_localMinimaxRisk_le`,
    `globalMinimaxRisk_zero_le`.
  - Section 1.1 data-processing argument and Appendix A.1, Remark
    `\ref{rk:remark-delta-at-least-1-over-n}`: `flipRandomizationKernel`,
    `gaussianMarkovMeasure_bind_flipRandomizationKernel`, `localMinimaxERisk_mono_flip`,
    `localMinimaxRisk_mono_flip`, `globalMinimaxRisk_mono_flip`.

## Formalization Notes

None for the prefix marginal invariance, GLM sample-mean bounds, and sign-randomization
monotonicity formalized in this module.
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

private lemma unitClamped_eq (p : ℝ) :
    unitClamped p =
      ⟨min (max p 0) 1, le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩ := rfl

private lemma boolBernoulli_eq (p : ℝ) :
    boolBernoulli p = ProbabilityTheory.bernoulliMeasure true false (unitClamped p) := rfl

/-! ### 1. Prefix Marginal Preservation and Estimator Risk Bridges -/

section PrefixMarginals

private lemma stdGaussianNoiseMeasure_map_take {n m d : ℕ} (hmn : m ≤ n) :
    (stdGaussianNoiseMeasure n d).map (fun z (j : Fin m) ↦ z ⟨j.val, by omega⟩) =
      stdGaussianNoiseMeasure m d := by
  have hpi : iIndepFun (fun i : Fin n ↦ fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦ z i)
      (stdGaussianNoiseMeasure n d) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hinj : Function.Injective (fun j : Fin m ↦ (⟨j.val, by omega⟩ : Fin n)) := by
    intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  have hind : iIndepFun (fun j : Fin m ↦ fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      z ⟨j.val, by omega⟩) (stdGaussianNoiseMeasure n d) := hpi.precomp hinj
  rw [hind.map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply _).aemeasurable),
    stdGaussianNoiseMeasure_def]
  congr 1
  funext j
  change (stdGaussianNoiseMeasure n d).map (fun z ↦ z ⟨j.val, by omega⟩) = _
  rw [stdGaussianNoiseMeasure_def]
  exact (measurePreserving_eval (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
    ⟨j.val, by omega⟩).map_eq

/-- Restricting a Gaussian-Markov observation vector `X₁^n` to its prefix `X₁^m` (`m ≤ n`)
preserves the exact model law `gaussianMarkovMeasure m d δ θ`. -/
theorem gaussianMarkovMeasure_map_take {n m d : ℕ} (hmn : m ≤ n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure n d δ θ).map (fun x (j : Fin m) ↦ x ⟨j.val, by omega⟩) =
      gaussianMarkovMeasure m d δ θ := by
  let takeX : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun x j ↦ x ⟨j.val, by omega⟩
  have htakeX : Measurable takeX := Measurable.of_eval fun j ↦ measurable_pi_apply _
  have ham : 0 + m ≤ n := by omega
  have hs : (markovSignMeasure n δ).map (shiftWindow ham) = markovSignMeasure m δ :=
    markovSignMeasure_map_shiftWindow ham hδ0 hδ1
  have hz : (stdGaussianNoiseMeasure n d).map takeX = stdGaussianNoiseMeasure m d :=
    stdGaussianNoiseMeasure_map_take hmn
  have hjoint : (gaussianMarkovJointMeasure n d δ).map (Prod.map (shiftWindow ham) takeX) =
      gaussianMarkovJointMeasure m d δ := by
    rw [gaussianMarkovJointMeasure_def, gaussianMarkovJointMeasure_def,
      ← Measure.map_prod_map _ _ (measurable_shiftWindow ham) htakeX, hs, hz]
  have hcomm : takeX ∘ gaussianMarkovSample θ =
      gaussianMarkovSample θ ∘ Prod.map (shiftWindow ham) takeX := by
    ext sz j : 2
    dsimp only [Function.comp_apply, takeX, Prod.map]
    rw [gaussianMarkovSample_apply, gaussianMarkovSample_apply]
    dsimp only
    rw [shiftWindow_apply]
    simp only [Fin.val_succ, zero_add]
    rfl
  rw [gaussianMarkovMeasure_def, gaussianMarkovMeasure_def,
    Measure.map_map htakeX (measurable_gaussianMarkovSample θ), hcomm,
    ← Measure.map_map (measurable_gaussianMarkovSample θ)
      ((measurable_shiftWindow ham).prodMap htakeX),
    hjoint]

lemma localMinimaxERisk_le_ofReal (n d : ℕ) (δ t : ℝ) :
    localMinimaxERisk n d δ t ≤ ENNReal.ofReal t := by
  refine (localMinimaxERisk_le_det (fun _ ↦ 0) measurable_const).trans (iSup_le fun θ ↦ ?_)
  have hloss : signLoss 0 θ.1 = t := by rw [signLoss_zero_left, θ.2]
  simp_rw [hloss, lintegral_const, measure_univ, mul_one]
  exact le_rfl

lemma globalMinimaxERisk_le_ofReal (n d : ℕ) (δ t : ℝ) :
    (⨅ (κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (_ : IsMarkovKernel κ),
      ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ ≤ t},
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x))
          ∂(gaussianMarkovMeasure n d δ θ.1)) ≤ ENNReal.ofReal t := by
  refine iInf₂_le_of_le (Kernel.deterministic (fun _ ↦ 0) measurable_const)
    (Kernel.isMarkovKernel_deterministic measurable_const) (iSup_le fun θ ↦ ?_)
  have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (signLoss y θ.1)) := by
    simp only [signLoss_def]
    exact ((measurable_norm.comp (measurable_id.sub measurable_const)).min
      (measurable_norm.comp (measurable_id.add measurable_const))).ennreal_ofReal
  simp_rw [Kernel.deterministic_apply, lintegral_dirac' _ hm, signLoss_zero_left, lintegral_const,
    measure_univ, mul_one]
  exact ENNReal.ofReal_le_ofReal θ.2

lemma localMinimaxRisk_le_of_prefix_estimator {n m d : ℕ} (hmn : m ≤ n) {δ t B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hB0 : 0 ≤ B)
    (est : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hest : Measurable est)
    (hint : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = t →
      Integrable (fun x ↦ signLoss (est x) θ) (gaussianMarkovMeasure m d δ θ))
    (hbd : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ = t →
      ∫ x, signLoss (est x) θ ∂(gaussianMarkovMeasure m d δ θ) ≤ B) :
    localMinimaxRisk n d δ t ≤ B := by
  let takeX : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun x j ↦ x ⟨j.val, by omega⟩
  have htakeX : Measurable takeX := Measurable.of_eval fun j ↦ measurable_pi_apply _
  let estN : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := est ∘ takeX
  have hestN : Measurable estN := hest.comp htakeX
  have herisk : localMinimaxERisk n d δ t ≤ ENNReal.ofReal B := by
    refine (localMinimaxERisk_le_det estN hestN).trans (iSup_le fun θ ↦ ?_)
    have hm_loss : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (signLoss (est x) θ.1)) := by
      simp only [signLoss_def]
      exact ((measurable_norm.comp (hest.sub measurable_const)).min
        (measurable_norm.comp (hest.add measurable_const))).ennreal_ofReal
    have hmap_int : ∫⁻ x, ENNReal.ofReal (signLoss (estN x) θ.1)
          ∂(gaussianMarkovMeasure n d δ θ.1) =
        ∫⁻ y, ENNReal.ofReal (signLoss (est y) θ.1) ∂(gaussianMarkovMeasure m d δ θ.1) := by
      rw [← gaussianMarkovMeasure_map_take hmn hδ0 hδ1 θ.1, lintegral_map hm_loss htakeX]
      rfl
    rw [hmap_int, ← ofReal_integral_eq_lintegral_ofReal (hint θ.1 θ.2)
      (ae_of_all _ fun _ ↦ signLoss_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (hbd θ.1 θ.2)
  rw [localMinimaxRisk_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herisk).trans_eq (ENNReal.toReal_ofReal hB0)

lemma globalMinimaxRisk_le_of_prefix_estimator {n m d : ℕ} (hmn : m ≤ n) {δ t B : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hB0 : 0 ≤ B)
    (est : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (hest : Measurable est)
    (hint : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ t →
      Integrable (fun x ↦ signLoss (est x) θ) (gaussianMarkovMeasure m d δ θ))
    (hbd : ∀ θ : EuclideanSpace ℝ (Fin d), ‖θ‖ ≤ t →
      ∫ x, signLoss (est x) θ ∂(gaussianMarkovMeasure m d δ θ) ≤ B) :
    globalMinimaxRisk n d δ t ≤ B := by
  let takeX : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun x j ↦ x ⟨j.val, by omega⟩
  have htakeX : Measurable takeX := Measurable.of_eval fun j ↦ measurable_pi_apply _
  let estN : (Fin n → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) := est ∘ takeX
  have hestN : Measurable estN := hest.comp htakeX
  have herisk : (⨅ (κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (_ : IsMarkovKernel κ),
      ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ ≤ t},
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x))
          ∂(gaussianMarkovMeasure n d δ θ.1)) ≤ ENNReal.ofReal B := by
    refine iInf₂_le_of_le (Kernel.deterministic estN hestN)
      (Kernel.isMarkovKernel_deterministic hestN) (iSup_le fun θ ↦ ?_)
    have hm_y : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (signLoss y θ.1)) := by
      simp only [signLoss_def]
      exact ((measurable_norm.comp (measurable_id.sub measurable_const)).min
        (measurable_norm.comp (measurable_id.add measurable_const))).ennreal_ofReal
    have hm_loss : Measurable (fun x : Fin m → EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (signLoss (est x) θ.1)) := by
      simp only [signLoss_def]
      exact ((measurable_norm.comp (hest.sub measurable_const)).min
        (measurable_norm.comp (hest.add measurable_const))).ennreal_ofReal
    simp_rw [Kernel.deterministic_apply, lintegral_dirac' _ hm_y]
    have hmap_int : ∫⁻ x, ENNReal.ofReal (signLoss (estN x) θ.1)
          ∂(gaussianMarkovMeasure n d δ θ.1) =
        ∫⁻ y, ENNReal.ofReal (signLoss (est y) θ.1) ∂(gaussianMarkovMeasure m d δ θ.1) := by
      rw [← gaussianMarkovMeasure_map_take hmn hδ0 hδ1 θ.1, lintegral_map hm_loss htakeX]
      rfl
    rw [hmap_int, ← ofReal_integral_eq_lintegral_ofReal (hint θ.1 θ.2)
      (ae_of_all _ fun _ ↦ signLoss_nonneg _ _)]
    exact ENNReal.ofReal_le_ofReal (hbd θ.1 θ.2)
  rw [globalMinimaxRisk_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top herisk).trans_eq (ENNReal.toReal_ofReal hB0)

end PrefixMarginals

/-! ### 2. GLM Sample-Mean Estimator (`empMeanEstimator`) and `δ = 0` Upper Bound -/

section GLMEstimator

/-- Empirical sample-mean estimator `n⁻¹ ∑_{j=1}^n X_j` for the Gaussian location model (`δ = 0`,
Eq. `(2)`). -/
@[expose] noncomputable def empMeanEstimator {n d : ℕ}
    (X : Fin n → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, X j

lemma empMeanEstimator_def {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d)) :
    empMeanEstimator X = ((n : ℝ)⁻¹) • ∑ j : Fin n, X j := rfl

@[simp] lemma empMeanEstimator_apply {n d : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin d) :
    (empMeanEstimator X).ofLp i = (n : ℝ)⁻¹ * ∑ j : Fin n, (X j).ofLp i := by
  rw [empMeanEstimator_def]
  simp

@[fun_prop] lemma measurable_empMeanEstimator {n d : ℕ} :
    Measurable (empMeanEstimator (n := n) (d := d)) := by
  change Measurable fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦
    ((n : ℝ)⁻¹) • ∑ j : Fin n, X j
  have hsum : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin n, X j) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
  exact hsum.const_smul ((n : ℝ)⁻¹)

lemma integrable_norm_sq_stdGaussian_eval {n d : ℕ} (δ : ℝ) (j : Fin n) :
    Integrable (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ‖sz.2 j‖) (gaussianMarkovJointMeasure n d δ) := by
  let P := gaussianMarkovJointMeasure n d δ
  have hm_j : Measurable (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      sz.2 j) := (measurable_pi_apply j).comp measurable_snd
  have hmap : P.map (fun sz ↦ sz.2 j) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    rw [show (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦ sz.2 j) =
        Function.eval j ∘ Prod.snd from rfl,
      ← Measure.map_map (measurable_pi_apply j) measurable_snd]
    simp only [P, gaussianMarkovJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
      stdGaussianNoiseMeasure_def]
    exact (measurePreserving_eval
      (fun _ : Fin n ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) j).map_eq
  have hid : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (P.map (fun sz ↦ sz.2 j)) := by
    rw [hmap]
    exact (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable
      one_le_two |>.norm
  exact (integrable_map_measure continuous_norm.aestronglyMeasurable hm_j.aemeasurable).mp hid

private lemma integral_norm_sq_stdGaussian (d : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d := by
  have hmp : MeasurePreserving (WithLp.toLp 2)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨(PiLp.continuous_toLp 2 _).measurable, map_pi_eq_stdGaussian⟩
  have hid_eq : ∫ y : Fin d → ℝ, ‖WithLp.toLp 2 y‖ ^ 2
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (f := fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) (by fun_prop)).symm
  rw [← hid_eq]
  simp_rw [EuclideanSpace.real_norm_sq_eq]
  have hid_sq : Integrable (fun r : ℝ ↦ r ^ 2) (gaussianReal 0 1) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
  have hint_a (a : Fin d) :
      Integrable (fun y : Fin d → ℝ ↦ (y a) ^ 2) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) :=
    (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
      hid_sq
  rw [integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
  have hcoord (a : Fin d) :
      ∫ y : Fin d → ℝ, (y a) ^ 2 ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = 1 := by
    have hmp' := measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) a
    have hm := integral_map (μ := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
      hmp'.measurable.aemeasurable (f := fun r : ℝ ↦ r ^ 2) (by fun_prop)
    rw [hmp'.map_eq] at hm
    rw [← hm]
    have hv := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))] at hv
    simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at hv
    linarith [show ((1 : ℝ≥0) : ℝ) = 1 by norm_num]
  simp_rw [hcoord]
  simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

private lemma markovSignMeasure_zero_ae_const (n : ℕ) :
    ∀ᵐ s ∂(markovSignMeasure n 0), ∀ j : Fin (n + 1), s j = s 0 := by
  rw [ae_iff]
  have hzero : ∀ s : Fin (n + 1) → Bool, (¬ ∀ j : Fin (n + 1), s j = s 0) →
      (markovSignMeasure n 0) {s} = 0 := by
    intro s hs
    have hstep : ∃ i : Fin n, s i.succ ≠ s i.castSucc := by
      by_contra hnone
      push Not at hnone
      apply hs
      intro j
      induction j using Fin.induction with
      | zero => rfl
      | succ i ih => exact (hnone i).trans ih
    obtain ⟨i₀, hi₀⟩ := hstep
    rw [markovSignMeasure_singleton le_rfl zero_le_one s]
    have hfac0 : ENNReal.ofReal (if s i₀.succ = s i₀.castSucc then 1 - (0 : ℝ) else 0) = 0 := by
      rw [ite_eq_right hi₀]; simp
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hfac0, mul_zero]
  let B : Set (Fin (n + 1) → Bool) := {s | ¬ ∀ j : Fin (n + 1), s j = s 0}
  have hB : B = ⋃ s ∈ Finset.univ.filter (· ∈ B), ({s} : Set (Fin (n + 1) → Bool)) := by
    ext s; simp [B]
  change (markovSignMeasure n 0) B = 0
  rw [hB, measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
    (fun _ _ ↦ .of_discrete)]
  refine Finset.sum_eq_zero fun s hs ↦ hzero s ?_
  simpa [B] using (Finset.mem_filter.mp hs).2

private lemma integrable_signLoss_empMeanEstimator {n d : ℕ} {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ signLoss (empMeanEstimator x) θ) (gaussianMarkovMeasure n d δ θ) := by
  have hm : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      signLoss (empMeanEstimator x) θ) := by
    simp only [signLoss_def]
    exact (measurable_norm.comp (measurable_empMeanEstimator.sub measurable_const)).min
      (measurable_norm.comp (measurable_empMeanEstimator.add measurable_const))
  rw [gaussianMarkovMeasure_def,
    integrable_map_measure hm.aestronglyMeasurable (measurable_gaussianMarkovSample θ).aemeasurable]
  let P := gaussianMarkovJointMeasure n d δ
  have hdom : Integrable (fun sz : (Fin (n + 1) → Bool) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      2 * ‖θ‖ + (n : ℝ)⁻¹ * ∑ j : Fin n, ‖sz.2 j‖) P :=
    (integrable_const (2 * ‖θ‖)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦
        integrable_norm_sq_stdGaussian_eval δ j).const_mul _)
  refine Integrable.mono' hdom (hm.comp (measurable_gaussianMarkovSample θ)).aestronglyMeasurable
    (ae_of_all _ fun sz ↦ ?_)
  dsimp only [Function.comp_apply, Pi.add_apply]
  rw [Real.norm_of_nonneg (signLoss_nonneg _ _)]
  have h1 := signLoss_le_add_norm (empMeanEstimator (gaussianMarkovSample θ sz)) θ
  have h2 : ‖empMeanEstimator (gaussianMarkovSample θ sz)‖ ≤
      ‖θ‖ + (n : ℝ)⁻¹ * ∑ j : Fin n, ‖sz.2 j‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empMeanEstimator_def]
    · rw [empMeanEstimator_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ j : Fin n, gaussianMarkovSample θ sz j‖ ≤
          ∑ j : Fin n, (‖θ‖ + ‖sz.2 j‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [gaussianMarkovSample_apply]
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, norm_signVal, one_mul]
      calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, gaussianMarkovSample θ sz j‖
          ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, (‖θ‖ + ‖sz.2 j‖) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n : ℝ)⁻¹ * ((n : ℝ) * ‖θ‖ + ∑ j : Fin n, ‖sz.2 j‖) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
        _ = ‖θ‖ + (n : ℝ)⁻¹ * ∑ j : Fin n, ‖sz.2 j‖ := by
            field_simp [Nat.cast_ne_zero.mpr hn.ne']
  linarith

/-- Exact `δ = 0` GLM upper bound: for `0 < n` and any `θ : EuclideanSpace ℝ (Fin d)`,
`E[signLoss (empMeanEstimator X) θ] ≤ √(d / n)`. -/
theorem integral_signLoss_empMeanEstimator_zero_le {n d : ℕ} (hn : 0 < n)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ∫ x, signLoss (empMeanEstimator x) θ ∂(gaussianMarkovMeasure n d 0 θ) ≤
      Real.sqrt ((d : ℝ) / n) := by
  have hm : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
      signLoss (empMeanEstimator x) θ) := by
    simp only [signLoss_def]
    exact (measurable_norm.comp (measurable_empMeanEstimator.sub measurable_const)).min
      (measurable_norm.comp (measurable_empMeanEstimator.add measurable_const))
  rw [gaussianMarkovMeasure_def,
    integral_map (measurable_gaussianMarkovSample θ).aemeasurable hm.aestronglyMeasurable]
  let ν := stdGaussianNoiseMeasure n d
  have hae_s : ∀ᵐ sz ∂(gaussianMarkovJointMeasure n d 0),
      ∀ j : Fin (n + 1), sz.1 j = sz.1 0 := by
    rw [gaussianMarkovJointMeasure_def]
    exact QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
      (markovSignMeasure_zero_ae_const n)
  have hpt_ae : ∀ᵐ sz ∂(gaussianMarkovJointMeasure n d 0),
      signLoss (empMeanEstimator (gaussianMarkovSample θ sz)) θ ≤
        ‖((n : ℝ)⁻¹) • ∑ j : Fin n, sz.2 j‖ := by
    refine hae_s.mono fun sz hconst ↦ ?_
    have heq : empMeanEstimator (gaussianMarkovSample θ sz) =
        signVal (sz.1 0) • θ + ((n : ℝ)⁻¹) • ∑ j : Fin n, sz.2 j := by
      rw [empMeanEstimator_def]
      have hsum : ∑ j : Fin n, gaussianMarkovSample θ sz j =
          (n : ℝ) • (signVal (sz.1 0) • θ) + ∑ j : Fin n, sz.2 j := by
        simp_rw [gaussianMarkovSample_apply, hconst _, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_smul]
    rw [heq]
    cases hs0 : sz.1 0 with
    | true =>
      rw [signVal_true, one_smul]
      exact (signLoss_le_norm_sub _ _).trans_eq (by simp)
    | false =>
      rw [signVal_false, neg_one_smul]
      exact (signLoss_le_norm_add _ _).trans_eq (by simp)
  have hint_lhs : Integrable (fun sz ↦
      signLoss (empMeanEstimator (gaussianMarkovSample θ sz)) θ)
      (gaussianMarkovJointMeasure n d 0) :=
    (integrable_map_measure hm.aestronglyMeasurable
      (measurable_gaussianMarkovSample θ).aemeasurable).mp
      (integrable_signLoss_empMeanEstimator θ)
  let c : Fin n → ℝ := fun _ ↦ (Real.sqrt (n : ℝ))⁻¹
  have hc_sum : ∑ j : Fin n, c j ^ 2 = 1 := by
    simp only [c, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne')
  have hlaw : HasLaw (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin n, c j • z j)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) ν :=
    hasLaw_weightedSum_stdGaussian hc_sum
  have hnorm_eq : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
      ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ =
        (Real.sqrt (n : ℝ))⁻¹ * ‖∑ j : Fin n, c j • z j‖ := fun z ↦ by
    have hvec : ((n : ℝ)⁻¹) • ∑ j : Fin n, z j =
        (Real.sqrt (n : ℝ))⁻¹ • ∑ j : Fin n, c j • z j := by
      rw [Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul]
      congr 1
      have hsq : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      exact hsq.symm
    rw [hvec, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hZ_memLp : MemLp (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖) 2 ν := by
    have h1 : MemLp (fun y : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt (n : ℝ))⁻¹ * ‖y‖) 2
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
      (IsGaussian.memLp_two_id (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm.const_mul _
    have h2 : MemLp (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (Real.sqrt (n : ℝ))⁻¹ * ‖∑ j : Fin n, c j • z j‖) 2 ν :=
      (memLp_map_measure_iff
        (continuous_const.mul continuous_norm).aestronglyMeasurable hlaw.aemeasurable).mp
        (hlaw.map_eq ▸ h1)
    simpa only [← hnorm_eq] using h2
  have hZ_int : Integrable (fun sz : (Fin (n + 1) → Bool) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      ‖((n : ℝ)⁻¹) • ∑ j : Fin n, sz.2 j‖) (gaussianMarkovJointMeasure n d 0) := by
    rw [gaussianMarkovJointMeasure_def]
    exact (hZ_memLp.integrable one_le_two).comp_snd (markovSignMeasure n 0)
  have hmono : ∫ sz, signLoss (empMeanEstimator (gaussianMarkovSample θ sz)) θ
        ∂(gaussianMarkovJointMeasure n d 0) ≤
      ∫ z, ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ ∂ν := by
    refine (integral_mono_ae hint_lhs hZ_int hpt_ae).trans_eq ?_
    rw [gaussianMarkovJointMeasure_def]
    have hsnd : ν = ((markovSignMeasure n 0).prod ν).map Prod.snd := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    conv_rhs => rw [hsnd]
    have hsum : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin n, z j) :=
      Finset.measurable_sum Finset.univ fun j _ ↦ measurable_pi_apply j
    have hm_n : Measurable (fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖) :=
      measurable_norm.comp (hsum.const_smul ((n : ℝ)⁻¹))
    exact (integral_map measurable_snd.aemeasurable hm_n.aestronglyMeasurable).symm
  have hsq_eval : ∫ z, ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ ^ 2 ∂ν = (d : ℝ) / n := by
    have hpt_sq : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
        ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ ^ 2 =
          (n : ℝ)⁻¹ * ‖∑ j : Fin n, c j • z j‖ ^ 2 := fun z ↦ by
      rw [hnorm_eq, mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    simp_rw [hpt_sq, integral_const_mul]
    have hlaw_int := integral_map hlaw.aemeasurable
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (by fun_prop)
    rw [hlaw.map_eq, integral_norm_sq_stdGaussian d] at hlaw_int
    rw [← hlaw_int, div_eq_inv_mul]
  have hcs : (∫ z, ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ ∂ν) ^ 2 ≤
      ∫ z, ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ ^ 2 ∂ν := by
    have hv : 0 ≤ variance (fun z ↦ ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖) ν :=
      variance_nonneg _ _
    rw [variance_eq_sub hZ_memLp] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  have hbound : ∫ z, ‖((n : ℝ)⁻¹) • ∑ j : Fin n, z j‖ ∂ν ≤ Real.sqrt ((d : ℝ) / n) := by
    rw [hsq_eval] at hcs
    exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hcs.trans_eq (Real.sq_sqrt (by positivity)).symm)
  exact hmono.trans hbound

/-- Local minimax upper bound for the Gaussian location model (`δ = 0`, Eq. `(2)`):
`localMinimaxRisk n d 0 t ≤ min t √(d / n)` for `0 < n` and `0 ≤ t`. -/
theorem glm_localMinimaxRisk_le {n d : ℕ} (hn : 0 < n) {t : ℝ} (ht0 : 0 ≤ t) :
    localMinimaxRisk n d 0 t ≤ min t (Real.sqrt ((d : ℝ) / n)) := by
  refine le_min ?_ ?_
  · rw [localMinimaxRisk_eq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (localMinimaxERisk_le_ofReal n d 0 t)).trans_eq
      (ENNReal.toReal_ofReal ht0)
  · exact localMinimaxRisk_le_of_prefix_estimator (le_refl n) le_rfl zero_le_one
      (Real.sqrt_nonneg _) empMeanEstimator measurable_empMeanEstimator
      (fun θ _ ↦ integrable_signLoss_empMeanEstimator θ)
      (fun θ _ ↦ integral_signLoss_empMeanEstimator_zero_le hn θ)

/-- Global minimax upper bound for the Gaussian location model (`δ = 0`):
`globalMinimaxRisk n d 0 t ≤ √(d / n)` for `0 < n` and all `t : ℝ`. -/
theorem globalMinimaxRisk_zero_le {n d : ℕ} (hn : 0 < n) (t : ℝ) :
    globalMinimaxRisk n d 0 t ≤ Real.sqrt ((d : ℝ) / n) :=
  globalMinimaxRisk_le_of_prefix_estimator (le_refl n) le_rfl zero_le_one (Real.sqrt_nonneg _)
    empMeanEstimator measurable_empMeanEstimator
    (fun θ _ ↦ integrable_signLoss_empMeanEstimator θ)
    (fun θ _ ↦ integral_signLoss_empMeanEstimator_zero_le hn θ)

end GLMEstimator

/-! ### 3. Sign-Randomization Kernel and Monotonicity in `δ` (Remark 1) -/

section FlipRandomization

private lemma measure_finsetSum_apply {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : ι → Measure α) {A : Set α} (hA : MeasurableSet A) :
    (∑ i : ι, μ i) A = ∑ i : ι, μ i A := by
  rw [← Measure.sum_fintype, Measure.sum_apply _ hA, tsum_fintype]

/-- Markov kernel that artificially increases the flip probability from `δ` to `δ'`
(`0 ≤ δ ≤ δ' ≤ 1 / 2`) by multiplying each coordinate `X_j` by `signVal (T_{j+1})`, where
`T₀^n ~ markovSignMeasure n η` with `η = (δ' - δ) / (1 - 2 * δ)` (or `0` when `δ ≥ 1 / 2`). -/
@[expose] noncomputable def flipRandomizationKernel (n d : ℕ) (δ δ' : ℝ) :
    Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun x :=
    let η := if δ < 1 / 2 then (δ' - δ) / (1 - 2 * δ) else 0
    ∑ t : Fin (n + 1) → Bool,
      markovSignMeasure n η {t} • Measure.dirac (fun j ↦ signVal (t j.succ) • x j)
  measurable' := by
    rw [Measure.measurable_measure]
    intro A hA
    let η := if δ < 1 / 2 then (δ' - δ) / (1 - 2 * δ) else 0
    have heq : (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        (∑ t : Fin (n + 1) → Bool,
          markovSignMeasure n η {t} • Measure.dirac (fun j ↦ signVal (t j.succ) • x j)) A) =
        fun x ↦ ∑ t : Fin (n + 1) → Bool,
          markovSignMeasure n η {t} *
            A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun j ↦ signVal (t j.succ) • x j) := by
      ext x
      rw [measure_finsetSum_apply _ hA]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
      rfl
    rw [heq]
    refine Finset.measurable_sum Finset.univ fun t _ ↦ Measurable.const_mul ?_ _
    have hm_t : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        fun j ↦ signVal (t j.succ) • x j) :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_smul (signVal (t j.succ))
    exact (measurable_const.indicator hA).comp hm_t

lemma flipRandomizationKernel_def (n d : ℕ) (δ δ' : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    flipRandomizationKernel n d δ δ' x =
      let η := if δ < 1 / 2 then (δ' - δ) / (1 - 2 * δ) else 0
      ∑ t : Fin (n + 1) → Bool,
        markovSignMeasure n η {t} • Measure.dirac (fun j ↦ signVal (t j.succ) • x j) := rfl

@[simp] lemma flipRandomizationKernel_apply (n d : ℕ) (δ δ' : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    flipRandomizationKernel n d δ δ' x =
      ∑ t : Fin (n + 1) → Bool,
        markovSignMeasure n (if δ < 1 / 2 then (δ' - δ) / (1 - 2 * δ) else 0) {t} •
          Measure.dirac (fun j ↦ signVal (t j.succ) • x j) := rfl

instance isMarkovKernel_flipRandomizationKernel (n d : ℕ) (δ δ' : ℝ) :
    IsMarkovKernel (flipRandomizationKernel n d δ δ') where
  isProbabilityMeasure x := ⟨by
    let η := if δ < 1 / 2 then (δ' - δ) / (1 - 2 * δ) else 0
    rw [flipRandomizationKernel_apply, measure_finsetSum_apply _ MeasurableSet.univ]
    have hsum : ∑ t : Fin (n + 1) → Bool,
        (markovSignMeasure n η {t} •
          Measure.dirac (fun j : Fin n ↦ signVal (t j.succ) • x j)) Set.univ =
        ∑ t : Fin (n + 1) → Bool, markovSignMeasure n η {t} := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_apply, smul_eq_mul, measure_univ, mul_one]
    dsimp only [η] at hsum ⊢
    rw [hsum, ← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
      (fun _ _ ↦ .of_discrete),
      show (⋃ t ∈ (Finset.univ : Finset (Fin (n + 1) → Bool)),
        ({t} : Set (Fin (n + 1) → Bool))) = Set.univ by ext t; simp,
      measure_univ]⟩

private lemma unitClamped_coe_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ((unitClamped p : unitInterval) : ℝ) = p := by
  rw [unitClamped_eq]
  change min (max p 0) 1 = p
  rw [max_eq_left hp0, min_eq_left hp1]

private lemma boolBernoulli_true_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolBernoulli p {true} = ENNReal.ofReal p := by
  rw [boolBernoulli_eq, bernoulliMeasure_apply_of_mem_of_notMem _
    (measurableSet_singleton true) (Set.mem_singleton true) (by decide),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitClamped_coe_eq hp0 hp1]

private lemma boolBernoulli_false_eq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    boolBernoulli p {false} = ENNReal.ofReal (1 - p) := by
  rw [boolBernoulli_eq, bernoulliMeasure_apply_of_notMem_of_mem _
    (measurableSet_singleton false) (by decide) (Set.mem_singleton false),
    ← ENNReal.ofReal_coe_nnreal, unitInterval.coe_toNNReal, unitInterval.coe_symm_eq,
    unitClamped_coe_eq hp0 hp1]

private lemma measure_eq_of_singleton' {α : Type*} [Finite α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ ν : Measure α)
    (h : ∀ x : α, μ {x} = ν {x}) : μ = ν := by
  classical
  let _ := Fintype.ofFinite α
  ext A _
  rw [show A = ⋃ x ∈ Finset.univ.filter (· ∈ A), ({x} : Set α) by ext x; simp,
    measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ .of_discrete),
    measure_biUnion_finset (fun x _ y _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ .of_discrete)]
  exact Finset.sum_congr rfl fun x _ ↦ h x

private lemma boolBernoulli_prod_map_xor {δ η δ' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : δ * (1 - η) + (1 - δ) * η = δ') :
    ((boolBernoulli δ).prod (boolBernoulli η)).map (fun p ↦ xor p.1 p.2) = boolBernoulli δ' := by
  have hδ'0 : 0 ≤ δ' := by nlinarith
  have hδ'1 : δ' ≤ 1 := by nlinarith
  refine measure_eq_of_singleton' _ _ fun b ↦ ?_
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b)]
  cases b with
  | true =>
    have hpre : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {true} =
        {(true, false)} ∪ {(false, true)} := by
      ext ⟨a, c⟩; cases a <;> cases c <;> simp
    have hdisj : Disjoint ({(true, false)} : Set (Bool × Bool)) {(false, true)} :=
      Set.disjoint_singleton.mpr (by decide)
    rw [hpre, measure_union hdisj .of_discrete, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
      boolBernoulli_true_eq hδ0 hδ1, boolBernoulli_false_eq hη0 hη1,
      boolBernoulli_false_eq hδ0 hδ1, boolBernoulli_true_eq hη0 hη1,
      boolBernoulli_true_eq hδ'0 hδ'1,
      ← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity), h]
  | false =>
    have hpre : (fun p : Bool × Bool ↦ xor p.1 p.2) ⁻¹' {false} =
        {(true, true)} ∪ {(false, false)} := by
      ext ⟨a, c⟩; cases a <;> cases c <;> simp
    have hdisj : Disjoint ({(true, true)} : Set (Bool × Bool)) {(false, false)} :=
      Set.disjoint_singleton.mpr (by decide)
    rw [hpre, measure_union hdisj .of_discrete, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
      boolBernoulli_true_eq hδ0 hδ1, boolBernoulli_true_eq hη0 hη1,
      boolBernoulli_false_eq hδ0 hδ1, boolBernoulli_false_eq hη0 hη1,
      boolBernoulli_false_eq hδ'0 hδ'1,
      ← ENNReal.ofReal_mul hδ0, ← ENNReal.ofReal_mul (by linarith),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; linarith

private lemma boolBernoulli_half_prod_map_beq :
    ((boolBernoulli (1 / 2)).prod (boolBernoulli (1 / 2))).map (fun p ↦ p.1 == p.2) =
      boolBernoulli (1 / 2) := by
  refine measure_eq_of_singleton' _ _ fun b ↦ ?_
  rw [Measure.map_apply .of_discrete (measurableSet_singleton b)]
  cases b with
  | true =>
    have hpre : (fun p : Bool × Bool ↦ p.1 == p.2) ⁻¹' {true} =
        {(true, true)} ∪ {(false, false)} := by
      ext ⟨a, c⟩; cases a <;> cases c <;> simp
    have hdisj : Disjoint ({(true, true)} : Set (Bool × Bool)) {(false, false)} :=
      Set.disjoint_singleton.mpr (by decide)
    rw [hpre, measure_union hdisj .of_discrete, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
      boolBernoulli_true_eq (by norm_num) (by norm_num),
      boolBernoulli_false_eq (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  | false =>
    have hpre : (fun p : Bool × Bool ↦ p.1 == p.2) ⁻¹' {false} =
        {(true, false)} ∪ {(false, true)} := by
      ext ⟨a, c⟩; cases a <;> cases c <;> simp
    have hdisj : Disjoint ({(true, false)} : Set (Bool × Bool)) {(false, true)} :=
      Set.disjoint_singleton.mpr (by decide)
    rw [hpre, measure_union hdisj .of_discrete, ← Set.singleton_prod_singleton,
      ← Set.singleton_prod_singleton, Measure.prod_prod, Measure.prod_prod,
      boolBernoulli_true_eq (by norm_num) (by norm_num),
      boolBernoulli_false_eq (by norm_num) (by norm_num),
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

private lemma markovPathFromInnovations_beq {n : ℕ} (s₀ t₀ : Bool) (f g : Fin n → Bool) :
    (fun j ↦ markovPathFromInnovations (s₀, f) j == markovPathFromInnovations (t₀, g) j) =
      markovPathFromInnovations (s₀ == t₀, fun i ↦ xor (f i) (g i)) := by
  ext j
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    simp only [markovPathFromInnovations_succ, ← ih]
    cases markovPathFromInnovations (s₀, f) i.castSucc <;>
      cases markovPathFromInnovations (t₀, g) i.castSucc <;>
      cases f i <;> cases g i <;> rfl

private lemma markovSignMeasure_prod_map_beq {n : ℕ} {δ η δ' : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (h : δ * (1 - η) + (1 - δ) * η = δ') :
    ((markovSignMeasure n δ).prod (markovSignMeasure n η)).map (fun st j ↦ st.1 j == st.2 j) =
      markovSignMeasure n δ' := by
  let μ₁ := markovInnovationMeasure n δ
  let μ₂ := markovInnovationMeasure n η
  let π₁ := Measure.pi fun _ : Fin n ↦ boolBernoulli δ
  let π₂ := Measure.pi fun _ : Fin n ↦ boolBernoulli η
  let π₁₂ := Measure.pi fun _ : Fin n ↦ (boolBernoulli δ).prod (boolBernoulli η)
  let φ : (Fin n → Bool × Bool) → (Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
  have hφ_eq : π₁₂.map φ = π₁.prod π₂ := by
    refine measure_eq_of_singleton' _ _ fun ⟨f, g⟩ ↦ ?_
    rw [Measure.map_apply .of_discrete (measurableSet_singleton (f, g))]
    have hpre : φ ⁻¹' {(f, g)} = Set.univ.pi (fun i ↦ {(f i, g i)}) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, φ, Prod.ext_iff,
        funext_iff]
      exact ⟨fun h i ↦ ⟨h.1 i, h.2 i⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2⟩⟩
    have hfs : ({f} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ {f i}) := by
      ext x; simp [funext_iff]
    have hgs : ({g} : Set (Fin n → Bool)) = Set.univ.pi (fun i ↦ {g i}) := by
      ext x; simp [funext_iff]
    rw [hpre, Measure.pi_pi, ← Set.singleton_prod_singleton, Measure.prod_prod, hfs, hgs,
      Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod]
  have hpi_xor : (π₁.prod π₂).map (fun fg i ↦ xor (fg.1 i) (fg.2 i)) =
      Measure.pi fun _ : Fin n ↦ boolBernoulli δ' := by
    rw [← hφ_eq, Measure.map_map .of_discrete .of_discrete]
    change π₁₂.map (fun p i ↦ xor (p i).1 (p i).2) = _
    rw [Measure.pi_map_pi (f := fun _ : Fin n ↦ fun p : Bool × Bool ↦ xor p.1 p.2)
      (fun _ ↦ .of_discrete)]
    congr 1; funext _
    exact boolBernoulli_prod_map_xor hδ0 hδ1 hη0 hη1 h
  let ψ : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)) →
      (Bool × Bool) × ((Fin n → Bool) × (Fin n → Bool)) :=
    fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have hψ_eq : (μ₁.prod μ₂).map ψ =
      ((boolBernoulli (1 / 2)).prod (boolBernoulli (1 / 2))).prod (π₁.prod π₂) := by
    refine measure_eq_of_singleton' _ _ fun ⟨⟨a, b⟩, ⟨f, g⟩⟩ ↦ ?_
    rw [Measure.map_apply .of_discrete (measurableSet_singleton _)]
    have hpre : ψ ⁻¹' {((a, b), (f, g))} = {((a, f), (b, g))} := by
      ext ⟨⟨a', f'⟩, ⟨b', g'⟩⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ψ, Prod.ext_iff]
      exact ⟨by tauto, by tauto⟩
    rw [hpre, ← Set.singleton_prod_singleton, Measure.prod_prod]
    simp only [μ₁, μ₂, markovInnovationMeasure_def]
    rw [← @Set.singleton_prod_singleton _ _ a f, ← @Set.singleton_prod_singleton _ _ b g,
      Measure.prod_prod, Measure.prod_prod,
      ← @Set.singleton_prod_singleton _ _ (a, b) (f, g), Measure.prod_prod,
      ← @Set.singleton_prod_singleton _ _ a b, ← @Set.singleton_prod_singleton _ _ f g,
      Measure.prod_prod, Measure.prod_prod]
    ring
  have hcomb : (μ₁.prod μ₂).map (fun p ↦ (p.1.1 == p.2.1, fun i ↦ xor (p.1.2 i) (p.2.2 i))) =
      markovInnovationMeasure n δ' := by
    have hcomp : (fun p : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)) ↦
          (p.1.1 == p.2.1, fun i ↦ xor (p.1.2 i) (p.2.2 i))) =
        Prod.map (fun q : Bool × Bool ↦ q.1 == q.2)
          (fun fg : (Fin n → Bool) × (Fin n → Bool) ↦ fun i ↦ xor (fg.1 i) (fg.2 i)) ∘ ψ := rfl
    rw [hcomp, ← Measure.map_map .of_discrete .of_discrete, hψ_eq,
      ← Measure.map_prod_map _ _ .of_discrete .of_discrete,
      boolBernoulli_half_prod_map_beq, hpi_xor, markovInnovationMeasure_def]
  rw [markovSignMeasure_def, markovSignMeasure_def, markovSignMeasure_def,
    Measure.map_prod_map _ _ (markovPathFromInnovations_measurable n)
      (markovPathFromInnovations_measurable n),
    Measure.map_map .of_discrete
      ((markovPathFromInnovations_measurable n).prodMap (markovPathFromInnovations_measurable n))]
  have hcomp_path : (fun st : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦
        fun j ↦ st.1 j == st.2 j) ∘
        Prod.map markovPathFromInnovations markovPathFromInnovations =
      markovPathFromInnovations ∘
        (fun p : (Bool × (Fin n → Bool)) × (Bool × (Fin n → Bool)) ↦
          (p.1.1 == p.2.1, fun i ↦ xor (p.1.2 i) (p.2.2 i))) := by
    ext ⟨⟨s₀, f⟩, ⟨t₀, g⟩⟩ j
    exact congrFun (markovPathFromInnovations_beq s₀ t₀ f g) j
  rw [hcomp_path, ← Measure.map_map (markovPathFromInnovations_measurable n) .of_discrete, hcomb]

private lemma stdGaussianNoiseMeasure_map_signMul {n d : ℕ} (t : Fin (n + 1) → Bool) :
    (stdGaussianNoiseMeasure n d).map (fun z j ↦ signVal (t j.succ) • z j) =
      stdGaussianNoiseMeasure n d := by
  rw [stdGaussianNoiseMeasure_def,
    Measure.pi_map_pi (fun j ↦ ((continuous_const_smul _).measurable).aemeasurable)]
  congr 1; funext j
  cases ht : t j.succ with
  | true => simp [Measure.map_id']
  | false =>
    simp only [signVal_false, neg_one_smul]
    exact stdGaussian_map (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))

/-- Pushing `gaussianMarkovMeasure n d δ θ` through `flipRandomizationKernel n d δ δ'` yields
`gaussianMarkovMeasure n d δ' θ` for every `0 ≤ δ ≤ δ' ≤ 1 / 2`. -/
theorem gaussianMarkovMeasure_bind_flipRandomizationKernel (n d : ℕ) {δ δ' : ℝ}
    (hδ0 : 0 ≤ δ) (hδδ' : δ ≤ δ') (hδ' : δ' ≤ 1 / 2)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure n d δ θ).bind (flipRandomizationKernel n d δ δ') =
      gaussianMarkovMeasure n d δ' θ := by
  let η : ℝ := if δ < 1 / 2 then (δ' - δ) / (1 - 2 * δ) else 0
  have hη0 : 0 ≤ η := by
    dsimp [η]; split_ifs with hlt
    · exact div_nonneg (by linarith) (by linarith)
    · exact le_rfl
  have hη1 : η ≤ 1 := by
    dsimp [η]; split_ifs with hlt
    · rw [div_le_one (by linarith)]; linarith
    · exact zero_le_one
  have hη_eq : δ * (1 - η) + (1 - δ) * η = δ' := by
    dsimp [η]; split_ifs with hlt
    · have hne : 1 - 2 * δ ≠ 0 := by linarith
      rw [one_sub_div hne, mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hne]
      ring
    · have hδ_eq : δ = 1 / 2 := le_antisymm (hδδ'.trans hδ') (not_lt.mp hlt)
      linarith
  have hδ1 : δ ≤ 1 := hδδ'.trans (hδ'.trans (by norm_num))
  ext A hA
  rw [Measure.bind_apply hA (flipRandomizationKernel n d δ δ').aemeasurable]
  have hpt : ∀ x : Fin n → EuclideanSpace ℝ (Fin d),
      flipRandomizationKernel n d δ δ' x A =
        ∑ t : Fin (n + 1) → Bool, markovSignMeasure n η {t} *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun j ↦ signVal (t j.succ) • x j) := fun x ↦ by
    rw [flipRandomizationKernel_apply, measure_finsetSum_apply _ hA]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    rfl
  simp_rw [hpt]
  have hm_ind (t : Fin (n + 1) → Bool) :
      Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
        markovSignMeasure n η {t} *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun j ↦ signVal (t j.succ) • x j)) :=
    Measurable.const_mul ((measurable_const.indicator hA).comp
      (Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_smul (signVal (t j.succ)))) _
  rw [lintegral_finsetSum _ fun t _ ↦ hm_ind t]
  have hterm : ∀ t : Fin (n + 1) → Bool,
      ∫⁻ x, markovSignMeasure n η {t} *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun j ↦ signVal (t j.succ) • x j)
          ∂(gaussianMarkovMeasure n d δ θ) =
        markovSignMeasure n η {t} *
          ((gaussianMarkovMeasure n d δ θ).map (fun x j ↦ signVal (t j.succ) • x j)) A :=
    fun t ↦ by
      have hm_f : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          fun j ↦ signVal (t j.succ) • x j) :=
        Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_smul (signVal (t j.succ))
      have hm_ind' : Measurable (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (fun j ↦ signVal (t j.succ) • x j)) :=
        (measurable_const.indicator hA).comp hm_f
      rw [lintegral_const_mul _ hm_ind',
        ← lintegral_map (measurable_const.indicator hA) hm_f, lintegral_indicator hA,
        setLIntegral_one]
  simp_rw [hterm]
  have hmap_t : ∀ t : Fin (n + 1) → Bool,
      (gaussianMarkovMeasure n d δ θ).map (fun x j ↦ signVal (t j.succ) • x j) =
        ((markovSignMeasure n δ).prod (stdGaussianNoiseMeasure n d)).map
          (fun sz ↦ gaussianMarkovSample θ (fun j ↦ sz.1 j == t j, sz.2)) := fun t ↦ by
    let flipX : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → EuclideanSpace ℝ (Fin d)) :=
      fun x j ↦ signVal (t j.succ) • x j
    have hflipX : Measurable flipX :=
      Measurable.of_eval fun j ↦ (measurable_pi_apply j).const_smul (signVal (t j.succ))
    have hcomm : flipX ∘ gaussianMarkovSample θ =
        (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          gaussianMarkovSample θ (fun j ↦ sz.1 j == t j, sz.2)) ∘ Prod.map id flipX := by
      ext sz j : 2
      dsimp only [Function.comp_apply, flipX, Prod.map]
      simp only [gaussianMarkovSample_apply, smul_add, smul_smul, signVal_beq,
        mul_comm (signVal (t j.succ))]
      rfl
    have hjoint : (gaussianMarkovJointMeasure n d δ).map (Prod.map id flipX) =
        (markovSignMeasure n δ).prod (stdGaussianNoiseMeasure n d) := by
      rw [gaussianMarkovJointMeasure_def, ← Measure.map_prod_map _ _ measurable_id hflipX,
        Measure.map_id, stdGaussianNoiseMeasure_map_signMul t]
    have hm_map : Measurable
        (fun sz : (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) ↦
          gaussianMarkovSample θ (fun j ↦ sz.1 j == t j, sz.2)) :=
      (measurable_gaussianMarkovSample θ).comp
        (((Measurable.of_discrete (f := fun s : Fin (n + 1) → Bool ↦ fun j ↦ s j == t j)).comp
          measurable_fst).prodMk measurable_snd)
    rw [gaussianMarkovMeasure_def, Measure.map_map hflipX (measurable_gaussianMarkovSample θ),
      hcomm, ← Measure.map_map hm_map (measurable_id.prodMap hflipX), hjoint]
  simp_rw [hmap_t]
  have hrhs : gaussianMarkovMeasure n d δ' θ A =
      (((markovSignMeasure n δ).prod (markovSignMeasure n η)).prod
        (stdGaussianNoiseMeasure n d)).map
        (fun stz ↦ gaussianMarkovSample θ (fun j ↦ stz.1.1 j == stz.1.2 j, stz.2)) A := by
    rw [gaussianMarkovMeasure_def, gaussianMarkovJointMeasure_def,
      ← markovSignMeasure_prod_map_beq hδ0 hδ1 hη0 hη1 hη_eq]
    conv_lhs =>
      rw [← Measure.map_id (μ := stdGaussianNoiseMeasure n d)]
    rw [Measure.map_prod_map _ _ .of_discrete measurable_id,
      Measure.map_map (measurable_gaussianMarkovSample θ) (.prodMap .of_discrete measurable_id)]
    rfl
  rw [hrhs]
  have hm_g : Measurable (fun stz : ((Fin (n + 1) → Bool) × (Fin (n + 1) → Bool)) ×
      (Fin n → EuclideanSpace ℝ (Fin d)) ↦
      gaussianMarkovSample θ (fun j ↦ stz.1.1 j == stz.1.2 j, stz.2)) :=
    (measurable_gaussianMarkovSample θ).comp
      (((Measurable.of_discrete (f := fun st : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool) ↦
        fun j ↦ st.1 j == st.2 j)).comp measurable_fst).prodMk measurable_snd)
  rw [Measure.map_apply hm_g hA]
  let P1 := (markovSignMeasure n δ).prod (stdGaussianNoiseMeasure n d)
  let F : (Fin (n + 1) → Bool) →
      (Fin (n + 1) → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)) →
        Fin n → EuclideanSpace ℝ (Fin d) :=
    fun t sz ↦ gaussianMarkovSample θ (fun j ↦ sz.1 j == t j, sz.2)
  have hm_F (t : Fin (n + 1) → Bool) : Measurable (F t) :=
    (measurable_gaussianMarkovSample θ).comp
      (((Measurable.of_discrete (f := fun s : Fin (n + 1) → Bool ↦ fun j ↦ s j == t j)).comp
        measurable_fst).prodMk measurable_snd)
  have hpre_eq : ∀ t, P1 (F t ⁻¹' A) = (P1.map (F t)) A := fun t ↦
    (Measure.map_apply (hm_F t) hA).symm
  dsimp only [F, P1] at hpre_eq
  simp_rw [← hpre_eq]
  have hprod_eq : (((markovSignMeasure n δ).prod (markovSignMeasure n η)).prod
      (stdGaussianNoiseMeasure n d))
      ((fun stz ↦ gaussianMarkovSample θ (fun j ↦ stz.1.1 j == stz.1.2 j, stz.2)) ⁻¹' A) =
      ∑ t : Fin (n + 1) → Bool, markovSignMeasure n η {t} * P1 (F t ⁻¹' A) := by
    rw [Measure.prod_apply (hA.preimage hm_g)]
    have hswap : ∫⁻ st : (Fin (n + 1) → Bool) × (Fin (n + 1) → Bool),
        stdGaussianNoiseMeasure n d (Prod.mk st ⁻¹'
          ((fun stz ↦ gaussianMarkovSample θ (fun j ↦ stz.1.1 j == stz.1.2 j, stz.2)) ⁻¹' A))
        ∂((markovSignMeasure n δ).prod (markovSignMeasure n η)) =
        ∫⁻ t, (∫⁻ s, stdGaussianNoiseMeasure n d (Prod.mk (s, t) ⁻¹'
          ((fun stz ↦ gaussianMarkovSample θ (fun j ↦ stz.1.1 j == stz.1.2 j, stz.2)) ⁻¹' A))
          ∂(markovSignMeasure n δ)) ∂(markovSignMeasure n η) := by
      rw [lintegral_prod_symm _ (.of_discrete)]
    rw [hswap, lintegral_fintype]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [mul_comm, Measure.prod_apply (hA.preimage (hm_F t))]
    rfl
  exact hprod_eq.symm

/-- Data-processing monotonicity of `localMinimaxERisk` in `δ` for `0 ≤ δ ≤ δ' ≤ 1 / 2`. -/
theorem localMinimaxERisk_mono_flip (n d : ℕ) {δ δ' : ℝ} (hδ0 : 0 ≤ δ) (hδδ' : δ ≤ δ')
    (hδ' : δ' ≤ 1 / 2) (t : ℝ) :
    localMinimaxERisk n d δ t ≤ localMinimaxERisk n d δ' t := by
  let ρ := flipRandomizationKernel n d δ δ'
  refine le_iInf₂ fun κ hκ ↦ ?_
  refine (iInf₂_le (κ ∘ₖ ρ) (Kernel.IsMarkovKernel.comp κ ρ)).trans ?_
  refine iSup_le fun θ ↦ le_trans ?_ (le_iSup (fun u : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ = t} ↦
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y u.1) ∂(κ x))
      ∂(gaussianMarkovMeasure n d δ' u.1)) θ)
  have hm_loss : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (signLoss y θ.1)) := by
    simp only [signLoss_def]
    exact ((measurable_norm.comp (measurable_id.sub measurable_const)).min
      (measurable_norm.comp (measurable_id.add measurable_const))).ennreal_ofReal
  have hm_inner : Measurable (fun x' : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x')) :=
    Measurable.lintegral_kernel_prod_right (hm_loss.comp measurable_snd)
  have hcomp_eq : (fun x ↦ ∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂((κ ∘ₖ ρ) x)) =
      fun x ↦ ∫⁻ x', (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x')) ∂(ρ x) := by
    ext x
    exact Kernel.lintegral_comp κ ρ x hm_loss
  rw [hcomp_eq, ← Measure.lintegral_bind ρ.aemeasurable hm_inner.aemeasurable,
    gaussianMarkovMeasure_bind_flipRandomizationKernel n d hδ0 hδδ' hδ' θ.1]

/-- Data-processing monotonicity of `localMinimaxRisk` in `δ` for `0 ≤ δ ≤ δ' ≤ 1 / 2`. -/
theorem localMinimaxRisk_mono_flip (n d : ℕ) {δ δ' : ℝ} (hδ0 : 0 ≤ δ) (hδδ' : δ ≤ δ')
    (hδ' : δ' ≤ 1 / 2) (t : ℝ) :
    localMinimaxRisk n d δ t ≤ localMinimaxRisk n d δ' t := by
  have hfin : localMinimaxERisk n d δ' t ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (localMinimaxERisk_le_ofReal n d δ' t)
  exact ENNReal.toReal_mono hfin (localMinimaxERisk_mono_flip n d hδ0 hδδ' hδ' t)

/-- Data-processing monotonicity of `globalMinimaxRisk` in `δ` for `0 ≤ δ ≤ δ' ≤ 1 / 2`. -/
theorem globalMinimaxRisk_mono_flip (n d : ℕ) {δ δ' : ℝ} (hδ0 : 0 ≤ δ) (hδδ' : δ ≤ δ')
    (hδ' : δ' ≤ 1 / 2) (t : ℝ) :
    globalMinimaxRisk n d δ t ≤ globalMinimaxRisk n d δ' t := by
  let ρ := flipRandomizationKernel n d δ δ'
  have hfin : (⨅ (κ : Kernel (Fin n → EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
      (_ : IsMarkovKernel κ),
      ⨆ θ : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ ≤ t},
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x))
          ∂(gaussianMarkovMeasure n d δ' θ.1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (globalMinimaxERisk_le_ofReal n d δ' t)
  refine ENNReal.toReal_mono hfin (le_iInf₂ fun κ hκ ↦ ?_)
  refine (iInf₂_le (κ ∘ₖ ρ) (Kernel.IsMarkovKernel.comp κ ρ)).trans (iSup_le fun θ ↦ ?_)
  refine le_trans ?_ (le_iSup (fun u : {θ : EuclideanSpace ℝ (Fin d) // ‖θ‖ ≤ t} ↦
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (signLoss y u.1) ∂(κ x))
      ∂(gaussianMarkovMeasure n d δ' u.1)) θ)
  have hm_loss : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      ENNReal.ofReal (signLoss y θ.1)) := by
    simp only [signLoss_def]
    exact ((measurable_norm.comp (measurable_id.sub measurable_const)).min
      (measurable_norm.comp (measurable_id.add measurable_const))).ennreal_ofReal
  have hm_inner : Measurable (fun x' : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x')) :=
    Measurable.lintegral_kernel_prod_right (hm_loss.comp measurable_snd)
  have hcomp_eq : (fun x ↦ ∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂((κ ∘ₖ ρ) x)) =
      fun x ↦ ∫⁻ x', (∫⁻ y, ENNReal.ofReal (signLoss y θ.1) ∂(κ x')) ∂(ρ x) := by
    ext x
    exact Kernel.lintegral_comp κ ρ x hm_loss
  rw [hcomp_eq, ← Measure.lintegral_bind ρ.aemeasurable hm_inner.aemeasurable,
    gaussianMarkovMeasure_bind_flipRandomizationKernel n d hδ0 hδδ' hδ' θ.1]

end FlipRandomization

end Papers.arxiv_2206_02455
