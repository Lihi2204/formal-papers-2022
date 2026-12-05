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

public import Papers.arxiv_2206_02455.FlipEstimation
public import Papers.arxiv_2206_02455.KnownFlipUpperThm1
public import TauCeti.Probability.Independence.DisjointBlocks

import PaperLib.Probability.Moments.Cantelli
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Moments.Bernstein

/-!
# Sample-Splitting Windows, Sign-Invariance, and Three-Stage Markov Factorization

Sample-splitting projections, global sign-negation invariance, marginal law preservation,
three-stage Markov factorization bounds, and half-threshold empirical gain concentration for the
unknown-flip estimation algorithm of *Mean Estimation in High-Dimensional Binary Markov Gaussian
Mixture Models* (`arXiv:2206.02455`) under standard Lean axioms:

1. **Sample-splitting blocks**: `sampleBlockA`, `sampleBlockB`, `sampleBlockCRaw`, `sampleBlockC`
   on `Fin (3 * n) → EuclideanSpace ℝ (Fin d)` together with measurability and window identities.
2. **Sign-negation invariance**: `empBlockCov_neg`, `pcaEstimator_neg`, `corrEstimator_neg`,
   `flipEstimator_neg`.
3. **Fixed-initial-sign Markov law and marginalization**: `stepInnovNoiseMeasure`,
   `fixedStartMarkovSample`, `fixedStartMarkovSample_prob_eq_of_negInvariant`, and window
   marginalization lemmas `gaussianMarkovMeasure_map_sampleBlock{A,B,CRaw,C}` and
   `gaussianMarkovMeasure_map_prefix`.
4. **Three-stage Markov factorization**: `threeStage_signInvariant_prob_mul_le` and
   `threeStage_signInvariant_prob_sub_le` chaining three dependent Markov blocks for
   sign-invariant adaptive events in Steps A, B, and C.
5. **Half-threshold empirical gain concentration**:
   `one_sub_div_le_measureReal_empiricalGainEvent_half` and
   `one_sub_div_le_measureReal_empiricalGoodEvent_half` for `1 / (2 * k * ℓ) ≤ δ ≤ 1`.
6. **Prefix good-event, disjoint-block moments, and 1D slice bounds**:
   `one_sub_ten_div_le_prefix_of_empiricalGoodEvent`,
   `integral_sum_pow_four_le_of_disjointBlocks`, `markov_abs_sq_le`,
   `sq_tail_band_prob_ge`, and `prob_oneDim_gaussianMarkov_ge_of_slice`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section `\ref{sec:Mean-estimation-under}`, Algorithm
    `\ref{alg:Mean estimation with unknown delta}` and Appendix
    `\ref{sec: proofs for joint estimation}`: `sampleBlockA`, `sampleBlockB`, `sampleBlockCRaw`,
    `sampleBlockC`, `fixedStartMarkovSample_prob_eq_of_negInvariant`,
    `threeStage_signInvariant_prob_mul_le`, `threeStage_signInvariant_prob_sub_le`,
    `one_sub_div_le_measureReal_empiricalGoodEvent_half`.

## Formalization Notes

None for the sample-splitting factorization and half-threshold lemmas formalized in this module.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2206_02455

/-! ### 1. Sample-Splitting Windows and Sign-Negation Invariance -/

section SampleWindows

/-- First block `X₁^n` of length `1 * n` extracted from `X : Fin (3 * n) → E`. -/
def sampleBlockA {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    Fin (1 * n) → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ X ⟨j.val, by omega⟩

lemma sampleBlockA_def {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    sampleBlockA X = fun j ↦ X ⟨j.val, by omega⟩ := by rfl

@[simp] lemma sampleBlockA_apply {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d))
    (j : Fin (1 * n)) :
    sampleBlockA X j = X ⟨j.val, by omega⟩ := by rfl

@[fun_prop] lemma measurable_sampleBlockA {n d : ℕ} :
    Measurable (sampleBlockA (n := n) (d := d)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨j.val, by omega⟩ : Fin (3 * n))

/-- Second block `X_{n+1}^{n+2*(n/2)}` of even length `2 * (n / 2)` for Step B. -/
def sampleBlockB {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ X ⟨n + j.val, by omega⟩

lemma sampleBlockB_def {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    sampleBlockB X = fun j ↦ X ⟨n + j.val, by omega⟩ := by rfl

@[simp] lemma sampleBlockB_apply {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d))
    (j : Fin (2 * (n / 2))) :
    sampleBlockB X j = X ⟨n + j.val, by omega⟩ := by rfl

@[fun_prop] lemma measurable_sampleBlockB {n d : ℕ} :
    Measurable (sampleBlockB (n := n) (d := d)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨n + j.val, by omega⟩ : Fin (3 * n))

/-- Full third block `X_{2n+1}^{3n}` of length `n`. -/
def sampleBlockCRaw {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ X ⟨2 * n + j.val, by omega⟩

lemma sampleBlockCRaw_def {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    sampleBlockCRaw X = fun j ↦ X ⟨2 * n + j.val, by omega⟩ := by rfl

@[simp] lemma sampleBlockCRaw_apply {n d : ℕ} (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d))
    (j : Fin n) :
    sampleBlockCRaw X j = X ⟨2 * n + j.val, by omega⟩ := by rfl

@[fun_prop] lemma measurable_sampleBlockCRaw {n d : ℕ} :
    Measurable (sampleBlockCRaw (n := n) (d := d)) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨2 * n + j.val, by omega⟩ : Fin (3 * n))

/-- Sub-block of length `k * ℓ ≤ n` from the third sample-splitting window `X_{2n+1}^{3n}`. -/
def sampleBlockC {n d k ℓ : ℕ} (hkℓ : k * ℓ ≤ n)
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) :=
  fun j ↦ X ⟨2 * n + j.val, by omega⟩

lemma sampleBlockC_def {n d k ℓ : ℕ} (hkℓ : k * ℓ ≤ n)
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    sampleBlockC hkℓ X = fun j ↦ X ⟨2 * n + j.val, by omega⟩ := by rfl

@[simp] lemma sampleBlockC_apply {n d k ℓ : ℕ} (hkℓ : k * ℓ ≤ n)
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) (j : Fin (k * ℓ)) :
    sampleBlockC hkℓ X j = X ⟨2 * n + j.val, by omega⟩ := by rfl

lemma sampleBlockC_eq_take_sampleBlockCRaw {n d k ℓ : ℕ} (hkℓ : k * ℓ ≤ n)
    (X : Fin (3 * n) → EuclideanSpace ℝ (Fin d)) :
    sampleBlockC hkℓ X = fun j ↦ sampleBlockCRaw X ⟨j.val, by omega⟩ := by rfl

@[fun_prop] lemma measurable_sampleBlockC {n d k ℓ : ℕ} (hkℓ : k * ℓ ≤ n) :
    Measurable (sampleBlockC (n := n) (d := d) hkℓ) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply (⟨2 * n + j.val, by omega⟩ : Fin (3 * n))

private lemma blockSampleAvg_neg {d k ℓ : ℕ} (Y : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))
    (i : Fin ℓ) :
    blockSampleAvg k ℓ (-Y) i = -blockSampleAvg k ℓ Y i := by
  simp only [blockSampleAvg_def, Pi.neg_apply, Finset.sum_neg_distrib, smul_neg]

/-- Global sign negation leaves the empirical block covariance matrix invariant. -/
lemma empBlockCov_neg {d k ℓ : ℕ} (Y : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    empBlockCov k ℓ (-Y) = empBlockCov k ℓ Y := by
  ext a b
  simp only [empBlockCov_def, blockSampleAvg_neg, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, PiLp.neg_apply, smul_eq_mul, neg_mul_neg]

/-- Global sign negation leaves `pcaEstimator` invariant. -/
lemma pcaEstimator_neg {d k ℓ : ℕ} (δ : ℝ) (Y : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) :
    pcaEstimator k ℓ δ (-Y) = pcaEstimator k ℓ δ Y := by
  simp only [pcaEstimator_def, empBlockCov_neg]

/-- Global sign negation leaves `corrEstimator` invariant. -/
lemma corrEstimator_neg {d m : ℕ} (θsharp : EuclideanSpace ℝ (Fin d))
    (Y : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    corrEstimator m θsharp (-Y) = corrEstimator m θsharp Y := by
  simp only [corrEstimator_def, Pi.neg_apply, inner_neg_neg]

/-- Global sign negation leaves `flipEstimator` invariant. -/
lemma flipEstimator_neg {d m : ℕ} (θsharp : EuclideanSpace ℝ (Fin d))
    (Y : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    flipEstimator m θsharp (-Y) = flipEstimator m θsharp Y := by
  simp only [flipEstimator_def, corrEstimator_neg]

end SampleWindows

/-! ### 2. Fixed-Initial-Sign Law and Window Marginalization -/

section FixedStartAndMarginalization

/-- Product law of `m` i.i.d. Markov sign flips and `m` isotropic Gaussian noise vectors. -/
noncomputable def stepInnovNoiseMeasure (m d : ℕ) (δ : ℝ) :
    Measure ((Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) :=
  (Measure.pi fun _ : Fin m ↦ boolBernoulli δ).prod (stdGaussianNoiseMeasure m d)

lemma stepInnovNoiseMeasure_def (m d : ℕ) (δ : ℝ) :
    stepInnovNoiseMeasure m d δ =
      (Measure.pi fun _ : Fin m ↦ boolBernoulli δ).prod (stdGaussianNoiseMeasure m d) := by rfl

instance isProbabilityMeasure_stepInnovNoiseMeasure (m d : ℕ) (δ : ℝ) :
    IsProbabilityMeasure (stepInnovNoiseMeasure m d δ) := by
  rw [stepInnovNoiseMeasure_def]; infer_instance

/-- Observation sequence generated from fixed initial sign `s₀` and step innovations+noise
`fz`. -/
noncomputable def fixedStartMarkovSample {m d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (s₀ : Bool)
    (fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) :
    Fin m → EuclideanSpace ℝ (Fin d) :=
  gaussianMarkovSample θ (markovPathFromInnovations (s₀, fz.1), fz.2)

lemma fixedStartMarkovSample_def {m d : ℕ} (θ : EuclideanSpace ℝ (Fin d)) (s₀ : Bool)
    (fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) :
    fixedStartMarkovSample θ s₀ fz =
      gaussianMarkovSample θ (markovPathFromInnovations (s₀, fz.1), fz.2) := by rfl

@[simp] lemma fixedStartMarkovSample_apply {m d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (s₀ : Bool) (fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) (j : Fin m) :
    fixedStartMarkovSample θ s₀ fz j =
      signVal (markovPathFromInnovations (s₀, fz.1) j.succ) • θ + fz.2 j := by
  rw [fixedStartMarkovSample_def, gaussianMarkovSample_apply]

@[fun_prop] lemma measurable_fixedStartMarkovSample {m d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (s₀ : Bool) : Measurable (fixedStartMarkovSample (m := m) θ s₀) :=
  (measurable_gaussianMarkovSample θ).comp
    (((markovPathFromInnovations_measurable m).comp
      (Measurable.prodMk measurable_const measurable_fst)).prodMk measurable_snd)

private lemma measurable_fixedStartMarkovSample_uncurry {m d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun sfz : Bool × ((Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) ↦
      fixedStartMarkovSample θ sfz.1 sfz.2) := by
  have hcomp : (fun sfz : Bool × ((Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) ↦
      fixedStartMarkovSample θ sfz.1 sfz.2) = fun sfz ↦
      if sfz.1 then fixedStartMarkovSample θ true sfz.2
      else fixedStartMarkovSample θ false sfz.2 := by
    ext ⟨b, fz⟩; cases b <;> rfl
  rw [hcomp]
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    ((measurable_fixedStartMarkovSample θ true).comp measurable_snd)
    ((measurable_fixedStartMarkovSample θ false).comp measurable_snd)

private lemma boolBernoulli_half_singleton (b : Bool) :
    (boolBernoulli (1 / 2)) {b} = ENNReal.ofReal (1 / 2) := by
  have hsite := markovSignMeasure_site_bool (n := 0) (δ := 1 / 2) (by norm_num) (by norm_num) 0 b
  have hpre : markovPathFromInnovations ⁻¹' {s : Fin 1 → Bool | s 0 = b} =
      ({b} : Set Bool) ×ˢ Set.univ := by
    ext ⟨s₀, f⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, markovPathFromInnovations_zero, Set.mem_prod,
      Set.mem_singleton_iff, Set.mem_univ, and_true]
  rw [markovSignMeasure_def, map_measureReal_apply (markovPathFromInnovations_measurable 0)
    .of_discrete, hpre, markovInnovationMeasure_def, Measure.real, Measure.prod_prod,
    measure_univ, mul_one] at hsite
  have hfin : (boolBernoulli (1 / 2)) {b} ≠ ⊤ := measure_ne_top _ _
  rw [← ENNReal.ofReal_toReal hfin, hsite]

private lemma stepInnovNoiseMeasure_map_neg (m d : ℕ) (δ : ℝ) :
    (stepInnovNoiseMeasure m d δ).map
        (fun fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦ (fz.1, -fz.2)) =
      stepInnovNoiseMeasure m d δ := by
  let negZ : (Fin m → EuclideanSpace ℝ (Fin d)) → (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun z j ↦ -z j
  have hnegZ_eq : (fun fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      (fz.1, -fz.2)) = Prod.map id negZ := rfl
  have hnegZ : Measurable negZ := Measurable.of_eval fun j ↦ (measurable_pi_apply j).neg
  have hstd : (stdGaussianNoiseMeasure m d).map negZ = stdGaussianNoiseMeasure m d := by
    rw [stdGaussianNoiseMeasure_def,
      Measure.pi_map_pi (fun _ ↦ continuous_neg.measurable.aemeasurable)]
    congr 1; funext j
    simpa using stdGaussian_map (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
  rw [stepInnovNoiseMeasure_def, hnegZ_eq,
    ← Measure.map_prod_map _ _ measurable_id hnegZ, Measure.map_id, hstd]

private lemma fixedStartMarkovSample_false_neg {m d : ℕ} (θ : EuclideanSpace ℝ (Fin d))
    (fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) :
    fixedStartMarkovSample θ false (fz.1, -fz.2) = -fixedStartMarkovSample θ true fz := by
  ext j i
  simp only [fixedStartMarkovSample_apply, Pi.neg_apply, PiLp.neg_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  rw [markovInnovations_fold_sign (false, fz.1) j.succ,
    markovInnovations_fold_sign (true, fz.1) j.succ]
  simp only [signVal_false, signVal_true, neg_one_mul, one_mul]
  ring

private lemma gaussianMarkovMeasure_eq_bool_prod_step {m d : ℕ} (δ : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    gaussianMarkovMeasure m d δ θ =
      ((boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure m d δ)).map
        (fun sfz ↦ fixedStartMarkovSample θ sfz.1 sfz.2) := by
  let Φ : Bool × ((Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) →
      (Fin (m + 1) → Bool) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun sfz ↦ (markovPathFromInnovations (sfz.1, sfz.2.1), sfz.2.2)
  have hΦ : Measurable Φ :=
    ((markovPathFromInnovations_measurable m).comp
      (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      (measurable_snd.comp measurable_snd)
  have hcomm : (fun sfz : Bool × ((Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) ↦
      fixedStartMarkovSample θ sfz.1 sfz.2) = gaussianMarkovSample θ ∘ Φ := rfl
  let ψ : Bool × ((Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d))) →
      (Bool × (Fin m → Bool)) × (Fin m → EuclideanSpace ℝ (Fin d)) :=
    fun sfz ↦ ((sfz.1, sfz.2.1), sfz.2.2)
  have hψ_meas : Measurable ψ :=
    (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd)
  have hψ : ((boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure m d δ)).map ψ =
      (markovInnovationMeasure m δ).prod (stdGaussianNoiseMeasure m d) := by
    rw [stepInnovNoiseMeasure_def, markovInnovationMeasure_def]
    exact (measurePreserving_prodAssoc (boolBernoulli (1 / 2))
      (Measure.pi fun _ : Fin m ↦ boolBernoulli δ) (stdGaussianNoiseMeasure m d)).symm.map_eq
  have hpush : ((boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure m d δ)).map Φ =
      gaussianMarkovJointMeasure m d δ := by
    have hΦ_eq : Φ = Prod.map markovPathFromInnovations id ∘ ψ := rfl
    rw [hΦ_eq, ← Measure.map_map (Measurable.prodMap (markovPathFromInnovations_measurable m)
      measurable_id) hψ_meas, hψ,
      ← Measure.map_prod_map _ _ (markovPathFromInnovations_measurable m) measurable_id,
      Measure.map_id, ← markovSignMeasure_def, ← gaussianMarkovJointMeasure_def]
  rw [gaussianMarkovMeasure_def, ← hpush,
    Measure.map_map (measurable_gaussianMarkovSample θ) hΦ, ← hcomm]

private lemma fixedStartMarkovSample_measure_eq_of_negInvariant {m d : ℕ} {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) (s₀ : Bool) {S : Set (Fin m → EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_neg : ∀ Y, -Y ∈ S ↔ Y ∈ S) :
    (stepInnovNoiseMeasure m d δ) (fixedStartMarkovSample θ s₀ ⁻¹' S) =
      (gaussianMarkovMeasure m d δ θ) S := by
  have hm_neg : Measurable (fun fz : (Fin m → Bool) × (Fin m → EuclideanSpace ℝ (Fin d)) ↦
      (fz.1, -fz.2)) :=
    measurable_fst.prodMk
      ((Measurable.of_eval fun j ↦ (measurable_pi_apply j).neg).comp measurable_snd)
  have hsame : (stepInnovNoiseMeasure m d δ) (fixedStartMarkovSample θ false ⁻¹' S) =
      (stepInnovNoiseMeasure m d δ) (fixedStartMarkovSample θ true ⁻¹' S) := by
    conv_lhs => rw [← stepInnovNoiseMeasure_map_neg m d δ]
    rw [Measure.map_apply hm_neg (hS_meas.preimage (measurable_fixedStartMarkovSample θ false))]
    congr 1
    ext fz
    simp only [Set.mem_preimage, fixedStartMarkovSample_false_neg, hS_neg]
  have htrue_false : ∀ b : Bool,
      (stepInnovNoiseMeasure m d δ) (fixedStartMarkovSample θ b ⁻¹' S) =
        (stepInnovNoiseMeasure m d δ) (fixedStartMarkovSample θ s₀ ⁻¹' S) := fun b ↦ by
    cases b <;> cases s₀ <;> simp [hsame]
  have hm_all := measurable_fixedStartMarkovSample_uncurry (m := m) θ
  rw [gaussianMarkovMeasure_eq_bool_prod_step, Measure.map_apply hm_all hS_meas,
    Measure.prod_apply (hm_all hS_meas), lintegral_fintype]
  have hfib : ∀ b : Bool,
      (stepInnovNoiseMeasure m d δ)
        (Prod.mk b ⁻¹' ((fun sfz ↦ fixedStartMarkovSample θ sfz.1 sfz.2) ⁻¹' S)) =
        (stepInnovNoiseMeasure m d δ) (fixedStartMarkovSample θ s₀ ⁻¹' S) := fun b ↦ by
    rw [← htrue_false b]; rfl
  simp_rw [hfib, ← Finset.mul_sum]
  have hsum_bool : ∑ b : Bool, (boolBernoulli (1 / 2)) {b} = 1 := by
    rw [Fintype.sum_bool, boolBernoulli_half_singleton true, boolBernoulli_half_singleton false,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  rw [hsum_bool, mul_one]

/-- For every measurable sign-invariant event `S`, the conditional probability of `S` given any
initial Markov sign `s₀ : Bool` equals its unconditional probability under
`gaussianMarkovMeasure`. -/
theorem fixedStartMarkovSample_prob_eq_of_negInvariant {m d : ℕ} {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d)) (s₀ : Bool) {S : Set (Fin m → EuclideanSpace ℝ (Fin d))}
    (hS_meas : MeasurableSet S) (hS_neg : ∀ Y, -Y ∈ S ↔ Y ∈ S) :
    (stepInnovNoiseMeasure m d δ).real (fixedStartMarkovSample θ s₀ ⁻¹' S) =
      (gaussianMarkovMeasure m d δ θ).real S := by
  simp only [Measure.real,
    fixedStartMarkovSample_measure_eq_of_negInvariant θ s₀ hS_meas hS_neg]

private lemma pi_map_window {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N M a : ℕ} (ham : a + M ≤ N) :
    (Measure.pi fun _ : Fin N ↦ μ).map (fun f (j : Fin M) ↦ f ⟨a + j.val, by omega⟩) =
      Measure.pi fun _ : Fin M ↦ μ := by
  let ν := Measure.pi fun _ : Fin N ↦ μ
  let ι : Fin M → Fin N := fun j ↦ ⟨a + j.val, by omega⟩
  have hinj : Function.Injective ι := by
    intro j₁ j₂ h
    ext
    have hv := congrArg Fin.val h
    dsimp [ι] at hv
    omega
  have hpi : iIndepFun (fun (i : Fin N) (f : Fin N → α) ↦ f i) ν :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hmap := (hpi.precomp hinj).map_fun_eq_pi_map
    (fun j ↦ (measurable_pi_apply (ι j)).aemeasurable)
  change ν.map (fun f j ↦ f (ι j)) = _
  rw [hmap]
  congr 1; funext j
  exact (measurePreserving_eval (fun _ : Fin N ↦ μ) (ι j)).map_eq

private lemma stdGaussianNoiseMeasure_map_window {N M a d : ℕ} (ham : a + M ≤ N) :
    (stdGaussianNoiseMeasure N d).map
        (fun z (j : Fin M) ↦ z ⟨a + j.val, by omega⟩) =
      stdGaussianNoiseMeasure M d := by
  rw [stdGaussianNoiseMeasure_def, stdGaussianNoiseMeasure_def]
  exact pi_map_window (stdGaussian (EuclideanSpace ℝ (Fin d))) ham

private lemma stepInnovNoiseMeasure_map_window {N M a d : ℕ} (ham : a + M ≤ N) (δ : ℝ) :
    (stepInnovNoiseMeasure N d δ).map
        (Prod.map (fun f : Fin N → Bool ↦ fun j : Fin M ↦ f ⟨a + j.val, by omega⟩)
          (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
            fun j : Fin M ↦ z ⟨a + j.val, by omega⟩)) =
      stepInnovNoiseMeasure M d δ := by
  have hm1 : Measurable (fun (f : Fin N → Bool) (j : Fin M) ↦ f ⟨a + j.val, by omega⟩) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  have hm2 : Measurable (fun (z : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin M) ↦
      z ⟨a + j.val, by omega⟩) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply _
  rw [stepInnovNoiseMeasure_def, stepInnovNoiseMeasure_def,
    ← Measure.map_prod_map _ _ hm1 hm2,
    pi_map_window (boolBernoulli δ) ham, stdGaussianNoiseMeasure_map_window ham]

private lemma gaussianMarkovMeasure_map_window {N M a d : ℕ} (ham : a + M ≤ N) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure N d δ θ).map
        (fun Y (j : Fin M) ↦ Y ⟨a + j.val, by omega⟩) =
      gaussianMarkovMeasure M d δ θ := by
  let winY : (Fin N → EuclideanSpace ℝ (Fin d)) → (Fin M → EuclideanSpace ℝ (Fin d)) :=
    fun Y j ↦ Y ⟨a + j.val, by omega⟩
  have hwinY : Measurable winY :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (⟨a + j.val, by omega⟩ : Fin N)
  have hshift : (markovSignMeasure N δ).map (shiftWindow ham) = markovSignMeasure M δ :=
    markovSignMeasure_map_shiftWindow ham h0 h1
  have hnoise : (stdGaussianNoiseMeasure N d).map winY = stdGaussianNoiseMeasure M d :=
    stdGaussianNoiseMeasure_map_window ham
  have hcomm : winY ∘ gaussianMarkovSample θ =
      gaussianMarkovSample θ ∘ Prod.map (shiftWindow ham) winY := by
    ext sz j
    simp only [Function.comp_apply, winY]
    rw [gaussianMarkovSample_apply, gaussianMarkovSample_apply]
    dsimp only [Prod.map]
    rw [shiftWindow_apply]
    have hidx : (⟨a + j.val, by omega⟩ : Fin N).succ = ⟨a + j.succ.val, by omega⟩ := by
      ext; dsimp; ring
    rw [hidx]
  rw [gaussianMarkovMeasure_def, gaussianMarkovMeasure_def,
    Measure.map_map hwinY (measurable_gaussianMarkovSample θ), hcomm,
    ← Measure.map_map (measurable_gaussianMarkovSample θ)
      (Measurable.prodMap (measurable_shiftWindow ham) hwinY),
    gaussianMarkovJointMeasure_def, gaussianMarkovJointMeasure_def,
    ← Measure.map_prod_map _ _ (measurable_shiftWindow ham) hwinY, hshift, hnoise]

/-- Marginal law of the Step-A window `sampleBlockA` under `gaussianMarkovMeasure (3 * n)`. -/
theorem gaussianMarkovMeasure_map_sampleBlockA {n d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure (3 * n) d δ θ).map (sampleBlockA (n := n) (d := d)) =
      gaussianMarkovMeasure (1 * n) d δ θ := by
  have hwin : (sampleBlockA (n := n) (d := d)) =
      fun Y (j : Fin (1 * n)) ↦ Y ⟨0 + j.val, by omega⟩ := by
    ext Y j i; simp [sampleBlockA_apply]
  rw [hwin]
  exact gaussianMarkovMeasure_map_window (a := 0) (by omega) h0 h1 θ

/-- Marginal law of the Step-B window `sampleBlockB` under `gaussianMarkovMeasure (3 * n)`. -/
theorem gaussianMarkovMeasure_map_sampleBlockB {n d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure (3 * n) d δ θ).map (sampleBlockB (n := n) (d := d)) =
      gaussianMarkovMeasure (2 * (n / 2)) d δ θ :=
  gaussianMarkovMeasure_map_window (a := n) (by omega) h0 h1 θ

/-- Marginal law of the full Step-C window `sampleBlockCRaw` under
`gaussianMarkovMeasure (3 * n)`. -/
theorem gaussianMarkovMeasure_map_sampleBlockCRaw {n d : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure (3 * n) d δ θ).map (sampleBlockCRaw (n := n) (d := d)) =
      gaussianMarkovMeasure n d δ θ :=
  gaussianMarkovMeasure_map_window (a := 2 * n) (by omega) h0 h1 θ

/-- Marginal law of any Step-C sub-block `sampleBlockC hkℓ` (`k * ℓ ≤ n`) under
`gaussianMarkovMeasure (3 * n)`. -/
theorem gaussianMarkovMeasure_map_sampleBlockC {n d k ℓ : ℕ} (hkℓ : k * ℓ ≤ n) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure (3 * n) d δ θ).map (sampleBlockC (d := d) hkℓ) =
      gaussianMarkovMeasure (k * ℓ) d δ θ :=
  gaussianMarkovMeasure_map_window (a := 2 * n) (by omega) h0 h1 θ

/-- Prefix marginalization of `gaussianMarkovMeasure`: projecting `Fin N → E` to its first
`M ≤ N` coordinates yields `gaussianMarkovMeasure M d δ θ`. -/
theorem gaussianMarkovMeasure_map_prefix {N M d : ℕ} (hMN : M ≤ N) {δ : ℝ}
    (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (θ : EuclideanSpace ℝ (Fin d)) :
    (gaussianMarkovMeasure N d δ θ).map
        (fun Y (j : Fin M) ↦ Y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN⟩) =
      gaussianMarkovMeasure M d δ θ := by
  have hfn : (fun (Y : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin M) ↦
        Y ⟨j.val, Nat.lt_of_lt_of_le j.isLt hMN⟩) =
      fun Y (j : Fin M) ↦ Y ⟨0 + j.val, by omega⟩ := by
    ext Y j i; simp
  rw [hfn]
  exact gaussianMarkovMeasure_map_window (a := 0) (by omega) h0 h1 θ

end FixedStartAndMarginalization

/-! ### 3. Three-Stage Markov Sample-Splitting Factorization -/

section ThreeStageFactorization

private lemma markovPathFromInnovations_shift {N m a : ℕ} (ham : a + m ≤ N)
    (s₀ : Bool) (f : Fin N → Bool) (k : Fin (m + 1)) :
    markovPathFromInnovations (s₀, f) ⟨a + k.val, by omega⟩ =
      markovPathFromInnovations
        (markovPathFromInnovations (s₀, f) ⟨a, by omega⟩,
          fun j : Fin m ↦ f ⟨a + j.val, by omega⟩) k := by
  induction k using Fin.induction with
  | zero =>
    simp [markovPathFromInnovations_zero]
  | succ r ih =>
    have hr : (⟨a + r.succ.val, by omega⟩ : Fin (N + 1)) =
        (⟨a + r.val, by omega⟩ : Fin N).succ := by
      ext; dsimp; omega
    have hcast : (⟨a + r.val, by omega⟩ : Fin N).castSucc =
        ⟨a + r.castSucc.val, by omega⟩ := by
      ext; rfl
    rw [hr, markovPathFromInnovations_succ, markovPathFromInnovations_succ, hcast, ih]

private def splitThreePiEquiv (α : Type*) [MeasurableSpace α] (n : ℕ) :
    (Fin (3 * n) → α) ≃ᵐ ((Fin n → α) × (Fin n → α)) × (Fin n → α) where
  toFun f :=
    ((fun j : Fin n ↦ f ⟨j.val, by omega⟩,
      fun j : Fin n ↦ f ⟨n + j.val, by omega⟩),
     fun j : Fin n ↦ f ⟨2 * n + j.val, by omega⟩)
  invFun p i :=
    if hi1 : i.val < n then p.1.1 ⟨i.val, hi1⟩
    else if hi2 : i.val < 2 * n then p.1.2 ⟨i.val - n, by omega⟩
    else p.2 ⟨i.val - 2 * n, by omega⟩
  left_inv f := by
    ext i
    by_cases hi1 : i.val < n
    · simp [hi1]
    · by_cases hi2 : i.val < 2 * n
      · simp only [hi1, hi2, dite_false, dite_true]
        congr 1; ext; dsimp; omega
      · simp only [hi1, hi2, dite_false]
        congr 1; ext; dsimp; omega
  right_inv p := by
    rcases p with ⟨⟨f₁, f₂⟩, f₃⟩
    ext j
    · simp [j.isLt]
    · have h1 : ¬ (n + j.val < n) := by omega
      have h2 : n + j.val < 2 * n := by omega
      simp only [h1, h2, dite_false, dite_true]
      congr 1; ext; dsimp; omega
    · have h1 : ¬ (2 * n + j.val < n) := by omega
      have h2 : ¬ (2 * n + j.val < 2 * n) := by omega
      simp only [h1, h2, dite_false]
      congr 1; ext; dsimp; omega
  measurable_toFun :=
    ((Measurable.of_eval fun j ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)).prodMk
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  measurable_invFun := by
    refine Measurable.of_eval fun i ↦ ?_
    dsimp
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma measurePreserving_splitThreePi {α : Type*} [MeasurableSpace α]
    (n : ℕ) (μ : Measure α) [SigmaFinite μ] :
    MeasurePreserving (splitThreePiEquiv α n)
      (Measure.pi fun _ : Fin (3 * n) ↦ μ)
      (((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)).prod
        (Measure.pi fun _ : Fin n ↦ μ)) := by
  let e₁ : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
    finSumFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv
  let e : (Fin n ⊕ Fin n) ⊕ Fin n ≃ Fin (3 * n) :=
    (Equiv.sumCongr e₁ (Equiv.refl _)).trans
      (finSumFinEquiv.trans (Fin.castOrderIso (by ring)).toEquiv)
  let Φ₁ : ((Fin n ⊕ Fin n) ⊕ Fin n → α) →
      (Fin n ⊕ Fin n → α) × (Fin n → α) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ α)
  let Φ₂ : (Fin n ⊕ Fin n → α) → (Fin n → α) × (Fin n → α) :=
    MeasurableEquiv.sumPiEquivProdPi (fun _ ↦ α)
  have hmp0 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm
      (Measure.pi fun _ : Fin (3 * n) ↦ μ)
      (Measure.pi fun _ : (Fin n ⊕ Fin n) ⊕ Fin n ↦ μ) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (3 * n) ↦ μ) e).symm
  have hmp1 : MeasurePreserving Φ₁
      (Measure.pi fun _ : (Fin n ⊕ Fin n) ⊕ Fin n ↦ μ)
      ((Measure.pi fun _ : Fin n ⊕ Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : (Fin n ⊕ Fin n) ⊕ Fin n ↦ μ)
  have hmp2 : MeasurePreserving Φ₂
      (Measure.pi fun _ : Fin n ⊕ Fin n ↦ μ)
      ((Measure.pi fun _ : Fin n ↦ μ).prod (Measure.pi fun _ : Fin n ↦ μ)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ μ)
  have hmp := ((hmp2.prod (MeasurePreserving.id _)).comp hmp1).comp hmp0
  have he1 (j : Fin n) : e (Sum.inl (Sum.inl j)) = ⟨j.val, by omega⟩ := by
    ext; simp [e, e₁, finSumFinEquiv_apply_left]
  have he2 (j : Fin n) : e (Sum.inl (Sum.inr j)) = ⟨n + j.val, by omega⟩ := by
    ext; simp [e, e₁, finSumFinEquiv_apply_right, finSumFinEquiv_apply_left]; omega
  have he3 (j : Fin n) : e (Sum.inr j) = ⟨2 * n + j.val, by omega⟩ := by
    ext; simp [e, finSumFinEquiv_apply_right]
  have hfun : ((splitThreePiEquiv α n : (Fin (3 * n) → α) →
      ((Fin n → α) × (Fin n → α)) × (Fin n → α))) =
      Prod.map Φ₂ id ∘ Φ₁ ∘ (MeasurableEquiv.piCongrLeft (fun _ ↦ α) e).symm := by
    ext f j
    · simp only [splitThreePiEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.comp_apply, Prod.map_apply, Φ₁, Φ₂, MeasurableEquiv.coe_sumPiEquivProdPi,
        Equiv.sumPiEquivProdPi_apply]
      exact congrArg f (he1 j).symm
    · simp only [splitThreePiEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.comp_apply, Prod.map_apply, Φ₁, Φ₂, MeasurableEquiv.coe_sumPiEquivProdPi,
        Equiv.sumPiEquivProdPi_apply]
      exact congrArg f (he2 j).symm
    · simp only [splitThreePiEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        Function.comp_apply, Prod.map_apply, id_eq, Φ₁, Φ₂,
        MeasurableEquiv.coe_sumPiEquivProdPi, Equiv.sumPiEquivProdPi_apply]
      exact congrArg f (he3 j).symm
  rw [hfun]
  exact hmp

private def shuffleTwoMeasEquiv (α β γ δ' : Type*) [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ'] :
    ((α × β) × (γ × δ')) ≃ᵐ ((α × γ) × (β × δ')) :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl α).prodCongr (MeasurableEquiv.prodAssoc.symm)).trans
      (((MeasurableEquiv.refl α).prodCongr
        ((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl δ'))).trans
        (((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodAssoc).trans
          MeasurableEquiv.prodAssoc.symm)))

private lemma measurePreserving_shuffleTwo {α β γ δ' : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ']
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ')
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving (shuffleTwoMeasEquiv α β γ δ')
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) := by
  have hswap : MeasurePreserving (MeasurableEquiv.prodComm : β × γ ≃ᵐ γ × β)
      (μb.prod μc) (μc.prod μb) :=
    ⟨MeasurableEquiv.prodComm.measurable, Measure.prod_swap⟩
  have h1 := measurePreserving_prodAssoc μa μb (μc.prod μd)
  have h2 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm
  have h3 := (MeasurePreserving.id μa).prod (hswap.prod (MeasurePreserving.id μd))
  have h4 := (MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)
  have h5 := (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma shuffleTwoMeasEquiv_apply {α β γ δ' : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ'] (p : (α × β) × (γ × δ')) :
    shuffleTwoMeasEquiv α β γ δ' p = ((p.1.1, p.2.1), (p.1.2, p.2.2)) := rfl

private noncomputable def splitThreeStageEquiv (n d : ℕ) :
    Bool × ((Fin (3 * n) → Bool) × (Fin (3 * n) → EuclideanSpace ℝ (Fin d))) ≃ᵐ
      (Bool × ((Fin n → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)))) ×
        (((Fin n → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
          ((Fin n → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)))) :=
  let E := EuclideanSpace ℝ (Fin d)
  let eSplit := (splitThreePiEquiv Bool n).prodCongr (splitThreePiEquiv E n)
  let eShuf :=
    (shuffleTwoMeasEquiv (Fin n → Bool) (Fin n → Bool) (Fin n → E) (Fin n → E)).prodCongr
      (MeasurableEquiv.refl ((Fin n → Bool) × (Fin n → E)))
  let eOuter := shuffleTwoMeasEquiv ((Fin n → Bool) × (Fin n → Bool)) (Fin n → Bool)
    ((Fin n → E) × (Fin n → E)) (Fin n → E)
  let eInner := eSplit.trans (eOuter.trans (eShuf.trans MeasurableEquiv.prodAssoc))
  ((MeasurableEquiv.refl Bool).prodCongr eInner).trans MeasurableEquiv.prodAssoc.symm

private lemma measurePreserving_splitThreeStage (n d : ℕ) (δ : ℝ) :
    MeasurePreserving (splitThreeStageEquiv n d)
      ((boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure (3 * n) d δ))
      (((boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure n d δ)).prod
        ((stepInnovNoiseMeasure n d δ).prod (stepInnovNoiseMeasure n d δ))) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μB := Measure.pi fun _ : Fin n ↦ boolBernoulli δ
  let μE := stdGaussianNoiseMeasure n d
  let P := stepInnovNoiseMeasure n d δ
  have hB := measurePreserving_splitThreePi n (boolBernoulli δ)
  have hE := measurePreserving_splitThreePi n (stdGaussian E)
  have h1 : MeasurePreserving ((splitThreePiEquiv Bool n).prodCongr (splitThreePiEquiv E n))
      (stepInnovNoiseMeasure (3 * n) d δ) (((μB.prod μB).prod μB).prod ((μE.prod μE).prod μE)) :=
    hB.prod hE
  have h2 := (measurePreserving_shuffleTwo (μB.prod μB) μB (μE.prod μE) μE).comp h1
  have h3 := ((measurePreserving_shuffleTwo μB μB μE μE).prod (MeasurePreserving.id _)).comp h2
  have h4 : MeasurePreserving
      ((splitThreePiEquiv Bool n).prodCongr (splitThreePiEquiv E n) |>.trans
        ((shuffleTwoMeasEquiv _ _ _ _).trans
          (((shuffleTwoMeasEquiv _ _ _ _).prodCongr (MeasurableEquiv.refl _)).trans
            MeasurableEquiv.prodAssoc)))
      (stepInnovNoiseMeasure (3 * n) d δ) (P.prod (P.prod P)) :=
    (measurePreserving_prodAssoc P P P).comp h3
  exact (measurePreserving_prodAssoc (boolBernoulli (1 / 2)) P (P.prod P)).symm.comp
    ((MeasurePreserving.id (boolBernoulli (1 / 2))).prod h4)

private lemma splitThreeStageEquiv_apply (n d : ℕ)
    (sfz : Bool × ((Fin (3 * n) → Bool) × (Fin (3 * n) → EuclideanSpace ℝ (Fin d)))) :
    splitThreeStageEquiv n d sfz =
      ((sfz.1, (fun j : Fin n ↦ sfz.2.1 ⟨j.val, by omega⟩,
                fun j : Fin n ↦ sfz.2.2 ⟨j.val, by omega⟩)),
       ((fun j : Fin n ↦ sfz.2.1 ⟨n + j.val, by omega⟩,
         fun j : Fin n ↦ sfz.2.2 ⟨n + j.val, by omega⟩),
        (fun j : Fin n ↦ sfz.2.1 ⟨2 * n + j.val, by omega⟩,
         fun j : Fin n ↦ sfz.2.2 ⟨2 * n + j.val, by omega⟩))) := by
  rfl

private lemma fixedStartMarkovSample_split_blocks {n d : ℕ}
    (θ : EuclideanSpace ℝ (Fin d))
    (p : (Bool × ((Fin n → Bool) × (Fin n → EuclideanSpace ℝ (Fin d)))) ×
      (((Fin n → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
        ((Fin n → Bool) × (Fin n → EuclideanSpace ℝ (Fin d))))) :
    let sfz := (splitThreeStageEquiv n d).symm p
    let X := fixedStartMarkovSample θ sfz.1 sfz.2
    let x₁ : Fin (1 * n) → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ fixedStartMarkovSample θ p.1.1 p.1.2 ⟨j.val, by omega⟩
    let sₙ := markovPathFromInnovations (p.1.1, p.1.2.1) ⟨n, by omega⟩
    let x₂ : Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d) :=
      fixedStartMarkovSample θ sₙ
        (fun j ↦ p.2.1.1 ⟨j.val, by omega⟩, fun j ↦ p.2.1.2 ⟨j.val, by omega⟩)
    let s₂ₙ := markovPathFromInnovations (sₙ, p.2.1.1) ⟨n, by omega⟩
    sampleBlockA X = x₁ ∧ sampleBlockB X = x₂ ∧
      sampleBlockCRaw X = fixedStartMarkovSample θ s₂ₙ p.2.2 := by
  intro sfz X x₁ sₙ x₂ s₂ₙ
  have hinv : splitThreeStageEquiv n d sfz = p := (splitThreeStageEquiv n d).apply_symm_apply p
  rw [splitThreeStageEquiv_apply] at hinv
  have hs0 : sfz.1 = p.1.1 := congrArg (fun q ↦ q.1.1) hinv
  have hf1 : (fun j : Fin n ↦ sfz.2.1 ⟨j.val, by omega⟩) = p.1.2.1 :=
    congrArg (fun q ↦ q.1.2.1) hinv
  have hz1 : (fun j : Fin n ↦ sfz.2.2 ⟨j.val, by omega⟩) = p.1.2.2 :=
    congrArg (fun q ↦ q.1.2.2) hinv
  have hf2 : (fun j : Fin n ↦ sfz.2.1 ⟨n + j.val, by omega⟩) = p.2.1.1 :=
    congrArg (fun q ↦ q.2.1.1) hinv
  have hz2 : (fun j : Fin n ↦ sfz.2.2 ⟨n + j.val, by omega⟩) = p.2.1.2 :=
    congrArg (fun q ↦ q.2.1.2) hinv
  have hf3 : (fun j : Fin n ↦ sfz.2.1 ⟨2 * n + j.val, by omega⟩) = p.2.2.1 :=
    congrArg (fun q ↦ q.2.2.1) hinv
  have hz3 : (fun j : Fin n ↦ sfz.2.2 ⟨2 * n + j.val, by omega⟩) = p.2.2.2 :=
    congrArg (fun q ↦ q.2.2.2) hinv
  have hpath1 : ∀ k : Fin (n + 1),
      markovPathFromInnovations (sfz.1, sfz.2.1) ⟨k.val, by omega⟩ =
        markovPathFromInnovations (p.1.1, p.1.2.1) k := fun k ↦ by
    have hsh := markovPathFromInnovations_shift (N := 3 * n) (m := n) (a := 0) (by omega)
      sfz.1 sfz.2.1 k
    simpa [hs0, hf1, markovPathFromInnovations_zero] using hsh
  have hsn_eq : markovPathFromInnovations (sfz.1, sfz.2.1) ⟨n, by omega⟩ = sₙ := by
    simpa using hpath1 ⟨n, by omega⟩
  have hpath2 : ∀ k : Fin (n + 1),
      markovPathFromInnovations (sfz.1, sfz.2.1) ⟨n + k.val, by omega⟩ =
        markovPathFromInnovations (sₙ, p.2.1.1) k := fun k ↦ by
    have hsh := markovPathFromInnovations_shift (N := 3 * n) (m := n) (a := n) (by omega)
      sfz.1 sfz.2.1 k
    simpa [hsn_eq, hf2] using hsh
  have hs2n_eq : markovPathFromInnovations (sfz.1, sfz.2.1) ⟨2 * n, by omega⟩ = s₂ₙ := by
    have h := hpath2 ⟨n, by omega⟩
    simpa [show n + n = 2 * n by omega] using h
  refine ⟨?_, ?_, ?_⟩
  · ext j
    simp only [sampleBlockA_apply, X, fixedStartMarkovSample_apply, x₁]
    have hp := hpath1 ⟨j.val + 1, by omega⟩
    have hz : sfz.2.2 ⟨j.val, by omega⟩ = p.1.2.2 ⟨j.val, by omega⟩ :=
      congrFun hz1 ⟨j.val, by omega⟩
    have hidx : (⟨j.val, by omega⟩ : Fin (3 * n)).succ =
        (⟨(⟨j.val + 1, by omega⟩ : Fin (n + 1)).val, by omega⟩ : Fin (3 * n + 1)) := by
      ext; simp
    rw [hidx, hp, hz]
    rfl
  · ext j
    simp only [sampleBlockB_apply, X, fixedStartMarkovSample_apply, x₂]
    have hsh := markovPathFromInnovations_shift (N := 3 * n) (m := 2 * (n / 2)) (a := n)
      (by omega) sfz.1 sfz.2.1 j.succ
    have hidx : (⟨n + j.val, by omega⟩ : Fin (3 * n)).succ =
        ⟨n + j.succ.val, by omega⟩ := by ext; simp; omega
    have hfz2 : (fun r : Fin (2 * (n / 2)) ↦ sfz.2.1 ⟨n + r.val, by omega⟩) =
        fun r : Fin (2 * (n / 2)) ↦ p.2.1.1 ⟨r.val, by omega⟩ := by
      ext r; exact congrFun hf2 ⟨r.val, by omega⟩
    have hz2j : sfz.2.2 ⟨n + j.val, by omega⟩ = p.2.1.2 ⟨j.val, by omega⟩ :=
      congrFun hz2 ⟨j.val, by omega⟩
    rw [hidx, hsh, hsn_eq, hfz2, hz2j]
  · ext j
    simp only [sampleBlockCRaw_apply, X, fixedStartMarkovSample_apply]
    have hsh := markovPathFromInnovations_shift (N := 3 * n) (m := n) (a := 2 * n)
      (by omega) sfz.1 sfz.2.1 j.succ
    have hidx : (⟨2 * n + j.val, by omega⟩ : Fin (3 * n)).succ =
        ⟨2 * n + j.succ.val, by omega⟩ := by ext; simp; omega
    have hzj : sfz.2.2 ⟨2 * n + j.val, by omega⟩ = p.2.2.2 j := congrFun hz3 j
    rw [hidx, hsh, hs2n_eq, hf3, hzj]

/-- Three-stage adaptive Markov sample-splitting lower bound (multiplicative form):
if `S₁`, `S₂`, `S₃` are measurable events on the three blocks such that the Step-B and Step-C
slices are sign-invariant (`-x ∈ S ↔ x ∈ S`) with marginal lower bounds `q₁, q₂, q₃ ≥ 0` on the
good previous outputs, then the joint probability across `Fin (3 * n)` is at least `q₁ * q₂ * q₃`.
-/
theorem threeStage_signInvariant_prob_mul_le {n d : ℕ} {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d))
    {S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin d))}
    {S₂ : Set ((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)))}
    {S₃ : Set (((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d))) ×
      (Fin n → EuclideanSpace ℝ (Fin d)))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    {q₁ q₂ q₃ : ℝ} (hq₁ : 0 ≤ q₁) (hq₂ : 0 ≤ q₂) (hq₃ : 0 ≤ q₃)
    (h₁ : q₁ ≤ (gaussianMarkovMeasure (1 * n) d δ θ).real S₁)
    (h₂_neg : ∀ x₁ ∈ S₁, ∀ x₂, (x₁, -x₂) ∈ S₂ ↔ (x₁, x₂) ∈ S₂)
    (h₂ : ∀ x₁ ∈ S₁,
      q₂ ≤ (gaussianMarkovMeasure (2 * (n / 2)) d δ θ).real {x₂ | (x₁, x₂) ∈ S₂})
    (h₃_neg : ∀ x₁ ∈ S₁, ∀ x₂, (x₁, x₂) ∈ S₂ →
      ∀ x₃, ((x₁, x₂), -x₃) ∈ S₃ ↔ ((x₁, x₂), x₃) ∈ S₃)
    (h₃ : ∀ x₁ ∈ S₁, ∀ x₂, (x₁, x₂) ∈ S₂ →
      q₃ ≤ (gaussianMarkovMeasure n d δ θ).real {x₃ | ((x₁, x₂), x₃) ∈ S₃}) :
    q₁ * q₂ * q₃ ≤
      (gaussianMarkovMeasure (3 * n) d δ θ).real
        {X | sampleBlockA X ∈ S₁ ∧ (sampleBlockA X, sampleBlockB X) ∈ S₂ ∧
          ((sampleBlockA X, sampleBlockB X), sampleBlockCRaw X) ∈ S₃} := by
  let E := EuclideanSpace ℝ (Fin d)
  let Step := (Fin n → Bool) × (Fin n → E)
  let Eall : Set (Fin (3 * n) → E) :=
    {X | sampleBlockA X ∈ S₁ ∧ (sampleBlockA X, sampleBlockB X) ∈ S₂ ∧
      ((sampleBlockA X, sampleBlockB X), sampleBlockCRaw X) ∈ S₃}
  have hEall_meas : MeasurableSet Eall := by
    have h1 : MeasurableSet {X : Fin (3 * n) → E | sampleBlockA X ∈ S₁} :=
      hS₁.preimage measurable_sampleBlockA
    have h2 : MeasurableSet {X : Fin (3 * n) → E | (sampleBlockA X, sampleBlockB X) ∈ S₂} :=
      hS₂.preimage (measurable_sampleBlockA.prodMk measurable_sampleBlockB)
    have h3 : MeasurableSet {X : Fin (3 * n) → E |
        ((sampleBlockA X, sampleBlockB X), sampleBlockCRaw X) ∈ S₃} :=
      hS₃.preimage ((measurable_sampleBlockA.prodMk measurable_sampleBlockB).prodMk
        measurable_sampleBlockCRaw)
    exact h1.inter (h2.inter h3)
  classical
  let P₁ : Measure (Bool × Step) := (boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure n d δ)
  let P₂ : Measure Step := stepInnovNoiseMeasure n d δ
  let F : (Bool × Step) × (Step × Step) → Fin (3 * n) → E := fun p ↦
    let sfz := (splitThreeStageEquiv n d).symm p
    fixedStartMarkovSample θ sfz.1 sfz.2
  have hF_meas : Measurable F :=
    (measurable_fixedStartMarkovSample_uncurry (m := 3 * n) θ).comp
      (splitThreeStageEquiv n d).symm.measurable
  have hmp_symm := (measurePreserving_splitThreeStage n d δ).symm
  have hlaw : gaussianMarkovMeasure (3 * n) d δ θ = (P₁.prod (P₂.prod P₂)).map F := by
    rw [gaussianMarkovMeasure_eq_bool_prod_step, ← hmp_symm.map_eq,
      Measure.map_map (measurable_fixedStartMarkovSample_uncurry (m := 3 * n) θ)
        (splitThreeStageEquiv n d).symm.measurable]
    rfl
  let A : Set ((Bool × Step) × (Step × Step)) := F ⁻¹' Eall
  have hA_meas : MeasurableSet A := hEall_meas.preimage hF_meas
  let take1 : Step → (Fin (1 * n) → Bool) × (Fin (1 * n) → E) :=
    Prod.map (fun f j ↦ f ⟨0 + j.val, by omega⟩) (fun z j ↦ z ⟨0 + j.val, by omega⟩)
  let take2 : Step → (Fin (2 * (n / 2)) → Bool) × (Fin (2 * (n / 2)) → E) :=
    Prod.map (fun f j ↦ f ⟨0 + j.val, by omega⟩) (fun z j ↦ z ⟨0 + j.val, by omega⟩)
  have htake1_meas : Measurable take1 :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply _).prodMap
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  have htake2_meas : Measurable take2 :=
    (Measurable.of_eval fun j ↦ measurable_pi_apply _).prodMap
      (Measurable.of_eval fun j ↦ measurable_pi_apply _)
  let x1Fn : (Bool × Step) → (Fin (1 * n) → E) :=
    fun p₁ j ↦ fixedStartMarkovSample θ p₁.1 p₁.2 ⟨j.val, by omega⟩
  have hx1_meas : Measurable x1Fn := by
    refine Measurable.of_eval fun j ↦ ?_
    exact (measurable_pi_apply (⟨j.val, by omega⟩ : Fin n)).comp
      (measurable_fixedStartMarkovSample_uncurry (m := n) θ)
  let x2Fn : (Bool × Step) → Step → (Fin (2 * (n / 2)) → E) := fun p₁ p₂ ↦
    fixedStartMarkovSample θ (markovPathFromInnovations (p₁.1, p₁.2.1) ⟨n, by omega⟩)
      (take2 p₂)
  have hx2_meas : ∀ p₁ : Bool × Step, Measurable (x2Fn p₁) := fun p₁ ↦
    (measurable_fixedStartMarkovSample θ _).comp htake2_meas
  have hstage3 : ∀ p₁ : Bool × Step, ∀ p₂ : Step,
      x1Fn p₁ ∈ S₁ → (x1Fn p₁, x2Fn p₁ p₂) ∈ S₂ →
        ENNReal.ofReal q₃ ≤ P₂ (Prod.mk p₂ ⁻¹' (Prod.mk p₁ ⁻¹' A)) := by
    intro p₁ p₂ hx1 hx2
    set s₂ₙ := markovPathFromInnovations
      (markovPathFromInnovations (p₁.1, p₁.2.1) ⟨n, by omega⟩, p₂.1) ⟨n, by omega⟩
    have hpre_eq : Prod.mk p₂ ⁻¹' (Prod.mk p₁ ⁻¹' A) =
        fixedStartMarkovSample θ s₂ₙ ⁻¹' {x₃ | ((x1Fn p₁, x2Fn p₁ p₂), x₃) ∈ S₃} := by
      ext p₃
      have hbl := fixedStartMarkovSample_split_blocks (n := n) θ (p₁, (p₂, p₃))
      change F (p₁, (p₂, p₃)) ∈ Eall ↔ _
      simp only [Eall, Set.mem_ofPred_eq, Set.mem_preimage]
      rw [hbl.1, hbl.2.1]
      have hx2_take : (fixedStartMarkovSample θ
          (markovPathFromInnovations (p₁.1, p₁.2.1) ⟨n, by omega⟩)
          (fun j ↦ p₂.1 ⟨j.val, by omega⟩, fun j ↦ p₂.2 ⟨j.val, by omega⟩)) =
          x2Fn p₁ p₂ := by
        simp only [x2Fn, take2, Nat.zero_add]
        rfl
      rw [hx2_take, hbl.2.2]
      exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hx1, hx2, h⟩⟩
    have hS3_slice : MeasurableSet {x₃ : Fin n → E | ((x1Fn p₁, x2Fn p₁ p₂), x₃) ∈ S₃} :=
      hS₃.preimage (measurable_const.prodMk measurable_id)
    rw [hpre_eq, fixedStartMarkovSample_measure_eq_of_negInvariant θ s₂ₙ hS3_slice
      (h₃_neg _ hx1 _ hx2)]
    have hreal := h₃ _ hx1 _ hx2
    rw [Measure.real] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianMarkovMeasure n d δ θ) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hstage2 : ∀ p₁ : Bool × Step, x1Fn p₁ ∈ S₁ →
      ENNReal.ofReal q₂ * ENNReal.ofReal q₃ ≤ (P₂.prod P₂) (Prod.mk p₁ ⁻¹' A) := by
    intro p₁ hx1
    have hp1_meas : MeasurableSet (Prod.mk p₁ ⁻¹' A) := hA_meas.preimage measurable_prodMk_left
    rw [Measure.prod_apply hp1_meas]
    let B₂ : Set Step := {p₂ | (x1Fn p₁, x2Fn p₁ p₂) ∈ S₂}
    have hB2_meas : MeasurableSet B₂ :=
      (hS₂.preimage (measurable_const.prodMk (hx2_meas p₁)))
    have hpt : ∀ p₂ : Step,
        ENNReal.ofReal q₃ * B₂.indicator (fun _ ↦ (1 : ℝ≥0∞)) p₂ ≤
          P₂ (Prod.mk p₂ ⁻¹' (Prod.mk p₁ ⁻¹' A)) := fun p₂ ↦ by
      by_cases hp2 : p₂ ∈ B₂
      · simp only [Set.indicator_of_mem hp2, mul_one]
        exact hstage3 p₁ p₂ hx1 hp2
      · simp [hp2]
    have hlin : ENNReal.ofReal q₃ * P₂ B₂ ≤
        ∫⁻ p₂ : Step, P₂ (Prod.mk p₂ ⁻¹' (Prod.mk p₁ ⁻¹' A)) ∂P₂ := by
      calc ENNReal.ofReal q₃ * P₂ B₂
          = ENNReal.ofReal q₃ * ∫⁻ p₂ : Step, B₂.indicator (fun _ ↦ 1) p₂ ∂P₂ := by
              rw [lintegral_indicator hB2_meas, setLIntegral_one]
        _ = ∫⁻ p₂ : Step, ENNReal.ofReal q₃ * B₂.indicator (fun _ ↦ 1) p₂ ∂P₂ := by
              rw [lintegral_const_mul _ (.indicator measurable_const hB2_meas)]
        _ ≤ ∫⁻ p₂ : Step, P₂ (Prod.mk p₂ ⁻¹' (Prod.mk p₁ ⁻¹' A)) ∂P₂ :=
              lintegral_mono hpt
    refine le_trans ?_ hlin
    set sₙ := markovPathFromInnovations (p₁.1, p₁.2.1) ⟨n, by omega⟩
    have hS2_slice : MeasurableSet {x₂ : Fin (2 * (n / 2)) → E | (x1Fn p₁, x₂) ∈ S₂} :=
      hS₂.preimage (measurable_const.prodMk measurable_id)
    have hP2_map : P₂.map take2 = stepInnovNoiseMeasure (2 * (n / 2)) d δ :=
      stepInnovNoiseMeasure_map_window (a := 0) (by omega) δ
    have hB2_eq : P₂ B₂ =
        (gaussianMarkovMeasure (2 * (n / 2)) d δ θ) {x₂ | (x1Fn p₁, x₂) ∈ S₂} := by
      have hpre2 : B₂ = take2 ⁻¹'
          (fixedStartMarkovSample θ sₙ ⁻¹'
            {x₂ : Fin (2 * (n / 2)) → E | (x1Fn p₁, x₂) ∈ S₂}) :=
        rfl
      rw [hpre2, ← Measure.map_apply htake2_meas
        (hS2_slice.preimage (measurable_fixedStartMarkovSample θ sₙ)), hP2_map]
      exact fixedStartMarkovSample_measure_eq_of_negInvariant θ sₙ hS2_slice (h₂_neg _ hx1)
    rw [hB2_eq, mul_comm]
    refine mul_le_mul_right ?_ _
    have hreal := h₂ _ hx1
    rw [Measure.real] at hreal
    rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianMarkovMeasure (2 * (n / 2)) d δ θ) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmeas_total : (gaussianMarkovMeasure (3 * n) d δ θ) Eall ≥
      ENNReal.ofReal (q₁ * q₂ * q₃) := by
    rw [hlaw, Measure.map_apply hF_meas hEall_meas]
    change ENNReal.ofReal (q₁ * q₂ * q₃) ≤ (P₁.prod (P₂.prod P₂)) A
    rw [Measure.prod_apply hA_meas]
    let B₁ : Set (Bool × Step) := {p₁ | x1Fn p₁ ∈ S₁}
    have hB1_meas : MeasurableSet B₁ := hS₁.preimage hx1_meas
    have hpt1 : ∀ p₁ : Bool × Step,
        (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * B₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) p₁ ≤
          (P₂.prod P₂) (Prod.mk p₁ ⁻¹' A) := fun p₁ ↦ by
      by_cases hp1 : p₁ ∈ B₁
      · simp only [Set.indicator_of_mem hp1, mul_one]
        exact hstage2 p₁ hp1
      · simp [hp1]
    have hlin1 : (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * P₁ B₁ ≤
        ∫⁻ p₁ : Bool × Step, (P₂.prod P₂) (Prod.mk p₁ ⁻¹' A) ∂P₁ := by
      calc (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * P₁ B₁
          = (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) *
              ∫⁻ p₁ : Bool × Step, B₁.indicator (fun _ ↦ 1) p₁ ∂P₁ := by
              rw [lintegral_indicator hB1_meas, setLIntegral_one]
        _ = ∫⁻ p₁ : Bool × Step,
              (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * B₁.indicator (fun _ ↦ 1) p₁ ∂P₁ := by
              rw [lintegral_const_mul _ (.indicator measurable_const hB1_meas)]
        _ ≤ ∫⁻ p₁ : Bool × Step, (P₂.prod P₂) (Prod.mk p₁ ⁻¹' A) ∂P₁ := lintegral_mono hpt1
    refine le_trans ?_ hlin1
    have hP1_eq : P₁ B₁ = (gaussianMarkovMeasure (1 * n) d δ θ) S₁ := by
      have hmap_w : P₁.map (Prod.map id take1) =
          (boolBernoulli (1 / 2)).prod (stepInnovNoiseMeasure (1 * n) d δ) := by
        dsimp only [P₁]
        rw [← Measure.map_prod_map _ _ measurable_id htake1_meas, Measure.map_id,
          stepInnovNoiseMeasure_map_window (a := 0) (by omega) δ]
      have hpre1 : B₁ = Prod.map id take1 ⁻¹'
          ((fun sfz : Bool × ((Fin (1 * n) → Bool) × (Fin (1 * n) → E)) ↦
            fixedStartMarkovSample θ sfz.1 sfz.2) ⁻¹' S₁) := by
        ext ⟨s₀, f, z⟩
        simp only [B₁, Set.mem_ofPred_eq, Set.mem_preimage, Prod.map_apply, id_eq]
        have heq : x1Fn (s₀, (f, z)) =
            fixedStartMarkovSample θ s₀ (take1 (f, z)) := by
          ext j
          simp only [x1Fn, fixedStartMarkovSample_apply, take1, Prod.map_apply]
          have hsh := markovPathFromInnovations_shift (N := n) (m := 1 * n) (a := 0) (by omega)
            s₀ f j.succ
          have hidx : (⟨j.val, by omega⟩ : Fin n).succ = ⟨0 + j.succ.val, by omega⟩ := by
            ext; simp
          have hzero : (⟨0, by omega⟩ : Fin (n + 1)) = 0 := rfl
          rw [hidx, hsh, hzero, markovPathFromInnovations_zero]
          simp only [Nat.zero_add]
        rw [heq]
      rw [hpre1, ← Measure.map_apply (measurable_id.prodMap htake1_meas)
          (hS₁.preimage (measurable_fixedStartMarkovSample_uncurry (m := 1 * n) θ)),
        hmap_w, gaussianMarkovMeasure_eq_bool_prod_step,
        Measure.map_apply (measurable_fixedStartMarkovSample_uncurry (m := 1 * n) θ) hS₁]
    have hreal := h₁
    rw [Measure.real] at hreal
    calc ENNReal.ofReal (q₁ * q₂ * q₃)
        = ENNReal.ofReal (q₂ * q₃ * q₁) := by ring_nf
      _ = ENNReal.ofReal (q₂ * q₃) * ENNReal.ofReal q₁ :=
          ENNReal.ofReal_mul (mul_nonneg hq₂ hq₃)
      _ = (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * ENNReal.ofReal q₁ := by
          rw [ENNReal.ofReal_mul hq₂]
      _ ≤ (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * (gaussianMarkovMeasure (1 * n) d δ θ) S₁ := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (gaussianMarkovMeasure (1 * n) d δ θ) S₁)]
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hreal) zero_le
      _ = (ENNReal.ofReal q₂ * ENNReal.ofReal q₃) * P₁ B₁ := by rw [hP1_eq]
  rw [Measure.real]
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (measure_ne_top _ _) hmeas_total)

/-- Three-stage adaptive Markov sample-splitting lower bound (union-bound / `1 - p` form):
if each stage succeeds with conditional probability at least `1 - pᵢ` (`0 ≤ pᵢ`), then all
three stages succeed simultaneously with probability at least `1 - (p₁ + p₂ + p₃)`. -/
theorem threeStage_signInvariant_prob_sub_le {n d : ℕ} {δ : ℝ}
    (θ : EuclideanSpace ℝ (Fin d))
    {S₁ : Set (Fin (1 * n) → EuclideanSpace ℝ (Fin d))}
    {S₂ : Set ((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d)))}
    {S₃ : Set (((Fin (1 * n) → EuclideanSpace ℝ (Fin d)) ×
      (Fin (2 * (n / 2)) → EuclideanSpace ℝ (Fin d))) ×
      (Fin n → EuclideanSpace ℝ (Fin d)))}
    (hS₁ : MeasurableSet S₁) (hS₂ : MeasurableSet S₂) (hS₃ : MeasurableSet S₃)
    {p₁ p₂ p₃ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (h₁ : 1 - p₁ ≤ (gaussianMarkovMeasure (1 * n) d δ θ).real S₁)
    (h₂_neg : ∀ x₁ ∈ S₁, ∀ x₂, (x₁, -x₂) ∈ S₂ ↔ (x₁, x₂) ∈ S₂)
    (h₂ : ∀ x₁ ∈ S₁,
      1 - p₂ ≤ (gaussianMarkovMeasure (2 * (n / 2)) d δ θ).real {x₂ | (x₁, x₂) ∈ S₂})
    (h₃_neg : ∀ x₁ ∈ S₁, ∀ x₂, (x₁, x₂) ∈ S₂ →
      ∀ x₃, ((x₁, x₂), -x₃) ∈ S₃ ↔ ((x₁, x₂), x₃) ∈ S₃)
    (h₃ : ∀ x₁ ∈ S₁, ∀ x₂, (x₁, x₂) ∈ S₂ →
      1 - p₃ ≤ (gaussianMarkovMeasure n d δ θ).real {x₃ | ((x₁, x₂), x₃) ∈ S₃}) :
    1 - (p₁ + p₂ + p₃) ≤
      (gaussianMarkovMeasure (3 * n) d δ θ).real
        {X | sampleBlockA X ∈ S₁ ∧ (sampleBlockA X, sampleBlockB X) ∈ S₂ ∧
          ((sampleBlockA X, sampleBlockB X), sampleBlockCRaw X) ∈ S₃} := by
  by_cases hsum : 1 ≤ p₁ + p₂ + p₃
  · exact (by linarith : 1 - (p₁ + p₂ + p₃) ≤ 0).trans measureReal_nonneg
  · have hq1 : 0 ≤ 1 - p₁ := by linarith
    have hq2 : 0 ≤ 1 - p₂ := by linarith
    have hq3 : 0 ≤ 1 - p₃ := by linarith
    have hmul := threeStage_signInvariant_prob_mul_le θ hS₁ hS₂ hS₃ hq1 hq2 hq3 h₁ h₂_neg h₂
      h₃_neg h₃
    have hineq : 1 - (p₁ + p₂ + p₃) ≤ (1 - p₁) * (1 - p₂) * (1 - p₃) := by
      nlinarith [mul_nonneg hp₁ hp₂, mul_nonneg (mul_nonneg hq1 hq2) hp₃,
        mul_nonneg hp₁ hp₃, mul_nonneg hp₂ hp₃]
    exact hineq.trans hmul

end ThreeStageFactorization

/-! ### 4. Half-Threshold Empirical Gain Concentration -/

section HalfThresholdConcentration

open scoped Matrix.Norms.L2Operator

private lemma measurableSet_empiricalGainEvent {d k ℓ : ℕ} {δ : ℝ} :
    MeasurableSet (empiricalGainEvent (d := d) k ℓ δ) := by
  rw [empiricalGainEvent_def]
  exact (MeasurableSet.of_discrete : MeasurableSet
    {s : Fin (k * ℓ + 1) → Bool |
      |(ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ| ≤
        5 * Real.log ((k : ℝ) * ℓ) * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))}).preimage
    measurable_fst

private lemma measurableSet_empiricalCrossEvent {d k ℓ : ℕ} :
    MeasurableSet (empiricalCrossEvent d k ℓ) := by
  rw [empiricalCrossEvent_def]
  exact measurableSet_le (measurable_norm.comp ((Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_blockSignGain k ℓ i).comp measurable_fst).smul
      ((measurable_blockNoiseAvg i).comp measurable_snd)).const_smul ((ℓ : ℝ)⁻¹)))
    measurable_const

private lemma measurableSet_empiricalNoiseEvent {d k ℓ : ℕ} :
    MeasurableSet (empiricalNoiseEvent d k ℓ) := by
  rw [empiricalNoiseEvent_def]
  refine measurableSet_le (measurable_norm.comp
    (((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul ((ℓ : ℝ)⁻¹)).sub
      measurable_const)) measurable_const
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  have hc (m : Fin d) : Measurable (fun sz : (Fin (k * ℓ + 1) → Bool) ×
      (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦ (blockNoiseAvg k ℓ sz.2 i).ofLp m) :=
    (EuclideanSpace.proj m).continuous.measurable.comp
      ((measurable_blockNoiseAvg i).comp measurable_snd)
  exact (hc r).mul (hc c)

private lemma measurableSet_empiricalGoodEvent {d k ℓ : ℕ} {δ : ℝ} :
    MeasurableSet (empiricalGoodEvent d k ℓ δ) := by
  rw [empiricalGoodEvent_def]
  exact (measurableSet_empiricalGainEvent.inter measurableSet_empiricalCrossEvent).inter
    measurableSet_empiricalNoiseEvent

private lemma abs_blockSignGain_sq_sub_le_one {k ℓ : ℕ}
    (s : Fin (k * ℓ + 1) → Bool) (i : Fin ℓ) (δ : ℝ) :
    |blockSignGain k ℓ s i ^ 2 - gainSecondMoment k δ| ≤ 1 := by
  have := blockSignGain_sq_nonneg s i; have := blockSignGain_sq_le_one s i
  have := gainSecondMoment_nonneg k δ; have := gainSecondMoment_le_one k δ
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Half-threshold empirical gain concentration (`1 / (2 * k * ℓ) ≤ δ ≤ 1`):
the Step-C sample-split block count `kC * ℓC > n / 2` only guarantees `δ ≥ 1 / (2 * kC * ℓC)`
when `δ ≥ 1 / n`. -/
lemma one_sub_div_le_measureReal_empiricalGainEvent_half {d k ℓ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hn : 3 ≤ k * ℓ) {δ : ℝ}
    (hδ_low : 1 / (2 * (k : ℝ) * (ℓ : ℝ)) ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 2 / ((k : ℝ) * (ℓ : ℝ)) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalGainEvent k ℓ δ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hkl_pos : (0 : ℝ) < (k : ℝ) * (ℓ : ℝ) := mul_pos hk_pos hℓ_pos
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  set L : ℝ := Real.log ((k : ℝ) * (ℓ : ℝ))
  have hL : 1 ≤ L := by
    change 1 ≤ Real.log ((k : ℝ) * (ℓ : ℝ))
    rw [show (k : ℝ) * (ℓ : ℝ) = ((k * ℓ : ℕ) : ℝ) by push_cast; rfl]
    exact one_le_log_of_three_le hn
  set s : ℝ := δ * (k : ℝ) * (ℓ : ℝ)
  have hs_half : 1 / 2 ≤ s := by
    rw [div_le_iff₀ (by positivity)] at hδ_low
    linarith only [hδ_low, show s = δ * k * ℓ from rfl]
  have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) hs_half
  set B : ℝ := 5 * L * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * (ℓ : ℝ)))
  have hℓB_eq : (ℓ : ℝ) * B = 5 * L * Real.sqrt s := by
    have hs : (ℓ : ℝ) * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * (ℓ : ℝ))) = Real.sqrt s := by
      rw [← Real.sqrt_sq hℓ_pos.le, ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hk_pos.ne', hℓ_pos.ne']; simp [s]; ring
    rw [show (ℓ : ℝ) * B =
        5 * L * ((ℓ : ℝ) * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * (ℓ : ℝ))))
      from by simp only [B]; ring, hs]
  have hsqrt_le : Real.sqrt s ≤ (3 / 2 : ℝ) * s :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by positivity))
  let X : Fin ℓ → (Fin (k * ℓ + 1) → Bool) → ℝ :=
    fun i ω ↦ blockSignGain k ℓ ω i ^ 2 - gainSecondMoment k δ
  have hX_indep : iIndepFun X (markovSignMeasure (k * ℓ) δ) :=
    (iIndepFun_blockSignGain_sq δ).comp (fun _ x ↦ x - gainSecondMoment k δ)
      (fun _ ↦ measurable_id.sub measurable_const)
  have hX_mean : ∀ i ∈ (Finset.univ : Finset (Fin ℓ)),
      ∫ ω, X i ω ∂markovSignMeasure (k * ℓ) δ = 0 := fun i _ ↦ by
    simp only [X]; rw [integral_sub Integrable.of_finite (integrable_const _), integral_const,
      probReal_univ, one_smul, gainSecondMoment_eq_blockSignGain hδ0 hδ1 hℓ i, sub_self]
  have hX_sq : ∀ i : Fin ℓ,
      ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ ≤ 4 * δ * (k : ℝ) := fun i ↦ by
    have hvar : Var[fun ω ↦ blockSignGain k ℓ ω i ^ 2; markovSignMeasure (k * ℓ) δ] =
        ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ := by
      rw [variance_eq_integral (Measurable.of_discrete.aemeasurable)]
      congr 1; funext ω; rw [← gainSecondMoment_eq_blockSignGain hδ0 hδ1 hℓ i]
    exact hvar ▸ (variance_blockSignGain_sq_le δ i).trans
      (integral_one_sub_blockSignGain_sq_le hk hδ0 hδ1 hℓ i)
  have hbern := hX_indep.measureReal_abs_sum_ge_le_of_abs_le
    (fun _ _ ↦ Measurable.of_discrete.aemeasurable) hX_mean
    (fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ abs_blockSignGain_sq_sub_le_one ω i δ)
    (show (0 : ℝ) ≤ (ℓ : ℝ) * B by rw [hℓB_eq]; positivity)
  have hv_sum : ∑ i : Fin ℓ, ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ ≤ 4 * s :=
    (Finset.sum_le_sum fun i _ ↦ hX_sq i).trans_eq (by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, s]; ring)
  have hdenom_pos : 0 < 2 * (∑ i : Fin ℓ, ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ +
      1 * ((ℓ : ℝ) * B) / 3) := by
    have : 0 ≤ ∑ i : Fin ℓ, ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
    have : 0 < (ℓ : ℝ) * B := by rw [hℓB_eq]; positivity
    linarith
  have hdenom_le : 2 * (∑ i : Fin ℓ, ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ +
      1 * ((ℓ : ℝ) * B) / 3) ≤ 13 * L * s := by
    rw [hℓB_eq, one_mul]; have hL0 : 0 ≤ L := by linarith
    have : 4 * s ≤ 4 * L * s := by nlinarith
    have : (5 * L * Real.sqrt s) / 3 ≤ (5 / 2 : ℝ) * L * s := by nlinarith
    linarith
  have hexp_le : -((ℓ : ℝ) * B) ^ 2 /
      (2 * (∑ i : Fin ℓ, ∫ ω, X i ω ^ 2 ∂markovSignMeasure (k * ℓ) δ +
        1 * ((ℓ : ℝ) * B) / 3)) ≤ -L := by
    rw [neg_div, neg_le_neg_iff, le_div_iff₀ hdenom_pos]
    have hnum_eq : ((ℓ : ℝ) * B) ^ 2 = 25 * L ^ 2 * s := by
      rw [hℓB_eq, mul_pow, mul_pow, Real.sq_sqrt hs_pos.le]; ring
    have h1 := mul_le_mul_of_nonneg_left hdenom_le (by linarith : 0 ≤ L)
    nlinarith [sq_nonneg L]
  have htail : (markovSignMeasure (k * ℓ) δ).real
      {ω | (ℓ : ℝ) * B ≤ |∑ i : Fin ℓ, X i ω|} ≤ 2 / ((k : ℝ) * (ℓ : ℝ)) := by
    refine hbern.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le)
      zero_le_two).trans_eq ?_)
    rw [Real.exp_neg, Real.exp_log hkl_pos]; ring
  have hcomp : (empiricalGainEvent k ℓ δ)ᶜ ⊆
      {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) |
        (ℓ : ℝ) * B ≤ |∑ i : Fin ℓ, X i sz.1|} := fun sz hsz ↦ by
    simp only [Set.mem_compl_iff, empiricalGainEvent_def, Set.mem_ofPred_eq, not_le] at hsz
    have heq : ∑ i : Fin ℓ, X i sz.1 = (ℓ : ℝ) * ((ℓ : ℝ)⁻¹ *
        ∑ i : Fin ℓ, blockSignGain k ℓ sz.1 i ^ 2 - gainSecondMoment k δ) := by
      simp only [X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hℓ_pos.ne']
    rw [Set.mem_ofPred_eq, heq, abs_mul, abs_of_pos hℓ_pos]
    exact mul_le_mul_of_nonneg_left hsz.le hℓ_pos.le
  have hproj : (gaussianMarkovJointMeasure (k * ℓ) d δ).real
      {sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) |
        (ℓ : ℝ) * B ≤ |∑ i : Fin ℓ, X i sz.1|} =
      (markovSignMeasure (k * ℓ) δ).real {ω | (ℓ : ℝ) * B ≤ |∑ i : Fin ℓ, X i ω|} := by
    rw [gaussianMarkovJointMeasure_def, show {sz : (Fin (k * ℓ + 1) → Bool) ×
        (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) | (ℓ : ℝ) * B ≤ |∑ i : Fin ℓ, X i sz.1|} =
        {ω | (ℓ : ℝ) * B ≤ |∑ i : Fin ℓ, X i ω|} ×ˢ Set.univ from by ext; simp,
      Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hm := measureReal_mono hcomp (measure_ne_top (gaussianMarkovJointMeasure (k * ℓ) d δ) _)
  have hcompl_eq := measureReal_compl
    (measurableSet_empiricalGainEvent (d := d) (k := k) (ℓ := ℓ) (δ := δ))
    (μ := gaussianMarkovJointMeasure (k * ℓ) d δ)
  rw [probReal_univ] at hcompl_eq; linarith only [hm, hproj, htail, hcompl_eq]

/-- Half-threshold empirical good-event probability lower bound (`1 - 5 / (k * ℓ)` for
`1 / (2 * k * ℓ) ≤ δ ≤ 1`). -/
lemma one_sub_div_le_measureReal_empiricalGoodEvent_half {d k ℓ : ℕ}
    (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d) (hn : 3 ≤ k * ℓ) {δ : ℝ}
    (hδ_low : 1 / (2 * (k : ℝ) * (ℓ : ℝ)) ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 5 / ((k : ℝ) * (ℓ : ℝ)) ≤
      (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalGoodEvent d k ℓ δ) := by
  let μ := gaussianMarkovJointMeasure (k * ℓ) d δ
  have hG := one_sub_div_le_measureReal_empiricalGainEvent_half (d := d) hk hℓ hn hδ_low hδ1
  have hC := one_sub_div_le_measureReal_empiricalCrossEvent hk hℓ hd hn δ
  have hN := one_sub_div_le_measureReal_empiricalNoiseEvent hk hℓ hd hn δ
  have hsub : (empiricalGoodEvent d k ℓ δ)ᶜ ⊆ (empiricalGainEvent (d := d) k ℓ δ)ᶜ ∪
      ((empiricalCrossEvent d k ℓ)ᶜ ∪ (empiricalNoiseEvent d k ℓ)ᶜ) := fun sz hsz ↦ by
    rw [empiricalGoodEvent_def] at hsz
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union] at hsz ⊢; tauto
  have hc := (measureReal_mono hsub (measure_ne_top μ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
  rw [probReal_compl_eq_one_sub measurableSet_empiricalGoodEvent,
    probReal_compl_eq_one_sub measurableSet_empiricalGainEvent,
    probReal_compl_eq_one_sub measurableSet_empiricalCrossEvent,
    probReal_compl_eq_one_sub measurableSet_empiricalNoiseEvent] at hc
  dsimp only [μ] at hc hG hC hN
  linarith only [hc, hG, hC, hN,
    show 2 / ((k : ℝ) * ℓ) + (1 / ((k : ℝ) * ℓ) + 2 / ((k : ℝ) * ℓ)) =
      5 / ((k : ℝ) * ℓ) by ring]

end HalfThresholdConcentration

/-! ### 6. Prefix Good-Event, Disjoint-Block Moments, and 1D Slice Bounds -/

section SliceAndMomentBounds

open TauCeti.Probability

/-- High-probability lower bound `1 - 10 / n` on any measurable prefix event containing the
image of `empiricalGoodEvent d k ℓ δ` under `gaussianMarkovSample θ`, whenever `n < 2 * k * ℓ`
and `1 / n ≤ δ ≤ 1 / 2`. -/
lemma one_sub_ten_div_le_prefix_of_empiricalGoodEvent {n d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hd : 1 ≤ d) (hn : 32 ≤ n) (hkl : k * ℓ ≤ n) (hlt2 : n < 2 * (k * ℓ)) {δ : ℝ}
    (hδ_low : 1 / (n : ℝ) ≤ δ) (hδ1 : δ ≤ 1 / 2) (θ : EuclideanSpace ℝ (Fin d))
    {S : Set (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    (hsub : ∀ sz ∈ empiricalGoodEvent d k ℓ δ, gaussianMarkovSample θ sz ∈ S) :
    1 - 10 / (n : ℝ) ≤ (gaussianMarkovMeasure n d δ θ).real
      {x | (fun j : Fin (k * ℓ) ↦ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩) ∈ S} := by
  have hδ0 : 0 ≤ δ := le_trans (by positivity) hδ_low
  have h2kl : (n : ℝ) ≤ 2 * (k : ℝ) * ℓ := by
    have : (n : ℝ) < 2 * ((k : ℝ) * ℓ) := by exact_mod_cast hlt2
    linarith only [this]
  have hgood := one_sub_div_le_measureReal_empiricalGoodEvent_half hk hℓ hd (by omega)
    ((div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < n) h2kl).trans hδ_low)
    (by linarith only [hδ1])
  have h10 : 5 / ((k : ℝ) * ℓ) ≤ 10 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h2kl]
  have hproj : Measurable (fun (x : Fin n → EuclideanSpace ℝ (Fin d)) (j : Fin (k * ℓ)) ↦
      x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩) :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  change 1 - 10 / (n : ℝ) ≤ (gaussianMarkovMeasure n d δ θ).real
    ((fun x j ↦ x ⟨j.val, Nat.lt_of_lt_of_le j.isLt hkl⟩) ⁻¹' S)
  rw [Measure.real_def, ← Measure.map_apply hproj hS,
    gaussianMarkovMeasure_map_prefix hkl hδ0 (by linarith only [hδ1]) θ,
    gaussianMarkovMeasure_def, Measure.map_apply (measurable_gaussianMarkovSample θ) hS,
    ← Measure.real_def]
  exact (by linarith only [hgood, h10] : 1 - 10 / (n : ℝ) ≤
    (gaussianMarkovJointMeasure (k * ℓ) d δ).real (empiricalGoodEvent d k ℓ δ)).trans
    (measureReal_mono hsub (measure_ne_top _ _))

/-- Markov second-moment upper bound on the tail probability `{ω | τ ≤ |Y ω|}`. -/
lemma markov_abs_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {Y : Ω → ℝ} (hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ) {v2 τ : ℝ}
    (hv2 : ∫ ω, Y ω ^ 2 ∂μ ≤ v2) (hτ : 0 < τ) :
    μ.real {ω | τ ≤ |Y ω|} ≤ v2 / τ ^ 2 := by
  have hmk := (mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω ↦ sq_nonneg (Y ω)) hY2 (τ ^ 2)).trans hv2
  have hsub : {ω | τ ≤ |Y ω|} ⊆ {ω | τ ^ 2 ≤ Y ω ^ 2} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢; simpa [sq_abs] using pow_le_pow_left₀ hτ.le hω 2
  exact (le_div_iff₀ (sq_pos_of_pos hτ)).mpr ((mul_comm _ (τ ^ 2)).trans_le
    ((mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top μ _))
      (sq_nonneg τ)).trans hmk))

/-- Fourth-moment Paley--Zygmund band lower bound for `μ.real {ω | a ≤ |Y ω| ∧ |Y ω| ≤ b}`. -/
lemma sq_tail_band_prob_ge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_mem4 : MemLp Y 4 μ)
    {v2 v4 θ a b : ℝ} (hv2 : ∫ ω, Y ω ^ 2 ∂μ = v2) (hv4 : ∫ ω, Y ω ^ 4 ∂μ ≤ v4)
    (hv4_pos : 0 < v4) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb0 : 0 < b) (ha_sq : a ^ 2 ≤ θ * v2) :
    (1 - θ) ^ 2 * v2 ^ 2 / v4 - v2 / b ^ 2 ≤ μ.real {ω | a ≤ |Y ω| ∧ |Y ω| ≤ b} := by
  have hpz : (1 - θ) ^ 2 * v2 ^ 2 / v4 ≤ μ.real {ω | θ * v2 ≤ Y ω ^ 2} :=
    (div_le_iff₀ hv4_pos).mpr
      (((hv2 ▸ sq_one_sub_mul_sq_integral_sq_le_measureReal_sq_ge_mul_integral_pow_four
        hY_meas hY_mem4 hθ0 hθ1)).trans (mul_le_mul_of_nonneg_left hv4 (by positivity)))
  have hmk := markov_abs_sq_le
    ((hY_mem4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_sq) hv2.le hb0
  have hsub : {ω | θ * v2 ≤ Y ω ^ 2} ⊆ {ω | a ≤ |Y ω| ∧ |Y ω| ≤ b} ∪ {ω | b ≤ |Y ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_cases hb : |Y ω| ≤ b
    · left; exact ⟨le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (abs_nonneg _)
        (by rw [sq_abs]; exact ha_sq.trans hω), hb⟩
    · right; exact (not_le.mp hb).le
  have hmu := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith only [hpz, hmk, hmu]

private lemma integrable_pow4_iff_memLp4 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Measurable f) : Integrable (fun ω ↦ f ω ^ 4) μ ↔ MemLp f 4 μ := by
  rw [← integrable_norm_rpow_iff hf.aestronglyMeasurable (by norm_num) (by norm_num)]
  simp_rw [Real.norm_eq_abs, show (4 : ℝ≥0∞).toReal = (4 : ℕ) by norm_num, Real.rpow_natCast,
    show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs]

/-- Second-, first-, and fourth-moment bounds for sums of centered, fourth-integrable real random
variables measurable with respect to pairwise disjoint blocks of independent coordinates. -/
lemma integral_sum_pow_four_le_of_disjointBlocks {ι κ Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {β : ι → Type*} [(i : ι) → MeasurableSpace (β i)]
    {Z : (i : ι) → Ω → β i} (hZ : iIndepFun Z μ) (hZ_meas : ∀ i, Measurable (Z i))
    {S : κ → Set ι} (hS : Pairwise fun a b ↦ Disjoint (S a) (S b))
    {f : κ → Ω → ℝ} (hf_meas : ∀ k, Measurable (f k))
    (hf_block : ∀ k, @Measurable Ω ℝ (blockSigma Z (S k)) _ (f k))
    (hf_int4 : ∀ k, Integrable (fun ω ↦ f k ω ^ 4) μ) (hf_mean : ∀ k, ∫ ω, f k ω ∂μ = 0)
    (s : Finset κ) :
    ∫ ω, (∑ i ∈ s, f i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ∂μ = 0 ∧ MemLp (fun ω ↦ ∑ i ∈ s, f i ω) 4 μ ∧
      ∫ ω, (∑ i ∈ s, f i ω) ^ 4 ∂μ ≤
        (∑ i ∈ s, ∫ ω, f i ω ^ 4 ∂μ) + 3 * (∑ i ∈ s, ∫ ω, f i ω ^ 2 ∂μ) ^ 2 := by
  classical
  have hpow_int {g : Ω → ℝ} (hg : Measurable g) (hg4 : Integrable (fun ω ↦ g ω ^ 4) μ)
      (p : ℕ) (hp : p ≤ 4) : Integrable (fun ω ↦ g ω ^ p) μ :=
    (hg4.add (integrable_const 1)).mono' (hg.pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_pow, Pi.add_apply]
        rcases le_total |g ω| 1 with h | h
        · have hg4_nn : 0 ≤ g ω ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; positivity
          exact (pow_le_one₀ (abs_nonneg _) h).trans (by linarith only [hg4_nn])
        · have h4 : |g ω| ^ 4 = g ω ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
          exact ((pow_le_pow_right₀ h hp).trans_eq h4).trans (by linarith))
  induction s using Finset.induction with
  | empty => exact ⟨by simp, by simp, by simp, by simp⟩
  | @insert k s hk ih =>
    rcases ih with ⟨ih_sq, ih_mean, ih_mem4, ih_four⟩
    let u : Ω → ℝ := f k; let v : Ω → ℝ := fun ω ↦ ∑ i ∈ s, f i ω
    have hu_m : Measurable u := hf_meas k
    have hv_m : Measurable v := Finset.measurable_sum s fun i _ ↦ hf_meas i
    have hv4 : Integrable (fun ω ↦ v ω ^ 4) μ := (integrable_pow4_iff_memLp4 hv_m).mpr ih_mem4
    have huv : u ⟂ᵢ[μ] v := indepFun_of_measurable_blockSigma (hZ.precomp Subtype.coe_injective)
      (fun i _ ↦ hZ_meas i) (Set.disjoint_iUnion₂_right.mpr fun i hi ↦
        hS (ne_of_mem_of_not_mem hi hk).symm) (hf_block k)
      (Finset.measurable_sum (m := blockSigma Z (⋃ i ∈ s, S i)) s
        fun i hi ↦ (hf_block i).mono (blockSigma_mono (Set.subset_biUnion_of_mem hi)) le_rfl)
    have hmul (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) : Integrable (fun ω ↦ u ω ^ a * v ω ^ b) μ ∧
        ∫ ω, u ω ^ a * v ω ^ b ∂μ = (∫ ω, u ω ^ a ∂μ) * ∫ ω, v ω ^ b ∂μ := by
      have hi := huv.comp (continuous_pow a).measurable (continuous_pow b).measurable
      have hua := hpow_int hu_m (hf_int4 k) a ha; have hvb := hpow_int hv_m hv4 b hb
      exact ⟨IndepFun.integrable_mul hi hua hvb,
        IndepFun.integral_fun_mul_eq_mul_integral hi hua.aestronglyMeasurable
          hvb.aestronglyMeasurable⟩
    have h11 := hmul 1 1 (by omega) (by omega); have h31 := hmul 3 1 (by omega) (by omega)
    have h13 := hmul 1 3 (by omega) (by omega); have h22 := hmul 2 2 (by omega) (by omega)
    have hsum : ∀ ω, ∑ i ∈ insert k s, f i ω = u ω + v ω := fun ω ↦ Finset.sum_insert hk
    have hu1 : Integrable u μ := by simpa using hpow_int hu_m (hf_int4 k) 1 (by omega)
    have hv1 : Integrable v μ := by simpa using hpow_int hv_m hv4 1 (by omega)
    have hu2 : Integrable (fun ω ↦ u ω ^ 2) μ := hpow_int hu_m (hf_int4 k) 2 (by omega)
    have hv2 : Integrable (fun ω ↦ v ω ^ 2) μ := hpow_int hv_m hv4 2 (by omega)
    have i11 : Integrable (fun ω ↦ 2 * (u ω * v ω)) μ := by simpa using h11.1.const_mul 2
    have i11v : Integrable (fun ω ↦ 2 * (u ω * v ω) + v ω ^ 2) μ := i11.add hv2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [show (fun ω ↦ (∑ i ∈ insert k s, f i ω) ^ 2) =
          fun ω ↦ u ω ^ 2 + (2 * (u ω * v ω) + v ω ^ 2) from by ext ω; rw [hsum]; ring,
        integral_add hu2 i11v, integral_add i11 hv2, integral_const_mul,
        show ∫ ω, u ω * v ω ∂μ = 0 from by simpa [u, hf_mean k] using h11.2,
        Finset.sum_insert hk, ih_sq]; ring
    · simp_rw [hsum]; rw [integral_add hu1 hv1, hf_mean k, ih_mean, add_zero]
    · simp_rw [hsum]; exact ((integrable_pow4_iff_memLp4 hu_m).mp (hf_int4 k)).add ih_mem4
    · have i31 : Integrable (fun ω ↦ 4 * (u ω ^ 3 * v ω)) μ := by simpa using h31.1.const_mul 4
      have i22 : Integrable (fun ω ↦ 6 * (u ω ^ 2 * v ω ^ 2)) μ := h22.1.const_mul 6
      have i13 : Integrable (fun ω ↦ 4 * (u ω * v ω ^ 3)) μ := by simpa using h13.1.const_mul 4
      have j1 : Integrable (fun ω ↦ 4 * (u ω * v ω ^ 3) + v ω ^ 4) μ := i13.add hv4
      have j2 : Integrable (fun ω ↦ 6 * (u ω ^ 2 * v ω ^ 2) +
          (4 * (u ω * v ω ^ 3) + v ω ^ 4)) μ := i22.add j1
      have j3 : Integrable (fun ω ↦ 4 * (u ω ^ 3 * v ω) +
          (6 * (u ω ^ 2 * v ω ^ 2) + (4 * (u ω * v ω ^ 3) + v ω ^ 4))) μ := i31.add j2
      rw [show (fun ω ↦ (∑ i ∈ insert k s, f i ω) ^ 4) = fun ω ↦ u ω ^ 4 + (4 * (u ω ^ 3 * v ω) +
            (6 * (u ω ^ 2 * v ω ^ 2) + (4 * (u ω * v ω ^ 3) + v ω ^ 4))) from by
          ext ω; rw [hsum]; ring,
        integral_add (hf_int4 k) j3, integral_add i31 j2, integral_add i22 j1, integral_add i13 hv4,
        integral_const_mul, integral_const_mul, integral_const_mul,
        show ∫ ω, u ω ^ 3 * v ω ∂μ = 0 from by simpa [v, ih_mean] using h31.2,
        show ∫ ω, u ω * v ω ^ 3 ∂μ = 0 from by simpa [u, hf_mean k] using h13.2, h22.2]
      simp only [mul_zero, zero_add, Finset.sum_insert hk]
      dsimp only [u, v]; rw [ih_sq]
      nlinarith only [ih_four, sq_nonneg (∫ ω, f k ω ^ 2 ∂μ)]

/-- Coordinate projection of `stdGaussianNoiseMeasure N 1` onto `Fin N → ℝ` equals the product
measure of `N` independent standard normal distributions `gaussianReal 0 1`. -/
lemma stdGaussianNoiseMeasure_one_map_coord0 (N : ℕ) :
    Measure.map (fun z : Fin N → EuclideanSpace ℝ (Fin 1) ↦ fun j ↦ (z j).ofLp 0)
        (stdGaussianNoiseMeasure N 1) = Measure.pi fun _ : Fin N ↦ gaussianReal 0 1 := by
  have hcoord : Measurable (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hproj : Measure.map (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0)
      (stdGaussian (EuclideanSpace ℝ (Fin 1))) = gaussianReal 0 1 := by
    rw [← map_pi_eq_stdGaussian (ι := Fin 1), Measure.map_map hcoord
      (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable]
    exact (measurePreserving_eval (fun _ : Fin 1 ↦ gaussianReal 0 1) 0).map_eq
  rw [stdGaussianNoiseMeasure_def, Measure.pi_map_pi (fun _ ↦ hcoord.aemeasurable)]
  simp_rw [hproj]

/-- Slice lower bound on `gaussianMarkovMeasure N 1 δ θ` via a good sign-path event `Gs` and
sign-dependent standard-Gaussian noise events `Gz s`. -/
lemma prob_oneDim_gaussianMarkov_ge_of_slice {N : ℕ} {δ : ℝ} (θ : EuclideanSpace ℝ (Fin 1))
    {A : Set (Fin N → EuclideanSpace ℝ (Fin 1))} (hA : MeasurableSet A)
    {Gs : Set (Fin (N + 1) → Bool)} {Gz : (Fin (N + 1) → Bool) → Set (Fin N → ℝ)}
    (hGz_meas : ∀ s, MeasurableSet (Gz s))
    (hsub : ∀ s ∈ Gs, ∀ z : Fin N → EuclideanSpace ℝ (Fin 1),
      (fun j ↦ (z j).ofLp 0) ∈ Gz s → gaussianMarkovSample θ (s, z) ∈ A)
    {ps pz : ℝ} (hps0 : 0 ≤ ps) (hpz0 : 0 ≤ pz) (hps : ps ≤ (markovSignMeasure N δ).real Gs)
    (hpz : ∀ s ∈ Gs, pz ≤ (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).real (Gz s)) :
    ps * pz ≤ (gaussianMarkovMeasure N 1 δ θ).real A := by
  classical
  let proj : (Fin N → EuclideanSpace ℝ (Fin 1)) → (Fin N → ℝ) := fun z j ↦ (z j).ofLp 0
  have hproj_m : Measurable proj := Measurable.of_eval fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable.comp (measurable_pi_apply j)
  let E : Set ((Fin (N + 1) → Bool) × (Fin N → ℝ)) := {sw | sw.1 ∈ Gs ∧ sw.2 ∈ Gz sw.1}
  have hE_m : MeasurableSet E := by
    rw [show E = ⋃ s ∈ Gs, {s} ×ˢ Gz s from by ext ⟨s, w⟩; simp [E]]
    exact MeasurableSet.biUnion (Set.to_countable Gs) fun s _ ↦
      MeasurableSet.of_discrete.prod (hGz_meas s)
  let μ := (markovSignMeasure N δ).prod (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1)
  have hμ_map : (gaussianMarkovJointMeasure N 1 δ).map (Prod.map id proj) = μ := by
    rw [gaussianMarkovJointMeasure_def, ← Measure.map_prod_map (markovSignMeasure N δ)
        (stdGaussianNoiseMeasure N 1) measurable_id hproj_m,
      Measure.map_id, stdGaussianNoiseMeasure_one_map_coord0]
  have hle_meas : μ E ≤ (gaussianMarkovMeasure N 1 δ θ) A := by
    rw [← hμ_map, Measure.map_apply (measurable_id.prodMap hproj_m) hE_m,
      gaussianMarkovMeasure_def, Measure.map_apply (measurable_gaussianMarkovSample θ) hA]
    exact measure_mono fun ⟨s, z⟩ ⟨hs, hz⟩ ↦ hsub s hs z hz
  have hμE_ge : ENNReal.ofReal ps * ENNReal.ofReal pz ≤ μ E := by
    rw [Measure.prod_apply hE_m]
    refine (mul_le_mul_of_nonneg_right ((ENNReal.ofReal_toReal
        (measure_ne_top (markovSignMeasure N δ) Gs)) ▸
        ENNReal.ofReal_le_ofReal hps) zero_le).trans ?_
    rw [← setLIntegral_one (μ := markovSignMeasure N δ) Gs, ← lintegral_indicator .of_discrete,
      mul_comm, ← lintegral_const_mul _ (.indicator measurable_const .of_discrete)]
    refine lintegral_mono fun s ↦ ?_
    by_cases hs : s ∈ Gs
    · simp only [Set.indicator_of_mem hs, mul_one,
        show Prod.mk s ⁻¹' E = Gz s from by ext w; simp [E, hs]]
      exact (ENNReal.ofReal_toReal (measure_ne_top
        (Measure.pi fun _ : Fin N ↦ gaussianReal 0 1) (Gz s))) ▸
        ENNReal.ofReal_le_ofReal (hpz s hs)
    · simp [hs]
  rw [Measure.real]
  exact (ENNReal.toReal_ofReal (mul_nonneg hps0 hpz0)).symm.trans_le (ENNReal.toReal_mono
    (measure_ne_top _ _) (((ENNReal.ofReal_mul hps0).symm ▸ hμE_ge).trans hle_meas))

end SliceAndMomentBounds

end Papers.arxiv_2206_02455
