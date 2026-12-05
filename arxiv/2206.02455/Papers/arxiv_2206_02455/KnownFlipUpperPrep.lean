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

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_02455.Spectral
public import TauCeti.Analysis.Normed.Module.CoveringNumber

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Notation
import TauCeti.Analysis.InnerProductSpace.BilinearNet
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Probability.Moments.Bernstein

/-!
# Empirical Block Concentration Events and Expectation Bounds

Empirical concentration events and expectation bounds for the block-averaged PCA estimator in the
high-dimensional binary Markov Gaussian mixture model (`arXiv:2206.02455`) under standard Lean
axioms:

1. **Empirical concentration events**: literal source events `paperGainEvent`, `paperCrossEvent`,
   `paperNoiseEvent`, `paperGoodEvent` together with the `log(k * ℓ)`-scaled events
   `empiricalGainEvent`, `empiricalCrossEvent`, `empiricalNoiseEvent`, and `empiricalGoodEvent`.
2. **Block-rescaled Gaussian laws and sphere-net discretization**: `rescaleBlockNoise`,
   `measurePreserving_rescaleBlockNoise`, `hasLaw_weightedSum_stdGaussian`,
   `hasLaw_inner_unit_stdGaussian`, and `isHermitian_l2_opNorm_le_of_isCover_sphere`.
3. **Expectation bounds of Lemma 7**: `integral_abs_empGain_sub_le` (exact constant `2`),
   `integral_norm_empCross_le` (exact constant `1`), and `integral_opNorm_empNoise_sub_le` (exact
   constants `13` and `10`).

## Main declarations

- `paperGainEvent`, `paperCrossEvent`, `paperNoiseEvent`, `paperGoodEvent`,
  `empiricalGainEvent`, `empiricalCrossEvent`, `empiricalNoiseEvent`, `empiricalGoodEvent`.
- `rescaleBlockNoise`, `measurePreserving_rescaleBlockNoise`, `hasLaw_weightedSum_stdGaussian`,
  `hasLaw_inner_unit_stdGaussian`, `isHermitian_l2_opNorm_le_of_isCover_sphere`.
- `integral_abs_empGain_sub_le`, `integral_norm_empCross_le`, `integral_opNorm_empNoise_sub_le`.

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Lemma `\ref{lem:concentration of empirical terms}` (events and expectation bounds):
    `paperGainEvent`, `paperCrossEvent`, `paperNoiseEvent`, `paperGoodEvent`,
    `empiricalGainEvent`, `empiricalCrossEvent`, `empiricalNoiseEvent`, `empiricalGoodEvent`,
    `integral_abs_empGain_sub_le`, `integral_norm_empCross_le`,
    `integral_opNorm_empNoise_sub_le`.

## Formalization Notes

None in the expectation bounds of this module; small-dimension high-probability concentration is
addressed via `empiricalGoodEvent`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal NNReal BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2206_02455

/-! ### 1. Empirical Concentration Events and Expectation Bounds -/

section EmpiricalEventsAndLemma7

/-- Literal gain-concentration event `ℰ'_{n, δ, k}` (`n = k * ℓ`). -/
def paperGainEvent {d : ℕ} (k ℓ : ℕ) (δ : ℝ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  {sz | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| ≤
    5 * Real.sqrt (δ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) * ℓ) / ((k : ℝ) * ℓ))}

lemma paperGainEvent_def {d : ℕ} (k ℓ : ℕ) (δ : ℝ) :
    paperGainEvent (d := d) k ℓ δ =
      {sz | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| ≤
        5 * Real.sqrt (δ * (k : ℝ) ^ 2 * Real.log ((k : ℝ) * ℓ) / ((k : ℝ) * ℓ))} := rfl

/-- Literal cross-term event `ℰ''_{n, d, k}` (`n = k * ℓ`). -/
def paperCrossEvent (d k ℓ : ℕ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ≤
    7 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ))}

lemma paperCrossEvent_def (d k ℓ : ℕ) :
    paperCrossEvent d k ℓ =
      {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ≤
        7 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ))} := rfl

/-- Literal noise-covariance event `ℰ'''_{n, d, k}` (`n = k * ℓ`). -/
def paperNoiseEvent (d k ℓ : ℕ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
      Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
        ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
    4 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ((k : ℝ) * ℓ))) + 4 * (d : ℝ) / ((k : ℝ) * ℓ)}

lemma paperNoiseEvent_def (d k ℓ : ℕ) :
    paperNoiseEvent d k ℓ =
      {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
            ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        4 * Real.sqrt ((d : ℝ) / ((k : ℝ) * ((k : ℝ) * ℓ))) + 4 * (d : ℝ) / ((k : ℝ) * ℓ)} := rfl

/-- Combined literal empirical event `ℰ_{n, d, δ, k} = ℰ' ∩ ℰ'' ∩ ℰ'''` (`n = k * ℓ`). -/
def paperGoodEvent (d k ℓ : ℕ) (δ : ℝ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  paperGainEvent k ℓ δ ∩ paperCrossEvent d k ℓ ∩ paperNoiseEvent d k ℓ

lemma paperGoodEvent_def (d k ℓ : ℕ) (δ : ℝ) :
    paperGoodEvent d k ℓ δ =
      paperGainEvent k ℓ δ ∩ paperCrossEvent d k ℓ ∩ paperNoiseEvent d k ℓ := rfl

/-- `log(n)`-scaled gain event holding with probability `≥ 1 - 2 / n` for all `3 ≤ n`. -/
def empiricalGainEvent {d : ℕ} (k ℓ : ℕ) (δ : ℝ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  {sz | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| ≤
    5 * Real.log ((k : ℝ) * ℓ) * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))}

lemma empiricalGainEvent_def {d : ℕ} (k ℓ : ℕ) (δ : ℝ) :
    empiricalGainEvent (d := d) k ℓ δ =
      {sz | |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) ^ 2 - gainSecondMoment k δ| ≤
        5 * Real.log ((k : ℝ) * ℓ) * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))} := rfl

/-- `log(n)`-scaled cross-term event holding with probability `≥ 1 - 1 / n` for all `1 ≤ d` and
`3 ≤ n`. -/
def empiricalCrossEvent (d k ℓ : ℕ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ≤
    3 * Real.log ((k : ℝ) * ℓ) * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ))}

lemma empiricalCrossEvent_def (d k ℓ : ℕ) :
    empiricalCrossEvent d k ℓ =
      {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ ≤
        3 * Real.log ((k : ℝ) * ℓ) * Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ))} := rfl

/-- `log(n)`-scaled noise-covariance event holding with probability `≥ 1 - 2 / n` for all `1 ≤ d`
and `3 ≤ n`. -/
def empiricalNoiseEvent (d k ℓ : ℕ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
      Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
        ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
    8 * Real.log ((k : ℝ) * ℓ) * Real.sqrt ((d : ℝ) / ((k : ℝ) * ((k : ℝ) * ℓ))) +
      13 * Real.log ((k : ℝ) * ℓ) * (d : ℝ) / ((k : ℝ) * ℓ)}

lemma empiricalNoiseEvent_def (d k ℓ : ℕ) :
    empiricalNoiseEvent d k ℓ =
      {sz | ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          Matrix.vecMulVec (blockNoiseAvg k ℓ sz.2 i).ofLp (blockNoiseAvg k ℓ sz.2 i).ofLp -
            ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ ≤
        8 * Real.log ((k : ℝ) * ℓ) * Real.sqrt ((d : ℝ) / ((k : ℝ) * ((k : ℝ) * ℓ))) +
          13 * Real.log ((k : ℝ) * ℓ) * (d : ℝ) / ((k : ℝ) * ℓ)} := rfl

/-- High-probability empirical event holding with probability `≥ 1 - 5 / (k * ℓ)` across all
dimensions `1 ≤ d ≤ k * ℓ` (`3 ≤ k * ℓ`, `1 / (k * ℓ) ≤ δ ≤ 1`). -/
def empiricalGoodEvent (d k ℓ : ℕ) (δ : ℝ) :
    Set ((Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d))) :=
  empiricalGainEvent k ℓ δ ∩ empiricalCrossEvent d k ℓ ∩ empiricalNoiseEvent d k ℓ

lemma empiricalGoodEvent_def (d k ℓ : ℕ) (δ : ℝ) :
    empiricalGoodEvent d k ℓ δ =
      empiricalGainEvent k ℓ δ ∩ empiricalCrossEvent d k ℓ ∩ empiricalNoiseEvent d k ℓ := rfl

lemma one_le_log_of_three_le {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have he : Real.exp 1 ≤ (n : ℝ) := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h2 : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simpa using Real.log_le_log (Real.exp_pos 1) he

lemma log_seventeen_le : Real.log 17 ≤ 17 / 6 := by
  have h17 : (17 : ℝ) ^ 6 ≤ Real.exp 17 := by
    have he : (271828 / 100000 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hexp : Real.exp 17 = Real.exp 1 ^ 17 := by rw [← Real.exp_nat_mul]; norm_num
    calc (17 : ℝ) ^ 6 ≤ (271828 / 100000 : ℝ) ^ 17 := by norm_num
      _ ≤ Real.exp 1 ^ 17 := pow_le_pow_left₀ (by norm_num) he 17
      _ = Real.exp 17 := hexp.symm
  have hlog := Real.log_le_log (by positivity) h17
  rw [Real.log_pow, Real.log_exp] at hlog; push_cast at hlog; linarith

lemma log_seventeen_le_three : Real.log 17 ≤ 3 :=
  log_seventeen_le.trans (by norm_num)

/-- Rescaled `i`-th block noise `W_i = √k • Z̄_i`, which is i.i.d. `stdGaussian` when `0 < k`. -/
noncomputable def rescaleBlockNoise {d : ℕ} (k ℓ : ℕ)
    (z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (k : ℝ) • blockNoiseAvg k ℓ z i

lemma rescaleBlockNoise_def {d : ℕ} (k ℓ : ℕ)
    (z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    rescaleBlockNoise k ℓ z i = Real.sqrt (k : ℝ) • blockNoiseAvg k ℓ z i := rfl

lemma measurable_rescaleBlockNoise {d k ℓ : ℕ} :
    Measurable (rescaleBlockNoise (d := d) k ℓ) :=
  Measurable.of_eval fun i ↦ (measurable_blockNoiseAvg i).const_smul (Real.sqrt (k : ℝ))

lemma blockNoiseAvg_eq_inv_sqrt_smul {d k ℓ : ℕ} (hk : 0 < k)
    (z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    blockNoiseAvg k ℓ z i = (Real.sqrt (k : ℝ))⁻¹ • rescaleBlockNoise k ℓ z i := by
  have hk0 : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  simp [rescaleBlockNoise, smul_smul, inv_mul_cancel₀ hk0.ne']

/-- Weighted linear combination `∑ i, c i • w i` of i.i.d. `stdGaussian` vectors with unit `ℓ²`
weight vector `∑ i, c i ^ 2 = 1` has law `stdGaussian`. -/
lemma hasLaw_weightedSum_stdGaussian {ι : Type*} [Fintype ι] {d : ℕ} {c : ι → ℝ}
    (hc : ∑ i : ι, c i ^ 2 = 1) :
    HasLaw (fun w : ι → EuclideanSpace ℝ (Fin d) ↦ ∑ i : ι, c i • w i)
      (stdGaussian (EuclideanSpace ℝ (Fin d)))
      (Measure.pi fun _ : ι ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) := by
  have hm : Measurable (fun w : ι → EuclideanSpace ℝ (Fin d) ↦ ∑ i : ι, c i • w i) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).const_smul (c i)
  refine ⟨hm.aemeasurable, ?_⟩
  apply Measure.ext_of_charFun (E := EuclideanSpace ℝ (Fin d))
  ext t
  rw [charFun_apply, integral_map hm.aemeasurable (by fun_prop), charFun_stdGaussian]
  have hexp : ∀ w : ι → EuclideanSpace ℝ (Fin d),
      Complex.exp ((⟪∑ i : ι, c i • w i, t⟫ : ℂ) * Complex.I) =
        ∏ i : ι, Complex.exp ((⟪w i, c i • t⟫ : ℂ) * Complex.I) := fun w ↦ by
    rw [sum_inner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hexp,
    integral_fintype_prod_eq_prod
      (f := fun i x ↦ Complex.exp ((⟪x, c i • t⟫ : ℂ) * Complex.I)),
    ← charFun_apply, charFun_stdGaussian]
  rw [← Complex.exp_sum]
  congr 1
  have hreal : ∑ i : ι, ‖c i • t‖ ^ 2 = ‖t‖ ^ 2 := by
    simp_rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.sum_mul, hc, one_mul]
  calc ∑ i : ι, (-(↑‖c i • t‖ ^ 2 : ℂ) / 2)
      = ∑ i : ι, (-((↑(‖c i • t‖ ^ 2) : ℂ) / 2)) :=
          Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
    _ = -((↑(∑ i : ι, ‖c i • t‖ ^ 2) : ℂ) / 2) := by
          rw [Finset.sum_neg_distrib, ← Finset.sum_div]; push_cast; rfl
    _ = -(↑‖t‖ ^ 2 : ℂ) / 2 := by rw [hreal]; push_cast; ring

/-- Rescaling `blockNoiseAvg` by `√k` preserves the i.i.d. `stdGaussian` law across the `ℓ`
blocks. -/
lemma measurePreserving_rescaleBlockNoise {d k ℓ : ℕ} (hk : 0 < k) :
    MeasurePreserving (rescaleBlockNoise (d := d) k ℓ)
      (stdGaussianNoiseMeasure (k * ℓ) d) (stdGaussianNoiseMeasure ℓ d) := by
  classical
  refine ⟨measurable_rescaleBlockNoise, ?_⟩
  let μ := stdGaussianNoiseMeasure (k * ℓ) d
  let evalB (i : Fin ℓ) (z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) (j : Fin k) :
      EuclideanSpace ℝ (Fin d) := z (blockIndex i j)
  have heval_meas (i : Fin ℓ) : Measurable (evalB i) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (blockIndex i j)
  have hpi : iIndepFun (fun m : Fin (k * ℓ) ↦ fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦ z m)
      μ := iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hind_all : iIndepFun (fun p : Fin ℓ × Fin k ↦
      fun z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d) ↦ z (blockIndex p.1 p.2)) μ :=
    hpi.precomp blockIndex_injective
  have hind_blocks : iIndepFun evalB μ := by
    refine iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s hs ↦ ?_
    induction S using Finset.induction with
    | empty => simp
    | insert a S' haS' ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert haS']
      have hdisj : Disjoint
          ({p : Fin ℓ × Fin k | p.1 = a} : Set (Fin ℓ × Fin k))
          ({p : Fin ℓ × Fin k | p.1 ∈ S'} : Set (Fin ℓ × Fin k)) := by
        rw [Set.disjoint_left]
        rintro ⟨i, j⟩ h1 h2
        rw [Set.mem_ofPred_eq] at h1 h2
        exact haS' (h1 ▸ h2)
      have hind_pair := hind_all.indepFun_set
        {p : Fin ℓ × Fin k | p.1 = a} {p : Fin ℓ × Fin k | p.1 ∈ S'}
        hdisj (fun p ↦ measurable_pi_apply (blockIndex p.1 p.2))
      let φa : (↥{p : Fin ℓ × Fin k | p.1 = a} → EuclideanSpace ℝ (Fin d)) →
          (Fin k → EuclideanSpace ℝ (Fin d)) := fun w j ↦ w ⟨(a, j), rfl⟩
      let ψS' : (↥{p : Fin ℓ × Fin k | p.1 ∈ S'} → EuclideanSpace ℝ (Fin d)) →
          (∀ i : ↥S', Fin k → EuclideanSpace ℝ (Fin d)) := fun w i j ↦ w ⟨(i.1, j), i.2⟩
      have hφa : Measurable φa := Measurable.of_eval fun j ↦
        measurable_pi_apply (⟨(a, j), rfl⟩ : ↥{p : Fin ℓ × Fin k | p.1 = a})
      have hψS' : Measurable ψS' := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
        measurable_pi_apply (⟨(i.1, j), i.2⟩ : ↥{p : Fin ℓ × Fin k | p.1 ∈ S'})
      have hind_comp := hind_pair.comp hφa hψS'
      have h_eq := hind_comp.measure_inter_preimage_eq_mul
        (s a) {y : ∀ i : ↥S', Fin k → EuclideanSpace ℝ (Fin d) | ∀ i : ↥S', y i ∈ s i.1}
        (hs a (Finset.mem_insert_self a S'))
        (by
          have hset : {y : ∀ i : ↥S', Fin k → EuclideanSpace ℝ (Fin d) | ∀ i : ↥S', y i ∈ s i.1} =
              Set.univ.pi (fun i : ↥S' ↦ s i.1) := by ext y; simp
          rw [hset]
          exact .univ_pi fun i ↦ hs i.1 (Finset.mem_insert_of_mem i.2))
      have hB_eq : (ψS' ∘ fun z (p : ↥{p : Fin ℓ × Fin k | p.1 ∈ S'}) ↦ z (blockIndex p.1.1 p.1.2))
          ⁻¹' {y : ∀ i : ↥S', Fin k → EuclideanSpace ℝ (Fin d) | ∀ i : ↥S', y i ∈ s i.1} =
          ⋂ i ∈ S', evalB i ⁻¹' s i := by
        ext z; simp [ψS', evalB]
      rw [hB_eq] at h_eq
      rw [ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi))] at h_eq
      exact h_eq
  let avgFn (w : Fin k → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
    ∑ j : Fin k, (Real.sqrt (k : ℝ))⁻¹ • w j
  have havg_meas : Measurable avgFn :=
    Finset.measurable_sum Finset.univ fun j _ ↦
      (measurable_pi_apply j).const_smul (Real.sqrt (k : ℝ))⁻¹
  have hresc_eq : rescaleBlockNoise (d := d) k ℓ = fun z i ↦ (avgFn ∘ evalB i) z := by
    ext z i a
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) := Real.mul_self_sqrt (by positivity)
    have hs_ne : Real.sqrt (k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)).ne'
    have hsc : Real.sqrt (k : ℝ) * (k : ℝ)⁻¹ = (Real.sqrt (k : ℝ))⁻¹ := by
      field_simp [hk_ne, hs_ne]; linarith
    simp only [rescaleBlockNoise, blockNoiseAvg_def, avgFn, evalB, Function.comp_apply,
      Finset.smul_sum, smul_smul, hsc]
  have hind_resc : iIndepFun (fun i ↦ avgFn ∘ evalB i) μ :=
    hind_blocks.comp (fun _ ↦ avgFn) (fun _ ↦ havg_meas)
  rw [hresc_eq, hind_resc.map_fun_eq_pi_map (fun i ↦ (havg_meas.comp (heval_meas i)).aemeasurable),
    stdGaussianNoiseMeasure_def]
  congr 1; funext i
  have heval_law : μ.map (evalB i) = Measure.pi fun _ : Fin k ↦
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
    have hind_i : iIndepFun (fun j : Fin k ↦ fun z ↦ z (blockIndex i j)) μ :=
      hpi.precomp (blockIndex_strictMono_right i).injective
    rw [show evalB i = (fun z j ↦ z (blockIndex i j)) from rfl,
      hind_i.map_fun_eq_pi_map (fun j ↦ (measurable_pi_apply (blockIndex i j)).aemeasurable)]
    congr 1; funext j
    exact (measurePreserving_eval
      (fun _ : Fin (k * ℓ) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) (blockIndex i j)).map_eq
  rw [← Measure.map_map havg_meas (heval_meas i), heval_law]
  have hc_sum : ∑ _ : Fin k, ((Real.sqrt (k : ℝ))⁻¹) ^ 2 = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg k), mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hk.ne')]
  exact (hasLaw_weightedSum_stdGaussian (d := d) hc_sum).map_eq

/-- Projection `(i ↦ ⟪u, w i⟫)` along a unit vector `u` (`‖u‖ = 1`) has law
`stdGaussian (EuclideanSpace ℝ (Fin ℓ))` under `stdGaussianNoiseMeasure ℓ d`. -/
lemma hasLaw_inner_unit_stdGaussian {d ℓ : ℕ} {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) :
    HasLaw (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
        WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))
      (stdGaussian (EuclideanSpace ℝ (Fin ℓ)))
      (stdGaussianNoiseMeasure ℓ d) := by
  have h1_meas : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ⟪u, x⟫) :=
    (continuous_const.inner continuous_id).measurable
  have h1_law : (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ ⟪u, x⟫) =
      gaussianReal 0 1 := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply_real, integral_map h1_meas.aemeasurable (by fun_prop), charFun_gaussianReal]
    have hinner : ∀ x : EuclideanSpace ℝ (Fin d),
        Complex.exp ((t : ℂ) * (⟪u, x⟫ : ℂ) * Complex.I) =
          Complex.exp (((⟪x, t • u⟫ : ℝ) : ℂ) * Complex.I) := fun x ↦ by
      rw [real_inner_smul_right, real_inner_comm]
      push_cast; ring_nf
    simp_rw [hinner, ← charFun_apply, charFun_stdGaussian]
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, ← Complex.ofReal_pow, sq_abs]
    simp; congr 1; ring
  have hpi_meas : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      fun i : Fin ℓ ↦ ⟪u, w i⟫) :=
    Measurable.of_eval fun i ↦ h1_meas.comp (measurable_pi_apply i)
  have hcomp_meas : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i : Fin ℓ ↦ ⟪u, w i⟫)) :=
    (PiLp.continuous_toLp 2 _).measurable.comp hpi_meas
  refine ⟨hcomp_meas.aemeasurable, ?_⟩
  rw [show (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      WithLp.toLp 2 (fun i : Fin ℓ ↦ ⟪u, w i⟫)) =
      (WithLp.toLp 2) ∘ (fun w i ↦ ⟪u, w i⟫) from rfl,
    ← Measure.map_map (PiLp.continuous_toLp 2 _).measurable hpi_meas,
    stdGaussianNoiseMeasure_def, Measure.pi_map_pi (fun _ ↦ h1_meas.aemeasurable)]
  simp_rw [h1_law]
  exact map_pi_eq_stdGaussian

/-- Expected squared Euclidean norm `∫ x, ‖x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ (Fin d))) = d`. -/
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
    ((measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) a).integrable_comp_of_integrable
      hid_sq)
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

/-- Single-sphere `η`-net discretization of the operator norm of a real symmetric matrix: if `N`
covers `S^{d-1}` at radius `η < 1 / 2` with `N ⊆ S^{d-1}`, then
`‖M‖ ≤ (1 - 2 * η)⁻¹ * B` whenever `|⟪u, M.toEuclideanLin u⟫| ≤ B` for all `u ∈ N`. -/
lemma isHermitian_l2_opNorm_le_of_isCover_sphere {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsHermitian) {η : ℝ≥0} (hη : η < (1 / 2 : ℝ≥0))
    {N : Set (EuclideanSpace ℝ (Fin d))} (hNs : N ⊆ Metric.sphere 0 1)
    (hcov : Metric.IsCover η (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) N)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u ∈ N, |⟪u, (M.toEuclideanLin u)⟫| ≤ B) :
    ‖M‖ ≤ (1 - 2 * (η : ℝ))⁻¹ * B := by
  have hη_real : (η : ℝ) < 1 / 2 := by exact_mod_cast hη
  have hden : 0 < 1 - 2 * (η : ℝ) := by linarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hM0 : M = 0 := Subsingleton.elim _ _
    rw [hM0, norm_zero]
    exact mul_nonneg (inv_nonneg.mpr hden.le) hB0
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j : Fin d ↦ |hM.eigenvalues j|)
    have hop_eq : ‖M‖ = |hM.eigenvalues j₀| := by
      rw [hM.l2_opNorm_eq_norm_eigenvalues]
      refine le_antisymm ?_ ?_
      · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_
        rw [Real.norm_eq_abs, ← hj₀]
        exact Finset.le_sup' (fun k : Fin d ↦ |hM.eigenvalues k|) (Finset.mem_univ j)
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm hM.eigenvalues j₀
    let x : EuclideanSpace ℝ (Fin d) := hM.eigenvectorBasis j₀
    have hx_norm : ‖x‖ = 1 := hM.eigenvectorBasis.orthonormal.1 j₀
    have hx_quad : |⟪x, M.toEuclideanLin x⟫| = ‖M‖ := by
      have heig := hM.toEuclideanLin_eigenvectorBasis j₀
      simp only [RCLike.ofReal_real_eq_id, id_eq] at heig
      rw [show x = hM.eigenvectorBasis j₀ from rfl, heig, real_inner_smul_right,
        real_inner_self_eq_norm_sq, hx_norm, one_pow, mul_one, hop_eq]
    obtain ⟨u, huN, hxu⟩ := hcov.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hx_norm)
    have hu_norm : ‖u‖ ≤ 1 := (mem_sphere_zero_iff_norm.mp (hNs huN)).le
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      LinearMap.toContinuousLinearMap M.toEuclideanLin
    have hT_norm : ‖T‖ = ‖M‖ := by rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply]
    have herr := T.abs_real_inner_sub_le hx_norm.le hu_norm hxu hxu
    change |⟪x, M.toEuclideanLin x⟫ - ⟪u, M.toEuclideanLin u⟫| ≤ 2 * (η : ℝ) * ‖T‖ at herr
    rw [hT_norm] at herr
    have htri := abs_sub_abs_le_abs_sub ⟪x, M.toEuclideanLin x⟫ ⟪u, M.toEuclideanLin u⟫
    rw [hx_quad] at htri
    have hbu := hB u huN
    have hsolve : (1 - 2 * (η : ℝ)) * ‖M‖ ≤ B := by linarith
    calc
      ‖M‖ = (1 - 2 * (η : ℝ))⁻¹ * ((1 - 2 * (η : ℝ)) * ‖M‖) := by field_simp [hden.ne']
      _ ≤ (1 - 2 * (η : ℝ))⁻¹ * B := mul_le_mul_of_nonneg_left hsolve (inv_nonneg.mpr hden.le)

/-- Expectation bound on the block-gain second moment empirical average with exact constant `2`. -/
theorem integral_abs_empGain_sub_le {k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∫ s, |((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ|
        ∂(markovSignMeasure (k * ℓ) δ) ≤
      2 * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ)) := by
  let μ := markovSignMeasure (k * ℓ) δ
  let X (i : Fin ℓ) (s : Fin (k * ℓ + 1) → Bool) : ℝ :=
    (blockSignGain k ℓ s i) ^ 2 - gainSecondMoment k δ
  let Y (s : Fin (k * ℓ + 1) → Bool) : ℝ := ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, X i s
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hY_eq : ∀ s, ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 -
      gainSecondMoment k δ = Y s := fun s ↦ by
    simp only [Y, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hℓ_ne]
  simp_rw [hY_eq]
  have hmean (i : Fin ℓ) : ∫ s, X i s ∂μ = 0 := by
    simp only [X, μ]
    rw [integral_sub Integrable.of_finite Integrable.of_finite,
      ← gainSecondMoment_eq_blockSignGain hδ0 hδ1 hℓ i]
    simp
  have hind : iIndepFun X μ :=
    (iIndepFun_blockSignGain_sq δ).comp (fun _ x ↦ x - gainSecondMoment k δ) (fun _ ↦ by fun_prop)
  have hvar_each (i : Fin ℓ) : variance (X i) μ ≤ 4 * δ * k := by
    have hv_eq : variance (X i) μ =
        variance (fun s ↦ (blockSignGain k ℓ s i) ^ 2) μ := by
      simp only [X]
      exact variance_sub_const (.of_discrete) (gainSecondMoment k δ)
    rw [hv_eq]
    exact (variance_blockSignGain_sq_le δ i).trans
      (integral_one_sub_blockSignGain_sq_le hk hδ0 hδ1 hℓ i)
  have hY_mean : ∫ s, Y s ∂μ = 0 := by
    simp only [Y, integral_const_mul, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite),
      hmean, Finset.sum_const_zero, mul_zero]
  have hY_sq : ∫ s, Y s ^ 2 ∂μ ≤ 4 * δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ) := by
    have hvar_Y : variance Y μ = ∫ s, Y s ^ 2 ∂μ := by
      rw [variance_eq_sub (MemLp.of_discrete (μ := μ)), hY_mean, zero_pow two_ne_zero, sub_zero]
      rfl
    rw [← hvar_Y]
    simp only [Y]
    rw [variance_const_mul,
      show (fun s ↦ ∑ i : Fin ℓ, X i s) = ∑ i ∈ Finset.univ, X i from by ext s; simp,
      IndepFun.variance_sum (fun i _ ↦ MemLp.of_discrete)
        (fun i _ j _ hij ↦ hind.indepFun hij)]
    calc
      ((ℓ : ℝ)⁻¹) ^ 2 * ∑ i : Fin ℓ, variance (X i) μ
        ≤ ((ℓ : ℝ)⁻¹) ^ 2 * ∑ _ : Fin ℓ, (4 * δ * k) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hvar_each i) (sq_nonneg _)
      _ = 4 * δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hℓ_ne, hk_ne]
  have hcs : (∫ s, |Y s| ∂μ) ^ 2 ≤ ∫ s, Y s ^ 2 ∂μ := by
    have hv : 0 ≤ variance (fun s ↦ |Y s|) μ := variance_nonneg _ _
    rw [variance_eq_sub (MemLp.of_discrete (μ := μ))] at hv
    simp only [Pi.pow_apply, sq_abs] at hv
    linarith
  have hrhs_sq : (2 * Real.sqrt (δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ))) ^ 2 =
      4 * δ * (k : ℝ) ^ 2 / ((k : ℝ) * ℓ) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).mp
    (hcs.trans (hY_sq.trans_eq hrhs_sq.symm))

/-- Conditional second moment of the block cross-term for any fixed sign sequence `s`. -/
private lemma integral_norm_empCross_sq_le_of_fixed_signs {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (s : Fin (k * ℓ + 1) → Bool) :
    ∫ z, ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ s i) • blockNoiseAvg k ℓ z i‖ ^ 2
        ∂(stdGaussianNoiseMeasure (k * ℓ) d) ≤
      (d : ℝ) / ((k : ℝ) * ℓ) := by
  have hmp := measurePreserving_rescaleBlockNoise (d := d) (ℓ := ℓ) hk
  let a : Fin ℓ → ℝ := fun i ↦ ((ℓ : ℝ)⁻¹ * (Real.sqrt (k : ℝ))⁻¹) * blockSignGain k ℓ s i
  have hpt : ∀ z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d),
      ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ s i) • blockNoiseAvg k ℓ z i =
        ∑ i : Fin ℓ, a i • rescaleBlockNoise k ℓ z i := fun z ↦ by
    simp only [blockNoiseAvg_eq_inv_sqrt_smul hk z, Finset.smul_sum, smul_smul, a]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; ring
  simp_rw [hpt]
  let f : (Fin ℓ → EuclideanSpace ℝ (Fin d)) → ℝ := fun w ↦ ‖∑ i : Fin ℓ, a i • w i‖ ^ 2
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  change ∫ z, f (rescaleBlockNoise k ℓ z) ∂(stdGaussianNoiseMeasure (k * ℓ) d) ≤ _
  rw [← integral_map hmp.measurable.aemeasurable hf_cont.aestronglyMeasurable, hmp.map_eq]
  set σSq : ℝ := ∑ i : Fin ℓ, a i ^ 2
  have hσSq_nonneg : 0 ≤ σSq := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hσSq_le : σSq ≤ 1 / ((k : ℝ) * ℓ) := by
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
    calc
      σSq = ((ℓ : ℝ)⁻¹ ^ 2 * ((Real.sqrt (k : ℝ))⁻¹) ^ 2) *
          ∑ i : Fin ℓ, (blockSignGain k ℓ s i) ^ 2 := by
        simp only [σSq, a, mul_pow, ← Finset.mul_sum]
      _ ≤ ((ℓ : ℝ)⁻¹ ^ 2 * (k : ℝ)⁻¹) * ∑ _ : Fin ℓ, (1 : ℝ) := by
        rw [inv_pow (Real.sqrt (k : ℝ)) 2, Real.sq_sqrt hk_pos.le]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ blockSignGain_sq_le_one s i) (by positivity)
      _ = 1 / ((k : ℝ) * ℓ) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk_pos.ne', hℓ_pos.ne']
  rcases hσSq_nonneg.eq_or_lt with h0 | hpos
  · have ha0 : ∀ i : Fin ℓ, a i = 0 := fun i ↦ by
      have hle : a i ^ 2 ≤ σSq :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j)) (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp (le_antisymm (hle.trans_eq h0.symm) (sq_nonneg _))
    have hf0 : f = fun _ ↦ 0 := by ext w; simp [f, ha0]
    rw [hf0, integral_zero]; positivity
  · set σ : ℝ := Real.sqrt σSq
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hpos
    let c : Fin ℓ → ℝ := fun i ↦ σ⁻¹ * a i
    have hc_sum : ∑ i : Fin ℓ, c i ^ 2 = 1 := by
      have hsq : σ ^ 2 = σSq := Real.sq_sqrt hpos.le
      simp only [c, mul_pow, ← Finset.mul_sum]
      rw [show ∑ i : Fin ℓ, a i ^ 2 = σSq from rfl, inv_pow, hsq, inv_mul_cancel₀ hpos.ne']
    have hlaw := hasLaw_weightedSum_stdGaussian (d := d) hc_sum
    have hf_eq : ∀ w : Fin ℓ → EuclideanSpace ℝ (Fin d),
        f w = σSq * ‖∑ i : Fin ℓ, c i • w i‖ ^ 2 := fun w ↦ by
      have hw : ∑ i : Fin ℓ, a i • w i = σ • ∑ i : Fin ℓ, c i • w i := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [c, smul_smul, mul_inv_cancel_left₀ hσ_pos.ne']
      simp only [f, hw, norm_smul, Real.norm_of_nonneg hσ_pos.le, mul_pow, σ,
        Real.sq_sqrt hpos.le]
    simp_rw [hf_eq, integral_const_mul]
    rw [stdGaussianNoiseMeasure_def]
    have hmap_law := integral_map hlaw.aemeasurable
      (f := fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) (by fun_prop)
    rw [hlaw.map_eq] at hmap_law
    change σSq * ∫ w : Fin ℓ → EuclideanSpace ℝ (Fin d), ‖∑ i, c i • w i‖ ^ 2
        ∂(Measure.pi fun _ : Fin ℓ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) ≤ _
    rw [← hmap_law, integral_norm_sq_stdGaussian]
    calc
      σSq * (d : ℝ) ≤ (1 / ((k : ℝ) * ℓ)) * (d : ℝ) :=
        mul_le_mul_of_nonneg_right hσSq_le (Nat.cast_nonneg d)
      _ = (d : ℝ) / ((k : ℝ) * ℓ) := by ring

/-- Expectation bound on the block gain-noise cross-term with exact constant `1`. -/
theorem integral_norm_empCross_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (δ : ℝ) :
    ∫ sz, ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖
        ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) ≤
      Real.sqrt ((d : ℝ) / ((k : ℝ) * ℓ)) := by
  let P := gaussianMarkovJointMeasure (k * ℓ) d δ
  let U : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun sz ↦ ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, (blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖
  have hU_meas : Measurable U := by
    refine measurable_norm.comp
      ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul ((ℓ : ℝ)⁻¹))
    exact ((measurable_blockSignGain k ℓ i).comp measurable_fst).smul
      ((measurable_blockNoiseAvg i).comp measurable_snd)
  have hdom_memLp : MemLp (fun sz : (Fin (k * ℓ + 1) → Bool) ×
      (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
      (ℓ : ℝ)⁻¹ * (k : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), ‖sz.2 m‖) 2 P := by
    have hcoord_memLp (m : Fin (k * ℓ)) : MemLp (fun sz : (Fin (k * ℓ + 1) → Bool) ×
        (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦ ‖sz.2 m‖) 2 P := by
      have hm_meas : Measurable (fun sz : (Fin (k * ℓ + 1) → Bool) ×
          (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦ sz.2 m) :=
        (measurable_pi_apply m).comp measurable_snd
      have hm_map : P.map (fun sz ↦ sz.2 m) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [show (fun sz : (Fin (k * ℓ + 1) → Bool) × (Fin (k * ℓ) → EuclideanSpace ℝ (Fin d)) ↦
            sz.2 m) = (Function.eval m) ∘ Prod.snd from rfl,
          ← Measure.map_map (measurable_pi_apply m) measurable_snd]
        simp only [P, gaussianMarkovJointMeasure_def, Measure.map_snd_prod, measure_univ, one_smul,
          stdGaussianNoiseMeasure_def]
        exact (measurePreserving_eval
          (fun _ : Fin (k * ℓ) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) m).map_eq
      have hnorm_lp : MemLp (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) 2
          (P.map (fun sz ↦ sz.2 m)) := by
        rw [hm_map]
        exact (ProbabilityTheory.IsGaussian.memLp_two_id
          (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).norm
      exact (memLp_map_measure_iff continuous_norm.aestronglyMeasurable hm_meas.aemeasurable).mp
        hnorm_lp
    exact (memLp_finsetSum Finset.univ fun m _ ↦ hcoord_memLp m).const_mul _
  have hU_bound : ∀ sz, |U sz| ≤ (ℓ : ℝ)⁻¹ * (k : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), ‖sz.2 m‖ :=
    fun sz ↦ by
      rw [abs_of_nonneg (norm_nonneg _)]
      calc
        U sz ≤ (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ,
            ‖(blockSignGain k ℓ sz.1 i) • blockNoiseAvg k ℓ sz.2 i‖ := by
          dsimp only [U]
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ ≤ (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, ‖blockNoiseAvg k ℓ sz.2 i‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [norm_smul, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (norm_nonneg _) (abs_blockSignGain_le_one sz.1 i)
        _ ≤ (ℓ : ℝ)⁻¹ * ∑ i : Fin ℓ, (k : ℝ)⁻¹ * ∑ j : Fin k, ‖sz.2 (blockIndex i j)‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
          rw [blockNoiseAvg_def, norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
        _ = (ℓ : ℝ)⁻¹ * (k : ℝ)⁻¹ * ∑ m : Fin (k * ℓ), ‖sz.2 m‖ := by
          rw [← Finset.mul_sum, ← mul_assoc, ← Fintype.sum_prod_type',
            ← Equiv.sum_comp (blockIndexEquiv k ℓ)]
          rfl
  have hU_memLp : MemLp U 2 P :=
    MemLp.mono' hdom_memLp hU_meas.aestronglyMeasurable
      (ae_of_all _ fun sz ↦ by rw [Real.norm_eq_abs]; exact hU_bound sz)
  have hU_sq : ∫ sz, U sz ^ 2 ∂P ≤ (d : ℝ) / ((k : ℝ) * ℓ) := by
    change ∫ sz, U sz ^ 2 ∂(gaussianMarkovJointMeasure (k * ℓ) d δ) ≤ _
    rw [gaussianMarkovJointMeasure_def, integral_prod _ hU_memLp.integrable_sq]
    calc
      ∫ s, (∫ z, U (s, z) ^ 2 ∂(stdGaussianNoiseMeasure (k * ℓ) d))
          ∂(markovSignMeasure (k * ℓ) δ)
        ≤ ∫ _, ((d : ℝ) / ((k : ℝ) * ℓ)) ∂(markovSignMeasure (k * ℓ) δ) :=
          integral_mono_of_nonneg
            (ae_of_all _ fun s ↦ integral_nonneg fun z ↦ sq_nonneg _)
            Integrable.of_finite
            (ae_of_all _ fun s ↦ integral_norm_empCross_sq_le_of_fixed_signs hk hℓ s)
      _ = (d : ℝ) / ((k : ℝ) * ℓ) := by simp
  have hcs : (∫ sz, U sz ∂P) ^ 2 ≤ ∫ sz, U sz ^ 2 ∂P := by
    have hv : 0 ≤ variance U P := variance_nonneg U P
    rw [variance_eq_sub hU_memLp] at hv
    simp only [Pi.pow_apply] at hv
    linarith
  exact (sq_le_sq₀ (integral_nonneg fun _ ↦ norm_nonneg _) (Real.sqrt_nonneg _)).mp
    (hcs.trans (hU_sq.trans_eq (Real.sq_sqrt (by positivity)).symm))

/-- Pointwise quadratic-threshold representation
`max y 0 = ∫ u in Ioi 0, indicator {a * u + b * u ^ 2 < y} (a + 2 * b * u)` for `a > 0`, `b ≥ 0`. -/
private lemma max_zero_eq_lintegral_quad_indicator {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (y : ℝ) :
    ENNReal.ofReal (max y 0) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        Set.indicator {u : ℝ | a * u + b * u ^ 2 < y}
          (fun u ↦ ENNReal.ofReal (a + 2 * b * u)) u := by
  rcases le_or_gt y 0 with hy | hy
  · rw [max_eq_right hy, ENNReal.ofReal_zero]
    have hemp : ∀ u ∈ Set.Ioi (0 : ℝ),
        Set.indicator {u : ℝ | a * u + b * u ^ 2 < y}
          (fun u ↦ ENNReal.ofReal (a + 2 * b * u)) u = 0 := fun u hu ↦ by
      rw [Set.indicator_apply_eq_zero]
      intro hlt
      rw [Set.mem_ofPred_eq] at hlt
      have hu0 : 0 < u := hu
      nlinarith [sq_nonneg u]
    symm
    exact (setLIntegral_eq_zero_iff measurableSet_Ioi
      ((measurable_const.add (measurable_const.mul measurable_id)).ennreal_ofReal.indicator
        (measurableSet_lt ((measurable_const.mul measurable_id).add
          (measurable_const.mul (measurable_id.pow_const 2))) measurable_const))).mpr
      (ae_of_all _ hemp)
  · rw [max_eq_left hy.le]
    let u₀ : ℝ := if b = 0 then y / a else (-a + Real.sqrt (a ^ 2 + 4 * b * y)) / (2 * b)
    have hu₀_pos : 0 < u₀ := by
      dsimp only [u₀]; split_ifs with hb0
      · exact div_pos hy ha
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        have hlt : a < Real.sqrt (a ^ 2 + 4 * b * y) := by
          conv_lhs => rw [← Real.sqrt_sq ha.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg a) (by linarith [mul_pos hb_pos hy])
        exact div_pos (by linarith) (by positivity)
    have hu₀_eq : a * u₀ + b * u₀ ^ 2 = y := by
      dsimp only [u₀]; split_ifs with hb0
      · subst hb0; simp [mul_div_cancel₀ _ ha.ne']
      · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
        set S := Real.sqrt (a ^ 2 + 4 * b * y)
        have hS_sq : S ^ 2 = a ^ 2 + 4 * b * y := Real.sq_sqrt (by positivity)
        field_simp [hb_pos.ne']
        nlinarith [hS_sq]
    have hset : ∀ u ∈ Set.Ioi (0 : ℝ),
        (a * u + b * u ^ 2 < y) ↔ u ∈ Set.Ioo 0 u₀ := fun u hu ↦ by
      have hu_pos : 0 < u := hu
      rw [← hu₀_eq, Set.mem_Ioo]
      constructor
      · intro hlt
        refine ⟨hu_pos, ?_⟩
        by_contra hge
        push Not at hge
        nlinarith [mul_nonneg hb (add_nonneg hu_pos.le hu₀_pos.le)]
      · rintro ⟨_, hlt⟩
        have hpos_factor : 0 < a + b * (u + u₀) := by positivity
        nlinarith [mul_pos (sub_pos.mpr hlt) hpos_factor]
    have hind_congr : Set.EqOn
        (Set.indicator {u : ℝ | a * u + b * u ^ 2 < y} (fun u ↦ ENNReal.ofReal (a + 2 * b * u)))
        (Set.indicator (Set.Ioo 0 u₀) (fun u ↦ ENNReal.ofReal (a + 2 * b * u)))
        (Set.Ioi 0) := fun u hu ↦ by
      by_cases h : u ∈ Set.Ioo 0 u₀
      · have h' : u ∈ {u : ℝ | a * u + b * u ^ 2 < y} := (hset u hu).mpr h
        rw [Set.indicator_of_mem h', Set.indicator_of_mem h]
      · have h' : u ∉ {u : ℝ | a * u + b * u ^ 2 < y} := fun hm ↦ h ((hset u hu).mp hm)
        rw [Set.indicator_of_notMem h', Set.indicator_of_notMem h]
    rw [setLIntegral_congr_fun measurableSet_Ioi hind_congr,
      lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_self_of_subset_left Set.Ioo_subset_Ioi_self]
    have hint_on : IntegrableOn (fun u : ℝ ↦ a + 2 * b * u) (Set.Ioo 0 u₀) :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    have hnn_oo : ∀ᵐ u ∂(volume.restrict (Set.Ioo 0 u₀)), 0 ≤ a + 2 * b * u :=
      ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
        have : 0 < u := hu.1; positivity
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on hnn_oo]
    congr 1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu₀_pos.le]
    have hderiv : ∀ u ∈ Set.uIcc 0 u₀,
        HasDerivAt (fun x : ℝ ↦ a * x + b * x ^ 2) (a + 2 * b * u) u := fun u _ ↦ by
      have hd := ((hasDerivAt_id u).const_mul a).add ((hasDerivAt_pow 2 u).const_mul b)
      exact hd.congr_deriv (by ring)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 u₀)
    rw [hftc]
    linarith [hu₀_eq]

/-- Real half-line moment `∫ u in Ioi 0, u * exp (-(1 / 2) * u ^ 2) = 1`. -/
private lemma integral_mul_exp_neg_half_sq_Ioi :
    ∫ u in Set.Ioi (0 : ℝ), u * Real.exp (-(1 / 2 : ℝ) * u ^ 2) = 1 := by
  have hc := integral_mul_cexp_neg_mul_sq (b := (1 / 2 : ℂ)) (by norm_num)
  have h2b : (2 * (1 / 2 : ℂ))⁻¹ = (1 : ℂ) := by norm_num
  rw [h2b] at hc
  rw [← RCLike.ofReal_inj (K := ℂ), ← integral_ofReal]
  convert hc using 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_exp]
  congr 2
  push_cast; ring

/-- Gaussian tail integration lemma: if `P.real {ω | α + a * u + b * u ^ 2 < X ω} ≤ exp (-u^2 / 2)`
for all `u > 0` (`a > 0`, `b ≥ 0`), then
`∫ ω, max (X ω - α) 0 ∂P ≤ √(π / 2) * a + 2 * b`. -/
private lemma integral_posPart_sub_le_of_quad_gaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : Measurable X)
    {α a b : ℝ} (hInt : Integrable (fun ω ↦ max (X ω - α) 0) P)
    (ha : 0 < a) (hb : 0 ≤ b)
    (htail : ∀ u : ℝ, 0 < u →
      P.real {ω | α + a * u + b * u ^ 2 < X ω} ≤ Real.exp (-(1 / 2 : ℝ) * u ^ 2)) :
    ∫ ω, max (X ω - α) 0 ∂P ≤ Real.sqrt (Real.pi / 2) * a + 2 * b := by
  have hnn : 0 ≤ᵐ[P] fun ω ↦ max (X ω - α) 0 := ae_of_all _ fun _ ↦ le_max_right _ _
  have h_eq := ofReal_integral_eq_lintegral_ofReal hInt hnn
  have hpt : ∀ ω, ENNReal.ofReal (max (X ω - α) 0) =
      ∫⁻ u in Set.Ioi (0 : ℝ),
        Set.indicator {u : ℝ | α + a * u + b * u ^ 2 < X ω}
          (fun u ↦ ENNReal.ofReal (a + 2 * b * u)) u := fun ω ↦ by
    rw [max_zero_eq_lintegral_quad_indicator ha hb (X ω - α)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    have hset : {u : ℝ | a * u + b * u ^ 2 < X ω - α} =
        {u : ℝ | α + a * u + b * u ^ 2 < X ω} := by
      ext v; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [hset]
  let F : Ω → ℝ → ℝ≥0∞ := fun ω u ↦
    Set.indicator {v : ℝ | α + a * v + b * v ^ 2 < X ω}
      (fun v ↦ ENNReal.ofReal (a + 2 * b * v)) u
  have hF_meas : Measurable (Function.uncurry F) := by
    have hcond : MeasurableSet {p : Ω × ℝ | α + a * p.2 + b * p.2 ^ 2 < X p.1} :=
      measurableSet_lt
        ((measurable_const.add (measurable_const.mul measurable_snd)).add
          (measurable_const.mul (measurable_snd.pow_const 2)))
        (hX.comp measurable_fst)
    have hval : Measurable (fun p : Ω × ℝ ↦ ENNReal.ofReal (a + 2 * b * p.2)) :=
      (measurable_const.add (measurable_const.mul measurable_snd)).ennreal_ofReal
    have hF_eq : Function.uncurry F =
        Set.indicator {p : Ω × ℝ | α + a * p.2 + b * p.2 ^ 2 < X p.1}
          (fun p ↦ ENNReal.ofReal (a + 2 * b * p.2)) := by
      ext ⟨ω, u⟩
      by_cases h : α + a * u + b * u ^ 2 < X ω <;> simp [F, h]
    rw [hF_eq]
    exact hval.indicator hcond
  have hswap : (∫⁻ ω, (∫⁻ u in Set.Ioi (0 : ℝ), F ω u) ∂P) =
      ∫⁻ u in Set.Ioi (0 : ℝ), (∫⁻ ω, F ω u ∂P) :=
    lintegral_lintegral_swap hF_meas.aemeasurable
  have dinner : ∀ u ∈ Set.Ioi (0 : ℝ),
      ∫⁻ ω, F ω u ∂P ≤
        ENNReal.ofReal ((a + 2 * b * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) := fun u hu ↦ by
    have hu_pos : 0 < u := hu
    have hF_ω : (fun ω ↦ F ω u) =
        Set.indicator {ω | α + a * u + b * u ^ 2 < X ω}
          (fun _ ↦ ENNReal.ofReal (a + 2 * b * u)) := by
      ext ω
      by_cases h : α + a * u + b * u ^ 2 < X ω <;> simp [F, h]
    rw [hF_ω, lintegral_indicator (measurableSet_lt measurable_const hX), setLIntegral_const]
    have hprob : P {ω | α + a * u + b * u ^ 2 < X ω} =
        ENNReal.ofReal (P.real {ω | α + a * u + b * u ^ 2 < X ω}) :=
      (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
    rw [hprob, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (htail u hu_pos) (by positivity))
  have hg_int : IntegrableOn
      (fun u : ℝ ↦ (a + 2 * b * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) (Set.Ioi 0) := by
    have h1 := ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Set.Ioi 0)).const_mul a
    have h2 := ((integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Set.Ioi 0)).const_mul (2 * b)
    exact IntegrableOn.congr_fun (h1.add h2) (fun u _ ↦ by simp only [Pi.add_apply]; ring)
      measurableSet_Ioi
  have hg_eval : ∫ u in Set.Ioi (0 : ℝ),
      (a + 2 * b * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
      Real.sqrt (Real.pi / 2) * a + 2 * b := by
    have h1 := (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Set.Ioi 0)
    have h2 := (integrable_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).integrableOn
      (s := Set.Ioi 0)
    have hsplit : ∫ u in Set.Ioi (0 : ℝ),
        (a + 2 * b * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2) =
        ∫ u in Set.Ioi (0 : ℝ),
          (a * Real.exp (-(1 / 2 : ℝ) * u ^ 2) +
            (2 * b) * (u * Real.exp (-(1 / 2 : ℝ) * u ^ 2))) :=
      setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring
    rw [hsplit, integral_add (h1.const_mul a) (h2.const_mul (2 * b)),
      integral_const_mul, integral_const_mul, integral_gaussian_Ioi (1 / 2 : ℝ),
      integral_mul_exp_neg_half_sq_Ioi, mul_one]
    have hpi : a * (Real.sqrt (Real.pi / (1 / 2 : ℝ)) / 2) = Real.sqrt (Real.pi / 2) * a := by
      have hdiv : Real.pi / (1 / 2 : ℝ) = 2 ^ 2 * (Real.pi / 2) := by ring
      rw [hdiv, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    linarith
  have hbound_enn : ENNReal.ofReal (∫ ω, max (X ω - α) 0 ∂P) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / 2) * a + 2 * b) := by
    rw [h_eq]
    simp_rw [hpt]
    rw [hswap]
    have hg_meas : AEMeasurable (fun u : ℝ ↦
        ENNReal.ofReal ((a + 2 * b * u) * Real.exp (-(1 / 2 : ℝ) * u ^ 2)))
        (volume.restrict (Set.Ioi 0)) :=
      (((measurable_const.add (measurable_const.mul measurable_id)).mul
        ((measurable_id.pow_const 2 |>.const_mul (-(1 / 2 : ℝ))).exp)).ennreal_ofReal).aemeasurable
    refine (setLIntegral_mono_ae hg_meas (ae_of_all _ dinner)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        have : 0 < u := hu; positivity), hg_eval]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbound_enn

/-- Quadratic-form identity for `((ℓ : ℝ)⁻¹) • ∑ i, vecMulVec (w i) (w i) - 1` on a unit vector
`u`. -/
lemma inner_isotropicCovErr_eq {d ℓ : ℕ} (w : Fin ℓ → EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    ⟪u, ((((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
        (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u)⟫ =
      ((ℓ : ℝ)⁻¹) *
        ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
            (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫ - 1 := by
  have h1 : ⟪u, (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u⟫ = 1 := by
    have h1u : (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin u = u := by
      ext i
      change ((1 : Matrix (Fin d) (Fin d) ℝ) *ᵥ u.ofLp) i = u.ofLp i
      simp
    rw [h1u, real_inner_self_eq_norm_sq, hu, one_pow]
  have hvec (i : Fin ℓ) :
      ⟪u, (Matrix.vecMulVec (w i).ofLp (w i).ofLp).toEuclideanLin u⟫ = ⟪u, w i⟫ ^ 2 := by
    have hmul : (Matrix.vecMulVec (w i).ofLp (w i).ofLp).toEuclideanLin u =
        (⟪w i, u⟫ : ℝ) • w i := by
      ext a
      change (Matrix.vecMulVec (w i).ofLp (w i).ofLp *ᵥ u.ofLp) a = ⟪w i, u⟫ * (w i).ofLp a
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul, real_inner_smul_right, real_inner_comm (w i) u, sq]
  rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, inner_sub_right,
    real_inner_smul_right, h1]
  congr 1
  rw [map_sum, LinearMap.sum_apply, inner_sum]
  simp_rw [hvec]
  have h1ℓ : (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
      (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ))) =
      WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)) := by
    ext i
    change ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) *ᵥ (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ))) i = ⟪u, w i⟫
    simp
  rw [h1ℓ, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]

/-- Integrability of the isotropic sample covariance error norm under `stdGaussianNoiseMeasure`. -/
private lemma integrable_norm_isotropicCovErr {d ℓ : ℕ} :
    Integrable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
        (1 : Matrix (Fin d) (Fin d) ℝ)‖) (stdGaussianNoiseMeasure ℓ d) := by
  have hm : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
        (1 : Matrix (Fin d) (Fin d) ℝ)‖) := by
    refine measurable_norm.comp
      (((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul ((ℓ : ℝ)⁻¹)).sub
        measurable_const)
    refine measurable_pi_iff.mpr fun a ↦ measurable_pi_iff.mpr fun b ↦ ?_
    have hc (c : Fin d) : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ (w i).ofLp c) :=
      (EuclideanSpace.proj c).continuous.measurable.comp (measurable_pi_apply i)
    exact (hc a).mul (hc b)
  have hdom : Integrable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      ((ℓ : ℝ)⁻¹) * (∑ i : Fin ℓ, ‖w i‖ ^ 2) +
        ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖) (stdGaussianNoiseMeasure ℓ d) := by
    refine ((integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul _).add (integrable_const _)
    have hmeas_i : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ w i) :=
      measurable_pi_apply i
    have hmap_i : (stdGaussianNoiseMeasure ℓ d).map (fun w ↦ w i) =
        stdGaussian (EuclideanSpace ℝ (Fin d)) := by
      rw [stdGaussianNoiseMeasure_def]
      exact (measurePreserving_eval
        (fun _ : Fin ℓ ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) i).map_eq
    have hid : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
        ((stdGaussianNoiseMeasure ℓ d).map (fun w ↦ w i)) := by
      rw [hmap_i]
      exact (ProbabilityTheory.IsGaussian.memLp_two_id
        (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))).integrable_norm_pow two_ne_zero
    exact (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      hmeas_i.aemeasurable).mp hid
  refine Integrable.mono' hdom hm.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc
    ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
        (1 : Matrix (Fin d) (Fin d) ℝ)‖
      ≤ ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp‖ +
          ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ := norm_sub_le _ _
    _ ≤ ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, ‖Matrix.vecMulVec (w i).ofLp (w i).ofLp‖ +
          ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact add_le_add (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) le_rfl
    _ ≤ ((ℓ : ℝ)⁻¹) * ∑ i : Fin ℓ, ‖w i‖ ^ 2 + ‖(1 : Matrix (Fin d) (Fin d) ℝ)‖ := by
        refine add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
          (by positivity)) le_rfl
        rw [Matrix.l2_opNorm_def]
        refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun v ↦ ?_
        have hmul : (Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap)
            (Matrix.vecMulVec (w i).ofLp (w i).ofLp) v = (⟪w i, v⟫ : ℝ) • w i := by
          ext a
          change (Matrix.vecMulVec (w i).ofLp (w i).ofLp *ᵥ v.ofLp) a = ⟪w i, v⟫ * (w i).ofLp a
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
            EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hmul, norm_smul, Real.norm_eq_abs]
        calc
          |⟪w i, v⟫| * ‖w i‖ ≤ (‖w i‖ * ‖v‖) * ‖w i‖ :=
            mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg _)
          _ = ‖w i‖ ^ 2 * ‖v‖ := by ring

lemma prob_biUnion_finset_le {Ω ι : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S : Finset ι) (A : ι → Set Ω) :
    P.real (⋃ u ∈ S, A u) ≤ ∑ u ∈ S, P.real (A u) := by
  simp only [Measure.real]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top P _)]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top P _)
    (measure_biUnion_finset_le S A)

private lemma measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] (S : Finset ι)
    (hS : S.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ u ∈ S, Measurable (f u)) :
    Measurable (fun w ↦ S.sup' hS (fun u ↦ f u w)) := by
  classical
  induction S using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | insert v S' hv ih =>
    rcases S'.eq_empty_or_nonempty with rfl | hS'
    · have heq : (fun w ↦ (insert v ∅ : Finset ι).sup' hS (fun u ↦ f u w)) = f v := by
        ext w; simp
      rw [heq]; exact hf v (Finset.mem_singleton_self v)
    · have heq : (fun w ↦ (insert v S').sup' hS (fun u ↦ f u w)) =
          fun w ↦ max (f v w) (S'.sup' hS' (fun u ↦ f u w)) :=
        funext fun w ↦ Finset.sup'_insert hS' (f := fun u ↦ f u w)
      rw [heq]
      exact (hf v (Finset.mem_insert_self v S')).max
        (ih hS' fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))

private lemma measurable_isotropicCovErr {d ℓ : ℕ} :
    Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
        (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  refine ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).const_smul ((ℓ : ℝ)⁻¹)).sub
    measurable_const
  refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
  have hc (k : Fin d) : Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ (w i).ofLp k) :=
    (EuclideanSpace.proj k).continuous.measurable.comp (measurable_pi_apply i)
  exact (hc r).mul (hc c)

private lemma measurable_quad_isotropicCovErr {d ℓ : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦
      ⟪u, ((((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
        (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u)⟫) := by
  have hlin : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ⟪u, A.toEuclideanLin u⟫) := by
    have heq : (fun A : Matrix (Fin d) (Fin d) ℝ ↦ ⟪u, A.toEuclideanLin u⟫) =
        fun A ↦ ∑ i : Fin d, u.ofLp i * ∑ j : Fin d, A i j * u.ofLp j := by
      ext A
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        EuclideanSpace.inner_eq_star_dotProduct, mul_comm]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun i _ ↦ measurable_const.mul
      (Finset.measurable_sum Finset.univ fun j _ ↦
        ((measurable_pi_apply j).comp (measurable_pi_apply i) :
          Measurable (fun A : Matrix (Fin d) (Fin d) ℝ ↦ A i j)).mul measurable_const)
  exact hlin.comp measurable_isotropicCovErr

/-- Upper and lower quadratic-form tail bounds on any finite subset `N ⊆ S^{d-1}` of cardinality
at most `exp r₀` (`r₀ ≥ 0`). -/
private lemma integral_sup_abs_quad_isotropicCovErr_le {d ℓ : ℕ} (hℓ : 0 < ℓ)
    {N : Finset (EuclideanSpace ℝ (Fin d))} (hN_ne : N.Nonempty)
    (hNs : (N : Set (EuclideanSpace ℝ (Fin d))) ⊆ Metric.sphere 0 1)
    {r₀ : ℝ} (hr₀ : 0 ≤ r₀) (hcard : (N.card : ℝ) ≤ Real.exp r₀) :
    ∫ w, N.sup' hN_ne (fun u ↦
        |⟪u, ((((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp -
          (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin u)⟫|)
        ∂(stdGaussianNoiseMeasure ℓ d) ≤
      2 * Real.sqrt (r₀ / ℓ) + 2 * Real.sqrt Real.pi / Real.sqrt ℓ +
        2 * r₀ / ℓ + 2 / ℓ := by
  let P := stdGaussianNoiseMeasure ℓ d
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let M (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
    ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp - 1
  let Qplus (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) : ℝ :=
    N.sup' hN_ne (fun u ↦ ⟪u, (M w).toEuclideanLin u⟫)
  let Qminus (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) : ℝ :=
    N.sup' hN_ne (fun u ↦ -⟪u, (M w).toEuclideanLin u⟫)
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have h1_psd : (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).PosSemidef := Matrix.PosSemidef.one
  have h1_tr : (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).trace = (ℓ : ℝ) := by simp
  have h1_tr2 : ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) * 1).trace = (ℓ : ℝ) := by simp
  have h1_norm : ‖(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have h1v : (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin v = v := by
      ext i; change ((1 : Matrix (Fin ℓ) (Fin ℓ) ℝ) *ᵥ v.ofLp) i = v.ofLp i; simp
    change ‖(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖; rw [h1v, one_mul]
  set αp : ℝ := 2 * Real.sqrt (r₀ / ℓ) + 2 * r₀ / ℓ
  set αm : ℝ := 2 * Real.sqrt (r₀ / ℓ)
  set a : ℝ := Real.sqrt 2 / Real.sqrt ℓ
  set b : ℝ := 1 / (ℓ : ℝ)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hb_pos : 0 ≤ b := by dsimp [b]; positivity
  have hQp_meas : Measurable Qplus :=
    measurable_finset_sup' N hN_ne fun u _ ↦ measurable_quad_isotropicCovErr u
  have hQm_meas : Measurable Qminus :=
    measurable_finset_sup' N hN_ne fun u _ ↦ measurable_neg.comp (measurable_quad_isotropicCovErr u)
  have hquad_le_norm (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) {u : EuclideanSpace ℝ (Fin d)}
      (hu : u ∈ N) : |⟪u, (M w).toEuclideanLin u⟫| ≤ ‖M w‖ := by
    have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs hu)
    have hmul : ‖(M w).toEuclideanLin u‖ ≤ ‖M w‖ * ‖u‖ := Matrix.l2_opNorm_mulVec (M w) u
    rw [hun, mul_one] at hmul
    exact (abs_real_inner_le_norm _ _).trans (by rw [hun, one_mul]; exact hmul)
  have hQp_int : Integrable (fun w ↦ max (Qplus w - αp) 0) P := by
    refine Integrable.mono' (integrable_norm_isotropicCovErr.add (integrable_const |αp|))
      ((hQp_meas.sub measurable_const).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    change max (Qplus w - αp) 0 ≤ ‖M w‖ + |αp|
    refine max_le_iff.mpr ⟨?_, add_nonneg (norm_nonneg _) (abs_nonneg _)⟩
    have hle : Qplus w ≤ ‖M w‖ :=
      Finset.sup'_le hN_ne _ fun u hu ↦ (le_abs_self _).trans (hquad_le_norm w hu)
    linarith [neg_le_abs αp]
  have hQm_int : Integrable (fun w ↦ max (Qminus w - αm) 0) P := by
    refine Integrable.mono' (integrable_norm_isotropicCovErr.add (integrable_const |αm|))
      ((hQm_meas.sub measurable_const).max measurable_const).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    change max (Qminus w - αm) 0 ≤ ‖M w‖ + |αm|
    refine max_le_iff.mpr ⟨?_, add_nonneg (norm_nonneg _) (abs_nonneg _)⟩
    have hle : Qminus w ≤ ‖M w‖ :=
      Finset.sup'_le hN_ne _ fun u hu ↦ (neg_le_abs _).trans (hquad_le_norm w hu)
    linarith [neg_le_abs αm]
  have hsqrt_ℓ_mul : ∀ t : ℝ, (ℓ : ℝ) * Real.sqrt (t / ℓ) = Real.sqrt ((ℓ : ℝ) * t) := fun t ↦ by
    calc (ℓ : ℝ) * Real.sqrt (t / ℓ) = Real.sqrt ((ℓ : ℝ) ^ 2) * Real.sqrt (t / ℓ) := by
          rw [Real.sqrt_sq hℓ_pos.le]
      _ = Real.sqrt ((ℓ : ℝ) ^ 2 * (t / ℓ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((ℓ : ℝ) * t) := by congr 1; field_simp [hℓ_pos.ne']
  have htail_p : ∀ v : ℝ, 0 < v →
      P.real {w | αp + a * v + b * v ^ 2 < Qplus w} ≤ Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    intro v hv
    set t : ℝ := r₀ + v ^ 2 / 2
    have ht : 0 ≤ t := by positivity
    have hthresh : 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ ≤ αp + a * v + b * v ^ 2 := by
      have hsqrt_le : Real.sqrt (t / ℓ) ≤ Real.sqrt (r₀ / ℓ) + v / Real.sqrt (2 * ℓ) := by
        have h1 : t / (ℓ : ℝ) = r₀ / ℓ + (v / Real.sqrt (2 * ℓ)) ^ 2 := by
          dsimp only [t]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h1, Real.sqrt_le_iff]
        exact ⟨by positivity, by
          nlinarith [Real.sq_sqrt (div_nonneg hr₀ hℓ_pos.le),
            mul_nonneg (Real.sqrt_nonneg (r₀ / ℓ)) (div_nonneg hv.le (Real.sqrt_nonneg (2 * ℓ)))]⟩
      have hav : 2 * (v / Real.sqrt (2 * ℓ)) = a * v := by
        dsimp only [a]; rw [Real.sqrt_mul zero_le_two]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        have hsℓ : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
        field_simp [hs2, hsℓ]; nlinarith [Real.sq_sqrt zero_le_two]
      have hlin_t : 2 * t / (ℓ : ℝ) = 2 * r₀ / ℓ + b * v ^ 2 := by dsimp only [t, b]; ring
      linarith
    have hsub : {w | αp + a * v + b * v ^ 2 < Qplus w} ⊆
        ⋃ u ∈ N, {w | 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ < ⟪u, (M w).toEuclideanLin u⟫} := by
      intro w hw; rw [Set.mem_ofPred_eq] at hw
      obtain ⟨u, huN, hu_gt⟩ := (Finset.lt_sup'_iff hN_ne).mp hw
      exact Set.mem_biUnion huN (hthresh.trans_lt hu_gt)
    have hsingle : ∀ u ∈ N,
        P.real {w | 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ < ⟪u, (M w).toEuclideanLin u⟫} ≤
          Real.exp (-t) := fun u huN ↦ by
      have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
      have hhkz := (hasLaw_inner_unit_stdGaussian (ℓ := ℓ)
        hun).measureReal_inner_toEuclideanLin_gt_stdGaussian_le h1_psd ht
      rw [h1_tr, h1_tr2] at hhkz
      refine (measureReal_mono fun w hw ↦ ?_).trans hhkz
      rw [Set.mem_ofPred_eq, inner_isotropicCovErr_eq w hun] at hw; rw [Set.mem_ofPred_eq]
      have h1 : 1 + 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ <
          ((ℓ : ℝ)⁻¹) * ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
            (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
              (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫ := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hℓ_pos
      rw [← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul] at h2
      have hnorm_le : 2 * ‖(1 : Matrix (Fin ℓ) (Fin ℓ) ℝ)‖ * t ≤ 2 * t := by nlinarith
      have hident : (ℓ : ℝ) * (1 + 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ) =
          (ℓ : ℝ) + 2 * Real.sqrt ((ℓ : ℝ) * t) + 2 * t := by
        calc (ℓ : ℝ) * (1 + 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ)
            = (ℓ : ℝ) + 2 * ((ℓ : ℝ) * Real.sqrt (t / ℓ)) + (ℓ : ℝ) * (2 * t / ℓ) := by ring
          _ = (ℓ : ℝ) + 2 * Real.sqrt ((ℓ : ℝ) * t) + 2 * t := by
              rw [hsqrt_ℓ_mul t, mul_div_cancel₀ _ hℓ_pos.ne']
      linarith
    calc P.real {w | αp + a * v + b * v ^ 2 < Qplus w}
        ≤ P.real (⋃ u ∈ N, {w | 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ <
            ⟪u, (M w).toEuclideanLin u⟫}) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ u ∈ N, P.real {w | 2 * Real.sqrt (t / ℓ) + 2 * t / ℓ <
            ⟪u, (M w).toEuclideanLin u⟫} := prob_biUnion_finset_le P N _
      _ ≤ ∑ _ ∈ N, Real.exp (-t) := Finset.sum_le_sum hsingle
      _ = (N.card : ℝ) * Real.exp (-t) := by simp
      _ ≤ Real.exp r₀ * Real.exp (-t) := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have htail_m : ∀ v : ℝ, 0 < v →
      P.real {w | αm + a * v + 0 * v ^ 2 < Qminus w} ≤ Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
    intro v hv
    set t : ℝ := r₀ + v ^ 2 / 2
    have ht : 0 ≤ t := by positivity
    have hthresh : 2 * Real.sqrt (t / ℓ) ≤ αm + a * v + 0 * v ^ 2 := by
      have hsqrt_le : Real.sqrt (t / ℓ) ≤ Real.sqrt (r₀ / ℓ) + v / Real.sqrt (2 * ℓ) := by
        have h1 : t / (ℓ : ℝ) = r₀ / ℓ + (v / Real.sqrt (2 * ℓ)) ^ 2 := by
          dsimp only [t]; rw [div_pow, Real.sq_sqrt (by positivity)]; ring
        rw [h1, Real.sqrt_le_iff]
        exact ⟨by positivity, by
          nlinarith [Real.sq_sqrt (div_nonneg hr₀ hℓ_pos.le),
            mul_nonneg (Real.sqrt_nonneg (r₀ / ℓ)) (div_nonneg hv.le (Real.sqrt_nonneg (2 * ℓ)))]⟩
      have hav : 2 * (v / Real.sqrt (2 * ℓ)) = a * v := by
        dsimp only [a]; rw [Real.sqrt_mul zero_le_two]
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        have hsℓ : Real.sqrt (ℓ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hℓ_pos).ne'
        field_simp [hs2, hsℓ]; nlinarith [Real.sq_sqrt zero_le_two]
      linarith
    have hsub : {w | αm + a * v + 0 * v ^ 2 < Qminus w} ⊆
        ⋃ u ∈ N, {w | 2 * Real.sqrt (t / ℓ) < -⟪u, (M w).toEuclideanLin u⟫} := by
      intro w hw; rw [Set.mem_ofPred_eq] at hw
      obtain ⟨u, huN, hu_gt⟩ := (Finset.lt_sup'_iff hN_ne).mp hw
      exact Set.mem_biUnion huN (hthresh.trans_lt hu_gt)
    have hsingle : ∀ u ∈ N,
        P.real {w | 2 * Real.sqrt (t / ℓ) < -⟪u, (M w).toEuclideanLin u⟫} ≤
          Real.exp (-t) := fun u huN ↦ by
      have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs huN)
      have hhkz := (hasLaw_inner_unit_stdGaussian (ℓ := ℓ)
        hun).measureReal_inner_toEuclideanLin_lt_stdGaussian_le h1_psd ht
      rw [h1_tr, h1_tr2] at hhkz
      refine (measureReal_mono fun w hw ↦ ?_).trans hhkz
      rw [Set.mem_ofPred_eq, inner_isotropicCovErr_eq w hun] at hw; rw [Set.mem_ofPred_eq]
      have h1 : ((ℓ : ℝ)⁻¹) * ⟪WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)),
          (1 : Matrix (Fin ℓ) (Fin ℓ) ℝ).toEuclideanLin
            (WithLp.toLp 2 (fun i : Fin ℓ ↦ (⟪u, w i⟫ : ℝ)))⟫ <
          1 - 2 * Real.sqrt (t / ℓ) := by linarith
      have h2 := mul_lt_mul_of_pos_left h1 hℓ_pos
      rw [← mul_assoc, mul_inv_cancel₀ hℓ_pos.ne', one_mul] at h2
      have hident : (ℓ : ℝ) * (1 - 2 * Real.sqrt (t / ℓ)) =
          (ℓ : ℝ) - 2 * Real.sqrt ((ℓ : ℝ) * t) := by
        rw [mul_sub, mul_one, mul_left_comm, hsqrt_ℓ_mul t]
      linarith
    calc P.real {w | αm + a * v + 0 * v ^ 2 < Qminus w}
        ≤ P.real (⋃ u ∈ N, {w | 2 * Real.sqrt (t / ℓ) <
            -⟪u, (M w).toEuclideanLin u⟫}) := measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ u ∈ N, P.real {w | 2 * Real.sqrt (t / ℓ) <
            -⟪u, (M w).toEuclideanLin u⟫} := prob_biUnion_finset_le P N _
      _ ≤ ∑ _ ∈ N, Real.exp (-t) := Finset.sum_le_sum hsingle
      _ = (N.card : ℝ) * Real.exp (-t) := by simp
      _ ≤ Real.exp r₀ * Real.exp (-t) := mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  have hint_p :=
    integral_posPart_sub_le_of_quad_gaussian_tail hQp_meas hQp_int ha_pos hb_pos htail_p
  have hint_m :=
    integral_posPart_sub_le_of_quad_gaussian_tail hQm_meas hQm_int ha_pos le_rfl htail_m
  let Qabs (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) : ℝ :=
    N.sup' hN_ne (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|)
  have hQabs_meas : Measurable Qabs :=
    measurable_finset_sup' N hN_ne fun u _ ↦
      continuous_abs.measurable.comp (measurable_quad_isotropicCovErr u)
  have hQabs_int : Integrable Qabs P :=
    Integrable.mono' integrable_norm_isotropicCovErr hQabs_meas.aestronglyMeasurable
      (ae_of_all _ fun w ↦ by
        obtain ⟨u₀, hu₀⟩ := id hN_ne
        rw [Real.norm_of_nonneg
          ((abs_nonneg _).trans (Finset.le_sup' (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|) hu₀))]
        exact Finset.sup'_le hN_ne _ fun u hu ↦ hquad_le_norm w hu)
  have hpt_le : ∀ w, Qabs w ≤ αp + max (Qplus w - αp) 0 + max (Qminus w - αm) 0 := fun w ↦ by
    refine Finset.sup'_le hN_ne _ fun u hu ↦ abs_le.mpr ⟨?_, ?_⟩
    · have h1 : -⟪u, (M w).toEuclideanLin u⟫ ≤ Qminus w :=
        Finset.le_sup' (fun v ↦ -⟪v, (M w).toEuclideanLin v⟫) hu
      have h2 : 0 ≤ 2 * r₀ / (ℓ : ℝ) := div_nonneg (by positivity) hℓ_pos.le
      linarith [le_max_left (Qminus w - αm) 0, le_max_right (Qplus w - αp) 0]
    · have h1 : ⟪u, (M w).toEuclideanLin u⟫ ≤ Qplus w :=
        Finset.le_sup' (fun v ↦ ⟪v, (M w).toEuclideanLin v⟫) hu
      linarith [le_max_left (Qplus w - αp) 0, le_max_right (Qminus w - αm) 0]
  have h1_int : Integrable (fun w ↦ αp + max (Qplus w - αp) 0) P :=
    (integrable_const αp).add hQp_int
  have hdom_int : Integrable (fun w ↦ αp + max (Qplus w - αp) 0 + max (Qminus w - αm) 0) P :=
    h1_int.add hQm_int
  have hint_le := integral_mono hQabs_int hdom_int hpt_le
  rw [integral_add h1_int hQm_int,
    integral_add (integrable_const αp) hQp_int, integral_const, probReal_univ, one_smul] at hint_le
  have hpi_a : Real.sqrt (Real.pi / 2) * a = Real.sqrt Real.pi / Real.sqrt ℓ := by
    dsimp only [a]; rw [Real.sqrt_div Real.pi_pos.le]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [hs2]
  rw [hpi_a] at hint_p hint_m
  have h2b : 2 * b = 2 / (ℓ : ℝ) := by dsimp only [b]; ring
  have h2pi : 2 * Real.sqrt Real.pi / Real.sqrt ℓ =
      2 * (Real.sqrt Real.pi / Real.sqrt ℓ) := mul_div_assoc _ _ _
  refine hint_le.trans ?_
  dsimp only [αp, αm]
  linarith

/-- Expectation bound on the empirical block noise covariance operator-norm deviation with exact
constants `13` and `10`. -/
theorem integral_opNorm_empNoise_sub_le {d k ℓ : ℕ} (hk : 0 < k) (hℓ : 0 < ℓ) (hd : 1 ≤ d) :
    ∫ z, ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
        Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
          ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖
        ∂(stdGaussianNoiseMeasure (k * ℓ) d) ≤
      13 * Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) + 10 * (d : ℝ) / ((k : ℝ) * ℓ) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.mpr hℓ
  have hmp := measurePreserving_rescaleBlockNoise (d := d) (ℓ := ℓ) hk
  let M (w : Fin ℓ → EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
    ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp - 1
  have hM_herm : ∀ w, (M w).IsHermitian := fun w ↦ by
    refine Matrix.IsHermitian.sub ?_ Matrix.isHermitian_one
    have h_eq : ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ, Matrix.vecMulVec (w i).ofLp (w i).ofLp =
        TauCeti.sampleSecondMoment (fun i : Fin ℓ ↦ (w i).ofLp) := by
      ext a b
      simp [TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
        Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    rw [h_eq]; exact TauCeti.isHermitian_sampleSecondMoment _
  have hrescale : ∀ z : Fin (k * ℓ) → EuclideanSpace ℝ (Fin d),
      ‖((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
          Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
            ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ)‖ =
        (k : ℝ)⁻¹ * ‖M (rescaleBlockNoise k ℓ z)‖ := fun z ↦ by
    have hmat : ((ℓ : ℝ)⁻¹) • ∑ i : Fin ℓ,
        Matrix.vecMulVec (blockNoiseAvg k ℓ z i).ofLp (blockNoiseAvg k ℓ z i).ofLp -
          ((k : ℝ)⁻¹) • (1 : Matrix (Fin d) (Fin d) ℝ) =
        ((k : ℝ)⁻¹) • M (rescaleBlockNoise k ℓ z) := by
      ext a b
      simp only [blockNoiseAvg_eq_inv_sqrt_smul hk z, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.one_apply, PiLp.smul_apply, smul_eq_mul,
        M]
      have hsq : (Real.sqrt (k : ℝ))⁻¹ * (Real.sqrt (k : ℝ))⁻¹ = (k : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hk_pos.le]
      have hsum_eq : ∑ x : Fin ℓ,
          (Real.sqrt (k : ℝ))⁻¹ * (rescaleBlockNoise k ℓ z x).ofLp a *
            ((Real.sqrt (k : ℝ))⁻¹ * (rescaleBlockNoise k ℓ z x).ofLp b) =
          (k : ℝ)⁻¹ * ∑ x : Fin ℓ,
            (rescaleBlockNoise k ℓ z x).ofLp a * (rescaleBlockNoise k ℓ z x).ofLp b := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← hsq]; ring
      rw [hsum_eq]; ring
    rw [hmat, norm_smul, Real.norm_of_nonneg (by positivity)]
  simp_rw [hrescale, integral_const_mul]
  have hmap_M : ∫ z, ‖M (rescaleBlockNoise k ℓ z)‖ ∂(stdGaussianNoiseMeasure (k * ℓ) d) =
      ∫ w, ‖M w‖ ∂(stdGaussianNoiseMeasure ℓ d) := by
    rw [← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable
      (f := fun w : Fin ℓ → EuclideanSpace ℝ (Fin d) ↦ ‖M w‖)
      (measurable_norm.comp measurable_isotropicCovErr).aestronglyMeasurable).symm
  rw [hmap_M]
  suffices hM_bound : ∫ w, ‖M w‖ ∂(stdGaussianNoiseMeasure ℓ d) ≤
      13 * Real.sqrt ((d : ℝ) / ℓ) + 10 * (d : ℝ) / ℓ by
    have h1 : (k : ℝ)⁻¹ * Real.sqrt ((d : ℝ) / ℓ) =
        Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hk_pos.le), ← Real.sqrt_mul (sq_nonneg _), inv_pow]
      congr 1; field_simp [hk_pos.ne', hℓ_pos.ne']
    calc (k : ℝ)⁻¹ * ∫ w, ‖M w‖ ∂(stdGaussianNoiseMeasure ℓ d)
        ≤ (k : ℝ)⁻¹ * (13 * Real.sqrt ((d : ℝ) / ℓ) + 10 * (d : ℝ) / ℓ) :=
          mul_le_mul_of_nonneg_left hM_bound (by positivity)
      _ = 13 * Real.sqrt ((d : ℝ) / (((k : ℝ) * ℓ) * k)) + 10 * (d : ℝ) / ((k : ℝ) * ℓ) := by
          rw [← h1]; field_simp [hk_pos.ne', hℓ_pos.ne']
  have hpi_sqrt : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  rcases eq_or_lt_of_le hd with rfl | hd2
  · let u₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hu₀_norm : ‖u₀‖ = 1 := by simp [u₀, EuclideanSpace.single]
    let N : Finset (EuclideanSpace ℝ (Fin 1)) := {u₀}
    have hN_ne : N.Nonempty := Finset.singleton_nonempty u₀
    have hNs : (N : Set (EuclideanSpace ℝ (Fin 1))) ⊆ Metric.sphere 0 1 := by simp [N, hu₀_norm]
    have hnorm_1 : ∀ w, ‖M w‖ ≤ |⟪u₀, (M w).toEuclideanLin u₀⟫| := fun w ↦ by
      rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
      have hv_eq : v = (v.ofLp 0) • u₀ := by ext i; fin_cases i; simp [u₀, EuclideanSpace.single]
      have hMu_eq : (M w).toEuclideanLin u₀ = (⟪u₀, (M w).toEuclideanLin u₀⟫ : ℝ) • u₀ := by
        ext i; fin_cases i
        simp [u₀, EuclideanSpace.single, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hv_norm : |v.ofLp 0| = ‖v‖ := by
        calc |v.ofLp 0| = ‖(v.ofLp 0) • u₀‖ := by
              rw [norm_smul, Real.norm_eq_abs, hu₀_norm, mul_one]
          _ = ‖v‖ := by rw [← hv_eq]
      change ‖(M w).toEuclideanLin v‖ ≤ |⟪u₀, (M w).toEuclideanLin u₀⟫| * ‖v‖
      have hMv_eq : (M w).toEuclideanLin v =
          (v.ofLp 0) • ((⟪u₀, (M w).toEuclideanLin u₀⟫ : ℝ) • u₀) := by
        conv_lhs => rw [hv_eq, map_smul, hMu_eq]
      rw [hMv_eq, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu₀_norm, mul_one,
        mul_comm, hv_norm]
    have hquad_int := integral_sup_abs_quad_isotropicCovErr_le hℓ hN_ne hNs (r₀ := 0) le_rfl
      (by simp [N])
    simp only [N, Finset.sup'_singleton, zero_div, Real.sqrt_zero, mul_zero, zero_add] at hquad_int
    have hint_mono : ∫ w, ‖M w‖ ∂(stdGaussianNoiseMeasure ℓ 1) ≤
        ∫ w, |⟪u₀, (M w).toEuclideanLin u₀⟫| ∂(stdGaussianNoiseMeasure ℓ 1) := by
      refine integral_mono integrable_norm_isotropicCovErr ?_ hnorm_1
      refine Integrable.mono' integrable_norm_isotropicCovErr
        (continuous_abs.measurable.comp (measurable_quad_isotropicCovErr u₀)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      have hmul : ‖(M w).toEuclideanLin u₀‖ ≤ ‖M w‖ * ‖u₀‖ := Matrix.l2_opNorm_mulVec (M w) u₀
      rw [hu₀_norm, mul_one] at hmul
      exact (abs_real_inner_le_norm _ _).trans (by rw [hu₀_norm, one_mul]; exact hmul)
    rw [Nat.cast_one, one_div, Real.sqrt_inv, mul_one]
    have h4 : 2 * Real.sqrt Real.pi / Real.sqrt ℓ ≤ 13 * (Real.sqrt ℓ)⁻¹ := by
      calc 2 * Real.sqrt Real.pi / Real.sqrt ℓ
          = (2 * Real.sqrt Real.pi) * (Real.sqrt ℓ)⁻¹ := by ring
        _ ≤ 13 * (Real.sqrt ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h10 : 2 / (ℓ : ℝ) ≤ 10 / (ℓ : ℝ) := div_le_div_of_nonneg_right (by norm_num) hℓ_pos.le
    linarith
  · obtain ⟨N, hNs, hNcov, hNcard⟩ :=
      TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ (Fin d))
        (η := (1 / 8 : ℝ≥0)) (by norm_num)
    rw [finrank_euclideanSpace, Fintype.card_fin] at hNcard
    have hNcard' : (N.card : ℝ) ≤ (17 : ℝ) ^ d := by norm_num at hNcard; exact hNcard
    have hN_ne : N.Nonempty := by
      obtain ⟨u₀, hu₀, -⟩ := hNcov.exists_norm_sub_le
        ((mem_sphere_zero_iff_norm
          (a := EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℝ))).mpr
          (by simp [EuclideanSpace.single]))
      exact ⟨u₀, hu₀⟩
    set r₀ : ℝ := (d : ℝ) * Real.log 17
    have hr₀ : 0 ≤ r₀ := mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (by norm_num))
    have hcard_exp : (N.card : ℝ) ≤ Real.exp r₀ :=
      hNcard'.trans_eq <| by
        dsimp only [r₀]; rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_natCast]
    have hquad_int := integral_sup_abs_quad_isotropicCovErr_le hℓ hN_ne hNs hr₀ hcard_exp
    have hpt_net : ∀ w, ‖M w‖ ≤ (4 / 3 : ℝ) *
        N.sup' hN_ne (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|) := fun w ↦ by
      obtain ⟨u₀, hu₀⟩ := id hN_ne
      have hsup_nn : 0 ≤ N.sup' hN_ne (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|) :=
        (abs_nonneg _).trans (Finset.le_sup' (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|) hu₀)
      have hb := isHermitian_l2_opNorm_le_of_isCover_sphere (hM_herm w)
        (η := (1 / 8 : ℝ≥0)) (by norm_num) hNs hNcov hsup_nn
        (fun u hu ↦ Finset.le_sup' (fun v ↦ |⟪v, (M w).toEuclideanLin v⟫|) hu)
      rwa [show (1 - 2 * ((1 / 8 : ℝ≥0) : ℝ))⁻¹ = (4 / 3 : ℝ) by norm_num] at hb
    have hsup_int : Integrable (fun w ↦
        N.sup' hN_ne (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|)) (stdGaussianNoiseMeasure ℓ d) := by
      refine Integrable.mono' integrable_norm_isotropicCovErr
        (measurable_finset_sup' N hN_ne fun u _ ↦
          continuous_abs.measurable.comp (measurable_quad_isotropicCovErr u)).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      obtain ⟨u₀, hu₀⟩ := id hN_ne
      rw [Real.norm_of_nonneg
        ((abs_nonneg _).trans (Finset.le_sup' (fun u ↦ |⟪u, (M w).toEuclideanLin u⟫|) hu₀))]
      refine Finset.sup'_le hN_ne _ fun u hu ↦ ?_
      have hun : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp (hNs hu)
      have hmul : ‖(M w).toEuclideanLin u‖ ≤ ‖M w‖ * ‖u‖ := Matrix.l2_opNorm_mulVec (M w) u
      rw [hun, mul_one] at hmul
      exact (abs_real_inner_le_norm _ _).trans (by rw [hun, one_mul]; exact hmul)
    have hint_net : ∫ w, ‖M w‖ ∂(stdGaussianNoiseMeasure ℓ d) ≤
        (4 / 3 : ℝ) * (2 * Real.sqrt (r₀ / ℓ) + 2 * Real.sqrt Real.pi / Real.sqrt ℓ +
          2 * r₀ / ℓ + 2 / ℓ) :=
      (integral_mono integrable_norm_isotropicCovErr (hsup_int.const_mul _) hpt_net).trans
        ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left hquad_int (by norm_num)))
    have hd_ge2 : (2 : ℝ) ≤ d := by exact_mod_cast hd2
    have hsqrt_r₀ : Real.sqrt (r₀ / ℓ) ≤ 2 * Real.sqrt ((d : ℝ) / ℓ) := by
      have h1 : r₀ / (ℓ : ℝ) ≤ (2 : ℝ) ^ 2 * ((d : ℝ) / ℓ) := by
        dsimp only [r₀]
        have hlog : Real.log 17 ≤ 4 := log_seventeen_le_three.trans (by norm_num)
        calc (d : ℝ) * Real.log 17 / ℓ ≤ (d : ℝ) * 4 / ℓ := by gcongr
          _ = (2 : ℝ) ^ 2 * ((d : ℝ) / ℓ) := by ring
      exact (Real.sqrt_le_sqrt h1).trans_eq <| by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hsqrt_pi_d : Real.sqrt Real.pi / Real.sqrt ℓ ≤ 2 * Real.sqrt ((d : ℝ) / ℓ) := by
      have h1 : (1 : ℝ) / Real.sqrt ℓ ≤ Real.sqrt ((d : ℝ) / ℓ) := by
        rw [Real.sqrt_div (Nat.cast_nonneg d)]
        exact div_le_div_of_nonneg_right
          ((Real.le_sqrt zero_le_one (Nat.cast_nonneg d)).mpr (by linarith)) (Real.sqrt_nonneg _)
      exact (by ring : Real.sqrt Real.pi / Real.sqrt ℓ =
        Real.sqrt Real.pi * (1 / Real.sqrt ℓ)).trans_le
        (mul_le_mul hpi_sqrt h1 (by positivity) zero_le_two)
    have hr₀_lin : 2 * r₀ / (ℓ : ℝ) + 2 / (ℓ : ℝ) ≤ (20 / 3 : ℝ) * ((d : ℝ) / ℓ) := by
      dsimp only [r₀]
      have hlog := log_seventeen_le
      have h2d : (2 : ℝ) / ℓ ≤ (d : ℝ) / ℓ := div_le_div_of_nonneg_right hd_ge2 hℓ_pos.le
      calc 2 * ((d : ℝ) * Real.log 17) / ℓ + 2 / ℓ
          ≤ 2 * ((d : ℝ) * (17 / 6 : ℝ)) / ℓ + (d : ℝ) / ℓ := by gcongr
        _ = (20 / 3 : ℝ) * ((d : ℝ) / ℓ) := by ring
    have hs0 : 0 ≤ Real.sqrt ((d : ℝ) / ℓ) := Real.sqrt_nonneg _
    have hd0 : 0 ≤ (d : ℝ) / ℓ := by positivity
    have hm10 : 10 * (d : ℝ) / ℓ = 10 * ((d : ℝ) / ℓ) := mul_div_assoc _ _ _
    have hm2pi : 2 * Real.sqrt Real.pi / Real.sqrt ℓ =
        2 * (Real.sqrt Real.pi / Real.sqrt ℓ) := mul_div_assoc _ _ _
    linarith

end EmpiricalEventsAndLemma7

end Papers.arxiv_2206_02455
