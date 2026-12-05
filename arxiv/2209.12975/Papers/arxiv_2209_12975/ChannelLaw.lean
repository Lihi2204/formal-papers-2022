module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Shi, Shaodan Ma, Guanghua Yang, Kam
   Weng Tam, Ming-Hua Xia, "A General Analytical Approach for Outage Analysis of HARQ-IR over
   Correlated Fading Channels", arXiv:2209.12975 (v1), https://arxiv.org/abs/2209.12975.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12975.SystemModel
import TauCeti.Probability.Distributions.NoncentralChi.Basic
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Density
import TauCeti.Analysis.Normed.Ring.InfiniteSum

/-!
# Unconditional and Conditional Channel Laws for Correlated HARQ-IR Fading

This module formalizes the distributional bridges of Sections II-B and III of the source paper on
canonical `TauCeti` and `Mathlib` probability laws:

1. **Unconditional complex Gaussian and SNR marginals (Section II-B, Eqs. (2)–(3))**:
   the correlated fading vector `harqChannelCoeffMeasure σ ρ δ` is a zero-mean proper complex
   Gaussian law with Hermitian positive-semidefinite covariance `harqChannelCov σ ρ δ`; each
   received SNR `γ_k` has marginal exponential law `harqMarginalSNRMeasure P σ k`; and the shared
   reference fading power `T = |α₀|²` follows the unit-rate exponential law `expMeasure 1` with
   density `harqSharedFadingPDF`.
2. **Conditional independence and noncentral chi-squared law (Section III, Eq. (7))**:
   conditioned on the shared innovation `α₀`, the per-round received SNRs `γ_1, …, γ_K` are
   mutually independent scaled degree-`2` noncentral chi-squared random variables whose marginal
   and joint pushforward laws decompose as Poisson-Gamma mixtures with weights `harqCondWeight`,
   yielding the conditional joint SNR density `harqConditionalJointSNRPDF` and the conditional
   product-gain Poisson-Gamma mixture representation.

## Main declarations

* `Papers.arxiv_2209_12975.posSemidef_harqChannelCov`: positive semidefiniteness of
  `harqChannelCov σ ρ δ` for `|ρ| ≤ 1`.
* `Papers.arxiv_2209_12975.harqChannelCoeff_hasLaw_properComplexGaussian`: identification of
  `harqChannelCoeffMeasure σ ρ δ` with `properComplexGaussianMeasure 0 (harqChannelCov σ ρ δ)`.
* `Papers.arxiv_2209_12975.harqSNR_marginal_hasLaw`: marginal `gammaMeasure 1 (P_k σ_k²)⁻¹`
  law of each per-round SNR `γ_k`.
* `Papers.arxiv_2209_12975.harqSharedFading_hasLaw_expMeasure`,
  `Papers.arxiv_2209_12975.harqSharedFading_hasLaw_withDensity`: standard exponential law and
  explicit density representation of `T = |α₀|²`.
* `Papers.arxiv_2209_12975.harqCondWeight`,
  `Papers.arxiv_2209_12975.summable_harqCondWeight`,
  `Papers.arxiv_2209_12975.tsum_harqCondWeight`: multi-index Poisson mixture weights given
  `T = |α₀|²`.
* `Papers.arxiv_2209_12975.harqSNR_cond_indepFun`: conditional mutual independence of the SNRs
  given `α₀`.
* `Papers.arxiv_2209_12975.harqSNR_cond_hasLaw_noncentralChiSquared`: scaled noncentral
  chi-squared law of each SNR `γ_k` conditioned on `α₀` (Eq. (7)).
* `Papers.arxiv_2209_12975.harqSNR_cond_eq_sum_gammaMeasure`,
  `Papers.arxiv_2209_12975.harqSNR_cond_eq_withDensity`: Poisson-Gamma mixture and density
  forms of the conditional marginal SNR law.
* `Papers.arxiv_2209_12975.harqConditionalJointSNRPDF`,
  `Papers.arxiv_2209_12975.harqSNR_cond_joint_eq_sum`,
  `Papers.arxiv_2209_12975.harqSNR_cond_joint_eq_withDensity`,
  `Papers.arxiv_2209_12975.harqProductGain_cond_eq_sum`: conditional joint SNR law, joint
  conditional density, and conditional shifted-SNR product-gain mixture law.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Nat Topology Matrix ComplexOrder

namespace Papers.arxiv_2209_12975

/-! ### Section II-B: Unconditional Complex Gaussian and Marginal SNR Laws -/

private def harqChannelMatrix {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) :
    Matrix (Fin K) (Fin (K + 1)) ℂ :=
  Matrix.of fun j x ↦
    Fin.cases ((σ j * harqCorrPow ρ δ j : ℝ) : ℂ)
      (fun i ↦ if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0) x

private theorem harqChannelMatrix_mulVec {K : ℕ} (σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ)
    (z : Fin (K + 1) → ℂ) :
    harqChannelMatrix σ ρ δ *ᵥ z =
      harqChannelCoeff σ ρ δ (z 0) (fun k ↦ z k.succ) := by
  ext j
  simp only [harqChannelMatrix, harqChannelCoeff_def]
  rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_succ]
  simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  have hsum : (∑ i : Fin K,
      (if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0) *
        z i.succ) =
      ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) * z j.succ := by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hsum]
  push_cast
  ring

private theorem harqChannelMatrix_mul_conjTranspose {K : ℕ} (σ : Fin K → ℝ) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (δ : ℕ) :
    harqChannelMatrix σ ρ δ * (harqChannelMatrix σ ρ δ)ᴴ = harqChannelCov σ ρ δ := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, harqChannelMatrix,
    Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, harqChannelCov_def]
  have hnone :
      ((σ j * harqCorrPow ρ δ j : ℝ) : ℂ) * star ((σ k * harqCorrPow ρ δ k : ℝ) : ℂ) =
        ((σ j * σ k * (harqCorrPow ρ δ j * harqCorrPow ρ δ k) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    push_cast
    ring
  rw [hnone]
  by_cases hjk : j = k
  · subst hjk
    have hsingle : ∀ i : Fin K,
        (if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0) *
          star (if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0) =
        if i = j then (((σ j * Real.sqrt (1 - harqCorrSq ρ δ j)) ^ 2 : ℝ) : ℂ) else 0 := by
      intro i
      split_ifs with hij
      · rw [Complex.star_def, Complex.conj_ofReal]
        push_cast
        ring
      · rw [star_zero, mul_zero]
    have hsum : (∑ i : Fin K,
        (if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0) *
          star (if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0)) =
        (((σ j * Real.sqrt (1 - harqCorrSq ρ δ j)) ^ 2 : ℝ) : ℂ) := by
      simp_rw [hsingle]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [hsum]
    simp only [ite_true]
    norm_cast
    have hvar := harqChannelCoeff_unit_variance hρ δ j
    calc σ j * σ j * (harqCorrPow ρ δ j * harqCorrPow ρ δ j) +
          (σ j * Real.sqrt (1 - harqCorrSq ρ δ j)) ^ 2
        = σ j * σ j *
            ((Real.sqrt (1 - harqCorrSq ρ δ j)) ^ 2 + (harqCorrPow ρ δ j) ^ 2) := by ring
      _ = σ j * σ j * 1 := by rw [hvar]
  · have hsum : (∑ i : Fin K,
        (if i = j then ((σ j * Real.sqrt (1 - harqCorrSq ρ δ j) : ℝ) : ℂ) else 0) *
          star (if i = k then ((σ k * Real.sqrt (1 - harqCorrSq ρ δ k) : ℝ) : ℂ) else 0)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      split_ifs with hij hik
      · exact False.elim (hjk (hij.symm.trans hik))
      · rw [star_zero, mul_zero]
      · rw [zero_mul]
      · rw [zero_mul]
    rw [hsum, add_zero]
    simp only [hjk, ite_false]

/-- For `|ρ| ≤ 1`, the correlated Rayleigh channel covariance matrix `harqChannelCov σ ρ δ` is
Hermitian positive semidefinite. -/
theorem posSemidef_harqChannelCov {K : ℕ} (σ : Fin K → ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) (δ : ℕ) :
    (harqChannelCov σ ρ δ).PosSemidef := by
  rw [← harqChannelMatrix_mul_conjTranspose σ hρ δ]
  exact Matrix.posSemidef_self_mul_conjTranspose (harqChannelMatrix σ ρ δ)

/-- The correlated Rayleigh fading coefficient vector `(h₁, …, h_K)` under `harqInnovationMeasure K`
has the zero-mean proper complex Gaussian law with covariance `harqChannelCov σ ρ δ` whenever
`|ρ| ≤ 1`. -/
theorem harqChannelCoeff_hasLaw_properComplexGaussian {K : ℕ} (σ : Fin K → ℝ) {ρ : ℝ}
    (hρ : |ρ| ≤ 1) (δ : ℕ) :
    harqChannelCoeffMeasure σ ρ δ =
      TauCeti.Probability.properComplexGaussianMeasure 0 (harqChannelCov σ ρ δ) := by
  let μFin : Measure (Fin (K + 1) → ℂ) :=
    Measure.pi (fun _ : Fin (K + 1) ↦ TauCeti.Probability.properComplexGaussianScalar)
  let e : (Fin (K + 1) → ℂ) ≃ᵐ ℂ × (Fin K → ℂ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (K + 1) ↦ ℂ) 0
  have hmp : MeasurePreserving e μFin (harqInnovationMeasure K) := by
    rw [harqInnovationMeasure_def]
    exact MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (K + 1) ↦ TauCeti.Probability.properComplexGaussianScalar) 0
  have hcomp : (fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2) ∘ e =
      fun z : Fin (K + 1) → ℂ ↦ harqChannelMatrix σ ρ δ *ᵥ z := by
    ext z j
    have hmul := congrFun (harqChannelMatrix_mulVec σ ρ δ z) j
    change harqChannelCoeff σ ρ δ (e z).1 (e z).2 j = (harqChannelMatrix σ ρ δ *ᵥ z) j
    rw [hmul]
    simp only [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_zero]
    rfl
  rw [harqChannelCoeffMeasure_def, ← hmp.map_eq,
    Measure.map_map (measurable_harqChannelCoeff σ ρ δ) e.measurable, hcomp,
    TauCeti.Probability.map_mulVec_pi_properComplexGaussianScalar,
    harqChannelMatrix_mul_conjTranspose σ hρ δ]

private theorem expMeasure_eq_gammaMeasure_one {r : ℝ} (hr : 0 < r) :
    ProbabilityTheory.expMeasure r = gammaMeasure 1 r := by
  have hc : 0 < (1 / 2 : ℝ) / r := div_pos (by norm_num) hr
  have hscale : (1 / 2 : ℝ) / ((1 / 2 : ℝ) / r) = r := by field_simp [hr.ne']
  calc ProbabilityTheory.expMeasure r
      = (ProbabilityTheory.expMeasure (1 / 2)).map (((1 / 2 : ℝ) / r) * ·) := by
          rw [TauCeti.Probability.expMeasure_map_const_mul hc, hscale]
    _ = (TauCeti.Probability.chiSquaredMeasure 2).map (((1 / 2 : ℝ) / r) * ·) := by
          rw [TauCeti.Probability.chiSquaredMeasure_two]
    _ = (gammaMeasure 1 (1 / 2)).map (((1 / 2 : ℝ) / r) * ·) := by
          rw [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_two]
          norm_num
    _ = gammaMeasure 1 r := by
          rw [TauCeti.Probability.gammaMeasure_map_const_mul hc, hscale]

/-- Under `0 < P k`, `σ k ≠ 0`, and `|ρ| ≤ 1`, the received SNR `γ_k = P_k |h_k|²` has marginal
exponential distribution `harqMarginalSNRMeasure P σ k = gammaMeasure 1 (P_k σ_k²)⁻¹`. -/
theorem harqSNR_marginal_hasLaw {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {k : Fin K}
    (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| ≤ 1) (δ : ℕ) :
    ProbabilityTheory.HasLaw (fun p : ℂ × (Fin K → ℂ) ↦ harqSNR P σ ρ δ p.1 p.2 k)
      (harqMarginalSNRMeasure P σ k) (harqInnovationMeasure K) := by
  refine ⟨((measurable_pi_apply k).comp (measurable_harqSNR P σ ρ δ)).aemeasurable, ?_⟩
  have hPSD := posSemidef_harqChannelCov σ hρ δ
  have hcoeff := harqChannelCoeff_hasLaw_properComplexGaussian σ hρ δ
  have hPσ : 0 < P k * (σ k) ^ 2 := mul_pos hP (sq_pos_of_ne_zero hσ)
  have hre : ((harqChannelCov σ ρ δ) k k).re = (σ k) ^ 2 := by
    simp only [harqChannelCov_def, Matrix.of_apply, ite_true, mul_one, Complex.ofReal_re, sq]
  calc (harqInnovationMeasure K).map (fun p : ℂ × (Fin K → ℂ) ↦ harqSNR P σ ρ δ p.1 p.2 k)
      = (harqInnovationMeasure K).map
          ((fun x : ℝ ↦ P k * x) ∘
            ((fun z : Fin K → ℂ ↦ ‖z k - 0‖ ^ 2) ∘
              (fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2))) := by
          congr 1; ext p; simp only [Function.comp_apply, harqSNR_def, sub_zero,
            Complex.normSq_eq_norm_sq]
    _ = ((harqInnovationMeasure K).map
          ((fun z : Fin K → ℂ ↦ ‖z k - 0‖ ^ 2) ∘
            (fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2))).map
          (fun x : ℝ ↦ P k * x) :=
          (Measure.map_map (g := fun x : ℝ ↦ P k * x)
            (f := (fun z : Fin K → ℂ ↦ ‖z k - 0‖ ^ 2) ∘
              (fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2))
            (by fun_prop) (by fun_prop)).symm
    _ = (((harqInnovationMeasure K).map
            (fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2)).map
          (fun z : Fin K → ℂ ↦ ‖z k - 0‖ ^ 2)).map (fun x : ℝ ↦ P k * x) := by
          rw [← Measure.map_map (g := fun z : Fin K → ℂ ↦ ‖z k - 0‖ ^ 2)
            (f := fun p : ℂ × (Fin K → ℂ) ↦ harqChannelCoeff σ ρ δ p.1 p.2)
            (by fun_prop) (measurable_harqChannelCoeff σ ρ δ)]
    _ = ((TauCeti.Probability.properComplexGaussianMeasure 0 (harqChannelCov σ ρ δ)).map
          (fun z : Fin K → ℂ ↦ ‖z k - 0‖ ^ 2)).map (fun x : ℝ ↦ P k * x) := by
          rw [← harqChannelCoeffMeasure_def, hcoeff]
    _ = ((ProbabilityTheory.expMeasure 1).map ((σ k) ^ 2 * ·)).map (P k * ·) := by
          have hnsq :=
            TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure 0 hPSD k
          simp only [Pi.zero_apply] at hnsq
          rw [hnsq, hre]
    _ = (ProbabilityTheory.expMeasure 1).map ((P k * (σ k) ^ 2) * ·) := by
          rw [Measure.map_map (g := (P k * ·)) (f := ((σ k) ^ 2 * ·)) (by fun_prop) (by fun_prop)]
          congr 1; ext x; simp only [Function.comp_apply]; ring
    _ = gammaMeasure 1 (P k * (σ k) ^ 2)⁻¹ := by
          rw [TauCeti.Probability.expMeasure_map_const_mul hPσ, one_div,
            expMeasure_eq_gammaMeasure_one (inv_pos.mpr hPσ)]
    _ = harqMarginalSNRMeasure P σ k := (harqMarginalSNRMeasure_def P σ k).symm

/-- Under `harqInnovationMeasure K`, the shared reference fading power `T = |α₀|²` follows the
standard exponential law `expMeasure 1`. -/
theorem harqSharedFading_hasLaw_expMeasure (K : ℕ) :
    ProbabilityTheory.HasLaw (fun p : ℂ × (Fin K → ℂ) ↦ Complex.normSq p.1)
      (ProbabilityTheory.expMeasure 1) (harqInnovationMeasure K) := by
  refine ⟨(Complex.continuous_normSq.measurable.comp measurable_fst).aemeasurable, ?_⟩
  have hfst : MeasurePreserving Prod.fst (harqInnovationMeasure K)
      TauCeti.Probability.properComplexGaussianScalar := by
    rw [harqInnovationMeasure_def]
    exact MeasureTheory.measurePreserving_fst
  calc (harqInnovationMeasure K).map (fun p : ℂ × (Fin K → ℂ) ↦ Complex.normSq p.1)
      = (harqInnovationMeasure K).map ((fun z : ℂ ↦ ‖z‖ ^ 2) ∘ Prod.fst) := by
          congr 1; ext p; simp only [Function.comp_apply, Complex.normSq_eq_norm_sq]
    _ = ((harqInnovationMeasure K).map Prod.fst).map (fun z : ℂ ↦ ‖z‖ ^ 2) :=
          (Measure.map_map (g := fun z : ℂ ↦ ‖z‖ ^ 2) (f := Prod.fst)
            (by fun_prop) measurable_fst).symm
    _ = TauCeti.Probability.properComplexGaussianScalar.map (fun z : ℂ ↦ ‖z‖ ^ 2) := by
          rw [hfst.map_eq]
    _ = ProbabilityTheory.expMeasure 1 :=
          TauCeti.Probability.map_norm_sq_properComplexGaussianScalar

/-- The standard exponential law `expMeasure 1` equals `volume.withDensity` of
`harqSharedFadingPDF`. -/
theorem harqSharedFading_hasLaw_withDensity :
    ProbabilityTheory.expMeasure 1 =
      volume.withDensity (fun t ↦ ENNReal.ofReal (harqSharedFadingPDF t)) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity 1]
  congr 1
  ext t
  rw [ProbabilityTheory.exponentialPDF_eq, harqSharedFadingPDF_def]
  simp only [one_mul]

/-! ### Section III: Conditional Weights, Conditional Independence,
  and Noncentral Chi-Squared Law -/

/-- The conditional Poisson-mixture weight
`W_{l | T} = T^{∑ k, l_k} * exp(-T ∑ k, q_k) * ∏ k, q_k^{l_k} / l_k!`
for multi-index `l : Fin K → ℕ` and shared fading power `T = t`, where
`q_k = harqWeightRatio ρ δ k`. -/
def harqCondWeight {K : ℕ} (ρ : ℝ) (δ : ℕ) (t : ℝ) (l : Fin K → ℕ) : ℝ :=
  t ^ (∑ k : Fin K, l k) * Real.exp (-t * ∑ k : Fin K, harqWeightRatio ρ δ k) *
    ∏ k : Fin K, (harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ))

/-- Unfolds `harqCondWeight`. -/
theorem harqCondWeight_def {K : ℕ} (ρ : ℝ) (δ : ℕ) (t : ℝ) (l : Fin K → ℕ) :
    harqCondWeight ρ δ t l =
      t ^ (∑ k : Fin K, l k) * Real.exp (-t * ∑ k : Fin K, harqWeightRatio ρ δ k) *
        ∏ k : Fin K, (harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ)) := by
  rfl

private theorem harqCondWeight_eq_prod {K : ℕ} (ρ : ℝ) (δ : ℕ) (t : ℝ) (l : Fin K → ℕ) :
    harqCondWeight ρ δ t l =
      ∏ k : Fin K, (Real.exp (-(harqWeightRatio ρ δ k * t)) *
        (harqWeightRatio ρ δ k * t) ^ l k / ((l k).factorial : ℝ)) := by
  rw [harqCondWeight_def]
  have hprod :
      (∏ k : Fin K, (Real.exp (-(harqWeightRatio ρ δ k * t)) *
          (harqWeightRatio ρ δ k * t) ^ l k / ((l k).factorial : ℝ))) =
        (∏ k : Fin K, Real.exp (-(harqWeightRatio ρ δ k * t))) *
          (∏ k : Fin K, t ^ l k) *
          (∏ k : Fin K, (harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ))) := by
    have hsplit : ∀ k : Fin K,
        Real.exp (-(harqWeightRatio ρ δ k * t)) *
          (harqWeightRatio ρ δ k * t) ^ l k / ((l k).factorial : ℝ) =
        (Real.exp (-(harqWeightRatio ρ δ k * t)) * t ^ l k) *
          (harqWeightRatio ρ δ k ^ l k / ((l k).factorial : ℝ)) := by
      intro k
      rw [mul_pow]
      ring
    simp_rw [hsplit, Finset.prod_mul_distrib]
  rw [hprod, ← Real.exp_sum, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ k : Fin K, -(harqWeightRatio ρ δ k * t)) =
      -t * ∑ k : Fin K, harqWeightRatio ρ δ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsum]
  ring

private theorem summable_norm_harqPoissonTerm (q t : ℝ) :
    Summable fun n : ℕ ↦ ‖Real.exp (-(q * t)) * (q * t) ^ n / (n.factorial : ℝ)‖ := by
  have hhas : HasSum (fun n : ℕ ↦ |q * t| ^ n / (n.factorial : ℝ)) (Real.exp |q * t|) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp |q * t|
  refine (hhas.mul_left (Real.exp (-(q * t)))).summable.congr fun n ↦ ?_
  have hexp : 0 < Real.exp (-(q * t)) := Real.exp_pos _
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp only [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos hexp, abs_of_pos hfac]
  ring

/-- For `|ρ| < 1`, `1 ≤ δ`, and `0 ≤ t`, every conditional weight `harqCondWeight ρ δ t l` is
nonnegative. -/
theorem harqCondWeight_nonneg {K : ℕ} {ρ : ℝ} {δ : ℕ} (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    {t : ℝ} (ht : 0 ≤ t) (l : Fin K → ℕ) :
    0 ≤ harqCondWeight ρ δ t l := by
  rw [harqCondWeight_def]
  refine mul_nonneg (mul_nonneg (pow_nonneg ht _) (Real.exp_pos _).le) ?_
  refine Finset.prod_nonneg fun k _ ↦ ?_
  exact div_nonneg (pow_nonneg (harqWeightRatio_nonneg hρ hδ k) _) (Nat.cast_nonneg _)

/-- The conditional weights `harqCondWeight ρ δ t` are summable over `Fin K → ℕ`. -/
theorem summable_harqCondWeight {K : ℕ} (ρ : ℝ) (δ : ℕ) (t : ℝ) :
    Summable (harqCondWeight ρ δ t : (Fin K → ℕ) → ℝ) := by
  have hfun : (harqCondWeight ρ δ t : (Fin K → ℕ) → ℝ) = fun l ↦
      ∏ k : Fin K, (Real.exp (-(harqWeightRatio ρ δ k * t)) *
        (harqWeightRatio ρ δ k * t) ^ l k / ((l k).factorial : ℝ)) :=
    funext (harqCondWeight_eq_prod ρ δ t)
  rw [hfun]
  exact (TauCeti.summable_norm_prod_of_summable_norm
    fun k : Fin K ↦ summable_norm_harqPoissonTerm (harqWeightRatio ρ δ k) t).of_norm

/-- The conditional weights `harqCondWeight ρ δ t` sum to `1` over `Fin K → ℕ`:
`∑' l : Fin K → ℕ, harqCondWeight ρ δ t l = 1`. -/
theorem tsum_harqCondWeight {K : ℕ} (ρ : ℝ) (δ : ℕ) (t : ℝ) :
    (∑' l : Fin K → ℕ, harqCondWeight ρ δ t l) = 1 := by
  simp_rw [harqCondWeight_eq_prod]
  have hsum : ∀ k : Fin K,
      HasSum (fun n : ℕ ↦ Real.exp (-(harqWeightRatio ρ δ k * t)) *
        (harqWeightRatio ρ δ k * t) ^ n / (n.factorial : ℝ)) 1 := by
    intro k
    have hhas : HasSum (fun n : ℕ ↦ (harqWeightRatio ρ δ k * t) ^ n / (n.factorial : ℝ))
        (Real.exp (harqWeightRatio ρ δ k * t)) := by
      simpa [Real.exp_eq_exp_ℝ] using
        NormedSpace.expSeries_div_hasSum_exp (harqWeightRatio ρ δ k * t)
    have h1 := hhas.mul_left (Real.exp (-(harqWeightRatio ρ δ k * t)))
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    refine h1.congr_fun fun n ↦ ?_
    ring
  rw [← TauCeti.prod_tsum_of_summable_norm
    fun k : Fin K ↦ summable_norm_harqPoissonTerm (harqWeightRatio ρ δ k) t]
  simp_rw [(hsum _).tsum_eq]
  exact Finset.prod_const_one

private def harqCondCoordSNR {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) (k : Fin K)
    (z : ℂ) : ℝ :=
  P k * (σ k) ^ 2 *
    Complex.normSq ((Real.sqrt (1 - harqCorrSq ρ δ k) : ℂ) * z + (harqCorrPow ρ δ k : ℂ) * α₀)

private theorem measurable_harqCondCoordSNR {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ)
    (k : Fin K) : Measurable (harqCondCoordSNR P σ ρ δ α₀ k) := by
  unfold harqCondCoordSNR
  fun_prop

private theorem harqSNR_eq_condCoord {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) :
    (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α) =
      fun α k ↦ harqCondCoordSNR P σ ρ δ α₀ k (α k) := by
  ext α k
  exact harqSNR_eq P σ ρ δ α₀ α k

/-- Conditioned on the shared reference innovation `α₀ : ℂ`, the per-round received SNRs
`γ_k = harqSNR P σ ρ δ α₀ α k` are mutually independent under the product standard complex
Gaussian innovation measure. -/
theorem harqSNR_cond_indepFun {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (α₀ : ℂ) :
    ProbabilityTheory.iIndepFun (fun k (α : Fin K → ℂ) ↦ harqSNR P σ ρ δ α₀ α k)
      (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar) := by
  have hfun : (fun k (α : Fin K → ℂ) ↦ harqSNR P σ ρ δ α₀ α k) =
      fun k α ↦ harqCondCoordSNR P σ ρ δ α₀ k (α k) := by
    ext k α
    exact harqSNR_eq P σ ρ δ α₀ α k
  rw [hfun]
  exact ProbabilityTheory.iIndepFun_pi
    (μ := fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar)
    fun k ↦ (measurable_harqCondCoordSNR P σ ρ δ α₀ k).aemeasurable

/-- Conditioned on `α₀ : ℂ`, under `0 < P k`, `σ k ≠ 0`, `|ρ| < 1`, and `1 ≤ δ`, each per-round
SNR `γ_k` follows a scaled noncentral chi-squared distribution with `2` degrees of freedom and
noncentrality parameter `2 * harqWeightRatio ρ δ k * |α₀|²` (Section III, Eq. (7)). -/
theorem harqSNR_cond_hasLaw_noncentralChiSquared {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    ProbabilityTheory.HasLaw (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k)
      ((TauCeti.Probability.noncentralChiSquaredMeasure 2
          (Real.toNNReal (2 * harqWeightRatio ρ δ k * Complex.normSq α₀))).map
        (fun u ↦ (harqScale P σ ρ δ k / 2) * u))
      (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar) := by
  have hm : AEMeasurable (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k)
      (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar) := by
    have hfun : (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k) =
        fun α ↦ harqCondCoordSNR P σ ρ δ α₀ k (α k) := by
      ext α
      exact harqSNR_eq P σ ρ δ α₀ α k
    rw [hfun]
    exact ((measurable_harqCondCoordSNR P σ ρ δ α₀ k).comp (measurable_pi_apply k)).aemeasurable
  refine ⟨hm, ?_⟩
  let μπ : Measure (Fin K → ℂ) :=
    Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar
  have heval : μπ.map (fun α ↦ α k) = TauCeti.Probability.properComplexGaussianScalar :=
    (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦
      TauCeti.Probability.properComplexGaussianScalar) k).map_eq
  let a : ℂ := ((Real.sqrt (P k) * σ k * Real.sqrt (1 - harqCorrSq ρ δ k) : ℝ) : ℂ)
  let b : ℂ := ((Real.sqrt (P k) * σ k * harqCorrPow ρ δ k : ℝ) : ℂ) * α₀
  let L : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ a
  let c : Unit → ℂ := fun _ ↦ b
  let C : Matrix Unit Unit ℂ := L * 1 * Lᴴ
  have hΩ : 0 < harqScale P σ ρ δ k := harqScale_pos hP hσ hρ hδ
  have h1sub : 0 < 1 - harqCorrSq ρ δ k := one_sub_harqCorrSq_pos hρ hδ k
  have hPSD : C.PosSemidef := by
    have : C = L * Lᴴ := by simp only [C, mul_one]
    rw [this]
    exact Matrix.posSemidef_self_mul_conjTranspose L
  have hCre : (C () ()).re = harqScale P σ ρ δ k := by
    have hsq1 : Real.sqrt (P k) * Real.sqrt (P k) = P k := Real.mul_self_sqrt hP.le
    have hsq2 : Real.sqrt (1 - harqCorrSq ρ δ k) * Real.sqrt (1 - harqCorrSq ρ δ k) =
        1 - harqCorrSq ρ δ k := Real.mul_self_sqrt h1sub.le
    simp only [C, L, a, mul_one, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
      Fintype.sum_unique, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, harqScale_def]
    calc (Real.sqrt (P k) * σ k * Real.sqrt (1 - harqCorrSq ρ δ k)) *
          (Real.sqrt (P k) * σ k * Real.sqrt (1 - harqCorrSq ρ δ k))
        = (Real.sqrt (P k) * Real.sqrt (P k)) * (σ k * σ k) *
            (Real.sqrt (1 - harqCorrSq ρ δ k) * Real.sqrt (1 - harqCorrSq ρ δ k)) := by ring
      _ = P k * (σ k) ^ 2 * (1 - harqCorrSq ρ δ k) := by rw [hsq1, hsq2, sq]
  have hChi :
      TauCeti.Probability.properComplexGaussianScalar.map (fun z : ℂ ↦ ‖a * z + b‖) =
        TauCeti.Probability.noncentralChiMeasure 2
          (‖c ()‖₊ / (Real.sqrt ((C () ()).re / 2)).toNNReal)
          (Real.sqrt ((C () ()).re / 2)) := by
    have hunit : (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
        (fun w : Unit → ℂ ↦ w ()) = TauCeti.Probability.properComplexGaussianScalar :=
      TauCeti.Probability.properComplexGaussianScalar_def.symm
    have haff := TauCeti.Probability.map_affine_properComplexGaussianMeasure (0 : Unit → ℂ)
      (Matrix.PosSemidef.one : (1 : Matrix Unit Unit ℂ).PosSemidef) L c
    simp only [Matrix.mulVec_zero, zero_add] at haff
    have hnorm := TauCeti.Probability.map_norm_eval_properComplexGaussianMeasure c hPSD ()
      (by rw [hCre]; exact hΩ)
    calc TauCeti.Probability.properComplexGaussianScalar.map (fun z : ℂ ↦ ‖a * z + b‖)
        = ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
            (fun w ↦ w ())).map (fun z : ℂ ↦ ‖a * z + b‖) := by rw [hunit]
      _ = (TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
            ((fun w : Unit → ℂ ↦ ‖w ()‖) ∘ (fun w : Unit → ℂ ↦ L *ᵥ w + c)) := by
          rw [Measure.map_map (g := fun z : ℂ ↦ ‖a * z + b‖) (f := fun w : Unit → ℂ ↦ w ())
            (by fun_prop) (by fun_prop)]
          congr 1; ext w
          simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec_apply_eq_sum,
            Fintype.sum_unique, L, c, Matrix.of_apply]
      _ = ((TauCeti.Probability.properComplexGaussianMeasure (0 : Unit → ℂ) 1).map
            (fun w ↦ L *ᵥ w + c)).map (fun w : Unit → ℂ ↦ ‖w ()‖) :=
          (Measure.map_map (g := fun w : Unit → ℂ ↦ ‖w ()‖)
            (f := fun w : Unit → ℂ ↦ L *ᵥ w + c) (by fun_prop) (by fun_prop)).symm
      _ = (TauCeti.Probability.properComplexGaussianMeasure c C).map
            (fun w : Unit → ℂ ↦ ‖w ()‖) := by rw [haff]
      _ = _ := hnorm
  let s : ℝ := Real.sqrt (harqScale P σ ρ δ k / 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (half_pos hΩ)
  have hs_sq : s ^ 2 = harqScale P σ ρ δ k / 2 := Real.sq_sqrt (half_pos hΩ).le
  have hnc_sq :
      (TauCeti.Probability.noncentralChiMeasure 2
          (‖c ()‖₊ / s.toNNReal) s).map (fun x : ℝ ↦ x ^ 2) =
        (TauCeti.Probability.noncentralChiSquaredMeasure 2
          ((‖c ()‖₊ / s.toNNReal) ^ 2)).map (fun u : ℝ ↦ s ^ 2 * u) :=
    TauCeti.Probability.noncentralChiMeasure_map_sq hs_pos
  have hδ_eq : (‖c ()‖₊ / s.toNNReal) ^ 2 =
      Real.toNNReal (2 * harqWeightRatio ρ δ k * Complex.normSq α₀) := by
    apply NNReal.coe_injective
    have hq_nn : 0 ≤ 2 * harqWeightRatio ρ δ k * Complex.normSq α₀ :=
      mul_nonneg (mul_nonneg zero_le_two (harqWeightRatio_nonneg hρ hδ k))
        (Complex.normSq_nonneg α₀)
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.coe_toNNReal _ hs_pos.le,
      Real.coe_toNNReal _ hq_nn, div_pow, hs_sq]
    have hc_sq : ‖c ()‖ ^ 2 = P k * (σ k) ^ 2 * harqCorrSq ρ δ k * Complex.normSq α₀ := by
      simp only [c, b, Complex.normSq_eq_norm_sq, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hP.le, ← harqCorrSq_eq_sq]
    rw [hc_sq, harqWeightRatio_def, harqScale_def]
    field_simp [hP.ne', hσ, h1sub.ne']
  have hSNR_eq_norm : ∀ α : Fin K → ℂ, harqSNR P σ ρ δ α₀ α k = ‖a * α k + b‖ ^ 2 := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, harqSNR_eq]
    have hfac : a * α k + b =
        ((Real.sqrt (P k) : ℝ) : ℂ) *
          ((Real.sqrt (1 - harqCorrSq ρ δ k) : ℂ) * α k + (harqCorrPow ρ δ k : ℂ) * α₀) *
          (σ k : ℂ) := by
      dsimp [a, b]
      push_cast
      ring
    rw [hfac, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
      ← sq, ← sq, Real.sq_sqrt hP.le]
    ring
  calc μπ.map (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k)
      = μπ.map ((fun x : ℝ ↦ x ^ 2) ∘ ((fun z : ℂ ↦ ‖a * z + b‖) ∘ fun α : Fin K → ℂ ↦ α k)) := by
          congr 1; ext α; exact hSNR_eq_norm α
    _ = ((μπ.map ((fun z : ℂ ↦ ‖a * z + b‖) ∘ fun α : Fin K → ℂ ↦ α k))).map
          (fun x : ℝ ↦ x ^ 2) :=
          (Measure.map_map (g := fun x : ℝ ↦ x ^ 2)
            (f := (fun z : ℂ ↦ ‖a * z + b‖) ∘ fun α : Fin K → ℂ ↦ α k)
            (by fun_prop) (by fun_prop)).symm
    _ = (((μπ.map (fun α ↦ α k)).map (fun z : ℂ ↦ ‖a * z + b‖))).map (fun x : ℝ ↦ x ^ 2) := by
          rw [← Measure.map_map (g := fun z : ℂ ↦ ‖a * z + b‖) (f := fun α : Fin K → ℂ ↦ α k)
            (by fun_prop) (measurable_pi_apply k)]
    _ = (TauCeti.Probability.noncentralChiMeasure 2 (‖c ()‖₊ / s.toNNReal) s).map
          (fun x : ℝ ↦ x ^ 2) := by
          rw [heval, hChi, hCre]
    _ = (TauCeti.Probability.noncentralChiSquaredMeasure 2
          (Real.toNNReal (2 * harqWeightRatio ρ δ k * Complex.normSq α₀))).map
          (fun u : ℝ ↦ (harqScale P σ ρ δ k / 2) * u) := by
          rw [hnc_sq, hδ_eq]
          congr 1; ext u; rw [hs_sq]

private theorem harqConditionalSNRPDF_eq_poisson_gamma_tsum_and_summable {K : ℕ} {P σ : Fin K → ℝ}
    {ρ : ℝ} {δ : ℕ} {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ)
    (T : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    Summable (fun l : ℕ ↦
      Real.exp (-(harqWeightRatio ρ δ k * T)) * (harqWeightRatio ρ δ k * T) ^ l /
        (l.factorial : ℝ) *
      gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x) ∧
    harqConditionalSNRPDF P σ ρ δ k T x =
      ∑' l : ℕ,
        Real.exp (-(harqWeightRatio ρ δ k * T)) * (harqWeightRatio ρ δ k * T) ^ l /
          (l.factorial : ℝ) *
        gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x := by
  have hΩ : 0 < harqScale P σ ρ δ k := harqScale_pos hP hσ hρ hδ
  have h1sub : 0 < 1 - harqCorrSq ρ δ k := one_sub_harqCorrSq_pos hρ hδ k
  have hPσ : P k * (σ k) ^ 2 ≠ 0 := mul_ne_zero hP.ne' (sq_pos_of_ne_zero hσ).ne'
  set y : ℝ := harqCorrSq ρ δ k * T * x / ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k)
  have hhas := (Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re 1 y).mul_left
    ((harqScale P σ ρ δ k)⁻¹ *
      Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k))
  simp only [Complex.ofReal_one] at hhas
  have hterm : ∀ l : ℕ,
      Real.exp (-(harqWeightRatio ρ δ k * T)) * (harqWeightRatio ρ δ k * T) ^ l /
          (l.factorial : ℝ) *
          gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x =
        (harqScale P σ ρ δ k)⁻¹ *
          Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k) *
          (y ^ l / ((l.factorial : ℝ) * Real.Gamma (1 + (l : ℝ)))) := by
    intro l
    have hGamma : Real.Gamma (1 + (l : ℝ)) = (l.factorial : ℝ) := by
      rw [add_comm (1 : ℝ), Real.Gamma_nat_eq_factorial]
    rw [hGamma]
    have hshape : (1 : ℝ) + (l : ℝ) = ((l + 1 : ℕ) : ℝ) := by push_cast; ring
    have hgamma := TauCeti.Probability.gammaPDFReal_nat_eq (k := l + 1) (by omega)
      (r := (harqScale P σ ρ δ k)⁻¹) hx
    rw [hshape, hgamma]
    simp only [Nat.add_sub_cancel]
    have hexp_split :
        Real.exp (-(x + P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T) / harqScale P σ ρ δ k) =
          Real.exp (-(harqWeightRatio ρ δ k * T)) *
            Real.exp (-((harqScale P σ ρ δ k)⁻¹ * x)) := by
      rw [← Real.exp_add]
      congr 1
      rw [harqWeightRatio_def, harqScale_def]
      field_simp [hPσ, h1sub.ne']
      ring
    have hy_eq : y = harqWeightRatio ρ δ k * T * (harqScale P σ ρ δ k)⁻¹ * x := by
      dsimp [y]
      rw [harqWeightRatio_def]
      field_simp [hΩ.ne', h1sub.ne']
    rw [hexp_split, hy_eq, pow_succ]
    have hfac : (l.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)
    field_simp [hΩ.ne', hfac]
    ring
  have hhas' := hhas.congr_fun hterm
  refine ⟨hhas'.summable, ?_⟩
  rw [harqConditionalSNRPDF_of_nonneg P σ ρ δ k T hx, hhas'.tsum_eq]

/-- Conditioned on `α₀ : ℂ`, the marginal pushforward law of `γ_k` decomposes as a Poisson-weighted
sum of Gamma measures `gammaMeasure (1 + l) (harqScale P σ ρ δ k)⁻¹`. -/
theorem harqSNR_cond_eq_sum_gammaMeasure {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqSNR P σ ρ δ α₀ α k) =
      Measure.sum fun l : ℕ ↦
        ENNReal.ofReal (Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
          (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ l / (l.factorial : ℝ)) •
          gammaMeasure (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ := by
  have hlaw := harqSNR_cond_hasLaw_noncentralChiSquared hP hσ hρ hδ α₀
  rw [hlaw.map_eq]
  have hΩ : 0 < harqScale P σ ρ δ k := harqScale_pos hP hσ hρ hδ
  have hc : 0 < harqScale P σ ρ δ k / 2 := half_pos hΩ
  set lam : ℝ≥0 := Real.toNNReal (2 * harqWeightRatio ρ δ k * Complex.normSq α₀)
  have hnc := TauCeti.Probability.noncentralChiSquaredMeasure_eq_sum
    (by norm_num : (0 : ℝ) ≤ 2) lam
  rw [hnc, Measure.map_sum (f := fun u : ℝ ↦ harqScale P σ ρ δ k / 2 * u)
    (measurable_const_mul (harqScale P σ ρ δ k / 2)).aemeasurable]
  congr 1
  funext l
  rw [Measure.map_smul _ (measurable_const_mul (harqScale P σ ρ δ k / 2)).aemeasurable,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure (by positivity),
    TauCeti.Probability.gammaMeasure_map_const_mul hc]
  have hlam : ((lam / 2 : ℝ≥0) : ℝ) = harqWeightRatio ρ δ k * Complex.normSq α₀ := by
    have hnn : 0 ≤ 2 * harqWeightRatio ρ δ k * Complex.normSq α₀ :=
      mul_nonneg (mul_nonneg zero_le_two (harqWeightRatio_nonneg hρ hδ k))
        (Complex.normSq_nonneg α₀)
    simp only [lam, NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal _ hnn]
    ring
  rw [ProbabilityTheory.poissonMeasure_singleton, hlam]
  have hshape : (2 + 2 * (l : ℝ)) / 2 = 1 + (l : ℝ) := by ring
  have hrate : (1 / 2 : ℝ) / (harqScale P σ ρ δ k / 2) = (harqScale P σ ρ δ k)⁻¹ := by
    field_simp [hΩ.ne']
  rw [hshape, hrate]

/-- Conditioned on `α₀ : ℂ`, the marginal pushforward law of `γ_k` has Lebesgue density
`harqConditionalSNRPDF P σ ρ δ k (Complex.normSq α₀)`. -/
theorem harqSNR_cond_eq_withDensity {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqSNR P σ ρ δ α₀ α k) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (harqConditionalSNRPDF P σ ρ δ k (Complex.normSq α₀) x)) := by
  rw [harqSNR_cond_eq_sum_gammaMeasure hP hσ hρ hδ α₀]
  have hΩ : 0 < harqScale P σ ρ δ k := harqScale_pos hP hσ hρ hδ
  have hq : 0 ≤ harqWeightRatio ρ δ k * Complex.normSq α₀ :=
    mul_nonneg (harqWeightRatio_nonneg hρ hδ k) (Complex.normSq_nonneg α₀)
  let w : ℕ → ℝ := fun l ↦ Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
    (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ l / (l.factorial : ℝ)
  have hw_nn : ∀ l : ℕ, 0 ≤ w l := fun l ↦ by
    dsimp [w]
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq l)) (Nat.cast_nonneg _)
  have hterm : ∀ l : ℕ,
      ENNReal.ofReal (w l) • gammaMeasure (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (w l * gammaPDFReal (1 +
            (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x)) := by
    intro l
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      ← MeasureTheory.withDensity_smul (ENNReal.ofReal (w l))
        ((measurable_gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹).ennreal_ofReal)]
    congr 1
    ext x
    simp only [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (hw_nn l)]
  have hsum : (Measure.sum fun l : ℕ ↦
      ENNReal.ofReal (Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
        (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ l / (l.factorial : ℝ)) •
        gammaMeasure (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹) =
      Measure.sum fun l : ℕ ↦
        volume.withDensity (fun x ↦ ENNReal.ofReal (w l *
          gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x)) := by
    congr 1
    funext l
    exact hterm l
  have hwd :
      (Measure.sum fun l : ℕ ↦ volume.withDensity fun x : ℝ ↦
        ENNReal.ofReal (w l * gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x)) =
      volume.withDensity (∑' l : ℕ, fun x : ℝ ↦
        ENNReal.ofReal (w l * gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x)) :=
    (MeasureTheory.withDensity_tsum (ι := ℕ) (μ := (volume : Measure ℝ))
      (f := fun l x ↦ ENNReal.ofReal
        (w l * gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x))
      fun l ↦ (measurable_const.mul
        (measurable_gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹)).ennreal_ofReal).symm
  rw [hsum, hwd]
  congr 1
  ext x
  rw [ENNReal.tsum_apply]
  rcases le_or_gt 0 x with hx | hx
  · obtain ⟨hsumm, htsum⟩ :=
      harqConditionalSNRPDF_eq_poisson_gamma_tsum_and_summable hP hσ hρ hδ (Complex.normSq α₀) hx
    rw [htsum]
    refine (ENNReal.ofReal_tsum_of_nonneg (fun l ↦ ?_) hsumm).symm
    exact mul_nonneg (hw_nn l)
      (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr hΩ) x)
  · rw [harqConditionalSNRPDF_of_neg P σ ρ δ k (Complex.normSq α₀) hx, ENNReal.ofReal_zero]
    have hzero : ∀ l : ℕ,
        ENNReal.ofReal (w l * gammaPDFReal (1 + (l : ℝ)) (harqScale P σ ρ δ k)⁻¹ x) = 0 := by
      intro l
      rw [ProbabilityTheory.gammaPDFReal, ite_eq_right (not_le.mpr hx), mul_zero,
        ENNReal.ofReal_zero]
    simp_rw [hzero]
    exact tsum_zero

/-- The conditional joint probability density function of the SNR vector `(γ_1, …, γ_K)` given
`T = |α₀|²`, equal to the product of the marginal conditional densities by conditional independence.
-/
def harqConditionalJointSNRPDF {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (T : ℝ)
    (x : Fin K → ℝ) : ℝ :=
  ∏ k : Fin K, harqConditionalSNRPDF P σ ρ δ k T (x k)

/-- Unfolds `harqConditionalJointSNRPDF`. -/
theorem harqConditionalJointSNRPDF_def {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ) (T : ℝ)
    (x : Fin K → ℝ) :
    harqConditionalJointSNRPDF P σ ρ δ T x =
      ∏ k : Fin K, harqConditionalSNRPDF P σ ρ δ k T (x k) := by
  rfl

private theorem harqConditionalSNRPDF_nonneg_aux {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    {k : Fin K} (hP : 0 < P k) (hσ : σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {T : ℝ} (hT : 0 ≤ T)
    (x : ℝ) :
    0 ≤ harqConditionalSNRPDF P σ ρ δ k T x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [harqConditionalSNRPDF_eq_poisson_gamma_tsum hP hσ hρ hδ T hx]
    refine tsum_nonneg fun l ↦ ?_
    have hΩ : 0 < harqScale P σ ρ δ k := harqScale_pos hP hσ hρ hδ
    have hq : 0 ≤ harqWeightRatio ρ δ k := harqWeightRatio_nonneg hρ hδ k
    have h1 : 0 ≤ Real.exp (-(harqWeightRatio ρ δ k * T)) *
        (harqWeightRatio ρ δ k * T) ^ l / (l.factorial : ℝ) := by positivity
    exact mul_nonneg h1 (gammaPDFReal_nonneg (by positivity) (inv_pos.mpr hΩ) x)
  · rw [harqConditionalSNRPDF_of_neg P σ ρ δ k T hx]

/-- The conditional joint SNR density `harqConditionalJointSNRPDF` is nonnegative everywhere. -/
theorem harqConditionalJointSNRPDF_nonneg {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) {T : ℝ} (hT : 0 ≤ T)
    (x : Fin K → ℝ) :
    0 ≤ harqConditionalJointSNRPDF P σ ρ δ T x := by
  rw [harqConditionalJointSNRPDF_def]
  exact Finset.prod_nonneg fun k _ ↦
    harqConditionalSNRPDF_nonneg_aux (hP k) (hσ k) hρ hδ hT (x k)

private theorem ennreal_prod_tsum_fin :
    ∀ {K : ℕ} (F : Fin K → ℕ → ℝ≥0∞),
      (∏ k : Fin K, ∑' n : ℕ, F k n) = ∑' l : Fin K → ℕ, ∏ k : Fin K, F k (l k)
  | 0, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (tsum_eq_single (fun _ ↦ 0) (f := fun _ : Fin 0 → ℕ ↦ (1 : ℝ≥0∞))
      fun b hb ↦ absurd (Subsingleton.elim b (fun _ ↦ 0)) hb).symm
  | m + 1, F => by
    rw [Fin.prod_univ_succ, ennreal_prod_tsum_fin (fun j ↦ F j.succ),
      ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod (f := fun n (l : Fin m → ℕ) ↦ F 0 n * ∏ k : Fin m, F k.succ (l k))]
    let e : (ℕ × (Fin m → ℕ)) ≃ (Fin (m + 1) → ℕ) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun l ↦ (l 0, fun j ↦ l j.succ)
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun l ↦ by
          ext i
          exact Fin.cases rfl (fun _ ↦ rfl) i }
    rw [← e.tsum_eq]
    congr 1
    ext p
    rw [Fin.prod_univ_succ]
    simp only [e, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ]

private theorem harqSNR_cond_joint_eq_pi_marginal {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ)
    (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqSNR P σ ρ δ α₀ α) =
      Measure.pi fun k : Fin K ↦
        (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
          (fun α ↦ harqSNR P σ ρ δ α₀ α k) := by
  let μπ : Measure (Fin K → ℂ) :=
    Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar
  have hpi : μπ.map (fun α ↦ harqSNR P σ ρ δ α₀ α) =
      Measure.pi fun k : Fin K ↦
        TauCeti.Probability.properComplexGaussianScalar.map (harqCondCoordSNR P σ ρ δ α₀ k) := by
    rw [harqSNR_eq_condCoord]
    exact Measure.pi_map_pi fun k ↦ (measurable_harqCondCoordSNR P σ ρ δ α₀ k).aemeasurable
  have hcoord : ∀ k : Fin K,
      TauCeti.Probability.properComplexGaussianScalar.map (harqCondCoordSNR P σ ρ δ α₀ k) =
        μπ.map (fun α ↦ harqSNR P σ ρ δ α₀ α k) := by
    intro k
    have heval : μπ.map (fun α : Fin K → ℂ ↦ α k) =
        TauCeti.Probability.properComplexGaussianScalar :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin K ↦
        TauCeti.Probability.properComplexGaussianScalar) k).map_eq
    rw [← heval, Measure.map_map (g := harqCondCoordSNR P σ ρ δ α₀ k)
      (f := fun α : Fin K → ℂ ↦ α k) (measurable_harqCondCoordSNR P σ ρ δ α₀ k)
      (measurable_pi_apply k)]
    congr 1
    ext α
    exact (harqSNR_eq P σ ρ δ α₀ α k).symm
  rw [hpi]
  congr 1
  funext k
  exact hcoord k

private theorem harqSNR_cond_joint_box {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ)
    (s : Fin K → Set ℝ) (hs : ∀ k, MeasurableSet (s k)) :
    (Measure.sum fun l : Fin K → ℕ ↦
        ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
          harqGammaProdMeasure (harqScale P σ ρ δ) l) (Set.univ.pi s) =
      ∏ k : Fin K,
        ((Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
          (fun α ↦ harqSNR P σ ρ δ α₀ α k)) (s k) := by
  have hΩ : ∀ k : Fin K, 0 < harqScale P σ ρ δ k :=
    fun k ↦ harqScale_pos (hP k) (hσ k) hρ hδ
  have hpiGamma : ∀ l : Fin K → ℕ,
      IsProbabilityMeasure (harqGammaProdMeasure (harqScale P σ ρ δ) l) :=
    fun l ↦ isProbabilityMeasure_harqGammaProdMeasure hΩ l
  have hw_nn : ∀ (k : Fin K) (n : ℕ),
      0 ≤ Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
        (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ n / (n.factorial : ℝ) := by
    intro k n
    have hq : 0 ≤ harqWeightRatio ρ δ k * Complex.normSq α₀ :=
      mul_nonneg (harqWeightRatio_nonneg hρ hδ k) (Complex.normSq_nonneg α₀)
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hq n)) (Nat.cast_nonneg _)
  rw [Measure.sum_apply _ (MeasurableSet.univ_pi hs)]
  have hLHS : ∀ l : Fin K → ℕ,
      (ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
        harqGammaProdMeasure (harqScale P σ ρ δ) l) (Set.univ.pi s) =
      ∏ k : Fin K,
        (ENNReal.ofReal (Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
          (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ (l k) / ((l k).factorial : ℝ)) *
          gammaMeasure (1 + (l k : ℝ)) (harqScale P σ ρ δ k)⁻¹ (s k)) := by
    intro l
    rw [smul_apply, smul_eq_mul, harqGammaProdMeasure_def, Measure.pi_pi,
      harqCondWeight_eq_prod, ENNReal.ofReal_prod_of_nonneg fun k _ ↦ hw_nn k (l k),
      Finset.prod_mul_distrib]
  have hsum : (∑' l : Fin K → ℕ,
      (ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
        harqGammaProdMeasure (harqScale P σ ρ δ) l) (Set.univ.pi s)) =
      ∑' l : Fin K → ℕ, ∏ k : Fin K,
        (ENNReal.ofReal (Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
          (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ (l k) / ((l k).factorial : ℝ)) *
          gammaMeasure (1 + (l k : ℝ)) (harqScale P σ ρ δ k)⁻¹ (s k)) := by
    congr 1
    funext l
    exact hLHS l
  rw [hsum, ← ennreal_prod_tsum_fin (F := fun k n ↦
    ENNReal.ofReal (Real.exp (-(harqWeightRatio ρ δ k * Complex.normSq α₀)) *
      (harqWeightRatio ρ δ k * Complex.normSq α₀) ^ n / (n.factorial : ℝ)) *
      gammaMeasure (1 + (n : ℝ)) (harqScale P σ ρ δ k)⁻¹ (s k))]
  congr 1
  ext k
  rw [harqSNR_cond_eq_sum_gammaMeasure (hP k) (hσ k) hρ hδ α₀, Measure.sum_apply _ (hs k)]
  simp only [smul_apply, smul_eq_mul]

/-- Conditioned on `α₀ : ℂ`, the joint distribution of `(γ_1, …, γ_K)` is the Poisson-weighted
mixture of product Gamma measures `harqGammaProdMeasure (harqScale P σ ρ δ) l` with weights
`harqCondWeight ρ δ (Complex.normSq α₀) l`. -/
theorem harqSNR_cond_joint_eq_sum {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqSNR P σ ρ δ α₀ α) =
      Measure.sum fun l : Fin K → ℕ ↦
        ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
          harqGammaProdMeasure (harqScale P σ ρ δ) l := by
  let μπ : Measure (Fin K → ℂ) :=
    Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar
  have hmarg : ∀ k : Fin K, IsProbabilityMeasure (μπ.map (fun α ↦ harqSNR P σ ρ δ α₀ α k)) := by
    intro k
    have hm : AEMeasurable (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k) μπ := by
      have hfun : (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k) =
          fun α ↦ harqCondCoordSNR P σ ρ δ α₀ k (α k) := by
        ext α; exact harqSNR_eq P σ ρ δ α₀ α k
      rw [hfun]
      exact ((measurable_harqCondCoordSNR P σ ρ δ α₀ k).comp (measurable_pi_apply k)).aemeasurable
    exact (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
  rw [harqSNR_cond_joint_eq_pi_marginal P σ ρ δ α₀]
  exact Measure.pi_eq fun s hs ↦ harqSNR_cond_joint_box hP hσ hρ hδ α₀ s hs

private theorem measurable_harqConditionalSNRPDF_aux (a b c d : ℝ) :
    Measurable fun x : ℝ ↦
      if 0 ≤ x then
        ENNReal.ofReal (a * Real.exp (-(x + b) / c) *
          (Complex.regularizedHGFun 0 {(1 : ℂ)} (((d * x : ℝ) : ℂ))).re)
      else 0 := by
  refine Measurable.ite measurableSet_Ici (Measurable.ennreal_ofReal ?_) measurable_const
  have hexp : Continuous fun x : ℝ ↦ a * Real.exp (-(x + b) / c) :=
    continuous_const.mul
      (Real.continuous_exp.comp ((continuous_id.add continuous_const).neg.div_const c))
  have h1 : Continuous fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(1 : ℂ)} (y : ℂ)).re := by
    have h0 := Complex.continuous_regularizedHGFun_zero_singleton_ofReal_re.comp
      (continuous_const.prodMk continuous_id : Continuous fun y : ℝ ↦ ((1 : ℝ), y))
    dsimp only [Function.comp_def] at h0
    simpa only [Complex.ofReal_one] using h0
  have hhgf : Continuous fun x : ℝ ↦
      (Complex.regularizedHGFun 0 {(1 : ℂ)} (((d * x : ℝ) : ℂ))).re :=
    h1.comp (continuous_const.mul continuous_id)
  exact (hexp.mul hhgf).measurable

private theorem measurable_harqConditionalSNRPDF_ennreal {K : ℕ} (P σ : Fin K → ℝ) (ρ : ℝ) (δ : ℕ)
    (k : Fin K) (T : ℝ) :
    Measurable fun x : ℝ ↦ ENNReal.ofReal (harqConditionalSNRPDF P σ ρ δ k T x) := by
  let a : ℝ := (harqScale P σ ρ δ k)⁻¹
  let b : ℝ := P k * (σ k) ^ 2 * harqCorrSq ρ δ k * T
  let c : ℝ := harqScale P σ ρ δ k
  let d : ℝ := harqCorrSq ρ δ k * T / ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k)
  have hfun : (fun x : ℝ ↦ ENNReal.ofReal (harqConditionalSNRPDF P σ ρ δ k T x)) =
      fun x ↦ if 0 ≤ x then
        ENNReal.ofReal (a * Real.exp (-(x + b) / c) *
          (Complex.regularizedHGFun 0 {(1 : ℂ)} (((d * x : ℝ) : ℂ))).re)
      else 0 := by
    ext x
    rw [harqConditionalSNRPDF_def]
    split_ifs
    · congr 2
      have harg : harqCorrSq ρ δ k * T * x / ((1 - harqCorrSq ρ δ k) * harqScale P σ ρ δ k) =
          d * x := by
        dsimp [d]
        ring
      rw [harg]
    · simp only [ENNReal.ofReal_zero]
  rw [hfun]
  exact measurable_harqConditionalSNRPDF_aux a b c d

/-- Conditioned on `α₀ : ℂ`, the joint law of `(γ_1, …, γ_K)` has Lebesgue density
`harqConditionalJointSNRPDF P σ ρ δ (Complex.normSq α₀)`. -/
theorem harqSNR_cond_joint_eq_withDensity {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqSNR P σ ρ δ α₀ α) =
      volume.withDensity
        (fun x ↦ ENNReal.ofReal (harqConditionalJointSNRPDF P σ ρ δ (Complex.normSq α₀) x)) := by
  have hmarg : ∀ k : Fin K,
      (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
          (fun α ↦ harqSNR P σ ρ δ α₀ α k) =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (harqConditionalSNRPDF P σ ρ δ k (Complex.normSq α₀) x)) :=
    fun k ↦ harqSNR_cond_eq_withDensity (hP k) (hσ k) hρ hδ α₀
  have hfin : ∀ k : Fin K, IsFiniteMeasure (volume.withDensity
      (fun x : ℝ ↦ ENNReal.ofReal (harqConditionalSNRPDF P σ ρ δ k (Complex.normSq α₀) x))) := by
    intro k
    rw [← hmarg k]
    have hm : AEMeasurable (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k)
        (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar) := by
      have hfun : (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α k) =
          fun α ↦ harqCondCoordSNR P σ ρ δ α₀ k (α k) := by
        ext α; exact harqSNR_eq P σ ρ δ α₀ α k
      rw [hfun]
      exact ((measurable_harqCondCoordSNR P σ ρ δ α₀ k).comp (measurable_pi_apply k)).aemeasurable
    have hprob := (Measure.isProbabilityMeasure_map_iff hm).mpr inferInstance
    infer_instance
  rw [harqSNR_cond_joint_eq_pi_marginal P σ ρ δ α₀]
  simp_rw [hmarg]
  rw [TauCeti.pi_withDensity (fun _ : Fin K ↦ (volume : Measure ℝ))
    fun k ↦ measurable_harqConditionalSNRPDF_ennreal P σ ρ δ k (Complex.normSq α₀)]
  congr 1
  ext x
  rw [harqConditionalJointSNRPDF_def,
    ENNReal.ofReal_prod_of_nonneg fun k _ ↦
      harqConditionalSNRPDF_nonneg_aux (hP k) (hσ k) hρ hδ (Complex.normSq_nonneg α₀) (x k)]

/-- Conditioned on `α₀ : ℂ`, the law of the shifted-SNR product gain `G = ∏ k, (1 + γ_k)` equals
the Poisson-weighted mixture of the pushforward product Gamma laws under `harqProductGain`. -/
theorem harqProductGain_cond_eq_sum {K : ℕ} {P σ : Fin K → ℝ} {ρ : ℝ} {δ : ℕ}
    (hP : ∀ k, 0 < P k) (hσ : ∀ k, σ k ≠ 0) (hρ : |ρ| < 1) (hδ : 1 ≤ δ) (α₀ : ℂ) :
    (Measure.pi fun _ : Fin K ↦ TauCeti.Probability.properComplexGaussianScalar).map
        (fun α ↦ harqProductGain (harqSNR P σ ρ δ α₀ α)) =
      Measure.sum fun l : Fin K → ℕ ↦
        ENNReal.ofReal (harqCondWeight ρ δ (Complex.normSq α₀) l) •
          (harqGammaProdMeasure (harqScale P σ ρ δ) l).map harqProductGain := by
  have hcomp : (fun α : Fin K → ℂ ↦ harqProductGain (harqSNR P σ ρ δ α₀ α)) =
      harqProductGain ∘ (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α) := rfl
  have hm_snr : Measurable (fun α : Fin K → ℂ ↦ harqSNR P σ ρ δ α₀ α) := by
    rw [harqSNR_eq_condCoord]
    exact measurable_pi_iff.mpr fun k ↦
      (measurable_harqCondCoordSNR P σ ρ δ α₀ k).comp (measurable_pi_apply k)
  rw [hcomp, ← Measure.map_map measurable_harqProductGain hm_snr,
    harqSNR_cond_joint_eq_sum hP hσ hρ hδ α₀,
    Measure.map_sum (f := harqProductGain) measurable_harqProductGain.aemeasurable]
  congr 1
  funext l
  rw [Measure.map_smul _ measurable_harqProductGain.aemeasurable]

end Papers.arxiv_2209_12975
