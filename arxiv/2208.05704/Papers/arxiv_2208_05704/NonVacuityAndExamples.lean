module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufei Bo, Yiheng Duan, Shuo Shao, Meixia
   Tao, "Learning Based Joint Coding-Modulation for Digital Semantic Communication Systems",
   arXiv:2208.05704 (v1), https://arxiv.org/abs/2208.05704. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import Papers.arxiv_2208_05704.Defs
public import Papers.arxiv_2208_05704.GumbelMax
public import Papers.arxiv_2208_05704.ImageLoss
public import Papers.arxiv_2208_05704.VariationalBound
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo

/-!
# Intended-Domain Non-Vacuity Witnesses and Concrete Specializations

This module provides concrete, non-degenerate instances verifying that the hypotheses of
Lemma 1 (`variational_lower_bound_lemma`), Theorem 1 (`vilb_theorem` and
`vilb_bpsk_awgn_theorem`), Corollary 1 (`gaussian_refCrossEntropy_eq_mse`,
`categorical_refCrossEntropy_eq_sum`, `image_vilb_population_bound`), the sharp empirical-limit
repair (`image_vilb_empirical_limit_bound`, `mse_lln_limit_ne_mean_mse`), Gumbel-max random
coding (`map_gumbelMaxCodeword_eq_bpskEncoderPMF`), and vector-parameter Gumbel-Softmax
gradient reparameterization (`gradient_integral_gumbelSoftmax_eq`,
`gradient_integral_gumbelSoftmax_eq_integral_gradient`, `tendsto_integral_gumbelSoftmax_zero`)
are jointly satisfiable:

- Explicit evaluation of `bpskEncoderPMF` and `gumbelMaxCodeword` for a 2-bit BPSK encoder with
  unequal symbol probabilities `(1/4, 3/4)`.
- Explicit evaluation of `gaussian_refCrossEntropy_eq_mse` on `R^2` (`m = 2`) with distinct
  posterior and decoder means, and of `categorical_refCrossEntropy_eq_sum` and
  `categorical_refCrossEntropy_eq_toReal_pmfCrossEntropy` on `Fin 2`.
- Verification of the `m`-dimensional isotropic Gaussian normalizing factor `sigma_1^m` in
  Eq. (15) (`conference_101719.tex:268`) for `m = 2, sigma_1 = 2`.
- Joint satisfiability of all hypotheses of `variational_lower_bound_lemma`, `vilb_theorem`, and
  `vilb_bpsk_awgn_theorem` on a coupled source `(S, X)` on `Fin 2 x Fin 2`, non-trivial BPSK
  encoder `bpskEncoderKernel`, and both discrete symmetric and continuous AWGN channels
  `bpskAwgnChannel 2 1`.
- Joint satisfiability of `image_vilb_population_bound` and `image_vilb_empirical_limit_bound` on
  a correlated logistic-Gaussian image model `(S, X)` on `Fin 2 x (Fin 2 -> R)` with BPSK
  encoder `bpskEncoderKernel`, together with an explicit witness for `mse_lln_limit_ne_mean_mse`.
- Joint satisfiability of `hasGradientAt_integral_gumbelSoftmax`,
  `gradient_integral_gumbelSoftmax_eq`, `gradient_integral_gumbelSoftmax_eq_integral_gradient`,
  and `tendsto_integral_gumbelSoftmax_zero` for a 2D vector parameter
  `theta : EuclideanSpace R (Fin 2)` and logistic BPSK encoder probabilities.

## Main declarations

- `Papers.arxiv_2208_05704.exampleBpskEncoder_eval`: explicit PMF and Gumbel-max law for a
  2-symbol BPSK encoder with probabilities `(1/4, 3/4)`.
- `Papers.arxiv_2208_05704.exampleGaussianCrossEntropy_r2`: explicit cross-entropy evaluation
  on `R^2` illustrating Eq. (15).
- `Papers.arxiv_2208_05704.exampleCategoricalCrossEntropy_fin2` /
  `exampleCategoricalCrossEntropy_pmf_fin2`: explicit categorical cross-entropy evaluation and
  PMF cross-entropy agreement on `Fin 2`.
- `Papers.arxiv_2208_05704.gaussian_normalizing_exponent_check`: verification via
  `integral_isoGaussianPDFReal_eq_one` and `gaussian_unscaled_density_integral_eq` that the
  `m`-dimensional isotropic Gaussian density integrates to `1` while omitting `m` yields `2`.
- `Papers.arxiv_2208_05704.example_vilb_nonvacuous`: joint non-vacuity witness for Lemma 1
  (`variational_lower_bound_lemma`) and Theorem 1 (`vilb_theorem`).
- `Papers.arxiv_2208_05704.example_vilb_bpsk_awgn_nonvacuous`: joint non-vacuity witness for
  `vilb_bpsk_awgn_theorem` with `bpskEncoderKernel` and continuous `bpskAwgnChannel 2 1`.
- `Papers.arxiv_2208_05704.example_image_vilb_nonvacuous`: joint non-vacuity witness for
  `image_vilb_population_bound` and `image_vilb_empirical_limit_bound`.
- `Papers.arxiv_2208_05704.example_mse_lln_gap_witness`: concrete witness for
  `mse_lln_limit_ne_mean_mse` and `expected_sample_mse_eq` at `m = 2, sigma_1 = 2`.
- `Papers.arxiv_2208_05704.example_gumbelSoftmax_gradient_nonvacuous`: joint non-vacuity witness
  for vector-parameter Gumbel-Softmax gradient reparameterization on `EuclideanSpace R (Fin 2)`.

## Source correspondence

- `conference_101719.tex` Section III-A, Section III-B (Corollary 1, Eq. (15)),
  and Section III-C.

## Formalization Notes

- See `README.md#formalization-notes` regarding the normalizing constant exponent `sigma_1^m`
  in Eq. (15) and the empirical MSE strong-law limit in Corollary 1.
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory InformationTheory Filter

namespace Papers.arxiv_2208_05704

section PrivateWitnessHelpers

private lemma mutualInfoRV_ne_top_of_finite_left {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    [Finite α] [MeasurableSingletonClass α]
    (P : Measure Ω) [IsProbabilityMeasure P]
    {U : Ω → α} {V : Ω → β} (hU : Measurable U) (hV : Measurable V) :
    mutualInfoRV U V P ≠ ∞ := by
  have : IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω)) :=
    inferInstanceAs (IsProbabilityMeasure (P.map fun ω ↦ (U ω, V ω)))
  have : IsFiniteMeasure (P.map fun ω ↦ (V ω, U ω)) :=
    inferInstanceAs (IsFiniteMeasure (P.map fun ω ↦ (V ω, U ω)))
  have hswap : (P.map fun ω ↦ (U ω, V ω)).map Prod.swap = P.map fun ω ↦ (V ω, U ω) := by
    rw [Measure.map_map measurable_swap (hU.prodMk hV)]
    rfl
  rw [mutualInfoRV_def, ← mutualInfo_swap, hswap]
  exact mutualInfo_ne_top_of_finite_right _

private lemma ac_count_fin {M : ℕ} (ν : Measure (Fin M)) :
    ν ≪ (Measure.count : Measure (Fin M)) := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hcs ↦ ?_
  rw [Measure.count_eq_zero_iff] at hcs
  simp [hcs]

private lemma ac_uniformFintype_fin {M : ℕ} [NeZero M] (ν : Measure (Fin M)) :
    ν ≪ (PMF.uniformFintype (Fin M)).toMeasure := by
  refine Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ ?_
  have hemp : s = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hpos : (0 : ℝ≥0∞) < (PMF.uniformFintype (Fin M)).toMeasure {x} := by
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton x),
        PMF.uniformFintype_apply]
      simp
    exact hpos.ne' (measure_mono_null (Set.singleton_subset_iff.mpr hx) hqs)
  simp [hemp]

private lemma integrable_log_rnDeriv_const_uniformFintype {α : Type*} [MeasurableSpace α]
    (μ : Measure (α × Fin 2)) [IsFiniteMeasure μ] :
    Integrable (fun r : α × Fin 2 ↦
      Real.log (((Kernel.const α (PMF.uniformFintype (Fin 2)).toMeasure r.1).rnDeriv
        Measure.count r.2).toReal)) μ := by
  have h_eq :
      (fun r : α × Fin 2 ↦
        Real.log (((Kernel.const α (PMF.uniformFintype (Fin 2)).toMeasure r.1).rnDeriv
          Measure.count r.2).toReal)) =
        fun _ ↦ -Real.log 2 := by
    ext r
    rw [Kernel.const_apply,
      Measure.rnDeriv_eq_measure_singleton_div (μ := (PMF.uniformFintype (Fin 2)).toMeasure)
        (ν := Measure.count) (by simp) (by simp),
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton r.2),
      PMF.uniformFintype_apply, Fintype.card_fin]
    simp [Real.log_inv]
  rw [h_eq]
  exact integrable_const _

private lemma integrable_llr_isoGaussianMeasure {m : ℕ} (μ₁ μ₂ : Fin m → ℝ)
    {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) :
    Integrable (llr (isoGaussianMeasure m μ₂ (stdSqNNReal σ₂)) volume)
      (isoGaussianMeasure m μ₁ (stdSqNNReal σ₁)) := by
  have hv₁ : stdSqNNReal σ₁ ≠ 0 := stdSqNNReal_ne_zero hσ₁.ne'
  have hv₂ : stdSqNNReal σ₂ ≠ 0 := stdSqNNReal_ne_zero hσ₂.ne'
  have hae : llr (isoGaussianMeasure m μ₂ (stdSqNNReal σ₂)) volume =ᵐ[
        isoGaussianMeasure m μ₁ (stdSqNNReal σ₁)]
      fun x ↦ -(m : ℝ) / 2 * Real.log (2 * Real.pi) - (m : ℝ) * Real.log σ₂ -
        (1 / (2 * σ₂ ^ 2)) * ∑ i : Fin m, (x i - μ₂ i) ^ 2 := by
    filter_upwards [rnDeriv_isoGaussianMeasure_ae m μ₁ μ₂ hv₁ hv₂] with x hx
    dsimp only [llr_def]
    rw [hx, toReal_isoGaussianPDF, log_isoGaussianPDFReal_eq μ₂ hσ₂ x]
  refine (integrable_congr hae.symm).mp ?_
  exact (integrable_const _).sub
    ((integrable_sum_sq_isoGaussianMeasure m μ₁ μ₂ (stdSqNNReal σ₁)).const_mul _)

private lemma map_jointSystemMeasure_const_channel
    {𝒮 𝒳 𝒵 𝒵hat α : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    [MeasurableSpace α]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (ν_Zhat : Measure 𝒵hat) [IsProbabilityMeasure ν_Zhat]
    {f : 𝒮 × 𝒳 → α} (hf : Measurable f) :
    (jointSystemMeasure P_SX κ_en (Kernel.const 𝒵 ν_Zhat)).map (fun ω ↦ (ω.2.2, f ω.1)) =
      ν_Zhat.prod (P_SX.map f) := by
  let κ_ch : Kernel 𝒵 𝒵hat := Kernel.const 𝒵 ν_Zhat
  have hmap_meas : Measurable (fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ (ω.2.2, f ω.1)) :=
    measurable_snd.snd.prodMk (hf.comp measurable_fst)
  have : IsProbabilityMeasure ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, f ω.1))) :=
    inferInstanceAs (IsProbabilityMeasure ((jointSystemMeasure P_SX κ_en κ_ch).map _))
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply hmap_meas (hs.prod ht), Measure.prod_prod, Measure.map_apply hf ht,
    jointSystemMeasure_def, Measure.compProd_apply ((hs.prod ht).preimage hmap_meas)]
  have hinner : ∀ sx : 𝒮 × 𝒳,
      (κ_en ⊗ₖ ((Kernel.const 𝒵 ν_Zhat).comap Prod.snd measurable_snd)) sx.2
          (Prod.mk sx ⁻¹' ((fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ (ω.2.2, f ω.1)) ⁻¹' (s ×ˢ t))) =
        (f ⁻¹' t).indicator (fun _ ↦ ν_Zhat s) sx := by
    intro sx
    by_cases hsx : f sx ∈ t
    · have hpre : Prod.mk sx ⁻¹'
          ((fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ (ω.2.2, f ω.1)) ⁻¹' (s ×ˢ t)) = Set.univ ×ˢ s := by
        ext ⟨z, zhat⟩
        simp [hsx]
      rw [hpre, Set.indicator_of_mem (Set.mem_preimage.mpr hsx),
        Kernel.compProd_apply (MeasurableSet.univ.prod hs)]
      simp_rw [Kernel.comap_apply]
      have hpre2 : ∀ z : 𝒵, Prod.mk z ⁻¹' (Set.univ ×ˢ s) = s := fun _ ↦ by ext zhat; simp
      simp_rw [hpre2]
      change ∫⁻ _z, ν_Zhat s ∂κ_en sx.2 = ν_Zhat s
      rw [lintegral_const, measure_univ, mul_one]
    · have hpre : Prod.mk sx ⁻¹'
          ((fun ω : (𝒮 × 𝒳) × (𝒵 × 𝒵hat) ↦ (ω.2.2, f ω.1)) ⁻¹' (s ×ˢ t)) = ∅ := by
        ext ⟨z, zhat⟩
        simp [hsx]
      rw [hpre, measure_empty, Set.indicator_of_notMem (Set.mem_preimage.not.mpr hsx)]
  simp_rw [Kernel.comap_apply]
  refine (lintegral_congr hinner).trans ?_
  rw [lintegral_indicator_const (hf ht)]

private lemma channelOutputMarginal_const_channel
    {𝒮 𝒳 𝒵 𝒵hat : Type*}
    [MeasurableSpace 𝒮] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒵hat]
    (P_SX : Measure (𝒮 × 𝒳)) [IsProbabilityMeasure P_SX]
    (κ_en : Kernel 𝒳 𝒵) [IsMarkovKernel κ_en]
    (ν_Zhat : Measure 𝒵hat) [IsProbabilityMeasure ν_Zhat] :
    channelOutputMarginal P_SX κ_en (Kernel.const 𝒵 ν_Zhat) = ν_Zhat := by
  have hmap := map_jointSystemMeasure_const_channel P_SX κ_en ν_Zhat
    (f := fun _ : 𝒮 × 𝒳 ↦ (0 : Fin 1)) measurable_const
  have hfst :
      ((jointSystemMeasure P_SX κ_en (Kernel.const 𝒵 ν_Zhat)).map
        (fun ω ↦ (ω.2.2, (0 : Fin 1)))).fst =
        channelOutputMarginal P_SX κ_en (Kernel.const 𝒵 ν_Zhat) := by
    rw [Measure.fst, Measure.map_map measurable_fst
      (measurable_snd.snd.prodMk measurable_const)]
    rfl
  rw [← hfst, hmap, Measure.fst_prod]

private noncomputable def bernFin2PMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (Fin 2) :=
  PMF.ofFintype (![ENNReal.ofReal (1 - p), ENNReal.ofReal p]) <| by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr hp1) hp0]
    norm_num

private lemma bernFin2PMF_apply (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : Fin 2) :
    bernFin2PMF p hp0 hp1 s = (![ENNReal.ofReal (1 - p), ENNReal.ofReal p] : Fin 2 → ℝ≥0∞) s := by
  simp [bernFin2PMF]

end PrivateWitnessHelpers

section ConcreteExamples

/-- Two-symbol BPSK probability vector `(1/4, 3/4)` in `[0, 1]^2`. -/
@[expose] noncomputable def sampleBpskProbs : Fin 2 → ℝ := ![1 / 4, 3 / 4]

/-- Definitional unfolding of `sampleBpskProbs`. -/
lemma sampleBpskProbs_def : sampleBpskProbs = ![1 / 4, 3 / 4] := rfl

lemma sampleBpskProbs_nonneg (i : Fin 2) : 0 ≤ sampleBpskProbs i := by
  fin_cases i
  · simp [sampleBpskProbs]
  · simp [sampleBpskProbs]; norm_num

lemma sampleBpskProbs_le_one (i : Fin 2) : sampleBpskProbs i ≤ 1 := by
  fin_cases i <;> simp [sampleBpskProbs] <;> norm_num

/-- Explicit evaluation of `bpskEncoderPMF` and its exact Gumbel-max realization on the
non-degenerate 2-symbol BPSK probability vector `(1/4, 3/4)`. -/
theorem exampleBpskEncoder_eval :
    let z_pm : Fin 2 → Bool := ![true, false]
    bpskEncoderPMF sampleBpskProbs sampleBpskProbs_nonneg sampleBpskProbs_le_one z_pm =
        ENNReal.ofReal (1 / 16) ∧
      (gumbelPairPiMeasure 2).map (gumbelMaxCodeword sampleBpskProbs) =
        (bpskEncoderPMF sampleBpskProbs sampleBpskProbs_nonneg
          sampleBpskProbs_le_one).toMeasure := by
  refine ⟨?_, map_gumbelMaxCodeword_eq_bpskEncoderPMF sampleBpskProbs
    sampleBpskProbs_nonneg sampleBpskProbs_le_one⟩
  rw [bpskEncoderPMF_apply, bpskJointWeight_def, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, bpskCoordFactor_true,
    bpskCoordFactor_false, sampleBpskProbs]
  norm_num

/-- Explicit closed-form cross-entropy on `R^2` (`m = 2`) for `N((1, 0), I_2)` against
`N((0, 0), I_2)`, illustrating Eq. (15). -/
theorem exampleGaussianCrossEntropy_r2 :
    let μ : Fin 2 → ℝ := ![1, 0]
    let μ_hat : Fin 2 → ℝ := ![0, 0]
    refCrossEntropy volume (isoGaussianMeasure 2 μ (stdSqNNReal 1))
        (isoGaussianMeasure 2 μ_hat (stdSqNNReal 1)) =
      Real.log (2 * Real.pi) + 3 / 2 := by
  intro μ μ_hat
  have h := @gaussian_refCrossEntropy_eq_mse 2 μ μ_hat 1 1 zero_lt_one zero_lt_one
  rw [h, Fin.sum_univ_two]
  simp only [μ, μ_hat, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Real.log_one]
  ring

/-- Explicit categorical semantic cross-entropy for `M = 2` classes with posterior `(3/4, 1/4)`
and uniform decoder `PMF.uniformFintype (Fin 2)`. -/
theorem exampleCategoricalCrossEntropy_fin2 :
    let p : PMF (Fin 2) := PMF.ofFintype (![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]) (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    let q : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
    refCrossEntropy Measure.count p.toMeasure q.toMeasure = Real.log 2 := by
  intro p q
  rw [categorical_refCrossEntropy_eq_sum p q, Fin.sum_univ_two]
  have hp0 : (p 0).toReal = 3 / 4 := by simp [p]; norm_num
  have hp1 : (p 1).toReal = 1 / 4 := by simp [p]
  have hq0 : (q 0).toReal = 1 / 2 := by simp [q]
  have hq1 : (q 1).toReal = 1 / 2 := by simp [q]
  rw [hp0, hp1, hq0, hq1, show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  ring

/-- Verification that counting-measure `refCrossEntropy` agrees with `(pmfCrossEntropy p q).toReal`
on `Fin 2` via `categorical_refCrossEntropy_eq_toReal_pmfCrossEntropy`. -/
theorem exampleCategoricalCrossEntropy_pmf_fin2 :
    let p : PMF (Fin 2) := PMF.ofFintype (![ENNReal.ofReal (3 / 4), ENNReal.ofReal (1 / 4)]) (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num)
    let q : PMF (Fin 2) := PMF.uniformFintype (Fin 2)
    refCrossEntropy Measure.count p.toMeasure q.toMeasure = (pmfCrossEntropy p q).toReal ∧
      (pmfCrossEntropy p q).toReal = Real.log 2 := by
  intro p q
  have hsub : p.support ⊆ q.support := by
    intro x _
    simp [q]
  have hpmf := categorical_refCrossEntropy_eq_toReal_pmfCrossEntropy p q hsub
  exact ⟨hpmf, hpmf.symm.trans exampleCategoricalCrossEntropy_fin2⟩

/-- Verification of the `m`-dimensional isotropic Gaussian normalizing denominator `sigma_1^m`
in Eq. (15) (`conference_101719.tex:268`): for `m = 2` and `sigma_1 = 2`, integrating the properly
normalized density `(2*pi)^(-m/2) * sigma_1^(-m) * exp(-||x - mu||^2 / (2*sigma_1^2))` over `R^2`
yields `1`, whereas omitting the exponent `m` on `sigma_1` yields `sigma_1 = 2`. -/
theorem gaussian_normalizing_exponent_check (μ : Fin 2 → ℝ) :
    (∫ x : Fin 2 → ℝ, isoGaussianPDFReal 2 μ (stdSqNNReal 2) x) = 1 ∧
      (∫ x : Fin 2 → ℝ, (2 : ℝ) * isoGaussianPDFReal 2 μ (stdSqNNReal 2) x) = 2 := by
  refine ⟨integral_isoGaussianPDFReal_eq_one 2 μ (stdSqNNReal_ne_zero (by norm_num)), ?_⟩
  have h_eq :
      (fun x : Fin 2 → ℝ ↦ (2 : ℝ) * isoGaussianPDFReal 2 μ (stdSqNNReal 2) x) =
        fun x ↦ ((2 * Real.pi) ^ ((2 : ℝ) / 2) * (2 : ℝ))⁻¹ *
          Real.exp (-(∑ i : Fin 2, (x i - μ i) ^ 2) / (2 * (2 : ℝ) ^ 2)) := by
    ext x
    rw [isoGaussianPDFReal_eq_inv_pow_mul_exp, coe_stdSqNNReal]
    have hsq : Real.sqrt (2 * Real.pi * (2 : ℝ) ^ 2) ^ 2 = 2 * Real.pi * 4 := by
      rw [Real.sq_sqrt (by positivity)]
      ring
    rw [hsq, show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]
    ring
  rw [h_eq]
  simpa using
    gaussian_unscaled_density_integral_eq (by decide : 1 ≤ 2) μ (by norm_num : (0 : ℝ) < 2)

/-- Joint non-vacuity witness for Lemma 1 (`variational_lower_bound_lemma`) and Theorem 1
(`vilb_theorem`): a concrete correlated source `P_SX` on `Fin 2 x Fin 2`, non-trivial BPSK
encoder `bpskEncoderKernel` (`n = 2`), uniform channel kernel on `Fin 2 → Bool`,
and uniform categorical decoders `q_S`, `q_X` jointly satisfy every hypothesis of
`variational_lower_bound_lemma` and `vilb_theorem`. -/
theorem example_vilb_nonvacuous :
    let P_SX : Measure (Fin 2 × Fin 2) :=
      (PMF.ofFintype
        (fun sx : Fin 2 × Fin 2 ↦
          if sx.1 = sx.2 then ENNReal.ofReal (3 / 8) else ENNReal.ofReal (1 / 8))
        (by
          rw [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]
          norm_num
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num)).toMeasure
    let p : Fin 2 → Fin 2 → ℝ := fun x ↦ if x = 0 then ![1 / 4, 3 / 4] else ![3 / 4, 1 / 4]
    have hp_meas : Measurable p := measurable_of_finite p
    have hp0 : ∀ x i, 0 ≤ p x i := fun x i ↦ by
      fin_cases x <;> fin_cases i <;> simp [p] <;> norm_num
    have hp1 : ∀ x i, p x i ≤ 1 := fun x i ↦ by
      fin_cases x <;> fin_cases i <;> simp [p] <;> norm_num
    let κ_en := bpskEncoderKernel p hp_meas hp0 hp1
    let κ_ch : Kernel (Fin 2 → Bool) (Fin 2 → Bool) :=
      Kernel.const (Fin 2 → Bool) (PMF.uniformFintype (Fin 2 → Bool)).toMeasure
    let q_S : Kernel (Fin 2 → Bool) (Fin 2) :=
      Kernel.const (Fin 2 → Bool) (PMF.uniformFintype (Fin 2)).toMeasure
    let q_X : Kernel (Fin 2 → Bool) (Fin 2) :=
      Kernel.const (Fin 2 → Bool) (PMF.uniformFintype (Fin 2)).toMeasure
    miObj P_SX κ_en κ_ch 1 ≥
      -∫ sx, (∫ z, (∫ zhat,
          (refCrossEntropy Measure.count
              (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat)
              (q_S zhat) +
            1 * refCrossEntropy Measure.count
              (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat)
              (q_X zhat))
          ∂κ_ch z) ∂κ_en sx.2) ∂P_SX +
        (refDiffEntropy Measure.count P_SX.fst + 1 * refDiffEntropy Measure.count P_SX.snd) := by
  intro P_SX p hp_meas hp0 hp1 κ_en κ_ch q_S q_X
  have : IsProbabilityMeasure P_SX := PMF.toMeasure.isProbabilityMeasure _
  have : IsMarkovKernel κ_ch := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  have : IsMarkovKernel q_S := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  have : IsMarkovKernel q_X := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  let P := jointSystemMeasure P_SX κ_en κ_ch
  have : IsProbabilityMeasure P := inferInstance
  have : IsFiniteMeasure (P.map fun ω ↦ (ω.2.2, ω.1.1)) :=
    Measure.isFiniteMeasure_map (μ := P) (fun ω ↦ (ω.2.2, ω.1.1))
  have : IsFiniteMeasure (P.map fun ω ↦ (ω.2.2, ω.1.2)) :=
    Measure.isFiniteMeasure_map (μ := P) (fun ω ↦ (ω.2.2, ω.1.2))
  have h_mi_S : mutualInfoRV (fun ω : (Fin 2 × Fin 2) × ((Fin 2 → Bool) × (Fin 2 → Bool)) ↦ ω.1.1)
      (fun ω ↦ ω.2.2) P ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_fintype _
  have h_mi_X : mutualInfoRV (fun ω : (Fin 2 × Fin 2) × ((Fin 2 → Bool) × (Fin 2 → Bool)) ↦ ω.1.2)
      (fun ω ↦ ω.2.2) P ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_fintype _
  exact vilb_theorem P_SX κ_en κ_ch zero_le_one Measure.count Measure.count q_S q_X
    h_mi_S h_mi_X (ac_count_fin _) Integrable.of_finite (ac_count_fin _) Integrable.of_finite
    (Filter.Eventually.of_forall fun _ ↦ ac_uniformFintype_fin _)
    (Filter.Eventually.of_forall fun _ ↦ ac_count_fin _) Integrable.of_finite
    (Filter.Eventually.of_forall fun _ ↦ ac_uniformFintype_fin _)
    (Filter.Eventually.of_forall fun _ ↦ ac_count_fin _) Integrable.of_finite

/-- Joint non-vacuity witness for the BPSK-AWGN specialization of Theorem 1
(`vilb_bpsk_awgn_theorem`): a correlated source `P_SX` on `Fin 2 x Fin 2`, non-trivial BPSK
encoder `bpskEncoderKernel` (`n = 2`), continuous AWGN channel `bpskAwgnChannel 2 1`, and
uniform categorical decoders `q_S`, `q_X` jointly satisfy every hypothesis of
`vilb_bpsk_awgn_theorem`. -/
theorem example_vilb_bpsk_awgn_nonvacuous :
    let P_SX : Measure (Fin 2 × Fin 2) :=
      (PMF.ofFintype
        (fun sx : Fin 2 × Fin 2 ↦
          if sx.1 = sx.2 then ENNReal.ofReal (3 / 8) else ENNReal.ofReal (1 / 8))
        (by
          rw [Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero]
          norm_num
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num),
            ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          norm_num)).toMeasure
    let p : Fin 2 → Fin 2 → ℝ := fun x ↦ if x = 0 then ![1 / 4, 3 / 4] else ![3 / 4, 1 / 4]
    have hp_meas : Measurable p := measurable_of_finite p
    have hp0 : ∀ x i, 0 ≤ p x i := fun x i ↦ by
      fin_cases x <;> fin_cases i <;> simp [p] <;> norm_num
    have hp1 : ∀ x i, p x i ≤ 1 := fun x i ↦ by
      fin_cases x <;> fin_cases i <;> simp [p] <;> norm_num
    let κ_en := bpskEncoderKernel p hp_meas hp0 hp1
    let κ_ch := bpskAwgnChannel 2 1
    let q_S : Kernel (Fin 2 → ℝ) (Fin 2) :=
      Kernel.const (Fin 2 → ℝ) (PMF.uniformFintype (Fin 2)).toMeasure
    let q_X : Kernel (Fin 2 → ℝ) (Fin 2) :=
      Kernel.const (Fin 2 → ℝ) (PMF.uniformFintype (Fin 2)).toMeasure
    miObj P_SX κ_en κ_ch 1 ≥
      -∫ sx, (∑ z : Fin 2 → Bool, bpskJointWeight (p sx.2) z *
        ∫ zhat, (refCrossEntropy Measure.count
            (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.1)).condKernel zhat)
            (q_S zhat) +
          1 * refCrossEntropy Measure.count
            (((jointSystemMeasure P_SX κ_en κ_ch).map fun ω ↦ (ω.2.2, ω.1.2)).condKernel zhat)
            (q_X zhat))
        ∂bpskAwgnChannel 2 1 z) ∂P_SX +
        (refDiffEntropy Measure.count P_SX.fst + 1 * refDiffEntropy Measure.count P_SX.snd) := by
  intro P_SX p hp_meas hp0 hp1 κ_en κ_ch q_S q_X
  have : IsProbabilityMeasure P_SX := PMF.toMeasure.isProbabilityMeasure _
  have : IsMarkovKernel q_S := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  have : IsMarkovKernel q_X := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  let P := jointSystemMeasure P_SX κ_en κ_ch
  have : IsProbabilityMeasure P := inferInstance
  have : IsFiniteMeasure (P.map fun ω ↦ (ω.2.2, ω.1.1)) :=
    Measure.isFiniteMeasure_map (μ := P) (fun ω ↦ (ω.2.2, ω.1.1))
  have : IsFiniteMeasure (P.map fun ω ↦ (ω.2.2, ω.1.2)) :=
    Measure.isFiniteMeasure_map (μ := P) (fun ω ↦ (ω.2.2, ω.1.2))
  have h_mi_S :
      mutualInfoRV (fun ω : (Fin 2 × Fin 2) × ((Fin 2 → Bool) × (Fin 2 → ℝ)) ↦ ω.1.1)
        (fun ω ↦ ω.2.2) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_finite_left P measurable_fst.fst measurable_snd.snd
  have h_mi_X :
      mutualInfoRV (fun ω : (Fin 2 × Fin 2) × ((Fin 2 → Bool) × (Fin 2 → ℝ)) ↦ ω.1.2)
        (fun ω ↦ ω.2.2) P ≠ ∞ :=
    mutualInfoRV_ne_top_of_finite_left P (measurable_snd.comp measurable_fst) measurable_snd.snd
  exact vilb_bpsk_awgn_theorem P_SX p hp_meas hp0 hp1 1 zero_le_one
    Measure.count Measure.count q_S q_X
    h_mi_S h_mi_X (ac_count_fin _) Integrable.of_finite (ac_count_fin _) Integrable.of_finite
    (Filter.Eventually.of_forall fun _ ↦ ac_uniformFintype_fin _)
    (Filter.Eventually.of_forall fun _ ↦ ac_count_fin _)
    (integrable_log_rnDeriv_const_uniformFintype _)
    (Filter.Eventually.of_forall fun _ ↦ ac_uniformFintype_fin _)
    (Filter.Eventually.of_forall fun _ ↦ ac_count_fin _)
    (integrable_log_rnDeriv_const_uniformFintype _)

/-- Logistic classification conditional label kernel on `Fin 2` given `x : Fin 2 -> R`, assigning
class `1` probability `(1 + exp(-x 0))⁻¹`. -/
noncomputable def logisticLabelKernel : Kernel (Fin 2 → ℝ) (Fin 2) where
  toFun x :=
    (bernFin2PMF ((1 + Real.exp (-x 0))⁻¹) (by positivity)
      (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-x 0)]))).toMeasure
  measurable' := by
    classical
    refine Measure.measurable_of_measurable_coe _ fun s _ ↦ ?_
    have hσ_meas : Measurable (fun x : Fin 2 → ℝ ↦ (1 + Real.exp (-x 0))⁻¹) :=
      ((measurable_pi_apply 0).neg.exp.const_add 1).inv
    have hsum : ∀ x : Fin 2 → ℝ,
        (bernFin2PMF ((1 + Real.exp (-x 0))⁻¹) (by positivity)
          (inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-x 0)]))).toMeasure s =
          ∑ k ∈ Finset.univ.filter (· ∈ s),
            (![ENNReal.ofReal (1 - (1 + Real.exp (-x 0))⁻¹),
              ENNReal.ofReal ((1 + Real.exp (-x 0))⁻¹)] : Fin 2 → ℝ≥0∞) k := by
      intro x
      rw [PMF.toMeasure_apply_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with hk
      · rw [Set.indicator_of_mem hk, bernFin2PMF_apply]
      · rw [Set.indicator_of_notMem hk]
    simp_rw [hsum]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    fin_cases k
    · exact ENNReal.measurable_ofReal.comp (measurable_const.sub hσ_meas)
    · exact ENNReal.measurable_ofReal.comp hσ_meas

@[simp]
lemma logisticLabelKernel_apply (x : Fin 2 → ℝ) (s : Fin 2) :
    logisticLabelKernel x {s} =
      (![ENNReal.ofReal (1 - (1 + Real.exp (-x 0))⁻¹),
        ENNReal.ofReal ((1 + Real.exp (-x 0))⁻¹)] : Fin 2 → ℝ≥0∞) s := by
  dsimp [logisticLabelKernel]
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton s), bernFin2PMF_apply]

instance instIsMarkovKernel_logisticLabelKernel : IsMarkovKernel logisticLabelKernel where
  isProbabilityMeasure x := by
    dsimp [logisticLabelKernel]
    infer_instance

/-- Joint non-vacuity witness for Corollary 1 (`image_vilb_population_bound`) and its sharp
empirical-limit repair (`image_vilb_empirical_limit_bound`) at `M = 2, m = 2, sigma_1 = 1,
sigma_2 = 1, lam = 1`, with correlated logistic-Gaussian source `(S, X)` on `Fin 2 x (Fin 2 -> R)`
and BPSK encoder `bpskEncoderKernel`. -/
theorem example_image_vilb_nonvacuous :
    let P_X : Measure (Fin 2 → ℝ) := isoGaussianMeasure 2 0 (stdSqNNReal 1)
    let P_SX : Measure (Fin 2 × (Fin 2 → ℝ)) := (P_X ⊗ₘ logisticLabelKernel).map Prod.swap
    let p_en : (Fin 2 → ℝ) → Fin 2 → ℝ :=
      fun x ↦ ![(1 + Real.exp (-x 0))⁻¹, (1 + Real.exp (-x 1))⁻¹]
    have hp_meas : Measurable p_en := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact ((measurable_pi_apply 0).neg.exp.const_add 1).inv
      · exact ((measurable_pi_apply 1).neg.exp.const_add 1).inv
    have hp0 : ∀ x i, 0 ≤ p_en x i := by
      intro x i
      fin_cases i
      · exact inv_nonneg.mpr (by positivity)
      · exact inv_nonneg.mpr (by positivity)
    have hp1 : ∀ x i, p_en x i ≤ 1 := by
      intro x i
      fin_cases i
      · exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-x 0)])
      · exact inv_le_one_of_one_le₀ (by linarith [Real.exp_pos (-x 1)])
    let κ_en : Kernel (Fin 2 → ℝ) (Fin 2 → Bool) := bpskEncoderKernel p_en hp_meas hp0 hp1
    let κ_ch : Kernel (Fin 2 → Bool) (Fin 2) :=
      Kernel.const (Fin 2 → Bool) (PMF.uniformFintype (Fin 2)).toMeasure
    let p_post : Fin 2 → PMF (Fin 2) := fun _ ↦ P_SX.fst.toPMF
    let p_dec : Fin 2 → PMF (Fin 2) := fun _ ↦ PMF.uniformFintype (Fin 2)
    let μ : Fin 2 → Fin 2 → ℝ := fun _ ↦ 0
    let f_psi : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let κ_post_X : Kernel (Fin 2) (Fin 2 → ℝ) :=
      Kernel.const (Fin 2) (isoGaussianMeasure 2 0 (stdSqNNReal 1))
    (-populationImageLoss (channelOutputMarginal P_SX κ_en κ_ch) p_post p_dec μ f_psi 1
        (1 / (2 * (1 : ℝ) ^ 2)) +
      1 * (-(2 : ℝ) / 2 * Real.log (2 * Real.pi) - (2 : ℝ) * Real.log 1 -
        (2 : ℝ) * (1 : ℝ) ^ 2 / (2 * (1 : ℝ) ^ 2)) +
      (refDiffEntropy Measure.count P_SX.fst + 1 * refDiffEntropy volume P_SX.snd) ≤
      miObj P_SX κ_en κ_ch 1) ∧
    (-∫ zx, sampleImageLoss (fun s ↦ (p_post zx.1 s).toReal) (fun s ↦ (p_dec zx.1 s).toReal)
          zx.2 (f_psi zx.1) (1 * (1 / (2 * (1 : ℝ) ^ 2)))
        ∂((channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X) +
      1 * (-(2 : ℝ) / 2 * Real.log (2 * Real.pi) - (2 : ℝ) * Real.log 1) +
      (refDiffEntropy Measure.count P_SX.fst + 1 * refDiffEntropy volume P_SX.snd) ≤
      miObj P_SX κ_en κ_ch 1) := by
  intro P_X P_SX p_en hp_meas hp0 hp1 κ_en κ_ch p_post p_dec μ f_psi κ_post_X
  have : IsProbabilityMeasure (P_X ⊗ₘ logisticLabelKernel) := inferInstance
  have : IsProbabilityMeasure P_SX :=
    inferInstanceAs (IsProbabilityMeasure ((P_X ⊗ₘ logisticLabelKernel).map Prod.swap))
  let ν_Zhat : Measure (Fin 2) := (PMF.uniformFintype (Fin 2)).toMeasure
  have : IsProbabilityMeasure ν_Zhat := PMF.toMeasure.isProbabilityMeasure _
  have : IsMarkovKernel κ_ch := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  let κ_post_S : Kernel (Fin 2) (Fin 2) := Kernel.const (Fin 2) P_SX.fst
  let κ_dec_S : Kernel (Fin 2) (Fin 2) := Kernel.const (Fin 2) ν_Zhat
  let κ_dec_X : Kernel (Fin 2) (Fin 2 → ℝ) :=
    Kernel.const (Fin 2) (isoGaussianMeasure 2 ![1, 0] (stdSqNNReal 1))
  have : IsMarkovKernel κ_post_S := ⟨fun _ ↦ inferInstance⟩
  have : IsMarkovKernel κ_dec_S := ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩
  have : IsMarkovKernel κ_post_X := ⟨fun _ ↦ inferInstance⟩
  have : IsMarkovKernel κ_dec_X := ⟨fun _ ↦ inferInstance⟩
  have hP_SX_snd : P_SX.snd = P_X := by
    rw [Measure.snd, Measure.map_map measurable_snd measurable_swap]
    have hcomp : (Prod.snd ∘ Prod.swap : (Fin 2 → ℝ) × Fin 2 → Fin 2 → ℝ) = Prod.fst := rfl
    rw [hcomp, ← Measure.fst, Measure.fst_compProd]
  have hmarg : channelOutputMarginal P_SX κ_en κ_ch = ν_Zhat :=
    channelOutputMarginal_const_channel P_SX κ_en ν_Zhat
  have hdis_S : (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1)) =
      (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_S := by
    rw [map_jointSystemMeasure_const_channel P_SX κ_en ν_Zhat measurable_fst, hmarg,
      Measure.compProd_const]
    rfl
  have hdis_X : (jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.2)) =
      (channelOutputMarginal P_SX κ_en κ_ch) ⊗ₘ κ_post_X := by
    rw [map_jointSystemMeasure_const_channel P_SX κ_en ν_Zhat measurable_snd, hmarg,
      Measure.compProd_const]
    change ν_Zhat.prod P_SX.snd = ν_Zhat.prod P_X
    rw [hP_SX_snd]
  have hfin_mi_X : mutualInfoRV (fun ω ↦ ω.1.2) (fun ω ↦ ω.2.2)
      (jointSystemMeasure P_SX κ_en κ_ch) ≠ ∞ := by
    rw [mutualInfoRV_def]
    exact mutualInfo_ne_top_of_finite_right _
  have hac_X : P_SX.snd ≪ volume := by
    rw [hP_SX_snd]
    exact isoGaussianMeasure_absolutelyContinuous 2 0 (stdSqNNReal_ne_zero one_ne_zero)
  have hint_H_X : Integrable (llr P_SX.snd volume) P_SX.snd := by
    rw [hP_SX_snd]
    exact integrable_llr_isoGaussianMeasure 0 0 zero_lt_one zero_lt_one
  have : IsFiniteMeasure ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1))) :=
    Measure.isFiniteMeasure_map (μ := jointSystemMeasure P_SX κ_en κ_ch)
      (fun ω ↦ (ω.2.2, ω.1.1))
  have hint_dec_S : Integrable
      (fun p : Fin 2 × Fin 2 ↦ Real.log (((κ_dec_S p.1).rnDeriv Measure.count p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.1))) :=
    Integrable.of_finite
  have hint_dec_X : Integrable
      (fun p : Fin 2 × (Fin 2 → ℝ) ↦ Real.log (((κ_dec_X p.1).rnDeriv volume p.2).toReal))
      ((jointSystemMeasure P_SX κ_en κ_ch).map (fun ω ↦ (ω.2.2, ω.1.2))) := by
    rw [map_jointSystemMeasure_const_channel P_SX κ_en ν_Zhat measurable_snd]
    have hsnd : (ν_Zhat.prod P_SX.snd).map Prod.snd = P_SX.snd := by
      rw [Measure.map_snd_prod, measure_univ, one_smul]
    have hint2 : Integrable (llr (isoGaussianMeasure 2 ![1, 0] (stdSqNNReal 1)) volume)
        ((ν_Zhat.prod P_SX.snd).map Prod.snd) := by
      rw [hsnd, hP_SX_snd]
      exact integrable_llr_isoGaussianMeasure 0 ![1, 0] zero_lt_one zero_lt_one
    exact (integrable_map_measure hint2.1 measurable_snd.aemeasurable).mp hint2
  refine ⟨?_, ?_⟩
  · exact image_vilb_population_bound P_SX κ_en κ_ch p_post p_dec κ_post_S κ_dec_S
      (fun _ ↦ P_SX.fst.toPMF_toMeasure.symm) (fun _ ↦ rfl) (fun _ ↦ by simp [p_dec])
      μ f_psi zero_le_one zero_lt_one zero_lt_one κ_post_X κ_dec_X
      (fun _ ↦ rfl) (fun _ ↦ rfl) hdis_S hdis_X hfin_mi_X hac_X hint_H_X
      hint_dec_S hint_dec_X
  · exact image_vilb_empirical_limit_bound P_SX κ_en κ_ch p_post p_dec κ_post_S κ_dec_S
      (fun _ ↦ P_SX.fst.toPMF_toMeasure.symm) (fun _ ↦ rfl) (fun _ ↦ by simp [p_dec])
      μ f_psi zero_le_one zero_lt_one zero_lt_one κ_post_X κ_dec_X
      (fun _ ↦ rfl) (fun _ ↦ rfl) hdis_S hdis_X hfin_mi_X hac_X hint_H_X
      hint_dec_S hint_dec_X

/-- Concrete witness for the empirical-MSE strong-law gap (`expected_sample_mse_eq` and
`mse_lln_limit_ne_mean_mse`) at `m = 2, sigma_1 = 2`:
`E[||X - f_psi(Z_hat)||_2^2] = E[||mu(Z_hat) - f_psi(Z_hat)||_2^2] + 8 !=
E[||mu(Z_hat) - f_psi(Z_hat)||_2^2]`. -/
theorem example_mse_lln_gap_witness :
    let P_Zhat : Measure (Fin 2) := (PMF.uniformFintype (Fin 2)).toMeasure
    let μ : Fin 2 → Fin 2 → ℝ := fun zhat ↦ if zhat = 0 then ![0, 0] else ![2, 0]
    let f_psi : Fin 2 → Fin 2 → ℝ := fun _ ↦ ![1, 0]
    let κ_X : Kernel (Fin 2) (Fin 2 → ℝ) :=
      { toFun := fun zhat ↦ isoGaussianMeasure 2 (μ zhat) (stdSqNNReal 2)
        measurable' := measurable_of_finite _ }
    (∫ zx, (∑ i : Fin 2, (zx.2 i - f_psi zx.1 i) ^ 2) ∂(P_Zhat ⊗ₘ κ_X) =
        (∫ zhat, (∑ i : Fin 2, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat) + 8) ∧
      (∫ zx, (∑ i : Fin 2, (zx.2 i - f_psi zx.1 i) ^ 2) ∂(P_Zhat ⊗ₘ κ_X) ≠
        ∫ zhat, (∑ i : Fin 2, (μ zhat i - f_psi zhat i) ^ 2) ∂P_Zhat) := by
  intro P_Zhat μ f_psi κ_X
  have : IsProbabilityMeasure P_Zhat := PMF.toMeasure.isProbabilityMeasure _
  have : IsMarkovKernel κ_X :=
    ⟨fun zhat ↦ instIsProbabilityMeasure_isoGaussianMeasure 2 (μ zhat) (stdSqNNReal 2)⟩
  have hint_int : Integrable
      (fun zx : Fin 2 × (Fin 2 → ℝ) ↦ ∑ i : Fin 2, (zx.2 i - f_psi zx.1 i) ^ 2)
      (P_Zhat ⊗ₘ κ_X) := by
    have hmeas : AEStronglyMeasurable
        (fun zx : Fin 2 × (Fin 2 → ℝ) ↦ ∑ i : Fin 2, (zx.2 i - f_psi zx.1 i) ^ 2)
        (P_Zhat ⊗ₘ κ_X) := by
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
      exact (((measurable_pi_apply i).comp measurable_snd).sub
        ((measurable_pi_apply i).comp
          ((measurable_of_finite f_psi).comp measurable_fst))).pow_const 2
    rw [Measure.integrable_compProd_iff hmeas]
    refine ⟨Filter.Eventually.of_forall fun zhat ↦ ?_, Integrable.of_finite⟩
    exact integrable_sum_sq_isoGaussianMeasure 2 (μ zhat) (f_psi zhat) (stdSqNNReal 2)
  refine ⟨?_, mse_lln_limit_ne_mean_mse P_Zhat (by decide : 0 < 2) μ f_psi
    (by norm_num : (0 : ℝ) < 2) κ_X (fun _ ↦ rfl) hint_int⟩
  have hexp := expected_sample_mse_eq P_Zhat μ f_psi 2 κ_X (fun _ ↦ rfl) hint_int
  rw [show ((2 : ℕ) : ℝ) * (2 : ℝ) ^ 2 = 8 by norm_num] at hexp
  exact hexp

private lemma gumbelSoftmax_logistic_eq (t g₁ g₂ : ℝ) :
    gumbelSoftmaxBpsk 1 ((1 + Real.exp (-t))⁻¹) g₁ g₂ =
      (Real.exp (t + g₁) - Real.exp g₂) / (Real.exp (t + g₁) + Real.exp g₂) := by
  have hp0 : 0 < (1 + Real.exp (-t))⁻¹ := by positivity
  have h1p0 : 0 < 1 - (1 + Real.exp (-t))⁻¹ := by
    rw [sub_pos]
    exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t)])
  have h1p_eq : 1 - (1 + Real.exp (-t))⁻¹ = Real.exp (-t) * (1 + Real.exp (-t))⁻¹ := by
    have hden : 1 + Real.exp (-t) ≠ 0 := by positivity
    field_simp [hden]
    ring
  rw [gumbelSoftmaxBpsk_def, div_one, div_one, Real.exp_add, Real.exp_add,
    Real.exp_log hp0, Real.exp_log h1p0, h1p_eq]
  have hfac : (1 + Real.exp (-t))⁻¹ * Real.exp (-t) ≠ 0 := by positivity
  have hexp : Real.exp (-t) * Real.exp t = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [Real.exp_add]
  symm
  rw [← mul_div_mul_left _ _ hfac]
  congr 1
  · calc
      (1 + Real.exp (-t))⁻¹ * Real.exp (-t) * (Real.exp t * Real.exp g₁ - Real.exp g₂)
        = (1 + Real.exp (-t))⁻¹ * (Real.exp (-t) * Real.exp t) * Real.exp g₁ -
            Real.exp (-t) * (1 + Real.exp (-t))⁻¹ * Real.exp g₂ := by ring
      _ = (1 + Real.exp (-t))⁻¹ * Real.exp g₁ -
            Real.exp (-t) * (1 + Real.exp (-t))⁻¹ * Real.exp g₂ := by rw [hexp, mul_one]
  · calc
      (1 + Real.exp (-t))⁻¹ * Real.exp (-t) * (Real.exp t * Real.exp g₁ + Real.exp g₂)
        = (1 + Real.exp (-t))⁻¹ * (Real.exp (-t) * Real.exp t) * Real.exp g₁ +
            Real.exp (-t) * (1 + Real.exp (-t))⁻¹ * Real.exp g₂ := by ring
      _ = (1 + Real.exp (-t))⁻¹ * Real.exp g₁ +
            Real.exp (-t) * (1 + Real.exp (-t))⁻¹ * Real.exp g₂ := by rw [hexp, mul_one]

private lemma hasDerivAt_gumbelSoftmax_logistic (g₁ g₂ t : ℝ) :
    HasDerivAt (fun x ↦ gumbelSoftmaxBpsk 1 ((1 + Real.exp (-x))⁻¹) g₁ g₂)
      (2 * Real.exp (t + g₁) * Real.exp g₂ / (Real.exp (t + g₁) + Real.exp g₂) ^ 2) t := by
  have hfun : (fun x ↦ gumbelSoftmaxBpsk 1 ((1 + Real.exp (-x))⁻¹) g₁ g₂) =
      fun x ↦ (Real.exp (x + g₁) - Real.exp g₂) / (Real.exp (x + g₁) + Real.exp g₂) :=
    funext fun x ↦ gumbelSoftmax_logistic_eq x g₁ g₂
  rw [hfun]
  have hexp : HasDerivAt (fun x ↦ Real.exp (x + g₁)) (Real.exp (t + g₁)) t := by
    have ha : HasDerivAt (fun x : ℝ ↦ x + g₁) 1 t := (hasDerivAt_id t).add_const g₁
    simpa using ha.exp
  have hnum : HasDerivAt (fun x ↦ Real.exp (x + g₁) - Real.exp g₂) (Real.exp (t + g₁)) t :=
    hexp.sub_const _
  have hden : HasDerivAt (fun x ↦ Real.exp (x + g₁) + Real.exp g₂) (Real.exp (t + g₁)) t :=
    hexp.add_const _
  have hne : Real.exp (t + g₁) + Real.exp g₂ ≠ 0 := by positivity
  convert hnum.div hden hne using 1
  ring

private lemma abs_logistic_gumbelSoftmax_deriv_le (t g₁ g₂ : ℝ) :
    |2 * Real.exp (t + g₁) * Real.exp g₂ / (Real.exp (t + g₁) + Real.exp g₂) ^ 2| ≤ 1 / 2 := by
  have hpos : 0 < 2 * Real.exp (t + g₁) * Real.exp g₂ / (Real.exp (t + g₁) + Real.exp g₂) ^ 2 := by
    positivity
  rw [abs_of_pos hpos, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (Real.exp (t + g₁) - Real.exp g₂)]

/-- Joint non-vacuity witness for the vector-parameter Gumbel-Softmax gradient
reparameterization theorems (`hasGradientAt_integral_gumbelSoftmax`,
`gradient_integral_gumbelSoftmax_eq`, `gradient_integral_gumbelSoftmax_eq_integral_gradient`, and
`tendsto_integral_gumbelSoftmax_zero`) on `Theta = EuclideanSpace R (Fin 2)` with logistic
BPSK encoder probabilities `p(theta)_i = (1 + exp(-theta_i))⁻¹` and linear readout
`h(z) = z_0 + z_1`. -/
theorem example_gumbelSoftmax_gradient_nonvacuous :
    let p : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ :=
      fun θ i ↦ (1 + Real.exp (-θ i))⁻¹
    let h : (Fin 2 → ℝ) → ℝ := fun z ↦ z 0 + z 1
    let F' : EuclideanSpace ℝ (Fin 2) → (Fin 2 → ℝ × ℝ) → EuclideanSpace ℝ (Fin 2) :=
      fun θ g ↦
        (2 * Real.exp (θ 0 + (g 0).1) * Real.exp (g 0).2 /
            (Real.exp (θ 0 + (g 0).1) + Real.exp (g 0).2) ^ 2) •
          EuclideanSpace.single 0 (1 : ℝ) +
          (2 * Real.exp (θ 1 + (g 1).1) * Real.exp (g 1).2 /
            (Real.exp (θ 1 + (g 1).1) + Real.exp (g 1).2) ^ 2) •
          EuclideanSpace.single 1 (1 : ℝ)
    (gradient (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ g, h (gumbelSoftmaxCodeword 1 (p θ) g) ∂gumbelPairPiMeasure 2) 0 =
      ∫ g, F' 0 g ∂gumbelPairPiMeasure 2) ∧
    (gradient (fun θ : EuclideanSpace ℝ (Fin 2) ↦
        ∫ g, h (gumbelSoftmaxCodeword 1 (p θ) g) ∂gumbelPairPiMeasure 2) 0 =
      ∫ g, gradient (fun t ↦ h (gumbelSoftmaxCodeword 1 (p t) g)) 0 ∂gumbelPairPiMeasure 2) ∧
    Tendsto (fun τ ↦ ∫ g, h (gumbelSoftmaxCodeword τ (p 0) g) ∂gumbelPairPiMeasure 2)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ g, h (gumbelMaxBpskVec (p 0) g) ∂gumbelPairPiMeasure 2)) := by
  intro p h F'
  have hh : Continuous h := (continuous_apply 0).add (continuous_apply 1)
  have hF'_meas : AEStronglyMeasurable (F' 0) (gumbelPairPiMeasure 2) := by
    have hcoord : ∀ i : Fin 2, Measurable (fun g : Fin 2 → ℝ × ℝ ↦
        (2 * Real.exp (((0 : EuclideanSpace ℝ (Fin 2)) i) + (g i).1) * Real.exp (g i).2 /
          (Real.exp (((0 : EuclideanSpace ℝ (Fin 2)) i) + (g i).1) + Real.exp (g i).2) ^ 2) •
          EuclideanSpace.single i (1 : ℝ)) := fun i ↦ by
      have hg1 : Measurable (fun g : Fin 2 → ℝ × ℝ ↦ (g i).1) :=
        measurable_fst.comp (measurable_pi_apply i)
      have hg2 : Measurable (fun g : Fin 2 → ℝ × ℝ ↦ (g i).2) :=
        measurable_snd.comp (measurable_pi_apply i)
      have hsc : Measurable (fun g : Fin 2 → ℝ × ℝ ↦
          2 * Real.exp (((0 : EuclideanSpace ℝ (Fin 2)) i) + (g i).1) * Real.exp (g i).2 /
            (Real.exp (((0 : EuclideanSpace ℝ (Fin 2)) i) + (g i).1) + Real.exp (g i).2) ^ 2) :=
        (((measurable_const.add hg1).exp.const_mul 2).mul hg2.exp).div
          (((measurable_const.add hg1).exp.add hg2.exp).pow_const 2)
      exact hsc.smul_const _
    exact ((hcoord 0).add (hcoord 1)).aestronglyMeasurable
  have h_bound : ∀ᵐ g ∂gumbelPairPiMeasure 2, ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      ‖F' θ g‖ ≤ (1 : ℝ) := by
    refine Filter.Eventually.of_forall fun g θ _ ↦ ?_
    have hle : ∀ i : Fin 2,
        ‖(2 * Real.exp (θ i + (g i).1) * Real.exp (g i).2 /
            (Real.exp (θ i + (g i).1) + Real.exp (g i).2) ^ 2) •
            EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 / 2 := fun i ↦ by
      rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
      exact abs_logistic_gumbelSoftmax_deriv_le (θ i) (g i).1 (g i).2
    calc
      ‖F' θ g‖ ≤
          ‖(2 * Real.exp (θ 0 + (g 0).1) * Real.exp (g 0).2 /
              (Real.exp (θ 0 + (g 0).1) + Real.exp (g 0).2) ^ 2) •
            EuclideanSpace.single 0 (1 : ℝ)‖ +
          ‖(2 * Real.exp (θ 1 + (g 1).1) * Real.exp (g 1).2 /
              (Real.exp (θ 1 + (g 1).1) + Real.exp (g 1).2) ^ 2) •
            EuclideanSpace.single 1 (1 : ℝ)‖ := norm_add_le _ _
      _ ≤ 1 / 2 + 1 / 2 := add_le_add (hle 0) (hle 1)
      _ = 1 := by norm_num
  have h_diff : ∀ᵐ g ∂gumbelPairPiMeasure 2, ∀ θ ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasGradientAt (fun t ↦ h (gumbelSoftmaxCodeword 1 (p t) g)) (F' θ g) θ := by
    refine Filter.Eventually.of_forall fun g θ _ ↦ ?_
    have hcomp : ∀ i : Fin 2,
        HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦
            gumbelSoftmaxBpsk 1 (p t i) (g i).1 (g i).2)
          ((2 * Real.exp (θ i + (g i).1) * Real.exp (g i).2 /
              (Real.exp (θ i + (g i).1) + Real.exp (g i).2) ^ 2) •
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) θ := fun i ↦ by
      have hd := hasDerivAt_gumbelSoftmax_logistic (g i).1 (g i).2 (θ i)
      exact hd.comp_hasFDerivAt θ (@EuclideanSpace.proj (Fin 2) ℝ _ i).hasFDerivAt
    have hsum : HasFDerivAt (fun t : EuclideanSpace ℝ (Fin 2) ↦
          h (gumbelSoftmaxCodeword 1 (p t) g))
        ((2 * Real.exp (θ 0 + (g 0).1) * Real.exp (g 0).2 /
            (Real.exp (θ 0 + (g 0).1) + Real.exp (g 0).2) ^ 2) •
          (@EuclideanSpace.proj (Fin 2) ℝ _ 0) +
          (2 * Real.exp (θ 1 + (g 1).1) * Real.exp (g 1).2 /
            (Real.exp (θ 1 + (g 1).1) + Real.exp (g 1).2) ^ 2) •
          (@EuclideanSpace.proj (Fin 2) ℝ _ 1)) θ := by
      simpa only [h, gumbelSoftmaxCodeword_apply] using (hcomp 0).fun_add (hcomp 1)
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hsum using 1
    ext v
    simp only [F', map_add, map_smul, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_single_left, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      conj_trivial, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · exact gradient_integral_gumbelSoftmax_eq Filter.univ_mem hh hF'_meas h_bound
      (integrable_const (1 : ℝ)) h_diff
  · exact gradient_integral_gumbelSoftmax_eq_integral_gradient Filter.univ_mem hh hF'_meas h_bound
      (integrable_const (1 : ℝ)) h_diff
  · refine tendsto_integral_gumbelSoftmax_zero (fun i ↦ ?_) (fun i ↦ ?_) hh
    · positivity
    · exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-(0 : EuclideanSpace ℝ (Fin 2)) i)])

end ConcreteExamples

end Papers.arxiv_2208_05704
