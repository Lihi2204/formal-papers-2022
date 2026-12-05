module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "The Bayes Estimator of
   a Conditional Density: Consistency", arXiv:2206.12379 (v1), https://arxiv.org/abs/2206.12379.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12379.Consistency
public import Papers.arxiv_2206_12379.ExponentialCoinModels
public import Papers.arxiv_2206_12379.GaussianModel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Consistency of the Bayes Conditional Density Estimator on Concrete Models

This module instantiates the general consistency theorem (`theorem_1_consistency`, Theorem 1 of
Agustín G. Nogales, *"The Bayes Estimator of a Conditional Density: Consistency"*,
`arXiv:2206.12379v1`) on the three concrete conjugate Bayesian models of Section 5:

1. **Example 1 (`arXiv:2206.12379v1`, lines 446–459)**: Exponential-Gamma model on
   $\mathbb{R} \times \mathbb{R}$ with parameter $\theta \in (0, \infty)$ and prior
   $Q = G(1, \lambda^{-1})$ ($\lambda > 0$), establishing $L^1$, squared-$L^1$, total variation,
   and squared total variation risk consistency (`expGamma_theorem_1_consistency`) as well as
   almost-everywhere convergence of the closed-form Lomax/Pareto posterior predictive conditional
   density $(2n + 2) x_1 a_n(x'_{(n)}, x_1)^{2n + 2} / (x_1 t + a_n(x'_{(n)}, x_1))^{2n + 3}$ to
   $\theta x_1 e^{-\theta x_1 t}$ on $(0, \infty)^2$ (`expGamma_closedForm_condDensity_tendsto_ae`).
2. **Example 2 (`arXiv:2206.12379v1`, lines 461–483)**: Coin-tossing Beta-Bernoulli model on
   $\{0, 1\}^2$ with parameter $\theta \in (0, 1)$ and uniform prior, establishing full risk
   consistency (`coin_theorem_1_consistency`) and almost-everywhere convergence of the repaired
   Beta-Binomial Bayes conditional PMF (`coinRepairedEstimator`) to the true conditional PMF
   (`coin_closedForm_condPMF_tendsto_ae`).
3. **Example 3 (`arXiv:2206.12379v1`, lines 488–521)**: Bivariate normal model on
   $\mathbb{R} \times \mathbb{R}$ with parameter $\theta \in \mathbb{R}$ and normal prior
   $Q = N(\mu, \tau^2)$, establishing full risk consistency (`bivNorm_theorem_1_consistency`) and
   almost-everywhere convergence of the repaired Gaussian Bayes conditional density
   `gaussianPDFReal (bivNormPredCondMean ...) (Real.toNNReal (bivNormPredCondVar ...)) t` to
   `gaussianPDFReal (θ + ρ * (x₁ - θ)) (bivNormCondVar σ ρ) t`
   (`bivNorm_closedForm_condDensity_tendsto_ae`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2206_12379

section ExampleBridge

private lemma ae_infinitePi_prefix_of_ae_samplePriorPredictive
    {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]
    (Q : Measure Θ) (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (n : ℕ) {P : (Fin n → Ω₁ × Ω₂) → Prop}
    (hae : ∀ᵐ z ∂(samplePriorPredictive (Fin n) Q R), P z) :
    ∀ᵐ θ ∂Q, ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ R θ), P (fun i : Fin n ↦ x' i) := by
  let B : Set (Fin n → Ω₁ × Ω₂) := toMeasurable (samplePriorPredictive (Fin n) Q R) {z | ¬ P z}
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable _ _
  have hB_sub : {z | ¬ P z} ⊆ B := subset_toMeasurable _ _
  have hB_null : samplePriorPredictive (Fin n) Q R B = 0 :=
    (measure_toMeasurable _).trans (ae_iff.mp hae)
  rw [samplePriorPredictive_def, priorPredictive_def,
    Measure.bind_apply hB_meas (Kernel.aemeasurable _)] at hB_null
  have hae_θ : (fun θ ↦ iidSampleKernel (Fin n) R θ B) =ᵐ[Q] 0 :=
    (lintegral_eq_zero_iff (Kernel.measurable_coe _ hB_meas)).mp hB_null
  filter_upwards [hae_θ] with θ hθ
  rw [ae_iff]
  refine measure_mono_null (t := (fun x' : ℕ → Ω₁ × Ω₂ ↦ (fun i : Fin n ↦ x' i)) ⁻¹' B)
    (fun x' hx' ↦ hB_sub hx') ?_
  rw [← Measure.map_apply (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)) hB_meas,
    ← iidSampleKernel_apply,
    ← Kernel.map_apply _ (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply (i : ℕ)),
    map_prefix_iidSampleKernel n R]
  exact hθ

private lemma ae_prod_infinitePi_of_ae_infinitePi
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (μ₂ : Measure Ω₂) (ν₁ : Measure (ℕ → Ω₁)) (ν₂ : Measure Ω₁)
    [SFinite ν₁] [SFinite ν₂]
    {P : (ℕ → Ω₁) → Prop} (hae : ∀ᵐ x' ∂ν₁, P x') :
    ∀ᵐ q ∂(μ₂.prod (ν₁.prod ν₂)), P q.2.1 := by
  rw [ae_iff]
  have hpre : {q : Ω₂ × (ℕ → Ω₁) × Ω₁ | ¬ P q.2.1} =
      (Set.univ : Set Ω₂) ×ˢ ({x' : ℕ → Ω₁ | ¬ P x'} ×ˢ (Set.univ : Set Ω₁)) := by
    ext q; simp
  rw [hpre, Measure.prod_prod, Measure.prod_prod, ae_iff.mp hae, zero_mul, mul_zero]

private lemma postPredCondDensity_eq_div_integral
    {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]
    [StandardBorelSpace Θ] [Nonempty Θ]
    (I : Type*) (μ₂ : Measure Ω₂) (Q : Measure Θ) [IsFiniteMeasure Q]
    (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (f : Θ → Ω₁ × Ω₂ → ℝ) (x' : I → Ω₁ × Ω₂) (x₁ : Ω₁) (x₂ : Ω₂) :
    postPredCondDensity I μ₂ Q R f x' x₁ x₂ =
      (∫ θ, f θ (x₁, x₂) ∂(samplePosterior I Q R x')) /
        (∫ t, (∫ θ, f θ (x₁, t) ∂(samplePosterior I Q R x')) ∂μ₂) := by
  rw [postPredCondDensity_def, condDensity_def, margDensityFst_def]
  simp_rw [postPredDensity_def]

end ExampleBridge

section Example1ExponentialGamma

/-- **Section 5, Example 1 (`arXiv:2206.12379v1`, lines 446–459)**: consistency of the Bayes
conditional density estimator for the exponential-Gamma model on $\mathbb{R} \times \mathbb{R}$
with parameter $\theta \in (0, \infty)$ and prior $Q = G(1, \lambda^{-1})$ ($\lambda > 0$). -/
theorem expGamma_theorem_1_consistency {lam : ℝ} (hlam : 0 < lam) :
    have : IsProbabilityMeasure (expGammaPrior lam) := isProbabilityMeasure_expGammaPrior hlam
    let extJ := extendedJointMeasure ℕ (expGammaPrior lam) expGammaKernel
    let L1Err : ℕ → (ℕ → ℝ × ℝ) × (ℝ × ℝ) × Set.Ioi (0 : ℝ) → ℝ := fun n p ↦
      ∫ t, |postPredCondDensity (Fin n) volume (expGammaPrior lam) expGammaKernel
          expGammaJointDensity (projSamplePrefix n p) (projTestFst p) t -
        condDensity volume expGammaJointDensity (projParam p) (projTestFst p) t| ∂volume
    let tvErr : ℕ → (ℕ → ℝ × ℝ) × (ℝ × ℝ) × Set.Ioi (0 : ℝ) → ℝ := fun n p ↦
      ⨆ (A₂ : Set ℝ) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin n) volume (expGammaPrior lam) expGammaKernel
            expGammaJointDensity A₂ (projSamplePrefix n p) (projTestFst p) -
          trueCondEventProb volume expGammaJointDensity A₂ (projParam p) (projTestFst p)|
    (Tendsto (fun n ↦ ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (L1Err n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ ∫ p, tvErr n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (tvErr n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    ∀ᵐ θ ∂(expGammaPrior lam),
      ∀ᵐ q ∂(volume.prod
          ((iidSampleKernel ℕ expGammaKernel θ).prod (expGammaKernel θ))),
        Tendsto
          (fun n ↦ postPredCondDensity (Fin n) volume (expGammaPrior lam) expGammaKernel
            expGammaJointDensity (fun i : Fin n ↦ q.2.1 i) q.2.2.1 q.1)
          atTop
          (𝓝 (condDensity volume expGammaJointDensity θ q.2.2.1 q.1)) := by
  have := isProbabilityMeasure_expGammaPrior hlam
  exact theorem_1_consistency (volume : Measure ℝ) (volume : Measure ℝ)
    (expGammaPrior lam) expGammaKernel injective_expGammaKernel
    measurable_uncurry_expGammaJointDensity expGammaJointDensity_nonneg expGammaKernel_apply

/-- **Closed-form almost-everywhere consistency for Example 1 (`arXiv:2206.12379v1`, lines
455–459)**: for $Q$-almost every $\theta \in (0, \infty)$ and
$(\mathrm{volume} \times (R_\theta^{\mathbb{N}} \times R_\theta))$-almost every $(t, x', x)$, if
$x_1 > 0$ and $t > 0$, then the closed-form Bayes conditional density
$(2n + 2) x_1 a_n(x'_{(n)}, x_1)^{2n + 2} / (x_1 t + a_n(x'_{(n)}, x_1))^{2n + 3}$ converges as
$n \to \infty$ to $\theta x_1 \exp(-\theta x_1 t)$. -/
theorem expGamma_closedForm_condDensity_tendsto_ae {lam : ℝ} (hlam : 0 < lam) :
    ∀ᵐ θ ∂(expGammaPrior lam),
      ∀ᵐ q ∂(volume.prod
          ((iidSampleKernel ℕ expGammaKernel θ).prod (expGammaKernel θ))),
        0 < q.2.2.1 → 0 < q.1 →
          Tendsto
            (fun n : ℕ ↦ (2 * (n : ℝ) + 2) * q.2.2.1 *
                expGammaScale n lam (fun i : Fin n ↦ q.2.1 i) q.2.2.1 ^ (2 * n + 2) /
              (q.2.2.1 * q.1 +
                expGammaScale n lam (fun i : Fin n ↦ q.2.1 i) q.2.2.1) ^ (2 * n + 3))
            atTop
            (𝓝 (θ.1 * q.2.2.1 * Real.exp (-θ.1 * q.2.2.1 * q.1))) := by
  have := isProbabilityMeasure_expGammaPrior hlam
  have hcons := (expGamma_theorem_1_consistency hlam).2.2
  have hgood : ∀ n : ℕ, ∀ᵐ θ ∂(expGammaPrior lam),
      ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ expGammaKernel θ),
        ∀ ⦃x₁ x₂ : ℝ⦄, 0 < x₁ → 0 < x₂ →
          postPredCondDensity (Fin n) volume (expGammaPrior lam) expGammaKernel
            expGammaJointDensity (fun i : Fin n ↦ x' i) x₁ x₂ =
          (2 * (n : ℝ) + 2) * x₁ *
              expGammaScale n lam (fun i : Fin n ↦ x' i) x₁ ^ (2 * n + 2) /
            (x₁ * x₂ + expGammaScale n lam (fun i : Fin n ↦ x' i) x₁) ^ (2 * n + 3) := by
    intro n
    have hae := ae_infinitePi_prefix_of_ae_samplePriorPredictive
      (expGammaPrior lam) expGammaKernel n (expGamma_posteriorPredictive_condDensity_ae n hlam)
    filter_upwards [hae] with θ hθ
    filter_upwards [hθ] with x' hx' x₁ x₂ hx₁ hx₂
    rw [postPredCondDensity_eq_div_integral]
    exact hx' hx₁ hx₂
  filter_upwards [hcons, ae_all_iff.mpr hgood] with θ hθ_lim hθ_good
  have hprod_good : ∀ᵐ q ∂((volume : Measure ℝ).prod
      ((iidSampleKernel ℕ expGammaKernel θ).prod (expGammaKernel θ))),
      ∀ n : ℕ, ∀ ⦃x₁ x₂ : ℝ⦄, 0 < x₁ → 0 < x₂ →
        postPredCondDensity (Fin n) volume (expGammaPrior lam) expGammaKernel
          expGammaJointDensity (fun i : Fin n ↦ q.2.1 i) x₁ x₂ =
        (2 * (n : ℝ) + 2) * x₁ *
            expGammaScale n lam (fun i : Fin n ↦ q.2.1 i) x₁ ^ (2 * n + 2) /
          (x₁ * x₂ + expGammaScale n lam (fun i : Fin n ↦ q.2.1 i) x₁) ^ (2 * n + 3) := by
    rw [ae_all_iff]
    intro n
    have hθ_n : ∀ᵐ x' ∂(iidSampleKernel ℕ expGammaKernel θ),
        ∀ ⦃x₁ x₂ : ℝ⦄, 0 < x₁ → 0 < x₂ →
          postPredCondDensity (Fin n) volume (expGammaPrior lam) expGammaKernel
            expGammaJointDensity (fun i : Fin n ↦ x' i) x₁ x₂ =
          (2 * (n : ℝ) + 2) * x₁ *
              expGammaScale n lam (fun i : Fin n ↦ x' i) x₁ ^ (2 * n + 2) /
            (x₁ * x₂ + expGammaScale n lam (fun i : Fin n ↦ x' i) x₁) ^ (2 * n + 3) := by
      rw [iidSampleKernel_apply]; exact hθ_good n
    exact ae_prod_infinitePi_of_ae_infinitePi (volume : Measure ℝ)
      (iidSampleKernel ℕ expGammaKernel θ) (expGammaKernel θ) hθ_n
  filter_upwards [hθ_lim, hprod_good] with q hlim hq hx₁ hx₂
  rw [condDensity_def, margDensityFst_def, expGamma_condDensity_of_pos θ hx₁ hx₂] at hlim
  exact hlim.congr fun n ↦ hq n hx₁ hx₂

end Example1ExponentialGamma

section Example2CoinTossing

/-- **Section 5, Example 2 (`arXiv:2206.12379v1`, lines 461–483)**: consistency of the Bayes
conditional density estimator for the coin-tossing Beta-Bernoulli model on $\{0, 1\}^2$ with
parameter $\theta \in (0, 1)$ and uniform prior $Q$. -/
theorem coin_theorem_1_consistency :
    let extJ := extendedJointMeasure ℕ coinUniformPrior coinKernel
    let L1Err : ℕ → (ℕ → Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Set.Ioo (0 : ℝ) 1 → ℝ := fun n p ↦
      ∫ t, |postPredCondDensity (Fin n) Measure.count coinUniformPrior coinKernel
          coinJointPMF (projSamplePrefix n p) (projTestFst p) t -
        condDensity Measure.count coinJointPMF (projParam p) (projTestFst p) t| ∂Measure.count
    let tvErr : ℕ → (ℕ → Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Set.Ioo (0 : ℝ) 1 → ℝ := fun n p ↦
      ⨆ (A₂ : Set (Fin 2)) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin n) Measure.count coinUniformPrior coinKernel
            coinJointPMF A₂ (projSamplePrefix n p) (projTestFst p) -
          trueCondEventProb Measure.count coinJointPMF A₂ (projParam p) (projTestFst p)|
    (Tendsto (fun n ↦ ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (L1Err n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ ∫ p, tvErr n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (tvErr n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    ∀ᵐ θ ∂coinUniformPrior,
      ∀ᵐ q ∂((Measure.count : Measure (Fin 2)).prod
          ((iidSampleKernel ℕ coinKernel θ).prod (coinKernel θ))),
        Tendsto
          (fun n ↦ postPredCondDensity (Fin n) Measure.count coinUniformPrior coinKernel
            coinJointPMF (fun i : Fin n ↦ q.2.1 i) q.2.2.1 q.1)
          atTop
          (𝓝 (condDensity Measure.count coinJointPMF θ q.2.2.1 q.1)) :=
  theorem_1_consistency (Measure.count : Measure (Fin 2)) (Measure.count : Measure (Fin 2))
    coinUniformPrior coinKernel injective_coinKernel
    measurable_uncurry_coinJointPMF coinJointPMF_nonneg coinKernel_apply

/-- **Closed-form almost-everywhere consistency for Example 2 (`arXiv:2206.12379v1`, lines
473–483)**: for $Q$-almost every $\theta \in (0, 1)$ and
$(\mathrm{count} \times (R_\theta^{\mathbb{N}} \times R_\theta))$-almost every $(t, k', k)$, the
repaired Beta-Binomial Bayes conditional PMF `coinRepairedEstimator n k'_{(n)} k.1 t` converges as
$n \to \infty$ to the true conditional PMF `condDensity Measure.count coinJointPMF θ k.1 t`. -/
theorem coin_closedForm_condPMF_tendsto_ae :
    ∀ᵐ θ ∂coinUniformPrior,
      ∀ᵐ q ∂((Measure.count : Measure (Fin 2)).prod
          ((iidSampleKernel ℕ coinKernel θ).prod (coinKernel θ))),
        Tendsto
          (fun n ↦ coinRepairedEstimator n (fun i : Fin n ↦ q.2.1 i) q.2.2.1 q.1)
          atTop
          (𝓝 (condDensity Measure.count coinJointPMF θ q.2.2.1 q.1)) := by
  filter_upwards [coin_theorem_1_consistency.2.2] with θ hθ
  filter_upwards [hθ] with q hlim
  refine hlim.congr fun n ↦ ?_
  rw [postPredCondDensity_eq_div_integral]
  exact coin_posteriorPredictive_condDensity_count_eq n (fun i : Fin n ↦ q.2.1 i) q.2.2.1 q.1

end Example2CoinTossing

section Example3BivariateNormal

/-- **Section 5, Example 3 (`arXiv:2206.12379v1`, lines 488–521)**: consistency of the Bayes
conditional density estimator for the bivariate normal model on $\mathbb{R} \times \mathbb{R}$
with parameter $\theta \in \mathbb{R}$ and normal prior $Q = N(\mu, \tau^2)$ ($\tau > 0$). -/
theorem bivNorm_theorem_1_consistency (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    let R := bivNormKernel σ ρ hσ hρ₁ hρ₂
    let f := bivNormJointDensity σ ρ
    let extJ := extendedJointMeasure ℕ (bivNormPrior μ τ) R
    let L1Err : ℕ → (ℕ → ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ := fun n p ↦
      ∫ t, |postPredCondDensity (Fin n) volume (bivNormPrior μ τ) R f
          (projSamplePrefix n p) (projTestFst p) t -
        condDensity volume f (projParam p) (projTestFst p) t| ∂volume
    let tvErr : ℕ → (ℕ → ℝ × ℝ) × (ℝ × ℝ) × ℝ → ℝ := fun n p ↦
      ⨆ (A₂ : Set ℝ) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin n) volume (bivNormPrior μ τ) R f A₂
            (projSamplePrefix n p) (projTestFst p) -
          trueCondEventProb volume f A₂ (projParam p) (projTestFst p)|
    (Tendsto (fun n ↦ ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (L1Err n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ ∫ p, tvErr n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (tvErr n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    ∀ᵐ θ ∂(bivNormPrior μ τ),
      ∀ᵐ q ∂(volume.prod ((iidSampleKernel ℕ R θ).prod (R θ))),
        Tendsto
          (fun n ↦ postPredCondDensity (Fin n) volume (bivNormPrior μ τ) R f
            (fun i : Fin n ↦ q.2.1 i) q.2.2.1 q.1)
          atTop
          (𝓝 (condDensity volume f θ q.2.2.1 q.1)) :=
  theorem_1_consistency (volume : Measure ℝ) (volume : Measure ℝ)
    (bivNormPrior μ τ) (bivNormKernel σ ρ hσ hρ₁ hρ₂) (injective_bivNormKernel hσ hρ₁ hρ₂)
    (measurable_uncurry_bivNormJointDensity σ ρ) (bivNormJointDensity_nonneg σ ρ)
    (bivNormKernel_apply σ ρ hσ hρ₁ hρ₂)

/-- **Closed-form almost-everywhere consistency for Example 3 (`arXiv:2206.12379v1`, lines
509–521)**: for $Q$-almost every $\theta \in \mathbb{R}$ and
$(\mathrm{volume} \times (R_\theta^{\mathbb{N}} \times R_\theta))$-almost every $(t, x', x)$, the
repaired Gaussian Bayes conditional density
`gaussianPDFReal (bivNormPredCondMean μ σ τ ρ n x'_{(n)} x.1)`
`(Real.toNNReal (bivNormPredCondVar σ τ ρ n)) t`
converges as $n \to \infty$ to the true conditional Gaussian density
`gaussianPDFReal (θ + ρ * (x.1 - θ)) (bivNormCondVar σ ρ) t`. -/
theorem bivNorm_closedForm_condDensity_tendsto_ae (μ : ℝ) {σ τ ρ : ℝ} (hσ : 0 < σ) (hτ : 0 < τ)
    (hρ₁ : -1 < ρ) (hρ₂ : ρ < 1) :
    let R := bivNormKernel σ ρ hσ hρ₁ hρ₂
    ∀ᵐ θ ∂(bivNormPrior μ τ),
      ∀ᵐ q ∂(volume.prod ((iidSampleKernel ℕ R θ).prod (R θ))),
        Tendsto
          (fun n ↦ ProbabilityTheory.gaussianPDFReal
            (bivNormPredCondMean μ σ τ ρ n (fun i : Fin n ↦ q.2.1 i) q.2.2.1)
            (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) q.1)
          atTop
          (𝓝 (ProbabilityTheory.gaussianPDFReal
            (θ + ρ * (q.2.2.1 - θ)) (bivNormCondVar σ ρ) q.1)) := by
  intro R
  have hcons := (bivNorm_theorem_1_consistency μ (τ := τ) hσ hρ₁ hρ₂).2.2
  have hgood : ∀ n : ℕ, ∀ᵐ θ ∂(bivNormPrior μ τ),
      ∀ᵐ x' ∂(Measure.infinitePi fun _ : ℕ ↦ R θ),
        ∀ x₁ x₂ : ℝ,
          postPredCondDensity (Fin n) volume (bivNormPrior μ τ) R
            (bivNormJointDensity σ ρ) (fun i : Fin n ↦ x' i) x₁ x₂ =
          ProbabilityTheory.gaussianPDFReal
            (bivNormPredCondMean μ σ τ ρ n (fun i : Fin n ↦ x' i) x₁)
            (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) x₂ := by
    intro n
    have hae := ae_infinitePi_prefix_of_ae_samplePriorPredictive
      (bivNormPrior μ τ) R n (bivNormBayesCondDensity_ae_eq μ hσ hτ hρ₁ hρ₂ n)
    filter_upwards [hae] with θ hθ
    filter_upwards [hθ] with x' hx' x₁ x₂
    rw [postPredCondDensity_eq_div_integral]
    exact hx' x₁ x₂
  filter_upwards [hcons, ae_all_iff.mpr hgood] with θ hθ_lim hθ_good
  have hprod_good : ∀ᵐ q ∂((volume : Measure ℝ).prod
      ((iidSampleKernel ℕ R θ).prod (R θ))),
      ∀ n : ℕ, ∀ x₁ x₂ : ℝ,
        postPredCondDensity (Fin n) volume (bivNormPrior μ τ) R
          (bivNormJointDensity σ ρ) (fun i : Fin n ↦ q.2.1 i) x₁ x₂ =
        ProbabilityTheory.gaussianPDFReal
          (bivNormPredCondMean μ σ τ ρ n (fun i : Fin n ↦ q.2.1 i) x₁)
          (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) x₂ := by
    rw [ae_all_iff]
    intro n
    have hθ_n : ∀ᵐ x' ∂(iidSampleKernel ℕ R θ),
        ∀ x₁ x₂ : ℝ,
          postPredCondDensity (Fin n) volume (bivNormPrior μ τ) R
            (bivNormJointDensity σ ρ) (fun i : Fin n ↦ x' i) x₁ x₂ =
          ProbabilityTheory.gaussianPDFReal
            (bivNormPredCondMean μ σ τ ρ n (fun i : Fin n ↦ x' i) x₁)
            (Real.toNNReal (bivNormPredCondVar σ τ ρ n)) x₂ := by
      rw [iidSampleKernel_apply]; exact hθ_good n
    exact ae_prod_infinitePi_of_ae_infinitePi (volume : Measure ℝ)
      (iidSampleKernel ℕ R θ) (R θ) hθ_n
  filter_upwards [hθ_lim, hprod_good] with q hlim hq
  have hmean : (1 - ρ) * θ + ρ * q.2.2.1 = θ + ρ * (q.2.2.1 - θ) := by ring
  rw [condDensity_def, margDensityFst_def,
    bivNormCondDensity_eq_gaussianPDFReal hσ hρ₁ hρ₂ θ q.2.2.1 q.1, hmean] at hlim
  exact hlim.congr fun n ↦ hq n q.2.2.1 q.1

end Example3BivariateNormal

end Papers.arxiv_2206_12379
