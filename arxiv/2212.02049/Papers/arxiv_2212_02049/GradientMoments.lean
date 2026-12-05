module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Basar Akbay, Cihan
   Tepedelenlioglu, "Distributed Stochastic Gradient Descent with Cost-Sensitive and Strategic
   Agents", arXiv:2212.02049 (v1), https://arxiv.org/abs/2212.02049. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2212_02049.SystemModel
import TauCeti.Probability.Moments.SampleMean

/-!
# Moments and Independence of Distributed Stochastic Gradient Estimators

This module formalizes the first- and second-moment properties and cross-agent independence of
the individual agent stochastic gradients, the server's aggregate gradient estimator, and the
distributed SGD parameter update.

## Main declarations

* `Papers.arxiv_2212_02049.memLp_agentStochGradVec`: square-integrability of each agent's
  empirical minibatch stochastic gradient.
* `Papers.arxiv_2212_02049.integral_agentStochGradVec_eq`: unbiasedness
  `𝔼[X_{k,t} | θ_{t-1}, S_{k,t}] = m_t` for `S_{k,t} > 0`.
* `Papers.arxiv_2212_02049.integral_norm_agentStochGradVec_sub_sq_eq`: variance formula
  `𝕍[X_{k,t} | θ_{t-1}, S_{k,t}] = σ_t² / S_{k,t}` for `S_{k,t} > 0`.
* `Papers.arxiv_2212_02049.indepFun_agentStochGradVec`: mutual independence of stochastic
  gradients across distinct agents `k₁ ≠ k₂`.
* `Papers.arxiv_2212_02049.integral_aggGradEstimate_agentGradReport_eq`,
  `Papers.arxiv_2212_02049.integral_norm_aggGradEstimate_agentGradReport_sub_sq_eq`,
  `Papers.arxiv_2212_02049.integral_norm_aggGradEstimate_coop_sq_eq`: unbiasedness and variance
  of the server aggregate gradient estimator (specializing to `σ_t² / (K ν_t)` under full
  cooperation).
* `Papers.arxiv_2212_02049.integral_sgdStep_eq`: unbiasedness of the distributed SGD update
  `𝔼[θ_t | θ_{t-1}, S_t] = θ_{t-1} - η_t m_t` when at least one agent participates.

## Source correspondence

Formalized from `02_System_Model.tex` and
`03_ProblemFormulation.tex` (`arXiv:2212.02049v1`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Finset

namespace Papers.arxiv_2212_02049

section AgentMoments

private lemma memLp_sampleGrad_comp {d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : MemLp (sampleGrad loss θ) 2 𝒟) {Z : Ω → 𝒵} (hZ : ProbabilityTheory.HasLaw Z 𝒟 ℙ) :
    MemLp (fun ω ↦ sampleGrad loss θ (Z ω)) 2 ℙ := by
  have hg' : MemLp (sampleGrad loss θ) 2 (Measure.map Z ℙ) := by
    rw [hZ.map_eq]
    exact hg
  exact MemLp.comp_of_map (g := sampleGrad loss θ) hg' hZ.aemeasurable

private lemma integral_sampleGrad_comp {d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    {Z : Ω → 𝒵} (hZ : ProbabilityTheory.HasLaw Z 𝒟 ℙ) :
    ∫ ω, sampleGrad loss θ (Z ω) ∂ℙ = populationGrad loss 𝒟 θ := by
  have hmeas : AEStronglyMeasurable (sampleGrad loss θ) (Measure.map Z ℙ) := by
    rw [hZ.map_eq]
    exact hg.aestronglyMeasurable
  rw [← integral_map hZ.aemeasurable hmeas, hZ.map_eq, hloss.populationGrad_eq θ]

private lemma integral_norm_sampleGrad_sub_sq_comp {d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    [IsProbabilityMeasure 𝒟] (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    {Z : Ω → 𝒵} (hZ : ProbabilityTheory.HasLaw Z 𝒟 ℙ) :
    ∫ ω, ‖sampleGrad loss θ (Z ω) - populationGrad loss 𝒟 θ‖ ^ 2 ∂ℙ =
      singleSampleGradVar loss 𝒟 θ := by
  have hsub : AEStronglyMeasurable
      (fun z ↦ ‖sampleGrad loss θ z - populationGrad loss 𝒟 θ‖ ^ 2) 𝒟 :=
    (continuous_norm.pow 2).comp_aestronglyMeasurable
      (hg.sub (memLp_const (populationGrad loss 𝒟 θ))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable
      (fun z ↦ ‖sampleGrad loss θ z - populationGrad loss 𝒟 θ‖ ^ 2) (Measure.map Z ℙ) := by
    rw [hZ.map_eq]
    exact hsub
  rw [← integral_map hZ.aemeasurable hmeas, hZ.map_eq, singleSampleGradVar_def]

/-- Each agent's empirical minibatch stochastic gradient belongs to `L²(ℙ)`. -/
theorem memLp_agentStochGradVec {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : MemLp (sampleGrad loss θ) 2 𝒟) (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (k : Fin K) (s : ℕ) (hs : s ≤ n) :
    MemLp (agentStochGradVec loss θ Z k s hs) 2 ℙ := by
  have hfun : agentStochGradVec loss θ Z k s hs =
      fun ω ↦ (s : ℝ)⁻¹ • ∑ i : Fin s, sampleGrad loss θ (Z k (Fin.castLE hs i) ω) :=
    funext (agentStochGradVec_def loss θ Z k s hs)
  rw [hfun]
  exact (memLp_finsetSum Finset.univ fun i _ ↦
    memLp_sampleGrad_comp ℙ 𝒟 loss θ hg (hZ_law k (Fin.castLE hs i))).const_smul (s : ℝ)⁻¹

/-- For any positive minibatch size `s > 0`, an agent's stochastic gradient is an unbiased
estimator of the population gradient. -/
theorem integral_agentStochGradVec_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵) (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (k : Fin K) {s : ℕ} (hs_pos : 0 < s) (hs : s ≤ n) :
    ∫ ω, agentStochGradVec loss θ Z k s hs ω ∂ℙ = populationGrad loss 𝒟 θ := by
  simp only [agentStochGradVec_def]
  rw [integral_smul, integral_finsetSum Finset.univ fun i _ ↦
    (memLp_sampleGrad_comp ℙ 𝒟 loss θ hg (hZ_law k (Fin.castLE hs i))).integrable one_le_two]
  have hsum : ∑ i : Fin s, ∫ ω, sampleGrad loss θ (Z k (Fin.castLE hs i) ω) ∂ℙ =
      s • populationGrad loss 𝒟 θ := by
    rw [Finset.sum_congr rfl fun i _ ↦
      integral_sampleGrad_comp ℙ 𝒟 loss θ hloss hg (hZ_law k (Fin.castLE hs i)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ s, inv_smul_smul₀ hs0]

/-- For any positive minibatch size `s > 0`, the mean-squared error of agent `k`'s stochastic
gradient equals `singleSampleGradVar loss 𝒟 θ / s`. -/
theorem integral_norm_agentStochGradVec_sub_sq_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (k : Fin K) {s : ℕ} (hs_pos : 0 < s) (hs : s ≤ n) :
    ∫ ω, ‖agentStochGradVec loss θ Z k s hs ω - populationGrad loss 𝒟 θ‖ ^ 2 ∂ℙ =
      singleSampleGradVar loss 𝒟 θ / s := by
  set m := populationGrad loss 𝒟 θ
  set g' := hg.aestronglyMeasurable.mk (sampleGrad loss θ)
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hs_pos.ne'
  have hdev : ∀ ω, agentStochGradVec loss θ Z k s hs ω - m =
      (s : ℝ)⁻¹ • ∑ i : Fin s, (sampleGrad loss θ (Z k (Fin.castLE hs i) ω) - m) := by
    intro ω
    rw [agentStochGradVec_def, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ s, inv_smul_smul₀ hs0]
  simp_rw [hdev, norm_smul, mul_pow, norm_inv, Real.norm_natCast, inv_pow]
  rw [integral_const_mul]
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin s)),
      MemLp (fun ω ↦ sampleGrad loss θ (Z k (Fin.castLE hs i) ω) - m) 2 ℙ := fun i _ ↦
    (memLp_sampleGrad_comp ℙ 𝒟 loss θ hg (hZ_law k (Fin.castLE hs i))).sub (memLp_const m)
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin s)),
      ∫ ω, (sampleGrad loss θ (Z k (Fin.castLE hs i) ω) - m) ∂ℙ = 0 := by
    intro i _
    rw [integral_sub
      ((memLp_sampleGrad_comp ℙ 𝒟 loss θ hg (hZ_law k (Fin.castLE hs i))).integrable one_le_two)
      (integrable_const m),
      integral_sampleGrad_comp ℙ 𝒟 loss θ hloss hg (hZ_law k (Fin.castLE hs i))]
    simp [m]
  have hindep : Set.Pairwise ↑(Finset.univ : Finset (Fin s)) fun i j ↦
      ProbabilityTheory.IndepFun
        (fun ω ↦ sampleGrad loss θ (Z k (Fin.castLE hs i) ω) - m)
        (fun ω ↦ sampleGrad loss θ (Z k (Fin.castLE hs j) ω) - m) ℙ := by
    intro i _ j _ hij
    have hpne : (k, Fin.castLE hs i) ≠ (k, Fin.castLE hs j) := by
      intro h
      exact hij (Fin.castLE_injective hs (Prod.mk.inj h).2)
    have hind : ProbabilityTheory.IndepFun
        (Z k (Fin.castLE hs i)) (Z k (Fin.castLE hs j)) ℙ :=
      hZ_indep.indepFun hpne
    have hindg : ProbabilityTheory.IndepFun
        (fun ω ↦ g' (Z k (Fin.castLE hs i) ω))
        (fun ω ↦ g' (Z k (Fin.castLE hs j) ω)) ℙ :=
      hind.comp hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
        hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hmk_i : g' =ᵐ[Measure.map (Z k (Fin.castLE hs i)) ℙ] sampleGrad loss θ := by
      rw [(hZ_law k (Fin.castLE hs i)).map_eq]
      exact hg.aestronglyMeasurable.ae_eq_mk.symm
    have hmk_j : g' =ᵐ[Measure.map (Z k (Fin.castLE hs j)) ℙ] sampleGrad loss θ := by
      rw [(hZ_law k (Fin.castLE hs j)).map_eq]
      exact hg.aestronglyMeasurable.ae_eq_mk.symm
    have hae_i : (fun ω ↦ g' (Z k (Fin.castLE hs i) ω)) =ᵐ[ℙ]
        (fun ω ↦ sampleGrad loss θ (Z k (Fin.castLE hs i) ω)) :=
      ae_eq_comp (hZ_law k (Fin.castLE hs i)).aemeasurable hmk_i
    have hae_j : (fun ω ↦ g' (Z k (Fin.castLE hs j) ω)) =ᵐ[ℙ]
        (fun ω ↦ sampleGrad loss θ (Z k (Fin.castLE hs j) ω)) :=
      ae_eq_comp (hZ_law k (Fin.castLE hs j)).aemeasurable hmk_j
    exact (hindg.congr hae_i hae_j).comp (measurable_sub_const m) (measurable_sub_const m)
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hmem hmean hindep]
  have hsum : ∑ i : Fin s, ∫ ω, ‖sampleGrad loss θ (Z k (Fin.castLE hs i) ω) - m‖ ^ 2 ∂ℙ =
      s * singleSampleGradVar loss 𝒟 θ := by
    rw [Finset.sum_congr rfl fun i _ ↦
      integral_norm_sampleGrad_sub_sq_comp ℙ 𝒟 loss θ hg (hZ_law k (Fin.castLE hs i)),
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]
  field_simp

/-- Distinct agents `k₁ ≠ k₂` produce independent stochastic gradient vectors. -/
theorem indepFun_agentStochGradVec {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : MemLp (sampleGrad loss θ) 2 𝒟) (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    {k₁ k₂ : Fin K} (hk : k₁ ≠ k₂) (s₁ s₂ : ℕ) (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n) :
    ProbabilityTheory.IndepFun
      (agentStochGradVec loss θ Z k₁ s₁ hs₁) (agentStochGradVec loss θ Z k₂ s₂ hs₂) ℙ := by
  set g' := hg.aestronglyMeasurable.mk (sampleGrad loss θ)
  have hg'_meas : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  set S₁ : Finset (Fin K × Fin n) :=
    Finset.univ.image fun i : Fin s₁ ↦ (k₁, Fin.castLE hs₁ i)
  set S₂ : Finset (Fin K × Fin n) :=
    Finset.univ.image fun i : Fin s₂ ↦ (k₂, Fin.castLE hs₂ i)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases Finset.mem_image.1 hp₁ with ⟨i₁, _, rfl⟩
    rcases Finset.mem_image.1 hp₂ with ⟨i₂, _, h⟩
    exact hk (Prod.mk.inj h).1.symm
  have hind_fin : ProbabilityTheory.IndepFun
      (fun ω (p : S₁) ↦ Function.uncurry Z p ω)
      (fun ω (p : S₂) ↦ Function.uncurry Z p ω) ℙ :=
    hZ_indep.indepFun_finset₀ S₁ S₂ hdisj fun p ↦ (hZ_law p.1 p.2).aemeasurable
  let φ₁ : (S₁ → 𝒵) → EuclideanSpace ℝ (Fin d) := fun u ↦
    (s₁ : ℝ)⁻¹ • ∑ i : Fin s₁,
      g' (u ⟨(k₁, Fin.castLE hs₁ i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  let φ₂ : (S₂ → 𝒵) → EuclideanSpace ℝ (Fin d) := fun u ↦
    (s₂ : ℝ)⁻¹ • ∑ i : Fin s₂,
      g' (u ⟨(k₂, Fin.castLE hs₂ i), Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
  have hφ₁ : Measurable φ₁ := by fun_prop
  have hφ₂ : Measurable φ₂ := by fun_prop
  have hae₁ : (fun ω ↦ φ₁ (fun p : S₁ ↦ Function.uncurry Z p ω)) =ᵐ[ℙ]
      agentStochGradVec loss θ Z k₁ s₁ hs₁ := by
    have hall : ∀ᵐ ω ∂ℙ, ∀ i : Fin s₁,
        g' (Z k₁ (Fin.castLE hs₁ i) ω) = sampleGrad loss θ (Z k₁ (Fin.castLE hs₁ i) ω) := by
      refine ae_all_iff.2 fun i ↦ ?_
      have hmk : g' =ᵐ[Measure.map (Z k₁ (Fin.castLE hs₁ i)) ℙ] sampleGrad loss θ := by
        rw [(hZ_law k₁ (Fin.castLE hs₁ i)).map_eq]
        exact hg.aestronglyMeasurable.ae_eq_mk.symm
      exact ae_eq_comp (hZ_law k₁ (Fin.castLE hs₁ i)).aemeasurable hmk
    filter_upwards [hall] with ω hω
    simp only [φ₁, Function.uncurry_apply_pair, agentStochGradVec_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  have hae₂ : (fun ω ↦ φ₂ (fun p : S₂ ↦ Function.uncurry Z p ω)) =ᵐ[ℙ]
      agentStochGradVec loss θ Z k₂ s₂ hs₂ := by
    have hall : ∀ᵐ ω ∂ℙ, ∀ i : Fin s₂,
        g' (Z k₂ (Fin.castLE hs₂ i) ω) = sampleGrad loss θ (Z k₂ (Fin.castLE hs₂ i) ω) := by
      refine ae_all_iff.2 fun i ↦ ?_
      have hmk : g' =ᵐ[Measure.map (Z k₂ (Fin.castLE hs₂ i)) ℙ] sampleGrad loss θ := by
        rw [(hZ_law k₂ (Fin.castLE hs₂ i)).map_eq]
        exact hg.aestronglyMeasurable.ae_eq_mk.symm
      exact ae_eq_comp (hZ_law k₂ (Fin.castLE hs₂ i)).aemeasurable hmk
    filter_upwards [hall] with ω hω
    simp only [φ₂, Function.uncurry_apply_pair, agentStochGradVec_def]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hω i
  exact (hind_fin.comp hφ₁ hφ₂).congr hae₁ hae₂

end AgentMoments

section ServerAggregationMoments

private lemma aggGradEstimate_agentGradReport_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (Z : Fin K → Fin n → Ω → 𝒵) (S : Fin K → Fin (n + 1)) (ω : Ω) :
    aggGradEstimate
        (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) =
      ((Finset.univ.filter fun k ↦ S k ≠ 0).card : ℝ)⁻¹ •
        ∑ k ∈ Finset.univ.filter fun k ↦ S k ≠ 0,
          agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω := by
  rw [aggGradEstimate_def, participatingAgents_agentGradReport]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : (S k : ℕ) ≠ 0 := mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hk).2
  rw [agentGradReport_of_ne_zero loss θ Z k (S k) hk0 (Nat.lt_succ_iff.mp (S k).isLt) ω]
  rfl

/-- The server's aggregate gradient estimate over agent reports belongs to `L²(ℙ)`. -/
theorem memLp_aggGradEstimate_agentGradReport {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hg : MemLp (sampleGrad loss θ) 2 𝒟) (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (S : Fin K → Fin (n + 1)) :
    MemLp (fun ω ↦ aggGradEstimate
      fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) 2 ℙ := by
  simp_rw [aggGradEstimate_agentGradReport_eq]
  exact (memLp_finsetSum (Finset.univ.filter fun k ↦ S k ≠ 0) fun k _ ↦
    memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law k (S k)
      (Nat.lt_succ_iff.mp (S k).isLt)).const_smul
    (((Finset.univ.filter fun k ↦ S k ≠ 0).card : ℝ)⁻¹)

/-- When at least one agent participates (`∃ k, S k ≠ 0`), the server's aggregate gradient
estimate is an unbiased estimator of the population gradient. -/
theorem integral_aggGradEstimate_agentGradReport_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵) (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (S : Fin K → Fin (n + 1)) (hS : ∃ k, S k ≠ 0) :
    ∫ ω, aggGradEstimate
        (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) ∂ℙ =
      populationGrad loss 𝒟 θ := by
  simp_rw [aggGradEstimate_agentGradReport_eq]
  set P := Finset.univ.filter fun k ↦ S k ≠ 0
  have hP_ne : P.Nonempty := by
    rcases hS with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  have hP_card0 : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP_ne.card_pos.ne'
  rw [integral_smul, integral_finsetSum P fun k _ ↦
    (memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law k (S k)
      (Nat.lt_succ_iff.mp (S k).isLt)).integrable one_le_two]
  have hsum : ∑ k ∈ P, ∫ ω,
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω ∂ℙ =
      P.card • populationGrad loss 𝒟 θ := by
    rw [Finset.sum_congr rfl fun k hk ↦ ?_, Finset.sum_const]
    have hk_pos : 0 < (S k : ℕ) :=
      Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hk).2)
    exact integral_agentStochGradVec_eq ℙ 𝒟 loss θ hloss hg Z hZ_law k hk_pos
      (Nat.lt_succ_iff.mp (S k).isLt)
  rw [hsum, ← Nat.cast_smul_eq_nsmul ℝ P.card, inv_smul_smul₀ hP_card0]

/-- When at least one agent participates (`∃ k, S k ≠ 0`), the mean-squared error of the
server's aggregate gradient estimate equals the average of the participating agents' gradient
variances divided by the number of participating agents. -/
theorem integral_norm_aggGradEstimate_agentGradReport_sub_sq_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (S : Fin K → Fin (n + 1)) (hS : ∃ k, S k ≠ 0) :
    ∫ ω, ‖aggGradEstimate
        (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) -
      populationGrad loss 𝒟 θ‖ ^ 2 ∂ℙ =
      (((Finset.univ.filter fun k ↦ S k ≠ 0).card : ℝ) ^ 2)⁻¹ *
        ∑ k ∈ Finset.univ.filter fun k ↦ S k ≠ 0,
          singleSampleGradVar loss 𝒟 θ / (S k : ℝ) := by
  set m := populationGrad loss 𝒟 θ
  set P := Finset.univ.filter fun k ↦ S k ≠ 0
  have hP_ne : P.Nonempty := by
    rcases hS with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
  have hP_card0 : (P.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hP_ne.card_pos.ne'
  simp_rw [aggGradEstimate_agentGradReport_eq]
  have hdev : ∀ ω, ((P.card : ℝ)⁻¹ • ∑ k ∈ P,
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) - m =
      (P.card : ℝ)⁻¹ • ∑ k ∈ P,
        (agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω - m) := by
    intro ω
    rw [Finset.sum_sub_distrib, Finset.sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ P.card,
      inv_smul_smul₀ hP_card0]
  change ∫ ω, ‖((P.card : ℝ)⁻¹ • ∑ k ∈ P,
      agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) - m‖ ^ 2 ∂ℙ =
    ((P.card : ℝ) ^ 2)⁻¹ * ∑ k ∈ P, singleSampleGradVar loss 𝒟 θ / (S k : ℝ)
  simp_rw [hdev, norm_smul, mul_pow, norm_inv, Real.norm_natCast, inv_pow]
  rw [integral_const_mul]
  have hmem : ∀ k ∈ P, MemLp
      (fun ω ↦ agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω - m) 2 ℙ :=
    fun k _ ↦ (memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law k (S k)
      (Nat.lt_succ_iff.mp (S k).isLt)).sub (memLp_const m)
  have hmean : ∀ k ∈ P, ∫ ω,
      (agentStochGradVec loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω - m) ∂ℙ = 0 := by
    intro k hk
    have hk_pos : 0 < (S k : ℕ) :=
      Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hk).2)
    rw [integral_sub
      ((memLp_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_law k (S k)
        (Nat.lt_succ_iff.mp (S k).isLt)).integrable one_le_two)
      (integrable_const m),
      integral_agentStochGradVec_eq ℙ 𝒟 loss θ hloss hg Z hZ_law k hk_pos
        (Nat.lt_succ_iff.mp (S k).isLt)]
    simp [m]
  have hindep : Set.Pairwise ↑P fun k₁ k₂ ↦ ProbabilityTheory.IndepFun
      (fun ω ↦ agentStochGradVec loss θ Z k₁ (S k₁) (Nat.lt_succ_iff.mp (S k₁).isLt) ω - m)
      (fun ω ↦ agentStochGradVec loss θ Z k₂ (S k₂) (Nat.lt_succ_iff.mp (S k₂).isLt) ω - m) ℙ :=
    fun k₁ _ k₂ _ hk ↦
      (indepFun_agentStochGradVec ℙ 𝒟 loss θ hg Z hZ_indep hZ_law hk _ _ _ _).comp
        (measurable_sub_const m) (measurable_sub_const m)
  rw [TauCeti.integral_norm_sum_sq_of_pairwise_indepFun hmem hmean hindep]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_pos : 0 < (S k : ℕ) :=
    Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.1 (Finset.mem_filter.1 hk).2)
  exact integral_norm_agentStochGradVec_sub_sq_eq ℙ 𝒟 loss θ hloss hg Z hZ_indep hZ_law k hk_pos
    (Nat.lt_succ_iff.mp (S k).isLt)

/-- When `0 < K` and all agents choose the cooperative minibatch size `ν ≠ 0`, the mean-squared
error of the server's aggregate gradient estimate equals
`singleSampleGradVar loss 𝒟 θ / (K * ν)`. -/
theorem integral_norm_aggGradEstimate_coop_sq_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵) [IsProbabilityMeasure 𝒟]
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d))
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵)
    (hZ_indep : ProbabilityTheory.iIndepFun (Function.uncurry Z) ℙ)
    (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (hK : 0 < K) (ν : Fin (n + 1)) (hν : ν ≠ 0) :
    ∫ ω, ‖aggGradEstimate
        (fun k ↦ agentGradReport loss θ Z k ν (Nat.lt_succ_iff.mp ν.isLt) ω) -
      populationGrad loss 𝒟 θ‖ ^ 2 ∂ℙ =
      singleSampleGradVar loss 𝒟 θ / (K * (ν : ℝ)) := by
  have hS : ∃ _k : Fin K, ν ≠ 0 := ⟨⟨0, hK⟩, hν⟩
  rw [integral_norm_aggGradEstimate_agentGradReport_sub_sq_eq
    ℙ 𝒟 loss θ hloss hg Z hZ_indep hZ_law (fun _ ↦ ν) hS]
  have hfilt : (Finset.univ.filter fun _ : Fin K ↦ ν ≠ 0) = Finset.univ := by
    ext k
    simp [hν]
  rw [hfilt, Finset.card_univ, Fintype.card_fin, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hK.ne'
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (mt Fin.val_eq_zero_iff.1 hν)
  field_simp

/-- When at least one agent participates (`∃ k, S k ≠ 0`), the distributed SGD update
`sgdStep θ η` has expectation `θ - η • populationGrad loss 𝒟 θ`. -/
theorem integral_sgdStep_eq {K n d : ℕ} {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] (ℙ : Measure Ω) [IsProbabilityMeasure ℙ]
    [MeasurableSpace 𝒵] (𝒟 : Measure 𝒵)
    (loss : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (θ : EuclideanSpace ℝ (Fin d)) (η : ℝ)
    (hloss : IsDifferentiableLoss loss 𝒟) (hg : MemLp (sampleGrad loss θ) 2 𝒟)
    (Z : Fin K → Fin n → Ω → 𝒵) (hZ_law : ∀ k i, ProbabilityTheory.HasLaw (Z k i) 𝒟 ℙ)
    (S : Fin K → Fin (n + 1)) (hS : ∃ k, S k ≠ 0) :
    ∫ ω, sgdStep θ η
        (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) ∂ℙ =
      θ - η • populationGrad loss 𝒟 θ := by
  have hpt : ∀ ω, sgdStep θ η
      (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) =
      θ - η • aggGradEstimate
        (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω) := by
    intro ω
    rw [sgdStep_def, participatingAgents_agentGradReport]
    rcases hS with ⟨k, hk⟩
    have hne : (Finset.univ.filter fun j : Fin K ↦ S j ≠ 0).Nonempty :=
      ⟨k, Finset.mem_filter.2 ⟨Finset.mem_univ k, hk⟩⟩
    simp [hne]
  simp_rw [hpt]
  have hint : Integrable (fun ω ↦ η • aggGradEstimate
      (fun k ↦ agentGradReport loss θ Z k (S k) (Nat.lt_succ_iff.mp (S k).isLt) ω)) ℙ :=
    ((memLp_aggGradEstimate_agentGradReport ℙ 𝒟 loss θ hg Z hZ_law S).integrable
      one_le_two).smul η
  rw [integral_sub (integrable_const θ) hint, integral_const, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_smul, integral_smul,
    integral_aggGradEstimate_agentGradReport_eq ℙ 𝒟 loss θ hloss hg Z hZ_law S hS]

end ServerAggregationMoments

end Papers.arxiv_2212_02049
