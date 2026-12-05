module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.DeterministicRegret
public import Papers.arxiv_2203_02128.SubgaussianConfidence
public import PaperLib.Probability.Martingale.Azuma

import PaperLib.Probability.Concentration.GaussianLinearForm
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Moments.Azuma

/-!
# Stochastic-Context DRBO Regret Analysis, Adaptive Schedules, and Population Bounds

Formalizes the stochastic-context Azuma–Hoeffding context-drift concentration bounds,
context-augmented filtration GP confidence bounds, high-probability repaired Theorems 11 and 4
(and Theorem 14; under conditionally sub-Gaussian, bounded zero-mean, and independent Gaussian
observation noise), adaptive radius regret corollaries, and population-containment bounds from
Sections 3.2 and C.2 of *Distributionally Robust Bayesian Optimization with $\varphi$-divergences*
(`arXiv:2203.02128v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Azuma–Hoeffding context-drift tail bounds**: `measurable_gpPosteriorStd_prod`,
  `azuma_gpPosteriorStd_context_drift_le`, `azuma_gpPosteriorStd_context_drift_lt`.
* **Context-augmented filtration & independent/Gaussian confidence**:
  `contextAugmentedFiltration`, `anytime_gp_confidence_bound_of_indep`,
  `anytime_gp_confidence_bound_gaussian_pred`, `sum_adaptiveEps_gammaTV_range_le_sqrt`,
  `sum_adaptiveEps_gammaChiSq_range_le_sqrt`, `sum_adaptiveEps_gammaKLRepaired_range_le_sqrt`,
  `adaptiveEps_chiSq_le_three`.
* **High-probability DRBO regret (Theorems 4, 11, and 14)**: `gpDrboMaxAcq`, `gpDrboRegretBound`,
  `theorem4_phi_regret_prob_of_alphaTV_condSubgaussian`,
  `theorem4_phi_regret_prob_of_alphaTV_bounded_noise`,
  `theorem4_phi_regret_prob_of_alphaTV_gaussian`, `theorem11_tv_regret_prob_condSubgaussian`,
  `theorem11_tv_regret_prob_bounded_noise`, `theorem11_tv_regret_prob_gaussian`,
  `theorem4_phi_regret_prob_of_alphaPhi_condSubgaussian`,
  `theorem4_phi_regret_prob_of_alphaPhi_bounded_noise`,
  `theorem4_phi_regret_prob_of_alphaPhi_gaussian`,
  `theorem4_chiSq_regret_prob_of_alphaChiSq_condSubgaussian`,
  `theorem4_chiSq_regret_prob_of_alphaChiSq_bounded_noise`,
  `theorem4_chiSq_regret_prob_of_alphaChiSq_gaussian`, `theorem11_tv_regret_adaptive_prob`,
  `theorem4_chiSq_regret_adaptive_prob`, `theorem4_kl_regret_adaptive_prob`.
* **Population containment bounds**: `population_contextual_lower_bound_of_mem_phiDroBall`,
  `population_contextual_gap_le_robustRegret`.

## Source correspondence

* Section 3.2 (`content/theory.tex:175-197`) and Appendix B
  (`content/appendix_August.tex:166-272`): repaired Theorems 11, 4, and 14
  (`theorem11_tv_regret_prob_*`, `theorem4_*_regret_prob_*`, adaptive radius corollaries).
* Appendix C.2 (`content/appendix_August.tex:411-413`): `population_contextual_*`.
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

section Helpers

private lemma integral_const_prob_regret {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsProbabilityMeasure μ] (a : ℝ) : ∫ _ : C, a ∂μ = a := by
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integrable_of_bdd_meas_regret {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {m M : ℝ} (hle : ∀ c, m ≤ h c)
    (hge : ∀ c, h c ≤ M) : Integrable h μ :=
  Integrable.of_mem_Icc m M hm.aemeasurable (ae_of_all _ fun c ↦ ⟨hle c, hge c⟩)

private lemma compl_ge_of_bad_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {bad : Set Ω} {δ : ℝ} (hbad : P.real bad ≤ δ) :
    ENNReal.ofReal (1 - δ) ≤ P badᶜ := by
  have h1 : (1 : ℝ) ≤ P.real bad + (P badᶜ).toReal := by
    rw [measureReal_def, ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
      ← ENNReal.toReal_one]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      (by rw [← measure_univ (μ := P), ← Set.union_compl_self bad]; exact measure_union_le _ _)
  simpa only [ENNReal.ofReal_toReal (measure_ne_top P badᶜ)] using
    ENNReal.ofReal_le_ofReal (by linarith : 1 - δ ≤ (P badᶜ).toReal)

end Helpers

/-! ### 1. Azuma–Hoeffding Context-Drift Bounds and Predictable Confidence -/

section StochasticContextAndSchedules

/-- Joint measurability of `gpPosteriorStd k σ_f D (x, c)` in `(D, x, c)`. -/
theorem measurable_gpPosteriorStd_prod {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {k : X × C → X × C → ℝ} (hk_meas : Measurable (Function.uncurry k)) (σ_f : ℝ) (t : ℕ) :
    Measurable fun q : ((Fin t → X × C) × X) × C ↦ gpPosteriorStd k σ_f q.1.1 (q.1.2, q.2) := by
  have hD : Measurable fun q : ((Fin t → X × C) × X) × C ↦ q.1.1 :=
    measurable_fst.comp measurable_fst
  have hz : Measurable fun q : ((Fin t → X × C) × X) × C ↦ (q.1.2, q.2) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  simp only [gpPosteriorStd_def]
  exact Real.continuous_sqrt.measurable.comp (measurable_gpPosteriorVar_eval σ_f
    (fun i j ↦ hk_meas.comp
      (((measurable_pi_apply i).comp hD).prodMk ((measurable_pi_apply j).comp hD)))
    (fun i ↦ hk_meas.comp (hz.prodMk ((measurable_pi_apply i).comp hD)))
    (hk_meas.comp (hz.prodMk hz)))

/-- **Azuma–Hoeffding context-drift tail bound** for `1 ≤ T` and `0 < β T`. -/
theorem azuma_gpPosteriorStd_context_drift_le {Ω X C : Type*} [MeasurableSpace X]
    [MeasurableSpace C] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : X × C → X × C → ℝ} (hk : IsCovarianceKernel k)
    (hk_meas : Measurable (Function.uncurry k)) (hdiag : ∀ z, k z z ≤ 1) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) (x : Ω → ℕ → X) (hx : ∀ t, Measurable[ℱ t] fun ω ↦ x ω t) (c : Ω → ℕ → C)
    (hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t) (p : ℕ → Measure C)
    (hlaw : ∀ t, P.map (fun ω ↦ c ω t) = p t)
    (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance) (ℱ t) P)
    (β : ℕ → ℝ) (hβ_nn : ∀ t, 0 ≤ β t) {T : ℕ} (hT : 1 ≤ T) (hβ_pos : 0 < β T)
    (hβ_mono : ∀ t < T, β t ≤ β T) {δ_az : ℝ} (hδ_az : 0 < δ_az) (hδ_az1 : δ_az ≤ 1) :
    P.real {ω | 2 * Real.sqrt (2 * (T : ℝ) * β T * Real.log (1 / δ_az)) ≤
      ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f
        (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c') ∂(p t)) -
        gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c ω t))} ≤
      δ_az := by
  let g : ∀ t : ℕ, ((Fin t → X × C) × X) × C → ℝ :=
    fun _ q ↦ gpPosteriorStd k σ_f q.1.1 (q.1.2, q.2)
  have hg : ∀ t, StronglyMeasurable (g t) :=
    fun t ↦ (measurable_gpPosteriorStd_prod hk_meas σ_f t).stronglyMeasurable
  let X_t : ∀ t : ℕ, Ω → (Fin t → X × C) × X :=
    fun t ω ↦ (prefixDataset (fun i ↦ (x ω i, c ω i)) t, x ω t)
  have hX : ∀ t, Measurable[ℱ t] (X_t t) := fun t ↦ by
    dsimp [X_t]; simp_rw [prefixDataset_def]
    exact ((@measurable_pi_iff Ω (Fin t) (fun _ ↦ X × C) (ℱ t) _ _).mpr fun i : Fin t ↦
      ((hx i.val).mono (ℱ.mono i.isLt.le) le_rfl).prodMk
        ((hc i.val).mono (ℱ.mono (Nat.succ_le_of_lt i.isLt)) le_rfl)).prodMk (hx t)
  have hc_m : ∀ t, Measurable fun ω ↦ c ω t := fun t ↦ (hc t).mono (ℱ.le (t + 1)) le_rfl
  have hp : ∀ t, IsProbabilityMeasure (p t) :=
    fun t ↦ hlaw t ▸ (Measure.isProbabilityMeasure_map_iff (hc_m t).aemeasurable).mpr inferInstance
  let σ_std : ℕ → Ω → ℝ := fun t ω ↦ g t (X_t t ω, c ω t)
  let E_std : ℕ → Ω → ℝ := fun t ω ↦ ∫ c', g t (X_t t ω, c') ∂(p t)
  have hσ_bd : ∀ t ω, 0 ≤ σ_std t ω ∧ σ_std t ω ≤ 1 :=
    fun t ω ↦ ⟨gpPosteriorStd_nonneg k σ_f _ _, gpPosteriorStd_le_one hk hσ _ (hdiag _)⟩
  have hE_bd : ∀ t ω, 0 ≤ E_std t ω ∧ E_std t ω ≤ 1 := fun t ω ↦
    let _ := hp t; ⟨integral_nonneg fun _ ↦ gpPosteriorStd_nonneg k σ_f _ _, (integral_mono
      (integrable_of_bdd_meas_regret (p t) (measurable_gpPosteriorStd_snd hk_meas σ_f _ _) (fun _ ↦
        gpPosteriorStd_nonneg k σ_f _ _) (fun _ ↦ gpPosteriorStd_le_one hk hσ _ (hdiag _)))
      (integrable_const _) fun _ ↦ gpPosteriorStd_le_one hk hσ _ (hdiag _)).trans_eq
      (integral_const_prob_regret (p t) 1)⟩
  let I : ℕ → Ω → ℝ := fun t ω ↦ 2 * Real.sqrt (β t) * (E_std t ω - σ_std t ω)
  have hE_sm : ∀ t, StronglyMeasurable[ℱ t] (E_std t) :=
    fun t ↦ let _ := hp t; (hg t).integral_prod_right'.comp_measurable (hX t)
  have hσ_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (σ_std t) := fun t ↦ ((hg t).measurable.comp
    (((hX t).mono (ℱ.mono (Nat.le_succ t)) le_rfl).prodMk (hc t))).stronglyMeasurable
  have hI_sm : ∀ t, StronglyMeasurable[ℱ (t + 1)] (I t) := fun t ↦
    (((hE_sm t).mono (ℱ.mono (Nat.le_succ t))).sub (hσ_sm t)).const_mul (2 * Real.sqrt (β t))
  have hI_bd : ∀ t ω, |I t ω| ≤ 2 * Real.sqrt (β t) := fun t ω ↦ by
    have hdiff : |E_std t ω - σ_std t ω| ≤ 1 := abs_le.mpr
      ⟨by linarith [(hE_bd t ω).1, (hσ_bd t ω).2], by linarith [(hE_bd t ω).2, (hσ_bd t ω).1]⟩
    simpa [I, abs_mul, abs_of_nonneg (Real.sqrt_nonneg (β t))] using
      mul_le_of_le_one_right (by positivity : 0 ≤ 2 * Real.sqrt (β t)) hdiff
  have hI_int : ∀ t, Integrable (I t) P := fun t ↦ Integrable.of_bound ((hI_sm t).mono
    (ℱ.le (t + 1))).aestronglyMeasurable (2 * Real.sqrt (β t))
    (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hI_bd t ω)
  have hI_ce : ∀ t, P[I t | ℱ t] ≤ᵐ[P] fun _ ↦ (0 : ℝ) := fun t ↦ by
    have hE_int : Integrable (E_std t) P := Integrable.of_bound ((hE_sm t).mono
      (ℱ.le t)).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hE_bd t ω).1] using (hE_bd t ω).2)
    have hσ_int : Integrable (σ_std t) P := Integrable.of_bound ((hσ_sm t).mono
      (ℱ.le (t + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        simpa [Real.norm_eq_abs, abs_of_nonneg (hσ_bd t ω).1] using (hσ_bd t ω).2)
    have hce_σ : P[σ_std t | ℱ t] =ᵐ[P] E_std t := by
      simpa only [E_std, hlaw t] using
        TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
          (ℱ.le t) (hX t) (hc_m t) (hindep t) (hg t) hσ_int
    have hce_E := condExp_of_stronglyMeasurable (ℱ.le t) (hE_sm t) hE_int
    change P[(2 * Real.sqrt (β t)) • (E_std t - σ_std t) | ℱ t] ≤ᵐ[P] _
    filter_upwards [condExp_smul (2 * Real.sqrt (β t)) (E_std t - σ_std t) (ℱ t),
      condExp_sub hE_int hσ_int (ℱ t), hce_σ] with ω hsm hsub hσ_eq
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hsm hsub ⊢
    rw [hsm, hsub, hce_E, hσ_eq, sub_self, mul_zero]
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (1 / δ_az) := Real.log_nonneg ((one_le_div hδ_az).mpr hδ_az1)
  have htail := (supermartingale_sum_sub_mul_of_condExp_le hI_sm hI_int hI_ce
      ).measureReal_sub_ge_le_exp_const (p := 2 * Real.sqrt (β T)) (by positivity) T
    (fun t ht ↦ ae_of_all _ fun ω ↦ by
      rw [show ((∑ k ∈ Finset.range (t + 1), I k ω) - ((t + 1 : ℕ) : ℝ) * 0) -
        ((∑ k ∈ Finset.range t, I k ω) - (t : ℝ) * 0) = I t ω by simp [Finset.sum_range_succ]]
      exact (hI_bd t ω).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hβ_mono t ht)) zero_le_two))
    (ε := 2 * Real.sqrt (2 * (T : ℝ) * β T * Real.log (1 / δ_az))) (by positivity)
  have hexp_eq : Real.exp (-(2 * Real.sqrt (2 * (T : ℝ) * β T * Real.log (1 / δ_az))) ^ 2 /
      (2 * (T : ℝ) * (2 * Real.sqrt (β T)) ^ 2)) = δ_az := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (hβ_nn T)]
    have hden : 2 * (T : ℝ) * (2 ^ 2 * β T) ≠ 0 := by positivity
    rw [show -(2 ^ 2 * (2 * (T : ℝ) * β T * Real.log (1 / δ_az))) /
      (2 * (T : ℝ) * (2 ^ 2 * β T)) = -Real.log (1 / δ_az) by field_simp [hden],
      one_div, Real.log_inv, neg_neg, Real.exp_log hδ_az]
  rw [hexp_eq] at htail
  simpa only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, sub_zero, mul_zero,
    I] using htail

/-- Strict-threshold Azuma context-drift tail bound holding for all `T : ℕ` and `0 ≤ β T`. -/
theorem azuma_gpPosteriorStd_context_drift_lt {Ω X C : Type*} [MeasurableSpace X]
    [MeasurableSpace C] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {k : X × C → X × C → ℝ} (hk : IsCovarianceKernel k)
    (hk_meas : Measurable (Function.uncurry k)) (hdiag : ∀ z, k z z ≤ 1) {σ_f : ℝ}
    (hσ : σ_f ≠ 0) (x : Ω → ℕ → X) (hx : ∀ t, Measurable[ℱ t] fun ω ↦ x ω t) (c : Ω → ℕ → C)
    (hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t) (p : ℕ → Measure C)
    (hlaw : ∀ t, P.map (fun ω ↦ c ω t) = p t)
    (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance) (ℱ t) P)
    (β : ℕ → ℝ) (hβ_nn : ∀ t, 0 ≤ β t) (T : ℕ) (hβ_mono : ∀ t < T, β t ≤ β T)
    {δ_az : ℝ} (hδ_az : 0 < δ_az) (hδ_az1 : δ_az ≤ 1) :
    P.real {ω | 2 * Real.sqrt (2 * (T : ℝ) * β T * Real.log (1 / δ_az)) <
      ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f
        (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c') ∂(p t)) -
        gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c ω t))} ≤
      δ_az := by
  rcases Nat.eq_zero_or_pos T with rfl | hT; · simp [hδ_az.le]
  rcases eq_or_lt_of_le (hβ_nn T) with hβ0 | hβ_pos
  · have hz : ∀ t ∈ Finset.range T, β t = 0 := fun t ht ↦
      le_antisymm ((hβ_mono t (Finset.mem_range.mp ht)).trans hβ0.symm.le) (hβ_nn t)
    have hemp : ∀ ω, ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f
        (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c') ∂(p t)) - gpPosteriorStd k σ_f
        (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c ω t)) = 0 :=
      fun ω ↦ Finset.sum_eq_zero fun t ht ↦ by simp [hz t ht]
    simp_rw [← hβ0, hemp]; simp [hδ_az.le]
  exact (measureReal_mono (Set.ofPred_subset_ofPred.mpr fun _ h ↦ h.le)).trans
    (azuma_gpPosteriorStd_context_drift_le hk hk_meas hdiag hσ x hx c hc p hlaw hindep β
      hβ_nn hT hβ_pos hβ_mono hδ_az hδ_az1)

/-- Context-augmented filtration `ℱ'_t = ℱ_t ⊔ σ(c_t)` making `(x_t, c_t)` `ℱ'_t`-measurable. -/
def contextAugmentedFiltration {Ω C : Type*} [MeasurableSpace C] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (c : Ω → ℕ → C)
    (hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t) : Filtration ℕ mΩ where
  seq t := ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance
  mono' s t hst := by
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · exact sup_le ((ℱ.mono hst).trans le_sup_left)
        (((hc s).comap_le.trans (ℱ.mono (Nat.succ_le_of_lt hlt))).trans le_sup_left)
  le' t := sup_le (ℱ.le t) ((hc t).comap_le.trans (ℱ.le (t + 1)))

@[simp]
theorem contextAugmentedFiltration_seq_def {Ω C : Type*} [MeasurableSpace C]
    {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ) (c : Ω → ℕ → C)
    (hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t) (t : ℕ) :
    contextAugmentedFiltration ℱ c hc t =
      ℱ t ⊔ MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance := by rfl

/-- The base filtration `ℱ t` is coarser than `contextAugmentedFiltration ℱ c hc t`. -/
theorem le_contextAugmentedFiltration {Ω C : Type*} [MeasurableSpace C] {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (c : Ω → ℕ → C) (hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t)
    (t : ℕ) : ℱ t ≤ contextAugmentedFiltration ℱ c hc t := le_sup_left

/-- Anytime GP-RKHS confidence bound for independent sub-Gaussian noise (no
`StandardBorelSpace Ω`). -/
theorem anytime_gp_confidence_bound_of_indep {Ω Z : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (hk_meas : Measurable (Function.uncurry k))
    {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z) (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t)
    (η : Ω → ℕ → ℝ) (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance) (ℱ t) P)
    (hsubG : ∀ t, HasSubgaussianMGF (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t : ℕ, ∃ z : Z,
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z <
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
        (fun i ↦ f (D ω i.val) + η ω i.val) z - f z|} ≤ δ ∧
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t : ℕ, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
        (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z} := by
  have hB_nn : 0 ≤ B_f := (isRKHSBounded_iff.mp hf).1
  have hsm := supermartingale_gpSelfNormProcess_of_indep hk hk_meas hσ D hD η hη hindep hsubG
  let bad : Set Ω := {ω | ∃ t : ℕ, ∃ z : Z,
    Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
      gpPosteriorStd k σ_f (prefixDataset (D ω) t) z <
    |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
      (fun i ↦ f (D ω i.val) + η ω i.val) z - f z|}
  have hville : P.real bad ≤ δ := (measureReal_mono (by
    rintro ω ⟨t, z, hlt⟩; refine ⟨t, ?_⟩
    let D' := prefixDataset (D ω) t; let η' := prefixDataset (η ω) t
    have hdet := abs_gpPosteriorMean_sub_le_kernelNoiseQuad hk hσ D' hf η' z
    simp only [D', η', prefixDataset_apply] at hdet
    have hq_lt : datasetInfoGain k σ_f D' + 2 * Real.log (1 / δ) <
        (σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D' η' := by
      by_contra hle; push Not at hle
      have hrad : B_f + Real.sqrt ((σ_f ^ 2)⁻¹ * kernelNoiseQuad k σ_f D' η') ≤
          Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f D') δ) := by
        rw [sqrt_repairedBetaParam_eq hB_nn]; linarith [Real.sqrt_le_sqrt hle]
      linarith [hdet.trans (mul_le_mul_of_nonneg_right hrad (gpPosteriorStd_nonneg k σ_f _ z))]
    rw [gpSelfNormProcess_def, Real.rpow_def_of_pos (lt_of_lt_of_le zero_lt_one
      (one_le_det_infoGainMatrix hk σ_f _)), ← datasetInfoGain_def, ← Real.exp_add,
      ← Real.exp_log (div_pos one_pos hδ), mul_inv]
    exact Real.exp_le_exp.mpr (by dsimp [D', η'] at hq_lt; linarith))).trans
    ((hsm.measureReal_exists_ge_le_inv (fun t ↦ Eventually.of_forall fun ω ↦
      gpSelfNormProcess_nonneg hk σ_f _ _ t) (by simp) (div_pos one_pos hδ)).trans_eq
      (one_div_one_div δ))
  refine ⟨hville, ?_⟩; convert compl_ge_of_bad_le hville using 2; ext ω; simp [bad]

/-- Anytime GP-RKHS confidence bound for independent centered Gaussian noise along predictable
queries `D` (without `StandardBorelSpace Ω`). -/
theorem anytime_gp_confidence_bound_gaussian_pred {Ω Z : Type*} [MeasurableSpace Z]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {k : Z → Z → ℝ} (hk : IsCovarianceKernel k) (hk_meas : Measurable (Function.uncurry k))
    {σ_f : ℝ} (hσ : 0 < σ_f) (D : Ω → ℕ → Z) (hD : ∀ t, Measurable[ℱ t] fun ω ↦ D ω t)
    (η : Ω → ℕ → ℝ) (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t)
    (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance) (ℱ t) P)
    (hlaw : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P)
    {f : Z → ℝ} {B_f : ℝ} (hf : IsRKHSBounded k f B_f) {δ : ℝ} (hδ : 0 < δ) :
    P.real {ω | ∃ t : ℕ, ∃ z : Z,
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z <
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
        (fun i ↦ f (D ω i.val) + η ω i.val) z - f z|} ≤ δ ∧
    ENNReal.ofReal (1 - δ) ≤ P {ω | ∀ t : ℕ, ∀ z : Z,
      |gpPosteriorMean k σ_f (prefixDataset (D ω) t)
        (fun i ↦ f (D ω i.val) + η ω i.val) z - f z| ≤
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f (prefixDataset (D ω) t)) δ) *
        gpPosteriorStd k σ_f (prefixDataset (D ω) t) z} :=
  anytime_gp_confidence_bound_of_indep hk hk_meas hσ D hD η hη hindep
    (fun t ↦ (hlaw t).hasSubgaussianMGF_gaussianReal_zero) hf hδ

private lemma sum_range_shift_eq_Icc (g : ℕ → ℝ) (T : ℕ) :
    ∑ t ∈ Finset.range T, g (t + 1) = ∑ t ∈ Finset.Icc 1 T, g t := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

/-- Zero-indexed `Finset.range` bound for the TV adaptive radius schedule. -/
theorem sum_adaptiveEps_gammaTV_range_le_sqrt (T : ℕ) :
    ∑ t ∈ Finset.range T, gammaTV (adaptiveEps gammaTVInv (t + 1)) ≤ Real.sqrt (T : ℝ) :=
  (sum_range_shift_eq_Icc (fun s ↦ gammaTV (adaptiveEps gammaTVInv s)) T).symm ▸
    sum_comp_adaptiveEps_Icc_le_sqrt (fun y _ ↦ gammaTV_gammaTVInv y) T

/-- Zero-indexed `Finset.range` bound for the $\chi^2$ adaptive radius schedule. -/
theorem sum_adaptiveEps_gammaChiSq_range_le_sqrt (T : ℕ) :
    ∑ t ∈ Finset.range T, gammaChiSq (adaptiveEps gammaChiSqInv (t + 1)) ≤ Real.sqrt (T : ℝ) :=
  (sum_range_shift_eq_Icc (fun s ↦ gammaChiSq (adaptiveEps gammaChiSqInv s)) T).symm ▸
    sum_comp_adaptiveEps_Icc_le_sqrt
      (fun _ hy ↦ gammaChiSq_gammaChiSqInv ⟨hy.1, hy.2.trans one_lt_two⟩) T

/-- Zero-indexed `Finset.range` bound for the repaired Bretagnolle–Huber KL adaptive schedule. -/
theorem sum_adaptiveEps_gammaKLRepaired_range_le_sqrt (T : ℕ) :
    ∑ t ∈ Finset.range T, gammaKLRepaired (adaptiveEps gammaKLRepairedInv (t + 1)) ≤
      Real.sqrt (T : ℝ) :=
  (sum_range_shift_eq_Icc (fun s ↦ gammaKLRepaired (adaptiveEps gammaKLRepairedInv s)) T).symm ▸
    sum_comp_adaptiveEps_Icc_le_sqrt
      (fun _ hy ↦ gammaKLRepaired_gammaKLRepairedInv ⟨hy.1, hy.2.trans one_lt_two⟩) T

/-- Range enclosure `0 ≤ ε_t ≤ 3` for the $\chi^2$ adaptive radius schedule `t ↦ t + 1`. -/
theorem adaptiveEps_chiSq_le_three (t : ℕ) :
    0 ≤ adaptiveEps gammaChiSqInv (t + 1) ∧ adaptiveEps gammaChiSqInv (t + 1) ≤ 3 := by
  have hy0 := telescopingStep_nonneg (t + 1)
  have hy1 : telescopingStep (t + 1) < 1 / 2 := telescopingStep_lt_half (by omega)
  have hden : 0 < 4 - telescopingStep (t + 1) ^ 2 := by nlinarith
  refine ⟨by rw [adaptiveEps_def, gammaChiSqInv_def]; exact div_nonneg (sq_nonneg _) hden.le, ?_⟩
  rw [adaptiveEps_def, gammaChiSqInv_def, div_le_iff₀ hden]; nlinarith

end StochasticContextAndSchedules

/-! ### 2. High-Probability Stochastic-Context DRBO Regret Bounds (Theorems 4, 11, and 14) -/

section ProbRegret

/-- Round-wise GP-UCB DRO acquisition maximization condition across sample paths `ω`. -/
abbrev gpDrboMaxAcq {Ω X C : Type*} (k : X × C → X × C → ℝ) (σ_f B_f δ : ℝ)
    (x : Ω → ℕ → X) (c : Ω → ℕ → C) (η : Ω → ℕ → ℝ) (f : X → C → ℝ) (T : ℕ)
    (acq : ℕ → (X → C → ℝ) → (X → C → ℝ) → ℝ → X → ℝ) : Prop :=
  ∀ ω, ∀ t < T, IsMaxOn (acq t
    (fun x' c' ↦ gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t)
      (prefixDataset (fun i ↦ f (x ω i) (c ω i) + η ω i) t) (x', c'))
    (fun x' c' ↦ gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x', c'))
    (repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2))) Set.univ (x ω t)

/-- High-probability robust regret event `P {ω | R_T ≤ √(...) + 2√(...) + (2M + √β_T) radSum}`. -/
abbrev gpDrboRegretBound {Ω X C : Type*} [MeasurableSpace C] {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) (φ : ℝ → ℝ) (k : X × C → X × C → ℝ) (σ_f B_f M δ : ℝ) (p : ℕ → Measure C)
    (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar : ℕ → X) (x : Ω → ℕ → X) (T : ℕ) (radSum : ℝ) : Prop :=
  let β_T := repairedBetaParam B_f (maxInfoGain k σ_f T) (δ / 2);
  ENNReal.ofReal (1 - δ) ≤ P {ω | robustRegret φ p ε f xStar (x ω) T ≤
    Real.sqrt (8 * (T : ℝ) * β_T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) +
      2 * Real.sqrt (2 * (T : ℝ) * β_T * Real.log (2 / δ)) + (2 * M + Real.sqrt β_T) * radSum}

private abbrev goodRegretEvent {Ω X C : Type*} [MeasurableSpace C] (k : X × C → X × C → ℝ)
    (σ_f : ℝ) (p : ℕ → Measure C) (x : Ω → ℕ → X) (c : Ω → ℕ → C) (η : Ω → ℕ → ℝ)
    (f : X → C → ℝ) (B_f : ℝ) (T : ℕ) (δ : ℝ) : Set Ω := {ω |
  (∀ t < T, ∀ x' c',
    |gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t)
        (prefixDataset (fun i ↦ f (x ω i) (c ω i) + η ω i) t) (x', c') - f x' c'| ≤
      Real.sqrt (repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2)) *
        gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x', c')) ∧
  ∑ t ∈ Finset.range T, 2 * Real.sqrt (repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2)) *
    ((∫ c', gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t)
      (x ω t, c') ∂(p t)) -
    gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c ω t)) ≤
    2 * Real.sqrt (2 * (T : ℝ) * repairedBetaParam B_f (maxInfoGain k σ_f T) (δ / 2) *
      Real.log (2 / δ))}

private lemma regret_prob_rad_le {Ω X C : Type*} [MeasurableSpace C] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (φ : ℝ → ℝ) (k : X × C → X × C → ℝ) (σ_f B_f M δ : ℝ) (p : ℕ → Measure C)
    (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar : ℕ → X) (x : Ω → ℕ → X) (c : Ω → ℕ → C)
    (hf_bd : ∀ x' c', |f x' c'| ≤ M) (T : ℕ) {r₁ r₂ : ℝ} (h12 : r₁ ≤ r₂)
    (hb : gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T r₁) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T r₂ :=
  hb.trans (measure_mono fun ω hω ↦ Set.mem_ofPred_eq.mpr <| by
    have : 0 ≤ M := (abs_nonneg _).trans (hf_bd (xStar 0) (c ω 0))
    have : 0 ≤ 2 * M + Real.sqrt (repairedBetaParam B_f (maxInfoGain k σ_f T) (δ / 2)) :=
      add_nonneg (by positivity) (Real.sqrt_nonneg _)
    exact hω.trans (by gcongr))

variable {Ω X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {k : X × C → X × C → ℝ}
  (hk : IsCovarianceKernel k) (hk_meas : Measurable (Function.uncurry k))
  (hdiag : ∀ z, k z z ≤ 1) {σ_f : ℝ} (hσ : 0 < σ_f) (p : ℕ → Measure C) (x : Ω → ℕ → X)
  (hx : ∀ t, Measurable[ℱ t] fun ω ↦ x ω t) (c : Ω → ℕ → C)
  (hc : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ c ω t) (hlaw : ∀ t, P.map (fun ω ↦ c ω t) = p t)
  (hindep : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ c ω t) inferInstance) (ℱ t) P)
  (η : Ω → ℕ → ℝ) (hη : ∀ t, Measurable[ℱ (t + 1)] fun ω ↦ η ω t) {f : X → C → ℝ}
  (hfm : ∀ x', Measurable (f x')) {B_f : ℝ} (hf : IsRKHSBounded k (Function.uncurry f) B_f)
  {M : ℝ} (hf_bd : ∀ x' c', |f x' c'| ≤ M) (xStar : ℕ → X) (T : ℕ) {δ : ℝ} (hδ : 0 < δ)

include hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hfm hf hf_bd xStar T hδ

omit hη hfm hf_bd xStar in
private lemma regret_prob_event_core
    (hconf_prob : P.real {ω | ∃ t : ℕ, ∃ z : X × C,
      Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f
        (prefixDataset (fun i ↦ (x ω i, c ω i)) t)) (δ / 2)) *
        gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) z <
      |gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t)
          (fun i ↦ f (x ω i.val) (c ω i.val) + η ω i.val) z - f z.1 z.2|} ≤ δ / 2) :
    ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ) := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · rw [ENNReal.ofReal_eq_zero.mpr (by linarith)]; exact bot_le
  have hB_nn : 0 ≤ B_f := (isRKHSBounded_iff.mp hf).1
  let β : ℕ → ℝ := fun t ↦ repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2)
  let badConf : Set Ω := {ω | ∃ t : ℕ, ∃ z : X × C,
    Real.sqrt (repairedBetaParam B_f (datasetInfoGain k σ_f
      (prefixDataset (fun i ↦ (x ω i, c ω i)) t)) (δ / 2)) *
      gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) z <
    |gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t)
        (fun i ↦ f (x ω i.val) (c ω i.val) + η ω i.val) z - f z.1 z.2|}
  let badAzuma : Set Ω := {ω | 2 * Real.sqrt (2 * (T : ℝ) * β T * Real.log (1 / (δ / 2))) <
    ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f
      (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c') ∂(p t)) -
      gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x ω t, c ω t))}
  have hconf : P.real badConf ≤ δ / 2 := hconf_prob
  have haz : P.real badAzuma ≤ δ / 2 := azuma_gpPosteriorStd_context_drift_lt hk hk_meas hdiag
    hσ.ne' x hx c hc p hlaw hindep β (fun _ ↦ repairedBetaParam_nonneg _ _ _) T
    (fun _ ht ↦ repairedBetaParam_mono hB_nn (maxInfoGain_mono hk hσ.ne' hdiag ht.le))
    (by positivity) (by linarith)
  refine (compl_ge_of_bad_le ((measureReal_union_le badConf badAzuma).trans (by linarith))).trans
    (measure_mono fun ω hω ↦ ⟨fun t _ x' c' ↦ ?_, ?_⟩)
  · have h1' := not_lt.mp fun hlt ↦ hω (Or.inl ⟨t, (x', c'), hlt⟩)
    rw [show prefixDataset (fun i ↦ f (x ω i) (c ω i) + η ω i) t =
      fun i ↦ f (x ω i.val) (c ω i.val) + η ω i.val from prefixDataset_def _ _]
    exact h1'.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (repairedBetaParam_mono hB_nn
      (datasetInfoGain_le_maxInfoGain hk σ_f hdiag _))) (gpPosteriorStd_nonneg k σ_f _ _))
  · refine le_of_not_gt fun hlt ↦ hω (Or.inr (by dsimp [badAzuma, β]; rwa [one_div_div]))

omit hfm hf_bd xStar in
private lemma regret_prob_event_condSubgaussian [StandardBorelSpace Ω]
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P) :
    ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ) :=
  regret_prob_event_core hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hf T hδ
    (anytime_gp_confidence_bound_condSubgaussian (ℱ := contextAugmentedFiltration ℱ c hc)
      hk hk_meas hσ (fun ω t ↦ (x ω t, c ω t)) (fun t ↦ ((hx t).mono le_sup_left le_rfl).prodMk
        (Measurable.of_comap_le (m₁ := contextAugmentedFiltration ℱ c hc t) le_sup_right)) η
      (fun t ↦ (hη t).mono (le_contextAugmentedFiltration ℱ c hc (t + 1)) le_rfl)
      hsubG hf (half_pos hδ)).1

omit hfm hf_bd xStar in
private lemma regret_prob_event_bounded_noise [StandardBorelSpace Ω]
    (hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-σ_f) σ_f)
    (hmean : ∀ t, P[fun ω ↦ η ω t | contextAugmentedFiltration ℱ c hc t] =ᵐ[P] 0) :
    ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ) := by
  have hc_eq : (‖σ_f - (-σ_f)‖₊ / 2) ^ 2 = (⟨σ_f ^ 2, sq_nonneg σ_f⟩ : ℝ≥0) := Subtype.ext <| by
    change ((‖σ_f - (-σ_f)‖₊ : ℝ) / 2) ^ 2 = σ_f ^ 2
    rw [coe_nnNorm, Real.norm_of_nonneg (by linarith)]; ring
  exact regret_prob_event_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf T
    hδ fun t ↦ hc_eq ▸ TauCeti.Probability.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero
      ((contextAugmentedFiltration ℱ c hc).le t) ((hη t).mono (ℱ.le (t + 1)) le_rfl)
      (hbound t) (hmean t)

omit hfm hf_bd xStar in
private lemma regret_prob_event_gaussian
    (hindep_η : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance)
      (contextAugmentedFiltration ℱ c hc t) P)
    (hlaw_η : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P) :
    ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ) :=
  regret_prob_event_core hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hf T hδ
    (anytime_gp_confidence_bound_gaussian_pred (ℱ := contextAugmentedFiltration ℱ c hc)
      hk hk_meas hσ (fun ω t ↦ (x ω t, c ω t)) (fun t ↦ ((hx t).mono le_sup_left le_rfl).prodMk
        (Measurable.of_comap_le (m₁ := contextAugmentedFiltration ℱ c hc t) le_sup_right)) η
      (fun t ↦ (hη t).mono (le_contextAugmentedFiltration ℱ c hc (t + 1)) le_rfl)
      hindep_η hlaw_η hf (half_pos hδ)).1

omit [MeasurableSpace X] hk_meas hx hindep hη hfm hf_bd hδ in
private lemma regret_prob_of_det_bound {φ : ℝ → ℝ} (ε : ℕ → ℝ) (radSum : ℝ)
    (hev : ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ))
    (hdet : ∀ ω, (∀ t < T, ∀ x' c',
      |gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t)
          (prefixDataset (fun i ↦ f (x ω i) (c ω i) + η ω i) t) (x', c') - f x' c'| ≤
        Real.sqrt (repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2)) *
          gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x ω i, c ω i)) t) (x', c')) →
      (∀ t < T, IsProbabilityMeasure (p t)) →
      (∀ t ≤ T, 0 ≤ repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2)) →
      (∀ t < T, repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2) ≤
        repairedBetaParam B_f (maxInfoGain k σ_f T) (δ / 2)) →
      detDrboDriftBound φ k σ_f M p ε f xStar (x ω) (c ω)
        (fun t ↦ repairedBetaParam B_f (maxInfoGain k σ_f t) (δ / 2)) T radSum) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T radSum :=
  hev.trans (measure_mono fun ω hgood ↦ by
    have := hdet ω hgood.1
      (fun t _ ↦ hlaw t ▸ (Measure.isProbabilityMeasure_map_iff
        ((hc t).mono (ℱ.le (t + 1)) le_rfl).aemeasurable).mpr inferInstance)
      (fun _ _ ↦ repairedBetaParam_nonneg _ _ _)
      (fun _ ht ↦ repairedBetaParam_mono (isRKHSBounded_iff.mp hf).1
        (maxInfoGain_mono hk hσ.ne' hdiag ht.le))
    rw [Set.mem_ofPred_eq]; linarith [hgood.2])

omit hx hindep hη hδ in
private lemma theorem4_tv_prob_core {φ : ℝ → ℝ} (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (Γε t))
    (hev : ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  regret_prob_of_det_bound hk hdiag hσ p x c hc hlaw η hf xStar T ε _ hev fun ω hcω hp hnn hm ↦
    theorem4_phi_regret_deterministic_of_alphaTV hk hk_meas hdiag hσ.ne' p (c ω) ε hfm hf_bd
      xStar (x ω) _ hnn hm hcω h1 hp Γε hsub hΓ (hmax ω)

omit hx hindep hη hδ in
private lemma theorem4_phi_prob_core {φ : ℝ → ℝ} (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaPhi φ (p t) (ε t))
    (hev : ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  regret_prob_of_det_bound hk hdiag hσ p x c hc hlaw η hf xStar T ε _ hev fun ω hcω hp hnn hm ↦
    theorem4_phi_regret_deterministic_of_alphaPhi hk hk_meas hdiag hσ.ne' p (c ω) ε hfm hf_bd
      xStar (x ω) _ hnn hm hcω h1 hp Γε hsub hΓ (hmax ω)

/-- Stochastic Theorem 4 regret bound (`alphaTV`) under conditionally sub-Gaussian noise. -/
theorem theorem4_phi_regret_prob_of_alphaTV_condSubgaussian [StandardBorelSpace Ω] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (Γε t)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  theorem4_tv_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T h1 ε Γε hsub
    hΓ hmax (regret_prob_event_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη
      hf T hδ hsubG)

/-- Stochastic Theorem 4 regret bound (`alphaTV`) under bounded zero-mean noise. -/
theorem theorem4_phi_regret_prob_of_alphaTV_bounded_noise [StandardBorelSpace Ω] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t) (hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-σ_f) σ_f)
    (hmean : ∀ t, P[fun ω ↦ η ω t | contextAugmentedFiltration ℱ c hc t] =ᵐ[P] 0)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (Γε t)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  theorem4_tv_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T h1 ε Γε hsub
    hΓ hmax (regret_prob_event_bounded_noise hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf
      T hδ hbound hmean)

/-- Stochastic Theorem 4 regret bound (`alphaTV`) under independent Gaussian noise (no
`StandardBorelSpace Ω`). -/
theorem theorem4_phi_regret_prob_of_alphaTV_gaussian {φ : ℝ → ℝ} (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hindep_η : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance)
      (contextAugmentedFiltration ℱ c hc t) P)
    (hlaw_η : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (Γε t)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  theorem4_tv_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T h1 ε Γε hsub
    hΓ hmax (regret_prob_event_gaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf T hδ
      hindep_η hlaw_η)

/-- Repaired stochastic Theorem 11 TV regret bound under conditionally sub-Gaussian noise. -/
theorem theorem11_tv_regret_prob_condSubgaussian [StandardBorelSpace Ω] (ε : ℕ → ℝ)
    (hε : ∀ t < T, 0 ≤ ε t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (ε t)) :
    gpDrboRegretBound P phiTV k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, ε t) :=
  theorem4_phi_regret_prob_of_alphaTV_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep
    η hη hfm hf hf_bd xStar T hδ phiTV_one ε ε (fun _ _ ↦ Set.Subset.rfl) hε hsubG hmax

/-- Repaired stochastic Theorem 11 TV regret bound under bounded zero-mean noise. -/
theorem theorem11_tv_regret_prob_bounded_noise [StandardBorelSpace Ω] (ε : ℕ → ℝ)
    (hε : ∀ t < T, 0 ≤ ε t) (hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-σ_f) σ_f)
    (hmean : ∀ t, P[fun ω ↦ η ω t | contextAugmentedFiltration ℱ c hc t] =ᵐ[P] 0)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (ε t)) :
    gpDrboRegretBound P phiTV k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, ε t) :=
  theorem4_phi_regret_prob_of_alphaTV_bounded_noise hk hk_meas hdiag hσ p x hx c hc hlaw hindep η
    hη hfm hf hf_bd xStar T hδ phiTV_one ε ε (fun _ _ ↦ Set.Subset.rfl) hε hbound hmean hmax

/-- Repaired stochastic Theorem 11 TV regret bound under independent Gaussian noise (no
`StandardBorelSpace Ω`). -/
theorem theorem11_tv_regret_prob_gaussian (ε : ℕ → ℝ) (hε : ∀ t < T, 0 ≤ ε t)
    (hindep_η : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance)
      (contextAugmentedFiltration ℱ c hc t) P)
    (hlaw_η : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaTV (p t) (ε t)) :
    gpDrboRegretBound P phiTV k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, ε t) :=
  theorem4_phi_regret_prob_of_alphaTV_gaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη
    hfm hf hf_bd xStar T hδ phiTV_one ε ε (fun _ _ ↦ Set.Subset.rfl) hε hindep_η hlaw_η hmax

/-- Stochastic Theorem 4 regret bound (`alphaPhi`) under conditionally sub-Gaussian noise. -/
theorem theorem4_phi_regret_prob_of_alphaPhi_condSubgaussian [StandardBorelSpace Ω] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaPhi φ (p t) (ε t)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  theorem4_phi_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T h1 ε Γε hsub
    hΓ hmax (regret_prob_event_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη
      hf T hδ hsubG)

/-- Stochastic Theorem 4 regret bound (`alphaPhi`) under bounded zero-mean noise. -/
theorem theorem4_phi_regret_prob_of_alphaPhi_bounded_noise [StandardBorelSpace Ω] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t) (hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-σ_f) σ_f)
    (hmean : ∀ t, P[fun ω ↦ η ω t | contextAugmentedFiltration ℱ c hc t] =ᵐ[P] 0)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaPhi φ (p t) (ε t)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  theorem4_phi_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T h1 ε Γε hsub
    hΓ hmax (regret_prob_event_bounded_noise hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf
      T hδ hbound hmean)

/-- Stochastic Theorem 4 regret bound (`alphaPhi`) under independent Gaussian noise (no
`StandardBorelSpace Ω`). -/
theorem theorem4_phi_regret_prob_of_alphaPhi_gaussian {φ : ℝ → ℝ} (h1 : φ 1 = 0) (ε Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hindep_η : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance)
      (contextAugmentedFiltration ℱ c hc t) P)
    (hlaw_η : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaPhi φ (p t) (ε t)) :
    gpDrboRegretBound P φ k σ_f B_f M δ p ε f xStar x T (∑ t ∈ Finset.range T, Γε t) :=
  theorem4_phi_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T h1 ε Γε hsub
    hΓ hmax (regret_prob_event_gaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf T hδ
      hindep_η hlaw_η)

omit hx hindep hη hδ in
private lemma theorem4_chiSq_prob_core (ε : ℕ → ℝ) (hε0 : ∀ t < T, 0 ≤ ε t)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaChiSq (p t) (ε t))
    (hev : ENNReal.ofReal (1 - δ) ≤ P (goodRegretEvent k σ_f p x c η f B_f T δ)) :
    gpDrboRegretBound P phiChiSq k σ_f B_f M δ p ε f xStar x T
      (∑ t ∈ Finset.range T, gammaChiSq (ε t)) :=
  regret_prob_of_det_bound hk hdiag hσ p x c hc hlaw η hf xStar T ε _ hev fun ω hcω hp hnn hm ↦
    theorem4_chiSq_regret_deterministic_of_alphaChiSq hk hk_meas hdiag hσ.ne' p (c ω) ε hfm hf_bd
      xStar (x ω) _ hnn hm hcω hp hε0 (hmax ω)

/-- Stochastic Theorem 4 regret bound for $\chi^2$-divergence (`alphaChiSq`) under conditionally
sub-Gaussian noise. -/
theorem theorem4_chiSq_regret_prob_of_alphaChiSq_condSubgaussian [StandardBorelSpace Ω]
    (ε : ℕ → ℝ) (hε0 : ∀ t < T, 0 ≤ ε t)
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaChiSq (p t) (ε t)) :
    gpDrboRegretBound P phiChiSq k σ_f B_f M δ p ε f xStar x T
      (∑ t ∈ Finset.range T, gammaChiSq (ε t)) :=
  theorem4_chiSq_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T ε hε0
    hmax (regret_prob_event_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf T
      hδ hsubG)

/-- Stochastic Theorem 4 regret bound for $\chi^2$-divergence (`alphaChiSq`) under bounded
zero-mean noise. -/
theorem theorem4_chiSq_regret_prob_of_alphaChiSq_bounded_noise [StandardBorelSpace Ω] (ε : ℕ → ℝ)
    (hε0 : ∀ t < T, 0 ≤ ε t)
    (hbound : ∀ t, ∀ᵐ ω ∂P, η ω t ∈ Set.Icc (-σ_f) σ_f)
    (hmean : ∀ t, P[fun ω ↦ η ω t | contextAugmentedFiltration ℱ c hc t] =ᵐ[P] 0)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaChiSq (p t) (ε t)) :
    gpDrboRegretBound P phiChiSq k σ_f B_f M δ p ε f xStar x T
      (∑ t ∈ Finset.range T, gammaChiSq (ε t)) :=
  theorem4_chiSq_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T ε hε0
    hmax (regret_prob_event_bounded_noise hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf T
      hδ hbound hmean)

/-- Stochastic Theorem 4 regret bound for $\chi^2$-divergence (`alphaChiSq`) under independent
Gaussian noise (no `StandardBorelSpace Ω`). -/
theorem theorem4_chiSq_regret_prob_of_alphaChiSq_gaussian (ε : ℕ → ℝ) (hε0 : ∀ t < T, 0 ≤ ε t)
    (hindep_η : ∀ t, Indep (MeasurableSpace.comap (fun ω ↦ η ω t) inferInstance)
      (contextAugmentedFiltration ℱ c hc t) P)
    (hlaw_η : ∀ t, HasLaw (fun ω ↦ η ω t) (gaussianReal 0 ⟨σ_f ^ 2, sq_nonneg σ_f⟩) P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T fun t ↦ alphaChiSq (p t) (ε t)) :
    gpDrboRegretBound P phiChiSq k σ_f B_f M δ p ε f xStar x T
      (∑ t ∈ Finset.range T, gammaChiSq (ε t)) :=
  theorem4_chiSq_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T ε hε0
    hmax (regret_prob_event_gaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf T hδ
      hindep_η hlaw_η)

/-- Adaptive-radius Theorem 11 TV regret bound (`ε_t = adaptiveEps gammaTVInv (t + 1)`). -/
theorem theorem11_tv_regret_adaptive_prob [StandardBorelSpace Ω]
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T
      fun t ↦ alphaTV (p t) (adaptiveEps gammaTVInv (t + 1))) :
    gpDrboRegretBound P phiTV k σ_f B_f M δ p (fun t ↦ adaptiveEps gammaTVInv (t + 1)) f xStar x T
      (Real.sqrt (T : ℝ)) :=
  regret_prob_rad_le phiTV k σ_f B_f M δ p _ f xStar x c hf_bd T
    (by simpa only [gammaTV_def] using sum_adaptiveEps_gammaTV_range_le_sqrt T)
    (theorem11_tv_regret_prob_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hfm
      hf hf_bd xStar T hδ (fun t ↦ adaptiveEps gammaTVInv (t + 1)) (fun t _ ↦ by
        rw [adaptiveEps_def, gammaTVInv_def]; exact telescopingStep_nonneg (t + 1)) hsubG hmax)

/-- Adaptive-radius Theorem 4 $\chi^2$ regret bound (`ε_t = adaptiveEps gammaChiSqInv (t + 1)`).
-/
theorem theorem4_chiSq_regret_adaptive_prob [StandardBorelSpace Ω]
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T
      fun t ↦ alphaChiSq (p t) (adaptiveEps gammaChiSqInv (t + 1))) :
    gpDrboRegretBound P phiChiSq k σ_f B_f M δ p (fun t ↦ adaptiveEps gammaChiSqInv (t + 1)) f
      xStar x T (Real.sqrt (T : ℝ)) :=
  regret_prob_rad_le phiChiSq k σ_f B_f M δ p _ f xStar x c hf_bd T
    (sum_adaptiveEps_gammaChiSq_range_le_sqrt T)
    (theorem4_chiSq_prob_core hk hk_meas hdiag hσ p x c hc hlaw η hfm hf hf_bd xStar T _
      (fun t _ ↦ (adaptiveEps_chiSq_le_three t).1)
      hmax (regret_prob_event_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw hindep η hη hf
        T hδ hsubG))

/-- Adaptive-radius Theorem 4 KL regret bound (`ε_t = adaptiveEps gammaKLRepairedInv (t + 1)`).
-/
theorem theorem4_kl_regret_adaptive_prob [StandardBorelSpace Ω]
    (hsubG : ∀ t, HasCondSubgaussianMGF (contextAugmentedFiltration ℱ c hc t)
      ((contextAugmentedFiltration ℱ c hc).le t) (fun ω ↦ η ω t) ⟨σ_f ^ 2, sq_nonneg σ_f⟩ P)
    (hmax : gpDrboMaxAcq k σ_f B_f δ x c η f T
      fun t ↦ alphaPhi phiKL (p t) (adaptiveEps gammaKLRepairedInv (t + 1))) :
    gpDrboRegretBound P phiKL k σ_f B_f M δ p (fun t ↦ adaptiveEps gammaKLRepairedInv (t + 1)) f
      xStar x T (Real.sqrt (T : ℝ)) := by
  have hε_nn : ∀ t, 0 ≤ adaptiveEps gammaKLRepairedInv (t + 1) := fun t ↦ by
    have := telescopingStep_nonneg (t + 1); have := telescopingStep_lt_half (by omega : 1 ≤ t + 1)
    rw [adaptiveEps_def, gammaKLRepairedInv_def, neg_nonneg]; exact Real.log_nonpos (by nlinarith)
      (by nlinarith)
  exact regret_prob_rad_le phiKL k σ_f B_f M δ p _ f xStar x c hf_bd T
    (sum_adaptiveEps_gammaKLRepaired_range_le_sqrt T)
    (theorem4_phi_regret_prob_of_alphaPhi_condSubgaussian hk hk_meas hdiag hσ p x hx c hc hlaw
      hindep η hη hfm hf hf_bd xStar T hδ phiKL_one _
      (fun t ↦ gammaKLRepaired (adaptiveEps gammaKLRepairedInv (t + 1))) (fun t _ ↦ by
        let _ : IsProbabilityMeasure (p t) := hlaw t ▸ (Measure.isProbabilityMeasure_map_iff
          ((hc t).mono (ℱ.le (t + 1)) le_rfl).aemeasurable).mpr inferInstance
        exact phiDroBall_phiKL_subset_tv (hε_nn t))
      (fun _ _ ↦ by rw [gammaKLRepaired_def]; positivity) hsubG hmax)

end ProbRegret

/-! ### 3. Population Containment Lower Bounds (Appendix C.2) -/

section PopulationBounds

/-- Population containment lower bound (`content/appendix_August.tex:411-413`): when
`P_pop ∈ phiDroBall φ p ε`, `worstCasePhiExpect φ p ε (f x) ≤ ∫ c, f x c ∂P_pop`. -/
theorem population_contextual_lower_bound_of_mem_phiDroBall {X C : Type*} [MeasurableSpace C]
    {φ : ℝ → ℝ} {p P_pop : Measure C} {ε M : ℝ} {f : X → C → ℝ} {x : X}
    (hpop : P_pop ∈ phiDroBall φ p ε) (hfm : Measurable (f x)) (hbd : ∀ c, |f x c| ≤ M) :
    worstCasePhiExpect φ p ε (f x) ≤ ∫ c, f x c ∂P_pop :=
  worstCasePhiExpect_le_integral hpop (bddBelow_worstCasePhiExpect φ p ε hfm hbd)

/-- Cumulative population gap relative to the DRBO benchmark is bounded by `robustRegret` whenever
the population distribution belongs to each round's DRO ambiguity ball. -/
theorem population_contextual_gap_le_robustRegret {X C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (p P_pop : ℕ → Measure C) (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar x : ℕ → X) (T : ℕ) {M : ℝ}
    (hpop : ∀ t < T, P_pop t ∈ phiDroBall φ (p t) (ε t))
    (hfm : ∀ t < T, Measurable (f (x t))) (hbd : ∀ x' c', |f x' c'| ≤ M) :
    (∑ t ∈ Finset.range T,
      (worstCasePhiExpect φ (p t) (ε t) (f (xStar t)) - ∫ c, f (x t) c ∂(P_pop t))) ≤
      robustRegret φ p ε f xStar x T := by
  rw [robustRegret_def]; refine Finset.sum_le_sum fun t ht ↦ ?_
  have htT := Finset.mem_range.mp ht; rw [robustInstantRegret_def]
  linarith [population_contextual_lower_bound_of_mem_phiDroBall (hpop t htT) (hfm t htT)
    (hbd (x t))]

end PopulationBounds

end Papers.arxiv_2203_02128

end
