module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kwangjun Ahn, Zakaria Mhammedi, Horia Mania, Zhang-Wei Hong, Ali Jadbabaie,
"Model Predictive Control via On-Policy Imitation Learning", arXiv:2210.09206 (v1),
https://arxiv.org/abs/2210.09206. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2210_09206.ForwardTraining.FiniteClass

/-!
# Control-Affine Trajectory Deviation Guarantee

Formalization of Appendix B of `arXiv:2210.09206v1`:
under incremental input-to-state stability of the expert closed-loop dynamics and
`IsPolicyClass`, forward training achieves the expected trajectory deviation bound
`𝔼[(1 / T) ∑_{t=0}^T ‖x_t^\star - \hat x_t‖] ≤`
`(γ / T)^{1/a} (14 Lg Bu log (2 T |Π| / δ) / n)^{b/a}`.

## Main declarations

- `Papers.arxiv_2210_09206.policyRollout_controlAffine_eq_feedbackTraj`,
  `Papers.arxiv_2210_09206.forward_controlAffine_trajectory_bound`.

## Source correspondence

In `main.tex` (`arXiv:2210.09206v1`):
- Appendix B:
  `forward_controlAffine_trajectory_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_09206

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

section TrajectoryGuarantees

/-- Exact equality between `policyRollout (fun x u ↦ f x + g x u)` and `feedbackTraj f g`. -/
theorem policyRollout_controlAffine_eq_feedbackTraj {X U : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup U] [NormedSpace ℝ U]
    (f : X → X) (g : X → U →L[ℝ] X) (π : ℕ → X → U) (x₀ : X) :
    ∀ t : ℕ, policyRollout (fun x u ↦ f x + g x u) π x₀ t = feedbackTraj f g π x₀ t
  | 0 => rfl
  | t + 1 => by
    rw [policyRollout_succ, feedbackTraj_succ,
      policyRollout_controlAffine_eq_feedbackTraj f g π x₀ t]

private lemma measurable_feedbackTraj {X U : Type*} [MeasurableSpace X] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    {f : X → X} (hf_meas : Measurable f)
    {g : X → U →L[ℝ] X} (hg_meas : Measurable (fun p : X × U ↦ g p.1 p.2))
    (π : ℕ → X → U) (hπ_meas : ∀ t, Measurable (π t)) :
    ∀ t : ℕ, Measurable (fun x₀ : X ↦ feedbackTraj f g π x₀ t)
  | 0 => measurable_id
  | t + 1 => by
    have ih := measurable_feedbackTraj hf_meas hg_meas π hπ_meas t
    have hact := (hπ_meas t).comp ih
    have hg_part :
        Measurable (fun x₀ ↦ g (feedbackTraj f g π x₀ t) (π t (feedbackTraj f g π x₀ t))) :=
      hg_meas.comp (ih.prodMk hact)
    have heq : (fun x₀ ↦ feedbackTraj f g π x₀ (t + 1)) =
        fun x₀ ↦ f (feedbackTraj f g π x₀ t) +
          g (feedbackTraj f g π x₀ t) (π t (feedbackTraj f g π x₀ t)) :=
      funext fun x₀ ↦ feedbackTraj_succ f g π x₀ t
    rw [heq]; exact (hf_meas.comp ih).add hg_part

private lemma measurable_stationaryFeedbackTraj {X U : Type*} [MeasurableSpace X]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    {f : X → X} (hf_meas : Measurable f)
    {g : X → U →L[ℝ] X} (hg_meas : Measurable (fun p : X × U ↦ g p.1 p.2))
    (π : X → U) (hπ_meas : Measurable π) (t : ℕ) :
    Measurable (fun x₀ : X ↦ stationaryFeedbackTraj f g π x₀ t) := by
  have heq : (fun x₀ : X ↦ stationaryFeedbackTraj f g π x₀ t) =
      fun x₀ : X ↦ feedbackTraj f g (fun _ ↦ π) x₀ t :=
    funext fun x₀ ↦ congrFun (stationaryFeedbackTraj_eq_feedbackTraj f g π x₀) t
  rw [heq]
  exact measurable_feedbackTraj hf_meas hg_meas (fun _ ↦ π) (fun _ ↦ hπ_meas) t

/-- **Theorem ** (Appendix B): for control-affine dynamics
`x_{t+1} = f x_t + g x_t u_t` whose expert closed-loop map `closedLoopMap f g πStar` is
`(a, b, γ)`-$\delta$ISS on `(𝕏, 𝕎)` with `b ≤ a` and `‖g x‖ ≤ Lg`, under Assumption
 (`IsPolicyClass`) with `n ≥ 1`, `T ≥ 1` (covering `n, T ≥ 2`), on the
high-probability training event `ℰ = forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat` (of
probability `≥ 1 - δ`), the expected trajectory deviation satisfies
`𝔼[(1 / T) ∑_{t=0}^T ‖x_t^\star - \hat x_t‖] ≤`
`(γ / T)^{1/a} (14 Lg Bu log (2 T |Π| / δ) / n)^{b/a}`. -/
theorem forward_controlAffine_trajectory_bound
    {X U : Type*} [MeasurableSpace X] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [BorelSpace X] [SecondCountableTopology X]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    {D : Measure X} [IsProbabilityMeasure D]
    {f : X → X} (hf_meas : Measurable f)
    {g : X → U →L[ℝ] X} (hg_meas : Measurable (fun p : X × U ↦ g p.1 p.2))
    {πStar : X → U} {PiSet : Finset (X → U)} {𝒰 : Set U} {Bu : ℝ}
    (hPiSet : IsPolicyClass PiSet πStar 𝒰 Bu) (hPiSet_meas : ∀ π ∈ PiSet, Measurable π)
    {𝕏 𝕎 : Set X} {a b γ Lg : ℝ}
    (hf_iss : IsIncrementallyISS (closedLoopMap f g πStar) 𝕏 𝕎 a b γ)
    (hba : b ≤ a) (hg_bd : ∀ x, ‖g x‖ ≤ Lg)
    (hW : ∀ x, ∀ u ∈ 𝒰, ∀ v ∈ 𝒰, g x (v - u) ∈ 𝕎)
    (hx₀ : ∀ᵐ x₀ ∂D, x₀ ∈ 𝕏)
    {n T : ℕ} (hn : 1 ≤ n) (hT : 1 ≤ T)
    {πHat : (∀ t : Fin T, Fin (forwardSampleSize n t) → X) → Fin T → (X → U)}
    (herm : IsForwardERM (fun x u ↦ f x + g x u) PiSet πStar n T πHat)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let F : X → U → X := fun x u ↦ f x + g x u
    let ℰ := forwardGoodEvent D F πStar PiSet.card n T Bu δ πHat
    MeasurableSet ℰ ∧
      1 - δ ≤ (forwardTrainMeasure D n T).real ℰ ∧
      ∀ ω ∈ ℰ,
        ∫ x₀, ((1 / (T : ℝ)) * ∑ t ∈ Finset.range (T + 1),
          ‖stationaryFeedbackTraj f g πStar x₀ t -
            feedbackTraj f g (extendPolicy (πHat ω) πStar) x₀ t‖) ∂D ≤
          (γ / (T : ℝ)) ^ (1 / a) *
            (14 * Lg * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (n : ℝ)) ^ (b / a) := by
  intro F
  have hF_meas : Measurable (fun p : X × U ↦ F p.1 p.2) :=
    (hf_meas.comp measurable_fst).add hg_meas
  have hmain := forward_empirical_bernstein_bound
    (D := D) hF_meas hPiSet hPiSet_meas hn hT herm hδ0 hδ1
  refine ⟨hmain.1, hmain.2.1, fun ω hω ↦ ?_⟩
  let πExt : ℕ → X → U := extendPolicy (πHat ω) πStar
  have hStar_meas : Measurable πStar := hPiSet_meas πStar hPiSet.1
  have hExt_meas : ∀ t : ℕ, Measurable (πExt t) := fun t ↦ by
    by_cases ht : t < T
    · simp only [πExt, extendPolicy_of_lt _ _ ht]; exact hPiSet_meas _ (herm.1 ω ⟨t, ht⟩)
    · simp only [πExt, extendPolicy_def, ht, ↓reduceDIte]; exact hStar_meas
  have hExt_u : ∀ t x, πExt t x ∈ 𝒰 := fun t x ↦ by
    by_cases ht : t < T
    · simp only [πExt, extendPolicy_of_lt _ _ ht]; exact hPiSet.2.1 _ (herm.1 ω ⟨t, ht⟩) x
    · simp only [πExt, extendPolicy_def, ht, ↓reduceDIte]; exact hPiSet.2.1 _ hPiSet.1 x
  have hExt_bd : ∀ t x, ‖πExt t x‖ ≤ Bu := fun t x ↦ hPiSet.2.2.1 _ (hExt_u t x)
  have hStar_bd : ∀ x, ‖πStar x‖ ≤ Bu := fun x ↦ norm_le_of_isPolicyClass hPiSet hPiSet.1 x
  have hLg_nn : 0 ≤ Lg := (norm_nonneg (g 0)).trans (hg_bd 0)
  have hw_mem : ∀ᵐ x₀ ∂D, ∀ t < T, imitationDisturbance f g πStar πExt x₀ t ∈ 𝕎 :=
    Eventually.of_forall fun x₀ t _ ↦ by
      rw [imitationDisturbance_apply]
      exact hW _ (πStar _) (hPiSet.2.1 _ hPiSet.1 _) (πExt t _) (hExt_u t _)
  have hfb_meas : ∀ t : ℕ, Measurable (fun x₀ ↦ feedbackTraj f g πExt x₀ t) :=
    measurable_feedbackTraj hf_meas hg_meas πExt hExt_meas
  have hst_meas : ∀ t : ℕ, Measurable (fun x₀ ↦ stationaryFeedbackTraj f g πStar x₀ t) :=
    measurable_stationaryFeedbackTraj hf_meas hg_meas πStar hStar_meas
  have hdis_meas : ∀ t : ℕ, Measurable (fun x₀ ↦ ‖imitationDisturbance f g πStar πExt x₀ t‖) :=
    fun t ↦ by
      simp_rw [imitationDisturbance_apply]
      exact (hg_meas.comp ((hfb_meas t).prodMk
        (((hExt_meas t).comp (hfb_meas t)).sub (hStar_meas.comp (hfb_meas t))))).norm
  have hdis_bd : ∀ x₀ t, ‖imitationDisturbance f g πStar πExt x₀ t‖ ≤ Lg * (2 * Bu) :=
    fun x₀ t ↦ by
      rw [imitationDisturbance_apply]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      have h1 := hExt_bd t (feedbackTraj f g πExt x₀ t)
      have h2 := hStar_bd (feedbackTraj f g πExt x₀ t)
      exact mul_le_mul (hg_bd _) ((norm_sub_le _ _).trans (by linarith)) (norm_nonneg _) hLg_nn
  have hIntDis : ∀ t ∈ Finset.range T,
      Integrable (fun x₀ ↦ ‖imitationDisturbance f g πStar πExt x₀ t‖) D := fun t _ ↦
    Integrable.of_bound (hdis_meas t).aestronglyMeasurable (Lg * (2 * Bu))
      (Eventually.of_forall fun x₀ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdis_bd x₀ t)
  have hIntDisPow : Integrable (fun x₀ ↦
      (∑ t ∈ Finset.range T, ‖imitationDisturbance f g πStar πExt x₀ t‖) ^ (b / a)) D := by
    have hmeas : Measurable (fun x₀ ↦
        (∑ t ∈ Finset.range T, ‖imitationDisturbance f g πStar πExt x₀ t‖) ^ (b / a)) :=
      (Finset.measurable_sum (Finset.range T) fun t _ ↦ hdis_meas t).pow_const (b / a)
    have hsum_nn : ∀ x₀, 0 ≤ ∑ t ∈ Finset.range T, ‖imitationDisturbance f g πStar πExt x₀ t‖ :=
      fun _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hba_nn : 0 ≤ b / a := div_nonneg (by linarith [hf_iss.2.1]) (by linarith [hf_iss.1])
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (((T : ℝ) * (Lg * (2 * Bu))) ^ (b / a)) (Eventually.of_forall fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hsum_nn x₀) _)]
    exact Real.rpow_le_rpow (hsum_nn x₀) ((Finset.sum_le_sum fun t _ ↦ hdis_bd x₀ t).trans_eq
      (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) hba_nn
  have hIntTraj : Integrable (fun x₀ ↦
      ∑ t ∈ Finset.range (T + 1),
        ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πExt x₀ t‖) D := by
    have hmeas : Measurable (fun x₀ ↦
        ∑ t ∈ Finset.range (T + 1),
          ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πExt x₀ t‖) :=
      Finset.measurable_sum _ fun t _ ↦ ((hst_meas t).sub (hfb_meas t)).norm
    have ha0 : 0 < a := lt_of_lt_of_le zero_lt_one hf_iss.1
    have hba_nn : 0 ≤ b / a := div_nonneg (by linarith [hf_iss.2.1]) ha0.le
    let C : ℝ := γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) * ((T : ℝ) * (Lg * (2 * Bu))) ^ (b / a)
    refine Integrable.of_bound hmeas.aestronglyMeasurable C ?_
    filter_upwards [hx₀, hw_mem] with x₀ hx₀_mem hw_x₀
    have hdet := sum_norm_disturbedTraj_sub_le_of_isIncrementallyISS hf_iss hx₀_mem hw_x₀
    have heq_x :
        (∑ t ∈ Finset.range (T + 1),
          ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πExt x₀ t‖) =
        ∑ t ∈ Finset.range (T + 1),
          ‖disturbedTraj (closedLoopMap f g πStar) x₀ (imitationDisturbance f g πStar πExt x₀) t -
            disturbedTraj (closedLoopMap f g πStar) x₀ 0 t‖ := by
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [disturbedTraj_closedLoopMap_eq_feedbackTraj,
        disturbedTraj_closedLoopMap_zero_eq_stationaryFeedbackTraj, norm_sub_rev]
    have hsum_nn :
        0 ≤ ∑ t ∈ Finset.range (T + 1),
          ‖stationaryFeedbackTraj f g πStar x₀ t - feedbackTraj f g πExt x₀ t‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hpow_bd :
        (∑ t ∈ Finset.range T, ‖imitationDisturbance f g πStar πExt x₀ t‖) ^ (b / a) ≤
          ((T : ℝ) * (Lg * (2 * Bu))) ^ (b / a) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        ((Finset.sum_le_sum fun t _ ↦ hdis_bd x₀ t).trans_eq
          (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul])) hba_nn
    have hCpref : 0 ≤ γ ^ (1 / a) * (T : ℝ) ^ (1 - 1 / a) :=
      mul_nonneg (Real.rpow_nonneg hf_iss.2.2.1.le _) (Real.rpow_nonneg (Nat.cast_nonneg T) _)
    rw [Real.norm_of_nonneg hsum_nn, heq_x]
    exact hdet.trans (mul_le_mul_of_nonneg_left hpow_bd hCpref)
  have hIntPol : ∀ t ∈ Finset.range T,
      Integrable (fun x₀ ↦
        ‖πStar (feedbackTraj f g πExt x₀ t) - πExt t (feedbackTraj f g πExt x₀ t)‖) D := by
    intro t _
    have hmeas : Measurable (fun x₀ ↦
        ‖πStar (feedbackTraj f g πExt x₀ t) - πExt t (feedbackTraj f g πExt x₀ t)‖) :=
      ((hStar_meas.comp (hfb_meas t)).sub ((hExt_meas t).comp (hfb_meas t))).norm
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 * Bu)
      (Eventually.of_forall fun x₀ ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have h1 := hStar_bd (feedbackTraj f g πExt x₀ t)
    have h2 := hExt_bd t (feedbackTraj f g πExt x₀ t)
    exact (norm_sub_le _ _).trans (by linarith)
  have havg := integral_avg_norm_feedbackTraj_sub_le hf_iss hba hg_bd hT hx₀ hw_mem
    hIntTraj hIntDis hIntDisPow hIntPol
  have hsum_pol_eq :
      (∑ t ∈ Finset.range T,
        ∫ x₀, ‖πStar (feedbackTraj f g πExt x₀ t) - πExt t (feedbackTraj f g πExt x₀ t)‖ ∂D) =
      ∑ t : Fin T,
        ∫ x₀, ‖πStar (policyRollout F πExt x₀ t.1) -
          πHat ω t (policyRollout F πExt x₀ t.1)‖ ∂D := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ integral_congr_ae (Eventually.of_forall fun x₀ ↦ ?_)
    dsimp only [F, πExt]
    rw [policyRollout_controlAffine_eq_feedbackTraj f g (extendPolicy (πHat ω) πStar) x₀ t.1,
      extendPolicy_of_lt _ _ t.2]
  have hcard_pos : 1 ≤ PiSet.card := Finset.card_pos.mpr ⟨πStar, hPiSet.1⟩
  have hsum_bd := sum_integral_imitation_loss_le hn hT hcard_pos hPiSet.2.2.2 hδ0 hδ1
    (hmain.2.2 ω hω)
  have hsum_nn : 0 ≤ ∑ t : Fin T,
      ∫ x₀, ‖πStar (policyRollout F πExt x₀ t.1) - πHat ω t (policyRollout F πExt x₀ t.1)‖ ∂D :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
  have hba_nn : 0 ≤ b / a := div_nonneg (by linarith [hf_iss.2.1]) (by linarith [hf_iss.1])
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hT)
  have hγ_nn : 0 ≤ (γ / (T : ℝ)) ^ (1 / a) :=
    Real.rpow_nonneg (div_nonneg hf_iss.2.2.1.le hT_pos.le) _
  have hmul_bd :
      Lg * ∑ t ∈ Finset.range T,
          ∫ x₀, ‖πStar (feedbackTraj f g πExt x₀ t) - πExt t (feedbackTraj f g πExt x₀ t)‖ ∂D ≤
        14 * Lg * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (n : ℝ) := by
    rw [hsum_pol_eq]
    calc Lg * ∑ t : Fin T, ∫ x₀, ‖πStar (policyRollout F πExt x₀ t.1) -
            πHat ω t (policyRollout F πExt x₀ t.1)‖ ∂D
        ≤ Lg * (14 * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_bd hLg_nn
      _ = 14 * Lg * Bu * Real.log (2 * (T : ℝ) * (PiSet.card : ℝ) / δ) / (n : ℝ) := by ring
  have hinner_nn : 0 ≤ Lg * ∑ t ∈ Finset.range T,
      ∫ x₀, ‖πStar (feedbackTraj f g πExt x₀ t) - πExt t (feedbackTraj f g πExt x₀ t)‖ ∂D :=
    mul_nonneg hLg_nn (hsum_pol_eq ▸ hsum_nn)
  exact havg.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow hinner_nn hmul_bd hba_nn) hγ_nn)

end TrajectoryGuarantees

end Papers.arxiv_2210_09206
