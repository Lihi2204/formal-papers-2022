module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Zero-sum continuous-time
   Markov games with one-side stopping", arXiv:2208.03701, https://arxiv.org/abs/2208.03701.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03701.SuboptimalStrategies

/-!
# Main Verification, Existence-Uniqueness, and Value Existence Theorems (Section 3)

This module formalizes the three main theorems of Section 3 of Yurii Averboukh,
*Zero-sum continuous-time Markov games with one-side stopping* (`arXiv:2208.03701`,
`th39_markov_stopping_e.tex`):

- **Theorem 3.2 (`th:verification`, `verification_theorem`)**: If $\varphi$ solves the Zachrisson
  equation with unilateral constraints (`SolvesZachrisson`), then for every $(t_0, i_0) \in
  [0, T] \times \mathcal{S}$, $\mathrm{Val}^+(t_0, i_0) = \mathrm{Val}^-(t_0, i_0) =
  \varphi(t_0, i_0)$.
- **Theorem 3.3 (`th:existence`, `existsUnique_solvesZachrisson`)**: Under standing assumptions
  `(H1)`–`(H4)` (`IsMarkovGameData`), there exists a unique trajectory $\varphi$ solving the
  Zachrisson equation with unilateral constraints.
- **Corollary 3.4 (`corr:value`, `exists_gameValue` / `upperGameValue_eq_lowerGameValue`)**:
  For every $(t_0, i_0) \in [0, T] \times \mathcal{S}$, the one-side stopping Markov game has a
  well-defined value $\mathrm{Val}(t_0, i_0) = \mathrm{Val}^+(t_0, i_0) = \mathrm{Val}^-(t_0, i_0)$.
-/

namespace Papers.arxiv_2208_03701

open MeasureTheory Set

private lemma continuousOn_horizon_of_ac {S : Type*} {T : ℝ} (hT : 0 ≤ T) {φ : ℝ → S → ℝ}
    (hφ_ac : IsACOnHorizon T φ) (i : S) : ContinuousOn (fun t ↦ φ t i) (Set.Icc 0 T) := by
  simpa [uIcc_of_le hT] using (hφ_ac i).continuousOn

private lemma payoff_abs_le_uniform {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U]
    [MetricSpace V] [CompactSpace V] [Nonempty V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃ C ≥ 0, ∀ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
      (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
      (τ : CadlagPath S T t₀ → Set.Icc t₀ T) (P : Measure (CadlagPath S T t₀)),
      IsProbabilityMeasure P → |∫ ω, gamePayoffProcess g h α β ht₀T (τ ω) ω ∂P| ≤ C := by
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  obtain ⟨M_g, hMg0, hMg⟩ := exists_bound_G hT hData
  obtain ⟨M_h, hMh0, hMh⟩ := exists_bound_H hT hData
  refine ⟨M_g + (T - t₀) * M_h, add_nonneg hMg0 (mul_nonneg (sub_nonneg.mpr ht₀T) hMh0), ?_⟩
  intro α β τ P _
  have hpt (ω : CadlagPath S T t₀) :
      |gamePayoffProcess g h α β ht₀T (τ ω) ω| ≤ M_g + (T - t₀) * M_h := by
    rw [gamePayoffProcess_apply]
    refine (abs_add_le _ _).trans
      (add_le_add (hMg (τ ω).1 ⟨ht₀₀.trans (τ ω).2.1, (τ ω).2.2⟩ _) ?_)
    by_cases hint_s : IntervalIntegrable
        (fun s ↦ h s (ω (clampToHorizon t₀ T ht₀T s)) (α (clampToHorizon t₀ T ht₀T s) ω)
          (β (clampToHorizon t₀ T ht₀T s) ω)) volume t₀ (τ ω).1
    · refine (intervalIntegral.abs_integral_le_integral_abs (τ ω).2.1).trans ?_
      refine (intervalIntegral.integral_mono_on (τ ω).2.1 hint_s.abs intervalIntegrable_const
        fun s hs ↦ hMh s ⟨ht₀₀.trans hs.1, hs.2.trans (τ ω).2.2⟩ _ _ _).trans ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_right (τ ω).2.2 t₀) hMh0
    · rw [intervalIntegral.integral_undef hint_s, abs_zero]
      exact mul_nonneg (sub_nonneg.mpr ht₀T) hMh0
  by_cases hint : Integrable (fun ω ↦ gamePayoffProcess g h α β ht₀T (τ ω) ω) P
  · refine abs_integral_le_integral_abs.trans ?_
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const _) (Filter.Eventually.of_forall hpt)).trans_eq ?_
    simp [Measure.real]
  · rw [integral_undef hint, abs_zero]
    exact add_nonneg hMg0 (mul_nonneg (sub_nonneg.mpr ht₀T) hMh0)

public section

/-- **Theorem 3.2 (`th:verification`)**: If $\varphi$ satisfies the Zachrisson equation with
unilateral constraints (`SolvesZachrisson`), then at every $(t_0, i_0) \in [0, T] \times
\mathcal{S}$, both the upper and lower game values coincide with $\varphi(t_0, i_0)$:
$\mathrm{Val}^+(t_0, i_0) = \mathrm{Val}^-(t_0, i_0) = \varphi(t_0, i_0)$. -/
theorem verification_theorem {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ : ℝ → S → ℝ} (hφ : SolvesZachrisson Q g h T φ) (i₀ : S) :
    upperGameValue Q g h T t₀ ht₀₀ ht₀T i₀ = φ t₀ i₀ ∧
      lowerGameValue Q g h T t₀ ht₀₀ ht₀T i₀ = φ t₀ i₀ := by
  classical
  obtain ⟨hφ_ac, hφ_const, hZ1, hZ2, hZ3, hZ4⟩ := hφ
  have hφ_cont := continuousOn_horizon_of_ac (ht₀₀.trans ht₀T) hφ_ac
  obtain ⟨C, _, hpay_bdd⟩ := payoff_abs_le_uniform ht₀₀ ht₀T hData
  have hweak := lowerGameValue_le_upperGameValue ht₀₀ ht₀T hData i₀
  have hphi_le_lower : φ t₀ i₀ ≤ lowerGameValue Q g h T t₀ ht₀₀ ht₀T i₀ := by
    let v_star : {v : Set.Icc (0 : ℝ) T → S → V // IsFeedbackStrategy S V T v} :=
      ⟨secondSuboptimalStrategy Q h T φ, isFeedbackStrategy_secondSuboptimalStrategy hData hφ_cont⟩
    let S_v : Set ℝ := {x : ℝ | ∃ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
      (_ : IsMemoryStrategy S U T t₀ α)
      (τ : CadlagPath S T t₀ → Set.Icc t₀ T)
      (_ : IsHorizonStoppingTime S T t₀ τ)
      (P : MeasureTheory.Measure (CadlagPath S T t₀))
      (_ : IsGeneratedProbability Q T t₀ ht₀T α (memoryOfFeedback v_star.1 ht₀₀) i₀ P),
      x = ∫ ω, gamePayoffProcess g h α (memoryOfFeedback v_star.1 ht₀₀) ht₀T (τ ω) ω ∂P}
    have hSv_ne : S_v.Nonempty := by
      let u₀ : Set.Icc (0 : ℝ) T → S → U := fun _ _ ↦ Classical.arbitrary U
      have hu₀ : IsFeedbackStrategy S U T u₀ := fun _ ↦ measurable_const
      let ϑ₀ : Set.Icc (0 : ℝ) T → S → Bool := fun _ _ ↦ true
      have hϑ₀ : IsStoppingRule S T ϑ₀ :=
        fun _ ↦ ⟨fun _ ↦ tendsto_const_nhds, fun _ ↦ ⟨true, tendsto_const_nhds⟩⟩
      exact ⟨_, memoryOfFeedback u₀ ht₀₀, hu₀.isMemoryStrategy_memoryOfFeedback ht₀₀,
        ruleStoppingTime ϑ₀ ht₀₀ ht₀T, hϑ₀.isHorizonStoppingTime_ruleStoppingTime ht₀₀ ht₀T,
        generatedProb Q g h T t₀ ht₀₀ ht₀T hData u₀ v_star.1 i₀,
        isGeneratedProbability_generatedProb ht₀₀ ht₀T hData hu₀ v_star.2 i₀, rfl⟩
    have hphi_le_inf : φ t₀ i₀ ≤ sInf S_v := by
      refine le_csInf hSv_ne ?_
      rintro x ⟨α, hα, τ, hτ, P, hP, rfl⟩
      exact proposition_v_suboptimal ht₀₀ ht₀T hData hφ_ac hφ_const hZ2 hZ4 hα hτ hP
    have hbdd_sup : BddAbove (Set.range fun v :
        {v : Set.Icc (0 : ℝ) T → S → V // IsFeedbackStrategy S V T v} ↦
        sInf {x : ℝ | ∃ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
          (_ : IsMemoryStrategy S U T t₀ α)
          (τ : CadlagPath S T t₀ → Set.Icc t₀ T)
          (_ : IsHorizonStoppingTime S T t₀ τ)
          (P : MeasureTheory.Measure (CadlagPath S T t₀))
          (_ : IsGeneratedProbability Q T t₀ ht₀T α (memoryOfFeedback v.1 ht₀₀) i₀ P),
          x = ∫ ω, gamePayoffProcess g h α (memoryOfFeedback v.1 ht₀₀) ht₀T (τ ω) ω ∂P}) := by
      refine ⟨C, ?_⟩
      rintro y ⟨v, rfl⟩
      let u₀ : Set.Icc (0 : ℝ) T → S → U := fun _ _ ↦ Classical.arbitrary U
      have hu₀ : IsFeedbackStrategy S U T u₀ := fun _ ↦ measurable_const
      let ϑ₀ : Set.Icc (0 : ℝ) T → S → Bool := fun _ _ ↦ true
      have hϑ₀ : IsStoppingRule S T ϑ₀ :=
        fun _ ↦ ⟨fun _ ↦ tendsto_const_nhds, fun _ ↦ ⟨true, tendsto_const_nhds⟩⟩
      let P₀ := generatedProb Q g h T t₀ ht₀₀ ht₀T hData u₀ v.1 i₀
      have hP₀ := isGeneratedProbability_generatedProb ht₀₀ ht₀T hData hu₀ v.2 i₀
      have hP₀_prob : IsProbabilityMeasure P₀ := hP₀.1
      have h_inf_le : sInf {x : ℝ | ∃ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
          (_ : IsMemoryStrategy S U T t₀ α)
          (τ : CadlagPath S T t₀ → Set.Icc t₀ T)
          (_ : IsHorizonStoppingTime S T t₀ τ)
          (P : MeasureTheory.Measure (CadlagPath S T t₀))
          (_ : IsGeneratedProbability Q T t₀ ht₀T α (memoryOfFeedback v.1 ht₀₀) i₀ P),
          x = ∫ ω, gamePayoffProcess g h α (memoryOfFeedback v.1 ht₀₀) ht₀T (τ ω) ω ∂P} ≤
          ∫ ω, gamePayoffProcess g h (memoryOfFeedback u₀ ht₀₀)
            (memoryOfFeedback v.1 ht₀₀) ht₀T (ruleStoppingTime ϑ₀ ht₀₀ ht₀T ω) ω ∂P₀ :=
        csInf_le ⟨-C, by
          rintro z ⟨α, _, τ, _, P, hP, rfl⟩; exact neg_le_of_abs_le (hpay_bdd α _ τ P hP.1)⟩
          ⟨memoryOfFeedback u₀ ht₀₀, hu₀.isMemoryStrategy_memoryOfFeedback ht₀₀,
            ruleStoppingTime ϑ₀ ht₀₀ ht₀T,
            hϑ₀.isHorizonStoppingTime_ruleStoppingTime ht₀₀ ht₀T, P₀, hP₀, rfl⟩
      exact h_inf_le.trans (le_of_abs_le (hpay_bdd _ _ _ P₀ hP₀_prob))
    rw [lowerGameValue_eq]
    exact hphi_le_inf.trans (le_csSup hbdd_sup ⟨v_star, rfl⟩)
  have hupper_le_phi : upperGameValue Q g h T t₀ ht₀₀ ht₀T i₀ ≤ φ t₀ i₀ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let u_hat : {u : Set.Icc (0 : ℝ) T → S → U // IsFeedbackStrategy S U T u} :=
      ⟨firstSuboptimalStrategy Q h T φ, isFeedbackStrategy_firstSuboptimalStrategy hData hφ_cont⟩
    let ϑ_eps : {ϑ : Set.Icc (0 : ℝ) T → S → Bool // IsStoppingRule S T ϑ} :=
      ⟨epsSuboptimalStoppingRule φ g T ε, isStoppingRule_epsSuboptimalStoppingRule⟩
    let S_u : Set ℝ := {x : ℝ | ∃ (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
      (_ : IsMemoryStrategy S V T t₀ β)
      (P : MeasureTheory.Measure (CadlagPath S T t₀))
      (_ : IsGeneratedProbability Q T t₀ ht₀T (memoryOfFeedback u_hat.1 ht₀₀) β i₀ P),
      x = ∫ ω, gamePayoffProcess g h (memoryOfFeedback u_hat.1 ht₀₀) β ht₀T
        (ruleStoppingTime ϑ_eps.1 ht₀₀ ht₀T ω) ω ∂P}
    have hSu_ne : S_u.Nonempty := by
      let v₀ : Set.Icc (0 : ℝ) T → S → V := fun _ _ ↦ Classical.arbitrary V
      have hv₀ : IsFeedbackStrategy S V T v₀ := fun _ ↦ measurable_const
      exact ⟨_, memoryOfFeedback v₀ ht₀₀, hv₀.isMemoryStrategy_memoryOfFeedback ht₀₀,
        generatedProb Q g h T t₀ ht₀₀ ht₀T hData u_hat.1 v₀ i₀,
        isGeneratedProbability_generatedProb ht₀₀ ht₀T hData u_hat.2 hv₀ i₀, rfl⟩
    have hsup_le : sSup S_u ≤ φ t₀ i₀ + ε := by
      refine csSup_le hSu_ne ?_
      rintro x ⟨β, hβ, P, hP, rfl⟩
      exact proposition_u_stable_eps hε ht₀₀ ht₀T hData hφ_ac hφ_const hZ1 hZ2 hZ3 hβ hP
    have hbdd_inf : BddBelow (Set.range fun p :
        {u : Set.Icc (0 : ℝ) T → S → U // IsFeedbackStrategy S U T u} ×
          {ϑ : Set.Icc (0 : ℝ) T → S → Bool // IsStoppingRule S T ϑ} ↦
        sSup {x : ℝ | ∃ (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
          (_ : IsMemoryStrategy S V T t₀ β)
          (P : MeasureTheory.Measure (CadlagPath S T t₀))
          (_ : IsGeneratedProbability Q T t₀ ht₀T (memoryOfFeedback p.1.1 ht₀₀) β i₀ P),
          x = ∫ ω, gamePayoffProcess g h (memoryOfFeedback p.1.1 ht₀₀) β ht₀T
            (ruleStoppingTime p.2.1 ht₀₀ ht₀T ω) ω ∂P}) := by
      refine ⟨-C, ?_⟩
      rintro y ⟨⟨u, ϑ⟩, rfl⟩
      let v₀ : Set.Icc (0 : ℝ) T → S → V := fun _ _ ↦ Classical.arbitrary V
      have hv₀ : IsFeedbackStrategy S V T v₀ := fun _ ↦ measurable_const
      let P₀ := generatedProb Q g h T t₀ ht₀₀ ht₀T hData u.1 v₀ i₀
      have hP₀ := isGeneratedProbability_generatedProb ht₀₀ ht₀T hData u.2 hv₀ i₀
      have hP₀_prob : IsProbabilityMeasure P₀ := hP₀.1
      have h_le_sup : ∫ ω, gamePayoffProcess g h (memoryOfFeedback u.1 ht₀₀)
          (memoryOfFeedback v₀ ht₀₀) ht₀T (ruleStoppingTime ϑ.1 ht₀₀ ht₀T ω) ω ∂P₀ ≤
          sSup {x : ℝ | ∃ (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
            (_ : IsMemoryStrategy S V T t₀ β)
            (P : MeasureTheory.Measure (CadlagPath S T t₀))
            (_ : IsGeneratedProbability Q T t₀ ht₀T (memoryOfFeedback u.1 ht₀₀) β i₀ P),
            x = ∫ ω, gamePayoffProcess g h (memoryOfFeedback u.1 ht₀₀) β ht₀T
              (ruleStoppingTime ϑ.1 ht₀₀ ht₀T ω) ω ∂P} :=
        le_csSup ⟨C, by rintro z ⟨β, _, P, hP, rfl⟩; exact le_of_abs_le (hpay_bdd _ β _ P hP.1)⟩
          ⟨memoryOfFeedback v₀ ht₀₀, hv₀.isMemoryStrategy_memoryOfFeedback ht₀₀, P₀, hP₀, rfl⟩
      exact (neg_le_of_abs_le (hpay_bdd _ _ _ P₀ hP₀_prob)).trans h_le_sup
    rw [upperGameValue_eq]
    exact (csInf_le hbdd_inf ⟨(u_hat, ϑ_eps), rfl⟩).trans hsup_le
  exact ⟨le_antisymm hupper_le_phi (hphi_le_lower.trans hweak),
    le_antisymm (hweak.trans hupper_le_phi) hphi_le_lower⟩

/-- Uniqueness of the solution to the Zachrisson equation with unilateral constraints, deduced
from `verification_theorem` on `[0, T]` and constant extension outside `[0, T]`. -/
theorem unique_solvesZachrisson {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T)
    {φ₁ φ₂ : ℝ → S → ℝ} (hφ₁ : SolvesZachrisson Q g h T φ₁)
    (hφ₂ : SolvesZachrisson Q g h T φ₂) : φ₁ = φ₂ := by
  classical
  have h_on_Icc : ∀ t ∈ Set.Icc 0 T, ∀ i : S, φ₁ t i = φ₂ t i := fun t ht i ↦
    ((verification_theorem ht.1 ht.2 hData hφ₁ i).1).symm.trans
      (verification_theorem ht.1 ht.2 hData hφ₂ i).1
  ext t i
  rcases lt_or_ge t 0 with ht0 | ht0
  · rw [hφ₁.2.1.1 t ht0.le i, hφ₂.2.1.1 t ht0.le i]
    exact h_on_Icc 0 (Set.left_mem_Icc.mpr hT) i
  · rcases le_or_gt t T with htT | htT
    · exact h_on_Icc t ⟨ht0, htT⟩ i
    · rw [hφ₁.2.1.2 t htT.le i, hφ₂.2.1.2 t htT.le i]
      exact h_on_Icc T (Set.right_mem_Icc.mpr hT) i

/-- **Theorem 3.3 (`th:existence`)**: Under standing assumptions `(H1)`–`(H4)` (`IsMarkovGameData`),
there exists a unique trajectory $\varphi : \mathbb{R} \to \mathcal{S} \to \mathbb{R}$ solving
the Zachrisson equation with unilateral constraints. -/
theorem existsUnique_solvesZachrisson {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T : ℝ} (hT : 0 ≤ T) (hData : IsMarkovGameData Q g h T) :
    ∃! φ : ℝ → S → ℝ, SolvesZachrisson Q g h T φ := by
  obtain ⟨φ, hφ⟩ := exists_solvesZachrisson hT hData
  exact ⟨φ, hφ, fun ψ hψ ↦ unique_solvesZachrisson hT hData hψ hφ⟩

/-- **Corollary 3.4 (`corr:value`, equality of upper and lower game values)**: Under standing
assumptions `(H1)`–`(H4)`, the upper and lower values of the one-side stopping Markov game coincide
at every $(t_0, i_0) \in [0, T] \times \mathcal{S}$. -/
theorem upperGameValue_eq_lowerGameValue {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T) (i₀ : S) :
    upperGameValue Q g h T t₀ ht₀₀ ht₀T i₀ = lowerGameValue Q g h T t₀ ht₀₀ ht₀T i₀ := by
  classical
  obtain ⟨φ, hφ⟩ := exists_solvesZachrisson (ht₀₀.trans ht₀T) hData
  have hver := verification_theorem ht₀₀ ht₀T hData hφ i₀
  exact hver.1.trans hver.2.symm

/-- **Corollary 3.4 (`corr:value`, existence of the game value)**: Under standing assumptions
`(H1)`–`(H4)`, there exists the value of the one-side stopping Markov game at every
$(t_0, i_0) \in [0, T] \times \mathcal{S}$. -/
theorem exists_gameValue {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [SecondCountableTopology U]
    [MeasurableSpace U] [BorelSpace U] [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T) (i₀ : S) :
    ∃ val : ℝ, upperGameValue Q g h T t₀ ht₀₀ ht₀T i₀ = val ∧
      lowerGameValue Q g h T t₀ ht₀₀ ht₀T i₀ = val := by
  classical
  obtain ⟨φ, hφ⟩ := exists_solvesZachrisson (ht₀₀.trans ht₀T) hData
  exact ⟨φ t₀ i₀, verification_theorem ht₀₀ ht₀T hData hφ i₀⟩

end

end Papers.arxiv_2208_03701
