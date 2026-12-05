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
public import Papers.arxiv_2208_03701.UniformizedChain
public import Papers.arxiv_2208_03701.GeneratedProb

/-!
# Game Payoff Functional and Upper / Lower Game Values

This module defines the cumulative game payoff process `gamePayoffProcess` and the upper and
lower values `upperGameValue` and `lowerGameValue` of the one-side stopping Markov game, and
proves the weak minimax inequality `lowerGameValue_le_upperGameValue` (Sections 2 and 3 of
Yurii Averboukh, *Zero-sum continuous-time Markov games with one-side stopping*,
`arXiv:2208.03701`, `th39_markov_stopping_e.tex`).
-/

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix NNReal Topology

public section

namespace Papers.arxiv_2208_03701

/-! ### 3. Game Payoff Functional and Upper / Lower Game Values -/
section GameValues
/-- Cumulative game payoff process $G^{\alpha, \beta}_{t_0}(t, \omega)$
(Section 2, `th39_markov_stopping_e.tex`). -/
@[expose] noncomputable def gamePayoffProcess {S U V : Type*}
    (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ) {t₀ T : ℝ}
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (ht₀ : t₀ ≤ T)
    (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) : ℝ :=
  g t.1 (ω t) + ∫ s in t₀..t.1,
    h s (ω (clampToHorizon t₀ T ht₀ s)) (α (clampToHorizon t₀ T ht₀ s) ω)
      (β (clampToHorizon t₀ T ht₀ s) ω)
/-- Pointwise evaluation of `gamePayoffProcess`. -/
@[simp, grind =] theorem gamePayoffProcess_apply {S U V : Type*}
    (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ) {t₀ T : ℝ}
    (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
    (β : Set.Icc t₀ T → CadlagPath S T t₀ → V) (ht₀ : t₀ ≤ T)
    (t : Set.Icc t₀ T) (ω : CadlagPath S T t₀) :
    gamePayoffProcess g h α β ht₀ t ω =
      g t.1 (ω t) + ∫ s in t₀..t.1,
        h s (ω (clampToHorizon t₀ T ht₀ s)) (α (clampToHorizon t₀ T ht₀ s) ω)
          (β (clampToHorizon t₀ T ht₀ s) ω) := rfl
/-- Upper value $\mathrm{Val}^+(t_0, i_0)$ of the one-side stopping Markov game
(Section 3, `th39_markov_stopping_e.tex`). -/
noncomputable def upperGameValue {S U V : Type*} [Fintype S]
    [MeasurableSpace U] [MeasurableSpace V]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T t₀ : ℝ) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (i₀ : S) : ℝ :=
  sInf (Set.range fun p : {u : Set.Icc (0 : ℝ) T → S → U // IsFeedbackStrategy S U T u} ×
      {ϑ : Set.Icc (0 : ℝ) T → S → Bool // IsStoppingRule S T ϑ} ↦
    sSup {x : ℝ | ∃ (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
      (_ : IsMemoryStrategy S V T t₀ β)
      (P : MeasureTheory.Measure (CadlagPath S T t₀))
      (_ : IsGeneratedProbability Q T t₀ ht₀T (memoryOfFeedback p.1.1 ht₀₀) β i₀ P),
      x = ∫ ω, gamePayoffProcess g h (memoryOfFeedback p.1.1 ht₀₀) β ht₀T
        (ruleStoppingTime p.2.1 ht₀₀ ht₀T ω) ω ∂P})
/-- Definitional expansion of `upperGameValue`. -/
theorem upperGameValue_eq {S U V : Type*} [Fintype S]
    [MeasurableSpace U] [MeasurableSpace V]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T t₀ : ℝ) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (i₀ : S) :
    upperGameValue Q g h T t₀ ht₀₀ ht₀T i₀ =
      sInf (Set.range fun p : {u : Set.Icc (0 : ℝ) T → S → U // IsFeedbackStrategy S U T u} ×
          {ϑ : Set.Icc (0 : ℝ) T → S → Bool // IsStoppingRule S T ϑ} ↦
        sSup {x : ℝ | ∃ (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
          (_ : IsMemoryStrategy S V T t₀ β)
          (P : MeasureTheory.Measure (CadlagPath S T t₀))
          (_ : IsGeneratedProbability Q T t₀ ht₀T (memoryOfFeedback p.1.1 ht₀₀) β i₀ P),
          x = ∫ ω, gamePayoffProcess g h (memoryOfFeedback p.1.1 ht₀₀) β ht₀T
            (ruleStoppingTime p.2.1 ht₀₀ ht₀T ω) ω ∂P}) := by unfold upperGameValue; rfl
/-- Lower value $\mathrm{Val}^-(t_0, i_0)$ of the one-side stopping Markov game
(Section 3, `th39_markov_stopping_e.tex`). -/
noncomputable def lowerGameValue {S U V : Type*} [Fintype S]
    [MeasurableSpace U] [MeasurableSpace V]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T t₀ : ℝ) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (i₀ : S) : ℝ :=
  sSup (Set.range fun v : {v : Set.Icc (0 : ℝ) T → S → V // IsFeedbackStrategy S V T v} ↦
    sInf {x : ℝ | ∃ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
      (_ : IsMemoryStrategy S U T t₀ α)
      (τ : CadlagPath S T t₀ → Set.Icc t₀ T)
      (_ : IsHorizonStoppingTime S T t₀ τ)
      (P : MeasureTheory.Measure (CadlagPath S T t₀))
      (_ : IsGeneratedProbability Q T t₀ ht₀T α (memoryOfFeedback v.1 ht₀₀) i₀ P),
      x = ∫ ω, gamePayoffProcess g h α (memoryOfFeedback v.1 ht₀₀) ht₀T (τ ω) ω ∂P})
/-- Definitional expansion of `lowerGameValue`. -/
theorem lowerGameValue_eq {S U V : Type*} [Fintype S]
    [MeasurableSpace U] [MeasurableSpace V]
    (Q : ℝ → U → V → Matrix S S ℝ) (g : ℝ → S → ℝ) (h : ℝ → S → U → V → ℝ)
    (T t₀ : ℝ) (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (i₀ : S) :
    lowerGameValue Q g h T t₀ ht₀₀ ht₀T i₀ =
      sSup (Set.range fun v : {v : Set.Icc (0 : ℝ) T → S → V // IsFeedbackStrategy S V T v} ↦
        sInf {x : ℝ | ∃ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
          (_ : IsMemoryStrategy S U T t₀ α)
          (τ : CadlagPath S T t₀ → Set.Icc t₀ T)
          (_ : IsHorizonStoppingTime S T t₀ τ)
          (P : MeasureTheory.Measure (CadlagPath S T t₀))
          (_ : IsGeneratedProbability Q T t₀ ht₀T α (memoryOfFeedback v.1 ht₀₀) i₀ P),
          x = ∫ ω, gamePayoffProcess g h α (memoryOfFeedback v.1 ht₀₀) ht₀T (τ ω) ω ∂P}) := by
  unfold lowerGameValue; rfl
/-- Weak minimax inequality $\mathrm{Val}^-(t_0, i_0) \le \mathrm{Val}^+(t_0, i_0)$
(inequality `(126)` in Section 3, `th39_markov_stopping_e.tex`). -/
theorem lowerGameValue_le_upperGameValue {S U V : Type*} [Fintype S] [Nonempty S]
    [MetricSpace U] [CompactSpace U] [Nonempty U]
    [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [Nonempty V]
    [SecondCountableTopology V] [MeasurableSpace V] [BorelSpace V]
    {Q : ℝ → U → V → Matrix S S ℝ} {g : ℝ → S → ℝ} {h : ℝ → S → U → V → ℝ}
    {T t₀ : ℝ} (ht₀₀ : 0 ≤ t₀) (ht₀T : t₀ ≤ T) (hData : IsMarkovGameData Q g h T) (i₀ : S) :
    lowerGameValue Q g h T t₀ ht₀₀ ht₀T i₀ ≤ upperGameValue Q g h T t₀ ht₀₀ ht₀T i₀ := by
  classical
  have hT : 0 ≤ T := ht₀₀.trans ht₀T
  obtain ⟨M_g, _, hMg⟩ := exists_bound_G hT hData
  obtain ⟨M_h, hMh0, hMh⟩ := exists_bound_H hT hData
  let C : ℝ := M_g + (T - t₀) * M_h
  have hC0 : 0 ≤ C := add_nonneg ((abs_nonneg _).trans (hMg t₀ ⟨ht₀₀, ht₀T⟩ i₀))
    (mul_nonneg (sub_nonneg.mpr ht₀T) hMh0)
  have hpay_bdd : ∀ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
      (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
      (τ : CadlagPath S T t₀ → Set.Icc t₀ T) (P : Measure (CadlagPath S T t₀)),
      IsProbabilityMeasure P → |∫ ω, gamePayoffProcess g h α β ht₀T (τ ω) ω ∂P| ≤ C := by
    intro α β τ P _
    have hpt (ω : CadlagPath S T t₀) : |gamePayoffProcess g h α β ht₀T (τ ω) ω| ≤ C := by
      dsimp only [gamePayoffProcess]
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
    · refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_const C) (Filter.Eventually.of_forall hpt)).trans_eq ?_
      simp [Measure.real]
    · rw [integral_undef hint, abs_zero]; exact hC0
  have : Nonempty {v : Set.Icc (0 : ℝ) T → S → V // IsFeedbackStrategy S V T v} :=
    ⟨⟨fun _ _ ↦ Classical.arbitrary V, fun _ ↦ measurable_const⟩⟩
  have : Nonempty ({u : Set.Icc (0 : ℝ) T → S → U // IsFeedbackStrategy S U T u} ×
      {ϑ : Set.Icc (0 : ℝ) T → S → Bool // IsStoppingRule S T ϑ}) :=
    ⟨⟨⟨fun _ _ ↦ Classical.arbitrary U, fun _ ↦ measurable_const⟩,
      ⟨fun _ _ ↦ false,
        fun _ ↦ ⟨fun _ ↦ tendsto_const_nhds, fun _ ↦ ⟨false, tendsto_const_nhds⟩⟩⟩⟩⟩
  dsimp only [lowerGameValue, upperGameValue]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨v, rfl⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨⟨u, ϑ⟩, rfl⟩
  let P₀ := generatedProb Q g h T t₀ ht₀₀ ht₀T hData u.1 v.1 i₀
  have hP₀ : IsGeneratedProbability Q T t₀ ht₀T
      (memoryOfFeedback u.1 ht₀₀) (memoryOfFeedback v.1 ht₀₀) i₀ P₀ :=
    isGeneratedProbability_generatedProb ht₀₀ ht₀T hData u.2 v.2 i₀
  have hP₀_prob : IsProbabilityMeasure P₀ := hP₀.1
  let x₀ : ℝ := ∫ ω, gamePayoffProcess g h (memoryOfFeedback u.1 ht₀₀)
    (memoryOfFeedback v.1 ht₀₀) ht₀T (ruleStoppingTime ϑ.1 ht₀₀ ht₀T ω) ω ∂P₀
  have h_le_x₀ : sInf {x : ℝ | ∃ (α : Set.Icc t₀ T → CadlagPath S T t₀ → U)
      (_ : IsMemoryStrategy S U T t₀ α)
      (τ : CadlagPath S T t₀ → Set.Icc t₀ T)
      (_ : IsHorizonStoppingTime S T t₀ τ)
      (P : MeasureTheory.Measure (CadlagPath S T t₀))
      (_ : IsGeneratedProbability Q T t₀ ht₀T α (memoryOfFeedback v.1 ht₀₀) i₀ P),
      x = ∫ ω, gamePayoffProcess g h α (memoryOfFeedback v.1 ht₀₀) ht₀T (τ ω) ω ∂P} ≤ x₀ := by
    refine csInf_le ⟨-C, ?_⟩
      ⟨memoryOfFeedback u.1 ht₀₀, u.2.isMemoryStrategy_memoryOfFeedback ht₀₀,
        ruleStoppingTime ϑ.1 ht₀₀ ht₀T,
        ϑ.2.isHorizonStoppingTime_ruleStoppingTime ht₀₀ ht₀T, P₀, hP₀, rfl⟩
    rintro x ⟨α, _, τ, _, P, hP, rfl⟩
    exact neg_le_of_abs_le (hpay_bdd α _ τ P hP.1)
  have hx₀_le : x₀ ≤ sSup {x : ℝ | ∃ (β : Set.Icc t₀ T → CadlagPath S T t₀ → V)
      (_ : IsMemoryStrategy S V T t₀ β)
      (P : MeasureTheory.Measure (CadlagPath S T t₀))
      (_ : IsGeneratedProbability Q T t₀ ht₀T (memoryOfFeedback u.1 ht₀₀) β i₀ P),
      x = ∫ ω, gamePayoffProcess g h (memoryOfFeedback u.1 ht₀₀) β ht₀T
        (ruleStoppingTime ϑ.1 ht₀₀ ht₀T ω) ω ∂P} := by
    refine le_csSup ⟨C, ?_⟩
      ⟨memoryOfFeedback v.1 ht₀₀, v.2.isMemoryStrategy_memoryOfFeedback ht₀₀, P₀, hP₀, rfl⟩
    rintro x ⟨β, _, P, hP, rfl⟩
    exact le_of_abs_le (hpay_bdd _ β _ P hP.1)
  exact h_le_x₀.trans hx₀_le
end GameValues

end Papers.arxiv_2208_03701
