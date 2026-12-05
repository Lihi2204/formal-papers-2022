module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saad Kriouile, Mohamad Assaad, "Minimizing
   the Age of Incorrect Information for Unknown Markovian Source", arXiv:2210.09681 (v1),
   https://arxiv.org/abs/2210.09681. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_09681.ConcentrationBounds
public import Papers.arxiv_2210_09681.FeedbackPolicies
public import Papers.arxiv_2210_09681.ThresholdMapRegularity

/-!
# Online Threshold-Learning Policies and Empirical History Estimators

Formalizes empirical history estimators (`histReceptionCount`, `histSampleCount`, `isSampleSlot`,
`histSampleSum`, `histEstimator`), Algorithm 2's phase machine (`LearningPhase`,
`repairedPhaseStep`, `paperPhaseStep`, `foldHistPhase`, `learningCurrentThreshold`),
`repairedLearningPolicy`, `paperLearningPolicy`, and Section 6's `greedyLearningPolicy` for
Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`).

## Main declarations

- **Empirical history estimators**:
  `histReceptionCount`, `histSampleCount`, `isSampleSlot`, `histSampleSum`, `histEstimator`,
  `count_isSampleSlot_eq`, `histEstimator_mem_Icc`.
- **Algorithm 2 & greedy policies**:
  `LearningPhase`, `repairedPhaseStep`, `paperPhaseStep`, `foldHistPhase`,
  `learningCurrentThreshold`, `repairedLearningPolicy`, `paperLearningPolicy`,
  `greedyLearningPolicy`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Section 1: History Estimators and Algorithm 2 Policies -/

section LearningAlgorithmDefs

/-- Number of receptions in `hist : Fin t → Option (Fin N × Bool)` at slots `s ≥ 1`. -/
def histReceptionCount {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) : ℕ :=
  ∑ i : Fin t, if 1 ≤ i.1 ∧ (hist i).isSome then 1 else 0

theorem histReceptionCount_def {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) :
    histReceptionCount hist = ∑ i : Fin t, if 1 ≤ i.1 ∧ (hist i).isSome then 1 else 0 := by rfl

@[simp] theorem histReceptionCount_obsFeedbackHistory {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    histReceptionCount (obsFeedbackHistory φ X c (t + 1)) = feedbackReceptionCount φ X c t := by
  induction t with
  | zero =>
    rw [histReceptionCount_def, feedbackReceptionCount_zero,
      (Finset.univ_unique : (Finset.univ : Finset (Fin 1)) = {0}), Finset.sum_singleton]; simp
  | succ t ih =>
    rw [histReceptionCount_def, Fin.univ_succAbove _ (Fin.last (t + 1)), Finset.sum_cons]
    simp only [Finset.sum_map, Fin.val_last, Fin.succAboveEmb_apply, Fin.succAbove_last,
      Fin.val_castSucc, obsFeedbackHistory_apply, Nat.le_add_left, true_and]
    rw [← show histReceptionCount (obsFeedbackHistory φ X c (t + 1)) =
        ∑ x : Fin (t + 1), if 1 ≤ x.1 ∧ (obsFeedbackOutcome φ X c x.1).isSome then 1 else 0 from
      by rw [histReceptionCount_def]; simp only [obsFeedbackHistory_apply]]
    rw [ih, feedbackReceptionCount_succ, add_comm]

/-- Sample count `m = i - 1` of transition observations in `hist` (`0` prior to `t_2`). -/
def histSampleCount {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) : ℕ :=
  histReceptionCount hist - 1

theorem histSampleCount_def {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) :
    histSampleCount hist = histReceptionCount hist - 1 := by rfl

@[simp] theorem histSampleCount_obsFeedbackHistory {N : ℕ} (φ : FeedbackCausalPolicy N)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ) :
    histSampleCount (obsFeedbackHistory φ X c (t + 1)) = feedbackReceptionCount φ X c t - 1 := by
  rw [histSampleCount_def, histReceptionCount_obsFeedbackHistory]

/-- Boolean test identifying receptions `t_2, …, t_i` that carry valid transition samples. -/
def isSampleSlot {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) (s : Fin t) : Bool :=
  (hist s).isSome && decide (∃ u : Fin t, 1 ≤ u.1 ∧ u.1 < s.1 ∧ (hist u).isSome)

theorem isSampleSlot_def {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) (s : Fin t) :
    isSampleSlot hist s =
      ((hist s).isSome && decide (∃ u : Fin t, 1 ≤ u.1 ∧ u.1 < s.1 ∧ (hist u).isSome)) := by
  rfl

/-- Sum of piggybacked `1`-bits across sample receptions `t_2, …, t_i` in `hist`. -/
def histSampleSum {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) : ℝ :=
  ∑ s : Fin t, if isSampleSlot hist s then match hist s with | some (_, true) => 1 | _ => 0 else 0

theorem histSampleSum_def {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) :
    histSampleSum hist = ∑ s : Fin t,
      if isSampleSlot hist s then match hist s with | some (_, true) => 1 | _ => 0 else 0 := by
  rfl

/-- Empirical transition estimator `r_{i-1}` computed from `hist` (`Algorithm 2`, lines 959, 974,
986; equals `0` prior to `t_2`). -/
def histEstimator (N : ℕ) {t : ℕ} (hist : Fin t → Option (Fin N × Bool)) : ℝ :=
  histSampleSum hist / ((N - 1 : ℝ) * (histSampleCount hist : ℝ))

theorem histEstimator_def (N : ℕ) {t : ℕ} (hist : Fin t → Option (Fin N × Bool)) :
    histEstimator N hist = histSampleSum hist / ((N - 1 : ℝ) * (histSampleCount hist : ℝ)) := by
  rfl

/-- Exact sample-slot count identity `∑ isSampleSlot = histSampleCount hist`. -/
theorem count_isSampleSlot_eq {N t : ℕ} (hist : Fin t → Option (Fin N × Bool)) :
    (∑ s : Fin t, if isSampleSlot hist s then 1 else 0) = histSampleCount hist := by
  induction t with
  | zero => simp [histSampleCount_def, histReceptionCount_def]
  | succ t ih =>
    let prev : Fin t → Option (Fin N × Bool) := fun i ↦ hist i.castSucc
    have hcast : ∀ j : Fin t, isSampleSlot hist j.castSucc = isSampleSlot prev j := fun j ↦ by
      simp only [isSampleSlot, prev]; congr 1; rw [decide_eq_decide]
      exact ⟨fun ⟨u, h1, h2, h3⟩ ↦ ⟨⟨u.1, lt_trans h2 j.2⟩, h1, h2, h3⟩,
        fun ⟨u, h1, h2, h3⟩ ↦ ⟨u.castSucc, h1, h2, h3⟩⟩
    have hrec_split : histReceptionCount hist = histReceptionCount prev +
        if 1 ≤ t ∧ (hist (Fin.last t)).isSome then 1 else 0 := by
      rw [histReceptionCount_def, Fin.univ_succAbove _ (Fin.last t), Finset.sum_cons]
      simp only [Finset.sum_map, Fin.val_last, Fin.succAboveEmb_apply, Fin.succAbove_last,
        Fin.val_castSucc]
      exact add_comm _ _
    rw [Fin.univ_succAbove _ (Fin.last t), Finset.sum_cons]
    simp only [Finset.sum_map, Fin.succAboveEmb_apply, Fin.succAbove_last, hcast]
    rw [ih, histSampleCount_def, histSampleCount_def, hrec_split]
    by_cases hlast : 1 ≤ t ∧ (hist (Fin.last t)).isSome = true
    · simp only [hlast, and_self, ↓reduceIte]
      by_cases hex : ∃ u : Fin t, 1 ≤ u.1 ∧ (prev u).isSome = true
      · obtain ⟨u₀, hu₀1, hu₀2⟩ := hex
        have hpos : 1 ≤ histReceptionCount prev := by
          rw [histReceptionCount_def]
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u₀)).trans'
            (by simp [hu₀1, hu₀2])
        have hsl : isSampleSlot hist (Fin.last t) = true := by
          simp only [isSampleSlot, hlast.2, Bool.true_and, decide_eq_true_eq, Fin.val_last]
          exact ⟨u₀.castSucc, hu₀1, u₀.2, hu₀2⟩
        rw [hsl]; simp; omega
      · push Not at hex
        have hzero : histReceptionCount prev = 0 := by
          rw [histReceptionCount_def]
          exact Finset.sum_eq_zero fun u _ ↦ by
            split_ifs with hu; exacts [absurd hu.2 (by simp [hex u hu.1]), rfl]
        have hsl : isSampleSlot hist (Fin.last t) = false := by
          simp only [isSampleSlot, hlast.2, Bool.true_and, decide_eq_false_iff_not]
          rintro ⟨u, hu1, hut, hus⟩; exact hex ⟨u.1, hut⟩ hu1 hus
        rw [hsl, hzero]; simp
    · have hsl : isSampleSlot hist (Fin.last t) = false := by
        simp only [isSampleSlot, Bool.and_eq_false_iff, decide_eq_false_iff_not, not_exists,
          not_and, Fin.val_last]
        exact Classical.byContradiction fun h ↦ by
          push Not at h
          exact hlast ⟨by obtain ⟨u, hu1, hut, _⟩ := h.2; omega, Bool.eq_true_of_not_eq_false h.1⟩
      rw [hsl, ite_eq_right_iff.mpr fun h ↦ (hlast h).elim]; simp

/-- Deterministic range bound `0 ≤ histEstimator N hist ≤ 1 / (N - 1)` for `2 ≤ N`. -/
theorem histEstimator_mem_Icc {N t : ℕ} (hN : 2 ≤ N) (hist : Fin t → Option (Fin N × Bool)) :
    histEstimator N hist ∈ Set.Icc 0 (1 / (N - 1 : ℝ)) := by
  have hN2 : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hsum_nn : 0 ≤ histSampleSum hist := by
    rw [histSampleSum_def]; refine Finset.sum_nonneg fun s _ ↦ ?_
    split_ifs
    · rcases hist s with _ | ⟨_, b⟩ <;> [norm_num; cases b <;> norm_num]
    · norm_num
  have hsum_ub : histSampleSum hist ≤ (histSampleCount hist : ℝ) := by
    rw [histSampleSum_def, ← count_isSampleSlot_eq hist, Nat.cast_sum]
    refine Finset.sum_le_sum fun s _ ↦ ?_; split_ifs
    · rcases hist s with _ | ⟨_, b⟩ <;> [norm_num; cases b <;> norm_num]
    · norm_num
  rw [histEstimator_def]
  refine ⟨div_nonneg hsum_nn (mul_nonneg hN1.le (Nat.cast_nonneg _)), ?_⟩
  rcases Nat.eq_zero_or_pos (histSampleCount hist) with h0 | hpos
  · rw [h0, Nat.cast_zero, mul_zero, div_zero]; exact div_nonneg zero_le_one hN1.le
  · have hm : (0 : ℝ) < histSampleCount hist := Nat.cast_pos.mpr hpos
    rw [div_le_div_iff₀ (mul_pos hN1 hm) hN1]; nlinarith

/-- Control phases of Algorithm 2 (`euclid2`). -/
inductive LearningPhase : Type
  | explore0 | explore1 | exploit | infinite
  deriving DecidableEq, Repr

/-- Single-reception phase transition of `repairedLearningPolicy` (with symmetric `3 √(log T / m)`
confidence guard in the second `While` loop). -/
def repairedPhaseStep (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ph : LearningPhase) (m : ℕ)
    (rHatVal : ℝ) : LearningPhase :=
  if m = 0 then ph else
    let rl := rLimit N ρ lam; let rad := Real.sqrt (Real.log T / (m : ℝ))
    match ph with
    | .explore0 =>
      if rHatVal + rad < rl then
        if 3 * rad < rHatVal ∧ rHatVal + 3 * rad < rl then .exploit else .explore1
      else if rl ≤ rHatVal - rad then .infinite else .explore0
    | .explore1 => if 3 * rad < rHatVal ∧ rHatVal + 3 * rad < rl then .exploit else .explore1
    | .exploit => .exploit | .infinite => .infinite

theorem repairedPhaseStep_def (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ph : LearningPhase) (m : ℕ)
    (rHatVal : ℝ) :
    repairedPhaseStep N ρ lam T ph m rHatVal =
      if m = 0 then ph else
        let rl := rLimit N ρ lam; let rad := Real.sqrt (Real.log T / (m : ℝ))
        match ph with
        | .explore0 =>
          if rHatVal + rad < rl then
            if 3 * rad < rHatVal ∧ rHatVal + 3 * rad < rl then .exploit else .explore1
          else if rl ≤ rHatVal - rad then .infinite else .explore0
        | .explore1 => if 3 * rad < rHatVal ∧ rHatVal + 3 * rad < rl then .exploit else .explore1
        | .exploit => .exploit | .infinite => .infinite := by rfl

/-- Single-reception phase transition of `paperLearningPolicy` (`age_belief.tex:950-996`, with
one-sided `2 √(log T / m)` upper guard in the second `While` loop). -/
def paperPhaseStep (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ph : LearningPhase) (m : ℕ)
    (rHatVal : ℝ) : LearningPhase :=
  if m = 0 then ph else
    let rl := rLimit N ρ lam; let rad := Real.sqrt (Real.log T / (m : ℝ))
    match ph with
    | .explore0 =>
      if rHatVal + rad < rl then if rHatVal + 2 * rad < rl then .exploit else .explore1
      else if rl ≤ rHatVal - rad then .infinite else .explore0
    | .explore1 => if rHatVal + 2 * rad < rl then .exploit else .explore1
    | .exploit => .exploit | .infinite => .infinite

theorem paperPhaseStep_def (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ph : LearningPhase) (m : ℕ)
    (rHatVal : ℝ) :
    paperPhaseStep N ρ lam T ph m rHatVal =
      if m = 0 then ph else
        let rl := rLimit N ρ lam; let rad := Real.sqrt (Real.log T / (m : ℝ))
        match ph with
        | .explore0 =>
          if rHatVal + rad < rl then if rHatVal + 2 * rad < rl then .exploit else .explore1
          else if rl ≤ rHatVal - rad then .infinite else .explore0
        | .explore1 => if rHatVal + 2 * rad < rl then .exploit else .explore1
        | .exploit => .exploit | .infinite => .infinite := by rfl

/-- Cumulative phase folded across receptions at slots `1..t-1` in `hist`. -/
def foldHistPhase (N : ℕ) (step : LearningPhase → ℕ → ℝ → LearningPhase) :
    {t : ℕ} → (Fin t → Option (Fin N × Bool)) → LearningPhase
  | 0, _ => .explore0
  | 1, _ => .explore0
  | s + 2, hist =>
    let prev := foldHistPhase N step (fun i : Fin (s + 1) ↦ hist i.castSucc)
    if (hist (Fin.last (s + 1))).isSome then
      step prev (histSampleCount hist) (histEstimator N hist)
    else prev

@[simp] theorem foldHistPhase_zero (N : ℕ) (step : LearningPhase → ℕ → ℝ → LearningPhase)
    (hist : Fin 0 → Option (Fin N × Bool)) : foldHistPhase N step hist = .explore0 := by rfl

@[simp] theorem foldHistPhase_one (N : ℕ) (step : LearningPhase → ℕ → ℝ → LearningPhase)
    (hist : Fin 1 → Option (Fin N × Bool)) : foldHistPhase N step hist = .explore0 := by rfl

@[simp] theorem foldHistPhase_succ_succ (N : ℕ) (step : LearningPhase → ℕ → ℝ → LearningPhase)
    (s : ℕ) (hist : Fin (s + 2) → Option (Fin N × Bool)) :
    foldHistPhase N step hist =
      let prev := foldHistPhase N step (fun i : Fin (s + 1) ↦ hist i.castSucc)
      if (hist (Fin.last (s + 1))).isSome then
        step prev (histSampleCount hist) (histEstimator N hist)
      else prev := by rfl

/-- Threshold selected by Algorithm 2 in a given `(LearningPhase, rHatVal)` state. -/
def learningCurrentThreshold (N : ℕ) (ρ lam : ℝ) (ph : LearningPhase) (rHatVal : ℝ) :
    WithTop ℕ :=
  match ph with
  | .explore0 => (0 : WithTop ℕ) | .explore1 => (0 : WithTop ℕ)
  | .exploit =>
    if 0 < rHatVal ∧ rHatVal < rLimit N ρ lam then (optThreshFin N rHatVal ρ lam : WithTop ℕ)
    else (0 : WithTop ℕ)
  | .infinite => ⊤

theorem learningCurrentThreshold_def (N : ℕ) (ρ lam : ℝ) (ph : LearningPhase) (rHatVal : ℝ) :
    learningCurrentThreshold N ρ lam ph rHatVal =
      match ph with
      | .explore0 => (0 : WithTop ℕ) | .explore1 => (0 : WithTop ℕ)
      | .exploit =>
        if 0 < rHatVal ∧ rHatVal < rLimit N ρ lam then (optThreshFin N rHatVal ρ lam : WithTop ℕ)
        else (0 : WithTop ℕ)
      | .infinite => ⊤ := by rfl

/-- **Repaired Algorithm 2 (`repairedLearningPolicy`)**: online threshold-learning scheduling policy
with symmetric `3 √(log T / m)` confidence guard in the second `While` loop. -/
def repairedLearningPolicy (N : ℕ) (ρ lam : ℝ) (T : ℕ) : FeedbackCausalPolicy N where
  act
    | 0, _ => true
    | s + 1, hist =>
      let ph := foldHistPhase N (repairedPhaseStep N ρ lam T) hist
      decide (learningCurrentThreshold N ρ lam ph (histEstimator N hist) ≤
        ((s - histLastReception s hist : ℕ) : WithTop ℕ))

@[simp] theorem repairedLearningPolicy_act_zero (N : ℕ) (ρ lam : ℝ) (T : ℕ)
    (hist : Fin 0 → Option (Fin N × Bool)) :
    (repairedLearningPolicy N ρ lam T).act 0 hist = true := by rfl

@[simp] theorem repairedLearningPolicy_act_succ (N : ℕ) (ρ lam : ℝ) (T s : ℕ)
    (hist : Fin (s + 1) → Option (Fin N × Bool)) :
    (repairedLearningPolicy N ρ lam T).act (s + 1) hist =
      decide (learningCurrentThreshold N ρ lam
        (foldHistPhase N (repairedPhaseStep N ρ lam T) hist) (histEstimator N hist) ≤
          ((s - histLastReception s hist : ℕ) : WithTop ℕ)) := by rfl

/-- **Unrepaired Algorithm 2 (`paperLearningPolicy`)**: online threshold-learning policy as written
in `age_belief.tex:930-998` with one-sided `2 √(log T / m)` upper guard. -/
def paperLearningPolicy (N : ℕ) (ρ lam : ℝ) (T : ℕ) : FeedbackCausalPolicy N where
  act
    | 0, _ => true
    | s + 1, hist =>
      let ph := foldHistPhase N (paperPhaseStep N ρ lam T) hist
      decide (learningCurrentThreshold N ρ lam ph (histEstimator N hist) ≤
        ((s - histLastReception s hist : ℕ) : WithTop ℕ))

@[simp] theorem paperLearningPolicy_act_zero (N : ℕ) (ρ lam : ℝ) (T : ℕ)
    (hist : Fin 0 → Option (Fin N × Bool)) :
    (paperLearningPolicy N ρ lam T).act 0 hist = true := by rfl

@[simp] theorem paperLearningPolicy_act_succ (N : ℕ) (ρ lam : ℝ) (T s : ℕ)
    (hist : Fin (s + 1) → Option (Fin N × Bool)) :
    (paperLearningPolicy N ρ lam T).act (s + 1) hist =
      decide (learningCurrentThreshold N ρ lam
        (foldHistPhase N (paperPhaseStep N ρ lam T) hist) (histEstimator N hist) ≤
          ((s - histLastReception s hist : ℕ) : WithTop ℕ)) := by rfl

/-- **Section 6 greedy policy (`greedyLearningPolicy`)**: applies threshold `0` until the first
sample arrives at `t_2` (`m ≥ 1`), then greedily applies `optThresh N r_{i-1} ρ lam`. -/
def greedyLearningPolicy (N : ℕ) (ρ lam : ℝ) : FeedbackCausalPolicy N where
  act
    | 0, _ => true
    | s + 1, hist =>
      if histSampleCount hist = 0 then true
      else decide (optThresh N (histEstimator N hist) ρ lam ≤
        ((s - histLastReception s hist : ℕ) : WithTop ℕ))

@[simp] theorem greedyLearningPolicy_act_zero (N : ℕ) (ρ lam : ℝ)
    (hist : Fin 0 → Option (Fin N × Bool)) :
    (greedyLearningPolicy N ρ lam).act 0 hist = true := by rfl

@[simp] theorem greedyLearningPolicy_act_succ (N : ℕ) (ρ lam : ℝ) (s : ℕ)
    (hist : Fin (s + 1) → Option (Fin N × Bool)) :
    (greedyLearningPolicy N ρ lam).act (s + 1) hist =
      if histSampleCount hist = 0 then true
      else decide (optThresh N (histEstimator N hist) ρ lam ≤
        ((s - histLastReception s hist : ℕ) : WithTop ℕ)) := by rfl

end LearningAlgorithmDefs

end Papers.arxiv_2210_09681

end

