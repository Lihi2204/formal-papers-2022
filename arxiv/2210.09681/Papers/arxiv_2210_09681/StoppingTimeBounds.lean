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

public import Papers.arxiv_2210_09681.StoppedMarkovHoeffding

import TauCeti.Probability.Process.StoppedValue

/-!
# Exploration Stopping Times and Renewal Concentration for Algorithm 2

Formalizes Section 5 (`T_0`, `T_1`, events `A(T_0)` and `B(T_0)`, Propositions 4–7) and
Appendix H (Lemmas 17–18) of Kriouile and Assaad, *"Minimizing the Age of Incorrect Information
for Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- **Algorithm 2 trajectory phases and stopping times**:
  `phaseAt`, `explore0ExitTime`, `explore1ExitTime`, `isStoppingTime_explore0ExitTime`,
  `isStoppingTime_explore1ExitTime`, `eventA`, `eventB`,
  `learning_goodEstimatorEvent_compl_le_pow_seven`, `phaseAt_ne_infinite_on_good_of_lt`,
  `phaseAt_mem_explore0_or_infinite_on_good_of_gt`.
- **Exploration exit bounds and post-`T_1` renewal concentration (Propositions 4–7)**:
  `repaired_prop4_explore_renewal_tail`, `prop5_explore0ExitTime_tail`,
  `prop6_explore1ExitTime_tail`, `postExploreActive`, `prop7_postExplore_renewal_tail`,
  `postExplore_feedbackReceptionCount_ge_on_good`.

## Formalization Notes

- **Erratum 4**: Replaces Proposition 4's geometric slot-count Hoeffding bound and global
  Lipschitz assumption on `r ↦ n(r)` with Binomial / bounded-threshold renewal concentration
  (`repaired_prop4_explore_renewal_tail`, `prop7_postExplore_renewal_tail`) and symmetric
  `3 √(log T / m)` compact interval confinement on `[r^* / 2, min ((r^* + r_l) / 2) (1 / (N - 1))]`
  (`compact_confinement_on_good`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Section 1: Algorithm 2 Trajectory Phases, Stopping Times, and Good-Event Coupling -/

section ExplorationStoppingTimes

/-- Algorithm 2 control phase `foldHistPhase` at the end of slot `t` under
`repairedLearningPolicy N ρ lam T`. -/
def phaseAt (N : ℕ) (ρ lam : ℝ) (T t : ℕ) (ω : SourceChannelSpace N) : LearningPhase :=
  foldHistPhase N (repairedPhaseStep N ρ lam T)
    (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1))

theorem phaseAt_def (N : ℕ) (ρ lam : ℝ) (T t : ℕ) (ω : SourceChannelSpace N) :
    phaseAt N ρ lam T t ω = foldHistPhase N (repairedPhaseStep N ρ lam T)
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) := by
  rw [phaseAt]

@[simp] theorem phaseAt_zero (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N) :
    phaseAt N ρ lam T 0 ω = .explore0 := by
  rw [phaseAt_def, foldHistPhase_one]

theorem phaseAt_succ (N : ℕ) (ρ lam : ℝ) (T t : ℕ) (ω : SourceChannelSpace N) :
    phaseAt N ρ lam T (t + 1) ω =
      let hist := obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 2)
      if (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)).isSome then
        repairedPhaseStep N ρ lam T (phaseAt N ρ lam T t ω)
          (histSampleCount hist) (histEstimator N hist)
      else phaseAt N ρ lam T t ω := by
  rw [phaseAt_def, foldHistPhase_succ_succ, phaseAt_def]
  have hprev : (fun i : Fin (t + 1) ↦
      obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 2) i.castSucc) =
      obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1) := by
    funext i; simp only [obsFeedbackHistory_apply, Fin.val_castSucc]
  have hlast : (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 2)
      (Fin.last (t + 1))) =
      obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1) := by
    simp only [obsFeedbackHistory_apply, Fin.val_last]
  rw [hprev, hlast]

theorem repairedPhaseStep_exploit (N : ℕ) (ρ lam : ℝ) (T m : ℕ) (rHatVal : ℝ) :
    repairedPhaseStep N ρ lam T .exploit m rHatVal = .exploit := by
  rw [repairedPhaseStep_def]; split_ifs <;> rfl

theorem repairedPhaseStep_infinite (N : ℕ) (ρ lam : ℝ) (T m : ℕ) (rHatVal : ℝ) :
    repairedPhaseStep N ρ lam T .infinite m rHatVal = .infinite := by
  rw [repairedPhaseStep_def]; split_ifs <;> rfl

theorem repairedPhaseStep_ne_explore0 (N : ℕ) (ρ lam : ℝ) (T : ℕ) {ph : LearningPhase}
    (hph : ph ≠ .explore0) (m : ℕ) (rHatVal : ℝ) :
    repairedPhaseStep N ρ lam T ph m rHatVal ≠ .explore0 := by
  rw [repairedPhaseStep_def]
  cases ph with
  | explore0 => exact absurd rfl hph
  | explore1 =>
    dsimp only; split_ifs <;> decide
  | exploit => simp
  | infinite => simp

theorem phaseAt_eq_exploit_of_le (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N)
    {s t : ℕ} (hst : s ≤ t) (hs : phaseAt N ρ lam T s ω = .exploit) :
    phaseAt N ρ lam T t ω = .exploit := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    rw [← add_assoc, phaseAt_succ, ih (Nat.le_add_right s d)]
    split_ifs <;> [exact repairedPhaseStep_exploit _ _ _ _ _ _; rfl]

theorem phaseAt_eq_infinite_of_le (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N)
    {s t : ℕ} (hst : s ≤ t) (hs : phaseAt N ρ lam T s ω = .infinite) :
    phaseAt N ρ lam T t ω = .infinite := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    rw [← add_assoc, phaseAt_succ, ih (Nat.le_add_right s d)]
    split_ifs <;> [exact repairedPhaseStep_infinite _ _ _ _ _ _; rfl]

theorem phaseAt_ne_explore0_of_le (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N)
    {s t : ℕ} (hst : s ≤ t) (hs : phaseAt N ρ lam T s ω ≠ .explore0) :
    phaseAt N ρ lam T t ω ≠ .explore0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  induction d with
  | zero => simpa using hs
  | succ d ih =>
    rw [← add_assoc, phaseAt_succ]
    split_ifs
    · exact repairedPhaseStep_ne_explore0 _ _ _ _ (ih (Nat.le_add_right s d)) _ _
    · exact ih (Nat.le_add_right s d)

theorem phaseAt_ne_infinite_of_le (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N)
    {s t : ℕ} (hst : s ≤ t) (ht : phaseAt N ρ lam T t ω ≠ .infinite) :
    phaseAt N ρ lam T s ω ≠ .infinite :=
  fun hs ↦ ht (phaseAt_eq_infinite_of_le N ρ lam T ω hst hs)

theorem phaseAt_eq_exploit_or_infinite_of_le (N : ℕ) (ρ lam : ℝ) (T : ℕ)
    (ω : SourceChannelSpace N) {s t : ℕ} (hst : s ≤ t)
    (hs : phaseAt N ρ lam T s ω = .exploit ∨ phaseAt N ρ lam T s ω = .infinite) :
    phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite := by
  rcases hs with h | h
  · exact Or.inl (phaseAt_eq_exploit_of_le N ρ lam T ω hst h)
  · exact Or.inr (phaseAt_eq_infinite_of_le N ρ lam T ω hst h)

/-- First slot `T_0 ≤ T` at which `repairedLearningPolicy` exits `.explore0` (capped at `T`). -/
def explore0ExitTime (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N) : ℕ := by
  classical
  exact Nat.find (⟨T, Or.inl rfl⟩ : ∃ t : ℕ, t = T ∨ phaseAt N ρ lam T t ω ≠ .explore0)

/-- First slot `T_1 ≤ T` at which `repairedLearningPolicy` enters `.exploit` or `.infinite`
(capped at `T`). -/
def explore1ExitTime (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N) : ℕ := by
  classical
  exact Nat.find (⟨T, Or.inl rfl⟩ :
    ∃ t : ℕ, t = T ∨ (phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite))

theorem explore0ExitTime_le (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N) :
    explore0ExitTime N ρ lam T ω ≤ T := by
  classical
  rw [explore0ExitTime]
  exact Nat.find_min' (⟨T, Or.inl rfl⟩ :
    ∃ t : ℕ, t = T ∨ phaseAt N ρ lam T t ω ≠ .explore0) (Or.inl rfl)

theorem explore1ExitTime_le (N : ℕ) (ρ lam : ℝ) (T : ℕ) (ω : SourceChannelSpace N) :
    explore1ExitTime N ρ lam T ω ≤ T := by
  classical
  rw [explore1ExitTime]
  exact Nat.find_min' (⟨T, Or.inl rfl⟩ :
    ∃ t : ℕ, t = T ∨ (phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite))
    (Or.inl rfl)

theorem explore0ExitTime_le_explore1ExitTime (N : ℕ) (ρ lam : ℝ) (T : ℕ)
    (ω : SourceChannelSpace N) :
    explore0ExitTime N ρ lam T ω ≤ explore1ExitTime N ρ lam T ω := by
  classical
  rw [explore0ExitTime, explore1ExitTime]
  let hex0 : ∃ t : ℕ, t = T ∨ phaseAt N ρ lam T t ω ≠ .explore0 := ⟨T, Or.inl rfl⟩
  let hex1 : ∃ t : ℕ, t = T ∨
      (phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite) := ⟨T, Or.inl rfl⟩
  refine Nat.find_min' hex0 ?_
  rcases Nat.find_spec hex1 with hT | hph
  · exact Or.inl hT
  · exact Or.inr (fun h0 ↦ by rcases hph with h | h <;> rw [h0] at h <;> cases h)

theorem phaseAt_eq_explore0_of_lt_explore0ExitTime {N : ℕ} {ρ lam : ℝ} {T s : ℕ}
    {ω : SourceChannelSpace N} (hs : s < explore0ExitTime N ρ lam T ω) :
    phaseAt N ρ lam T s ω = .explore0 := by
  classical
  rw [explore0ExitTime] at hs
  by_contra hne
  have hle := Nat.find_min' (⟨T, Or.inl rfl⟩ :
    ∃ t : ℕ, t = T ∨ phaseAt N ρ lam T t ω ≠ .explore0) (Or.inr hne)
  exact absurd hs (not_lt_of_ge hle)

theorem phaseAt_ne_exploit_infinite_of_lt_explore1ExitTime {N : ℕ} {ρ lam : ℝ} {T s : ℕ}
    {ω : SourceChannelSpace N} (hs : s < explore1ExitTime N ρ lam T ω) :
    phaseAt N ρ lam T s ω = .explore0 ∨ phaseAt N ρ lam T s ω = .explore1 := by
  classical
  rw [explore1ExitTime] at hs
  have hnot : ¬ (s = T ∨
      (phaseAt N ρ lam T s ω = .exploit ∨ phaseAt N ρ lam T s ω = .infinite)) :=
    Nat.find_min (⟨T, Or.inl rfl⟩ :
      ∃ t : ℕ, t = T ∨ (phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite)) hs
  cases h : phaseAt N ρ lam T s ω <;> simp_all

theorem explore0ExitTime_le_of_phaseAt_ne {N : ℕ} {ρ lam : ℝ} {T t : ℕ}
    {ω : SourceChannelSpace N} (ht : phaseAt N ρ lam T t ω ≠ .explore0) :
    explore0ExitTime N ρ lam T ω ≤ t := by
  classical
  rw [explore0ExitTime]
  exact Nat.find_min' (⟨T, Or.inl rfl⟩ :
    ∃ s : ℕ, s = T ∨ phaseAt N ρ lam T s ω ≠ .explore0) (Or.inr ht)

theorem explore1ExitTime_le_of_phaseAt_mem {N : ℕ} {ρ lam : ℝ} {T t : ℕ}
    {ω : SourceChannelSpace N}
    (ht : phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite) :
    explore1ExitTime N ρ lam T ω ≤ t := by
  classical
  rw [explore1ExitTime]
  exact Nat.find_min' (⟨T, Or.inl rfl⟩ :
    ∃ s : ℕ, s = T ∨ (phaseAt N ρ lam T s ω = .exploit ∨ phaseAt N ρ lam T s ω = .infinite))
    (Or.inr ht)

theorem phaseAt_explore0ExitTime_ne_explore0_of_lt {N : ℕ} {ρ lam : ℝ} {T : ℕ}
    {ω : SourceChannelSpace N} (hlt : explore0ExitTime N ρ lam T ω < T) :
    phaseAt N ρ lam T (explore0ExitTime N ρ lam T ω) ω ≠ .explore0 := by
  classical
  rw [explore0ExitTime] at hlt ⊢
  rcases Nat.find_spec (⟨T, Or.inl rfl⟩ :
    ∃ t : ℕ, t = T ∨ phaseAt N ρ lam T t ω ≠ .explore0) with hT | hne
  · exact absurd hT hlt.ne
  · exact hne

theorem phaseAt_explore1ExitTime_mem_of_lt {N : ℕ} {ρ lam : ℝ} {T : ℕ}
    {ω : SourceChannelSpace N} (hlt : explore1ExitTime N ρ lam T ω < T) :
    phaseAt N ρ lam T (explore1ExitTime N ρ lam T ω) ω = .exploit ∨
      phaseAt N ρ lam T (explore1ExitTime N ρ lam T ω) ω = .infinite := by
  classical
  rw [explore1ExitTime] at hlt ⊢
  rcases Nat.find_spec (⟨T, Or.inl rfl⟩ :
    ∃ t : ℕ, t = T ∨ (phaseAt N ρ lam T t ω = .exploit ∨ phaseAt N ρ lam T t ω = .infinite))
    with hT | hmem
  · exact absurd hT hlt.ne
  · exact hmem

theorem isStoppingTime_explore0ExitTime (N : ℕ) (ρ lam : ℝ) (T : ℕ) :
    IsStoppingTime (sourceChannelFiltration N)
      (fun ω ↦ (explore0ExitTime N ρ lam T ω : WithTop ℕ)) := by
  classical
  intro t
  change MeasurableSet[sourceChannelFiltration N t]
    {ω : SourceChannelSpace N | (explore0ExitTime N ρ lam T ω : WithTop ℕ) ≤ (t : WithTop ℕ)}
  by_cases ht : T ≤ t
  · have huniv : {ω : SourceChannelSpace N |
        (explore0ExitTime N ρ lam T ω : WithTop ℕ) ≤ (t : WithTop ℕ)} = Set.univ :=
      Set.ext fun ω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact WithTop.coe_le_coe.mpr ((explore0ExitTime_le N ρ lam T ω).trans ht)
    rw [huniv]; exact MeasurableSet.univ
  · have ht_lt : t < T := Nat.lt_of_not_ge ht
    have hset : {ω : SourceChannelSpace N |
        (explore0ExitTime N ρ lam T ω : WithTop ℕ) ≤ (t : WithTop ℕ)} =
        ⋃ s ∈ Finset.range (t + 1),
          {ω | phaseAt N ρ lam T s ω ≠ .explore0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro h
        have h' : explore0ExitTime N ρ lam T ω ≤ t := WithTop.coe_le_coe.mp h
        have hlt_T : explore0ExitTime N ρ lam T ω < T := h'.trans_lt ht_lt
        exact ⟨explore0ExitTime N ρ lam T ω, Nat.lt_succ_of_le h',
          phaseAt_explore0ExitTime_ne_explore0_of_lt hlt_T⟩
      · rintro ⟨s, hs, hne⟩
        exact WithTop.coe_le_coe.mpr
          ((explore0ExitTime_le_of_phaseAt_ne hne).trans (Nat.lt_succ_iff.mp hs))
    rw [hset]
    refine Finset.measurableSet_biUnion (Finset.range (t + 1)) fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    have hm : Measurable[sourceChannelFiltration N s]
        (fun ω ↦ decide (foldHistPhase N (repairedPhaseStep N ρ lam T)
          (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
            (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1)) ≠
            .explore0)) :=
      measurable_comp_obsFeedbackHistory_filtration (repairedLearningPolicy N ρ lam T) s
        (fun hist ↦ decide (foldHistPhase N (repairedPhaseStep N ρ lam T) hist ≠ .explore0))
    have hpre : {ω : SourceChannelSpace N | phaseAt N ρ lam T s ω ≠ .explore0} =
        (fun ω ↦ decide (foldHistPhase N (repairedPhaseStep N ρ lam T)
          (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
            (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1)) ≠ .explore0)) ⁻¹'
          {true} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, phaseAt_def]
      exact (decide_eq_true_iff (p := foldHistPhase N (repairedPhaseStep N ρ lam T)
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
          (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1)) ≠
        .explore0)).symm
    rw [hpre]
    exact ((sourceChannelFiltration N).mono hst) _ (hm (measurableSet_singleton true))

theorem isStoppingTime_explore1ExitTime (N : ℕ) (ρ lam : ℝ) (T : ℕ) :
    IsStoppingTime (sourceChannelFiltration N)
      (fun ω ↦ (explore1ExitTime N ρ lam T ω : WithTop ℕ)) := by
  classical
  intro t
  change MeasurableSet[sourceChannelFiltration N t]
    {ω : SourceChannelSpace N | (explore1ExitTime N ρ lam T ω : WithTop ℕ) ≤ (t : WithTop ℕ)}
  by_cases ht : T ≤ t
  · have huniv : {ω : SourceChannelSpace N |
        (explore1ExitTime N ρ lam T ω : WithTop ℕ) ≤ (t : WithTop ℕ)} = Set.univ :=
      Set.ext fun ω ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact WithTop.coe_le_coe.mpr ((explore1ExitTime_le N ρ lam T ω).trans ht)
    rw [huniv]; exact MeasurableSet.univ
  · have ht_lt : t < T := Nat.lt_of_not_ge ht
    have hset : {ω : SourceChannelSpace N |
        (explore1ExitTime N ρ lam T ω : WithTop ℕ) ≤ (t : WithTop ℕ)} =
        ⋃ s ∈ Finset.range (t + 1),
          {ω | phaseAt N ρ lam T s ω = .exploit ∨ phaseAt N ρ lam T s ω = .infinite} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro h
        have h' : explore1ExitTime N ρ lam T ω ≤ t := WithTop.coe_le_coe.mp h
        have hlt_T : explore1ExitTime N ρ lam T ω < T := h'.trans_lt ht_lt
        exact ⟨explore1ExitTime N ρ lam T ω, Nat.lt_succ_of_le h',
          phaseAt_explore1ExitTime_mem_of_lt hlt_T⟩
      · rintro ⟨s, hs, hmem⟩
        exact WithTop.coe_le_coe.mpr
          ((explore1ExitTime_le_of_phaseAt_mem hmem).trans (Nat.lt_succ_iff.mp hs))
    rw [hset]
    refine Finset.measurableSet_biUnion (Finset.range (t + 1)) fun s hs ↦ ?_
    have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    let pred : (Fin (s + 1) → Option (Fin N × Bool)) → Bool := fun hist ↦
      decide (foldHistPhase N (repairedPhaseStep N ρ lam T) hist = .exploit ∨
        foldHistPhase N (repairedPhaseStep N ρ lam T) hist = .infinite)
    have hm : Measurable[sourceChannelFiltration N s]
        (fun ω ↦ pred (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
          (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1))) :=
      measurable_comp_obsFeedbackHistory_filtration (repairedLearningPolicy N ρ lam T) s pred
    have hpre : {ω : SourceChannelSpace N |
          phaseAt N ρ lam T s ω = .exploit ∨ phaseAt N ρ lam T s ω = .infinite} =
        (fun ω ↦ pred (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
          (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (s + 1))) ⁻¹' {true} := by
      ext ω; simp [pred, phaseAt_def]
    rw [hpre]
    exact ((sourceChannelFiltration N).mono hst) _ (hm (measurableSet_singleton true))

/-- Event `A(T_0)` (`age_belief.tex:1079`): at `T_0`, Algorithm 2 enters the finite-threshold
branch (`explore1` or `exploit`). -/
def eventA (N : ℕ) (ρ lam : ℝ) (T : ℕ) : Set (SourceChannelSpace N) :=
  {ω | phaseAt N ρ lam T (explore0ExitTime N ρ lam T ω) ω = .explore1 ∨
    phaseAt N ρ lam T (explore0ExitTime N ρ lam T ω) ω = .exploit}

/-- Event `B(T_0)` (`age_belief.tex:1079`): at `T_0`, Algorithm 2 enters the `.infinite` branch. -/
def eventB (N : ℕ) (ρ lam : ℝ) (T : ℕ) : Set (SourceChannelSpace N) :=
  {ω | phaseAt N ρ lam T (explore0ExitTime N ρ lam T ω) ω = .infinite}

theorem eventA_disjoint_eventB (N : ℕ) (ρ lam : ℝ) (T : ℕ) :
    Disjoint (eventA N ρ lam T) (eventB N ρ lam T) :=
  Set.disjoint_left.mpr fun _ hA hB ↦ by
    rcases hA with h | h <;> simp_all [eventB]

theorem repairedLearningPolicy_act_eq_true_of_phaseAt_explore {N : ℕ} {ρ lam : ℝ} {T s : ℕ}
    {ω : SourceChannelSpace N}
    (hph : phaseAt N ρ lam T s ω = .explore0 ∨ phaseAt N ρ lam T s ω = .explore1) :
    (repairedLearningPolicy N ρ lam T).act (s + 1)
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (s + 1)) = true := by
  rw [repairedLearningPolicy_act_succ, ← phaseAt_def]
  rcases hph with h | h <;>
    simp [h, learningCurrentThreshold_def]

theorem feedbackReceptionCount_eq_renewalCount_true_of_le_explore1 {N : ℕ} {ρ lam : ℝ} {T t : ℕ}
    {ω : SourceChannelSpace N} (ht : t ≤ explore1ExitTime N ρ lam T ω) :
    feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t =
      renewalCount (fun _ ↦ true) (fun s ↦ channelGood N (s + 1) ω) t := by
  rw [feedbackReceptionCount_def, renewalCount_def]
  refine (Finset.sum_bij (fun s _ ↦ s - 1) ?_ ?_ ?_ ?_)
  · intro s hs
    have h1 := (Finset.mem_Icc.mp hs).1; have h2 := (Finset.mem_Icc.mp hs).2
    exact Finset.mem_range.mpr (by omega)
  · intro a ha b hb hab
    have := (Finset.mem_Icc.mp ha).1; have := (Finset.mem_Icc.mp hb).1; omega
  · intro u hu
    have hut := Finset.mem_range.mp hu
    exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro s hs
    have h1 := (Finset.mem_Icc.mp hs).1; have h2 := (Finset.mem_Icc.mp hs).2
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hact := repairedLearningPolicy_act_eq_true_of_phaseAt_explore
      (phaseAt_ne_exploit_infinite_of_lt_explore1ExitTime
        (by omega : u < explore1ExitTime N ρ lam T ω))
    have hsub : (u + 1 - 1) = u := by omega
    rw [hsub, obsFeedbackOutcome_succ]
    have hopt : (let hist := obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 1)
        let prevRec := histLastReception u hist
        if ((repairedLearningPolicy N ρ lam T).act (u + 1) hist && ω.2 (u + 1)) = true then
          some (ω.1 (u + 1),
            if prevRec = 0 then false else decide (ω.1 (prevRec + 1) ≠ ω.1 prevRec))
        else none).isSome = ω.2 (u + 1) := by
      dsimp only; rw [hact, Bool.true_and]; cases ω.2 (u + 1) <;> rfl
    rw [hopt, Bool.true_and, channelGood_apply]

/-- Exact trajectory agreement between `repairedLearningPolicy` and `repairedExploreContinuation`
up to and including the slot `t` at which `.infinite` is first entered. -/
theorem obsFeedbackHistory_repairedLearningPolicy_eq_continuation_of_prev {N : ℕ} (ρ lam : ℝ)
    (T : ℕ) (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ)
    (hprev_ne : ∀ s < t, foldHistPhase N (repairedPhaseStep N ρ lam T)
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (s + 1)) ≠ .infinite)
    (hT_bound : ∀ s < t, histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (s + 1)) < T) :
    obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (t + 1) =
      obsFeedbackHistory (repairedExploreContinuation N ρ lam T) X c (t + 1) := by
  let φ := repairedLearningPolicy N ρ lam T
  let ψ := repairedExploreContinuation N ρ lam T
  cases t with
  | zero =>
    funext i; obtain rfl : i = 0 := Fin.ext (by omega); simp
  | succ u =>
    have hhist : obsFeedbackHistory φ X c (u + 1) = obsFeedbackHistory ψ X c (u + 1) :=
      obsFeedbackHistory_repairedLearningPolicy_eq_continuation ρ lam T X c u
        (fun s hs ↦ hprev_ne s (by omega)) (fun s hs ↦ hT_bound s (by omega))
    have hact : φ.act (u + 1) (obsFeedbackHistory φ X c (u + 1)) =
        ψ.act (u + 1) (obsFeedbackHistory ψ X c (u + 1)) := by
      rw [← hhist]
      dsimp [φ, ψ]
      rw [repairedLearningPolicy_act_succ, repairedExploreContinuation_act_succ]
      dsimp only
      rw [ite_eq_right (not_le_of_gt (hT_bound u (Nat.lt_succ_self u)))]
      cases hf : foldHistPhase N (repairedPhaseStep N ρ lam T)
          (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (u + 1))
      · rfl
      · rfl
      · rfl
      · exact absurd hf (hprev_ne u (Nat.lt_succ_self u))
    have hout : obsFeedbackOutcome φ X c (u + 1) = obsFeedbackOutcome ψ X c (u + 1) := by
      rw [obsFeedbackOutcome_succ, obsFeedbackOutcome_succ]
      dsimp only
      rw [hact, hhist]
    funext i
    simp only [obsFeedbackHistory_apply]
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp i.2) with hilt | hieq
    · simpa only [obsFeedbackHistory_apply] using congrFun hhist ⟨i.1, hilt⟩
    · rw [hieq]; exact hout

private lemma exp_neg_mul_log {T k : ℕ} (hT : 0 < T) :
    Real.exp (-(k : ℝ) * Real.log T) = 1 / (T : ℝ) ^ k := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1 : -(k : ℝ) * Real.log T = -((k : ℕ) * Real.log T) := by ring
  rw [h1, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hT_pos, one_div]

/-- Strengthened union bound for `3 ≤ N`: `P(G(T)ᶜ) ≤ 2 / T^7`, ensuring
`(T + 1) * (T + lam) * P(G(T)ᶜ) = O(1)` even without pointwise bounds on `A(t)` over `G(T)ᶜ`.
-/
theorem learning_goodEstimatorEvent_compl_le_pow_seven {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {lam : ℝ}
    (hlam : 0 < lam) {T : ℕ} (hT : 2 ≤ T) :
    let ψ := repairedExploreContinuation N ρ lam T
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le).real
        (goodEstimatorEvent N (stoppedSampleSeq ψ) r T)ᶜ ≤
      2 / (T : ℝ) ^ 7 := by
  intro ψ
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le
  have hfin : ∀ k : ℕ, ∀ᵐ ω ∂μ, stoppedReceptionTime ψ (k + 1) ω ≠ ⊤ :=
    ae_ne_top_stoppedReceptionTime_repairedExploreContinuation hN μ₀ hp hr hpr hρ₀ hρ₁ hlam T
  have hN2 : 2 ≤ N := by omega
  have hlog_pos : 0 < Real.log T := Real.log_pos (Nat.one_lt_cast.mpr hT)
  have h_compl : (goodEstimatorEvent N (stoppedSampleSeq ψ) r T)ᶜ =
      ⋃ m ∈ Finset.Icc 1 T,
        {ω | Real.sqrt (Real.log T) / Real.sqrt m < |rHat N (stoppedSampleSeq ψ) m ω - r|} := by
    rw [goodEstimatorEvent_def, Set.compl_iInter₂]
    refine Set.iUnion₂_congr fun m _ ↦ Set.ext fun ω ↦ ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, Real.sqrt_div hlog_pos.le (m : ℝ)]
  rw [h_compl]
  refine (measureReal_biUnion_finset_le (μ := μ) (Finset.Icc 1 T) _).trans ?_
  have h_term : ∀ m ∈ Finset.Icc 1 T,
      μ.real {ω | Real.sqrt (Real.log T) / Real.sqrt m <
        |rHat N (stoppedSampleSeq ψ) m ω - r|} ≤ 2 / (T : ℝ) ^ 8 := fun m hm ↦ by
    refine (learning_estimator_hoeffding hN2 μ₀ hp hr hpr hρ₀.le hρ₁.le ψ hfin
      (Finset.mem_Icc.mp hm).1 (Real.sqrt_pos.mpr hlog_pos)).trans ?_
    rw [Real.sq_sqrt hlog_pos.le]
    have hN1_sq : (4 : ℝ) ≤ (N - 1 : ℝ) ^ 2 := by
      have : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN; nlinarith
    calc 2 * Real.exp (-2 * (N - 1 : ℝ) ^ 2 * Real.log T)
        ≤ 2 * Real.exp (-(8 : ℕ) * Real.log T) := by push_cast; gcongr; nlinarith
      _ = 2 / (T : ℝ) ^ 8 := by rw [exp_neg_mul_log (by omega : 0 < T)]; ring
  calc ∑ m ∈ Finset.Icc 1 T,
        μ.real {ω | Real.sqrt (Real.log T) / Real.sqrt m <
          |rHat N (stoppedSampleSeq ψ) m ω - r|}
      ≤ ∑ _m ∈ Finset.Icc 1 T, (2 / (T : ℝ) ^ 8) := Finset.sum_le_sum h_term
    _ = (T : ℝ) * (2 / (T : ℝ) ^ 8) := by
        have hcard : (Finset.Icc 1 T).card = T := by rw [Nat.card_Icc]; omega
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ = 2 / (T : ℝ) ^ 7 := by
        have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp

theorem histSampleCount_lt_of_le {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) {s T : ℕ} (hT : 1 ≤ T) (hs : s ≤ T) :
    histSampleCount (obsFeedbackHistory φ X c (s + 1)) < T := by
  rw [histSampleCount_obsFeedbackHistory]
  have := feedbackReceptionCount_le_self φ X c s
  omega

/-- On `goodEstimatorEvent`, if `phaseAt` has not entered `.infinite` prior to `t ≤ T` and
`m = histSampleCount ≥ 1`, then `|histEstimator - rStar| ≤ √(log T / m)`. -/
theorem abs_histEstimator_sub_le_on_good {N : ℕ} {ρ lam rStar : ℝ} {T t : ℕ} (hT : 1 ≤ T)
    (ht : t ≤ T) {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)
    (hprev : ∀ s < t, phaseAt N ρ lam T s ω ≠ .infinite)
    (hm : 1 ≤ histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1))) :
    |histEstimator N
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) - rStar| ≤
      Real.sqrt (Real.log T / (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) : ℝ)) := by
  let φ := repairedLearningPolicy N ρ lam T
  let ψ := repairedExploreContinuation N ρ lam T
  have hhist : obsFeedbackHistory φ ω.1 ω.2 (t + 1) = obsFeedbackHistory ψ ω.1 ω.2 (t + 1) :=
    obsFeedbackHistory_repairedLearningPolicy_eq_continuation_of_prev ρ lam T ω.1 ω.2 t
      (fun s hs ↦ by simpa only [phaseAt_def] using hprev s hs)
      (fun s hs ↦ histSampleCount_lt_of_le φ ω.1 ω.2 hT (hs.le.trans ht))
  have hm_lt : histSampleCount (obsFeedbackHistory φ ω.1 ω.2 (t + 1)) < T :=
    histSampleCount_lt_of_le φ ω.1 ω.2 hT ht
  change |histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (t + 1)) - rStar| ≤
    Real.sqrt (Real.log T / (histSampleCount (obsFeedbackHistory φ ω.1 ω.2 (t + 1)) : ℝ))
  rw [hhist] at hm ⊢
  rw [histEstimator_eq_rHat ψ ω.1 ω.2 t, ← histSampleCount_obsFeedbackHistory ψ ω.1 ω.2 t]
  have hm_lt' : histSampleCount (obsFeedbackHistory ψ ω.1 ω.2 (t + 1)) < T := by
    rw [← hhist]; exact hm_lt
  exact (mem_goodEstimatorEvent_iff N (stoppedSampleSeq ψ) rStar T ω).mp hG
    (histSampleCount (obsFeedbackHistory ψ ω.1 ω.2 (t + 1)))
    (Finset.mem_Icc.mpr ⟨hm, by omega⟩)

/-- When `rStar < rLimit N ρ lam` and `ω ∈ G(T)`, `repairedLearningPolicy` never enters
`.infinite` during `[0, T]`. -/
theorem phaseAt_ne_infinite_on_good_of_lt {N : ℕ} {ρ lam rStar : ℝ} {T : ℕ} (hT : 1 ≤ T)
    (hrl : rStar < rLimit N ρ lam) {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T) :
    ∀ t ≤ T, phaseAt N ρ lam T t ω ≠ .infinite := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [phaseAt_zero]; decide
    | succ u =>
      have hu_ne : phaseAt N ρ lam T u ω ≠ .infinite := ih u (Nat.lt_succ_self u) (by omega)
      rw [phaseAt_succ]
      split_ifs with hrec
      · rw [repairedPhaseStep_def]
        split_ifs with hm
        · exact hu_ne
        · have hm1 : 1 ≤ histSampleCount
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) :=
            Nat.one_le_iff_ne_zero.mpr hm
          have herr := abs_histEstimator_sub_le_on_good hT ht hG
            (fun s hs ↦ ih s hs (by omega)) hm1
          change |histEstimator N
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) - rStar| ≤
            Real.sqrt (Real.log T / (histSampleCount
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) at herr
          have herr_lb : rStar - Real.sqrt (Real.log T / (histSampleCount
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) ≤
              histEstimator N
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) := by
            linarith [(abs_sub_le_iff.mp herr).2]
          have herr_ub : histEstimator N
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) ≤
              rStar + Real.sqrt (Real.log T / (histSampleCount
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) := by
            linarith [(abs_sub_le_iff.mp herr).1]
          have hrad_nn : 0 ≤ Real.sqrt (Real.log T / (histSampleCount
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) :=
            Real.sqrt_nonneg _
          have hnot : ¬ (rLimit N ρ lam ≤ histEstimator N
              (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) -
              Real.sqrt (Real.log T / (histSampleCount
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ))) :=
            by linarith
          cases hpu : phaseAt N ρ lam T u ω
          · dsimp only
            by_cases h1 : histEstimator N
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) +
                Real.sqrt (Real.log T / (histSampleCount
                  (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) <
                rLimit N ρ lam
            · rw [ite_eq_left h1]; split_ifs <;> decide
            · rw [ite_eq_right h1, ite_eq_right hnot]; decide
          · dsimp only; split_ifs <;> decide
          · intro hc; cases hc
          · exact absurd hpu hu_ne
      · exact hu_ne

/-- When `rLimit N ρ lam < rStar` and `ω ∈ G(T)`, `repairedLearningPolicy` never enters
`.explore1` or `.exploit` during `[0, T]`. -/
theorem phaseAt_mem_explore0_or_infinite_on_good_of_gt {N : ℕ} {ρ lam rStar : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hrl : rLimit N ρ lam < rStar) {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T) :
    ∀ t ≤ T, phaseAt N ρ lam T t ω = .explore0 ∨ phaseAt N ρ lam T t ω = .infinite := by
  intro t ht
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rw [phaseAt_zero]; exact Or.inl rfl
    | succ u =>
      have hu_mem := ih u (Nat.lt_succ_self u) (by omega)
      rw [phaseAt_succ]
      split_ifs with hrec
      · rcases hu_mem with hu0 | hu_inf
        · rw [hu0, repairedPhaseStep_def]
          split_ifs with hm
          · exact Or.inl rfl
          · have hprev : ∀ s < u + 1, phaseAt N ρ lam T s ω ≠ .infinite := fun s hs ↦ by
              rcases ih s hs (by omega) with h0 | hinf
              · rw [h0]; decide
              · exact absurd (phaseAt_eq_infinite_of_le N ρ lam T ω (Nat.lt_succ_iff.mp hs) hinf)
                  (by rw [hu0]; decide)
            have hm1 : 1 ≤ histSampleCount
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) :=
              Nat.one_le_iff_ne_zero.mpr hm
            have herr := abs_histEstimator_sub_le_on_good hT ht hG hprev hm1
            change |histEstimator N
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) - rStar| ≤
              Real.sqrt (Real.log T / (histSampleCount
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ))
              at herr
            have herr_lb : rStar - Real.sqrt (Real.log T / (histSampleCount
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) ≤
                histEstimator N
                  (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) := by
              linarith [(abs_sub_le_iff.mp herr).2]
            have hrad_nn : 0 ≤ Real.sqrt (Real.log T / (histSampleCount
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) :=
              Real.sqrt_nonneg _
            have hnot : ¬ (histEstimator N
                (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) +
                Real.sqrt (Real.log T / (histSampleCount
                  (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) : ℝ)) <
                rLimit N ρ lam) := by linarith
            dsimp only
            rw [ite_eq_right hnot]
            split_ifs
            · exact Or.inr rfl
            · exact Or.inl rfl
        · rw [hu_inf, repairedPhaseStep_infinite]; exact Or.inr rfl
      · exact hu_mem

end ExplorationStoppingTimes

/-! ### Section 2: Repaired Proposition 4, Propositions 5–6, and Compact Confinement -/

section ExplorationExitBounds

/-- **Repaired Proposition 4 (`prop:probability_N_t_threshold_0`)**: Binomial lower-tail renewal
bound for exploration slots (`m = 0`), replacing Erratum 4's geometric Hoeffding bound. -/
theorem repaired_prop4_explore_renewal_tail {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {T K t : ℕ} (hT : 2 ≤ T)
    (ht : (K : ℝ) * (2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ t) :
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le).real
        {ω | renewalCount (fun _ ↦ true) (fun s ↦ channelGood N (s + 1) ω) t < K} ≤
      2 / (T : ℝ) ^ 2 := by
  refine bounded_threshold_renewal_tail (sourceChannelFiltration N)
    (fun s ↦ measurable_channelGood_filtration le_rfl)
    (fun s ↦ indep_channelGood_succ_sourceChannelFiltration μ₀ hp hr hpr hρ₀.le hρ₁.le s)
    hρ₀ hρ₁.le (fun s ↦ hasLaw_channelGood_jointMeasure μ₀ hp hr hpr hρ₀.le hρ₁.le (s + 1))
    (fun _ ↦ measurable_const) 0 K
    (fun _ _ _ ha ↦ Bool.noConfusion ha) hT ?_
  simpa using ht

/-- Deterministic exploration exit criterion (**Lemma 18**, Appendix H): on `G(T)`, once
`feedbackReceptionCount L ≥ K` with `K - 1 > 4 log T / (r^* - r_l)^2` (and `2 ≤ K`),
`explore0ExitTime ≤ L`. -/
theorem explore0ExitTime_le_of_good_of_count {N : ℕ} {ρ lam rStar : ℝ} {T L K : ℕ}
    (hT : 1 ≤ T) (hL : L ≤ T) (hne : rStar ≠ rLimit N ρ lam) (hK2 : 2 ≤ K)
    (hK_log : 4 * Real.log T / (rStar - rLimit N ρ lam) ^ 2 < ((K - 1 : ℕ) : ℝ))
    {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)
    (hcnt : K ≤ feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L) :
    explore0ExitTime N ρ lam T ω ≤ L := by
  by_contra! hgt
  have hph_L : phaseAt N ρ lam T L ω = .explore0 :=
    phaseAt_eq_explore0_of_lt_explore0ExitTime hgt
  have hprev : ∀ s < L, phaseAt N ρ lam T s ω ≠ .infinite := fun s hs ↦ by
    have h0 := phaseAt_eq_explore0_of_lt_explore0ExitTime (hs.trans hgt)
    rw [h0]; decide
  have hm1 : 1 ≤ histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    rw [histSampleCount_obsFeedbackHistory]; omega
  have hm_real : 4 * Real.log T / (rStar - rLimit N ρ lam) ^ 2 <
      (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ) := by
    rw [histSampleCount_obsFeedbackHistory]
    have hK_le : ((K - 1 : ℕ) : ℝ) ≤
        ((feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K - 1 ≤
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L - 1)
    exact hK_log.trans_le hK_le
  have hrad_lt : 2 * Real.sqrt (Real.log T / (histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
      |rStar - rLimit N ρ lam| := by
    have hm_pos : (0 : ℝ) < histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) :=
      Nat.cast_pos.mpr hm1
    have hgap_pos : 0 < |rStar - rLimit N ρ lam| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT)
    have hsq : (2 * Real.sqrt (Real.log T / (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ))) ^ 2 <
        |rStar - rLimit N ρ lam| ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hm_pos.le), sq_abs,
        mul_div_assoc', div_lt_iff₀ hm_pos]
      rw [← sq_abs (rStar - rLimit N ρ lam)] at hm_real
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hgap_pos)).mp hm_real
      rw [sq_abs] at hmul
      nlinarith
    exact (abs_lt_of_sq_lt_sq' hsq hgap_pos.le).2
  have hex_rec : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ L ∧
      (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t₀).isSome = true ∧
      feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t₀ =
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L := by
    let P : ℕ → Prop := fun u ↦
      feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 u =
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L
    have hex : ∃ u : ℕ, P u := ⟨L, rfl⟩
    let t₀ := Nat.find hex
    have ht₀_le : t₀ ≤ L := Nat.find_min' hex rfl
    have ht₀_spec : P t₀ := Nat.find_spec hex
    have ht₀_ge1 : 1 ≤ t₀ := by
      by_contra h0; have : t₀ = 0 := by omega
      dsimp [P] at ht₀_spec; rw [this, feedbackReceptionCount_zero] at ht₀_spec; omega
    obtain ⟨t₀', ht₀'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
    have hsome :
        (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t₀).isSome = true := by
      dsimp [P] at ht₀_spec
      rw [ht₀', Nat.succ_eq_add_one, feedbackReceptionCount_succ] at ht₀_spec
      have hlt := lt_of_le_of_ne (feedbackReceptionCount_mono _ _ _ (by omega : t₀' ≤ L))
        (Nat.find_min hex (by omega : t₀' < t₀))
      by_contra hf
      have hb : (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t₀' + 1)).isSome =
          false := Bool.eq_false_iff.mpr (by simpa [ht₀'] using hf)
      rw [hb] at ht₀_spec; simp at ht₀_spec; omega
    exact ⟨t₀, ht₀_ge1, ht₀_le, hsome, ht₀_spec⟩
  obtain ⟨t₀, ht₀_ge1, ht₀_le, hsome, hcnt_eq⟩ := hex_rec
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
  have herr := abs_histEstimator_sub_le_on_good hT hL hG hprev hm1
  have hm_eq :
      histSampleCount (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) =
      histSampleCount (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    rw [histSampleCount_obsFeedbackHistory, histSampleCount_obsFeedbackHistory, hcnt_eq]
  have hest_eq :
      histEstimator N (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) =
      histEstimator N (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    rw [histEstimator_eq_rHat, histEstimator_eq_rHat, hcnt_eq]
  have hph_u : phaseAt N ρ lam T u ω = .explore0 :=
    phaseAt_eq_explore0_of_lt_explore0ExitTime (by omega : u < explore0ExitTime N ρ lam T ω)
  have hph_u1_ne : phaseAt N ρ lam T (u + 1) ω ≠ .explore0 := by
    rw [phaseAt_succ, ite_eq_left hsome, hph_u, repairedPhaseStep_def]
    rw [ite_eq_right (by rw [hm_eq]; omega : histSampleCount _ ≠ 0), hm_eq, hest_eq]
    dsimp only
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hcond : histEstimator N
          (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) +
          Real.sqrt (Real.log T / (histSampleCount
            (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
          rLimit N ρ lam := by
        have := (abs_sub_le_iff.mp herr).1
        have := abs_of_neg (sub_neg.mpr hlt)
        linarith
      rw [ite_eq_left hcond]; split_ifs <;> decide
    · have hcond1 : ¬ (histEstimator N
          (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) +
          Real.sqrt (Real.log T / (histSampleCount
            (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
          rLimit N ρ lam) := by
        have := (abs_sub_le_iff.mp herr).2
        have := abs_of_pos (sub_pos.mpr hgt)
        linarith
      have hcond2 : rLimit N ρ lam ≤ histEstimator N
          (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) -
          Real.sqrt (Real.log T / (histSampleCount
            (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) := by
        have := (abs_sub_le_iff.mp herr).2
        have := abs_of_pos (sub_pos.mpr hgt)
        linarith
      rw [ite_eq_right hcond1, ite_eq_left hcond2]; decide
  exact hph_u1_ne (phaseAt_eq_explore0_of_lt_explore0ExitTime (by omega))

/-- **Proposition 5 (`prop:T_0_less_than_L_0`)**: There exists `C₀ ≥ 0` (independent of `T`) such
that with `L₀ = Nat.ceil (C₀ * Real.log T)`, `P(G(T) ∩ {L₀ < T₀}) ≤ 2 / T^2` for all `T ≥ 2`. -/
theorem prop5_explore0ExitTime_tail {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hne : rStar ≠ rLimit N ρ lam) :
    let _ : NeZero N := ⟨by omega⟩
    ∃ C₀ ≥ 0, ∀ T : ℕ, 2 ≤ T →
      let L₀ := Nat.ceil (C₀ * Real.log T)
      L₀ ≤ T →
      (jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le).real
          {ω ∈ goodEstimatorEvent N
              (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T |
            L₀ < explore0ExitTime N ρ lam T ω} ≤
        2 / (T : ℝ) ^ 2 := by
  have hNe : NeZero N := ⟨by omega⟩
  intro _
  let α : ℝ := 4 / (rStar - rLimit N ρ lam) ^ 2
  have hα : 0 ≤ α := by positivity
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_renewal_log_threshold hρ₀ 0 hα (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨C₀, hC₀_nn, ?_⟩
  intro T hT L₀ hL₀_le
  let K : ℕ := Nat.ceil (α * Real.log T) + 2
  have hK2 : 2 ≤ K := Nat.le_add_left 2 _
  have hK_log : 4 * Real.log T / (rStar - rLimit N ρ lam) ^ 2 < ((K - 1 : ℕ) : ℝ) := by
    have h1 : α * Real.log T ≤ (Nat.ceil (α * Real.log T) : ℝ) := Nat.le_ceil _
    have h2 : ((K - 1 : ℕ) : ℝ) = (Nat.ceil (α * Real.log T) : ℝ) + 1 := by
      have : K - 1 = Nat.ceil (α * Real.log T) + 1 := by omega
      rw [this]; push_cast; ring
    have h3 : 4 * Real.log T / (rStar - rLimit N ρ lam) ^ 2 = α * Real.log T := by
      dsimp [α]; ring
    linarith only [h1, h2, h3]
  have hK_ub : (K : ℝ) ≤ α * Real.log T + 4 := by
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ T))
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hα hlog_nn)
    have hK_eq : (K : ℝ) = (Nat.ceil (α * Real.log T) : ℝ) + 2 := by dsimp [K]; push_cast; ring
    linarith
  have hL₀_ge : (K : ℝ) * (2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ (L₀ : ℝ) := by
    have h1 := hC₀ T hT K hK_ub
    rw [Nat.cast_zero, zero_add] at h1
    exact h1.trans (Nat.le_ceil _)
  have hsub : {ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T |
        L₀ < explore0ExitTime N ρ lam T ω} ⊆
      {ω | renewalCount (fun _ ↦ true) (fun s ↦ channelGood N (s + 1) ω) L₀ < K} := by
    intro ω ⟨hG, hgt⟩
    rw [Set.mem_ofPred_eq]
    have hle1 : L₀ ≤ explore1ExitTime N ρ lam T ω :=
      hgt.le.trans (explore0ExitTime_le_explore1ExitTime N ρ lam T ω)
    rw [← feedbackReceptionCount_eq_renewalCount_true_of_le_explore1 hle1]
    by_contra! hge
    exact absurd (explore0ExitTime_le_of_good_of_count (by omega) hL₀_le hne hK2 hK_log hG hge)
      (not_le_of_gt hgt)
  exact (measureReal_mono hsub).trans
    (repaired_prop4_explore_renewal_tail μ₀ hp hr.le hpr hρ₀ hρ₁ hT hL₀_ge)

/-- Deterministic second exploration exit criterion: when `rStar < rLimit N ρ lam` and `ω ∈ G(T)`,
once `feedbackReceptionCount L ≥ K` with `K - 1 > 16 log T / (min rStar (r_l - rStar))^2`
(`2 ≤ K`), `explore1ExitTime ≤ L` and `phaseAt T_1 = .exploit`. -/
theorem explore1ExitTime_le_of_good_of_count {N : ℕ} {ρ lam rStar : ℝ} {T L K : ℕ}
    (hT : 1 ≤ T) (hL : L ≤ T) (hr0 : 0 < rStar) (hrl : rStar < rLimit N ρ lam) (hK2 : 2 ≤ K)
    (hK_log : 16 * Real.log T / (min rStar (rLimit N ρ lam - rStar)) ^ 2 < ((K - 1 : ℕ) : ℝ))
    {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)
    (hcnt : K ≤ feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L) :
    explore1ExitTime N ρ lam T ω ≤ L := by
  by_contra! hgt
  have hprev : ∀ s < L, phaseAt N ρ lam T s ω ≠ .infinite := fun s hs ↦
    phaseAt_ne_infinite_on_good_of_lt hT hrl hG s (hs.le.trans hL)
  have hm1 : 1 ≤ histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    rw [histSampleCount_obsFeedbackHistory]; omega
  have hm_real : 16 * Real.log T / (min rStar (rLimit N ρ lam - rStar)) ^ 2 <
      (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ) := by
    rw [histSampleCount_obsFeedbackHistory]
    have hK_le : ((K - 1 : ℕ) : ℝ) ≤
        ((feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : K - 1 ≤
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L - 1)
    exact hK_log.trans_le hK_le
  have hgap_pos : 0 < min rStar (rLimit N ρ lam - rStar) := lt_min hr0 (sub_pos.mpr hrl)
  have hm_pos : (0 : ℝ) < histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) :=
    Nat.cast_pos.mpr hm1
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT)
  have hrad4 : 4 * Real.sqrt (Real.log T / (histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
      min rStar (rLimit N ρ lam - rStar) := by
    have hsq : (4 * Real.sqrt (Real.log T / (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ))) ^ 2 <
        (min rStar (rLimit N ρ lam - rStar)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hm_pos.le), mul_div_assoc', div_lt_iff₀ hm_pos]
      have hmul := (div_lt_iff₀ (sq_pos_of_pos hgap_pos)).mp hm_real
      nlinarith
    exact (abs_lt_of_sq_lt_sq' hsq hgap_pos.le).2
  have hex_rec : ∃ t₀ : ℕ, 1 ≤ t₀ ∧ t₀ ≤ L ∧
      (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t₀).isSome = true ∧
      feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t₀ =
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L := by
    let P : ℕ → Prop := fun u ↦
      feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 u =
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 L
    have hex : ∃ u : ℕ, P u := ⟨L, rfl⟩
    let t₀ := Nat.find hex
    have ht₀_le : t₀ ≤ L := Nat.find_min' hex rfl
    have ht₀_spec : P t₀ := Nat.find_spec hex
    have ht₀_ge1 : 1 ≤ t₀ := by
      by_contra h0; have : t₀ = 0 := by omega
      dsimp [P] at ht₀_spec; rw [this, feedbackReceptionCount_zero] at ht₀_spec; omega
    obtain ⟨t₀', ht₀'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
    have hsome :
        (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t₀).isSome = true := by
      dsimp [P] at ht₀_spec
      rw [ht₀', Nat.succ_eq_add_one, feedbackReceptionCount_succ] at ht₀_spec
      have hlt := lt_of_le_of_ne (feedbackReceptionCount_mono _ _ _ (by omega : t₀' ≤ L))
        (Nat.find_min hex (by omega : t₀' < t₀))
      by_contra hf
      have hb : (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t₀' + 1)).isSome =
          false := Bool.eq_false_iff.mpr (by simpa [ht₀'] using hf)
      rw [hb] at ht₀_spec; simp at ht₀_spec; omega
    exact ⟨t₀, ht₀_ge1, ht₀_le, hsome, ht₀_spec⟩
  obtain ⟨t₀, ht₀_ge1, ht₀_le, hsome, hcnt_eq⟩ := hex_rec
  obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t₀ ≠ 0)
  have herr := abs_histEstimator_sub_le_on_good hT hL hG hprev hm1
  have hm_eq :
      histSampleCount (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) =
      histSampleCount (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    rw [histSampleCount_obsFeedbackHistory, histSampleCount_obsFeedbackHistory, hcnt_eq]
  have hest_eq :
      histEstimator N (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 2)) =
      histEstimator N (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    rw [histEstimator_eq_rHat, histEstimator_eq_rHat, hcnt_eq]
  have h1 : 3 * Real.sqrt (Real.log T / (histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
      histEstimator N
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) := by
    have := (abs_sub_le_iff.mp herr).2
    have := min_le_left rStar (rLimit N ρ lam - rStar); linarith
  have h2 : histEstimator N
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) +
      3 * Real.sqrt (Real.log T / (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
      rLimit N ρ lam := by
    have := (abs_sub_le_iff.mp herr).1
    have := min_le_right rStar (rLimit N ρ lam - rStar); linarith
  have h3 : histEstimator N
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) +
      Real.sqrt (Real.log T / (histSampleCount
        (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ)) <
      rLimit N ρ lam := by
    have hnn := Real.sqrt_nonneg (Real.log T / (histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (L + 1)) : ℝ))
    linarith
  have hph_u := phaseAt_ne_exploit_infinite_of_lt_explore1ExitTime
    (by omega : u < explore1ExitTime N ρ lam T ω)
  have hph_u1 : phaseAt N ρ lam T (u + 1) ω = .exploit := by
    rw [phaseAt_succ, ite_eq_left hsome, repairedPhaseStep_def,
      ite_eq_right (by rw [hm_eq]; omega : histSampleCount _ ≠ 0), hm_eq, hest_eq]
    rcases hph_u with hu0 | hu1
    · rw [hu0]; dsimp only
      rw [ite_eq_left h3, ite_eq_left ⟨h1, h2⟩]
    · rw [hu1]; dsimp only
      rw [ite_eq_left ⟨h1, h2⟩]
  have hle := explore1ExitTime_le_of_phaseAt_mem (Or.inl hph_u1)
  omega

/-- **Proposition 6**: When `rStar < rLimit N ρ lam`, there exists `C₁ ≥ 0` (independent of `T`)
such that with `L₁ = Nat.ceil (C₁ * Real.log T)`, `P(G(T) ∩ {L₁ < T₁}) ≤ 2 / T^2`. -/
theorem prop6_explore1ExitTime_tail {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hrl : rStar < rLimit N ρ lam) :
    let _ : NeZero N := ⟨by omega⟩
    ∃ C₁ ≥ 0, ∀ T : ℕ, 2 ≤ T →
      let L₁ := Nat.ceil (C₁ * Real.log T)
      L₁ ≤ T →
      (jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le).real
          {ω ∈ goodEstimatorEvent N
              (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T |
            L₁ < explore1ExitTime N ρ lam T ω} ≤
        2 / (T : ℝ) ^ 2 := by
  have hNe : NeZero N := ⟨by omega⟩
  intro _
  let α : ℝ := 16 / (min rStar (rLimit N ρ lam - rStar)) ^ 2
  have hα : 0 ≤ α := by positivity
  obtain ⟨C₁, hC₁_nn, hC₁⟩ := exists_renewal_log_threshold hρ₀ 0 hα (by norm_num : (0 : ℝ) ≤ 4)
  refine ⟨C₁, hC₁_nn, ?_⟩
  intro T hT L₁ hL₁_le
  let K : ℕ := Nat.ceil (α * Real.log T) + 2
  have hK2 : 2 ≤ K := Nat.le_add_left 2 _
  have hK_log : 16 * Real.log T / (min rStar (rLimit N ρ lam - rStar)) ^ 2 < ((K - 1 : ℕ) : ℝ) := by
    have h1 : α * Real.log T ≤ (Nat.ceil (α * Real.log T) : ℝ) := Nat.le_ceil _
    have h2 : ((K - 1 : ℕ) : ℝ) = (Nat.ceil (α * Real.log T) : ℝ) + 1 := by
      have : K - 1 = Nat.ceil (α * Real.log T) + 1 := by omega
      rw [this]; push_cast; ring
    have h3 : 16 * Real.log T / (min rStar (rLimit N ρ lam - rStar)) ^ 2 = α * Real.log T := by
      dsimp [α]; ring
    linarith only [h1, h2, h3]
  have hK_ub : (K : ℝ) ≤ α * Real.log T + 4 := by
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ T))
    have hceil := Nat.ceil_lt_add_one (mul_nonneg hα hlog_nn)
    have hK_eq : (K : ℝ) = (Nat.ceil (α * Real.log T) : ℝ) + 2 := by dsimp [K]; push_cast; ring
    linarith
  have hL₁_ge : (K : ℝ) * (2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ (L₁ : ℝ) := by
    have h1 := hC₁ T hT K hK_ub
    rw [Nat.cast_zero, zero_add] at h1
    exact h1.trans (Nat.le_ceil _)
  have hsub : {ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T |
        L₁ < explore1ExitTime N ρ lam T ω} ⊆
      {ω | renewalCount (fun _ ↦ true) (fun s ↦ channelGood N (s + 1) ω) L₁ < K} := by
    intro ω ⟨hG, hgt⟩
    rw [Set.mem_ofPred_eq, ← feedbackReceptionCount_eq_renewalCount_true_of_le_explore1 hgt.le]
    by_contra! hge
    exact absurd (explore1ExitTime_le_of_good_of_count (by omega) hL₁_le hr hrl hK2 hK_log hG hge)
      (not_le_of_gt hgt)
  exact (measureReal_mono hsub).trans
    (repaired_prop4_explore_renewal_tail μ₀ hp hr.le hpr hρ₀ hρ₁ hT hL₁_ge)

/-- **Erratum 4 compact confinement**: When `rStar < rLimit N ρ lam` (`3 ≤ N`) and `ω ∈ G(T)`,
for every `t ≤ T` with `T₁ ω ≤ t` and `T₁ ω < T`:
1. `phaseAt N ρ lam T t ω = .exploit`;
2. `histEstimator` lies in the deterministic compact subinterval
   `[rStar / 2, min ((rStar + r_l) / 2) (1 / (N - 1))] ⊂ (0, r_l)`. -/
theorem compact_confinement_on_good {N : ℕ} (hN : 3 ≤ N) {ρ lam rStar : ℝ} {T : ℕ}
    (hT : 1 ≤ T) (hrl : rStar < rLimit N ρ lam) {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)
    (hT₁_lt : explore1ExitTime N ρ lam T ω < T) :
    ∀ t : ℕ, explore1ExitTime N ρ lam T ω ≤ t → t ≤ T →
      phaseAt N ρ lam T t ω = .exploit ∧
      histEstimator N (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) ∈
        Set.Icc (rStar / 2) (min ((rStar + rLimit N ρ lam) / 2) (1 / (N - 1 : ℝ))) := by
  have hN2 : 2 ≤ N := by omega
  let T₁ := explore1ExitTime N ρ lam T ω
  have hph_T₁ : phaseAt N ρ lam T T₁ ω = .exploit := by
    rcases phaseAt_explore1ExitTime_mem_of_lt hT₁_lt with h | h
    · exact h
    · exact absurd h (phaseAt_ne_infinite_on_good_of_lt hT hrl hG T₁ hT₁_lt.le)
  have hT₁_pos : 0 < T₁ := by
    by_contra h0; have h0' : T₁ = 0 := by omega
    rw [h0', phaseAt_zero] at hph_T₁; cases hph_T₁
  obtain ⟨u₁, hu₁⟩ := Nat.exists_eq_succ_of_ne_zero hT₁_pos.ne'
  have hph_u₁ := phaseAt_ne_exploit_infinite_of_lt_explore1ExitTime (by omega : u₁ < T₁)
  have hstep_T₁ : phaseAt N ρ lam T (u₁ + 1) ω = .exploit := by
    rw [show u₁ + 1 = T₁ from hu₁.symm]; exact hph_T₁
  rw [phaseAt_succ] at hstep_T₁
  have hrec_u₁ : (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u₁ + 1)).isSome =
      true := by
    by_contra hf
    have hf' : (obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u₁ + 1)).isSome =
        false := Bool.eq_false_iff.mpr hf
    rw [ite_eq_right (by rw [hf']; decide)] at hstep_T₁
    rcases hph_u₁ with h | h <;> rw [h] at hstep_T₁ <;> cases hstep_T₁
  rw [ite_eq_left hrec_u₁, repairedPhaseStep_def] at hstep_T₁
  have hm₁_ne : histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u₁ + 2)) ≠ 0 := by
    intro hm0; rw [ite_eq_left hm0] at hstep_T₁
    rcases hph_u₁ with h | h <;> rw [h] at hstep_T₁ <;> cases hstep_T₁
  rw [ite_eq_right hm₁_ne] at hstep_T₁
  let hist₁ := obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u₁ + 2)
  let m₁ := histSampleCount hist₁
  let r₁ := histEstimator N hist₁
  let rad₁ := Real.sqrt (Real.log T / (m₁ : ℝ))
  have hguard₁ : 3 * rad₁ < r₁ ∧ r₁ + 3 * rad₁ < rLimit N ρ lam := by
    rcases hph_u₁ with h | h
    · rw [h] at hstep_T₁; dsimp only at hstep_T₁
      by_cases h1 : r₁ + rad₁ < rLimit N ρ lam
      · rw [ite_eq_left h1] at hstep_T₁
        by_cases h2 : 3 * rad₁ < r₁ ∧ r₁ + 3 * rad₁ < rLimit N ρ lam
        · exact h2
        · rw [ite_eq_right h2] at hstep_T₁; cases hstep_T₁
      · rw [ite_eq_right h1] at hstep_T₁
        split_ifs at hstep_T₁
    · rw [h] at hstep_T₁; dsimp only at hstep_T₁
      by_cases h1 : 3 * rad₁ < r₁ ∧ r₁ + 3 * rad₁ < rLimit N ρ lam
      · exact h1
      · rw [ite_eq_right h1] at hstep_T₁; cases hstep_T₁
  have hm₁_pos : 1 ≤ m₁ := Nat.one_le_iff_ne_zero.mpr hm₁_ne
  have hprev₁ : ∀ s < u₁ + 1, phaseAt N ρ lam T s ω ≠ .infinite := fun s hs ↦
    phaseAt_ne_infinite_on_good_of_lt hT hrl hG s (hs.le.trans (by omega : u₁ + 1 ≤ T))
  have herr₁ := abs_histEstimator_sub_le_on_good hT (by omega : u₁ + 1 ≤ T) hG hprev₁ hm₁_pos
  change |r₁ - rStar| ≤ rad₁ at herr₁
  have hrad_lb : rad₁ < rStar / 2 := by linarith [(abs_sub_le_iff.mp herr₁).1, hguard₁.1]
  have hrad_ub : rad₁ < (rLimit N ρ lam - rStar) / 2 := by
    linarith [(abs_sub_le_iff.mp herr₁).2, hguard₁.2]
  intro t hT₁_t ht_T
  refine ⟨phaseAt_eq_exploit_of_le N ρ lam T ω hT₁_t hph_T₁, ?_⟩
  have hm_ge : m₁ ≤ histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) := by
    dsimp [m₁, hist₁]
    rw [histSampleCount_obsFeedbackHistory, histSampleCount_obsFeedbackHistory]
    exact Nat.sub_le_sub_right (feedbackReceptionCount_mono _ _ _ (by omega : u₁ + 1 ≤ t)) 1
  have hm_pos : 1 ≤ histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) :=
    hm₁_pos.trans hm_ge
  have hprev_t : ∀ s < t, phaseAt N ρ lam T s ω ≠ .infinite := fun s hs ↦
    phaseAt_ne_infinite_on_good_of_lt hT hrl hG s (hs.le.trans ht_T)
  have herr_t := abs_histEstimator_sub_le_on_good hT ht_T hG hprev_t hm_pos
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT)
  have hrad_le : Real.sqrt (Real.log T / (histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)) : ℝ)) ≤ rad₁ :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog_nn (Nat.cast_pos.mpr hm₁_pos)
      (Nat.cast_le.mpr hm_ge))
  refine ⟨?_, le_min ?_ (histEstimator_mem_Icc hN2 _).2⟩
  · linarith [(abs_sub_le_iff.mp herr_t).2]
  · linarith [(abs_sub_le_iff.mp herr_t).1]

end ExplorationExitBounds

/-! ### Section 3: Post-`T_1` Renewal Concentration (Proposition 7) -/

section PostExploreRenewal

/-- Adapted active indicator shifted to `T₁`, defaulting to `true` outside the compact
`.exploit` regime `[r_min, r_max]` (`t ≤ T`) so its wait times are uniformly bounded by `M_comp`.
-/
def postExploreActive (N : ℕ) (ρ lam r_min r_max : ℝ) (T : ℕ) (s : ℕ)
    (ω : SourceChannelSpace N) : Bool :=
  let t := explore1ExitTime N ρ lam T ω + s
  let hist := obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (t + 1)
  if t ≤ T ∧ phaseAt N ρ lam T t ω = .exploit ∧
     r_min ≤ histEstimator N hist ∧ histEstimator N hist ≤ r_max
  then (repairedLearningPolicy N ρ lam T).act (t + 1) hist
  else true

theorem measurable_postExploreActive (N : ℕ) (ρ lam r_min r_max : ℝ) (T s : ℕ) :
    Measurable[((isStoppingTime_explore1ExitTime N ρ lam T).add_const' s).measurableSpace]
      (postExploreActive N ρ lam r_min r_max T s) := by
  let stepActive : ℕ → SourceChannelSpace N → Bool := fun u ω ↦
    let hist := obsFeedbackHistory (repairedLearningPolicy N ρ lam T) ω.1 ω.2 (u + 1)
    if u ≤ T ∧ phaseAt N ρ lam T u ω = .exploit ∧
       r_min ≤ histEstimator N hist ∧ histEstimator N hist ≤ r_max
    then (repairedLearningPolicy N ρ lam T).act (u + 1) hist
    else true
  have hadapt : Adapted (sourceChannelFiltration N) stepActive := fun u ↦ by
    let f : (Fin (u + 1) → Option (Fin N × Bool)) → Bool := fun hist ↦
      let ph := foldHistPhase N (repairedPhaseStep N ρ lam T) hist
      let rH := histEstimator N hist
      if u ≤ T ∧ ph = .exploit ∧ r_min ≤ rH ∧ rH ≤ r_max
      then (repairedLearningPolicy N ρ lam T).act (u + 1) hist
      else true
    have hm : Measurable[sourceChannelFiltration N u] (fun ω ↦
        f (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
          (fun v ↦ sourceState N v ω) (fun v ↦ channelGood N v ω) (u + 1))) :=
      measurable_comp_obsFeedbackHistory_filtration (repairedLearningPolicy N ρ lam T) u f
    have hstep_eq : stepActive u = fun ω ↦
        f (obsFeedbackHistory (repairedLearningPolicy N ρ lam T)
          (fun v ↦ sourceState N v ω) (fun v ↦ channelGood N v ω) (u + 1)) := by
      ext ω; simp [stepActive, phaseAt_def, f]
    exact hstep_eq ▸ hm
  have heq : postExploreActive N ρ lam r_min r_max T s =
      stoppedValue stepActive (fun ω ↦ (explore1ExitTime N ρ lam T ω : WithTop ℕ) + s) := by
    ext ω
    have huntop : ((explore1ExitTime N ρ lam T ω : WithTop ℕ) + (s : WithTop ℕ)).untopA =
        explore1ExitTime N ρ lam T ω + s := by
      rw [← Nat.cast_add]; rfl
    simp only [stoppedValue, huntop]; rfl
  have hm_stopped :=
    hadapt.measurable_stoppedValue ((isStoppingTime_explore1ExitTime N ρ lam T).add_const' s)
  exact heq.symm ▸ hm_stopped

theorem passiveWaitSinceLast_postExploreActive_lt {N : ℕ} {ρ lam r_min r_max : ℝ} {T M_comp : ℕ}
    (hr_min : 0 < r_min) (hr_rl : r_max < rLimit N ρ lam)
    (hM : ∀ r ∈ Set.Icc r_min r_max, optThreshFin N r ρ lam ≤ M_comp)
    (ω : SourceChannelSpace N) (s : ℕ)
    (hfalse : postExploreActive N ρ lam r_min r_max T s ω = false) :
    passiveWaitSinceLast (fun u ↦ postExploreActive N ρ lam r_min r_max T u ω)
      (fun u ↦ channelGood N (explore1ExitTime N ρ lam T ω + u + 1) ω) s < M_comp := by
  let φ := repairedLearningPolicy N ρ lam T
  let T₁ := explore1ExitTime N ρ lam T ω
  have hwait_le : ∀ u : ℕ,
      passiveWaitSinceLast (fun v ↦ postExploreActive N ρ lam r_min r_max T v ω)
        (fun v ↦ channelGood N (T₁ + v + 1) ω) u ≤
      (T₁ + u) - feedbackLastReceptionTime φ ω.1 ω.2 (T₁ + u) := by
    intro u; induction u with
    | zero => simp
    | succ u ih =>
      rw [passiveWaitSinceLast_succ]
      cases hact : postExploreActive N ρ lam r_min r_max T u ω
      · have hact_φ : φ.act (T₁ + u + 1) (obsFeedbackHistory φ ω.1 ω.2 (T₁ + u + 1)) = false := by
          dsimp [postExploreActive, T₁] at hact
          change (if T₁ + u ≤ T ∧ _ then φ.act (T₁ + u + 1) _ else true) = false at hact
          split_ifs at hact; exact hact
        have hg_eq : feedbackLastReceptionTime φ ω.1 ω.2 (T₁ + (u + 1)) =
            feedbackLastReceptionTime φ ω.1 ω.2 (T₁ + u) := by
          rw [← add_assoc, feedbackLastReceptionTime_succ, hact_φ, Bool.false_and]
          simp
        have hle := feedbackLastReceptionTime_le φ ω.1 ω.2 (T₁ + u)
        rw [hg_eq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · cases hc : channelGood N (T₁ + u + 1) ω
        · have hg_eq : feedbackLastReceptionTime φ ω.1 ω.2 (T₁ + (u + 1)) =
              feedbackLastReceptionTime φ ω.1 ω.2 (T₁ + u) := by
            rw [← add_assoc, feedbackLastReceptionTime_succ,
              show ω.2 (T₁ + u + 1) = channelGood N (T₁ + u + 1) ω from rfl, hc, Bool.and_false]
            simp
          have hle := feedbackLastReceptionTime_le φ ω.1 ω.2 (T₁ + u)
          rw [hg_eq]
          simp only [↓reduceIte, Bool.false_eq_true]
          omega
        · simp
  dsimp [postExploreActive] at hfalse
  change (if T₁ + s ≤ T ∧ phaseAt N ρ lam T (T₁ + s) ω = .exploit ∧
      r_min ≤ histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) ∧
      histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) ≤ r_max
    then φ.act (T₁ + s + 1) (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) else true) = false
    at hfalse
  split_ifs at hfalse with hcond
  obtain ⟨_, hph, hr1, hr2⟩ := hcond
  have hact_s : φ.act (T₁ + s + 1) (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) = false := hfalse
  rw [repairedLearningPolicy_act_succ, ← phaseAt_def, hph, learningCurrentThreshold_def] at hact_s
  have hr_cond : 0 < histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) ∧
      histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) < rLimit N ρ lam :=
    ⟨hr_min.trans_le hr1, hr2.trans_lt hr_rl⟩
  have hdec : decide (ite (0 < histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) ∧
      histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) < rLimit N ρ lam)
      (optThreshFin N (histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)))
        ρ lam : WithTop ℕ)
      (0 : WithTop ℕ) ≤ ((T₁ + s - histLastReception (T₁ + s)
        (obsFeedbackHistory φ ω.1 ω.2 (T₁ + s + 1)) : ℕ) : WithTop ℕ)) = false := by
    simpa only [ite_eq_left hr_cond] using hact_s
  rw [decide_eq_false_iff_not, ite_eq_left hr_cond, histLastReception_obsFeedbackHistory,
    not_le] at hdec
  exact (hwait_le s).trans_lt ((WithTop.coe_lt_coe.mp hdec).trans_le (hM _ ⟨hr1, hr2⟩))

theorem postExplore_renewalCount_le_feedbackReceptionCount {N : ℕ} (hN : 3 ≤ N)
    {ρ lam rStar : ℝ} {T L₁ t : ℕ} (hT : 1 ≤ T) (hL₁ : L₁ < T)
    (hrl : rStar < rLimit N ρ lam) (ht_ge : L₁ ≤ t) (ht_le : t ≤ T)
    {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)
    (hT₁ : explore1ExitTime N ρ lam T ω ≤ L₁) :
    renewalCount (fun u ↦ postExploreActive N ρ lam (rStar / 2)
        (min ((rStar + rLimit N ρ lam) / 2) (1 / (N - 1 : ℝ))) T u ω)
      (fun u ↦ channelGood N (explore1ExitTime N ρ lam T ω + u + 1) ω) (t - L₁) ≤
      feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t -
        feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2
          (explore1ExitTime N ρ lam T ω) := by
  let φ := repairedLearningPolicy N ρ lam T
  let T₁ := explore1ExitTime N ρ lam T ω
  let r_min := rStar / 2
  let r_max := min ((rStar + rLimit N ρ lam) / 2) (1 / (N - 1 : ℝ))
  have hT₁_lt : T₁ < T := hT₁.trans_lt hL₁
  have hconf := compact_confinement_on_good hN hT hrl hG hT₁_lt
  have hmono : renewalCount (fun u ↦ postExploreActive N ρ lam r_min r_max T u ω)
      (fun u ↦ channelGood N (T₁ + u + 1) ω) (t - L₁) ≤
      renewalCount (fun u ↦ postExploreActive N ρ lam r_min r_max T u ω)
        (fun u ↦ channelGood N (T₁ + u + 1) ω) (t - T₁) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : t - L₁ ≤ t - T₁))
  have heq_rec : renewalCount (fun u ↦ postExploreActive N ρ lam r_min r_max T u ω)
      (fun u ↦ channelGood N (T₁ + u + 1) ω) (t - T₁) =
      feedbackReceptionCount φ ω.1 ω.2 t - feedbackReceptionCount φ ω.1 ω.2 T₁ := by
    have hsplit : feedbackReceptionCount φ ω.1 ω.2 t =
        feedbackReceptionCount φ ω.1 ω.2 T₁ +
          ∑ s ∈ Finset.Icc (T₁ + 1) t,
            if (obsFeedbackOutcome φ ω.1 ω.2 s).isSome then 1 else 0 := by
      rw [feedbackReceptionCount_def, feedbackReceptionCount_def]
      have h1 : Finset.Icc 1 t = Finset.Icc 1 T₁ ∪ Finset.Icc (T₁ + 1) t := by
        ext s; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      have hd : Disjoint (Finset.Icc 1 T₁) (Finset.Icc (T₁ + 1) t) := by
        rw [Finset.disjoint_left]; intro s h1 h2
        simp only [Finset.mem_Icc] at h1 h2; omega
      rw [h1, Finset.sum_union hd]
    rw [hsplit, Nat.add_sub_cancel_left, renewalCount_def]
    refine Finset.sum_bij (fun u _ ↦ T₁ + u + 1) ?_ ?_ ?_ ?_
    · intro u hu; rw [Finset.mem_range] at hu; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro a _ b _ hab; omega
    · intro s hs; rw [Finset.mem_Icc] at hs
      exact ⟨s - (T₁ + 1), Finset.mem_range.mpr (by omega), by omega⟩
    · intro u hu
      rw [Finset.mem_range] at hu
      obtain ⟨hph, hr_mem⟩ := hconf (T₁ + u) (Nat.le_add_right T₁ u) (by omega)
      have hact_eq : postExploreActive N ρ lam r_min r_max T u ω =
          φ.act (T₁ + u + 1) (obsFeedbackHistory φ ω.1 ω.2 (T₁ + u + 1)) := by
        dsimp [postExploreActive]
        exact ite_eq_left ⟨by omega, hph, hr_mem.1, hr_mem.2⟩
      rw [hact_eq, obsFeedbackOutcome_succ, channelGood_apply]
      by_cases ha : φ.act (T₁ + u + 1) (obsFeedbackHistory φ ω.1 ω.2 (T₁ + u + 1)) = true <;>
        by_cases hc : ω.2 (T₁ + u + 1) = true <;>
        simp [ha, hc]
  exact hmono.trans_eq heq_rec

/-- **Proposition 7 (`prop:probability_N_t_threshold_n_r`)**: For any `3 ≤ N`, `0 < rStar < r_l`,
and `α, β ≥ 0`, there exists `C₂ ≥ 0` (independent of `T`) such that at `t ≥ L₁ + C₂ * log T`,
the post-`T₁` bounded renewal count satisfies `P(renewalCount ... (t - L₁) < K) ≤ 2 / T^2`. -/
theorem prop7_postExplore_renewal_tail {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hlam : 0 < lam) (hrl : rStar < rLimit N ρ lam) {α β : ℝ} (hα : 0 ≤ α)
    (hβ : 0 ≤ β) :
    let _ : NeZero N := ⟨by omega⟩
    let r_min := rStar / 2
    let r_max := min ((rStar + rLimit N ρ lam) / 2) (1 / (N - 1 : ℝ))
    ∃ C₂ ≥ 0, ∀ T L₁ K t : ℕ, 2 ≤ T → (K : ℝ) ≤ α * Real.log T + β →
      L₁ + C₂ * Real.log T ≤ t →
      (jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le).real
          {ω | renewalCount (fun u ↦ postExploreActive N ρ lam r_min r_max T u ω)
              (fun u ↦ channelGood N (explore1ExitTime N ρ lam T ω + u + 1) ω) (t - L₁) < K} ≤
        2 / (T : ℝ) ^ 2 := by
  intro _ r_min r_max
  have hNe : NeZero N := ⟨by omega⟩
  have hr_min_pos : 0 < r_min := half_pos hr
  have hr_max_rl : r_max < rLimit N ρ lam := (min_le_left _ _).trans_lt (by linarith)
  have hr_max_ub : r_max ≤ 1 / (N - 1 : ℝ) := min_le_right _ _
  obtain ⟨M_comp, hM_comp⟩ := exists_optThreshFin_le_on_Icc hN hρ₀ hρ₁ hlam
    hr_min_pos hr_max_rl hr_max_ub
  obtain ⟨C₂, hC₂_nn, hC₂⟩ := exists_renewal_log_threshold hρ₀ M_comp hα hβ
  refine ⟨C₂, hC₂_nn, fun T L₁ K t hT hK ht ↦ ?_⟩
  have ht_sub : (K : ℝ) * (M_comp + 2 / ρ) + (4 / ρ ^ 2) * Real.log T + 1 ≤ ((t - L₁ : ℕ) : ℝ) := by
    have h1 := hC₂ T hT K hK
    have hL₁_le : L₁ ≤ t := by
      have hnn : 0 ≤ C₂ * Real.log T :=
        mul_nonneg hC₂_nn (Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ T)))
      exact_mod_cast (by linarith : (L₁ : ℝ) ≤ t)
    rw [Nat.cast_sub hL₁_le]
    linarith
  have hres :=
    bounded_threshold_renewal_tail_stoppingTime (sourceChannelFiltration N)
      (fun u ↦ measurable_channelGood_filtration le_rfl)
      (fun u ↦ indep_channelGood_succ_sourceChannelFiltration μ₀ hp hr.le hpr hρ₀.le hρ₁.le u)
      hρ₀ hρ₁.le (fun u ↦ hasLaw_channelGood_jointMeasure μ₀ hp hr.le hpr hρ₀.le hρ₁.le (u + 1))
      (isStoppingTime_explore1ExitTime N ρ lam T)
      (fun u ↦ measurable_postExploreActive N ρ lam r_min r_max T u) M_comp K
      (fun ω u _ hu ↦ passiveWaitSinceLast_postExploreActive_lt hr_min_pos hr_max_rl hM_comp ω u hu)
      hT ht_sub MeasurableSet.univ
  simpa only [Set.univ_inter, probReal_univ, one_mul] using hres

/-- Joint lower bound on `feedbackReceptionCount φ t` for all `t ∈ [L₂, T]` on the good event
`G(T) ∩ {T₁ ≤ L₁} ∩ {K₂ ≤ renewalCount ... (L₂ - L₁)}`. -/
theorem postExplore_feedbackReceptionCount_ge_on_good {N : ℕ} (hN : 3 ≤ N)
    {ρ lam rStar : ℝ} {T L₁ L₂ K₂ t : ℕ} (hT : 1 ≤ T) (hL₁ : L₁ < T)
    (hrl : rStar < rLimit N ρ lam) (hL₁_L₂ : L₁ ≤ L₂) (ht_ge : L₂ ≤ t) (ht_le : t ≤ T)
    {ω : SourceChannelSpace N}
    (hG : ω ∈ goodEstimatorEvent N
      (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)
    (hT₁ : explore1ExitTime N ρ lam T ω ≤ L₁)
    (hW : K₂ ≤ renewalCount (fun u ↦ postExploreActive N ρ lam (rStar / 2)
        (min ((rStar + rLimit N ρ lam) / 2) (1 / (N - 1 : ℝ))) T u ω)
      (fun u ↦ channelGood N (explore1ExitTime N ρ lam T ω + u + 1) ω) (L₂ - L₁)) :
    2 + K₂ ≤ feedbackReceptionCount (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t := by
  let φ := repairedLearningPolicy N ρ lam T
  let T₁ := explore1ExitTime N ρ lam T ω
  have hT₁_lt : T₁ < T := hT₁.trans_lt hL₁
  have hph_T₁ : phaseAt N ρ lam T T₁ ω = .exploit := by
    rcases phaseAt_explore1ExitTime_mem_of_lt hT₁_lt with h | h
    · exact h
    · exact absurd h (phaseAt_ne_infinite_on_good_of_lt hT hrl hG T₁ hT₁_lt.le)
  have hrec_ge2 : 2 ≤ feedbackReceptionCount φ ω.1 ω.2 T₁ := by
    by_contra hlt2
    have hlt2' : feedbackReceptionCount φ ω.1 ω.2 T₁ < 2 := Nat.lt_of_not_le hlt2
    have hne : ∀ u : ℕ, feedbackReceptionCount φ ω.1 ω.2 u < 2 →
        phaseAt N ρ lam T u ω ≠ .exploit := by
      intro u hu
      induction u with
      | zero => rw [phaseAt_zero]; decide
      | succ u ih =>
        have hlt_u : feedbackReceptionCount φ ω.1 ω.2 u < 2 :=
          (feedbackReceptionCount_mono φ ω.1 ω.2 (Nat.le_succ u)).trans_lt hu
        have hsm' : histSampleCount (obsFeedbackHistory φ ω.1 ω.2 (u + 2)) = 0 := by
          rw [histSampleCount_obsFeedbackHistory]; omega
        rw [phaseAt_succ]
        split_ifs
        · change repairedPhaseStep N ρ lam T (phaseAt N ρ lam T u ω)
            (histSampleCount (obsFeedbackHistory φ ω.1 ω.2 (u + 2))) _ ≠ .exploit
          rw [hsm', repairedPhaseStep_def, ite_eq_left rfl]
          exact ih hlt_u
        · exact ih hlt_u
    exact hne T₁ hlt2' hph_T₁
  have hL₂_le : L₂ ≤ T := ht_ge.trans ht_le
  have hpost := postExplore_renewalCount_le_feedbackReceptionCount
    hN hT hL₁ hrl hL₁_L₂ hL₂_le hG hT₁
  have hcnt_mono : feedbackReceptionCount φ ω.1 ω.2 L₂ ≤ feedbackReceptionCount φ ω.1 ω.2 t :=
    feedbackReceptionCount_mono φ ω.1 ω.2 ht_ge
  change K₂ ≤ renewalCount (fun u ↦ postExploreActive N ρ lam (rStar / 2)
      (min ((rStar + rLimit N ρ lam) / 2) (1 / (N - 1 : ℝ))) T u ω)
    (fun u ↦ channelGood N (T₁ + u + 1) ω) (L₂ - L₁) at hW
  have hsub1 : K₂ ≤ feedbackReceptionCount φ ω.1 ω.2 L₂ - feedbackReceptionCount φ ω.1 ω.2 T₁ :=
    hW.trans hpost
  have hle_T₁L₂ : feedbackReceptionCount φ ω.1 ω.2 T₁ ≤ feedbackReceptionCount φ ω.1 ω.2 L₂ :=
    feedbackReceptionCount_mono φ ω.1 ω.2 (hT₁.trans hL₁_L₂)
  change 2 + K₂ ≤ feedbackReceptionCount φ ω.1 ω.2 t
  omega

end PostExploreRenewal

end Papers.arxiv_2210_09681

end
