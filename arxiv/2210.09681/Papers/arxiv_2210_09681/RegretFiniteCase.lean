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

public import Papers.arxiv_2210_09681.ExploitConcentration
public import Papers.arxiv_2210_09681.RegretHelpers

import Papers.arxiv_2210_09681.RegimeCostOptimality

/-!
# Logarithmic Regret Bound in the Finite-Threshold Regime (`r^* < r_l`)

Formalizes the finite-threshold branch (`r^* < r_l`) of Theorem 7 (`\label{theo:bound_regret}`,
Eq. 31) of Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for Unknown
Markovian Source"* (`arXiv:2210.09681v1`). Couples `repairedLearningPolicy N ρ lam T` at
deterministic horizon `L_2 = ⌈C_2 log T⌉` with a Bellman-greedy feedback policy
`coupledFinitePolicy` that tracks `repairedLearningPolicy` up to `L_2` and switches among the
co-optimal pair `{n_0, n_1}` on `goodExploitTrajectoryEvent`, yielding exact one-step Bellman
telescoping over `[L_2 + 1, T]` (covering both non-tie points and tie points `λ = λ(n_0, r^*)`).

## Main declarations

- `repairedLearningPolicy_regret_bound_of_lt_rLimit`

## Source correspondence

- `age_belief.tex`:
  - Section 5, Theorem 7, Eq. (31):
    `repairedLearningPolicy_regret_bound_of_lt_rLimit`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Finite-Threshold Regime (`rStar < r_l`) via Bellman-Greedy Coupling -/

section FiniteThresholdRegret

private lemma one_step_bellman_integral_eq_of_greedy_feedback {N : ℕ} [NeZero N]
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (lam θ : ℝ) (V : ℕ → ℝ) (K : ℝ) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K)
    (hBell : ∀ j, θ + V j = maoiiSeq N p r j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)))
    (φ : FeedbackCausalPolicy N) (t : ℕ)
    (hgreedy : ∀ h : Fin (t + 1) → Option (Fin N × Bool),
      let j := t - histLastReception t h
      (φ.act (t + 1) h = true → lam + ρ * V 0 + (1 - ρ) * V (j + 1) ≤ V (j + 1)) ∧
      (φ.act (t + 1) h = false → V (j + 1) ≤ lam + ρ * V 0 + (1 - ρ) * V (j + 1))) :
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ0 hρ1
    let J : ℕ → SourceChannelSpace N → ℕ := fun s ω ↦
      s - feedbackLastReceptionTime φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s
    let act : ℕ → SourceChannelSpace N → Bool := fun s ω ↦
      φ.act s (obsFeedbackHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s)
    θ + ∫ ω, V (J t ω) ∂μ =
      ∫ ω, maoiiSeq N p r (J t ω) ∂μ + ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ +
      ∫ ω, V (J (t + 1) ω) ∂μ := by
  classical
  intro μ J act
  have hJ_meas : ∀ s, Measurable (J s) :=
    fun s ↦ measurable_const.sub (measurable_feedbackLastReceptionTime φ s)
  have hmaoii_ub : ∀ j, maoiiSeq N p r j ≤ 1 / r := fun j ↦ by
    by_cases hN2 : 2 ≤ N
    · exact (maoiiSeq_lt_inv_r N hN2 hp hr hr1 hpr j).le
    · obtain rfl : N = 1 := by have := NeZero.ne N; omega
      simp only [Nat.cast_one, sub_self, zero_mul, add_zero] at hpr
      rw [show maoiiSeq 1 p r j = 0 by induction j with
        | zero => simp | succ k ih => rw [maoiiSeq_succ, ih, hpr]; simp]
      positivity
  have hint_nat : ∀ (f : SourceChannelSpace N → ℕ) (g : ℕ → ℝ) (B : ℝ), Measurable f →
      (∀ n, 0 ≤ g n ∧ g n ≤ B) → Integrable (fun ω ↦ g (f ω)) μ := fun f g B hf hg ↦
    Integrable.of_bound ((measurable_of_countable g).comp hf).aestronglyMeasurable B
      (ae_of_all μ fun ω ↦ by rw [Real.norm_of_nonneg (hg _).1]; exact (hg _).2)
  have hVJ_int : ∀ s, Integrable (fun ω ↦ V (J s ω)) μ :=
    fun s ↦ hint_nat (J s) V K (hJ_meas s) hVK
  have haJ_int : Integrable (fun ω ↦ maoiiSeq N p r (J t ω)) μ :=
    hint_nat (J t) (maoiiSeq N p r) (1 / r) (hJ_meas t) fun n ↦
      ⟨maoiiSeq_nonneg N hp hr.le hpr n, hmaoii_ub n⟩
  have hact_filt : Measurable[sourceChannelFiltration N t] (act (t + 1)) :=
    measurable_comp_obsFeedbackHistory_filtration φ t (φ.act (t + 1))
  have hact_int : Integrable (fun ω ↦ if act (t + 1) ω then lam else 0) μ := Integrable.of_bound
    ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
      (hact_filt.mono ((sourceChannelFiltration N).le t) le_rfl)).aestronglyMeasurable
    |lam| (ae_of_all μ fun ω ↦ by cases act (t + 1) ω <;> simp)
  let F : SourceChannelSpace N → ℝ := fun ω ↦
    (maoiiSeq N p r (J t ω) + (if act (t + 1) ω then lam else 0)) + V (J (t + 1) ω) - V (J t ω)
  have hF_int : Integrable F μ := ((haJ_int.add hact_int).add (hVJ_int (t + 1))).sub (hVJ_int t)
  have hF_eq : ∫ ω, F ω ∂μ = (∫ ω, maoiiSeq N p r (J t ω) ∂μ +
      ∫ ω, (if act (t + 1) ω then lam else 0) ∂μ + ∫ ω, V (J (t + 1) ω) ∂μ) -
      ∫ ω, V (J t ω) ∂μ :=
    (integral_sub ((haJ_int.add hact_int).add (hVJ_int (t + 1))) (hVJ_int t)).trans
      (congrArg (· - _) ((integral_add (haJ_int.add hact_int) (hVJ_int (t + 1))).trans
        (congrArg (· + _) (integral_add haJ_int hact_int))))
  let H : SourceChannelSpace N → (Fin (t + 1) → Option (Fin N × Bool)) := fun ω ↦
    obsFeedbackHistory φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (t + 1)
  have hH_filt : ∀ h, MeasurableSet[sourceChannelFiltration N t] {ω | H ω = h} :=
    measurableSet_obsFeedbackHistory_eq φ t
  have hH_meas : ∀ h, MeasurableSet {ω | H ω = h} :=
    fun h ↦ (sourceChannelFiltration N).le t _ (hH_filt h)
  have hdisj : Set.PairwiseDisjoint
      ((Finset.univ : Finset (Fin (t + 1) → Option (Fin N × Bool))) : Set _)
      (fun h ↦ {ω | H ω = h}) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h1 h2 ↦ hne (h1.symm.trans h2)
  have huniv : (Set.univ : Set (SourceChannelSpace N)) =
      ⋃ h ∈ (Finset.univ : Finset (Fin (t + 1) → Option (Fin N × Bool))), {ω | H ω = h} := by
    ext; simp
  have hF_sum : ∫ ω, F ω ∂μ =
      ∑ h : Fin (t + 1) → Option (Fin N × Bool), ∫ ω in {ω | H ω = h}, F ω ∂μ := by
    rw [← setIntegral_univ (f := F), huniv, integral_biUnion_finset Finset.univ
      (fun h _ ↦ hH_meas h) hdisj (fun _ _ ↦ hF_int.integrableOn)]
  have hsum_prob : (∑ h : Fin (t + 1) → Option (Fin N × Bool), μ.real {ω | H ω = h}) = 1 := by
    rw [← measureReal_biUnion_finset hdisj fun h _ ↦ hH_meas h, ← huniv, probReal_univ]
  have hterm_eq : ∀ h : Fin (t + 1) → Option (Fin N × Bool),
      ∫ ω in {ω | H ω = h}, F ω ∂μ = μ.real {ω | H ω = h} * θ := fun h ↦ by
    let j := t - histLastReception t h
    have hJt_on : ∀ ω ∈ {ω | H ω = h}, J t ω = j := fun ω (hω : H ω = h) ↦ by
      dsimp only [J, j]; rw [← hω, histLastReception_obsFeedbackHistory]
    have hact_on : ∀ ω ∈ {ω | H ω = h}, act (t + 1) ω = φ.act (t + 1) h :=
      fun ω hω ↦ by simp only [Set.mem_ofPred_eq, H] at hω; simp only [act, hω]
    have hJt1_false : ∀ ω ∈ {ω | H ω = h},
        (act (t + 1) ω && channelGood N (t + 1) ω) = false → J (t + 1) ω = j + 1 :=
      fun ω hω hcond ↦ by
        have h1 := hJt_on ω hω
        have hle := feedbackLastReceptionTime_le φ (fun u ↦ sourceState N u ω)
          (fun u ↦ channelGood N u ω) t
        dsimp only [J, j] at h1 ⊢; rw [feedbackLastReceptionTime_succ, hcond]
        simp only [Bool.false_eq_true, ↓reduceIte]; omega
    cases hd : φ.act (t + 1) h
    · have hF_const : ∀ ω ∈ {ω | H ω = h}, F ω = maoiiSeq N p r j + V (j + 1) - V j :=
        fun ω hω ↦ by
          simp only [F, hJt_on ω hω, hact_on ω hω, hd, Bool.false_eq_true, ↓reduceIte, add_zero,
            hJt1_false ω hω (by rw [hact_on ω hω, hd, Bool.false_and])]
      rw [setIntegral_congr_fun (hH_meas h) hF_const, setIntegral_const, smul_eq_mul]
      have hmin : min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)) = V (j + 1) :=
        min_eq_left ((hgreedy h).2 hd)
      have hb := hBell j; rw [hmin] at hb
      rw [show maoiiSeq N p r j + V (j + 1) - V j = θ by linarith]
    · let S : Bool → Set (SourceChannelSpace N) :=
        fun b ↦ {ω | H ω = h} ∩ {ω | channelGood N (t + 1) ω = b}
      have hS_meas : ∀ b, MeasurableSet (S b) := fun b ↦
        (hH_meas h).inter ((measurable_channelGood N (t + 1)) (measurableSet_singleton b))
      have hH_union : {ω | H ω = h} = S true ∪ S false := by
        ext ω; simp only [S, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
        cases channelGood N (t + 1) ω <;> tauto
      have hH_disj : Disjoint (S true) (S false) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq] at h1 h2
        rw [h1.2] at h2; exact Bool.noConfusion h2.2
      have hF_branch : ∀ (b : Bool) (ω : SourceChannelSpace N), ω ∈ S b →
          F ω = maoiiSeq N p r j + lam + V (if b then 0 else j + 1) - V j :=
        fun b ω ⟨hω, (hc : channelGood N (t + 1) ω = b)⟩ ↦ by
          cases b
          · simp only [F, hJt_on ω hω, hact_on ω hω, hd, ↓reduceIte, Bool.false_eq_true,
              hJt1_false ω hω (by rw [hact_on ω hω, hd, hc, Bool.and_false])]
          · have hJt1 : J (t + 1) ω = 0 := by
              dsimp only [J]; rw [feedbackLastReceptionTime_succ]
              change (t + 1) - (if act (t + 1) ω && channelGood N (t + 1) ω then t + 1 else _) = 0
              rw [hact_on ω hω, hd, hc, Bool.and_true]; simp
            simp only [F, hJt_on ω hω, hact_on ω hω, hd, ↓reduceIte, hJt1]
      have hm_real : ∀ b : Bool,
          μ.real (S b) = μ.real {ω | H ω = h} * (if b then ρ else 1 - ρ) := fun b ↦ by
        rw [measureReal_def, measureReal_def,
          measure_inter_channelGood_succ_of_filtration μ₀ hp hr.le hpr hρ0 hρ1 (hH_filt h) b,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (by cases b <;> [exact sub_nonneg.mpr hρ1; exact hρ0])]
      have hLHS : ∫ ω in {ω | H ω = h}, F ω ∂μ = ∫ ω in S true ∪ S false, F ω ∂μ := by
        rw [hH_union]
      rw [hLHS, setIntegral_union hH_disj (hS_meas false) hF_int.integrableOn hF_int.integrableOn,
        setIntegral_congr_fun (hS_meas true) (hF_branch true),
        setIntegral_congr_fun (hS_meas false) (hF_branch false),
        setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, hm_real true, hm_real false]
      simp only [↓reduceIte, Bool.false_eq_true]
      have hmin : min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)) =
          lam + ρ * V 0 + (1 - ρ) * V (j + 1) := min_eq_right ((hgreedy h).1 hd)
      have hb := hBell j; rw [hmin] at hb
      rw [show (μ.real {ω | H ω = h} * ρ) * (maoiiSeq N p r j + lam + V 0 - V j) +
          (μ.real {ω | H ω = h} * (1 - ρ)) * (maoiiSeq N p r j + lam + V (j + 1) - V j) =
          μ.real {ω | H ω = h} *
            (maoiiSeq N p r j + lam + ρ * V 0 + (1 - ρ) * V (j + 1) - V j) by ring,
        show maoiiSeq N p r j + lam + ρ * V 0 + (1 - ρ) * V (j + 1) - V j = θ by linarith]
  have hsum_eq : ∫ ω, F ω ∂μ = θ := by
    rw [hF_sum]; simp_rw [hterm_eq]; rw [← Finset.sum_mul, hsum_prob, one_mul]
  linarith [hF_eq]

private def coupledFinitePolicy (N : ℕ) (ρ lam : ℝ) (T L₂ K₂ n₀ n₁ : ℕ) :
    FeedbackCausalPolicy N where
  act
    | 0, _ => true
    | u + 1, hist =>
      if _hu : u < L₂ then
        (repairedLearningPolicy N ρ lam T).act (u + 1) hist
      else
        let histL2 : Fin (L₂ + 1) → Option (Fin N × Bool) :=
          fun i ↦ hist ⟨i.1, by omega⟩
        let goodL2 : Bool :=
          decide (foldHistPhase N (repairedPhaseStep N ρ lam T) histL2 = .exploit ∧
            2 + K₂ ≤ histReceptionCount histL2)
        let m :=
          if goodL2 && decide (optThreshFin N (histEstimator N hist) ρ lam = n₁) then n₁ else n₀
        decide (m ≤ u - histLastReception u hist)

private lemma coupledFinitePolicy_act_zero (N : ℕ) (ρ lam : ℝ) (T L₂ K₂ n₀ n₁ : ℕ)
    (hist : Fin 0 → Option (Fin N × Bool)) :
    (coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁).act 0 hist = true := by rfl

private lemma coupledFinitePolicy_act_lt (N : ℕ) (ρ lam : ℝ) (T L₂ K₂ n₀ n₁ : ℕ) {u : ℕ}
    (hu : u < L₂) (hist : Fin (u + 1) → Option (Fin N × Bool)) :
    (coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁).act (u + 1) hist =
      (repairedLearningPolicy N ρ lam T).act (u + 1) hist := by
  dsimp [coupledFinitePolicy]; exact dite_eq_left hu

private lemma coupledFinitePolicy_act_ge (N : ℕ) (ρ lam : ℝ) (T L₂ K₂ n₀ n₁ : ℕ) {u : ℕ}
    (hu : L₂ ≤ u) (hist : Fin (u + 1) → Option (Fin N × Bool)) :
    let histL2 : Fin (L₂ + 1) → Option (Fin N × Bool) := fun i ↦ hist ⟨i.1, by omega⟩
    let goodL2 : Bool :=
      decide (foldHistPhase N (repairedPhaseStep N ρ lam T) histL2 = .exploit ∧
        2 + K₂ ≤ histReceptionCount histL2)
    let m :=
      if goodL2 && decide (optThreshFin N (histEstimator N hist) ρ lam = n₁) then n₁ else n₀
    (coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁).act (u + 1) hist =
      decide (m ≤ u - histLastReception u hist) := by
  dsimp [coupledFinitePolicy]; exact dite_eq_right (not_lt_of_ge hu)

private lemma measurableSet_goodExploitTrajectoryEvent {N : ℕ} (ρ lam rStar b' : ℝ)
    (T L₂ K₂ : ℕ) :
    MeasurableSet (goodExploitTrajectoryEvent N ρ lam rStar b' T L₂ K₂) := by
  rw [goodExploitTrajectoryEvent_def]
  let ψ := repairedExploreContinuation N ρ lam T
  have hS : ∀ k, Measurable (stoppedSampleSeq ψ k) := fun k ↦
    ((stronglyMeasurable_stoppedSampleSeq ψ k).mono
      ((stoppedSampleFiltration ψ).le (k + 1))).measurable
  have h1 : MeasurableSet (goodEstimatorEvent N (stoppedSampleSeq ψ) rStar T) :=
    measurableSet_goodEstimatorEvent hS rStar T
  have h2 : MeasurableSet (goodExploitAtL2 N ρ lam T L₂ K₂) :=
    ((sourceChannelFiltration N).le L₂) _ (measurableSet_goodExploitAtL2 N ρ lam T L₂ K₂)
  have h3 : MeasurableSet {ω : SourceChannelSpace N |
      ∀ m ∈ Finset.Icc (1 + K₂) T, |rHat N (stoppedSampleSeq ψ) m ω - rStar| ≤ b'} := by
    rw [show {ω : SourceChannelSpace N | ∀ m ∈ Finset.Icc (1 + K₂) T,
        |rHat N (stoppedSampleSeq ψ) m ω - rStar| ≤ b'} =
        ⋂ m ∈ Finset.Icc (1 + K₂) T, {ω | |rHat N (stoppedSampleSeq ψ) m ω - rStar| ≤ b'} by
      ext ω; simp]
    refine Finset.measurableSet_biInter (Finset.Icc (1 + K₂) T) fun m _ ↦ ?_
    have hm_r : Measurable (rHat N (stoppedSampleSeq ψ) m) :=
      (Finset.measurable_fun_sum (Finset.range m) fun k _ ↦ hS k).div_const _
    exact measurableSet_le (continuous_abs.measurable.comp (hm_r.sub measurable_const))
      measurable_const
  exact (h1.inter h2).inter h3

private lemma coupledFinitePolicy_eq_on_good {N : ℕ} (hN : 3 ≤ N) {ρ lam rStar b' : ℝ}
    {T L₂ K₂ n₀ n₁ : ℕ} (hT : 1 ≤ T) (hr : 0 < rStar)
    (hrl : rStar < rLimit N ρ lam) (hb'_r : b' ≤ rStar / 2)
    (hb'_rl : b' ≤ (rLimit N ρ lam - rStar) / 2)
    (hball : ∀ r : ℝ, 0 < r → r ≤ 1 / (N - 1 : ℝ) → |r - rStar| ≤ b' →
      optThreshFin N r ρ lam = n₀ ∨ optThreshFin N r ρ lam = n₁)
    {ω : SourceChannelSpace N}
    (hω : ω ∈ goodExploitTrajectoryEvent N ρ lam rStar b' T L₂ K₂) :
    ∀ t ≤ T,
      obsFeedbackOutcome (coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁) ω.1 ω.2 t =
        obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t ∧
      feedbackStageCost (coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁) lam t ω =
        feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω := by
  let φ := repairedLearningPolicy N ρ lam T
  let φ_cpl := coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁
  have hact_agree : ∀ u, u ≤ T →
      (∀ s < u, obsFeedbackOutcome φ_cpl ω.1 ω.2 s = obsFeedbackOutcome φ ω.1 ω.2 s) →
      φ_cpl.act u (obsFeedbackHistory φ_cpl ω.1 ω.2 u) =
        φ.act u (obsFeedbackHistory φ ω.1 ω.2 u) := by
    intro u hu hprev
    have hhist : obsFeedbackHistory φ_cpl ω.1 ω.2 u = obsFeedbackHistory φ ω.1 ω.2 u :=
      funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hprev i.1 i.2
    rw [hhist]
    cases u with
    | zero => rw [coupledFinitePolicy_act_zero, repairedLearningPolicy_act_zero]
    | succ v =>
      by_cases hv : v < L₂
      · exact coupledFinitePolicy_act_lt N ρ lam T L₂ K₂ n₀ n₁ hv _
      · have hv_ge : L₂ ≤ v := Nat.le_of_not_gt hv
        have hv_mem : v ∈ Finset.Icc L₂ T := Finset.mem_Icc.mpr ⟨hv_ge, by omega⟩
        obtain ⟨_, _, _, _, hmem, hact⟩ :=
          exploit_action_eq_threshold_on_goodExploitTrajectoryEvent
            hN hT hr hrl hb'_r hb'_rl hball hω hv_mem
        have hL₂_mem := ((mem_goodExploitTrajectoryEvent_iff N ρ lam rStar b' T L₂ K₂ ω).mp
          hω).1.2
        rw [mem_goodExploitAtL2_iff] at hL₂_mem
        have hhistL2 : (fun i : Fin (L₂ + 1) ↦
            (obsFeedbackHistory φ ω.1 ω.2 (v + 1)) ⟨i.1, by omega⟩) =
            obsFeedbackHistory φ ω.1 ω.2 (L₂ + 1) := by
          funext i; simp only [obsFeedbackHistory_apply]
        have hgoodL2 : decide (foldHistPhase N (repairedPhaseStep N ρ lam T)
            (fun i : Fin (L₂ + 1) ↦ (obsFeedbackHistory φ ω.1 ω.2 (v + 1)) ⟨i.1, by omega⟩) =
              .exploit ∧
            2 + K₂ ≤ histReceptionCount
              (fun i : Fin (L₂ + 1) ↦ (obsFeedbackHistory φ ω.1 ω.2 (v + 1)) ⟨i.1, by omega⟩)) =
            true := by
          rw [hhistL2, ← phaseAt_def, histReceptionCount_obsFeedbackHistory, decide_eq_true_eq]
          exact hL₂_mem
        rw [coupledFinitePolicy_act_ge N ρ lam T L₂ K₂ n₀ n₁ hv_ge, hgoodL2, Bool.true_and,
          histLastReception_obsFeedbackHistory]
        rw [hact]
        by_cases hn1 : optThreshFin N (histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (v + 1)))
            ρ lam = n₁
        · dsimp only [φ] at hn1 ⊢
          rw [ite_eq_left (decide_eq_true hn1), hn1]
        · have hn0 : optThreshFin N (histEstimator N (obsFeedbackHistory φ ω.1 ω.2 (v + 1)))
              ρ lam = n₀ := hmem.resolve_right hn1
          dsimp only [φ] at hn1 hn0 ⊢
          rw [ite_eq_right (by simp [hn1]), hn0]
  have hout : ∀ t ≤ T, obsFeedbackOutcome φ_cpl ω.1 ω.2 t = obsFeedbackOutcome φ ω.1 ω.2 t := by
    intro t ht
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simp
      | succ u =>
        have hprev : ∀ s < u + 1, obsFeedbackOutcome φ_cpl ω.1 ω.2 s =
            obsFeedbackOutcome φ ω.1 ω.2 s := fun s hs ↦ ih s hs (by omega)
        have hhist : obsFeedbackHistory φ_cpl ω.1 ω.2 (u + 1) =
            obsFeedbackHistory φ ω.1 ω.2 (u + 1) :=
          funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hprev i.1 i.2
        have hact := hact_agree (u + 1) ht hprev
        rw [hhist] at hact
        rw [obsFeedbackOutcome_succ, obsFeedbackOutcome_succ]
        dsimp only; rw [hhist, hact]
  have hrec : ∀ t ≤ T, feedbackLastReceptionTime φ_cpl ω.1 ω.2 t =
      feedbackLastReceptionTime φ ω.1 ω.2 t := by
    intro t ht
    induction t with
    | zero => simp
    | succ u ih =>
      have hhu : obsFeedbackHistory φ_cpl ω.1 ω.2 (u + 1) = obsFeedbackHistory φ ω.1 ω.2 (u + 1) :=
        funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hout i.1 (by omega)
      have hau := hact_agree (u + 1) ht fun s hs ↦ hout s (by omega)
      rw [hhu] at hau
      rw [feedbackLastReceptionTime_succ, feedbackLastReceptionTime_succ, hhu, hau, ih (by omega)]
  intro t ht
  refine ⟨hout t ht, ?_⟩
  have hhist : obsFeedbackHistory φ_cpl ω.1 ω.2 t = obsFeedbackHistory φ ω.1 ω.2 t :=
    funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hout i.1 (by omega)
  have hact := hact_agree t ht fun s hs ↦ hout s (by omega)
  have haoii : feedbackAoiiRV φ_cpl ω.1 ω.2 t = feedbackAoiiRV φ ω.1 ω.2 t := by
    simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply,
      hrec t ht]
  rw [feedbackStageCost_apply, feedbackStageCost_apply]
  change (feedbackAoiiRV φ_cpl ω.1 ω.2 t : ℝ) +
      (if φ_cpl.act t (obsFeedbackHistory φ_cpl ω.1 ω.2 t) then lam else 0) =
    (feedbackAoiiRV φ ω.1 ω.2 t : ℝ) +
      (if φ.act t (obsFeedbackHistory φ ω.1 ω.2 t) then lam else 0)
  rw [haoii, hact]

private lemma coupledFinitePolicy_tail_sum_le {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hlam : 0 < lam)
    (T L₂ K₂ n₀ n₁ : ℕ) (hL₂_T : L₂ ≤ T)
    (hc0 : avgMaoiiCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n₀ + lam * avgActiveCase1 ρ n₀ =
      optimalAvgCost N rStar ρ lam)
    (hc1 : avgMaoiiCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ n₁ + lam * avgActiveCase1 ρ n₁ =
      optimalAvgCost N rStar ρ lam)
    (V : ℕ → ℝ) (K_V : ℝ) (hKV_nn : 0 ≤ K_V) (hVK : ∀ j, 0 ≤ V j ∧ V j ≤ K_V)
    (hBell : ∀ j, optimalAvgCost N rStar ρ lam + V j = maoiiSeq N p rStar j +
      min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1))) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
    let cStar := optimalAvgCost N rStar ρ lam
    let φ_cpl := coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁
    ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, feedbackStageCost φ_cpl lam t ω ∂μ ≤
      (T : ℝ) * cStar + K_V + 1 / rStar := by
  have hNe : NeZero N := ⟨by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hr1 : rStar < 1 := r_lt_one_of_three_le hN hp hr.le hpr
  intro _ μ cStar φ_cpl
  have hc_nn : 0 ≤ cStar := optimalAvgCost_nonneg hN hp hr hpr hρ₀ hρ₁ hlam
  rcases eq_or_lt_of_le hL₂_T with rfl | hL₂_lt
  · have hemp : Finset.Icc (L₂ + 1) L₂ = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hT_nn : 0 ≤ (L₂ : ℝ) * cStar := mul_nonneg (Nat.cast_nonneg _) hc_nn
    have hr_nn : 0 ≤ 1 / rStar := div_nonneg zero_le_one hr.le
    linarith
  have hc0' : avgMaoiiCase1 N p rStar ρ n₀ + lam * avgActiveCase1 ρ n₀ = cStar := by
    simpa only [show (1 - (N - 1 : ℝ) * rStar) = p by linarith] using hc0
  have hc1' : avgMaoiiCase1 N p rStar ρ n₁ + lam * avgActiveCase1 ρ n₁ = cStar := by
    simpa only [show (1 - (N - 1 : ℝ) * rStar) = p by linarith] using hc1
  have hgreedy0 := bellman_greedy_of_case1_cost_eq N hN2 hp hr hr1 hpr hρ₀ hρ₁ V K_V hVK
    hBell n₀ hc0'
  have hgreedy1 := bellman_greedy_of_case1_cost_eq N hN2 hp hr hr1 hpr hρ₀ hρ₁ V K_V hVK
    hBell n₁ hc1'
  let J : ℕ → SourceChannelSpace N → ℕ := fun s ω ↦
    s - feedbackLastReceptionTime φ_cpl (fun u ↦ sourceState N u ω)
      (fun u ↦ channelGood N u ω) s
  let act : ℕ → SourceChannelSpace N → Bool := fun s ω ↦
    φ_cpl.act s (obsFeedbackHistory φ_cpl (fun u ↦ sourceState N u ω)
      (fun u ↦ channelGood N u ω) s)
  have hstep : ∀ u, L₂ ≤ u →
      cStar + ∫ ω, V (J u ω) ∂μ =
        ∫ ω, maoiiSeq N p rStar (J u ω) ∂μ + ∫ ω, (if act (u + 1) ω then lam else 0) ∂μ +
          ∫ ω, V (J (u + 1) ω) ∂μ := fun u hu ↦ by
    refine one_step_bellman_integral_eq_of_greedy_feedback μ₀ p rStar hp hr hr1 hpr ρ hρ₀.le
      hρ₁.le lam cStar V K_V hVK hBell φ_cpl u fun h ↦ ?_
    dsimp only
    rw [coupledFinitePolicy_act_ge N ρ lam T L₂ K₂ n₀ n₁ hu h]
    set m := if (decide (foldHistPhase N (repairedPhaseStep N ρ lam T)
          (fun i : Fin (L₂ + 1) ↦ h ⟨i.1, by omega⟩) = .exploit ∧
        2 + K₂ ≤ histReceptionCount (fun i : Fin (L₂ + 1) ↦ h ⟨i.1, by omega⟩)) &&
        decide (optThreshFin N (histEstimator N h) ρ lam = n₁)) then n₁ else n₀
    have hgre : ∀ j, (m ≤ j → lam + ρ * V 0 + (1 - ρ) * V (j + 1) ≤ V (j + 1)) ∧
        (j < m → V (j + 1) ≤ lam + ρ * V 0 + (1 - ρ) * V (j + 1)) := by
      dsimp only [m]; split_ifs <;> [exact hgreedy1; exact hgreedy0]
    refine ⟨fun ht ↦ (hgre _).1 (of_decide_eq_true ht),
      fun hf ↦ (hgre _).2 (Nat.lt_of_not_ge (of_decide_eq_false hf))⟩
  have htel : ∀ d : ℕ,
      (d : ℝ) * cStar + ∫ ω, V (J L₂ ω) ∂μ =
        (∑ u ∈ Finset.Ico L₂ (L₂ + d),
          (∫ ω, maoiiSeq N p rStar (J u ω) ∂μ + ∫ ω, (if act (u + 1) ω then lam else 0) ∂μ)) +
          ∫ ω, V (J (L₂ + d) ω) ∂μ := fun d ↦ by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show L₂ + (d + 1) = (L₂ + d) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right _ _),
        Nat.cast_succ, add_mul, one_mul]
      have hs := hstep (L₂ + d) (Nat.le_add_right L₂ d)
      linarith
  have htel_T := htel (T - L₂)
  rw [show L₂ + (T - L₂) = T by omega] at htel_T
  have hV_L2_le : ∫ ω, V (J L₂ ω) ∂μ ≤ K_V :=
    (integral_mono_of_nonneg (ae_of_all μ fun _ ↦ (hVK _).1) (integrable_const K_V)
      (ae_of_all μ fun _ ↦ (hVK _).2)).trans_eq (by simp)
  have hV_T_ge : 0 ≤ ∫ ω, V (J T ω) ∂μ :=
    integral_nonneg fun _ ↦ (hVK _).1
  have hIco_le : (∑ u ∈ Finset.Ico L₂ T,
      (∫ ω, maoiiSeq N p rStar (J u ω) ∂μ + ∫ ω, (if act (u + 1) ω then lam else 0) ∂μ)) ≤
      ((T - L₂ : ℕ) : ℝ) * cStar + K_V := by
    linarith
  rw [Finset.sum_add_distrib] at hIco_le
  have hstage : ∀ t : ℕ, ∫ ω, feedbackStageCost φ_cpl lam t ω ∂μ =
      ∫ ω, maoiiSeq N p rStar (J t ω) ∂μ + ∫ ω, (if act t ω then lam else 0) ∂μ := fun t ↦
    integral_feedbackStageCost_eq_add μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le lam φ_cpl t
  have hact_shift : (∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, (if act t ω then lam else 0) ∂μ) =
      ∑ u ∈ Finset.Ico L₂ T, ∫ ω, (if act (u + 1) ω then lam else 0) ∂μ := by
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro u hu; rw [Finset.mem_Ico] at hu
      exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Nat.sub_add_cancel (by omega)]
  have hmaoii_split : (∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, maoiiSeq N p rStar (J t ω) ∂μ) +
      ∫ ω, maoiiSeq N p rStar (J L₂ ω) ∂μ =
      (∑ u ∈ Finset.Ico L₂ T, ∫ ω, maoiiSeq N p rStar (J u ω) ∂μ) +
        ∫ ω, maoiiSeq N p rStar (J T ω) ∂μ := by
    have hL : Finset.Icc L₂ T = insert L₂ (Finset.Icc (L₂ + 1) T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hR : Finset.Icc L₂ T = insert T (Finset.Ico L₂ T) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hL_not : L₂ ∉ Finset.Icc (L₂ + 1) T := by simp
    have hR_not : T ∉ Finset.Ico L₂ T := by simp
    have h1 := Finset.sum_insert (f := fun t ↦ ∫ ω, maoiiSeq N p rStar (J t ω) ∂μ) hL_not
    have h2 := Finset.sum_insert (f := fun t ↦ ∫ ω, maoiiSeq N p rStar (J t ω) ∂μ) hR_not
    rw [← hL] at h1; rw [← hR] at h2; linarith
  have hmaoii_L2_ge : 0 ≤ ∫ ω, maoiiSeq N p rStar (J L₂ ω) ∂μ :=
    integral_nonneg fun _ ↦ maoiiSeq_nonneg N hp hr.le hpr _
  have hmaoii_T_le : ∫ ω, maoiiSeq N p rStar (J T ω) ∂μ ≤ 1 / rStar :=
    (integral_mono_of_nonneg (ae_of_all μ fun _ ↦ maoiiSeq_nonneg N hp hr.le hpr _)
      (integrable_const (1 / rStar))
      (ae_of_all μ fun _ ↦ (maoiiSeq_lt_inv_r N hN2 hp hr hr1 hpr _).le)).trans_eq (by simp)
  have hsub_le : ((T - L₂ : ℕ) : ℝ) * cStar ≤ (T : ℝ) * cStar :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T L₂)) hc_nn
  calc ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, feedbackStageCost φ_cpl lam t ω ∂μ
      = (∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, maoiiSeq N p rStar (J t ω) ∂μ) +
          ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, (if act t ω then lam else 0) ∂μ := by
        simp_rw [hstage]; rw [Finset.sum_add_distrib]
    _ = (∑ u ∈ Finset.Ico L₂ T, ∫ ω, maoiiSeq N p rStar (J u ω) ∂μ) +
          (∑ u ∈ Finset.Ico L₂ T, ∫ ω, (if act (u + 1) ω then lam else 0) ∂μ) +
          ∫ ω, maoiiSeq N p rStar (J T ω) ∂μ - ∫ ω, maoiiSeq N p rStar (J L₂ ω) ∂μ := by
        rw [hact_shift]; linarith [hmaoii_split]
    _ ≤ ((T - L₂ : ℕ) : ℝ) * cStar + K_V + 1 / rStar := by linarith
    _ ≤ (T : ℝ) * cStar + K_V + 1 / rStar := by linarith

/-- **Theorem 7 (Regime 1: `r^* < r_l`)**: `repairedLearningPolicy` achieves `O(log T)` regret
whenever `3 ≤ N`, `0 < ρ < 1`, `0 < λ`, and `0 < r^* < r_l`. -/
theorem repairedLearningPolicy_regret_bound_of_lt_rLimit {N : ℕ} (hN : 3 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p)
    (hr : 0 < rStar) (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) {lam : ℝ} (hlam : 0 < lam) (hrl : rStar < rLimit N ρ lam) :
    let _ : NeZero N := ⟨by omega⟩
    ∃ K ≥ 0, ∀ T : ℕ, 2 ≤ T →
      feedbackRegret μ₀ hp hr.le hpr hρ₀.le hρ₁.le lam (repairedLearningPolicy N ρ lam) T ≤
        K * Real.log T := by
  have hNe : NeZero N := ⟨by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hr1 : rStar < 1 := r_lt_one_of_three_le hN hp hr.le hpr
  intro _
  simp only [feedbackRegret_def]
  let μ := jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
  let cStar := optimalAvgCost N rStar ρ lam
  obtain ⟨_, C₂, n₀, n₁, b', _, hC₂_nn, hb', hb'_r, hb'_rl, hc0, hc1, _, hball, _, hprop8⟩ :=
    prop8_exploit_disagreement_tail hN μ₀ hp hr hpr hρ₀ hρ₁ hlam hrl
  obtain ⟨V, K_V, hKV_nn, _, hVK, hBell⟩ :=
    avgBellman_witness_of_ne hN μ₀ hp hr hpr hρ₀ hρ₁ hlam hrl.ne
  obtain ⟨T_min, hT_min, hT_ceil⟩ := exists_horizon_ceil_mul_log_le hC₂_nn
  have hc_nn : 0 ≤ cStar := optimalAvgCost_nonneg hN hp hr hpr hρ₀ hρ₁ hlam
  let A : ℝ := C₂ * (1 / rStar + lam)
  let B : ℝ := 2 * (1 / rStar + lam) + K_V + 1 / rStar + 16 * (1 + lam)
  have hA_nn : 0 ≤ A := by positivity
  have hB_nn : 0 ≤ B := by positivity
  have hsmall : ∀ T : ℕ, 2 ≤ T → T < T_min →
      (∑ t ∈ Finset.range (T + 1),
          ∫ ω, feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω ∂μ) -
        (T : ℝ) * cStar ≤ (T_min : ℝ) * (1 / rStar + lam) := fun T _ hT_lt ↦ by
    have hsum := sum_integral_feedbackStageCost_range_le hN2 μ₀ hp hr hr1 hpr hρ₀.le hρ₁.le
      hlam.le (repairedLearningPolicy N ρ lam T) (T + 1)
    have hT_le : ((T + 1 : ℕ) : ℝ) ≤ T_min := Nat.cast_le.mpr (by omega)
    have hTc_nn : 0 ≤ (T : ℝ) * cStar := mul_nonneg (Nat.cast_nonneg _) hc_nn
    have h1 : ((T + 1 : ℕ) : ℝ) * (1 / rStar + lam) ≤ (T_min : ℝ) * (1 / rStar + lam) :=
      mul_le_mul_of_nonneg_right hT_le (by positivity)
    linarith
  have hlarge : ∀ T : ℕ, T_min ≤ T →
      (∑ t ∈ Finset.range (T + 1),
          ∫ ω, feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω ∂μ) -
        (T : ℝ) * cStar ≤ A * Real.log T + B := fun T hT_ge ↦ by
    have hT2 : 2 ≤ T := hT_min.trans hT_ge
    have hT1 : 1 ≤ T := by omega
    let L₂ := Nat.ceil (C₂ * Real.log T)
    let K₂ := Nat.ceil ((1 / b' ^ 2) * Real.log T) + 2
    let φ := repairedLearningPolicy N ρ lam T
    let φ_cpl := coupledFinitePolicy N ρ lam T L₂ K₂ n₀ n₁
    let E_good := goodExploitTrajectoryEvent N ρ lam rStar b' T L₂ K₂
    have hL₂_T : L₂ ≤ T := hT_ceil T hT_ge
    have hE_tail := ((hprop8 T hT2).2 hL₂_T).2.2.2.2.1
    have hE_meas : MeasurableSet E_good :=
      measurableSet_goodExploitTrajectoryEvent ρ lam rStar b' T L₂ K₂
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT1)
    have hL₂_ub : ((L₂ + 1 : ℕ) : ℝ) ≤ C₂ * Real.log T + 2 := by
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hC₂_nn hlog_nn)
      have : ((L₂ + 1 : ℕ) : ℝ) = (L₂ : ℝ) + 1 := by push_cast; ring
      linarith
    have hpref : ∑ t ∈ Finset.range (L₂ + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤
        (C₂ * Real.log T + 2) * (1 / rStar + lam) :=
      (sum_integral_feedbackStageCost_range_le hN2 μ₀ hp hr hr1 hpr hρ₀.le hρ₁.le hlam.le φ
        (L₂ + 1)).trans (mul_le_mul_of_nonneg_right hL₂_ub (by positivity))
    have hcpl_tail := coupledFinitePolicy_tail_sum_le hN μ₀ hp hr hpr hρ₀ hρ₁ hlam
      T L₂ K₂ n₀ n₁ hL₂_T hc0 hc1 V K_V hKV_nn hVK hBell
    have hbad_sum : ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω in E_goodᶜ, feedbackStageCost φ lam t ω ∂μ ≤
        16 * (1 + lam) := by
      have hsub : ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω in E_goodᶜ, feedbackStageCost φ lam t ω ∂μ ≤
          ∑ t ∈ Finset.range (T + 1), ∫ ω in E_goodᶜ, feedbackStageCost φ lam t ω ∂μ :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega))
          fun t _ _ ↦ setIntegral_nonneg hE_meas.compl fun ω _ ↦
            feedbackStageCost_nonneg φ hlam.le t ω
      have hbound := sum_setIntegral_feedbackStageCost_bad_le μ φ hlam.le hT1 hE_tail
      linarith
    have hsplit_t : ∀ t ∈ Finset.Icc (L₂ + 1) T,
        ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤
          ∫ ω, feedbackStageCost φ_cpl lam t ω ∂μ +
            ∫ ω in E_goodᶜ, feedbackStageCost φ lam t ω ∂μ := fun t ht ↦ by
      have ht_le : t ≤ T := (Finset.mem_Icc.mp ht).2
      have h1 := (integral_add_compl hE_meas (integrable_feedbackStageCost μ φ lam t)).symm
      have hcongr : ∫ ω in E_good, feedbackStageCost φ lam t ω ∂μ =
          ∫ ω in E_good, feedbackStageCost φ_cpl lam t ω ∂μ :=
        setIntegral_congr_fun hE_meas fun ω hω ↦
          (coupledFinitePolicy_eq_on_good hN hT1 hr hrl hb'_r hb'_rl hball hω t ht_le).2.symm
      have hle_full : ∫ ω in E_good, feedbackStageCost φ_cpl lam t ω ∂μ ≤
          ∫ ω, feedbackStageCost φ_cpl lam t ω ∂μ :=
        setIntegral_le_integral (integrable_feedbackStageCost μ φ_cpl lam t)
          (ae_of_all μ (feedbackStageCost_nonneg φ_cpl hlam.le t))
      linarith [h1, hcongr, hle_full]
    have htail_sum : ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤
        (T : ℝ) * cStar + K_V + 1 / rStar + 16 * (1 + lam) := by
      have h1 := Finset.sum_le_sum hsplit_t
      rw [Finset.sum_add_distrib] at h1
      linarith [h1, hcpl_tail, hbad_sum]
    have hrange_split : ∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ =
        (∑ t ∈ Finset.range (L₂ + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ) +
          ∑ t ∈ Finset.Icc (L₂ + 1) T, ∫ ω, feedbackStageCost φ lam t ω ∂μ := by
      have hunion : Finset.range (T + 1) = Finset.range (L₂ + 1) ∪ Finset.Icc (L₂ + 1) T := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (L₂ + 1)) (Finset.Icc (L₂ + 1) T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
      rw [hunion, Finset.sum_union hdisj]
    have hA_eq : (C₂ * Real.log T + 2) * (1 / rStar + lam) + K_V + 1 / rStar + 16 * (1 + lam) =
        A * Real.log T + B := by dsimp [A, B]; ring
    linarith [hrange_split, hpref, htail_sum, hA_eq]
  obtain ⟨K, hK_nn, hK⟩ := regret_from_log_linear_bound (cStar := 1 / rStar + lam) hA_nn hB_nn
    hT_min hsmall hlarge
  exact ⟨K, hK_nn, hK⟩

end FiniteThresholdRegret

end Papers.arxiv_2210_09681

end
