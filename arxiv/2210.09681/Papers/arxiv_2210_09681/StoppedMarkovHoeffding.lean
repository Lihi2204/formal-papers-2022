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

public import Papers.arxiv_2210_09681.LearningAlgorithm
public import TauCeti.Probability.MarkovChain.Filtered.Basic

import TauCeti.Probability.MarkovChain.Filtered.StrongMarkov

/-!
# Stopped-Markov Concentration for Online Threshold Learning

Proves the Markov property of `sourceState` relative to `sourceChannelFiltration`, defines
`stoppedReceptionTime`, `stoppedSampleFiltration`, and `stoppedSampleSeq`, proves Lemma 3
(`learning_estimator_hoeffding`) and Corollary 1 (`learning_goodEstimatorEvent_prob_ge`) via the
strong Markov property of `TauCeti.Probability.IsMarkovChain`, establishes `t_k < ∞` a.e. under
`repairedExploreContinuation`, and proves sample-by-sample agreement `histEstimator_eq_rHat` for
Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`).

## Main declarations

- **Strong Markov & stopped reception times**:
  `isMarkovChain_sourceState_sourceChannelFiltration`, `stoppedReceptionTime`,
  `feedbackReceptionCount_mono`, `feedbackReceptionCount_le_self`,
  `stoppedReceptionTime_le_coe_iff`, `isStoppingTime_stoppedReceptionTime`,
  `stoppedReceptionTime_mono`, `stoppedReceptionTime_add_one_le_succ`,
  `stoppedSampleFiltration`, `stoppedSampleSeq`,
  `stronglyMeasurable_stoppedSampleSeq`, `stoppedSampleSeq_mem_Icc`, `condExp_stoppedSampleSeq`.
- **Lemma 3 & Corollary 1**:
  `learning_estimator_hoeffding`, `learning_goodEstimatorEvent_prob_ge`.
- **Exploratory continuation & sample agreement**:
  `repairedExploreContinuation`, `ae_ne_top_stoppedReceptionTime_repairedExploreContinuation`,
  `histEstimator_eq_rHat`, `obsFeedbackHistory_repairedLearningPolicy_eq_continuation`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

section StoppedMarkovHoeffding

/-- Under `jointMeasure N μ₀ p r ...`, the coordinate process `ω ↦ ω.1 t` is a homogeneous
Markov chain with transition kernel `sourceKernel N p r ...` relative to the joint
source-channel filtration `sourceChannelFiltration N`. -/
theorem isMarkovChain_sourceState_sourceChannelFiltration (N : ℕ) [NeZero N]
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    TauCeti.Probability.IsMarkovChain (sourceChannelFiltration N) (sourceState N)
      (sourceKernel N p r hp hr hpr) (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁) := by
  classical
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let κ := sourceKernel N p r hp hr hpr
  refine ⟨fun t ↦ measurable_sourceState_filtration le_rfl, fun n f hf ⟨C, hC⟩ ↦ ?_⟩
  have hf_int : Integrable (fun ω ↦ f (sourceState N (n + 1) ω)) μ :=
    ⟨(hf.comp (measurable_sourceState N (n + 1))).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ hC (sourceState N (n + 1) ω))⟩
  have hg_sm : StronglyMeasurable[sourceChannelFiltration N n]
      (fun ω ↦ ∫ y, f y ∂κ (sourceState N n ω)) :=
    hf.stronglyMeasurable.integral_kernel.comp_measurable (measurable_sourceState_filtration le_rfl)
  have hg_int : Integrable (fun ω ↦ ∫ y, f y ∂κ (sourceState N n ω)) μ :=
    ⟨(hg_sm.mono ((sourceChannelFiltration N).le n)).aestronglyMeasurable,
      .of_bounded (Eventually.of_forall fun ω ↦ by
        simpa using norm_integral_le_of_norm_le_const (μ := κ (sourceState N n ω))
          (Eventually.of_forall hC))⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((sourceChannelFiltration N).le n) hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun A hA _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  have hA' : MeasurableSet[MeasurableSpace.comap (prefixJoint N n) inferInstance] A := by
    rw [← sourceChannelFiltration_apply]; exact hA
  obtain ⟨S, -, rfl⟩ := hA'
  let F := (Finset.univ : Finset ((Fin (n + 1) → Fin N) × (Fin (n + 1) → Bool))).filter (· ∈ S)
  let atom : (Fin (n + 1) → Fin N) × (Fin (n + 1) → Bool) → Set (SourceChannelSpace N) :=
    fun q ↦ {X | (fun i : Fin (n + 1) ↦ X i.1) = q.1} ×ˢ
      {c | (fun i : Fin (n + 1) ↦ c i.1) = q.2}
  have hatom_meas : ∀ q, MeasurableSet (atom q) := fun q ↦
    ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton q.1)).prod
      ((measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1) (measurableSet_singleton q.2))
  have hdisj : Set.PairwiseDisjoint (F : Set _) atom := fun q₁ _ q₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hdecomp : prefixJoint N n ⁻¹' S = ⋃ q ∈ F, atom q := by
    ext ⟨X, c⟩
    simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, F,
      atom, Set.mem_prod, Set.mem_ofPred_eq, prefixJoint_apply]
    exact ⟨fun h ↦ ⟨_, h, rfl, rfl⟩, fun ⟨_, hS, h1, h2⟩ ↦ h1 ▸ h2 ▸ hS⟩
  rw [hdecomp, integral_biUnion_finset F (fun q _ ↦ hatom_meas q) hdisj
      (fun _ _ ↦ hg_int.integrableOn),
    integral_biUnion_finset F (fun q _ ↦ hatom_meas q) hdisj (fun _ _ ↦ hf_int.integrableOn)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  let xLast := q.1 (Fin.last n)
  have hL_const : Set.EqOn (fun ω ↦ ∫ y, f y ∂κ (sourceState N n ω))
      (fun _ ↦ ∫ y, f y ∂κ xLast) (atom q) := fun ω hω ↦ by
    have hxn : sourceState N n ω = xLast := by
      simpa [sourceState_apply, xLast, Fin.last] using congrFun hω.1 ⟨n, Nat.lt_succ_self n⟩
    dsimp only; rw [hxn]
  rw [setIntegral_congr_fun (hatom_meas q) hL_const, setIntegral_const, smul_eq_mul]
  let sub : Fin N → Set (SourceChannelSpace N) :=
    fun y ↦ atom q ∩ {ω | sourceState N (n + 1) ω = y}
  have hsub_meas : ∀ y, MeasurableSet (sub y) := fun y ↦
    (hatom_meas q).inter ((measurable_sourceState N (n + 1)) (measurableSet_singleton y))
  have hsub_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin N)) sub := fun y₁ _ y₂ _ hne ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
  have hatom_split : atom q = ⋃ y ∈ (Finset.univ : Finset (Fin N)), sub y := by
    ext ω; simp [sub]
  have hsub_real : ∀ y : Fin N, μ.real (sub y) = μ.real (atom q) * (κ xLast).real {y} := fun y ↦ by
    let u : Fin (n + 2) → Fin N := Fin.snoc q.1 y
    have hpre_eq : {X : ℕ → Fin N | (fun i : Fin (n + 1) ↦ X i.1) = q.1} ∩ {X | X (n + 1) = y} =
        {X : ℕ → Fin N | (fun i : Fin (n + 2) ↦ X i.1) = u} := by
      ext X; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, funext_iff, u]
      refine ⟨fun ⟨hq, hy⟩ i ↦ Fin.lastCases (by simpa using hy) (fun j ↦ by simpa using hq j) i,
        fun hu ↦ ⟨fun j ↦ by simpa [Fin.snoc_castSucc] using hu j.castSucc,
          by simpa [Fin.snoc_last] using hu (Fin.last (n + 1))⟩⟩
    have hprod_sub : sub y =
        {X : ℕ → Fin N | (fun i : Fin (n + 2) ↦ X i.1) = u} ×ˢ
          {c : ℕ → Bool | (fun i : Fin (n + 1) ↦ c i.1) = q.2} := by
      rw [← hpre_eq]; ext ⟨X, c⟩; simp only [sub, atom, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_ofPred_eq, sourceState_apply]; tauto
    have hmark_sub : TauCeti.Probability.markovChainLaw μ₀ κ
        {X : ℕ → Fin N | (fun i : Fin (n + 2) ↦ X i.1) = u} =
        TauCeti.Probability.markovChainLaw μ₀ κ
          {X : ℕ → Fin N | (fun i : Fin (n + 1) ↦ X i.1) = q.1} * κ xLast {y} := by
      have hsingle : ∀ (m : ℕ) (w : Fin (m + 1) → Fin N),
          TauCeti.Probability.markovChainLaw μ₀ κ {X | (fun i : Fin (m + 1) ↦ X i.1) = w} =
            μ₀ {w 0} * ∏ i : Fin m, κ (w i.castSucc) {w i.succ} := fun m w ↦ by
        rw [show {X : ℕ → Fin N | (fun i : Fin (m + 1) ↦ X i.1) = w} =
            (fun (X : ℕ → Fin N) (i : Fin (m + 1)) ↦ X i.1) ⁻¹' {w} by ext; simp,
          ← Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1)
            (measurableSet_singleton w),
          TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton]
      rw [hsingle (n + 1) u, hsingle n q.1, Fin.prod_univ_castSucc]
      have hu0 : u 0 = q.1 0 := by simp [u]
      have hulast : u (Fin.last n).succ = y := by simp [u]
      have hupair : ∀ i : Fin n, κ (u i.castSucc.castSucc) {u i.castSucc.succ} =
          κ (q.1 i.castSucc) {q.1 i.succ} := fun i ↦ by
        have h1 : u i.castSucc.castSucc = q.1 i.castSucc := by simp [u]
        have h2 : u i.castSucc.succ = q.1 i.succ := by
          have : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
          rw [this]; dsimp only [u]; rw [Fin.snoc_castSucc]
        rw [h1, h2]
      have hulast_cast : u (Fin.last n).castSucc = xLast := by simp [u, xLast]
      simp_rw [hupair]; rw [hu0, hulast, hulast_cast, mul_assoc]
    have hmeas_eq : μ (sub y) = μ (atom q) * κ xLast {y} := by
      rw [hprod_sub]; dsimp only [μ, atom]; rw [jointMeasure_def, Measure.prod_prod,
        Measure.prod_prod, hmark_sub, mul_right_comm]
    rw [measureReal_def, measureReal_def, measureReal_def, hmeas_eq, ENNReal.toReal_mul]
  have hf_int_κ : Integrable f (κ xLast) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun y ↦ hC y)
  calc μ.real (atom q) * ∫ y, f y ∂κ xLast
      = μ.real (atom q) * ∑ y : Fin N, (κ xLast).real {y} * f y := by
          congr 1; rw [integral_fintype (μ := κ xLast) (f := f) hf_int_κ]
          exact Finset.sum_congr rfl fun y _ ↦ by rw [smul_eq_mul]
    _ = ∑ y : Fin N, μ.real (sub y) * f y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ by
            rw [hsub_real y, mul_assoc]
    _ = ∑ y : Fin N, ∫ ω in sub y, f (sourceState N (n + 1) ω) ∂μ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          have hconst : Set.EqOn (fun ω ↦ f (sourceState N (n + 1) ω)) (fun _ ↦ f y) (sub y) :=
            fun ω hω ↦ congrArg f hω.2
          rw [setIntegral_congr_fun (hsub_meas y) hconst, setIntegral_const, smul_eq_mul]
    _ = ∫ ω in atom q, f (sourceState N (n + 1) ω) ∂μ := by
          rw [hatom_split]; exact (integral_biUnion_finset Finset.univ (fun y _ ↦ hsub_meas y)
            hsub_disj (fun _ _ ↦ hf_int.integrableOn)).symm

/-- `k`-th reception timestamp `t_k ≥ 1` (`WithTop ℕ`) at slots `s ≥ 1` under `φ` (with `t_0 = 0`).
-/
def stoppedReceptionTime {N : ℕ} (φ : FeedbackCausalPolicy N) (k : ℕ)
    (ω : SourceChannelSpace N) : WithTop ℕ := by
  classical
  exact if h : ∃ s : ℕ, k ≤ feedbackReceptionCount φ ω.1 ω.2 s then (Nat.find h : WithTop ℕ) else ⊤

theorem stoppedReceptionTime_zero {N : ℕ} (φ : FeedbackCausalPolicy N)
    (ω : SourceChannelSpace N) : stoppedReceptionTime φ 0 ω = 0 := by
  classical
  have hex : ∃ s : ℕ, 0 ≤ feedbackReceptionCount φ ω.1 ω.2 s := ⟨0, Nat.zero_le _⟩
  rw [stoppedReceptionTime, dite_eq_left hex]
  simp [Nat.find_eq_zero]

theorem feedbackReceptionCount_mono {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) {s t : ℕ} (hst : s ≤ t) :
    feedbackReceptionCount φ X c s ≤ feedbackReceptionCount φ X c t := by
  induction t with
  | zero => exact (Nat.le_zero.mp hst) ▸ le_rfl
  | succ t ih =>
    obtain rfl | hlt := Nat.eq_or_lt_of_le hst
    · rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt)).trans (by rw [feedbackReceptionCount_succ]; omega)

theorem feedbackReceptionCount_le_self {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) : feedbackReceptionCount φ X c t ≤ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [feedbackReceptionCount_succ]; split_ifs <;> omega

theorem stoppedReceptionTime_le_coe_iff {N : ℕ} (φ : FeedbackCausalPolicy N) (k t : ℕ)
    (ω : SourceChannelSpace N) :
    stoppedReceptionTime φ k ω ≤ (t : WithTop ℕ) ↔
      k ≤ feedbackReceptionCount φ ω.1 ω.2 t := by
  classical
  constructor
  · intro h
    by_cases hex : ∃ s : ℕ, k ≤ feedbackReceptionCount φ ω.1 ω.2 s
    · rw [stoppedReceptionTime, dite_eq_left hex] at h
      exact (Nat.find_spec hex).trans (feedbackReceptionCount_mono φ ω.1 ω.2
        (WithTop.coe_le_coe.mp h))
    · rw [stoppedReceptionTime, dite_eq_right hex] at h; exact absurd h (by simp)
  · intro h
    have hex : ∃ s : ℕ, k ≤ feedbackReceptionCount φ ω.1 ω.2 s := ⟨t, h⟩
    rw [stoppedReceptionTime, dite_eq_left hex]
    exact WithTop.coe_le_coe.mpr (Nat.find_min' hex h)

theorem isStoppingTime_stoppedReceptionTime {N : ℕ} (φ : FeedbackCausalPolicy N) (k : ℕ) :
    IsStoppingTime (sourceChannelFiltration N) (stoppedReceptionTime φ k) := by
  intro t
  let P : SourceChannelSpace N → Bool := fun ω ↦ decide (k ≤ ∑ s ∈ Finset.Icc 1 t,
    if (obsFeedbackOutcome φ (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) s).isSome
    then 1 else 0)
  have hset : {ω : SourceChannelSpace N | stoppedReceptionTime φ k ω ≤ (t : WithTop ℕ)} =
      P ⁻¹' {true} := Set.ext fun ω ↦ by
    change stoppedReceptionTime φ k ω ≤ (t : WithTop ℕ) ↔ P ω = true
    rw [stoppedReceptionTime_le_coe_iff, feedbackReceptionCount_def, decide_eq_true_eq]
    rfl
  change MeasurableSet[sourceChannelFiltration N t]
    {ω : SourceChannelSpace N | stoppedReceptionTime φ k ω ≤ (t : WithTop ℕ)}
  rw [hset]
  exact (Measurable.of_discrete.comp
    (Finset.measurable_fun_sum (Finset.Icc 1 t) fun s hs ↦
      Measurable.ite
        ((measurable_obsFeedbackOutcome_isSome φ (Finset.mem_Icc.mp hs).2)
          (measurableSet_singleton true))
        measurable_const measurable_const)) (measurableSet_singleton true)

theorem stoppedReceptionTime_mono {N : ℕ} (φ : FeedbackCausalPolicy N) {j k : ℕ} (hjk : j ≤ k)
    (ω : SourceChannelSpace N) : stoppedReceptionTime φ j ω ≤ stoppedReceptionTime φ k ω := by
  rcases h : stoppedReceptionTime φ k ω with _ | t
  · exact le_top
  · have ht := (stoppedReceptionTime_le_coe_iff φ k t ω).mp h.le
    exact (stoppedReceptionTime_le_coe_iff φ j t ω).mpr (hjk.trans ht)

theorem stoppedReceptionTime_add_one_le_succ {N : ℕ} (φ : FeedbackCausalPolicy N) (k : ℕ)
    (ω : SourceChannelSpace N) :
    stoppedReceptionTime φ k ω + 1 ≤ stoppedReceptionTime φ (k + 1) ω := by
  by_cases htop : stoppedReceptionTime φ (k + 1) ω = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨t, ht_eq⟩ := WithTop.ne_top_iff_exists.mp htop
    have ht : k + 1 ≤ feedbackReceptionCount φ ω.1 ω.2 t :=
      (stoppedReceptionTime_le_coe_iff φ (k + 1) t ω).mp ht_eq.symm.le
    cases t with
    | zero => simp at ht
    | succ s =>
      have hs : k ≤ feedbackReceptionCount φ ω.1 ω.2 s := by
        rw [feedbackReceptionCount_succ] at ht; split_ifs at ht <;> omega
      have hle := (stoppedReceptionTime_le_coe_iff φ k s ω).mpr hs
      rw [← ht_eq]
      calc stoppedReceptionTime φ k ω + 1
          ≤ (s : WithTop ℕ) + (1 : WithTop ℕ) := add_le_add hle le_rfl
        _ = ((s + 1 : ℕ) : WithTop ℕ) := by norm_cast

/-- Stopped sample filtration `ℱ_k = σ(t_{k+1})` (`k ≥ 0`) indexing transitions
`p(t_1), p(t_2), …` received at `t_2, t_3, …`. -/
def stoppedSampleFiltration {N : ℕ} (φ : FeedbackCausalPolicy N) :
    Filtration ℕ (inferInstance : MeasurableSpace (SourceChannelSpace N)) where
  seq k := (isStoppingTime_stoppedReceptionTime φ (k + 1)).measurableSpace
  mono' _ _ hjk := IsStoppingTime.measurableSpace_mono
    (isStoppingTime_stoppedReceptionTime φ _) (isStoppingTime_stoppedReceptionTime φ _)
    (stoppedReceptionTime_mono φ (Nat.add_le_add_right hjk 1))
  le' _ := (isStoppingTime_stoppedReceptionTime φ _).measurableSpace_le

/-- `k`-th stopped transition indicator `S k ω = 1_{X(t_{k+1} + 1) ≠ X(t_{k+1})}` when `t_{k+1} ≠ ⊤`
(defaulting to `0` if `t_{k+1} = ⊤`). -/
def stoppedSampleSeq {N : ℕ} (φ : FeedbackCausalPolicy N) (k : ℕ)
    (ω : SourceChannelSpace N) : ℝ :=
  if stoppedReceptionTime φ (k + 1) ω ≠ ⊤ then
    if stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1) + 1) ω ≠
       stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1)) ω
    then 1 else 0
  else 0

theorem stronglyMeasurable_stoppedSampleSeq {N : ℕ} (φ : FeedbackCausalPolicy N) (k : ℕ) :
    StronglyMeasurable[(stoppedSampleFiltration φ) (k + 1)] (stoppedSampleSeq φ k) := by
  have hτk := isStoppingTime_stoppedReceptionTime φ (k + 1)
  have hτk1 := isStoppingTime_stoppedReceptionTime φ (k + 1 + 1)
  have hτ_succ :
      IsStoppingTime (sourceChannelFiltration N) (stoppedReceptionTime φ (k + 1) + 1) :=
    hτk.add_const' 1
  have hle_k : hτk.measurableSpace ≤ hτk1.measurableSpace :=
    IsStoppingTime.measurableSpace_mono hτk hτk1
      (stoppedReceptionTime_mono φ (Nat.le_succ (k + 1)))
  have hle_succ : hτ_succ.measurableSpace ≤ hτk1.measurableSpace :=
    IsStoppingTime.measurableSpace_mono hτ_succ hτk1
      (stoppedReceptionTime_add_one_le_succ φ (k + 1))
  have hadapt : Adapted (sourceChannelFiltration N) (sourceState N) :=
    fun _ ↦ measurable_sourceState_filtration le_rfl
  have hm1 : Measurable[(stoppedSampleFiltration φ) (k + 1)]
      (stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1) + 1)) :=
    (hadapt.measurable_stoppedValue hτ_succ).mono hle_succ le_rfl
  have hm0 : Measurable[(stoppedSampleFiltration φ) (k + 1)]
      (stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1))) :=
    (hadapt.measurable_stoppedValue hτk).mono hle_k le_rfl
  have hne : MeasurableSet[(stoppedSampleFiltration φ) (k + 1)]
      {ω | stoppedReceptionTime φ (k + 1) ω ≠ ⊤} :=
    hle_k _ ((hτk.measurable (measurableSet_singleton ⊤)).compl)
  have hdiff : MeasurableSet[(stoppedSampleFiltration φ) (k + 1)]
      {ω | stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1) + 1) ω ≠
           stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1)) ω} :=
    ((hm1.prodMk hm0) (measurableSet_diagonal : MeasurableSet (Set.diagonal (Fin N)))).compl
  exact ((stronglyMeasurable_const.ite hdiff stronglyMeasurable_const).ite hne
    stronglyMeasurable_const)

theorem stoppedSampleSeq_mem_Icc {N : ℕ} (φ : FeedbackCausalPolicy N) (k : ℕ)
    (ω : SourceChannelSpace N) : stoppedSampleSeq φ k ω ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp [stoppedSampleSeq]; split_ifs <;> simp

theorem condExp_stoppedSampleSeq {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : FeedbackCausalPolicy N) (k : ℕ)
    (hfin : ∀ᵐ ω ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁),
      stoppedReceptionTime φ (k + 1) ω ≠ ⊤) :
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁)[stoppedSampleSeq φ k |
        (stoppedSampleFiltration φ) k] =ᵐ[jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁]
      fun _ ↦ (N - 1 : ℝ) * r := by
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
  let κ := sourceKernel N p r hp hr hpr
  let τ := stoppedReceptionTime φ (k + 1)
  let hτ := isStoppingTime_stoppedReceptionTime φ (k + 1)
  have hMC := isMarkovChain_sourceState_sourceChannelFiltration N μ₀ hp hr hpr hρ₀ hρ₁
  let B : Set (ℕ → Fin N) := {w | w 1 ≠ w 0}
  have hB : MeasurableSet B := by
    rw [show B = ((fun w : ℕ → Fin N ↦ (w 1, w 0)) ⁻¹' Set.diagonal (Fin N))ᶜ by
      ext w; simp [B]]
    exact (((measurable_pi_apply 1).prodMk (measurable_pi_apply 0))
      (measurableSet_diagonal : MeasurableSet (Set.diagonal (Fin N)))).compl
  have hce := hMC.condExp_indicator_stoppedValue_processShift hτ hB
  have hS_eq : ({ω | τ ω ≠ ⊤} ∩
      stoppedValue (TauCeti.Probability.processShift (sourceState N)) τ ⁻¹' B).indicator
        (fun _ ↦ (1 : ℝ)) =ᵐ[μ] stoppedSampleSeq φ k := by
    refine hfin.mono fun ω hω ↦ ?_
    obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : WithTop ℕ) = τ ω := WithTop.ne_top_iff_exists.mp hω
    have ht' : τ ω = t := ht.symm
    have ht1 : (τ + 1) ω = ((t + 1 : ℕ) : WithTop ℕ) := by
      change τ ω + 1 = _; rw [ht']; norm_cast
    have hshift : stoppedValue (TauCeti.Probability.processShift (sourceState N)) τ ω ∈ B ↔
        stoppedValue (sourceState N) (τ + 1) ω ≠ stoppedValue (sourceState N) τ ω := by
      simp only [B, Set.mem_ofPred_eq, stoppedValue, ht', ht1, WithTop.untopA]
      simp only [TauCeti.Probability.processShift_apply]; rfl
    by_cases hne : stoppedValue (sourceState N) (τ + 1) ω ≠ stoppedValue (sourceState N) τ ω
    · rw [Set.indicator_of_mem (Set.mem_inter hω (Set.mem_preimage.mpr (hshift.mpr hne)))]
      simp [stoppedSampleSeq, τ, hω, hne]
    · rw [Set.indicator_of_notMem (s := {ω | τ ω ≠ ⊤} ∩
          stoppedValue (TauCeti.Probability.processShift (sourceState N)) τ ⁻¹' B) fun hmem ↦
          hne (hshift.mp (Set.mem_preimage.mp hmem.2))]
      simp [stoppedSampleSeq, τ, hω, hne]
  have hker : ∀ x : Fin N, (κ.markovChainKernel x).real B = (N - 1 : ℝ) * r := fun x ↦ by
    have hmk : κ.markovChainKernel x =
        TauCeti.Probability.markovChainLaw (Measure.dirac x) κ :=
      ProbabilityTheory.Kernel.markovChainKernel_apply κ x
    rw [hmk, measureReal_def]
    have hae0 : ∀ᵐ w ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ), w 0 = x :=
      TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero κ x
    have hset_ae : (B : Set (ℕ → Fin N)) =ᵐ[TauCeti.Probability.markovChainLaw (Measure.dirac x) κ]
        {w | w 1 ≠ x} := by
      filter_upwards [hae0] with w hw0; simp [B, hw0]
    rw [measure_congr hset_ae,
      show {w : ℕ → Fin N | w 1 ≠ x} = (fun w : ℕ → Fin N ↦ w 1) ⁻¹' ({x}ᶜ) from rfl,
      ← Measure.map_apply (measurable_pi_apply 1) (measurableSet_singleton x).compl,
      Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable,
      sourceKernel_apply_compl_singleton]
    simp only [↓reduceIte, ENNReal.toReal_ofReal (sub_nonneg.mpr (le_one_of_sum_eq_one N hr hpr))]
    linarith [hpr]
  refine (condExp_congr_ae hS_eq.symm).trans (hce.trans (hfin.mono fun ω hω ↦ ?_))
  rw [Set.indicator_of_mem hω, hker]

/-- **Lemma 3 (`learning_estimator_hoeffding`)**: Stopped-Markov Hoeffding tail inequality for
any feedback policy whose first `m` receptions occur almost surely in finite time. -/
theorem learning_estimator_hoeffding {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : FeedbackCausalPolicy N) (hfin : ∀ k : ℕ,
      ∀ᵐ ω ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁), stoppedReceptionTime φ (k + 1) ω ≠ ⊤)
    {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).real
        {ω | ε / Real.sqrt m < |rHat N (stoppedSampleSeq φ) m ω - r|} ≤
      2 * Real.exp (-2 * (N - 1 : ℝ) ^ 2 * ε ^ 2) :=
  hoeffding_estimator_tail (stoppedSampleFiltration φ) hN
    (stronglyMeasurable_stoppedSampleSeq φ)
    (fun k ↦ ae_of_all _ (stoppedSampleSeq_mem_Icc φ k))
    (fun k ↦ condExp_stoppedSampleSeq μ₀ hp hr hpr hρ₀ hρ₁ φ k (hfin k)) hm hε

/-- **Corollary 1 (`learning_goodEstimatorEvent_prob_ge`)**: `P(G(T)) ≥ 1 - 2 / T` for the stopped
transition estimator event `goodEstimatorEvent N (stoppedSampleSeq φ) r T`. -/
theorem learning_goodEstimatorEvent_prob_ge {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (φ : FeedbackCausalPolicy N) (hfin : ∀ k : ℕ,
      ∀ᵐ ω ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁), stoppedReceptionTime φ (k + 1) ω ≠ ⊤)
    {T : ℕ} (hT : 1 ≤ T) :
    1 - 2 / (T : ℝ) ≤
      (jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁).real
        (goodEstimatorEvent N (stoppedSampleSeq φ) r T) :=
  goodEstimatorEvent_measureReal_ge (stoppedSampleFiltration φ) hN
    (stronglyMeasurable_stoppedSampleSeq φ)
    (fun k ↦ ae_of_all _ (stoppedSampleSeq_mem_Icc φ k))
    (fun k ↦ condExp_stoppedSampleSeq μ₀ hp hr hpr hρ₀ hρ₁ φ k (hfin k)) hT

/-- Auxiliary exploratory continuation agreeing with `repairedLearningPolicy` on all non-`.infinite`
states (`explore0`, `explore1`, `exploit`) while continuing to sample with threshold `0` once
`.infinite` is reached (or after `T` samples), guaranteeing `t_k < ∞` a.e. whenever `ρ > 0`. -/
def repairedExploreContinuation (N : ℕ) (ρ lam : ℝ) (T : ℕ) : FeedbackCausalPolicy N where
  act
    | 0, _ => true
    | s + 1, hist =>
      let ph := foldHistPhase N (repairedPhaseStep N ρ lam T) hist
      if T ≤ histSampleCount hist then true
      else match ph with
      | .infinite => true
      | _ => decide (learningCurrentThreshold N ρ lam ph (histEstimator N hist) ≤
          ((s - histLastReception s hist : ℕ) : WithTop ℕ))

@[simp] theorem repairedExploreContinuation_act_zero (N : ℕ) (ρ lam : ℝ) (T : ℕ)
    (hist : Fin 0 → Option (Fin N × Bool)) :
    (repairedExploreContinuation N ρ lam T).act 0 hist = true := by rfl

@[simp] theorem repairedExploreContinuation_act_succ (N : ℕ) (ρ lam : ℝ) (T s : ℕ)
    (hist : Fin (s + 1) → Option (Fin N × Bool)) :
    (repairedExploreContinuation N ρ lam T).act (s + 1) hist =
      let ph := foldHistPhase N (repairedPhaseStep N ρ lam T) hist
      if T ≤ histSampleCount hist then true
      else match ph with
      | .infinite => true
      | _ => decide (learningCurrentThreshold N ρ lam ph (histEstimator N hist) ≤
          ((s - histLastReception s hist : ℕ) : WithTop ℕ)) := by rfl

private lemma eventually_channelGood_after {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ ≤ 1) (t₀ : ℕ) :
    ∀ᵐ ω ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁), ∃ s ≥ t₀, channelGood N s ω = true := by
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁
  have hind : iIndepFun (channelGood N) μ := by
    let _ := μ₀; exact iIndepFun_channelGood (N := N) (μ₀ := μ₀) (p := p) (r := r)
      (hp := hp) (hr := hr) (hpr := hpr) (ρ := ρ) (hρ₀ := hρ₀.le) (hρ₁ := hρ₁)
  have hlaw : ∀ s, HasLaw (channelGood N s) (bernoulliMeasure true false ⟨ρ, hρ₀.le, hρ₁⟩) μ :=
    hasLaw_channelGood_jointMeasure μ₀ hp hr hpr hρ₀.le hρ₁
  have hprob : ∀ n : ℕ, μ {ω | ∀ j ∈ Finset.Ico t₀ (t₀ + n), channelGood N j ω = false} =
      ENNReal.ofReal ((1 - ρ) ^ n) := by
    intro n
    have heq : {ω : SourceChannelSpace N | ∀ j ∈ Finset.Ico t₀ (t₀ + n),
        channelGood N j ω = false} =
        ⋂ j ∈ Finset.Ico t₀ (t₀ + n), channelGood N j ⁻¹' {false} := by
      ext ω; simp
    rw [heq, (iIndepFun_iff_measure_inter_preimage_eq_mul.mp hind) _
      (fun _ _ ↦ measurableSet_singleton false)]
    have hterm : ∀ j, μ (channelGood N j ⁻¹' {false}) = ENNReal.ofReal (1 - ρ) := fun j ↦ by
      rw [show channelGood N j ⁻¹' {false} = Set.univ ×ˢ {c : ℕ → Bool | c j = false} by
          ext ω; simp [channelGood_apply]]
      dsimp only [μ]
      rw [jointMeasure_def, Measure.prod_prod, measure_univ, one_mul,
        channelMeasure_singleton_false ρ hρ₀.le hρ₁ j]
    simp_rw [hterm, Finset.prod_const, Nat.card_Ico, show t₀ + n - t₀ = n by omega,
      ← ENNReal.ofReal_pow (sub_nonneg.mpr hρ₁)]
  have hnull : μ {ω | ∀ s ≥ t₀, channelGood N s ω = false} = 0 := by
    have hsub : ∀ n : ℕ, {ω : SourceChannelSpace N | ∀ s ≥ t₀, channelGood N s ω = false} ⊆
        {ω | ∀ j ∈ Finset.Ico t₀ (t₀ + n), channelGood N j ω = false} :=
      fun n ω h j hj ↦ h j (Finset.mem_Ico.mp hj).1
    have hle : ∀ n : ℕ, μ {ω | ∀ s ≥ t₀, channelGood N s ω = false} ≤
        ENNReal.ofReal ((1 - ρ) ^ n) := fun n ↦ (measure_mono (hsub n)).trans_eq (hprob n)
    have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((1 - ρ) ^ n)) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hρ₁) (by linarith))
    exact le_bot_iff.mp (ge_of_tendsto htend (Eventually.of_forall hle))
  rw [ae_iff]; convert hnull using 2; ext ω; simp

private lemma repairedExploreContinuation_act_bound {N : ℕ} (hN : 3 ≤ N) (ρ lam : ℝ) (T : ℕ) :
    ∃ M : ℕ, ∀ (s : ℕ) (hist : Fin (s + 1) → Option (Fin N × Bool)),
      M ≤ s - histLastReception s hist →
        (repairedExploreContinuation N ρ lam T).act (s + 1) hist = true := by
  classical
  have hN2 : 2 ≤ N := by omega
  let S : Finset (ℕ × ℕ) := (Finset.Icc 1 T) ×ˢ (Finset.range (T + 1))
  let val : ℕ × ℕ → ℕ := fun ⟨m, a⟩ ↦
    let r := (a : ℝ) / ((N - 1 : ℝ) * (m : ℝ))
    if 0 < r ∧ r < rLimit N ρ lam then optThreshFin N r ρ lam else 0
  let M := S.sup val
  refine ⟨M, fun s hist hgap ↦ ?_⟩
  simp only [repairedExploreContinuation]
  split_ifs with hT
  · rfl
  · cases hph : foldHistPhase N (repairedPhaseStep N ρ lam T) hist
    · rw [learningCurrentThreshold_def]
      exact decide_eq_true (WithTop.coe_le_coe.mpr (Nat.zero_le _))
    · rw [learningCurrentThreshold_def]
      exact decide_eq_true (WithTop.coe_le_coe.mpr (Nat.zero_le _))
    · rw [learningCurrentThreshold_def]
      split_ifs with hr_cond
      · have hm_pos : 1 ≤ histSampleCount hist := by
          by_contra hm0; push Not at hm0
          have : histSampleCount hist = 0 := by omega
          simp [histEstimator_def, this] at hr_cond
        have ha_nat : ∃ a : ℕ, a ≤ histSampleCount hist ∧
            histSampleSum hist = (a : ℝ) := by
          let a := ∑ i : Fin (s + 1), if isSampleSlot hist i then
            match hist i with | some (_, true) => 1 | _ => 0 else 0
          refine ⟨a, ?_, ?_⟩
          · rw [← count_isSampleSlot_eq hist]; refine Finset.sum_le_sum fun i _ ↦ ?_
            split_ifs
            · rcases hist i with _ | ⟨_, b⟩ <;> [simp; cases b <;> simp]
            · exact le_rfl
          · rw [histSampleSum_def, Nat.cast_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            split_ifs
            · rcases hist i with _ | ⟨_, b⟩ <;> [norm_num; cases b <;> norm_num]
            · norm_num
        obtain ⟨a, ha_le, ha_eq⟩ := ha_nat
        have hmem : (histSampleCount hist, a) ∈ S :=
          Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, by omega⟩,
            Finset.mem_range.mpr (by omega)⟩
        have hle_M : optThreshFin N (histEstimator N hist) ρ lam ≤ M := by
          have hv : val (histSampleCount hist, a) =
              optThreshFin N (histEstimator N hist) ρ lam := by
            have hest : histEstimator N hist =
                (a : ℝ) / ((N - 1 : ℝ) * (histSampleCount hist : ℝ)) := by
              rw [histEstimator_def, ha_eq]
            dsimp [val]; rw [← hest, ite_eq_left hr_cond]
          rw [← hv]; exact Finset.le_sup (f := val) hmem
        exact decide_eq_true (WithTop.coe_le_coe.mpr (hle_M.trans hgap))
      · exact decide_eq_true (WithTop.coe_le_coe.mpr (Nat.zero_le _))
    · rfl

/-- Under `ρ ∈ (0, 1)` and `0 < lam`, every `k`-th reception `t_k` of `repairedExploreContinuation`
occurs almost surely in finite time. -/
theorem ae_ne_top_stoppedReceptionTime_repairedExploreContinuation {N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p)
    (hr : 0 ≤ r) (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) {lam : ℝ}
    (_hlam : 0 < lam) (T k : ℕ) :
    ∀ᵐ ω ∂(jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le),
      stoppedReceptionTime (repairedExploreContinuation N ρ lam T) (k + 1) ω ≠ ⊤ := by
  let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀.le hρ₁.le
  let φ := repairedExploreContinuation N ρ lam T
  obtain ⟨M, hM⟩ := repairedExploreContinuation_act_bound hN ρ lam T
  have hall : ∀ t₀ : ℕ, ∀ᵐ ω ∂μ, ∃ s ≥ t₀, channelGood N s ω = true :=
    fun t₀ ↦ eventually_channelGood_after μ₀ hp hr hpr hρ₀ hρ₁.le t₀
  have hinf : ∀ᵐ ω ∂μ, ∀ t₀ : ℕ, ∃ s ≥ t₀, channelGood N s ω = true := ae_all_iff.mpr hall
  have step_succ : ∀ j : ℕ, (∀ᵐ ω ∂μ, stoppedReceptionTime φ j ω ≠ ⊤) →
      ∀ᵐ ω ∂μ, stoppedReceptionTime φ (j + 1) ω ≠ ⊤ := fun j ih ↦ by
    filter_upwards [ih, hinf] with ω hj hgood
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hj
    have hcount_t : j ≤ feedbackReceptionCount φ ω.1 ω.2 t :=
      (stoppedReceptionTime_le_coe_iff φ j t ω).mp ht.symm.le
    obtain ⟨s, hs_ge, hs_good⟩ := hgood (t + M + 1)
    by_contra htop
    have hlt : feedbackReceptionCount φ ω.1 ω.2 s < j + 1 := by
      by_contra hge; push Not at hge
      have hle_s : stoppedReceptionTime φ (j + 1) ω ≤ (s : WithTop ℕ) :=
        (stoppedReceptionTime_le_coe_iff φ (j + 1) s ω).mpr hge
      rw [htop] at hle_s
      exact not_lt_of_ge hle_s (WithTop.coe_lt_top s)
    have hno_rec : ∀ u ∈ Finset.Icc (t + 1) s,
        (obsFeedbackOutcome φ ω.1 ω.2 u).isSome = false := fun u hu ↦ by
      by_contra htrue
      have h1 : (obsFeedbackOutcome φ ω.1 ω.2 u).isSome = true :=
        Bool.eq_true_of_not_eq_false htrue
      have hu1 := (Finset.mem_Icc.mp hu).1; have hu2 := (Finset.mem_Icc.mp hu).2
      have hrec_u : feedbackReceptionCount φ ω.1 ω.2 u ≥ j + 1 := by
        obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
        have hle := feedbackReceptionCount_mono φ ω.1 ω.2 (by omega : t ≤ u')
        rw [feedbackReceptionCount_succ, h1]; simp; omega
      have := hrec_u.trans (feedbackReceptionCount_mono φ ω.1 ω.2 hu2)
      omega
    have hlast : ∀ u, t ≤ u → u ≤ s →
        feedbackLastReceptionTime φ ω.1 ω.2 u = feedbackLastReceptionTime φ ω.1 ω.2 t := by
      intro u htu hus
      induction u with
      | zero =>
        obtain rfl : t = 0 := by omega
        rfl
      | succ v ihv =>
        obtain rfl | htv := Nat.eq_or_lt_of_le htu
        · rfl
        · have hv_none := hno_rec (v + 1) (Finset.mem_Icc.mpr ⟨by omega, hus⟩)
          rw [obsFeedbackOutcome_succ] at hv_none
          cases hcond : φ.act (v + 1) (obsFeedbackHistory φ ω.1 ω.2 (v + 1)) && ω.2 (v + 1)
          · rw [feedbackLastReceptionTime_succ, hcond]; exact ihv (by omega) (by omega)
          · simp [hcond] at hv_none
    obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    have hgap : M ≤ s' - histLastReception s' (obsFeedbackHistory φ ω.1 ω.2 (s' + 1)) := by
      rw [histLastReception_obsFeedbackHistory, hlast s' (by omega) (by omega)]
      have := feedbackLastReceptionTime_le φ ω.1 ω.2 t; omega
    have hact_s : φ.act (s' + 1) (obsFeedbackHistory φ ω.1 ω.2 (s' + 1)) = true := hM s' _ hgap
    have hs_true : (obsFeedbackOutcome φ ω.1 ω.2 (s' + 1)).isSome = true := by
      rw [obsFeedbackOutcome_succ]
      change (if φ.act (s' + 1) (obsFeedbackHistory φ ω.1 ω.2 (s' + 1)) && ω.2 (s' + 1) then
        _ else none).isSome = true
      rw [hact_s, show ω.2 (s' + 1) = true from hs_good]; simp
    exact Bool.false_ne_true
      ((hno_rec (s' + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm.trans hs_true)
  have hzero : ∀ᵐ ω ∂μ, stoppedReceptionTime φ 0 ω ≠ ⊤ :=
    ae_of_all μ fun ω ↦ by rw [stoppedReceptionTime_zero]; exact WithTop.coe_ne_top
  exact Nat.rec hzero (fun j ih ↦ step_succ j ih) (k + 1)

/-- Sample-by-sample agreement between `histEstimator N (obsFeedbackHistory φ X c (t + 1))`
and `rHat N (stoppedSampleSeq φ) (feedbackReceptionCount φ X c t - 1) ⟨X, c⟩` whenever
`1 ≤ feedbackReceptionCount φ X c t - 1`. -/
theorem histEstimator_eq_rHat {N : ℕ} (φ : FeedbackCausalPolicy N) (X : ℕ → Fin N)
    (c : ℕ → Bool) (t : ℕ) :
    histEstimator N (obsFeedbackHistory φ X c (t + 1)) =
      rHat N (stoppedSampleSeq φ) (feedbackReceptionCount φ X c t - 1) ⟨X, c⟩ := by
  classical
  have hm_eq : histSampleCount (obsFeedbackHistory φ X c (t + 1)) =
      feedbackReceptionCount φ X c t - 1 := histSampleCount_obsFeedbackHistory φ X c t
  rw [histEstimator_def, rHat_apply, hm_eq]
  rcases Nat.lt_or_ge (feedbackReceptionCount φ X c t) 2 with hm0 | hm2
  · have hz : feedbackReceptionCount φ X c t - 1 = 0 := by omega
    rw [hz]; simp
  · congr 1
    let m := feedbackReceptionCount φ X c t - 1
    have hm_pos : 1 ≤ m := by omega
    have hex_tk : ∀ k < m, ∃ s : ℕ, 1 ≤ s ∧ s ≤ t ∧
        stoppedReceptionTime φ (k + 2) ⟨X, c⟩ = (s : WithTop ℕ) ∧
        (obsFeedbackOutcome φ X c s).isSome = true ∧
        feedbackReceptionCount φ X c s = k + 2 := by
      intro k hk
      have hle : k + 2 ≤ feedbackReceptionCount φ X c t := by omega
      have hτ := (stoppedReceptionTime_le_coe_iff φ (k + 2) t ⟨X, c⟩).mpr hle
      obtain ⟨s, hs_eq⟩ : ∃ s : ℕ, stoppedReceptionTime φ (k + 2) ⟨X, c⟩ = (s : WithTop ℕ) :=
        ⟨(stoppedReceptionTime φ (k + 2) ⟨X, c⟩).untop
          (ne_top_of_le_ne_top WithTop.coe_ne_top hτ),
          (WithTop.coe_untop _ _).symm⟩
      have hst : s ≤ t := WithTop.coe_le_coe.mp (hs_eq.symm.trans_le hτ)
      have hs_ge1 : 1 ≤ s := by
        by_contra hs0; have hs0' : s = 0 := by omega
        have := (stoppedReceptionTime_le_coe_iff φ (k + 2) s ⟨X, c⟩).mp hs_eq.le
        simp [hs0'] at this
      have hex_k : ∃ u : ℕ, k + 2 ≤ feedbackReceptionCount φ X c u := ⟨t, hle⟩
      have hs_find : Nat.find hex_k = s :=
        WithTop.coe_injective (by simpa [stoppedReceptionTime, dite_eq_left hex_k] using hs_eq)
      have hcount_s : k + 2 ≤ feedbackReceptionCount φ X c s := hs_find ▸ Nat.find_spec hex_k
      obtain ⟨s', hs'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hlt_s' : feedbackReceptionCount φ X c s' < k + 2 := by
        by_contra hge; push Not at hge
        have := Nat.find_min' hex_k hge; omega
      have hs_some : (obsFeedbackOutcome φ X c s).isSome = true := by
        rw [hs'_eq, feedbackReceptionCount_succ] at hcount_s
        by_contra hfalse
        have hbf : (obsFeedbackOutcome φ X c (s' + 1)).isSome = false :=
          Bool.eq_false_iff.mpr (by simpa [hs'_eq] using hfalse)
        rw [hbf] at hcount_s; simp at hcount_s; omega
      have hcount_eq : feedbackReceptionCount φ X c s = k + 2 := by
        have hs'_some : (obsFeedbackOutcome φ X c (s' + 1)).isSome = true := by
          simpa [hs'_eq] using hs_some
        rw [hs'_eq, feedbackReceptionCount_succ, hs'_some] at hcount_s ⊢
        simp at hcount_s ⊢; omega
      exact ⟨s, hs_ge1, hst, hs_eq, hs_some, hcount_eq⟩
    have hprev_eq : ∀ s ≤ t, (obsFeedbackOutcome φ X c s).isSome = true → 1 ≤ s →
        ∀ k, feedbackReceptionCount φ X c s = k + 2 →
          stoppedReceptionTime φ (k + 1) ⟨X, c⟩ ≠ ⊤ ∧
          (obsFeedbackOutcome φ X c s).bind (fun p ↦ some p.2) =
            some (decide (stoppedValue (sourceState N)
              (stoppedReceptionTime φ (k + 1) + 1) ⟨X, c⟩ ≠
              stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1)) ⟨X, c⟩)) := by
      intro s hst hs_some hs_ge1 k hcs
      obtain ⟨s', hs'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
      have hs'_some : (obsFeedbackOutcome φ X c (s' + 1)).isSome = true := by
        simpa [hs'_eq] using hs_some
      have hcs' : feedbackReceptionCount φ X c s' = k + 1 := by
        rw [hs'_eq, feedbackReceptionCount_succ, hs'_some] at hcs; simp at hcs; omega
      have hτk_le : stoppedReceptionTime φ (k + 1) ⟨X, c⟩ ≤ (s' : WithTop ℕ) :=
        (stoppedReceptionTime_le_coe_iff φ (k + 1) s' ⟨X, c⟩).mpr
          (show k + 1 ≤ feedbackReceptionCount φ X c s' by omega)
      have hτk_ne : stoppedReceptionTime φ (k + 1) ⟨X, c⟩ ≠ ⊤ :=
        ne_top_of_le_ne_top WithTop.coe_ne_top hτk_le
      obtain ⟨r₀, hr₀⟩ := WithTop.ne_top_iff_exists.mp hτk_ne
      have hτ_eq : stoppedReceptionTime φ (k + 1) ⟨X, c⟩ = (r₀ : WithTop ℕ) := hr₀.symm
      have hlast_eq : histLastReception s' (obsFeedbackHistory φ X c (s' + 1)) = r₀ := by
        rw [histLastReception_obsFeedbackHistory]
        have hr₀_le : r₀ ≤ s' := WithTop.coe_le_coe.mp (hr₀.trans_le hτk_le)
        have hex_k1 : ∃ u, k + 1 ≤ feedbackReceptionCount φ X c u := ⟨s', by omega⟩
        have hr₀_find : Nat.find hex_k1 = r₀ := by
          have hst_eq : stoppedReceptionTime φ (k + 1) ⟨X, c⟩ = (Nat.find hex_k1 : WithTop ℕ) :=
            by rw [stoppedReceptionTime, dite_eq_left hex_k1]
          exact WithTop.coe_injective (hst_eq.symm.trans hτ_eq)
        have hr₀_count : k + 1 ≤ feedbackReceptionCount φ X c r₀ := hr₀_find ▸ Nat.find_spec hex_k1
        have hr₀_ge1 : 1 ≤ r₀ := by
          by_contra hr0; have : r₀ = 0 := by omega
          simp [this] at hr₀_count
        have hr₀_some : (obsFeedbackOutcome φ X c r₀).isSome = true := by
          obtain ⟨r₀', hr₀'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₀ ≠ 0)
          have hlt : feedbackReceptionCount φ X c r₀' < k + 1 := by
            by_contra hge; push Not at hge
            have := Nat.find_min' hex_k1 hge; omega
          rw [hr₀'_eq, feedbackReceptionCount_succ] at hr₀_count
          by_contra hfalse
          have hbf : (obsFeedbackOutcome φ X c (r₀' + 1)).isSome = false :=
            Bool.eq_false_iff.mpr (by simpa [hr₀'_eq] using hfalse)
          rw [hbf] at hr₀_count; simp at hr₀_count; omega
        have hr₀_exact : feedbackReceptionCount φ X c r₀ = k + 1 := by
          obtain ⟨r₀', hr₀'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₀ ≠ 0)
          have hlt : feedbackReceptionCount φ X c r₀' < k + 1 := by
            by_contra hge; push Not at hge
            have := Nat.find_min' hex_k1 hge; omega
          have hr₀'_some : (obsFeedbackOutcome φ X c (r₀' + 1)).isSome = true := by
            simpa [hr₀'_eq] using hr₀_some
          rw [hr₀'_eq, feedbackReceptionCount_succ, hr₀'_some] at hr₀_count ⊢
          simp at hr₀_count ⊢; omega
        have hno_later : ∀ u ∈ Finset.Icc (r₀ + 1) s',
            (obsFeedbackOutcome φ X c u).isSome = false := fun u hu ↦ by
          by_contra htrue
          have hu1 := (Finset.mem_Icc.mp hu).1; have hu2 := (Finset.mem_Icc.mp hu).2
          obtain ⟨u', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
          have hle1 := feedbackReceptionCount_mono φ X c (by omega : r₀ ≤ u')
          have hge_u : k + 2 ≤ feedbackReceptionCount φ X c (u' + 1) := by
            rw [feedbackReceptionCount_succ, Bool.eq_true_of_not_eq_false htrue]; simp; omega
          have := hge_u.trans (feedbackReceptionCount_mono φ X c hu2)
          omega
        have hrec_eq : ∀ u, r₀ ≤ u → u ≤ s' → feedbackLastReceptionTime φ X c u = r₀ := by
          intro u hru hus
          induction u with
          | zero => omega
          | succ v ihv =>
            obtain rfl | hrv := Nat.eq_or_lt_of_le hru
            · have hv_obs := hr₀_some
              rw [obsFeedbackOutcome_succ] at hv_obs
              cases hcond : φ.act (v + 1) (obsFeedbackHistory φ X c (v + 1)) && c (v + 1)
              · simp [hcond] at hv_obs
              · simp [feedbackLastReceptionTime_succ, hcond]
            · have hv_none := hno_later (v + 1) (Finset.mem_Icc.mpr ⟨by omega, hus⟩)
              rw [obsFeedbackOutcome_succ] at hv_none
              cases hcond : φ.act (v + 1) (obsFeedbackHistory φ X c (v + 1)) && c (v + 1)
              · simp [feedbackLastReceptionTime_succ, hcond, ihv (by omega) (by omega)]
              · simp [hcond] at hv_none
        exact hrec_eq s' hr₀_le le_rfl
      have hr₀_ge1 : r₀ ≠ 0 := by
        intro hz
        have hex_k1 : ∃ u, k + 1 ≤ feedbackReceptionCount φ X c u := ⟨s', by omega⟩
        have hr₀_find : Nat.find hex_k1 = r₀ := by
          have hst_eq : stoppedReceptionTime φ (k + 1) ⟨X, c⟩ = (Nat.find hex_k1 : WithTop ℕ) :=
            by rw [stoppedReceptionTime, dite_eq_left hex_k1]
          exact WithTop.coe_injective (hst_eq.symm.trans hτ_eq)
        have := hr₀_find ▸ Nat.find_spec hex_k1
        simp [hz] at this
      have hr₀_1 :
          (stoppedReceptionTime φ (k + 1) + 1) ⟨X, c⟩ = ((r₀ + 1 : ℕ) : WithTop ℕ) := by
        change stoppedReceptionTime φ (k + 1) ⟨X, c⟩ + 1 = _; rw [hτ_eq]; norm_cast
      refine ⟨hτk_ne, ?_⟩
      rw [hs'_eq, obsFeedbackOutcome_succ] at hs_some ⊢
      cases hcond : φ.act (s' + 1) (obsFeedbackHistory φ X c (s' + 1)) && c (s' + 1)
      · simp [hcond] at hs_some
      · simp only [hcond, ↓reduceIte, hlast_eq, hr₀_ge1, Option.bind_some]
        have h_eq1 : stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1) + 1) ⟨X, c⟩ =
            X (r₀ + 1) := by
          change sourceState N ((stoppedReceptionTime φ (k + 1) + 1) ⟨X, c⟩).untopA ⟨X, c⟩ = _
          rw [hr₀_1]; rfl
        have h_eq0 : stoppedValue (sourceState N) (stoppedReceptionTime φ (k + 1)) ⟨X, c⟩ =
            X r₀ := by
          change sourceState N (stoppedReceptionTime φ (k + 1) ⟨X, c⟩).untopA ⟨X, c⟩ = _
          rw [hτ_eq]; rfl
        rw [h_eq1, h_eq0]
    rw [histSampleSum_def]
    have hbij : ∑ i ∈ (Finset.univ : Finset (Fin (t + 1))).filter
        (fun i ↦ isSampleSlot (obsFeedbackHistory φ X c (t + 1)) i = true),
        (match obsFeedbackHistory φ X c (t + 1) i with | some (_, true) => (1 : ℝ) | _ => 0) =
        ∑ k ∈ Finset.range m, stoppedSampleSeq φ k ⟨X, c⟩ := by
      refine Finset.sum_nbij'
        (fun i ↦ feedbackReceptionCount φ X c i.1 - 2)
        (fun k ↦ if hk : k < m then ⟨(stoppedReceptionTime φ (k + 2) ⟨X, c⟩).untopD 0, by
          obtain ⟨s, _, hst, hs_eq, _, _⟩ := hex_tk k hk
          rw [hs_eq]; exact Nat.lt_succ_of_le hst⟩ else 0)
        (fun i hi ↦ ?_) (fun k hk ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_) (fun i hi ↦ ?_)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSampleSlot_def, Bool.and_eq_true,
          decide_eq_true_eq, obsFeedbackHistory_apply] at hi
        obtain ⟨hi_some, u, hu1, hui, hu_some⟩ := hi
        obtain ⟨i', hi'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0)
        have hcu : 1 ≤ feedbackReceptionCount φ X c u.1 := by
          rw [feedbackReceptionCount_def]
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨hu1, le_rfl⟩)).trans' (by simp [hu_some])
        have hci' : 1 ≤ feedbackReceptionCount φ X c i' :=
          hcu.trans (feedbackReceptionCount_mono φ X c (by omega))
        have hci : 2 ≤ feedbackReceptionCount φ X c i.1 := by
          rw [hi'_eq, feedbackReceptionCount_succ]
          have hi_some' : (obsFeedbackOutcome φ X c (i' + 1)).isSome = true := by
            simpa only [← Nat.succ_eq_add_one, ← hi'_eq] using hi_some
          rw [hi_some']; simp; omega
        have hle_t := feedbackReceptionCount_mono φ X c (Nat.lt_succ_iff.mp i.2)
        rw [Finset.mem_range]; omega
      · simp only [Finset.mem_range] at hk
        obtain ⟨s, hs1, hst, hs_eq, hs_some, hcs⟩ := hex_tk k hk
        have huntop : (stoppedReceptionTime φ (k + 2) ⟨X, c⟩).untopD 0 = s := by
          rw [hs_eq]; rfl
        simp only [dite_eq_left hk, Finset.mem_filter, Finset.mem_univ, true_and, isSampleSlot_def,
          Bool.and_eq_true, decide_eq_true_eq, obsFeedbackHistory_apply, huntop]
        refine ⟨hs_some, ?_⟩
        have hex_u : ∃ u ∈ Finset.Icc 1 (s - 1), (obsFeedbackOutcome φ X c u).isSome = true := by
          by_contra hnone; push Not at hnone
          obtain ⟨s', hs'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
          have hs_le' : feedbackReceptionCount φ X c s' = 0 := by
            rw [feedbackReceptionCount_def]
            exact Finset.sum_eq_zero fun u hu ↦ by
              have hu' : u ∈ Finset.Icc 1 (s - 1) := Finset.mem_Icc.mpr
                ⟨(Finset.mem_Icc.mp hu).1, by have := (Finset.mem_Icc.mp hu).2; omega⟩
              simp [hnone u hu']
          have hsub : feedbackReceptionCount φ X c s ≤ 1 := by
            rw [hs'_eq, feedbackReceptionCount_succ, hs_le', zero_add]
            split_ifs <;> omega
          omega
        obtain ⟨u, hu, hu_some⟩ := hex_u
        have hu1 := (Finset.mem_Icc.mp hu).1; have hu2 := (Finset.mem_Icc.mp hu).2
        refine ⟨⟨u, by omega⟩, hu1, by dsimp; omega, hu_some⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSampleSlot_def, Bool.and_eq_true,
          decide_eq_true_eq, obsFeedbackHistory_apply] at hi
        obtain ⟨hi_some, u, hu1, hui, hu_some⟩ := hi
        obtain ⟨i', hi'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0)
        have hcu : 1 ≤ feedbackReceptionCount φ X c u.1 := by
          rw [feedbackReceptionCount_def]
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨hu1, le_rfl⟩)).trans' (by simp [hu_some])
        have hci : 2 ≤ feedbackReceptionCount φ X c i.1 := by
          have := hcu.trans (feedbackReceptionCount_mono φ X c (by omega : u.1 ≤ i'))
          rw [hi'_eq, feedbackReceptionCount_succ]
          have hi_some' : (obsFeedbackOutcome φ X c (i' + 1)).isSome = true := by
            simpa only [← Nat.succ_eq_add_one, ← hi'_eq] using hi_some
          rw [hi_some']; simp; omega
        have hk_lt : feedbackReceptionCount φ X c i.1 - 2 < m := by
          have hle_t := feedbackReceptionCount_mono φ X c (Nat.lt_succ_iff.mp i.2)
          omega
        have hk_eq :
            (feedbackReceptionCount φ X c i.1 - 2) + 2 = feedbackReceptionCount φ X c i.1 := by
          omega
        have hτ_le : stoppedReceptionTime φ (feedbackReceptionCount φ X c i.1) ⟨X, c⟩ ≤
            (i.1 : WithTop ℕ) := (stoppedReceptionTime_le_coe_iff φ _ i.1 ⟨X, c⟩).mpr le_rfl
        have hτ_lt : ∀ v < i.1, feedbackReceptionCount φ X c v < feedbackReceptionCount φ X c i.1 :=
          fun v hvi ↦ by
            have hle := feedbackReceptionCount_mono φ X c (by omega : v ≤ i')
            rw [hi'_eq, feedbackReceptionCount_succ]
            have hi_some' : (obsFeedbackOutcome φ X c (i' + 1)).isSome = true := by
              simpa only [← Nat.succ_eq_add_one, ← hi'_eq] using hi_some
            rw [hi_some']; simp; omega
        have hex_i : ∃ s, feedbackReceptionCount φ X c i.1 ≤ feedbackReceptionCount φ X c s :=
          ⟨i.1, le_rfl⟩
        have hfind : Nat.find hex_i = i.1 :=
          le_antisymm (Nat.find_min' hex_i le_rfl) (by
            by_contra! hlt
            exact absurd (Nat.find_spec hex_i) (not_le_of_gt (hτ_lt _ hlt)))
        have hτ_eq : stoppedReceptionTime φ (feedbackReceptionCount φ X c i.1 - 2 + 2) ⟨X, c⟩ =
            (i.1 : WithTop ℕ) := by
          rw [hk_eq, stoppedReceptionTime, dite_eq_left hex_i, hfind]
        rw [dite_eq_left hk_lt]; ext; dsimp only; rw [hτ_eq]; rfl
      · simp only [Finset.mem_range] at hk
        obtain ⟨s, _, _, hs_eq, _, hcs⟩ := hex_tk k hk
        have huntop : (stoppedReceptionTime φ (k + 2) ⟨X, c⟩).untopD 0 = s := by
          rw [hs_eq]; rfl
        rw [dite_eq_left hk]; dsimp only; rw [huntop, hcs]; omega
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, isSampleSlot_def, Bool.and_eq_true,
          decide_eq_true_eq, obsFeedbackHistory_apply] at hi
        obtain ⟨hi_some, u, hu1, hui, hu_some⟩ := hi
        obtain ⟨i', hi'_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i.1 ≠ 0)
        have hcu : 1 ≤ feedbackReceptionCount φ X c u.1 := by
          rw [feedbackReceptionCount_def]
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_Icc.mpr ⟨hu1, le_rfl⟩)).trans' (by simp [hu_some])
        have hci : 2 ≤ feedbackReceptionCount φ X c i.1 := by
          have := hcu.trans (feedbackReceptionCount_mono φ X c (by omega : u.1 ≤ i'))
          rw [hi'_eq, feedbackReceptionCount_succ]
          have hi_some' : (obsFeedbackOutcome φ X c (i' + 1)).isSome = true := by
            simpa only [← Nat.succ_eq_add_one, ← hi'_eq] using hi_some
          rw [hi_some']; simp; omega
        obtain ⟨hτ_ne, hbind⟩ := hprev_eq i.1 (Nat.lt_succ_iff.mp i.2) hi_some (by omega)
          (feedbackReceptionCount φ X c i.1 - 2) (by omega)
        simp only [obsFeedbackHistory_apply]
        rcases h_out : obsFeedbackOutcome φ X c i.1 with _ | ⟨x, b⟩
        · simp [h_out] at hi_some
        · rw [h_out] at hbind; simp only [Option.bind_some, Option.some.injEq] at hbind
          rw [stoppedSampleSeq, ite_eq_left hτ_ne, hbind]
          by_cases hval : stoppedValue (sourceState N)
              (stoppedReceptionTime φ (feedbackReceptionCount φ X c i.1 - 2 + 1) + 1) ⟨X, c⟩ ≠
              stoppedValue (sourceState N)
                (stoppedReceptionTime φ (feedbackReceptionCount φ X c i.1 - 2 + 1)) ⟨X, c⟩
          · simp [hval]
          · simp [hval]
    rw [← Finset.sum_filter
        (p := fun i ↦ isSampleSlot (obsFeedbackHistory φ X c (t + 1)) i = true)]
    exact hbij.trans (by simp [m])

/-- Identical empirical trajectories and estimators for `repairedLearningPolicy` and
`repairedExploreContinuation` as long as `.infinite` has not been entered before slot `t`. -/
theorem obsFeedbackHistory_repairedLearningPolicy_eq_continuation {N : ℕ} (ρ lam : ℝ) (T : ℕ)
    (X : ℕ → Fin N) (c : ℕ → Bool) (t : ℕ)
    (hnot_inf : ∀ s ≤ t, foldHistPhase N (repairedPhaseStep N ρ lam T)
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (s + 1)) ≠ .infinite)
    (hT_bound : ∀ s ≤ t, histSampleCount
      (obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (s + 1)) < T) :
    obsFeedbackHistory (repairedLearningPolicy N ρ lam T) X c (t + 1) =
      obsFeedbackHistory (repairedExploreContinuation N ρ lam T) X c (t + 1) := by
  let φ := repairedLearningPolicy N ρ lam T
  let ψ := repairedExploreContinuation N ρ lam T
  have hout : ∀ s ≤ t, obsFeedbackOutcome φ X c s = obsFeedbackOutcome ψ X c s := by
    intro s hst
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      cases s with
      | zero => simp
      | succ u =>
        have hhist : obsFeedbackHistory φ X c (u + 1) = obsFeedbackHistory ψ X c (u + 1) :=
          funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact ih i.1 i.2 (by omega)
        have hph := hnot_inf u (by omega)
        have hm := hT_bound u (by omega)
        have hact : φ.act (u + 1) (obsFeedbackHistory φ X c (u + 1)) =
            ψ.act (u + 1) (obsFeedbackHistory ψ X c (u + 1)) := by
          rw [← hhist]; dsimp [φ, ψ]
          rw [repairedLearningPolicy_act_succ, repairedExploreContinuation]
          dsimp only
          rw [ite_eq_right (not_le_of_gt hm)]
          cases hf : foldHistPhase N (repairedPhaseStep N ρ lam T)
              (obsFeedbackHistory φ X c (u + 1))
          · rfl
          · rfl
          · rfl
          · exact absurd hf hph
        simp only [obsFeedbackOutcome_succ, ← hhist, hact]
  exact funext fun i ↦ by
    simp only [obsFeedbackHistory_apply]; exact hout i.1 (Nat.lt_succ_iff.mp i.2)

end StoppedMarkovHoeffding

end Papers.arxiv_2210_09681

end
