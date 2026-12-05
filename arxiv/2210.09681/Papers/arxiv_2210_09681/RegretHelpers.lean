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

public import Papers.arxiv_2210_09681.FeedbackPolicies
public import Papers.arxiv_2210_09681.ThresholdMapRegularity

import Papers.arxiv_2210_09681.BellmanOptimality
import Papers.arxiv_2210_09681.DiscountedMDP
import Papers.arxiv_2210_09681.FeedbackBellman
import Papers.arxiv_2210_09681.PolicySteadyState
import Papers.arxiv_2210_09681.RegimeCostOptimality

/-!
# Cumulative Regret Definition, Stage-Cost Bounds, and Bellman Potential Witness

Defines the expected cumulative regret `feedbackRegret` (Section 4, Eq. 27) and establishes
uniform stage-cost measurability,
integrability, first-moment bounds, rare-event tail bounds, nonnegativity of `optimalAvgCost`,
and existence of a bounded average-cost Bellman potential witness across both non-critical
regimes `r^* ≠ r_l` for Kriouile and Assaad, *"Minimizing the Age of Incorrect Information for
Unknown Markovian Source"* (`arXiv:2210.09681v1`).

## Main declarations

- **Stage-cost & tail integral bounds**:
  `feedbackStageCost_nonneg`, `integrable_feedbackStageCost`, `integral_feedbackStageCost_eq_add`,
  `sum_integral_feedbackStageCost_range_le`, `sum_setIntegral_feedbackStageCost_bad_le`.
- **Optimal average cost & Bellman witness**:
  `optimalAvgCost_nonneg`, `avgBellman_witness_of_ne`, `regret_from_log_linear_bound`.
- **Expected cumulative regret (Eq. 27)**:
  `feedbackRegret`, `feedbackRegret_def`.

## Source correspondence

- `age_belief.tex`:
  - Section 4, Eq. (27): `feedbackRegret`.
  - Section 5, proof of Theorem 7: stage-cost uniform bounds,
    bad-event tail cost bound, and Bellman potential witness `avgBellman_witness_of_ne`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Uniform Stage-Cost Bounds, Tail Integrals, and Bellman Lower Witness -/

section StageCostHelpers

private lemma measurable_feedbackAct {N : ℕ} (φ : FeedbackCausalPolicy N) (t : ℕ) :
    Measurable (fun ω : SourceChannelSpace N ↦
      φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t)) := by
  cases t with
  | zero =>
    rw [show (fun ω : SourceChannelSpace N ↦ φ.act 0
        (obsFeedbackHistory φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) 0)) =
        fun _ ↦ φ.act 0 (fun i : Fin 0 ↦ Fin.elim0 i) from
      funext fun _ ↦ congrArg (φ.act 0) (funext fun i ↦ Fin.elim0 i)]
    exact measurable_const
  | succ u =>
    exact (measurable_comp_obsFeedbackHistory_filtration φ u (φ.act (u + 1))).mono
      ((sourceChannelFiltration N).le u) le_rfl

/-- Nonnegativity of `feedbackStageCost` whenever `0 ≤ lam`. -/
theorem feedbackStageCost_nonneg {N : ℕ} (φ : FeedbackCausalPolicy N) {lam : ℝ}
    (hlam : 0 ≤ lam) (t : ℕ) (ω : SourceChannelSpace N) :
    0 ≤ feedbackStageCost φ lam t ω := by
  rw [feedbackStageCost_apply]
  refine add_nonneg (Nat.cast_nonneg _) ?_
  split_ifs <;> linarith

private lemma feedbackStageCost_le_add {N : ℕ} (φ : FeedbackCausalPolicy N) {lam : ℝ}
    (hlam : 0 ≤ lam) (t : ℕ) (ω : SourceChannelSpace N) :
    feedbackStageCost φ lam t ω ≤ (t : ℝ) + lam := by
  rw [feedbackStageCost_apply]
  refine add_le_add (Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t)) ?_
  split_ifs <;> linarith

/-- Integrability of `feedbackStageCost φ lam t` under any probability measure. -/
theorem integrable_feedbackStageCost {N : ℕ} (μ : Measure (SourceChannelSpace N))
    [IsProbabilityMeasure μ] (φ : FeedbackCausalPolicy N) (lam : ℝ) (t : ℕ) :
    Integrable (feedbackStageCost φ lam t) μ := by
  have hm_aoii : Measurable (fun ω : SourceChannelSpace N ↦
      (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ)) :=
    (measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp (measurable_feedbackAoiiRV φ t)
  have hm_act : Measurable (fun ω : SourceChannelSpace N ↦
      if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
        (fun s ↦ channelGood N s ω) t) then lam else 0) :=
    (measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
      (measurable_feedbackAct φ t)
  have h1 : Integrable (fun ω ↦ (feedbackAoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t : ℝ)) μ :=
    Integrable.of_bound hm_aoii.aestronglyMeasurable (t : ℝ)
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t))
  have h2 : Integrable (fun ω ↦ if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) then lam else 0) μ :=
    Integrable.of_bound hm_act.aestronglyMeasurable |lam|
      (ae_of_all μ fun ω ↦ by split_ifs <;> simp)
  rw [show feedbackStageCost φ lam t = fun ω ↦
      (feedbackAoiiRV φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t : ℝ) +
        if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) t) then lam else 0 from
      funext (feedbackStageCost_apply φ lam t)]
  exact h1.add h2

/-- Decomposition of expected `feedbackStageCost` into expected `maoiiSeq (t - g(t))` plus
expected transmission penalty. -/
theorem integral_feedbackStageCost_eq_add {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hpr : p + (N - 1 : ℝ) * r = 1) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (lam : ℝ) (φ : FeedbackCausalPolicy N) (t : ℕ) :
    let μ := jointMeasure N μ₀ p r hp hr hpr ρ hρ₀ hρ₁
    let J : SourceChannelSpace N → ℕ := fun ω ↦
      t - feedbackLastReceptionTime φ (fun s ↦ sourceState N s ω) (fun s ↦ channelGood N s ω) t
    ∫ ω, feedbackStageCost φ lam t ω ∂μ =
      ∫ ω, maoiiSeq N p r (J ω) ∂μ +
        ∫ ω, (if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
          (fun s ↦ channelGood N s ω) t) then lam else 0) ∂μ := by
  intro μ J
  have h1 : Integrable (fun ω ↦ (feedbackAoiiRV φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t : ℝ)) μ :=
    Integrable.of_bound ((measurable_of_countable (fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_feedbackAoiiRV φ t)).aestronglyMeasurable (t : ℝ)
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact Nat.cast_le.mpr (feedbackAoiiRV_le_self _ _ _ t))
  have h2 : Integrable (fun ω ↦ if φ.act t (obsFeedbackHistory φ (fun s ↦ sourceState N s ω)
      (fun s ↦ channelGood N s ω) t) then lam else 0) μ :=
    Integrable.of_bound ((measurable_of_countable (fun b : Bool ↦ if b then lam else 0)).comp
      (measurable_feedbackAct φ t)).aestronglyMeasurable |lam|
      (ae_of_all μ fun ω ↦ by split_ifs <;> simp)
  simp_rw [feedbackStageCost_apply]
  exact (integral_add h1 h2).trans (congrArg (· + _)
    (integral_feedbackAoiiRV_eq_maoiiSeq μ₀ p r hp hr hpr ρ hρ₀ hρ₁ φ t))

private lemma integral_feedbackStageCost_le_inv_r_add_lam {N : ℕ} (hN : 2 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (φ : FeedbackCausalPolicy N) (t : ℕ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
    ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤ 1 / r + lam := by
  have : NeZero N := ⟨by omega⟩
  intro _ μ
  rw [integral_feedbackStageCost_eq_add μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁ lam φ t]
  refine add_le_add ?_ ?_
  · exact (integral_mono_of_nonneg
      (ae_of_all μ fun _ ↦ maoiiSeq_nonneg N hp hr.le hpr _)
      (integrable_const (1 / r))
      (ae_of_all μ fun _ ↦ (maoiiSeq_lt_inv_r N hN hp hr hr1 hpr _).le)).trans_eq (by simp)
  · exact (integral_mono_of_nonneg
      (ae_of_all μ fun ω ↦ by split_ifs <;> [exact hlam; exact le_rfl])
      (integrable_const lam)
      (ae_of_all μ fun ω ↦ by split_ifs <;> [exact le_rfl; exact hlam])).trans_eq (by simp)

/-- Uniform `M * (1 / r + lam)` bound on the `M`-slot cumulative expected stage cost. -/
theorem sum_integral_feedbackStageCost_range_le {N : ℕ} (hN : 2 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r)
    (hr1 : r < 1) (hpr : p + (N - 1 : ℝ) * r = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    {lam : ℝ} (hlam : 0 ≤ lam) (φ : FeedbackCausalPolicy N) (M : ℕ) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p r hp hr.le hpr ρ hρ₀ hρ₁
    ∑ t ∈ Finset.range M, ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤ (M : ℝ) * (1 / r + lam) := by
  have : NeZero N := ⟨by omega⟩
  intro _ μ
  calc ∑ t ∈ Finset.range M, ∫ ω, feedbackStageCost φ lam t ω ∂μ
      ≤ ∑ _t ∈ Finset.range M, (1 / r + lam) := Finset.sum_le_sum fun t _ ↦
        integral_feedbackStageCost_le_inv_r_add_lam hN μ₀ hp hr hr1 hpr hρ₀ hρ₁ hlam φ t
    _ = (M : ℝ) * (1 / r + lam) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- Rare-event `O(1 / T^2)` tail bound implies `O(1)` cumulative stage-cost contribution. -/
theorem sum_setIntegral_feedbackStageCost_bad_le {N : ℕ} (μ : Measure (SourceChannelSpace N))
    [IsProbabilityMeasure μ] (φ : FeedbackCausalPolicy N) {lam : ℝ} (hlam : 0 ≤ lam)
    {B : Set (SourceChannelSpace N)} {T : ℕ} (hT : 1 ≤ T) {K_tail : ℝ}
    (hB : μ.real B ≤ K_tail / (T : ℝ) ^ 2) :
    ∑ t ∈ Finset.range (T + 1), ∫ ω in B, feedbackStageCost φ lam t ω ∂μ ≤
      2 * (1 + lam) * K_tail := by
  have hterm : ∀ t ∈ Finset.range (T + 1),
      ∫ ω in B, feedbackStageCost φ lam t ω ∂μ ≤ μ.real B * ((T : ℝ) + lam) := fun t ht ↦ by
    have ht_le : (t : ℝ) ≤ T := Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
    refine (integral_mono_of_nonneg (ae_of_all (μ.restrict B) (feedbackStageCost_nonneg φ hlam t))
      (integrable_const ((T : ℝ) + lam))
      (ae_of_all (μ.restrict B) fun ω ↦
        (feedbackStageCost_le_add φ hlam t ω).trans (add_le_add ht_le le_rfl))).trans_eq ?_
    simp [measureReal_def]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hT_one : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT
  have hprod_le : ((T : ℝ) + 1) * ((T : ℝ) + lam) ≤ 2 * (1 + lam) * (T : ℝ) ^ 2 := by
    have h1 : (T : ℝ) + 1 ≤ 2 * (T : ℝ) := by linarith
    have h2 : (T : ℝ) + lam ≤ (T : ℝ) * (1 + lam) := by nlinarith
    have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [h12]
  calc ∑ t ∈ Finset.range (T + 1), ∫ ω in B, feedbackStageCost φ lam t ω ∂μ
      ≤ ∑ _t ∈ Finset.range (T + 1), μ.real B * ((T : ℝ) + lam) := Finset.sum_le_sum hterm
    _ = μ.real B * (((T : ℝ) + 1) * ((T : ℝ) + lam)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    _ ≤ (K_tail / (T : ℝ) ^ 2) * (2 * (1 + lam) * (T : ℝ) ^ 2) :=
        mul_le_mul hB hprod_le (by positivity) (measureReal_nonneg.trans hB)
    _ = 2 * (1 + lam) * K_tail := by field_simp [hT_pos.ne']

/-- Nonnegativity of `optimalAvgCost N rStar ρ lam` for `3 ≤ N` and `rStar > 0`. -/
theorem optimalAvgCost_nonneg {N : ℕ} (hN : 3 ≤ N) {p rStar ρ lam : ℝ} (hp : 0 ≤ p)
    (hr : 0 < rStar) (hpr : p + (N - 1 : ℝ) * rStar = 1) (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (hlam : 0 < lam) : 0 ≤ optimalAvgCost N rStar ρ lam := by
  have : NeZero N := ⟨by omega⟩
  rw [optimalAvgCost_def]
  split_ifs
  · have hN2 : 2 ≤ N := by omega
    have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hr_ub : rStar ≤ 1 / (N - 1 : ℝ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
    have hπ := stationaryDistCase1_nonneg hρ₀.le hρ₁.le (optThreshFin N rStar ρ lam)
    have ha := avgMaoiiCase1_def N (1 - (N - 1 : ℝ) * rStar) rStar ρ (optThreshFin N rStar ρ lam)
    have hd := avgActiveCase1_eq hρ₀ hρ₁.le (optThreshFin N rStar ρ lam)
    have hmaoii : 0 ≤ avgMaoiiCase1 N (1 - (N - 1 : ℝ) * rStar) rStar ρ
        (optThreshFin N rStar ρ lam) := by
      rw [ha]; exact tsum_nonneg fun i ↦ mul_nonneg (hπ i)
        (maoiiSeq_nonneg N (by linarith) hr.le (by ring) i)
    rw [hd]; positivity
  · have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hN1 : 0 ≤ (N : ℝ) - 1 := by linarith
    positivity

/-- Existence of a bounded average-cost Bellman potential witness `(V, K_V)` at value
`optimalAvgCost N rStar ρ lam` whenever `rStar ≠ rLimit N ρ lam`. -/
theorem avgBellman_witness_of_ne {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hlam : 0 < lam) (hne : rStar ≠ rLimit N ρ lam) :
    let _ : NeZero N := ⟨by omega⟩
    ∃ (V : ℕ → ℝ) (K_V : ℝ), 0 ≤ K_V ∧ V 0 = 0 ∧ (∀ j, 0 ≤ V j ∧ V j ≤ K_V) ∧
      ∀ j, optimalAvgCost N rStar ρ lam + V j = maoiiSeq N p rStar j +
        min (V (j + 1)) (lam + ρ * V 0 + (1 - ρ) * V (j + 1)) := by
  have hNe : NeZero N := ⟨by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hr1 : rStar < 1 := r_lt_one_of_three_le hN hp hr.le hpr
  have habs : |p - rStar| ≤ 1 - rStar := abs_p_sub_r_le_one_sub_r_of_three_le hN hp hr.le hpr
  intro _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hlt_lam := (lt_rLimit_iff_lt_lambdaLimit hN2 hρ₀ hlam hr).mp hlt
    obtain ⟨nStar, hmin_n, _, _, _, _, _, _, V, K_V, hKV_nn, hV0, hVK, hBell, _⟩ :=
      optimal_causalPolicy_cost_of_lt_lambdaLimit N hN2 μ₀ p rStar hp hr hr1 hpr habs
        ρ hρ₀ hρ₁ lam hlam.le hlt_lam
    have hc_eq : avgMaoiiCase1 N p rStar ρ nStar + lam * avgActiveCase1 ρ nStar =
        optimalAvgCost N rStar ρ lam := by
      rw [optimalAvgCost_def, ite_eq_left hlt, show (1 - (N - 1 : ℝ) * rStar) = p by linarith]
      have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
      have hr_ub : rStar ≤ 1 / (N - 1 : ℝ) := by rw [le_div_iff₀ (by linarith)]; nlinarith
      have hopt_spec := (optThreshFin_spec hN hr hr_ub hρ₀ hρ₁ hlam hlt).2.2
      exact le_antisymm (hmin_n (optThreshFin N rStar ρ lam))
        (by simpa [show (1 - (N - 1 : ℝ) * rStar) = p by linarith] using hopt_spec nStar)
    refine ⟨V, K_V, hKV_nn, hV0, hVK, fun j ↦ ?_⟩
    simpa only [hc_eq] using hBell j
  · have hle_lam := (rLimit_le_iff_lambdaLimit_le hN2 hρ₀ hlam hr).mp hgt.le
    obtain ⟨hstrict_k, _, _, _, hlb⟩ :=
      optimal_causalPolicy_cost_of_lambdaLimit_le N hN2 μ₀ p rStar hp hr hr1 hpr habs
        ρ hρ₀ hρ₁ lam hlam.le hle_lam
    obtain ⟨θ', V, nOpt, hV0, hVK, _, hBell, hthresh⟩ :=
      average_bellman_threshold_of_monotone N hN2 p rStar hp hr hr1 hpr habs ρ hρ₀ hρ₁.le lam
        hlam.le
    have hlb_V : ∀ ψ : CausalPolicy N,
        θ' ≤ Filter.liminf (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, ∫ ω,
          policyStageCost ψ lam t ω ∂(jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le))
            atTop := fun ψ ↦
      (avgCost_bellman_limsup_lower_bound μ₀ p rStar hp hr hr1 hpr ρ hρ₀.le hρ₁.le lam hlam.le
        θ' V ((1 / rStar + lam) / ρ) hV0 hVK hBell ψ).1
    have ht_inf :=
      neverTransmitPolicy_avgCost_tendsto N hN2 μ₀ p rStar hp hr hr1 hpr ρ hρ₀.le hρ₁.le lam
    have hθ'_le : θ' ≤ (N - 1 : ℝ) / ((N : ℝ) * rStar) :=
      (hlb_V (neverTransmitPolicy N)).trans_eq ht_inf.2.2.2
    have hθ'_ge : (N - 1 : ℝ) / ((N : ℝ) * rStar) ≤ θ' := by
      cases nOpt with
      | top =>
        have hg := policyOfActive_avgCost_tendsto μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
          (fun _ ↦ false) lam θ' V ((1 / rStar + lam) / ρ) hVK hBell fun j ↦
            ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ by
              have hdiff := (hthresh j).1 (WithTop.coe_lt_top j); rw [avgActionDiff_def] at hdiff
              linarith⟩
        rw [← neverTransmitPolicy_def N] at hg
        exact le_of_eq (tendsto_nhds_unique ht_inf.2.1 hg.2.1)
      | coe m =>
        have hg := policyOfActive_avgCost_tendsto μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
          (fun k ↦ decide (m ≤ k)) lam θ' V ((1 / rStar + lam) / ρ) hVK hBell fun j ↦
            ⟨fun hj ↦ by
              have hdiff := (hthresh j).2 (WithTop.coe_le_coe.mpr (of_decide_eq_true hj))
              rw [avgActionDiff_def] at hdiff; linarith,
             fun hj ↦ by
              have hdiff := (hthresh j).1
                (WithTop.coe_lt_coe.mpr (Nat.lt_of_not_ge (of_decide_eq_false hj)))
              rw [avgActionDiff_def] at hdiff; linarith⟩
        rw [← thresholdCausalPolicy_def N m] at hg
        have ht_m :=
          (thresholdCausalPolicy_avgCost_tendsto N hN2 μ₀ p rStar hp hr hr1 hpr ρ hρ₀ hρ₁ lam m).2.1
        rw [← tendsto_nhds_unique ht_m hg.2.1]; exact (hstrict_k m).le
    have hc_eq : optimalAvgCost N rStar ρ lam = θ' := by
      rw [optimalAvgCost_def, ite_eq_right (not_lt_of_gt hgt), le_antisymm hθ'_le hθ'_ge]
    refine ⟨V, (1 / rStar + lam) / ρ, by positivity, hV0, hVK, fun j ↦ ?_⟩
    rw [hc_eq]; exact hBell j

/-- Absorbs small-horizon `T < T_min` and affine `A log T + B` bounds into `K * Real.log T`
for all `T ≥ 2`. -/
theorem regret_from_log_linear_bound {cStar A B : ℝ} {T_min : ℕ} {f : ℕ → ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (_hT_min : 2 ≤ T_min)
    (hsmall : ∀ T : ℕ, 2 ≤ T → T < T_min → f T ≤ (T_min : ℝ) * cStar)
    (hlarge : ∀ T : ℕ, T_min ≤ T → f T ≤ A * Real.log T + B) :
    ∃ K ≥ 0, ∀ T : ℕ, 2 ≤ T → f T ≤ K * Real.log T := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K₁ : ℝ := (T_min : ℝ) * max cStar 0 / Real.log 2
  let K₂ : ℝ := A + B / Real.log 2
  refine ⟨max K₁ K₂, le_max_of_le_right (add_nonneg hA (div_nonneg hB hlog2_pos.le)), fun T hT ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hT)
  have hlog_pos : 0 < Real.log T := hlog2_pos.trans_le hlog_ge
  rcases lt_or_ge T T_min with hlt | hge
  · have h1 := (hsmall T hT hlt).trans (mul_le_mul_of_nonneg_left (le_max_left cStar 0)
      (Nat.cast_nonneg T_min))
    have hK₁ : (T_min : ℝ) * max cStar 0 ≤ K₁ * Real.log T := by
      dsimp [K₁]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog_ge (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
    exact h1.trans (hK₁.trans (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hlog_pos.le))
  · have hB_le : B ≤ (B / Real.log 2) * Real.log T := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog_ge hB
    have hK₂ : A * Real.log T + B ≤ K₂ * Real.log T := by
      dsimp [K₂]; rw [add_mul]; exact add_le_add le_rfl hB_le
    exact (hlarge T hge).trans
      (hK₂.trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hlog_pos.le))

/-- Expected cumulative regret `R_π(T)` at horizon `T` relative to `optimalAvgCost`
(Section 4, Eq. 27). -/
def feedbackRegret {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N)) {p rStar : ℝ} (hp : 0 ≤ p)
    (hr : 0 ≤ rStar) (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (lam : ℝ) (φ : ℕ → FeedbackCausalPolicy N) (T : ℕ) : ℝ :=
  (∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost (φ T) lam t ω
      ∂(jointMeasure N μ₀ p rStar hp hr hpr ρ hρ₀ hρ₁)) -
    (T : ℝ) * optimalAvgCost N rStar ρ lam

@[simp]
theorem feedbackRegret_def {N : ℕ} [NeZero N] (μ₀ : Measure (Fin N)) {p rStar : ℝ} (hp : 0 ≤ p)
    (hr : 0 ≤ rStar) (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (lam : ℝ) (φ : ℕ → FeedbackCausalPolicy N) (T : ℕ) :
    feedbackRegret μ₀ hp hr hpr hρ₀ hρ₁ lam φ T =
      (∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost (φ T) lam t ω
          ∂(jointMeasure N μ₀ p rStar hp hr hpr ρ hρ₀ hρ₁)) -
        (T : ℝ) * optimalAvgCost N rStar ρ lam := by
  rfl

end StageCostHelpers

end Papers.arxiv_2210_09681

end
