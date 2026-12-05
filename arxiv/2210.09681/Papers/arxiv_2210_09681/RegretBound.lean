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

public import Papers.arxiv_2210_09681.RegretFiniteCase
public import Papers.arxiv_2210_09681.RegretHelpers

import Papers.arxiv_2210_09681.FeedbackBellman
import Papers.arxiv_2210_09681.PolicySteadyState

/-!
# Logarithmic Regret Bound for Repaired Algorithm 2 (Theorem 7)

Formalizes Section 5 Theorem 7 of Kriouile and Assaad,
*"Minimizing the Age of Incorrect Information for Unknown Markovian Source"*
(`arXiv:2210.09681v1`), proving `O(log T)` regret for `repairedLearningPolicy N ρ lam T` across
both non-critical parameter regimes `r^* < r_l` and `r_l < r^*` (for `N ≥ 3`, `0 < ρ < 1`,
`0 < λ`, and `r^* > 0`), including tie points `λ = λ(n_0, r^*)`:

- **Regime 2 (`r_l < r^*`)**: Couples `repairedLearningPolicy` at `L_0` with `neverAfterPolicy`
  on the `𝒢_{L_0}`-measurable event `{phaseAt L_0 = .infinite}`, proving Eq. (32) uniformly over
  the random starting age `L_0 - g(L_0)` via `exists_sum_maoiiSeq_sub_limit_le`.
- **Two-sided regret**: Combines Regime 1 (`repairedLearningPolicy_regret_bound_of_lt_rLimit` in
  `RegretFiniteCase`) and Regime 2 (`repairedLearningPolicy_regret_bound_of_rLimit_lt`) into the
  Eq. (27) upper bound `R_π(T) ≤ K log T` (`repairedLearningPolicy_regret_bound`), and pairs it
  with the two-sided Bellman lower bound (`|R_π(T)| ≤ K log T`,
  `repairedLearningPolicy_abs_regret_bound`).

## Main declarations

- `repairedLearningPolicy_regret_bound_of_rLimit_lt`
- `repairedLearningPolicy_regret_bound`
- `repairedLearningPolicy_abs_regret_bound`

## Source correspondence

- `age_belief.tex`:
  - Section 4, Eq. (27):
    `repairedLearningPolicy_regret_bound`.
  - Section 5, Theorem 7, Eqs. (31)–(32):
    `repairedLearningPolicy_regret_bound_of_rLimit_lt`, `repairedLearningPolicy_regret_bound`,
    `repairedLearningPolicy_abs_regret_bound`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2210_09681

/-! ### Section 3: Infinite-Threshold Regime via Post-`L_0` Never-Transmit Coupling -/

section InfiniteThresholdRegret

private def neverAfterPolicy (N : ℕ) (ρ lam : ℝ) (T L₀ : ℕ) : FeedbackCausalPolicy N where
  act
    | 0, _ => true
    | u + 1, hist =>
      if u < L₀ then (repairedLearningPolicy N ρ lam T).act (u + 1) hist else false

private lemma neverAfterPolicy_act_zero (N : ℕ) (ρ lam : ℝ) (T L₀ : ℕ)
    (hist : Fin 0 → Option (Fin N × Bool)) :
    (neverAfterPolicy N ρ lam T L₀).act 0 hist = true := by rfl

private lemma neverAfterPolicy_act_lt (N : ℕ) (ρ lam : ℝ) (T L₀ : ℕ) {u : ℕ} (hu : u < L₀)
    (hist : Fin (u + 1) → Option (Fin N × Bool)) :
    (neverAfterPolicy N ρ lam T L₀).act (u + 1) hist =
      (repairedLearningPolicy N ρ lam T).act (u + 1) hist := by
  dsimp [neverAfterPolicy]; exact ite_eq_left hu

private lemma neverAfterPolicy_act_ge (N : ℕ) (ρ lam : ℝ) (T L₀ : ℕ) {u : ℕ} (hu : L₀ ≤ u)
    (hist : Fin (u + 1) → Option (Fin N × Bool)) :
    (neverAfterPolicy N ρ lam T L₀).act (u + 1) hist = false := by
  dsimp [neverAfterPolicy]; exact ite_eq_right (not_lt_of_ge hu)

private lemma neverAfterPolicy_lastReceptionTime_add (N : ℕ) (ρ lam : ℝ) (T L₀ : ℕ)
    (X : ℕ → Fin N) (c : ℕ → Bool) (s : ℕ) :
    feedbackLastReceptionTime (neverAfterPolicy N ρ lam T L₀) X c (L₀ + s) =
      feedbackLastReceptionTime (neverAfterPolicy N ρ lam T L₀) X c L₀ := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [← add_assoc, feedbackLastReceptionTime_succ,
      neverAfterPolicy_act_ge N ρ lam T L₀ (Nat.le_add_right L₀ s), Bool.false_and]
    simpa using ih

private lemma neverAfterPolicy_eq_on_infinite {N : ℕ} {ρ lam : ℝ} {T L₀ : ℕ}
    {ω : SourceChannelSpace N} (hinf : phaseAt N ρ lam T L₀ ω = .infinite) :
    ∀ t : ℕ,
      obsFeedbackOutcome (neverAfterPolicy N ρ lam T L₀) ω.1 ω.2 t =
        obsFeedbackOutcome (repairedLearningPolicy N ρ lam T) ω.1 ω.2 t ∧
      feedbackStageCost (neverAfterPolicy N ρ lam T L₀) lam t ω =
        feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω := by
  let φ := repairedLearningPolicy N ρ lam T
  let φ_inf := neverAfterPolicy N ρ lam T L₀
  have hact_agree : ∀ u : ℕ,
      (∀ s < u, obsFeedbackOutcome φ_inf ω.1 ω.2 s = obsFeedbackOutcome φ ω.1 ω.2 s) →
      φ_inf.act u (obsFeedbackHistory φ_inf ω.1 ω.2 u) =
        φ.act u (obsFeedbackHistory φ ω.1 ω.2 u) := fun u hprev ↦ by
    have hhist : obsFeedbackHistory φ_inf ω.1 ω.2 u = obsFeedbackHistory φ ω.1 ω.2 u :=
      funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hprev i.1 i.2
    rw [hhist]
    cases u with
    | zero => rw [neverAfterPolicy_act_zero, repairedLearningPolicy_act_zero]
    | succ v =>
      by_cases hv : v < L₀
      · exact neverAfterPolicy_act_lt N ρ lam T L₀ hv _
      · have hv_ge : L₀ ≤ v := Nat.le_of_not_gt hv
        have hv_inf : phaseAt N ρ lam T v ω = .infinite :=
          phaseAt_eq_infinite_of_le N ρ lam T ω hv_ge hinf
        rw [neverAfterPolicy_act_ge N ρ lam T L₀ hv_ge, repairedLearningPolicy_act_succ,
          ← phaseAt_def, hv_inf, learningCurrentThreshold_def]
        exact (decide_eq_false (not_le_of_gt (WithTop.coe_lt_top _))).symm
  have hout : ∀ t : ℕ, obsFeedbackOutcome φ_inf ω.1 ω.2 t = obsFeedbackOutcome φ ω.1 ω.2 t := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t ih =>
      cases t with
      | zero => simp
      | succ u =>
        have hprev : ∀ s < u + 1, obsFeedbackOutcome φ_inf ω.1 ω.2 s =
            obsFeedbackOutcome φ ω.1 ω.2 s := fun s hs ↦ ih s hs
        have hhist : obsFeedbackHistory φ_inf ω.1 ω.2 (u + 1) =
            obsFeedbackHistory φ ω.1 ω.2 (u + 1) :=
          funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hprev i.1 i.2
        have hact := hact_agree (u + 1) hprev
        rw [hhist] at hact
        rw [obsFeedbackOutcome_succ, obsFeedbackOutcome_succ]
        dsimp only; rw [hhist, hact]
  have hrec : ∀ t : ℕ, feedbackLastReceptionTime φ_inf ω.1 ω.2 t =
      feedbackLastReceptionTime φ ω.1 ω.2 t := by
    intro t
    induction t with
    | zero => simp
    | succ u ih =>
      have hhu : obsFeedbackHistory φ_inf ω.1 ω.2 (u + 1) = obsFeedbackHistory φ ω.1 ω.2 (u + 1) :=
        funext fun i ↦ by simp only [obsFeedbackHistory_apply]; exact hout i.1
      have hau := hact_agree (u + 1) fun s _ ↦ hout s
      rw [hhu] at hau
      rw [feedbackLastReceptionTime_succ, feedbackLastReceptionTime_succ, hhu, hau, ih]
  intro t
  refine ⟨hout t, ?_⟩
  have hact := hact_agree t fun s _ ↦ hout s
  have haoii : feedbackAoiiRV φ_inf ω.1 ω.2 t = feedbackAoiiRV φ ω.1 ω.2 t := by
    simp only [feedbackAoiiRV_apply, feedbackLastCorrectTime_def, feedbackMonitorEstimate_apply,
      hrec t]
  rw [feedbackStageCost_apply, feedbackStageCost_apply]
  change (feedbackAoiiRV φ_inf ω.1 ω.2 t : ℝ) +
      (if φ_inf.act t (obsFeedbackHistory φ_inf ω.1 ω.2 t) then lam else 0) =
    (feedbackAoiiRV φ ω.1 ω.2 t : ℝ) +
      (if φ.act t (obsFeedbackHistory φ ω.1 ω.2 t) then lam else 0)
  rw [haoii, hact]

private lemma neverAfterPolicy_tail_sum_le {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    (lam : ℝ) (T L₀ : ℕ) {K_geom : ℝ}
    (hK_geom : ∀ s₀ M : ℕ,
      ∑ s ∈ Finset.range M, |maoiiSeq N p rStar (s₀ + s) - (N - 1 : ℝ) / ((N : ℝ) * rStar)| ≤
        K_geom) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
    let cInf := (N - 1 : ℝ) / ((N : ℝ) * rStar)
    let φ_inf := neverAfterPolicy N ρ lam T L₀
    ∑ t ∈ Finset.Icc (L₀ + 1) T, ∫ ω, feedbackStageCost φ_inf lam t ω ∂μ ≤
      (T : ℝ) * cInf + K_geom := by
  have hNe : NeZero N := ⟨by omega⟩
  have hN2 : 2 ≤ N := by omega
  have hr1 : rStar < 1 := r_lt_one_of_three_le hN hp hr.le hpr
  intro _ μ cInf φ_inf
  let gL0 : SourceChannelSpace N → ℕ := fun ω ↦
    feedbackLastReceptionTime φ_inf (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) L₀
  have hg_meas : Measurable gL0 := measurable_feedbackLastReceptionTime φ_inf L₀
  have hg_le : ∀ ω, gL0 ω ≤ L₀ := fun ω ↦ feedbackLastReceptionTime_le φ_inf _ _ L₀
  have hterm : ∀ s : ℕ, ∫ ω, feedbackStageCost φ_inf lam (L₀ + 1 + s) ω ∂μ =
      ∫ ω, maoiiSeq N p rStar ((L₀ - gL0 ω + 1) + s) ∂μ := fun s ↦ by
    have hact_f : ∀ ω, φ_inf.act (L₀ + 1 + s) (obsFeedbackHistory φ_inf
        (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (L₀ + 1 + s)) = false :=
      fun ω ↦ by
        have hge : L₀ + 1 ≤ L₀ + 1 + s := Nat.le_add_right _ _
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : L₀ + 1 + s ≠ 0) with ⟨u, hu⟩
        revert hge hu
        generalize L₀ + 1 + s = k
        rintro hge rfl
        exact neverAfterPolicy_act_ge N ρ lam T L₀ (by omega) _
    have hstage := integral_feedbackStageCost_eq_add μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
      lam φ_inf (L₀ + 1 + s)
    dsimp only at hstage
    simp only [hact_f, Bool.false_eq_true, ↓reduceIte, integral_zero, add_zero] at hstage
    rw [hstage]
    refine integral_congr_ae (ae_of_all μ fun ω ↦ ?_)
    dsimp only
    have hrec_eq : feedbackLastReceptionTime φ_inf (fun u ↦ sourceState N u ω)
        (fun u ↦ channelGood N u ω) (L₀ + 1 + s) = gL0 ω := by
      rw [show L₀ + 1 + s = L₀ + (1 + s) by omega]
      exact neverAfterPolicy_lastReceptionTime_add N ρ lam T L₀ _ _ (1 + s)
    change maoiiSeq N p rStar (L₀ + 1 + s - feedbackLastReceptionTime φ_inf
        (fun u ↦ sourceState N u ω) (fun u ↦ channelGood N u ω) (L₀ + 1 + s)) = _
    rw [hrec_eq, show (L₀ + 1 + s) - gL0 ω = (L₀ - gL0 ω + 1) + s by have := hg_le ω; omega]
  have hint_maoii : ∀ s : ℕ, Integrable (fun ω ↦ maoiiSeq N p rStar ((L₀ - gL0 ω + 1) + s))
      μ := fun s ↦ by
    have hm : Measurable (fun ω ↦ maoiiSeq N p rStar ((L₀ - gL0 ω + 1) + s)) :=
      (measurable_of_countable (fun g ↦ maoiiSeq N p rStar ((L₀ - g + 1) + s))).comp hg_meas
    exact Integrable.of_bound hm.aestronglyMeasurable (1 / rStar)
      (ae_of_all μ fun ω ↦ by
        rw [Real.norm_of_nonneg (maoiiSeq_nonneg N hp hr.le hpr _)]
        exact (maoiiSeq_lt_inv_r N hN2 hp hr hr1 hpr _).le)
  have hint_s : ∀ s : ℕ, Integrable (fun ω ↦ maoiiSeq N p rStar ((L₀ - gL0 ω + 1) + s) - cInf)
      μ := fun s ↦ (hint_maoii s).sub (integrable_const cInf)
  have hsum_range : (∑ s ∈ Finset.range (T - L₀),
      ∫ ω, feedbackStageCost φ_inf lam (L₀ + 1 + s) ω ∂μ) - ((T - L₀ : ℕ) : ℝ) * cInf ≤
      K_geom := by
    simp_rw [hterm]
    have hrew : (∑ s ∈ Finset.range (T - L₀),
          ∫ ω, maoiiSeq N p rStar ((L₀ - gL0 ω + 1) + s) ∂μ) - ((T - L₀ : ℕ) : ℝ) * cInf =
        ∑ s ∈ Finset.range (T - L₀),
          ∫ ω, (maoiiSeq N p rStar ((L₀ - gL0 ω + 1) + s) - cInf) ∂μ := by
      simp_rw [integral_sub (hint_maoii _) (integrable_const cInf), integral_const, probReal_univ,
        smul_eq_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hrew, ← integral_finsetSum _ fun s _ ↦ hint_s s]
    refine (integral_mono (integrable_finsetSum _ fun s _ ↦ hint_s s) (integrable_const K_geom)
      fun ω ↦ (Finset.sum_le_sum fun s _ ↦ le_abs_self _).trans
        (hK_geom (L₀ - gL0 ω + 1) (T - L₀))).trans_eq (by simp)
  have hIcc_eq : ∑ t ∈ Finset.Icc (L₀ + 1) T, ∫ ω, feedbackStageCost φ_inf lam t ω ∂μ =
      ∑ s ∈ Finset.range (T - L₀), ∫ ω, feedbackStageCost φ_inf lam (L₀ + 1 + s) ω ∂μ := by
    refine Finset.sum_bij (fun t _ ↦ t - (L₀ + 1)) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht; exact Finset.mem_range.mpr (by omega)
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro s hs; rw [Finset.mem_range] at hs
      exact ⟨L₀ + 1 + s, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Nat.add_sub_cancel' ht.1]
  have hcInf_nn : 0 ≤ cInf := by
    have hN3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN
    have hN1 : 0 ≤ (N : ℝ) - 1 := by linarith
    positivity
  have hsub_le : ((T - L₀ : ℕ) : ℝ) * cInf ≤ (T : ℝ) * cInf :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le T L₀)) hcInf_nn
  linarith

/-- **Theorem 7 (Regime 2: `r_l < r^*`)**: `repairedLearningPolicy` achieves `O(log T)` regret
whenever `3 ≤ N`, `0 < ρ < 1`, `0 < λ`, and `r_l < r^*`. -/
theorem repairedLearningPolicy_regret_bound_of_rLimit_lt {N : ℕ} (hN : 3 ≤ N)
    (μ₀ : Measure (Fin N)) [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p)
    (hr : 0 < rStar) (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ)
    (hρ₁ : ρ < 1) {lam : ℝ} (hlam : 0 < lam) (hrl : rLimit N ρ lam < rStar) :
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
  have hc_eq : cStar = (N - 1 : ℝ) / ((N : ℝ) * rStar) := by
    dsimp [cStar]; rw [optimalAvgCost_def, ite_eq_right (not_lt_of_gt hrl)]
  have hc_nn : 0 ≤ cStar := optimalAvgCost_nonneg hN hp hr hpr hρ₀ hρ₁ hlam
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := prop5_explore0ExitTime_tail hN μ₀ hp hr hpr hρ₀ hρ₁ hrl.ne'
  obtain ⟨K_geom, hK_geom_nn, hK_geom⟩ := exists_sum_maoiiSeq_sub_limit_le N hN2 hp hr hr1 hpr
  obtain ⟨T_min, hT_min, hT_ceil⟩ := exists_horizon_ceil_mul_log_le hC₀_nn
  let A : ℝ := C₀ * (1 / rStar + lam)
  let B : ℝ := 2 * (1 / rStar + lam) + K_geom + 8 * (1 + lam)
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
    let L₀ := Nat.ceil (C₀ * Real.log T)
    let φ := repairedLearningPolicy N ρ lam T
    have hL₀_T : L₀ ≤ T := hT_ceil T hT_ge
    have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (Nat.one_le_cast.mpr hT1)
    have hL₀_ub : ((L₀ + 1 : ℕ) : ℝ) ≤ C₀ * Real.log T + 2 := by
      have hceil := Nat.ceil_lt_add_one (mul_nonneg hC₀_nn hlog_nn)
      have : ((L₀ + 1 : ℕ) : ℝ) = (L₀ : ℝ) + 1 := by push_cast; ring
      linarith
    have hpref : ∑ t ∈ Finset.range (L₀ + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤
        (C₀ * Real.log T + 2) * (1 / rStar + lam) :=
      (sum_integral_feedbackStageCost_range_le hN2 μ₀ hp hr hr1 hpr hρ₀.le hρ₁.le hlam.le φ
        (L₀ + 1)).trans (mul_le_mul_of_nonneg_right hL₀_ub (by positivity))
    have hrange_split : ∑ t ∈ Finset.range (T + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ =
        (∑ t ∈ Finset.range (L₀ + 1), ∫ ω, feedbackStageCost φ lam t ω ∂μ) +
          ∑ t ∈ Finset.Icc (L₀ + 1) T, ∫ ω, feedbackStageCost φ lam t ω ∂μ := by
      have hunion : Finset.range (T + 1) = Finset.range (L₀ + 1) ∪ Finset.Icc (L₀ + 1) T := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
      have hdisj : Disjoint (Finset.range (L₀ + 1)) (Finset.Icc (L₀ + 1) T) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
      rw [hunion, Finset.sum_union hdisj]
    have htail_sum : ∑ t ∈ Finset.Icc (L₀ + 1) T, ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤
        (T : ℝ) * cStar + K_geom + 8 * (1 + lam) := by
      rcases eq_or_lt_of_le hL₀_T with hL₀_eq | hL₀_lt
      · have hemp : Finset.Icc (L₀ + 1) T = ∅ := Finset.Icc_eq_empty (by omega)
        rw [hemp, Finset.sum_empty]
        have hTc_nn : 0 ≤ (T : ℝ) * cStar := mul_nonneg (Nat.cast_nonneg _) hc_nn
        linarith
      · let E_L0 : Set (SourceChannelSpace N) := {ω | phaseAt N ρ lam T L₀ ω = .infinite}
        let φ_inf := neverAfterPolicy N ρ lam T L₀
        have hE_meas : MeasurableSet E_L0 := by
          let pred : (Fin (L₀ + 1) → Option (Fin N × Bool)) → Bool := fun hist ↦
            decide (foldHistPhase N (repairedPhaseStep N ρ lam T) hist = .infinite)
          have hm : Measurable (fun ω : SourceChannelSpace N ↦
              pred (obsFeedbackHistory φ (fun u ↦ sourceState N u ω)
                (fun u ↦ channelGood N u ω) (L₀ + 1))) :=
            (measurable_comp_obsFeedbackHistory_filtration φ L₀ pred).mono
              ((sourceChannelFiltration N).le L₀) le_rfl
          have hpre : E_L0 = (fun ω ↦ pred (obsFeedbackHistory φ (fun u ↦ sourceState N u ω)
              (fun u ↦ channelGood N u ω) (L₀ + 1))) ⁻¹' {true} := by
            ext ω; simp [E_L0, pred, phaseAt_def]; rfl
          rw [hpre]; exact hm (measurableSet_singleton true)
        have hE_sub : E_L0ᶜ ⊆
            (goodEstimatorEvent N
              (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)ᶜ ∪
            {ω ∈ goodEstimatorEvent N
              (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T |
              L₀ < explore0ExitTime N ρ lam T ω} := by
          intro ω hnot
          by_cases hG : ω ∈ goodEstimatorEvent N
              (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T
          · refine Or.inr ⟨hG, ?_⟩
            by_contra! hle
            have hlt_T : explore0ExitTime N ρ lam T ω < T := hle.trans_lt hL₀_lt
            have hne := phaseAt_explore0ExitTime_ne_explore0_of_lt hlt_T
            have hmem := phaseAt_mem_explore0_or_infinite_on_good_of_gt hT1 hrl hG
              (explore0ExitTime N ρ lam T ω) hlt_T.le
            have hinf_T0 : phaseAt N ρ lam T (explore0ExitTime N ρ lam T ω) ω = .infinite :=
              hmem.resolve_left hne
            exact hnot (phaseAt_eq_infinite_of_le N ρ lam T ω hle hinf_T0)
          · exact Or.inl hG
        have hG_tail : μ.real (goodEstimatorEvent N
            (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T)ᶜ ≤
            2 / (T : ℝ) ^ 2 := by
          have h7 := learning_goodEstimatorEvent_compl_le_pow_seven hN μ₀ hp hr.le hpr hρ₀ hρ₁
            hlam hT2
          have hT1_r : (1 : ℝ) ≤ T := Nat.one_le_cast.mpr hT1
          have hpow : (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 7 := pow_le_pow_right₀ hT1_r (by omega)
          exact h7.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
        have hT0_tail := hC₀ T hT2 hL₀_T
        change μ.real {ω ∈ goodEstimatorEvent N
            (stoppedSampleSeq (repairedExploreContinuation N ρ lam T)) rStar T |
            L₀ < explore0ExitTime N ρ lam T ω} ≤ 2 / (T : ℝ) ^ 2 at hT0_tail
        have hE_tail : μ.real E_L0ᶜ ≤ 4 / (T : ℝ) ^ 2 :=
          ((measureReal_mono (μ := μ) hE_sub).trans (measureReal_union_le _ _)).trans
            ((add_le_add hG_tail hT0_tail).trans_eq (by ring))
        have hinf_tail := neverAfterPolicy_tail_sum_le hN μ₀ hp hr hpr hρ₀ hρ₁ lam T L₀ hK_geom
        have hbad_sum : ∑ t ∈ Finset.Icc (L₀ + 1) T, ∫ ω in E_L0ᶜ, feedbackStageCost φ lam t ω ∂μ ≤
            8 * (1 + lam) := by
          have hsub : ∑ t ∈ Finset.Icc (L₀ + 1) T, ∫ ω in E_L0ᶜ, feedbackStageCost φ lam t ω ∂μ ≤
              ∑ t ∈ Finset.range (T + 1), ∫ ω in E_L0ᶜ, feedbackStageCost φ lam t ω ∂μ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun t ht ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at ht; omega))
              fun t _ _ ↦ setIntegral_nonneg hE_meas.compl fun ω _ ↦
                feedbackStageCost_nonneg φ hlam.le t ω
          have hbound := sum_setIntegral_feedbackStageCost_bad_le μ φ hlam.le hT1 hE_tail
          linarith
        have hsplit_t : ∀ t ∈ Finset.Icc (L₀ + 1) T,
            ∫ ω, feedbackStageCost φ lam t ω ∂μ ≤
              ∫ ω, feedbackStageCost φ_inf lam t ω ∂μ +
                ∫ ω in E_L0ᶜ, feedbackStageCost φ lam t ω ∂μ := fun t _ ↦ by
          have h1 := (integral_add_compl hE_meas (integrable_feedbackStageCost μ φ lam t)).symm
          have hcongr : ∫ ω in E_L0, feedbackStageCost φ lam t ω ∂μ =
              ∫ ω in E_L0, feedbackStageCost φ_inf lam t ω ∂μ :=
            setIntegral_congr_fun hE_meas fun ω hω ↦
              (neverAfterPolicy_eq_on_infinite hω t).2.symm
          have hle_full : ∫ ω in E_L0, feedbackStageCost φ_inf lam t ω ∂μ ≤
              ∫ ω, feedbackStageCost φ_inf lam t ω ∂μ :=
            setIntegral_le_integral (integrable_feedbackStageCost μ φ_inf lam t)
              (ae_of_all μ (feedbackStageCost_nonneg φ_inf hlam.le t))
          linarith [h1, hcongr, hle_full]
        have h1 := Finset.sum_le_sum hsplit_t
        rw [Finset.sum_add_distrib] at h1
        rw [← hc_eq] at hinf_tail
        linarith [h1, hinf_tail, hbad_sum]
    have hA_eq : (C₀ * Real.log T + 2) * (1 / rStar + lam) + K_geom + 8 * (1 + lam) =
        A * Real.log T + B := by dsimp [A, B]; ring
    linarith [hrange_split, hpref, htail_sum, hA_eq]
  obtain ⟨K, hK_nn, hK⟩ := regret_from_log_linear_bound (cStar := 1 / rStar + lam) hA_nn hB_nn
    hT_min hsmall hlarge
  exact ⟨K, hK_nn, hK⟩

end InfiniteThresholdRegret

/-! ### Section 4: Theorem 7 (`repairedLearningPolicy_regret_bound`) & Two-Sided Regret -/

section MainTheorem

/-- **Theorem 7 (`theo:bound_regret`)**: For any symmetric Markovian source with `3 ≤ N`,
`0 < r^*`, `r^* ≠ r_l`, channel parameter `0 < ρ < 1`, and transmission penalty `λ > 0`, the
expected cumulative regret of `repairedLearningPolicy` satisfies `R_π(T) ≤ K log T` for all
`T ≥ 2`, with a constant `K ≥ 0` independent of `T`. -/
theorem repairedLearningPolicy_regret_bound {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hlam : 0 < lam) (hne : rStar ≠ rLimit N ρ lam) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
    let cStar := optimalAvgCost N rStar ρ lam
    ∃ K ≥ 0, ∀ T : ℕ, 2 ≤ T →
      (∑ t ∈ Finset.range (T + 1),
          ∫ ω, feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω ∂μ) -
        (T : ℝ) * cStar ≤ K * Real.log T := by
  have hNe : NeZero N := ⟨by omega⟩
  intro _
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simpa only [feedbackRegret_def] using
      repairedLearningPolicy_regret_bound_of_lt_rLimit hN μ₀ hp hr hpr hρ₀ hρ₁ hlam hlt
  · simpa only [feedbackRegret_def] using
      repairedLearningPolicy_regret_bound_of_rLimit_lt hN μ₀ hp hr hpr hρ₀ hρ₁ hlam hgt

/-- **Two-sided logarithmic regret bound**: pairs Theorem 7 with the finite-horizon Bellman
lower bound, yielding `|R_π(T)| ≤ K log T` for all `T ≥ 2`. -/
theorem repairedLearningPolicy_abs_regret_bound {N : ℕ} (hN : 3 ≤ N) (μ₀ : Measure (Fin N))
    [IsProbabilityMeasure μ₀] {p rStar : ℝ} (hp : 0 ≤ p) (hr : 0 < rStar)
    (hpr : p + (N - 1 : ℝ) * rStar = 1) {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1)
    {lam : ℝ} (hlam : 0 < lam) (hne : rStar ≠ rLimit N ρ lam) :
    let _ : NeZero N := ⟨by omega⟩
    let μ := jointMeasure N μ₀ p rStar hp hr.le hpr ρ hρ₀.le hρ₁.le
    let cStar := optimalAvgCost N rStar ρ lam
    ∃ K ≥ 0, ∀ T : ℕ, 2 ≤ T →
      |(∑ t ∈ Finset.range (T + 1),
          ∫ ω, feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω ∂μ) -
        (T : ℝ) * cStar| ≤ K * Real.log T := by
  have hNe : NeZero N := ⟨by omega⟩
  have hr1 : rStar < 1 := r_lt_one_of_three_le hN hp hr.le hpr
  intro _ μ cStar
  obtain ⟨K_up, hK_up_nn, hup⟩ :=
    repairedLearningPolicy_regret_bound hN μ₀ hp hr hpr hρ₀ hρ₁ hlam hne
  obtain ⟨V, K_V, hKV_nn, hV0, hVK, hBell⟩ :=
    avgBellman_witness_of_ne hN μ₀ hp hr hpr hρ₀ hρ₁ hlam hne
  have hc_nn : 0 ≤ cStar := optimalAvgCost_nonneg hN hp hr hpr hρ₀ hρ₁ hlam
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K_lo : ℝ := (K_V + lam) / Real.log 2
  have hK_lo_nn : 0 ≤ K_lo := div_nonneg (add_nonneg hKV_nn hlam.le) hlog2_pos.le
  refine ⟨max K_up K_lo, le_max_of_le_left hK_up_nn, fun T hT ↦ ?_⟩
  have hlog_ge : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hT)
  have hlog_pos : 0 < Real.log T := hlog2_pos.trans_le hlog_ge
  have hbell := finiteHorizon_avgCost_bellman_lower_bound_feedback N μ₀ p rStar hp hr hr1 hpr
    ρ hρ₀.le hρ₁.le lam hlam.le cStar V K_V hV0 hVK hBell
    (repairedLearningPolicy N ρ lam T) (T + 1)
  have hT_le : (T : ℝ) * cStar ≤ ((T + 1 : ℕ) : ℝ) * cStar :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ T)) hc_nn
  have hlo : -(K_lo * Real.log T) ≤
      (∑ t ∈ Finset.range (T + 1),
          ∫ ω, feedbackStageCost (repairedLearningPolicy N ρ lam T) lam t ω ∂μ) -
        (T : ℝ) * cStar := by
    have hK_lo_le : K_V + lam ≤ K_lo * Real.log T := by
      dsimp [K_lo]; rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlog_ge (add_nonneg hKV_nn hlam.le)
    linarith [hbell, hT_le, hK_lo_le]
  exact abs_le.mpr
    ⟨hlo.trans' (neg_le_neg (mul_le_mul_of_nonneg_right (le_max_right K_up K_lo) hlog_pos.le)),
      (hup T hT).trans (mul_le_mul_of_nonneg_right (le_max_left K_up K_lo) hlog_pos.le)⟩

end MainTheorem

end Papers.arxiv_2210_09681

end
