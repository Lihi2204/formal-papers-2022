module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepanshu Vasal, Randall Berry, "Master
   Equation for Discrete-Time Stackelberg Mean Field Games with single leader", arXiv:2201.05959
   (v1), https://arxiv.org/abs/2201.05959. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_05959.Equilibrium
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Soundness and Completeness of the Master Equation for Stackelberg Mean-Field Games

Sufficiency and necessity of the common-agent backward-forward master equation recursion for
discrete-time Stackelberg mean-field games with a single leader from Deepanshu Vasal and Randall
Berry, *"Master Equation for Discrete-Time Stackelberg Mean Field Games with single leader"*
(`arXiv:2201.05959v1`).

## Main declarations

- `Papers.arxiv_2201_05959.posterior_leader_state_eq_beliefUpdate`,
  `Papers.arxiv_2201_05959.followerRewardToGo_step_conditioning`,
  `Papers.arxiv_2201_05959.followerRewardToGo_succ_decomposition`: posterior step-factor
  cancellation, `mkPMF` conditioning, and follower reward-to-go step decomposition.
- `Papers.arxiv_2201_05959.isHistoryFollowerBestResponse_of_backwardRecursion`,
  `Papers.arxiv_2201_05959.isFeedbackSMFE_of_backwardForwardRecursion`,
  `Papers.arxiv_2201_05959.isHistoryFeedbackSMFE_of_backwardForwardRecursion`:
  Bellman inequalities and backward-forward sufficiency (Theorem 1).
- `Papers.arxiv_2201_05959.isHistoryFollowerBestResponse_markov_iff`,
  `Papers.arxiv_2201_05959.isFollowerBestResponseOnSubgame_oneStepLeaderDeviation`,
  `Papers.arxiv_2201_05959.exists_equilibriumGeneratingFn_of_isFeedbackSMFE`,
  `Papers.arxiv_2201_05959.exists_equilibriumGeneratingFn_of_isHistoryFeedbackSMFE`,
  `Papers.arxiv_2201_05959.isFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`,
  `Papers.arxiv_2201_05959.isHistoryFeedbackSMFE_iff_isFeedbackSMFE`,
  `Papers.arxiv_2201_05959.isHistoryFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`,
  `Papers.arxiv_2201_05959.exists_equilibriumGeneratingFn_of_isSubgameCommitmentSMFE`,
  `Papers.arxiv_2201_05959.exists_equilibriumGeneratingFn_of_isCommitmentSMFE_of_le_one`: master
  equation necessity (Theorem 2), history-Markov equivalence, and $T \le 1$ commitment bridges.

## Source correspondence

- Section III-A Footnote 1 (`Main2.tex` line 303):
  `isHistoryFollowerBestResponse_of_stageFollowerBR`,
  `isHistoryFollowerBestResponse_of_backwardRecursion`, `isHistoryFollowerBestResponse_markov_iff`.
- Section IV-A Theorems 1–2 (`Main2.tex` lines 465–497) and Appendix F (lines 1703–1796):
  `isFeedbackSMFE_of_backwardForwardRecursion`, `isHistoryFeedbackSMFE_of_backwardForwardRecursion`,
  `isCommitmentSMFE_iff_isFeedbackSMFE_of_le_one`,
  `isCommitmentSMFE_of_backwardForwardRecursion_of_le_one`, `oneStepFollowerDeviation`,
  `isStageFollowerBR_of_isFollowerBestResponse`, `oneStepLeaderDeviation`,
  `oneStepFollowerResponse`, `isFollowerBestResponseOnSubgame_oneStepLeaderDeviation`,
  `exists_equilibriumGeneratingFn_of_isFeedbackSMFE`,
  `exists_equilibriumGeneratingFn_of_isHistoryFeedbackSMFE`,
  `exists_stageFixedPoint_of_isFeedbackSMFE`,
  `isFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`,
  `isHistoryFeedbackSMFE_iff_isFeedbackSMFE`,
  `isHistoryFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn`,
  `exists_equilibriumGeneratingFn_of_isSubgameCommitmentSMFE`,
  `exists_stageFixedPoint_of_isSubgameCommitmentSMFE`,
  `exists_equilibriumGeneratingFn_of_isCommitmentSMFE_of_le_one`.
- Appendices B–E (Lemmas 2–6, `Main2.tex` lines 1095–1599): `follower_bellman_ineq`,
  `backwardFollowerValue_eq_rewardToGo`, `backwardFollowerValue_eq_historyRewardToGo`,
  `posterior_leader_state_eq_beliefUpdate`, `followerRewardToGo_step_conditioning`,
  `followerRewardToGo_succ_decomposition`, `followerHistoryRewardToGo_le_backwardFollowerValue`,
  `isFollowerBestResponse_of_backwardRecursion`, `leader_bellman_ineq`,
  `backwardLeaderValue_eq_rewardToGo`, `backwardLeaderValue_eq_historyRewardToGo`,
  `leaderRewardToGo_le_backwardLeaderValue`, `leaderHistoryRewardToGo_le_backwardLeaderValue`,
  `isFeedbackLeaderBestResponse_of_backwardRecursion`,
  `isHistoryFeedbackLeaderBestResponse_of_backwardRecursion`.

## Formalization notes

See `README.md` (`## Formalization Notes`). Backward-forward recursion yields `IsFeedbackSMFE` and
`IsHistoryFeedbackSMFE` for all $T$ and `IsCommitmentSMFE` / `IsSubgameCommitmentSMFE` for
$T \le 1$; necessity of the master equation holds for `IsFeedbackSMFE`, `IsHistoryFeedbackSMFE`, and
`IsSubgameCommitmentSMFE` for all $T$.
-/

public section

namespace Papers.arxiv_2201_05959

open scoped BigOperators ENNReal

/-! ### 1. Step-Factor Cancellation and One-Step Deviation Strategies -/

section StepFactorCancellation

variable {Xl Xf Al : Type*} [Fintype Xl]

/-- Identifies the conditional posterior ratio on $x_{t+1}^l$ with `beliefUpdate` times `Pcont`. -/
theorem posterior_leader_state_eq_beliefUpdate (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) (γl : LeaderPrescription Xl Al) (al : Al) (xl' : Xl)
    (phiVal σfVal QfVal Pcont : ℝ) (hphi : phiVal ≠ 0) (hσf : σfVal ≠ 0) (hQf : QfVal ≠ 0)
    (hpos : 0 < leaderActionProb π γl al) :
    (∑ xl : Xl, (π xl).toReal * phiVal * σfVal * (γl xl al).toReal * QfVal *
        (Ql z xl al xl').toReal * Pcont) /
      (∑ xl : Xl, (π xl).toReal * phiVal * σfVal * (γl xl al).toReal * QfVal) =
    ((beliefUpdate Ql π z γl al) xl').toReal * Pcont := by
  have hfac : phiVal * σfVal * QfVal ≠ 0 := mul_ne_zero (mul_ne_zero hphi hσf) hQf
  have hnum : (∑ xl : Xl, (π xl).toReal * phiVal * σfVal * (γl xl al).toReal * QfVal *
        (Ql z xl al xl').toReal * Pcont) =
      (phiVal * σfVal * QfVal) * (beliefUpdateNumer Ql π z γl al xl' * Pcont) := by
    rw [beliefUpdateNumer_def, Finset.sum_mul, Finset.mul_sum]; congr 1; ext xl; ring
  have hden : (∑ xl : Xl, (π xl).toReal * phiVal * σfVal * (γl xl al).toReal * QfVal) =
      (phiVal * σfVal * QfVal) * leaderActionProb π γl al := by
    rw [leaderActionProb_def, Finset.mul_sum]; congr 1; ext xl; ring
  rw [hnum, hden, mul_div_mul_left _ _ hfac, ← div_mul_eq_mul_div,
    toReal_beliefUpdate_apply_of_pos Ql π z γl al hpos]

end StepFactorCancellation

section OneStepDeviations

variable {T : ℕ} {Xl Xf Al Af : Type*}

/-- One-step Markovian follower deviation playing `df` at stage `t` and following `θ` elsewhere. -/
@[nolint defsWithUnderscore]
def oneStepFollowerDeviation (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (df : PMF Af) : MarkovFollowerStrategy T Xl Xf Af :=
  fun s π z xf ↦ if s = t then df else (θ s π z).2 xf

/-- One-step Markovian leader deviation playing `γl'` at `(t, π₀, z₀)` and `θ` elsewhere. -/
@[nolint defsWithUnderscore]
noncomputable def oneStepLeaderDeviation (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π₀ : LeaderBelief Xl) (z₀ : MeanFieldState Xf) (γl' : LeaderPrescription Xl Al) :
    MarkovLeaderStrategy T Xl Xf Al :=
  fun s π z ↦ by classical exact if s = t ∧ π = π₀ ∧ z = z₀ then γl' else (θ s π z).1

/-- One-step Markovian follower response playing `γf'` at `(t, π₀, z₀)` and `θ` elsewhere. -/
@[nolint defsWithUnderscore]
noncomputable def oneStepFollowerResponse (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π₀ : LeaderBelief Xl) (z₀ : MeanFieldState Xf) (γf' : FollowerPrescription Xf Af) :
    MarkovFollowerStrategy T Xl Xf Af :=
  fun s π z ↦ by classical exact if s = t ∧ π = π₀ ∧ z = z₀ then γf' else (θ s π z).2

private theorem oneStepLeaderDeviation_at (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t π₀ z₀ γl') : oneStepLeaderDeviation θ t π₀ z₀ γl' t π₀ z₀ = γl' := by
  simp [oneStepLeaderDeviation]
private theorem oneStepLeaderDeviation_of_ne (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t π₀ z₀ γl') {s π z} (h : ¬ (s = t ∧ π = π₀ ∧ z = z₀)) :
    oneStepLeaderDeviation θ t π₀ z₀ γl' s π z = (θ s π z).1 := by simp [oneStepLeaderDeviation, h]
private theorem oneStepFollowerResponse_at (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t π₀ z₀ γf') : oneStepFollowerResponse θ t π₀ z₀ γf' t π₀ z₀ = γf' := by
  simp [oneStepFollowerResponse]
private theorem oneStepFollowerResponse_of_ne (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t π₀ z₀ γf') {s π z} (h : ¬ (s = t ∧ π = π₀ ∧ z = z₀)) :
    oneStepFollowerResponse θ t π₀ z₀ γf' s π z = (θ s π z).2 := by
  simp [oneStepFollowerResponse, h]
end OneStepDeviations

/-! ### 2. Bellman Inequalities, Value Identities, and Sufficiency -/

section MasterEquation

variable {T : ℕ} {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Xf] [Fintype Al] [Fintype Af]
variable (G : StackelbergMFG T Xl Xf Al Af)

private abbrev pairPolicy (σl : MarkovLeaderStrategy T Xl Xf Al)
    (σf : MarkovFollowerStrategy T Xl Xf Af) : MarkovCommonAgentPolicy T Xl Xf Al Af :=
  fun s π z ↦ (σl s π z, σf s π z)

private theorem followerRewardToGo_congr_of_ge {σl₁ σl₂ : MarkovLeaderStrategy T Xl Xf Al}
    {σp₁ σp₂ σf₁ σf₂ : MarkovFollowerStrategy T Xl Xf Af} {k : ℕ}
    (hl : ∀ s : Fin T, k ≤ s.val → ∀ π z, σl₁ s π z = σl₂ s π z)
    (hp : ∀ s : Fin T, k ≤ s.val → ∀ π z, σp₁ s π z = σp₂ s π z)
    (hf : ∀ s : Fin T, k ≤ s.val → ∀ π z, σf₁ s π z = σf₂ s π z) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G σl₁ σp₁ σf₁ k π z xf = followerRewardToGo G σl₂ σp₂ σf₂ k π z xf :=
  if hlt : k < T then by
    let kFin : Fin T := ⟨k, hlt⟩
    rw [followerRewardToGo_step G _ _ _ kFin, followerRewardToGo_step G _ _ _ kFin,
      hl kFin le_rfl π z, hp kFin le_rfl π z, hf kFin le_rfl π z,
      stageFollowerBellmanObj_def, stageFollowerBellmanObj_def]
    congr 1; ext xl; congr 1; ext al; congr 1; ext af; congr 1; ext xf'
    rw [followerRewardToGo_congr_of_ge (fun s hs ↦ hl s (Nat.le_of_succ_le hs))
      (fun s hs ↦ hp s (Nat.le_of_succ_le hs)) (fun s hs ↦ hf s (Nat.le_of_succ_le hs))]
  else by simp only [followerRewardToGo_of_ge G _ _ _ (not_lt.mp hlt)]
termination_by T - k

/-- One-step follower Bellman inequality against any history-dependent stage strategy `σf_t`. -/
theorem follower_bellman_ineq (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al) (xfHist : Fin (t.val + 1) → Xf)
    (hBR : IsStageFollowerBR G t (backwardFollowerValue G θ (t.val + 1)) π (h.1 (Fin.last t.val))
      (θ t π (h.1 (Fin.last t.val))).1 (θ t π (h.1 (Fin.last t.val))).2)
    (σf_t : LeaderBelief Xl → CommonHistory t.val Xf Al → (Fin (t.val + 1) → Xf) → PMF Af) :
    let z := h.1 (Fin.last t.val)
    stageFollowerBellmanObj G t (backwardFollowerValue G θ (t.val + 1)) π z
        (meanFieldUpdate (G.followerKernel t) π z (θ t π z).1 (θ t π z).2) (θ t π z).1
        (σf_t π h xfHist) (xfHist (Fin.last t.val)) ≤
      backwardFollowerValue G θ t.val π z (xfHist (Fin.last t.val)) := by
  intro z; rw [backwardFollowerValue_step]
  exact (isStageFollowerBR_iff G t _ π z _ _).mp hBR _ (σf_t π h xfHist)

/-- `backwardFollowerValue G θ t` equals the follower's multi-step reward-to-go under `θ`. -/
theorem backwardFollowerValue_eq_rewardToGo (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : ℕ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    backwardFollowerValue G θ t π z xf = followerRewardToGo G (forwardLeaderStrategy θ)
      (forwardFollowerStrategy θ) (forwardFollowerStrategy θ) t π z xf :=
  if ht : t < T then by
    let tFin : Fin T := ⟨t, ht⟩
    rw [backwardFollowerValue_step G θ tFin, followerRewardToGo_step G _ _ _ tFin,
      forwardLeaderStrategy_apply, forwardFollowerStrategy_apply,
      stageFollowerBellmanObj_def, stageFollowerBellmanObj_def]
    congr 1; ext xl; congr 1; ext al; congr 1; ext af; congr 1; ext xf'
    rw [backwardFollowerValue_eq_rewardToGo θ (t + 1)]
  else by simp only [backwardFollowerValue_of_ge G θ (not_lt.mp ht),
    followerRewardToGo_of_ge G _ _ _ (not_lt.mp ht)]
termination_by T - t

private theorem backwardFollowerValue_pairPolicy (σl : MarkovLeaderStrategy T Xl Xf Al)
    (σf : MarkovFollowerStrategy T Xl Xf Af) (t : ℕ) :
    backwardFollowerValue G (pairPolicy σl σf) t = followerRewardToGo G σl σf σf t := by
  ext π z xf; exact backwardFollowerValue_eq_rewardToGo G (pairPolicy σl σf) t π z xf

/-- Equates `backwardFollowerValue G θ t` with `followerHistoryRewardToGo` under `θ`. -/
theorem backwardFollowerValue_eq_historyRewardToGo (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al) (xfHist : Fin (t + 1) → Xf) :
    backwardFollowerValue G θ t π (h.1 (Fin.last t)) (xfHist (Fin.last t)) =
      followerHistoryRewardToGo G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
        (forwardFollowerHistoryStrategy θ) t π h xfHist := by
  have hEq : forwardFollowerHistoryStrategy θ =
      markovToHistoryFollowerStrategy (forwardFollowerStrategy θ) := by ext; simp
  rw [backwardFollowerValue_eq_rewardToGo, hEq, followerHistoryRewardToGo_markov_eq]

private theorem followerHistoryRewardToGo_congr_of_ge {σl : MarkovLeaderStrategy T Xl Xf Al}
    {σp : MarkovFollowerStrategy T Xl Xf Af} {σf₁ σf₂ : HistoryFollowerStrategy T Xl Xf Al Af}
    {k : ℕ} (hf : ∀ s : Fin T, k ≤ s.val → σf₁ s = σf₂ s) (π : LeaderBelief Xl)
    (h : CommonHistory k Xf Al) (xfHist : Fin (k + 1) → Xf) :
    followerHistoryRewardToGo G σl σp σf₁ k π h xfHist =
      followerHistoryRewardToGo G σl σp σf₂ k π h xfHist :=
  if hlt : k < T then by
    let kFin : Fin T := ⟨k, hlt⟩
    rw [followerHistoryRewardToGo_step G σl σp σf₁ kFin,
      followerHistoryRewardToGo_step G σl σp σf₂ kFin, hf kFin le_rfl]
    dsimp only; congr 1; ext xl; congr 1; ext al; congr 1; ext af; congr 1; ext xf'
    rw [followerHistoryRewardToGo_congr_of_ge (fun s hs ↦ hf s (Nat.le_of_succ_le hs))]
  else by simp only [followerHistoryRewardToGo_of_ge G _ _ _ (not_lt.mp hlt)]
termination_by T - k

/-- Equates continuation history reward-to-go under the stage-`t` conditioned posterior `πNext` and
`σf₁` with continuation history reward-to-go under `beliefUpdate` and any `σf₂` agreeing on
stages `> t` (independent of `σf₁ t` and `σfVal`). -/
theorem followerRewardToGo_step_conditioning (σl : MarkovLeaderStrategy T Xl Xf Al)
    (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (σf₁ σf₂ : HistoryFollowerStrategy T Xl Xf Al Af)
    (t : Fin T) (h_tail : ∀ s : Fin T, t.val < s.val → σf₁ s = σf₂ s)
    (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xfHist : Fin (t.val + 1) → Xf) (al : Al) (xf' : Xf) (phiVal σfVal QfVal : ℝ)
    (hphi : phiVal ≠ 0) (hσf : σfVal ≠ 0) (hQf : QfVal ≠ 0)
    (hpos : 0 < leaderActionProb π (σl t π (h.1 (Fin.last t.val))) al) :
    let z := h.1 (Fin.last t.val)
    let γl := σl t π z
    let zNext := meanFieldUpdate (G.followerKernel t) π z γl (σf_pop t π z)
    let πNext : LeaderBelief Xl := mkPMF
      (fun xl' ↦ (∑ xl : Xl, (π xl).toReal * phiVal * σfVal * (γl xl al).toReal * QfVal *
          (G.leaderKernel t z xl al xl').toReal) /
        (∑ xl : Xl, (π xl).toReal * phiVal * σfVal * (γl xl al).toReal * QfVal))
      (fun xl' ↦ by
        have hq := posterior_leader_state_eq_beliefUpdate (G.leaderKernel t) π z γl al xl'
          phiVal σfVal QfVal 1 hphi hσf hQf hpos
        simp_rw [mul_one] at hq; rw [hq]; exact ENNReal.toReal_nonneg)
      (by
        have hq := fun xl' ↦ posterior_leader_state_eq_beliefUpdate (G.leaderKernel t) π z γl al xl'
          phiVal σfVal QfVal 1 hphi hσf hQf hpos
        simp_rw [mul_one] at hq; simp_rw [hq]; exact PMF.sum_toReal_eq_one _)
    followerHistoryRewardToGo G σl σf_pop σf₁ (t.val + 1) πNext
        (extendCommonHistory h zNext al) (extendHistory xfHist xf') =
      followerHistoryRewardToGo G σl σf_pop σf₂ (t.val + 1)
        (beliefUpdate (G.leaderKernel t) π z γl al)
        (extendCommonHistory h zNext al) (extendHistory xfHist xf') := by
  intro z γl zNext πNext
  rw [followerHistoryRewardToGo_congr_of_ge G h_tail]; congr 1; apply pmf_ext_toReal; intro xl'
  rw [toReal_mkPMF_apply]
  simpa using posterior_leader_state_eq_beliefUpdate (G.leaderKernel t) π z γl al xl'
    phiVal σfVal QfVal 1 hphi hσf hQf hpos

/-- Step decomposition of `followerRewardToGo` into instantaneous and continuation terms. -/
theorem followerRewardToGo_succ_decomposition (σl : MarkovLeaderStrategy T Xl Xf Al)
    (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af) (t : Fin T) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G σl σf_pop σf t.val π z xf =
      stageFollowerInstantReward G t π z (σl t π z) (σf t π z xf) xf +
        G.discount * ∑ xl : Xl, ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
          (π xl).toReal * (σf t π z xf af).toReal * (σl t π z xl al).toReal *
            (G.followerKernel t z xf al af xf').toReal *
            followerRewardToGo G σl σf_pop σf (t.val + 1)
              (beliefUpdate (G.leaderKernel t) π z (σl t π z) al)
              (meanFieldUpdate (G.followerKernel t) π z (σl t π z) (σf_pop t π z)) xf' := by
  rw [followerRewardToGo_step, stageFollowerBellmanObj_def, stageFollowerInstantReward_def]
  simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1
  · congr 1; ext xl; congr 1; ext al; congr 1; ext af
    simp_rw [mul_right_comm (_ * _ * _) _ (G.followerReward t z xl xf al af), ← Finset.mul_sum,
      PMF.sum_toReal_eq_one, mul_one]
  · congr 1; ext xl; congr 1; ext al; congr 1; ext af; congr 1; ext xf'; ring

/-- Stagewise follower optimality of `θ` bounds history reward-to-go by `backwardFollowerValue`. -/
theorem followerHistoryRewardToGo_le_backwardFollowerValue
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hFP : ∀ s π' z', IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π' z'
      (θ s π' z').1 (θ s π' z').2)
    (σf : HistoryFollowerStrategy T Xl Xf Al Af) (t : ℕ) (π : LeaderBelief Xl)
    (h : CommonHistory t Xf Al) (xfHist : Fin (t + 1) → Xf) :
    followerHistoryRewardToGo G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
        σf t π h xfHist ≤ backwardFollowerValue G θ t π (h.1 (Fin.last t)) (xfHist (Fin.last t)) :=
  if ht : t < T then by
    let tFin : Fin T := ⟨t, ht⟩
    let z := h.1 (Fin.last t)
    rw [followerHistoryRewardToGo_step G _ _ σf tFin]
    dsimp only [forwardLeaderStrategy_apply, forwardFollowerStrategy_apply]
    refine le_trans ?_ (follower_bellman_ineq G θ tFin π h xfHist (hFP tFin π z) (σf tFin))
    rw [stageFollowerBellmanObj_def]
    refine Finset.sum_le_sum fun xl _ ↦ Finset.sum_le_sum fun al _ ↦
      Finset.sum_le_sum fun af _ ↦ Finset.sum_le_sum fun xf' _ ↦ mul_le_mul_of_nonneg_left ?_
        (mul_nonneg (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    have ih := followerHistoryRewardToGo_le_backwardFollowerValue θ hFP σf (t + 1)
      (beliefUpdate (G.leaderKernel tFin) π z (θ tFin π z).1 al)
      (extendCommonHistory h (meanFieldUpdate (G.followerKernel tFin) π z (θ tFin π z).1
        (θ tFin π z).2) al) (extendHistory xfHist xf')
    simp only [extendCommonHistory_fst_last, extendHistory_last] at ih
    linarith [mul_le_mul_of_nonneg_left ih G.discount_nonneg]
  else by simp only [followerHistoryRewardToGo_of_ge G _ _ _ (not_lt.mp ht),
    backwardFollowerValue_of_ge G θ (not_lt.mp ht), le_refl]
termination_by T - t

/-- Stagewise follower best-response optimality of `θ` implies `IsHistoryFollowerBestResponse`. -/
theorem isHistoryFollowerBestResponse_of_stageFollowerBR (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hFP : ∀ s π' z', IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π' z'
      (θ s π' z').1 (θ s π' z').2) :
    IsHistoryFollowerBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      (forwardFollowerHistoryStrategy θ) := fun t π h xfHist σf' ↦ by
  rw [← backwardFollowerValue_eq_historyRewardToGo]
  exact followerHistoryRewardToGo_le_backwardFollowerValue G θ hFP σf' t π h xfHist

/-- Any equilibrium generating function `θ` induces a history-level follower best response. -/
theorem isHistoryFollowerBestResponse_of_backwardRecursion
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (hθ : IsBackwardEquilibriumGeneratingFn G θ) :
    IsHistoryFollowerBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      (forwardFollowerHistoryStrategy θ) :=
  isHistoryFollowerBestResponse_of_stageFollowerBR G θ fun s π' z' ↦
    ((isStageStackelbergFixedPoint_iff G s _ _ π' z' _ _).mp
      ((isBackwardEquilibriumGeneratingFn_iff G θ).mp hθ s π' z')).1

/-- Stagewise follower optimality of `θ` bounds Markov reward-to-go by `backwardFollowerValue`. -/
theorem followerRewardToGo_le_backwardFollowerValue (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hFP : ∀ s π' z', IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π' z'
      (θ s π' z').1 (θ s π' z').2)
    (σf' : MarkovFollowerStrategy T Xl Xf Af) (t : ℕ) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) σf' t π z xf ≤
      backwardFollowerValue G θ t π z xf :=
  if ht : t < T then by
    let tFin : Fin T := ⟨t, ht⟩
    rw [followerRewardToGo_step G _ _ σf' tFin, backwardFollowerValue_step G θ tFin,
      forwardLeaderStrategy_apply, forwardFollowerStrategy_apply]
    exact (stageFollowerBellmanObj_mono G tFin
      (fun π' z' xf' ↦ followerRewardToGo_le_backwardFollowerValue θ hFP σf' (t + 1) π' z' xf')
      π z _ _ _ xf).trans ((isStageFollowerBR_iff G tFin _ π z _ _).mp (hFP tFin π z) xf _)
  else by simp only [followerRewardToGo_of_ge G _ _ _ (not_lt.mp ht),
    backwardFollowerValue_of_ge G θ (not_lt.mp ht), le_refl]
termination_by T - t

/-- Stagewise follower best-response optimality of `θ` implies `IsFollowerBestResponse`. -/
theorem isFollowerBestResponse_of_stageFollowerBR (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hFP : ∀ s π' z', IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π' z'
      (θ s π' z').1 (θ s π' z').2) :
    IsFollowerBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      (forwardFollowerStrategy θ) := by
  rw [isFollowerBestResponse_iff]; intro t π z xf
  rw [isFollowerBestResponseFrom_iff, ← backwardFollowerValue_eq_rewardToGo]
  exact fun σf' ↦ followerRewardToGo_le_backwardFollowerValue G θ hFP σf' t π z xf

/-- Any equilibrium generating function `θ` induces a global Markovian follower best response. -/
theorem isFollowerBestResponse_of_backwardRecursion (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hθ : IsBackwardEquilibriumGeneratingFn G θ) :
    IsFollowerBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      (forwardFollowerStrategy θ) :=
  isFollowerBestResponse_of_stageFollowerBR G θ fun s π' z' ↦
    ((isStageStackelbergFixedPoint_iff G s _ _ π' z' _ _).mp
      ((isBackwardEquilibriumGeneratingFn_iff G θ).mp hθ s π' z')).1

/-- One-step leader Bellman inequality against any `γl'` and stage follower best response `γf'`. -/
theorem leader_bellman_ineq (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl)
    (hFP : IsStageStackelbergFixedPoint G t (backwardFollowerValue G θ (t.val + 1))
      (backwardLeaderValue G θ (t.val + 1)) π z (θ t π z).1 (θ t π z).2)
    (γl' : LeaderPrescription Xl Al) (γf' : FollowerPrescription Xf Af)
    (hBR' : IsStageFollowerBR G t (backwardFollowerValue G θ (t.val + 1)) π z γl' γf') :
    stageLeaderBellmanObj G t (backwardLeaderValue G θ (t.val + 1)) π z γl' γf' xl ≤
      backwardLeaderValue G θ t.val π z xl := by
  rw [backwardLeaderValue_step]
  exact ((isStageStackelbergFixedPoint_iff G t _ _ π z _ _).mp hFP).2 xl γl' γf' hBR'

/-- History-dependent form of the one-step leader Bellman inequality for a stage strategy `σl_t`. -/
theorem leader_bellman_ineq_history (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T)
    (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al) (xlPrefix : Fin t.val → Xl) (xl : Xl)
    (hFP : IsStageStackelbergFixedPoint G t (backwardFollowerValue G θ (t.val + 1))
      (backwardLeaderValue G θ (t.val + 1)) π (h.1 (Fin.last t.val))
      (θ t π (h.1 (Fin.last t.val))).1 (θ t π (h.1 (Fin.last t.val))).2)
    (σl_t : CommonHistory t.val Xf Al → (Fin (t.val + 1) → Xl) → PMF Al)
    (γf' : FollowerPrescription Xf Af)
    (hBR' : IsStageFollowerBR G t (backwardFollowerValue G θ (t.val + 1)) π (h.1 (Fin.last t.val))
      (fun x ↦ σl_t h (extendHistory xlPrefix x)) γf') :
    stageLeaderBellmanObj G t (backwardLeaderValue G θ (t.val + 1)) π (h.1 (Fin.last t.val))
        (fun x ↦ σl_t h (extendHistory xlPrefix x)) γf' xl ≤
      backwardLeaderValue G θ t.val π (h.1 (Fin.last t.val)) xl :=
  leader_bellman_ineq G θ t π (h.1 (Fin.last t.val)) xl hFP _ γf' hBR'

/-- `backwardLeaderValue G θ t` equals the leader's multi-step reward-to-go under `θ`. -/
theorem backwardLeaderValue_eq_rewardToGo (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : ℕ)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    backwardLeaderValue G θ t π z xl =
      leaderRewardToGo G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) t π z xl := by
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    rw [backwardLeaderValue_step G θ tFin, leaderRewardToGo_step G _ _ tFin,
      forwardLeaderStrategy_apply, forwardFollowerStrategy_apply,
      stageLeaderBellmanObj_def, stageLeaderBellmanObj_def]
    congr 1; ext al; congr 1; ext xl'; rw [backwardLeaderValue_eq_rewardToGo θ (t + 1)]
  else
    rw [backwardLeaderValue_of_ge G θ (not_lt.mp ht), leaderRewardToGo_of_ge G _ _ (not_lt.mp ht)]
termination_by T - t

private theorem backwardLeaderValue_pairPolicy (σl : MarkovLeaderStrategy T Xl Xf Al)
    (σf : MarkovFollowerStrategy T Xl Xf Af) (t : ℕ) :
    backwardLeaderValue G (pairPolicy σl σf) t = leaderRewardToGo G σl σf t := by
  ext π z xl; exact backwardLeaderValue_eq_rewardToGo G (pairPolicy σl σf) t π z xl

/-- `IsBackwardEquilibriumGeneratingFn G θ` bounds leader reward-to-go by `backwardLeaderValue`. -/
theorem leaderRewardToGo_le_backwardLeaderValue (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hθ : IsBackwardEquilibriumGeneratingFn G θ) (σl' : MarkovLeaderStrategy T Xl Xf Al)
    (σf' : MarkovFollowerStrategy T Xl Xf Af)
    (hBR' : ∀ s π' z', IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π' z'
      (σl' s π' z') (σf' s π' z'))
    (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    leaderRewardToGo G σl' σf' t π z xl ≤ backwardLeaderValue G θ t π z xl := by
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    rw [leaderRewardToGo_step G σl' σf' tFin]
    exact (stageLeaderBellmanObj_mono G tFin
      (fun π' z' xl' ↦ leaderRewardToGo_le_backwardLeaderValue θ hθ σl' σf' hBR' (t + 1) π' z' xl')
      π z _ _ xl).trans (leader_bellman_ineq G θ tFin π z xl
        ((isBackwardEquilibriumGeneratingFn_iff G θ).mp hθ tFin π z) _ _ (hBR' tFin π z))
  else
    rw [leaderRewardToGo_of_ge G _ _ (not_lt.mp ht), backwardLeaderValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

/-- Any equilibrium generating function `θ` induces `IsFeedbackLeaderBestResponse`. -/
theorem isFeedbackLeaderBestResponse_of_backwardRecursion
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (hθ : IsBackwardEquilibriumGeneratingFn G θ) :
    IsFeedbackLeaderBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) := by
  intro t π z xl σl' σf' hBR'; rw [← backwardLeaderValue_eq_rewardToGo]
  refine leaderRewardToGo_le_backwardLeaderValue G θ hθ σl' σf' (fun s π' z' ↦ ?_) t π z xl
  change IsStageFollowerBR G s (backwardFollowerValue G
    (pairPolicy (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)) (s.val + 1)) _ _ _ _
  rw [backwardFollowerValue_pairPolicy]; exact hBR' s π' z'

/-- Backward-forward recursion from an equilibrium generating function yields `IsFeedbackSMFE`. -/
theorem isFeedbackSMFE_of_backwardForwardRecursion (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hθ : IsBackwardEquilibriumGeneratingFn G θ) (alSeq : Fin T → Al) :
    IsFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) :=
  (isFeedbackSMFE_iff G _ _ alSeq _ _).mpr ⟨isFollowerBestResponse_of_backwardRecursion G θ hθ,
    isMeanFieldConsistent_forwardTraj G θ alSeq,
    isFeedbackLeaderBestResponse_of_backwardRecursion G θ hθ⟩

/-- Equates `backwardLeaderValue G θ t` with `leaderHistoryRewardToGo` under `θ`. -/
theorem backwardLeaderValue_eq_historyRewardToGo (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al) (xlHist : Fin (t + 1) → Xl) :
    backwardLeaderValue G θ t π (h.1 (Fin.last t)) (xlHist (Fin.last t)) =
      leaderHistoryRewardToGo G (markovToHistoryLeaderStrategy (forwardLeaderStrategy θ))
        (markovToHistoryFollowerPrescriptionStrategy (forwardFollowerStrategy θ))
        t π h xlHist := by
  rw [backwardLeaderValue_eq_rewardToGo, leaderHistoryRewardToGo_markov_eq]

/-- `IsBackwardEquilibriumGeneratingFn G θ` bounds history-level leader reward-to-go by
`backwardLeaderValue`. -/
theorem leaderHistoryRewardToGo_le_backwardLeaderValue (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hθ : IsBackwardEquilibriumGeneratingFn G θ)
    (σl' : HistoryLeaderStrategy T Xl Xf Al)
    (σf' : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af)
    (hBR' : ∀ (s : Fin T) (π' : LeaderBelief Xl) (h' : CommonHistory s.val Xf Al)
      (xlPrefix' : Fin s.val → Xl),
      IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π' (h'.1 (Fin.last s.val))
        (fun x ↦ σl' s π' h' (extendHistory xlPrefix' x)) (σf' s π' h'))
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al) (xlHist : Fin (t + 1) → Xl) :
    leaderHistoryRewardToGo G σl' σf' t π h xlHist ≤
      backwardLeaderValue G θ t π (h.1 (Fin.last t)) (xlHist (Fin.last t)) := by
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    let z := h.1 (Fin.last t)
    let xl := xlHist (Fin.last t)
    let xlPrefix : Fin t → Xl := fun i ↦ xlHist i.castSucc
    rw [leaderHistoryRewardToGo_step G σl' σf' tFin]
    refine le_trans ?_ (leader_bellman_ineq G θ tFin π z xl
      ((isBackwardEquilibriumGeneratingFn_iff G θ).mp hθ tFin π z)
      (fun x ↦ σl' tFin π h (extendHistory xlPrefix x)) (σf' tFin π h) (hBR' tFin π h xlPrefix))
    rw [stageLeaderBellmanObj_def]
    refine Finset.sum_le_sum fun al _ ↦ Finset.sum_le_sum fun xl' _ ↦
      mul_le_mul_of_nonneg_left ?_ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have ih := leaderHistoryRewardToGo_le_backwardLeaderValue θ hθ σl' σf' hBR' (t + 1)
      (beliefUpdate (G.leaderKernel tFin) π z (fun x ↦ σl' tFin π h (extendHistory xlPrefix x)) al)
      (extendCommonHistory h (meanFieldUpdate (G.followerKernel tFin) π z
        (fun x ↦ σl' tFin π h (extendHistory xlPrefix x)) (σf' tFin π h)) al)
      (extendHistory xlHist xl')
    simp only [extendCommonHistory_fst_last, extendHistory_last] at ih
    linarith [mul_le_mul_of_nonneg_left ih G.discount_nonneg]
  else
    rw [leaderHistoryRewardToGo_of_ge G _ _ (not_lt.mp ht),
      backwardLeaderValue_of_ge G θ (not_lt.mp ht)]
termination_by T - t

/-- Any equilibrium generating function `θ` induces `IsHistoryFeedbackLeaderBestResponse`. -/
theorem isHistoryFeedbackLeaderBestResponse_of_backwardRecursion
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (hθ : IsBackwardEquilibriumGeneratingFn G θ) :
    IsHistoryFeedbackLeaderBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      := by
  intro t π h xlHist σl' σf' hBR'
  rw [← backwardLeaderValue_eq_historyRewardToGo]
  refine leaderHistoryRewardToGo_le_backwardLeaderValue G θ hθ σl' σf'
    (fun s π' h' xlPrefix' ↦ ?_) t π h xlHist
  change IsStageFollowerBR G s (backwardFollowerValue G
    (pairPolicy (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)) (s.val + 1)) _ _ _ _
  rw [backwardFollowerValue_pairPolicy]
  exact hBR' s π' h' xlPrefix'

/-- Backward-forward recursion from an equilibrium generating function yields
`IsHistoryFeedbackSMFE`. -/
theorem isHistoryFeedbackSMFE_of_backwardForwardRecursion
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hθ : IsBackwardEquilibriumGeneratingFn G θ) (alSeq : Fin T → Al) :
    IsHistoryFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) :=
  ⟨isHistoryFollowerBestResponse_of_backwardRecursion G θ hθ,
    isMeanFieldConsistent_forwardTraj G θ alSeq,
    isHistoryFeedbackLeaderBestResponse_of_backwardRecursion G θ hθ⟩

/-! ### 3. Follower Fixed-Point Necessity, History Equivalence, and $T \le 1$ Coincidence -/

/-- For `k > t.val`, `oneStepFollowerDeviation θ t df` has reward-to-go `backwardFollowerValue`. -/
theorem followerRewardToGo_oneStepFollowerDeviation_of_gt
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (t : Fin T) (df : PMF Af) {k : ℕ} (hk : t.val < k)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
        (oneStepFollowerDeviation θ t df) k π z xf = backwardFollowerValue G θ k π z xf := by
  have hne : ∀ s : Fin T, k ≤ s.val → ∀ π' z',
      oneStepFollowerDeviation θ t df s π' z' = forwardFollowerStrategy θ s π' z' := by
    intro s hs π' z'; funext xf'
    have hst : s ≠ t := by intro h; have : s.val = t.val := congrArg Fin.val h; omega
    simp [oneStepFollowerDeviation, forwardFollowerStrategy_apply, hst]
  rw [followerRewardToGo_congr_of_ge G (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) hne,
    ← backwardFollowerValue_eq_rewardToGo]

/-- At stage `t`, `oneStepFollowerDeviation θ t df` achieves `stageFollowerBellmanObj` at `df`. -/
theorem followerRewardToGo_oneStepFollowerDeviation_at (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (df : PMF Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
        (oneStepFollowerDeviation θ t df) t.val π z xf =
      stageFollowerBellmanObj G t (backwardFollowerValue G θ (t.val + 1)) π z
        (meanFieldUpdate (G.followerKernel t) π z (θ t π z).1 (θ t π z).2) (θ t π z).1 df xf := by
  rw [followerRewardToGo_step G _ _ _ t]
  dsimp only [forwardLeaderStrategy_apply, forwardFollowerStrategy_apply, oneStepFollowerDeviation]
  simp only [ite_true]; rw [stageFollowerBellmanObj_def, stageFollowerBellmanObj_def]
  congr 1; ext xl; congr 1; ext al; congr 1; ext af; congr 1; ext xf'
  rw [followerRewardToGo_oneStepFollowerDeviation_of_gt G θ t df (Nat.lt_succ_self t.val)]

/-- `IsFollowerBestResponse` for `forwardFollowerStrategy θ` implies `IsStageFollowerBR`. -/
theorem isStageFollowerBR_of_isFollowerBestResponse (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hF : IsFollowerBestResponse G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      (forwardFollowerStrategy θ))
    (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf) :
    IsStageFollowerBR G t (backwardFollowerValue G θ (t.val + 1)) π z (θ t π z).1 (θ t π z).2 := by
  rw [isStageFollowerBR_iff]; intro xf df
  have hle := (isFollowerBestResponseFrom_iff G _ _ t.val π z xf _).mp
    ((isFollowerBestResponse_iff G _ _ _).mp hF t.val π z xf) (oneStepFollowerDeviation θ t df)
  rwa [followerRewardToGo_oneStepFollowerDeviation_at G θ t df π z xf,
    ← backwardFollowerValue_eq_rewardToGo G θ t.val π z xf,
    backwardFollowerValue_step G θ t π z xf] at hle

/-- `IsFollowerBestResponse G σl σf σf` implies `IsStageFollowerBR` under `followerRewardToGo`. -/
theorem isStageFollowerBR_rewardToGo_of_isFollowerBestResponse {σl σf}
    (hF : IsFollowerBestResponse G σl σf σf) (t : Fin T) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) :
    IsStageFollowerBR G t (followerRewardToGo G σl σf σf (t.val + 1)) π z
      (σl t π z) (σf t π z) := by
  rw [← backwardFollowerValue_pairPolicy G σl σf (t.val + 1)]
  exact isStageFollowerBR_of_isFollowerBestResponse G (pairPolicy σl σf) hF t π z

/-- Every Markovian follower best response is optimal against all history-dependent strategies. -/
theorem isHistoryFollowerBestResponse_of_isFollowerBestResponse {σl σf}
    (hF : IsFollowerBestResponse G σl σf σf) :
    IsHistoryFollowerBestResponse G σl σf (markovToHistoryFollowerStrategy σf) :=
  isHistoryFollowerBestResponse_of_stageFollowerBR G (pairPolicy σl σf)
    (isStageFollowerBR_of_isFollowerBestResponse G (pairPolicy σl σf) hF)

/-- `IsHistoryFollowerBestResponse` for `markovToHistoryFollowerStrategy σf` is equivalent to
`IsFollowerBestResponse G σl σf σf`. -/
theorem isHistoryFollowerBestResponse_markov_iff
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af) :
    IsHistoryFollowerBestResponse G σl σf (markovToHistoryFollowerStrategy σf) ↔
      IsFollowerBestResponse G σl σf σf := by
  refine ⟨fun hHist ↦ ?_, isHistoryFollowerBestResponse_of_isFollowerBestResponse G⟩
  rw [isFollowerBestResponse_iff]; intro t π z xf; rw [isFollowerBestResponseFrom_iff]; intro σf'
  if ht : t < T then
    rcases Nat.eq_zero_or_pos t with rfl | htPos
    · have hle := hHist 0 π (fun _ ↦ z, Fin.elim0) (fun _ ↦ xf)
        (markovToHistoryFollowerStrategy σf')
      rwa [followerHistoryRewardToGo_markov_eq, followerHistoryRewardToGo_markov_eq] at hle
    · have hT0 : 0 < T := Nat.lt_trans htPos ht
      let xl₀ : Xl := (nonempty_of_pmf G.initLeaderBelief).some
      let al₀ : Al := (nonempty_of_pmf (σl ⟨0, hT0⟩ G.initLeaderBelief G.initMeanField xl₀)).some
      have hle := hHist t π (fun _ ↦ z, fun _ ↦ al₀) (fun _ ↦ xf)
        (markovToHistoryFollowerStrategy σf')
      rwa [followerHistoryRewardToGo_markov_eq, followerHistoryRewardToGo_markov_eq] at hle
  else
    rw [followerRewardToGo_of_ge G _ _ _ (not_lt.mp ht),
      followerRewardToGo_of_ge G _ _ _ (not_lt.mp ht)]

private theorem isFeedbackSMFE_of_isCommitmentSMFE_of_le_one (hT : T ≤ 1) {σl σf alSeq πTraj zTraj}
    (hC : IsCommitmentSMFE G σl σf alSeq πTraj zTraj) :
    IsFeedbackSMFE G σl σf alSeq πTraj zTraj := by
  rw [isCommitmentSMFE_iff] at hC
  refine (isFeedbackSMFE_iff G σl σf alSeq πTraj zTraj).mpr ⟨hC.1, hC.2.1,
    fun t π z xl σl' σf' hStageBR' ↦ hC.2.2 t π z xl σl' σf'
      (isFollowerBestResponse_of_stageFollowerBR G (pairPolicy σl' σf') fun s π' z' ↦ ?_)⟩
  have hZero : followerRewardToGo G σl σf σf (s.val + 1) =
      backwardFollowerValue G (pairPolicy σl' σf') (s.val + 1) := by
    ext; rw [followerRewardToGo_of_ge G _ _ _ (by omega),
      backwardFollowerValue_of_ge G _ (by omega)]
  have hs := hStageBR' s π' z'; rwa [hZero] at hs

/-- When `T ≤ 1`, `IsSubgameCommitmentSMFE` and `IsFeedbackSMFE` coincide. -/
theorem isSubgameCommitmentSMFE_iff_isFeedbackSMFE_of_le_one (hT : T ≤ 1)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) :
    IsSubgameCommitmentSMFE G σl σf alSeq πTraj zTraj ↔
      IsFeedbackSMFE G σl σf alSeq πTraj zTraj := by
  refine ⟨fun hSub ↦ isFeedbackSMFE_of_isCommitmentSMFE_of_le_one G hT
      (isCommitmentSMFE_of_isSubgameCommitmentSMFE G hSub), fun hFb ↦ ?_⟩
  rw [isFeedbackSMFE_iff] at hFb
  refine ⟨hFb.1, hFb.2.1, fun t π z xl σl' σf' hSubBR' ↦ ?_⟩
  if ht : t < T then
    obtain rfl : t = 0 := by omega
    refine hFb.2.2 0 π z xl σl' σf' fun s π' z' ↦ ?_
    have hZero : followerRewardToGo G σl' σf' σf' (s.val + 1) =
        followerRewardToGo G σl σf σf (s.val + 1) := by
      ext; rw [followerRewardToGo_of_ge G _ _ _ (by omega),
        followerRewardToGo_of_ge G _ _ _ (by omega)]
    have hs := isStageFollowerBR_rewardToGo_of_isFollowerBestResponse G
      ((isFollowerBestResponseOnSubgame_zero_iff G σl' σf' σf').mp hSubBR') s π' z'
    rwa [hZero] at hs
  else rw [leaderRewardToGo_of_ge G _ _ (not_lt.mp ht), leaderRewardToGo_of_ge G _ _ (not_lt.mp ht)]

/-- When `T ≤ 1`, `IsCommitmentSMFE` and `IsFeedbackSMFE` coincide. -/
theorem isCommitmentSMFE_iff_isFeedbackSMFE_of_le_one (hT : T ≤ 1)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) :
    IsCommitmentSMFE G σl σf alSeq πTraj zTraj ↔ IsFeedbackSMFE G σl σf alSeq πTraj zTraj :=
  ⟨isFeedbackSMFE_of_isCommitmentSMFE_of_le_one G hT, fun hFb ↦
    isCommitmentSMFE_of_isSubgameCommitmentSMFE G
      ((isSubgameCommitmentSMFE_iff_isFeedbackSMFE_of_le_one G hT σl σf alSeq πTraj zTraj).mpr hFb)⟩

/-- When `T ≤ 1`, backward-forward recursion from `θ` yields an `IsSubgameCommitmentSMFE`. -/
theorem isSubgameCommitmentSMFE_of_backwardForwardRecursion_of_le_one (hT : T ≤ 1)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (hθ : IsBackwardEquilibriumGeneratingFn G θ)
    (alSeq : Fin T → Al) :
    IsSubgameCommitmentSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) :=
  (isSubgameCommitmentSMFE_iff_isFeedbackSMFE_of_le_one G hT _ _ alSeq _ _).mpr
    (isFeedbackSMFE_of_backwardForwardRecursion G θ hθ alSeq)

/-- When `T ≤ 1`, backward-forward recursion from `θ` yields an `IsCommitmentSMFE`. -/
theorem isCommitmentSMFE_of_backwardForwardRecursion_of_le_one (hT : T ≤ 1)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (hθ : IsBackwardEquilibriumGeneratingFn G θ)
    (alSeq : Fin T → Al) :
    IsCommitmentSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) :=
  isCommitmentSMFE_of_isSubgameCommitmentSMFE G
    (isSubgameCommitmentSMFE_of_backwardForwardRecursion_of_le_one G hT θ hθ alSeq)

/-! ### 4. Master Equation Necessity for Feedback and Subgame-Commitment SMFE -/

/-- For `k > t.val`, the one-step leader deviation has continuation value `backwardLeaderValue`. -/
theorem leaderRewardToGo_oneStepLeaderDeviation_of_gt (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π₀ : LeaderBelief Xl) (z₀ : MeanFieldState Xf) (γl' : LeaderPrescription Xl Al)
    (γf' : FollowerPrescription Xf Af) {k : ℕ} (hk : t.val < k) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) (xl : Xl) :
    leaderRewardToGo G (oneStepLeaderDeviation θ t π₀ z₀ γl')
        (oneStepFollowerResponse θ t π₀ z₀ γf') k π z xl = backwardLeaderValue G θ k π z xl :=
  if hlt : k < T then by
    let kFin : Fin T := ⟨k, hlt⟩
    have hne : ¬ (kFin = t ∧ π = π₀ ∧ z = z₀) := by
      rintro ⟨h, _, _⟩; have : k = t.val := congrArg Fin.val h; omega
    rw [leaderRewardToGo_step G _ _ kFin, backwardLeaderValue_step G θ kFin,
      oneStepLeaderDeviation_of_ne θ t π₀ z₀ γl' hne,
      oneStepFollowerResponse_of_ne θ t π₀ z₀ γf' hne,
      stageLeaderBellmanObj_def, stageLeaderBellmanObj_def]
    congr 1; ext al; congr 1; ext xl'
    rw [leaderRewardToGo_oneStepLeaderDeviation_of_gt θ t π₀ z₀ γl' γf' (Nat.lt_succ_of_lt hk)]
  else by
    rw [leaderRewardToGo_of_ge G _ _ (not_lt.mp hlt), backwardLeaderValue_of_ge G θ (not_lt.mp hlt)]
termination_by T - k

/-- At `(t, π₀, z₀, xl)`, the one-step leader deviation achieves `stageLeaderBellmanObj`. -/
theorem leaderRewardToGo_oneStepLeaderDeviation_at (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π₀ : LeaderBelief Xl) (z₀ : MeanFieldState Xf) (γl' : LeaderPrescription Xl Al)
    (γf' : FollowerPrescription Xf Af) (xl : Xl) :
    leaderRewardToGo G (oneStepLeaderDeviation θ t π₀ z₀ γl')
        (oneStepFollowerResponse θ t π₀ z₀ γf') t.val π₀ z₀ xl =
      stageLeaderBellmanObj G t (backwardLeaderValue G θ (t.val + 1)) π₀ z₀ γl' γf' xl := by
  rw [leaderRewardToGo_step G _ _ t, oneStepLeaderDeviation_at, oneStepFollowerResponse_at,
    stageLeaderBellmanObj_def, stageLeaderBellmanObj_def]
  congr 1; ext al; congr 1; ext xl'
  rw [leaderRewardToGo_oneStepLeaderDeviation_of_gt G θ t π₀ z₀ γl' γf' (Nat.lt_succ_self t.val)]

/-- If `θ` satisfies `IsStageFollowerBR` everywhere and `γf'` is a stage best response to `γl'` at
`(t, π₀, z₀)`, then `oneStepFollowerResponse` satisfies `IsFollowerBestResponseOnSubgame`. -/
theorem isFollowerBestResponseOnSubgame_oneStepLeaderDeviation
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (hAllF : ∀ s π z, IsStageFollowerBR G s (backwardFollowerValue G θ (s.val + 1)) π z
      (θ s π z).1 (θ s π z).2)
    (t : Fin T) (π₀ : LeaderBelief Xl) (z₀ : MeanFieldState Xf)
    (γl' : LeaderPrescription Xl Al) (γf' : FollowerPrescription Xf Af)
    (hBR' : IsStageFollowerBR G t (backwardFollowerValue G θ (t.val + 1)) π₀ z₀ γl' γf') :
    IsFollowerBestResponseOnSubgame G (oneStepLeaderDeviation θ t π₀ z₀ γl')
      (oneStepFollowerResponse θ t π₀ z₀ γf') t.val (oneStepFollowerResponse θ t π₀ z₀ γf') := by
  have hGtL : ∀ s : Fin T, t.val + 1 ≤ s.val → ∀ π z,
      oneStepLeaderDeviation θ t π₀ z₀ γl' s π z = forwardLeaderStrategy θ s π z :=
    fun s hs _ _ ↦ oneStepLeaderDeviation_of_ne θ t π₀ z₀ γl' (by rintro ⟨rfl, _, _⟩; omega)
  have hGtF : ∀ s : Fin T, t.val + 1 ≤ s.val → ∀ π z,
      oneStepFollowerResponse θ t π₀ z₀ γf' s π z = forwardFollowerStrategy θ s π z :=
    fun s hs _ _ ↦ oneStepFollowerResponse_of_ne θ t π₀ z₀ γf' (by rintro ⟨rfl, _, _⟩; omega)
  have hSelfGt : ∀ {k : ℕ}, t.val < k →
      followerRewardToGo G (oneStepLeaderDeviation θ t π₀ z₀ γl')
        (oneStepFollowerResponse θ t π₀ z₀ γf') (oneStepFollowerResponse θ t π₀ z₀ γf') k =
        backwardFollowerValue G θ k := fun hk ↦ by
    ext π z xf
    rw [followerRewardToGo_congr_of_ge G (fun s hs ↦ hGtL s (le_trans hk hs))
      (fun s hs ↦ hGtF s (le_trans hk hs)) (fun s hs ↦ hGtF s (le_trans hk hs)),
      ← backwardFollowerValue_eq_rewardToGo]
  intro k hk π z xf; rw [isFollowerBestResponseFrom_iff]; intro σf''
  rcases eq_or_lt_of_le hk with rfl | hk_gt
  · rw [followerRewardToGo_step G _ _ σf'' t, followerRewardToGo_step G _ _ _ t,
      hSelfGt (Nat.lt_succ_self t.val)]
    refine (stageFollowerBellmanObj_mono G t (V₂ := backwardFollowerValue G θ (t.val + 1))
      (fun π' z' xf' ↦ ?_) π z _ _ _ xf).trans ?_
    · rw [followerRewardToGo_congr_of_ge G hGtL hGtF (fun _ _ _ _ ↦ rfl)]
      exact followerRewardToGo_le_backwardFollowerValue G θ hAllF σf'' (t.val + 1) π' z' xf'
    · by_cases hcond : π₀ = π ∧ z₀ = z
      · rcases hcond with ⟨rfl, rfl⟩; rw [oneStepLeaderDeviation_at, oneStepFollowerResponse_at]
        exact (isStageFollowerBR_iff G t _ π₀ z₀ _ _).mp hBR' xf (σf'' t π₀ z₀ xf)
      · have hne : ¬ (t = t ∧ π = π₀ ∧ z = z₀) := by rintro ⟨_, rfl, rfl⟩; exact hcond ⟨rfl, rfl⟩
        rw [oneStepLeaderDeviation_of_ne θ t π₀ z₀ γl' hne,
          oneStepFollowerResponse_of_ne θ t π₀ z₀ γf' hne]
        exact (isStageFollowerBR_iff G t _ π z _ _).mp (hAllF t π z) xf (σf'' t π z xf)
  · rw [followerRewardToGo_congr_of_ge G (fun s hs ↦ hGtL s (le_trans hk_gt hs))
      (fun s hs ↦ hGtF s (le_trans hk_gt hs)) (fun _ _ _ _ ↦ rfl), hSelfGt hk_gt]
    exact followerRewardToGo_le_backwardFollowerValue G θ hAllF σf'' k π z xf

/-- `IsFeedbackSMFE` on forward strategies implies `IsBackwardEquilibriumGeneratingFn`. -/
theorem isBackwardEquilibriumGeneratingFn_of_isFeedbackSMFE
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) {alSeq πTraj zTraj}
    (hSMFE : IsFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      alSeq πTraj zTraj) :
    IsBackwardEquilibriumGeneratingFn G θ := by
  rw [isFeedbackSMFE_iff] at hSMFE
  have hAllF := isStageFollowerBR_of_isFollowerBestResponse G θ hSMFE.1
  rw [isBackwardEquilibriumGeneratingFn_iff]; intro t π₀ z₀
  refine (isStageStackelbergFixedPoint_iff G t _ _ π₀ z₀ _ _).mpr
    ⟨hAllF t π₀ z₀, fun xl γl' γf' hBR' ↦ ?_⟩
  have hle := hSMFE.2.2 t.val π₀ z₀ xl (oneStepLeaderDeviation θ t π₀ z₀ γl')
    (oneStepFollowerResponse θ t π₀ z₀ γf') fun s π' z' ↦ by
      rw [← backwardFollowerValue_pairPolicy G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
        (s.val + 1)]
      by_cases hcond : t = s ∧ π₀ = π' ∧ z₀ = z'
      · rcases hcond with ⟨rfl, rfl, rfl⟩
        rw [oneStepLeaderDeviation_at, oneStepFollowerResponse_at]; exact hBR'
      · have hne : ¬ (s = t ∧ π' = π₀ ∧ z' = z₀) := by
          rintro ⟨rfl, rfl, rfl⟩; exact hcond ⟨rfl, rfl, rfl⟩
        rw [oneStepLeaderDeviation_of_ne θ t π₀ z₀ γl' hne,
          oneStepFollowerResponse_of_ne θ t π₀ z₀ γf' hne]; exact hAllF s π' z'
  rwa [leaderRewardToGo_oneStepLeaderDeviation_at G θ t π₀ z₀ γl' γf' xl,
    ← backwardLeaderValue_eq_rewardToGo G θ t.val π₀ z₀ xl,
    backwardLeaderValue_step G θ t π₀ z₀ xl] at hle

/-- Every `IsFeedbackSMFE` is generated via backward-forward recursion by some `θ`. -/
theorem exists_equilibriumGeneratingFn_of_isFeedbackSMFE {σl σf alSeq πTraj zTraj}
    (hSMFE : IsFeedbackSMFE G σl σf alSeq πTraj zTraj) :
    ∃ θ : MarkovCommonAgentPolicy T Xl Xf Al Af, IsBackwardEquilibriumGeneratingFn G θ ∧
      σl = forwardLeaderStrategy θ ∧ σf = forwardFollowerStrategy θ ∧
      ∀ t ≤ T, πTraj t = forwardBeliefTraj G θ alSeq t ∧
        zTraj t = forwardMeanFieldTraj G θ alSeq t :=
  ⟨pairPolicy σl σf, isBackwardEquilibriumGeneratingFn_of_isFeedbackSMFE G (pairPolicy σl σf) hSMFE,
   rfl, rfl, fun _ ht ↦ eq_forwardTraj_of_isMeanFieldConsistent G σl σf alSeq πTraj zTraj
     ((isFeedbackSMFE_iff G σl σf alSeq πTraj zTraj).mp hSMFE).2.1 ht⟩

/-- Existence of an `IsFeedbackSMFE` yields a stage Stackelberg fixed point at every `(t, π, z)`. -/
theorem exists_stageFixedPoint_of_isFeedbackSMFE {σl σf alSeq πTraj zTraj}
    (hSMFE : IsFeedbackSMFE G σl σf alSeq πTraj zTraj) (t : Fin T) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) :
    ∃ (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af),
      IsStageStackelbergFixedPoint G t (followerRewardToGo G σl σf σf (t.val + 1))
        (leaderRewardToGo G σl σf (t.val + 1)) π z γl γf := by
  refine ⟨σl t π z, σf t π z, ?_⟩
  rw [← backwardFollowerValue_pairPolicy G σl σf, ← backwardLeaderValue_pairPolicy G σl σf]
  exact (isBackwardEquilibriumGeneratingFn_iff G (pairPolicy σl σf)).mp
    (isBackwardEquilibriumGeneratingFn_of_isFeedbackSMFE G (pairPolicy σl σf) hSMFE) t π z

/-- Exact characterization of `IsFeedbackSMFE` by `IsBackwardEquilibriumGeneratingFn`. -/
theorem isFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) :
    IsFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) ↔
      IsBackwardEquilibriumGeneratingFn G θ :=
  ⟨isBackwardEquilibriumGeneratingFn_of_isFeedbackSMFE G θ,
   fun hθ ↦ isFeedbackSMFE_of_backwardForwardRecursion G θ hθ alSeq⟩

/-- `IsHistoryFeedbackSMFE` is equivalent to `IsFeedbackSMFE` for Markovian strategy pairs. -/
theorem isHistoryFeedbackSMFE_iff_isFeedbackSMFE
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) :
    IsHistoryFeedbackSMFE G σl σf alSeq πTraj zTraj ↔
      IsFeedbackSMFE G σl σf alSeq πTraj zTraj := by
  refine ⟨isFeedbackSMFE_of_isHistoryFeedbackSMFE G, fun hFb ↦ ?_⟩
  have hθ := isBackwardEquilibriumGeneratingFn_of_isFeedbackSMFE G (pairPolicy σl σf) hFb
  exact ⟨(isHistoryFollowerBestResponse_markov_iff G σl σf).mpr hFb.1, hFb.2.1,
    isHistoryFeedbackLeaderBestResponse_of_backwardRecursion G (pairPolicy σl σf) hθ⟩

/-- Exact characterization of `IsHistoryFeedbackSMFE` by `IsBackwardEquilibriumGeneratingFn`. -/
theorem isHistoryFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) :
    IsHistoryFeedbackSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) ↔
      IsBackwardEquilibriumGeneratingFn G θ :=
  ⟨fun h ↦ (isFeedbackSMFE_iff_isBackwardEquilibriumGeneratingFn G θ alSeq).mp
      (isFeedbackSMFE_of_isHistoryFeedbackSMFE G h),
   fun hθ ↦ isHistoryFeedbackSMFE_of_backwardForwardRecursion G θ hθ alSeq⟩

/-- Every `IsHistoryFeedbackSMFE` is generated via backward-forward recursion by some `θ`. -/
theorem exists_equilibriumGeneratingFn_of_isHistoryFeedbackSMFE {σl σf alSeq πTraj zTraj}
    (hSMFE : IsHistoryFeedbackSMFE G σl σf alSeq πTraj zTraj) :
    ∃ θ : MarkovCommonAgentPolicy T Xl Xf Al Af, IsBackwardEquilibriumGeneratingFn G θ ∧
      σl = forwardLeaderStrategy θ ∧ σf = forwardFollowerStrategy θ ∧
      ∀ t ≤ T, πTraj t = forwardBeliefTraj G θ alSeq t ∧
        zTraj t = forwardMeanFieldTraj G θ alSeq t :=
  exists_equilibriumGeneratingFn_of_isFeedbackSMFE G
    (isFeedbackSMFE_of_isHistoryFeedbackSMFE G hSMFE)

/-- `IsSubgameCommitmentSMFE` on forward strategies implies `IsBackwardEquilibriumGeneratingFn`. -/
theorem isBackwardEquilibriumGeneratingFn_of_isSubgameCommitmentSMFE
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) {alSeq πTraj zTraj}
    (hSMFE : IsSubgameCommitmentSMFE G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ)
      alSeq πTraj zTraj) :
    IsBackwardEquilibriumGeneratingFn G θ := by
  have hAllF := isStageFollowerBR_of_isFollowerBestResponse G θ hSMFE.1
  rw [isBackwardEquilibriumGeneratingFn_iff]; intro t π₀ z₀
  refine (isStageStackelbergFixedPoint_iff G t _ _ π₀ z₀ _ _).mpr
    ⟨hAllF t π₀ z₀, fun xl γl' γf' hBR' ↦ ?_⟩
  have hle := hSMFE.2.2 t.val π₀ z₀ xl (oneStepLeaderDeviation θ t π₀ z₀ γl')
    (oneStepFollowerResponse θ t π₀ z₀ γf')
    (isFollowerBestResponseOnSubgame_oneStepLeaderDeviation G θ hAllF t π₀ z₀ γl' γf' hBR')
  rwa [leaderRewardToGo_oneStepLeaderDeviation_at G θ t π₀ z₀ γl' γf' xl,
    ← backwardLeaderValue_eq_rewardToGo G θ t.val π₀ z₀ xl,
    backwardLeaderValue_step G θ t π₀ z₀ xl] at hle

/-- Every `IsSubgameCommitmentSMFE` is generated via backward-forward recursion by some `θ`. -/
theorem exists_equilibriumGeneratingFn_of_isSubgameCommitmentSMFE {σl σf alSeq πTraj zTraj}
    (hSMFE : IsSubgameCommitmentSMFE G σl σf alSeq πTraj zTraj) :
    ∃ θ : MarkovCommonAgentPolicy T Xl Xf Al Af, IsBackwardEquilibriumGeneratingFn G θ ∧
      σl = forwardLeaderStrategy θ ∧ σf = forwardFollowerStrategy θ ∧
      ∀ t ≤ T, πTraj t = forwardBeliefTraj G θ alSeq t ∧
        zTraj t = forwardMeanFieldTraj G θ alSeq t :=
  ⟨pairPolicy σl σf,
   isBackwardEquilibriumGeneratingFn_of_isSubgameCommitmentSMFE G (pairPolicy σl σf) hSMFE,
   rfl, rfl, fun _ ht ↦ eq_forwardTraj_of_isMeanFieldConsistent G σl σf alSeq πTraj zTraj
     hSMFE.2.1 ht⟩

/-- Existence of an `IsSubgameCommitmentSMFE` yields a stage Stackelberg fixed point everywhere. -/
theorem exists_stageFixedPoint_of_isSubgameCommitmentSMFE {σl σf alSeq πTraj zTraj}
    (hSMFE : IsSubgameCommitmentSMFE G σl σf alSeq πTraj zTraj) (t : Fin T) (π : LeaderBelief Xl)
    (z : MeanFieldState Xf) :
    ∃ (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af),
      IsStageStackelbergFixedPoint G t (followerRewardToGo G σl σf σf (t.val + 1))
        (leaderRewardToGo G σl σf (t.val + 1)) π z γl γf := by
  refine ⟨σl t π z, σf t π z, ?_⟩
  rw [← backwardFollowerValue_pairPolicy G σl σf, ← backwardLeaderValue_pairPolicy G σl σf]
  exact (isBackwardEquilibriumGeneratingFn_iff G (pairPolicy σl σf)).mp
    (isBackwardEquilibriumGeneratingFn_of_isSubgameCommitmentSMFE G (pairPolicy σl σf) hSMFE) t π z

/-- When `T ≤ 1`, every `IsCommitmentSMFE` is generated via backward-forward recursion by some
equilibrium generating function `θ`. -/
theorem exists_equilibriumGeneratingFn_of_isCommitmentSMFE_of_le_one (hT : T ≤ 1)
    {σl σf alSeq πTraj zTraj} (hSMFE : IsCommitmentSMFE G σl σf alSeq πTraj zTraj) :
    ∃ θ : MarkovCommonAgentPolicy T Xl Xf Al Af, IsBackwardEquilibriumGeneratingFn G θ ∧
      σl = forwardLeaderStrategy θ ∧ σf = forwardFollowerStrategy θ ∧
      ∀ t ≤ T, πTraj t = forwardBeliefTraj G θ alSeq t ∧
        zTraj t = forwardMeanFieldTraj G θ alSeq t :=
  exists_equilibriumGeneratingFn_of_isFeedbackSMFE G
    ((isCommitmentSMFE_iff_isFeedbackSMFE_of_le_one G hT σl σf alSeq πTraj zTraj).mp hSMFE)

end MasterEquation

end Papers.arxiv_2201_05959

end
