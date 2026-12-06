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

public import Papers.arxiv_2201_05959.BackwardRecursion
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Forward Trajectories, Multi-Step Reward-to-Go, and Stackelberg Mean-Field Equilibrium

This module formalizes the strategy spaces (Markovian and general history-dependent), forward belief
and mean-field trajectories, multi-step expected discounted reward-to-go functionals, best-response
correspondences, and Stackelberg Mean-Field Equilibrium (SMFE) definitions from Deepanshu Vasal and
Randall Berry, *"Master Equation for Discrete-Time Stackelberg Mean Field Games with single leader"*
(`arXiv:2201.05959v1`).

Both the literal multi-period full-commitment Stackelberg equilibrium (`IsCommitmentSMFE`, together
with its subgame variant `IsSubgameCommitmentSMFE`) and the stagewise feedback Stackelberg
equilibrium (`IsFeedbackSMFE`) are defined intrinsically on the game and strategy pair `(G, σl, σf)`
with zero external value-function parameters.

## Main declarations

- `Papers.arxiv_2201_05959.MarkovLeaderStrategy`,
  `Papers.arxiv_2201_05959.MarkovFollowerStrategy`,
  `Papers.arxiv_2201_05959.HistoryFollowerStrategy`,
  `Papers.arxiv_2201_05959.HistoryLeaderStrategy`,
  `Papers.arxiv_2201_05959.HistoryFollowerPrescriptionStrategy`,
  `Papers.arxiv_2201_05959.forwardLeaderStrategy`,
  `Papers.arxiv_2201_05959.forwardFollowerStrategy`: strategy spaces and forward-induced policies.
- `Papers.arxiv_2201_05959.forwardStateTraj`, `Papers.arxiv_2201_05959.forwardBeliefTraj`,
  `Papers.arxiv_2201_05959.forwardMeanFieldTraj`: forward belief and mean-field population
  trajectories.
- `Papers.arxiv_2201_05959.followerRewardToGo`,
  `Papers.arxiv_2201_05959.followerHistoryRewardToGo`,
  `Papers.arxiv_2201_05959.leaderRewardToGo`,
  `Papers.arxiv_2201_05959.leaderHistoryRewardToGo`: multi-step expected discounted reward-to-go
  functionals.
- `Papers.arxiv_2201_05959.IsFollowerBestResponse`,
  `Papers.arxiv_2201_05959.IsHistoryFollowerBestResponse`,
  `Papers.arxiv_2201_05959.IsMeanFieldConsistent`,
  `Papers.arxiv_2201_05959.IsCommitmentLeaderBestResponse`,
  `Papers.arxiv_2201_05959.IsCommitmentSMFE`,
  `Papers.arxiv_2201_05959.IsSubgameCommitmentLeaderBestResponse`,
  `Papers.arxiv_2201_05959.IsSubgameCommitmentSMFE`,
  `Papers.arxiv_2201_05959.IsFeedbackLeaderBestResponse`,
  `Papers.arxiv_2201_05959.IsFeedbackSMFE`,
  `Papers.arxiv_2201_05959.IsHistoryFeedbackLeaderBestResponse`,
  `Papers.arxiv_2201_05959.IsHistoryFeedbackSMFE`: follower and leader best-response predicates,
  mean-field consistency, and SMFE notions.

## Source correspondence

- Section III-A (`Main2.tex` lines 301–364, Footnote 1, Definition 1) and Appendix D (`Main2.tex`
  lines 1429–1480):
  `MarkovLeaderStrategy`, `MarkovFollowerStrategy`, `HistoryFollowerStrategy`,
  `HistoryLeaderStrategy`, `HistoryFollowerPrescriptionStrategy`, `followerRewardToGo`,
  `followerHistoryRewardToGo`, `leaderRewardToGo`, `leaderHistoryRewardToGo`,
  `IsFollowerBestResponseFrom`, `IsFollowerBestResponseOnSubgame`, `IsFollowerBestResponse`,
  `IsHistoryFollowerBestResponse`, `IsMeanFieldConsistent`, `IsCommitmentLeaderBestResponse`,
  `IsCommitmentSMFE`, `IsSubgameCommitmentLeaderBestResponse`, `IsSubgameCommitmentSMFE`,
  `IsFeedbackLeaderBestResponse`, `IsFeedbackSMFE`, `IsHistoryFeedbackLeaderBestResponse`,
  `IsHistoryFeedbackSMFE`, `isFeedbackSMFE_of_isHistoryFeedbackSMFE`.
- Section IV-A (`Main2.tex` lines 450–462): `forwardStateTraj`,
  `forwardBeliefTraj`, `forwardMeanFieldTraj`, `forwardLeaderStrategy`, `forwardFollowerStrategy`,
  `forwardLeaderHistoryStrategy`, `forwardFollowerHistoryStrategy`,
  `isMeanFieldConsistent_forwardTraj`, `eq_forwardTraj_of_isMeanFieldConsistent`.

## Formalization notes

See `README.md` (`## Formalization Notes`) for the multi-stage distinction between full-commitment
leader deviations (`IsCommitmentSMFE`, Definition 1) and stagewise feedback leader deviations
(`IsFeedbackSMFE` / `IsHistoryFeedbackSMFE`, Appendix D lines 1462–1479).
-/

public section

namespace Papers.arxiv_2201_05959

open scoped BigOperators ENNReal

/-! ### 1. Strategy Spaces, History Extensions, and Forward Induced Strategies -/

/-- Markovian leader strategy profile $\tilde{\sigma}^l = (\tilde{\sigma}_t^l)_{t \in [T]}$. -/
@[nolint defsWithUnderscore]
abbrev MarkovLeaderStrategy (T : ℕ) (Xl Xf Al : Type*) :=
  Fin T → LeaderBelief Xl → MeanFieldState Xf → LeaderPrescription Xl Al

/-- Markovian follower strategy profile $\tilde{\sigma}^f = (\tilde{\sigma}_t^f)_{t \in [T]}$. -/
@[nolint defsWithUnderscore]
abbrev MarkovFollowerStrategy (T : ℕ) (Xl Xf Af : Type*) :=
  Fin T → LeaderBelief Xl → MeanFieldState Xf → FollowerPrescription Xf Af

/-- General history-dependent follower behavioral strategy profile
$\sigma^f = (\sigma_t^f)_{t \in [T]}$ allowing dependence on the full common history and follower
private state history. -/
@[nolint defsWithUnderscore]
abbrev HistoryFollowerStrategy (T : ℕ) (Xl Xf Al Af : Type*) :=
  (t : Fin T) → LeaderBelief Xl → CommonHistory t.val Xf Al →
    (Fin (t.val + 1) → Xf) → PMF Af

/-- General history-dependent leader behavioral strategy profile
$\sigma^l = (\sigma_t^l)_{t \in [T]}$ allowing dependence on the full common history and leader
private state history. -/
@[nolint defsWithUnderscore]
abbrev HistoryLeaderStrategy (T : ℕ) (Xl Xf Al : Type*) :=
  (t : Fin T) → LeaderBelief Xl → CommonHistory t.val Xf Al →
    (Fin (t.val + 1) → Xl) → PMF Al

/-- General history-dependent follower prescription strategy profile mapping the stage, belief, and
common history to a stage follower prescription $\hat{\gamma}_t^f : \mathcal{X}^f \to
\mathcal{P}(\mathcal{A}^f)$. -/
@[nolint defsWithUnderscore]
abbrev HistoryFollowerPrescriptionStrategy (T : ℕ) (Xl Xf Al Af : Type*) :=
  (t : Fin T) → LeaderBelief Xl → CommonHistory t.val Xf Al → FollowerPrescription Xf Af

/-- Embeds a Markov leader strategy into a history-dependent leader strategy by evaluating at the
current mean-field state `h.1 (Fin.last t)` and current leader private state
`xlHist (Fin.last t)`. -/
@[expose, nolint defsWithUnderscore]
def markovToHistoryLeaderStrategy {T : ℕ} {Xl Xf Al : Type*}
    (σl : MarkovLeaderStrategy T Xl Xf Al) : HistoryLeaderStrategy T Xl Xf Al :=
  fun t π h xlHist ↦ σl t π (h.1 (Fin.last t.val)) (xlHist (Fin.last t.val))

@[simp]
theorem markovToHistoryLeaderStrategy_apply {T : ℕ} {Xl Xf Al : Type*}
    (σl : MarkovLeaderStrategy T Xl Xf Al)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xlHist : Fin (t.val + 1) → Xl) :
    markovToHistoryLeaderStrategy σl t π h xlHist =
      σl t π (h.1 (Fin.last t.val)) (xlHist (Fin.last t.val)) :=
  rfl

/-- Embeds a Markov follower strategy into a history-dependent follower prescription strategy by
evaluating at the current mean-field state `h.1 (Fin.last t)`. -/
@[expose, nolint defsWithUnderscore]
def markovToHistoryFollowerPrescriptionStrategy {T : ℕ} {Xl Xf Al Af : Type*}
    (σf : MarkovFollowerStrategy T Xl Xf Af) : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af :=
  fun t π h ↦ σf t π (h.1 (Fin.last t.val))

@[simp]
theorem markovToHistoryFollowerPrescriptionStrategy_apply {T : ℕ} {Xl Xf Al Af : Type*}
    (σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al) :
    markovToHistoryFollowerPrescriptionStrategy σf t π h =
      σf t π (h.1 (Fin.last t.val)) :=
  rfl

/-- Extends a finite history tuple `xs : Fin t → X` by appending `x : X` at index `t`. -/
@[nolint defsWithUnderscore]
def extendHistory {X : Type*} {t : ℕ} (xs : Fin t → X) (x : X) (i : Fin (t + 1)) : X :=
  if h : i.val < t then xs ⟨i.val, h⟩ else x

@[simp]
theorem extendHistory_last {X : Type*} {t : ℕ} (xs : Fin t → X) (x : X) :
    extendHistory xs x (Fin.last t) = x := by
  simp [extendHistory, Fin.last]

@[simp]
theorem extendHistory_castSucc {X : Type*} {t : ℕ} (xs : Fin t → X) (x : X) (i : Fin t) :
    extendHistory xs x i.castSucc = xs i := by
  simp [extendHistory, i.isLt]

@[simp]
theorem extendHistory_prefix_last {X : Type*} {t : ℕ} (xs : Fin (t + 1) → X) :
    extendHistory (fun i : Fin t ↦ xs i.castSucc) (xs (Fin.last t)) = xs := by
  funext i; refine Fin.lastCases ?_ ?_ i <;> simp

/-- Extends a common information history `h : CommonHistory t Xf Al` by one stage with next
mean-field state `zNext` and observed leader action `al`. -/
@[nolint defsWithUnderscore]
def extendCommonHistory {Xf Al : Type*} {t : ℕ}
    (h : CommonHistory t Xf Al) (zNext : MeanFieldState Xf) (al : Al) :
    CommonHistory (t + 1) Xf Al :=
  (extendHistory h.1 zNext, extendHistory h.2 al)

@[simp]
theorem extendCommonHistory_fst_last {Xf Al : Type*} {t : ℕ}
    (h : CommonHistory t Xf Al) (zNext : MeanFieldState Xf) (al : Al) :
    (extendCommonHistory h zNext al).1 (Fin.last (t + 1)) = zNext := by
  simp [extendCommonHistory]

/-- Embeds a Markov follower strategy into a history-dependent follower strategy by evaluating at
the current mean-field state `h.1 (Fin.last t)` and current follower private state
`xfHist (Fin.last t)`. -/
@[expose, nolint defsWithUnderscore]
def markovToHistoryFollowerStrategy {T : ℕ} {Xl Xf Al Af : Type*}
    (σf : MarkovFollowerStrategy T Xl Xf Af) : HistoryFollowerStrategy T Xl Xf Al Af :=
  fun t π h xfHist ↦ σf t π (h.1 (Fin.last t.val)) (xfHist (Fin.last t.val))

@[simp]
theorem markovToHistoryFollowerStrategy_apply {T : ℕ} {Xl Xf Al Af : Type*}
    (σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xfHist : Fin (t.val + 1) → Xf) :
    markovToHistoryFollowerStrategy σf t π h xfHist =
      σf t π (h.1 (Fin.last t.val)) (xfHist (Fin.last t.val)) :=
  rfl

/-- Forward-constructed Markov leader strategy $\tilde{\sigma}^l$ induced by `θ`. -/
@[expose, nolint defsWithUnderscore]
def forwardLeaderStrategy {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) : MarkovLeaderStrategy T Xl Xf Al :=
  fun t π z ↦ (θ t π z).1

@[simp]
theorem forwardLeaderStrategy_apply {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf) :
    forwardLeaderStrategy θ t π z = (θ t π z).1 :=
  rfl

/-- Forward-constructed Markov follower strategy $\tilde{\sigma}^f$ induced by `θ`. -/
@[expose, nolint defsWithUnderscore]
def forwardFollowerStrategy {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) : MarkovFollowerStrategy T Xl Xf Af :=
  fun t π z ↦ (θ t π z).2

@[simp]
theorem forwardFollowerStrategy_apply {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf) :
    forwardFollowerStrategy θ t π z = (θ t π z).2 :=
  rfl

/-- Forward-constructed history-level leader behavioral strategy induced by `θ`. -/
@[expose, nolint defsWithUnderscore]
def forwardLeaderHistoryStrategy {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xlHist : Fin (t.val + 1) → Xl) : PMF Al :=
  (θ t π (h.1 (Fin.last t.val))).1 (xlHist (Fin.last t.val))

@[simp]
theorem forwardLeaderHistoryStrategy_apply {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xlHist : Fin (t.val + 1) → Xl) :
    forwardLeaderHistoryStrategy θ t π h xlHist =
      (θ t π (h.1 (Fin.last t.val))).1 (xlHist (Fin.last t.val)) :=
  rfl

/-- Forward-constructed history-level follower behavioral strategy induced by `θ`. -/
@[expose, nolint defsWithUnderscore]
def forwardFollowerHistoryStrategy {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) :
    HistoryFollowerStrategy T Xl Xf Al Af :=
  markovToHistoryFollowerStrategy (forwardFollowerStrategy θ)

@[simp]
theorem forwardFollowerHistoryStrategy_apply {T : ℕ} {Xl Xf Al Af : Type*}
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xfHist : Fin (t.val + 1) → Xf) :
    forwardFollowerHistoryStrategy θ t π h xfHist =
      (θ t π (h.1 (Fin.last t.val))).2 (xfHist (Fin.last t.val)) :=
  rfl

/-! ### 2. Forward Trajectories, Multi-Step Reward-to-Go, and SMFE Definitions -/

section ForwardAndEquilibrium

variable {T : ℕ} {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Xf] [Fintype Al] [Fintype Af]

/-- Forward coupled belief and mean-field trajectory $(\pi_t, z_t)_{t \ge 0}$ driven by common-agent
policy `θ` and realized leader action sequence `alSeq : Fin T → Al`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def forwardStateTraj (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) :
    ℕ → LeaderBelief Xl × MeanFieldState Xf
  | 0 => (G.initLeaderBelief, G.initMeanField)
  | t + 1 =>
    let pz := forwardStateTraj G θ alSeq t
    if ht : t < T then
      let tFin : Fin T := ⟨t, ht⟩
      (beliefUpdate (G.leaderKernel tFin) pz.1 pz.2 (θ tFin pz.1 pz.2).1 (alSeq tFin),
       meanFieldUpdate (G.followerKernel tFin) pz.1 pz.2 (θ tFin pz.1 pz.2).1 (θ tFin pz.1 pz.2).2)
    else
      pz

/-- Forward belief trajectory $\pi_t$ induced by `θ` and `alSeq`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def forwardBeliefTraj (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) (t : ℕ) :
    LeaderBelief Xl :=
  (forwardStateTraj G θ alSeq t).1

/-- Forward mean-field trajectory $z_t$ induced by `θ` and `alSeq`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def forwardMeanFieldTraj (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) (t : ℕ) :
    MeanFieldState Xf :=
  (forwardStateTraj G θ alSeq t).2

@[simp]
theorem forwardBeliefTraj_zero (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) :
    forwardBeliefTraj G θ alSeq 0 = G.initLeaderBelief :=
  rfl

@[simp]
theorem forwardMeanFieldTraj_zero (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) :
    forwardMeanFieldTraj G θ alSeq 0 = G.initMeanField :=
  rfl

theorem forwardBeliefTraj_succ (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) (t : Fin T) :
    forwardBeliefTraj G θ alSeq (t.val + 1) =
      beliefUpdate (G.leaderKernel t)
        (forwardBeliefTraj G θ alSeq t.val) (forwardMeanFieldTraj G θ alSeq t.val)
        (θ t (forwardBeliefTraj G θ alSeq t.val) (forwardMeanFieldTraj G θ alSeq t.val)).1
        (alSeq t) := by
  change (forwardStateTraj G θ alSeq (t.val + 1)).1 = _
  simp [forwardStateTraj, t.isLt, forwardBeliefTraj, forwardMeanFieldTraj]

theorem forwardMeanFieldTraj_succ (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) (t : Fin T) :
    forwardMeanFieldTraj G θ alSeq (t.val + 1) =
      meanFieldUpdate (G.followerKernel t)
        (forwardBeliefTraj G θ alSeq t.val) (forwardMeanFieldTraj G θ alSeq t.val)
        (θ t (forwardBeliefTraj G θ alSeq t.val) (forwardMeanFieldTraj G θ alSeq t.val)).1
        (θ t (forwardBeliefTraj G θ alSeq t.val) (forwardMeanFieldTraj G θ alSeq t.val)).2 := by
  change (forwardStateTraj G θ alSeq (t.val + 1)).2 = _
  simp [forwardStateTraj, t.isLt, forwardBeliefTraj, forwardMeanFieldTraj]

/-- Multi-step expected discounted reward-to-go from stage `t` to `T` for a follower playing Markov
strategy `σf` against leader strategy `σl` and population evolution `(σl, σf_pop)`. -/
@[nolint defsWithUnderscore]
noncomputable def followerRewardToGo (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    stageFollowerBellmanObj G tFin (followerRewardToGo G σl σf_pop σf (t + 1)) π z
      (meanFieldUpdate (G.followerKernel tFin) π z (σl tFin π z) (σf_pop tFin π z))
      (σl tFin π z) (σf tFin π z xf) xf
  else
    0
termination_by T - t

theorem followerRewardToGo_of_ge (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af)
    {t : ℕ} (ht : T ≤ t) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G σl σf_pop σf t π z xf = 0 := by
  rw [followerRewardToGo]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

@[simp]
theorem followerRewardToGo_terminal (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G σl σf_pop σf T π z xf = 0 :=
  followerRewardToGo_of_ge G σl σf_pop σf le_rfl π z xf

theorem followerRewardToGo_step (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf) :
    followerRewardToGo G σl σf_pop σf t.val π z xf =
      stageFollowerBellmanObj G t (followerRewardToGo G σl σf_pop σf (t.val + 1)) π z
        (meanFieldUpdate (G.followerKernel t) π z (σl t π z) (σf_pop t π z))
        (σl t π z) (σf t π z xf) xf := by
  rw [followerRewardToGo]
  exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- Multi-step expected discounted reward-to-go from stage `t` to `T` for a follower playing a
general history-dependent behavioral strategy `σf : HistoryFollowerStrategy T Xl Xf Al Af`. -/
@[nolint defsWithUnderscore]
noncomputable def followerHistoryRewardToGo (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (σf : HistoryFollowerStrategy T Xl Xf Al Af)
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al)
    (xfHist : Fin (t + 1) → Xf) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    let z := h.1 (Fin.last t)
    let xf := xfHist (Fin.last t)
    let γl := σl tFin π z
    let zNext := meanFieldUpdate (G.followerKernel tFin) π z γl (σf_pop tFin π z)
    let df := σf tFin π h xfHist
    ∑ xl : Xl, ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
      (π xl).toReal * (df af).toReal * (γl xl al).toReal *
        (G.followerKernel tFin z xf al af xf').toReal *
        (G.followerReward tFin z xl xf al af +
          G.discount *
            followerHistoryRewardToGo G σl σf_pop σf (t + 1)
              (beliefUpdate (G.leaderKernel tFin) π z γl al)
              (extendCommonHistory h zNext al) (extendHistory xfHist xf'))
  else
    0
termination_by T - t

theorem followerHistoryRewardToGo_of_ge (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (σf : HistoryFollowerStrategy T Xl Xf Al Af)
    {t : ℕ} (ht : T ≤ t) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al)
    (xfHist : Fin (t + 1) → Xf) :
    followerHistoryRewardToGo G σl σf_pop σf t π h xfHist = 0 := by
  show followerHistoryRewardToGo G σl σf_pop σf t π h xfHist = 0
  rw [followerHistoryRewardToGo]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

@[simp]
theorem followerHistoryRewardToGo_terminal (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (σf : HistoryFollowerStrategy T Xl Xf Al Af)
    (π : LeaderBelief Xl) (h : CommonHistory T Xf Al) (xfHist : Fin (T + 1) → Xf) :
    followerHistoryRewardToGo G σl σf_pop σf T π h xfHist = 0 :=
  followerHistoryRewardToGo_of_ge G σl σf_pop σf le_rfl π h xfHist

theorem followerHistoryRewardToGo_step (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (σf : HistoryFollowerStrategy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xfHist : Fin (t.val + 1) → Xf) :
    followerHistoryRewardToGo G σl σf_pop σf t.val π h xfHist =
      let z := h.1 (Fin.last t.val)
      let xf := xfHist (Fin.last t.val)
      let γl := σl t π z
      let zNext := meanFieldUpdate (G.followerKernel t) π z γl (σf_pop t π z)
      let df := σf t π h xfHist
      ∑ xl : Xl, ∑ al : Al, ∑ af : Af, ∑ xf' : Xf,
        (π xl).toReal * (df af).toReal * (γl xl al).toReal *
          (G.followerKernel t z xf al af xf').toReal *
          (G.followerReward t z xl xf al af +
            G.discount *
              followerHistoryRewardToGo G σl σf_pop σf (t.val + 1)
                (beliefUpdate (G.leaderKernel t) π z γl al)
                (extendCommonHistory h zNext al) (extendHistory xfHist xf')) := by
  rw [followerHistoryRewardToGo]
  exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- For any Markovian follower strategy `σf`, its history-level reward-to-go coincides with
`followerRewardToGo` at `(h.1 (Fin.last t), xfHist (Fin.last t))`. -/
theorem followerHistoryRewardToGo_markov_eq (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al)
    (xfHist : Fin (t + 1) → Xf) :
    followerHistoryRewardToGo G σl σf_pop (markovToHistoryFollowerStrategy σf) t π h xfHist =
      followerRewardToGo G σl σf_pop σf t π (h.1 (Fin.last t)) (xfHist (Fin.last t)) := by
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    rw [followerHistoryRewardToGo_step G σl σf_pop (markovToHistoryFollowerStrategy σf) tFin,
      followerRewardToGo_step G σl σf_pop σf tFin]
    dsimp only [markovToHistoryFollowerStrategy_apply]
    rw [stageFollowerBellmanObj_def]
    congr 1; ext xl; congr 1; ext al; congr 1; ext af; congr 1; ext xf'
    have ih :=
      followerHistoryRewardToGo_markov_eq G σl σf_pop σf (t + 1)
        (beliefUpdate (G.leaderKernel tFin) π (h.1 (Fin.last t))
          (σl tFin π (h.1 (Fin.last t))) al)
        (extendCommonHistory h
          (meanFieldUpdate (G.followerKernel tFin) π (h.1 (Fin.last t))
            (σl tFin π (h.1 (Fin.last t))) (σf_pop tFin π (h.1 (Fin.last t)))) al)
        (extendHistory xfHist xf')
    simp only [extendCommonHistory_fst_last, extendHistory_last] at ih
    rw [ih]
  else
    have hge : T ≤ t := not_lt.mp ht
    rw [followerHistoryRewardToGo_of_ge G σl σf_pop _ hge,
      followerRewardToGo_of_ge G σl σf_pop _ hge]
termination_by T - t

/-- Multi-step expected discounted reward-to-go from stage `t` to `T` for the leader under Markovian
strategies `(σl, σf)`. -/
@[nolint defsWithUnderscore]
noncomputable def leaderRewardToGo (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    stageLeaderBellmanObj G tFin (leaderRewardToGo G σl σf (t + 1)) π z
      (σl tFin π z) (σf tFin π z) xl
  else
    0
termination_by T - t

theorem leaderRewardToGo_of_ge (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    {t : ℕ} (ht : T ≤ t) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    leaderRewardToGo G σl σf t π z xl = 0 := by
  rw [leaderRewardToGo]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

@[simp]
theorem leaderRewardToGo_terminal (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    leaderRewardToGo G σl σf T π z xl = 0 :=
  leaderRewardToGo_of_ge G σl σf le_rfl π z xl

theorem leaderRewardToGo_step (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : Fin T) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl) :
    leaderRewardToGo G σl σf t.val π z xl =
      stageLeaderBellmanObj G t (leaderRewardToGo G σl σf (t.val + 1)) π z
        (σl t π z) (σf t π z) xl := by
  rw [leaderRewardToGo]
  exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- Multi-step expected discounted reward-to-go from stage `t` to `T` for the leader playing a
general history-dependent behavioral strategy `σl : HistoryLeaderStrategy T Xl Xf Al` against a
history-dependent follower prescription strategy
`σf : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af`. -/
@[nolint defsWithUnderscore]
noncomputable def leaderHistoryRewardToGo (G : StackelbergMFG T Xl Xf Al Af)
    (σl : HistoryLeaderStrategy T Xl Xf Al)
    (σf : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af)
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al)
    (xlHist : Fin (t + 1) → Xl) : ℝ :=
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    let z := h.1 (Fin.last t)
    let xl := xlHist (Fin.last t)
    let xlPrefix : Fin t → Xl := fun i ↦ xlHist i.castSucc
    let γl : LeaderPrescription Xl Al := fun x ↦ σl tFin π h (extendHistory xlPrefix x)
    let γf : FollowerPrescription Xf Af := σf tFin π h
    ∑ al : Al, ∑ xl' : Xl,
      (γl xl al).toReal * (G.leaderKernel tFin z xl al xl').toReal *
        (G.leaderReward tFin z xl al +
          G.discount *
            leaderHistoryRewardToGo G σl σf (t + 1)
              (beliefUpdate (G.leaderKernel tFin) π z γl al)
              (extendCommonHistory h (meanFieldUpdate (G.followerKernel tFin) π z γl γf) al)
              (extendHistory xlHist xl'))
  else
    0
termination_by T - t

theorem leaderHistoryRewardToGo_of_ge (G : StackelbergMFG T Xl Xf Al Af)
    (σl : HistoryLeaderStrategy T Xl Xf Al)
    (σf : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af)
    {t : ℕ} (ht : T ≤ t) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al)
    (xlHist : Fin (t + 1) → Xl) :
    leaderHistoryRewardToGo G σl σf t π h xlHist = 0 := by
  show leaderHistoryRewardToGo G σl σf t π h xlHist = 0
  rw [leaderHistoryRewardToGo]
  exact dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))

@[simp]
theorem leaderHistoryRewardToGo_terminal (G : StackelbergMFG T Xl Xf Al Af)
    (σl : HistoryLeaderStrategy T Xl Xf Al)
    (σf : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af)
    (π : LeaderBelief Xl) (h : CommonHistory T Xf Al) (xlHist : Fin (T + 1) → Xl) :
    leaderHistoryRewardToGo G σl σf T π h xlHist = 0 :=
  leaderHistoryRewardToGo_of_ge G σl σf le_rfl π h xlHist

theorem leaderHistoryRewardToGo_step (G : StackelbergMFG T Xl Xf Al Af)
    (σl : HistoryLeaderStrategy T Xl Xf Al)
    (σf : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af)
    (t : Fin T) (π : LeaderBelief Xl) (h : CommonHistory t.val Xf Al)
    (xlHist : Fin (t.val + 1) → Xl) :
    leaderHistoryRewardToGo G σl σf t.val π h xlHist =
      let z := h.1 (Fin.last t.val)
      let xl := xlHist (Fin.last t.val)
      let xlPrefix : Fin t.val → Xl := fun i ↦ xlHist i.castSucc
      let γl : LeaderPrescription Xl Al := fun x ↦ σl t π h (extendHistory xlPrefix x)
      let γf : FollowerPrescription Xf Af := σf t π h
      ∑ al : Al, ∑ xl' : Xl,
        (γl xl al).toReal * (G.leaderKernel t z xl al xl').toReal *
          (G.leaderReward t z xl al +
            G.discount *
              leaderHistoryRewardToGo G σl σf (t.val + 1)
                (beliefUpdate (G.leaderKernel t) π z γl al)
                (extendCommonHistory h (meanFieldUpdate (G.followerKernel t) π z γl γf) al)
                (extendHistory xlHist xl')) := by
  rw [leaderHistoryRewardToGo]
  exact dite_eq_left_of_eq_true (eq_true t.isLt)

/-- For any Markovian strategy pair `(σl, σf)`, its history-level leader reward-to-go coincides with
`leaderRewardToGo` at `(h.1 (Fin.last t), xlHist (Fin.last t))`. -/
theorem leaderHistoryRewardToGo_markov_eq (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al)
    (xlHist : Fin (t + 1) → Xl) :
    leaderHistoryRewardToGo G (markovToHistoryLeaderStrategy σl)
        (markovToHistoryFollowerPrescriptionStrategy σf) t π h xlHist =
      leaderRewardToGo G σl σf t π (h.1 (Fin.last t)) (xlHist (Fin.last t)) := by
  if ht : t < T then
    let tFin : Fin T := ⟨t, ht⟩
    rw [leaderHistoryRewardToGo_step G (markovToHistoryLeaderStrategy σl)
        (markovToHistoryFollowerPrescriptionStrategy σf) tFin,
      leaderRewardToGo_step G σl σf tFin]
    simp only [markovToHistoryLeaderStrategy_apply,
      markovToHistoryFollowerPrescriptionStrategy_apply, extendHistory_last]
    rw [stageLeaderBellmanObj_def]
    congr 1; ext al; congr 1; ext xl'
    have ih :=
      leaderHistoryRewardToGo_markov_eq G σl σf (t + 1)
        (beliefUpdate (G.leaderKernel tFin) π (h.1 (Fin.last t))
          (σl tFin π (h.1 (Fin.last t))) al)
        (extendCommonHistory h
          (meanFieldUpdate (G.followerKernel tFin) π (h.1 (Fin.last t))
            (σl tFin π (h.1 (Fin.last t))) (σf tFin π (h.1 (Fin.last t)))) al)
        (extendHistory xlHist xl')
    simp only [extendCommonHistory_fst_last, extendHistory_last] at ih
    rw [ih]
  else
    have hge : T ≤ t := not_lt.mp ht
    rw [leaderHistoryRewardToGo_of_ge G _ _ hge, leaderRewardToGo_of_ge G _ _ hge]
termination_by T - t

/-- Follower best-response optimality from stage `t` at `(π, z, xf)` over Markovian follower
strategies. -/
@[expose, nolint defsWithUnderscore]
def IsFollowerBestResponseFrom (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf)
    (σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ σf' : MarkovFollowerStrategy T Xl Xf Af,
    followerRewardToGo G σl σf_pop σf' t π z xf ≤ followerRewardToGo G σl σf_pop σf t π z xf

theorem isFollowerBestResponseFrom_iff (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf)
    (σf : MarkovFollowerStrategy T Xl Xf Af) :
    IsFollowerBestResponseFrom G σl σf_pop t π z xf σf ↔
      ∀ σf' : MarkovFollowerStrategy T Xl Xf Af,
        followerRewardToGo G σl σf_pop σf' t π z xf ≤
          followerRewardToGo G σl σf_pop σf t π z xf :=
  by rfl

/-- Follower best-response optimality on the continuation subgame starting at stage `t` (for all
stages `k ≥ t`). -/
@[expose, nolint defsWithUnderscore]
def IsFollowerBestResponseOnSubgame (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (t : ℕ) (σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ (k : ℕ), t ≤ k → ∀ (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf),
    IsFollowerBestResponseFrom G σl σf_pop k π z xf σf

/-- Global follower best-response optimality $\tilde{\sigma}^f \in BR^f(z, \tilde{\sigma}^l)$ across
all stages, beliefs, mean-field states, and follower private states. -/
@[expose, nolint defsWithUnderscore]
def IsFollowerBestResponse (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf),
    IsFollowerBestResponseFrom G σl σf_pop t π z xf σf

theorem isFollowerBestResponse_iff (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af) :
    IsFollowerBestResponse G σl σf_pop σf ↔
      ∀ (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xf : Xf),
        IsFollowerBestResponseFrom G σl σf_pop t π z xf σf :=
  by rfl

@[simp]
theorem isFollowerBestResponseOnSubgame_zero_iff (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop σf : MarkovFollowerStrategy T Xl Xf Af) :
    IsFollowerBestResponseOnSubgame G σl σf_pop 0 σf ↔
      IsFollowerBestResponse G σl σf_pop σf := by
  show IsFollowerBestResponseOnSubgame G σl σf_pop 0 σf ↔ _
  simp [IsFollowerBestResponseOnSubgame, IsFollowerBestResponse]

/-- Global follower best-response optimality against all general history-dependent follower
deviations `σf' : HistoryFollowerStrategy T Xl Xf Al Af`. -/
@[expose, nolint defsWithUnderscore]
def IsHistoryFollowerBestResponse (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf_pop : MarkovFollowerStrategy T Xl Xf Af)
    (σf : HistoryFollowerStrategy T Xl Xf Al Af) : Prop :=
  ∀ (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al) (xfHist : Fin (t + 1) → Xf)
    (σf' : HistoryFollowerStrategy T Xl Xf Al Af),
    followerHistoryRewardToGo G σl σf_pop σf' t π h xfHist ≤
      followerHistoryRewardToGo G σl σf_pop σf t π h xfHist

/-- Mean-field and belief trajectory consistency $z = \Lambda(\sigma^l, \sigma^f)$. -/
@[expose, nolint defsWithUnderscore]
def IsMeanFieldConsistent (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) : Prop :=
  πTraj 0 = G.initLeaderBelief ∧ zTraj 0 = G.initMeanField ∧
    ∀ t : Fin T,
      πTraj (t.val + 1) = beliefUpdate (G.leaderKernel t) (πTraj t.val) (zTraj t.val)
        (σl t (πTraj t.val) (zTraj t.val)) (alSeq t) ∧
      zTraj (t.val + 1) = meanFieldUpdate (G.followerKernel t) (πTraj t.val) (zTraj t.val)
        (σl t (πTraj t.val) (zTraj t.val)) (σf t (πTraj t.val) (zTraj t.val))

theorem isMeanFieldConsistent_iff (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) :
    IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ↔
      πTraj 0 = G.initLeaderBelief ∧ zTraj 0 = G.initMeanField ∧
        ∀ t : Fin T,
          πTraj (t.val + 1) = beliefUpdate (G.leaderKernel t) (πTraj t.val) (zTraj t.val)
            (σl t (πTraj t.val) (zTraj t.val)) (alSeq t) ∧
          zTraj (t.val + 1) = meanFieldUpdate (G.followerKernel t) (πTraj t.val) (zTraj t.val)
            (σl t (πTraj t.val) (zTraj t.val)) (σf t (πTraj t.val) (zTraj t.val)) :=
  by rfl

/-- The forward trajectories constructed from `θ` satisfy `IsMeanFieldConsistent`. -/
theorem isMeanFieldConsistent_forwardTraj (G : StackelbergMFG T Xl Xf Al Af)
    (θ : MarkovCommonAgentPolicy T Xl Xf Al Af) (alSeq : Fin T → Al) :
    IsMeanFieldConsistent G (forwardLeaderStrategy θ) (forwardFollowerStrategy θ) alSeq
      (forwardBeliefTraj G θ alSeq) (forwardMeanFieldTraj G θ alSeq) :=
  ⟨rfl, rfl, fun t ↦ ⟨forwardBeliefTraj_succ G θ alSeq t, forwardMeanFieldTraj_succ G θ alSeq t⟩⟩

/-- Any belief and mean-field trajectories satisfying `IsMeanFieldConsistent` for `(σl, σf)` agree
on all stages `t ≤ T` with `forwardBeliefTraj` and `forwardMeanFieldTraj` for
`θ t π z := (σl t π z, σf t π z)`. -/
theorem eq_forwardTraj_of_isMeanFieldConsistent (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf)
    (hCons : IsMeanFieldConsistent G σl σf alSeq πTraj zTraj)
    {t : ℕ} (ht : t ≤ T) :
    πTraj t = forwardBeliefTraj G (fun s π z ↦ (σl s π z, σf s π z)) alSeq t ∧
      zTraj t = forwardMeanFieldTraj G (fun s π z ↦ (σl s π z, σf s π z)) alSeq t := by
  induction t with
  | zero => exact ⟨hCons.1, hCons.2.1⟩
  | succ t ih =>
    have htLt : t < T := ht
    let tFin : Fin T := ⟨t, htLt⟩
    obtain ⟨hπ, hz⟩ := ih (Nat.le_of_succ_le ht)
    obtain ⟨hπStep, hzStep⟩ := hCons.2.2 tFin
    refine ⟨?_, ?_⟩
    · rw [hπStep, forwardBeliefTraj_succ G (fun s π z ↦ (σl s π z, σf s π z)) alSeq tFin, hπ, hz]
    · rw [hzStep, forwardMeanFieldTraj_succ G (fun s π z ↦ (σl s π z, σf s π z)) alSeq tFin,
        hπ, hz]

/-- Literal full-commitment leader best-response optimality $\tilde{\sigma}^l \in BR^l(z)$: no
alternative multi-period leader commitment strategy `σl'` paired with a global follower mean-field
best response `σf'` (`IsFollowerBestResponse G σl' σf' σf'`) achieves a strictly higher leader
reward-to-go. -/
@[expose, nolint defsWithUnderscore]
def IsCommitmentLeaderBestResponse (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl)
    (σl' : MarkovLeaderStrategy T Xl Xf Al) (σf' : MarkovFollowerStrategy T Xl Xf Af),
    IsFollowerBestResponse G σl' σf' σf' →
    leaderRewardToGo G σl' σf' t π z xl ≤ leaderRewardToGo G σl σf t π z xl

/-- Literal full-commitment Stackelberg Mean-Field Equilibrium (SMFE): global follower best
response, mean-field consistency, and full-commitment leader best response. -/
@[expose, nolint defsWithUnderscore]
def IsCommitmentSMFE (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) : Prop :=
  IsFollowerBestResponse G σl σf σf ∧ IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ∧
    IsCommitmentLeaderBestResponse G σl σf

theorem isCommitmentSMFE_iff (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) :
    IsCommitmentSMFE G σl σf alSeq πTraj zTraj ↔
      IsFollowerBestResponse G σl σf σf ∧ IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ∧
        IsCommitmentLeaderBestResponse G σl σf :=
  by rfl

/-- Subgame-commitment leader best-response optimality: at each stage `t`, no leader strategy `σl'`
paired with a follower strategy `σf'` that is a best response on the continuation subgame `[t, T)`
achieves a strictly higher leader reward-to-go from stage `t`. -/
@[expose, nolint defsWithUnderscore]
def IsSubgameCommitmentLeaderBestResponse (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl)
    (σl' : MarkovLeaderStrategy T Xl Xf Al) (σf' : MarkovFollowerStrategy T Xl Xf Af),
    IsFollowerBestResponseOnSubgame G σl' σf' t σf' →
    leaderRewardToGo G σl' σf' t π z xl ≤ leaderRewardToGo G σl σf t π z xl

/-- Subgame-commitment Stackelberg Mean-Field Equilibrium. Every `IsSubgameCommitmentSMFE` is in
particular an `IsCommitmentSMFE`. -/
@[expose, nolint defsWithUnderscore]
def IsSubgameCommitmentSMFE (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) : Prop :=
  IsFollowerBestResponse G σl σf σf ∧ IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ∧
    IsSubgameCommitmentLeaderBestResponse G σl σf

theorem isCommitmentSMFE_of_isSubgameCommitmentSMFE (G : StackelbergMFG T Xl Xf Al Af)
    {σl : MarkovLeaderStrategy T Xl Xf Al} {σf : MarkovFollowerStrategy T Xl Xf Af}
    {alSeq : Fin T → Al} {πTraj : ℕ → LeaderBelief Xl} {zTraj : ℕ → MeanFieldState Xf}
    (h : IsSubgameCommitmentSMFE G σl σf alSeq πTraj zTraj) :
    IsCommitmentSMFE G σl σf alSeq πTraj zTraj :=
  ⟨h.1, h.2.1, fun t π z xl σl' σf' hF ↦ h.2.2 t π z xl σl' σf' fun k _ π' z' xf' ↦ hF k π' z' xf'⟩

/-- Stagewise feedback Stackelberg leader best-response optimality: no alternative leader strategy
`σl'` paired with stagewise follower best responses `σf'` evaluated under the equilibrium follower
continuation value `followerRewardToGo G σl σf σf (s.val + 1)` achieves a strictly higher leader
reward-to-go. -/
@[expose, nolint defsWithUnderscore]
def IsFeedbackLeaderBestResponse (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ (t : ℕ) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (xl : Xl)
    (σl' : MarkovLeaderStrategy T Xl Xf Al) (σf' : MarkovFollowerStrategy T Xl Xf Af),
    (∀ (s : Fin T) (π' : LeaderBelief Xl) (z' : MeanFieldState Xf),
      IsStageFollowerBR G s (followerRewardToGo G σl σf σf (s.val + 1)) π' z'
        (σl' s π' z') (σf' s π' z')) →
    leaderRewardToGo G σl' σf' t π z xl ≤ leaderRewardToGo G σl σf t π z xl

/-- Stagewise feedback Stackelberg Mean-Field Equilibrium (Markov-perfect Stackelberg mean-field
equilibrium characterized by the backward-forward master equation recursion for general horizon
`T`). -/
@[expose, nolint defsWithUnderscore]
def IsFeedbackSMFE (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) : Prop :=
  IsFollowerBestResponse G σl σf σf ∧ IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ∧
    IsFeedbackLeaderBestResponse G σl σf

theorem isFeedbackSMFE_iff (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) :
    IsFeedbackSMFE G σl σf alSeq πTraj zTraj ↔
      IsFollowerBestResponse G σl σf σf ∧ IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ∧
        IsFeedbackLeaderBestResponse G σl σf :=
  by rfl

/-- History-level stagewise feedback Stackelberg leader best-response optimality: no alternative
history-dependent leader strategy `σl'` paired with history-dependent stagewise follower best
responses `σf'` evaluated under the equilibrium follower continuation value
`followerRewardToGo G σl σf σf (s.val + 1)` achieves a strictly higher leader reward-to-go. -/
@[expose, nolint defsWithUnderscore]
def IsHistoryFeedbackLeaderBestResponse (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af) : Prop :=
  ∀ (t : ℕ) (π : LeaderBelief Xl) (h : CommonHistory t Xf Al) (xlHist : Fin (t + 1) → Xl)
    (σl' : HistoryLeaderStrategy T Xl Xf Al)
    (σf' : HistoryFollowerPrescriptionStrategy T Xl Xf Al Af),
    (∀ (s : Fin T) (π' : LeaderBelief Xl) (h' : CommonHistory s.val Xf Al)
      (xlPrefix' : Fin s.val → Xl),
      IsStageFollowerBR G s (followerRewardToGo G σl σf σf (s.val + 1)) π'
        (h'.1 (Fin.last s.val)) (fun x ↦ σl' s π' h' (extendHistory xlPrefix' x))
        (σf' s π' h')) →
    leaderHistoryRewardToGo G σl' σf' t π h xlHist ≤
      leaderHistoryRewardToGo G (markovToHistoryLeaderStrategy σl)
        (markovToHistoryFollowerPrescriptionStrategy σf) t π h xlHist

/-- History-level stagewise feedback Stackelberg Mean-Field Equilibrium: both follower and leader
deviations range over general history-dependent behavioral strategies. -/
@[expose, nolint defsWithUnderscore]
def IsHistoryFeedbackSMFE (G : StackelbergMFG T Xl Xf Al Af)
    (σl : MarkovLeaderStrategy T Xl Xf Al) (σf : MarkovFollowerStrategy T Xl Xf Af)
    (alSeq : Fin T → Al) (πTraj : ℕ → LeaderBelief Xl) (zTraj : ℕ → MeanFieldState Xf) : Prop :=
  IsHistoryFollowerBestResponse G σl σf (markovToHistoryFollowerStrategy σf) ∧
    IsMeanFieldConsistent G σl σf alSeq πTraj zTraj ∧
    IsHistoryFeedbackLeaderBestResponse G σl σf

/-- Every history-level feedback SMFE is in particular a Markovian feedback SMFE. -/
theorem isFeedbackSMFE_of_isHistoryFeedbackSMFE (G : StackelbergMFG T Xl Xf Al Af)
    {σl : MarkovLeaderStrategy T Xl Xf Al} {σf : MarkovFollowerStrategy T Xl Xf Af}
    {alSeq : Fin T → Al} {πTraj : ℕ → LeaderBelief Xl} {zTraj : ℕ → MeanFieldState Xf}
    (h : IsHistoryFeedbackSMFE G σl σf alSeq πTraj zTraj) :
    IsFeedbackSMFE G σl σf alSeq πTraj zTraj := by
  refine ⟨?_, h.2.1, ?_⟩
  · intro t π z xf σf'
    by_cases ht : t < T
    · have hAl : Nonempty Al := nonempty_of_pmf (σl ⟨t, ht⟩ π z (nonempty_of_pmf π).some)
      let hHist : CommonHistory t Xf Al := (fun _ ↦ z, fun _ ↦ hAl.some)
      let xfHist : Fin (t + 1) → Xf := fun _ ↦ xf
      have hBR := h.1 t π hHist xfHist (markovToHistoryFollowerStrategy σf')
      simpa [followerHistoryRewardToGo_markov_eq, hHist, xfHist] using hBR
    · have hge : T ≤ t := not_lt.mp ht
      rw [followerRewardToGo_of_ge G σl σf σf' hge, followerRewardToGo_of_ge G σl σf σf hge]
  · intro t π z xl σl' σf' hStageBR
    by_cases ht : t < T
    · have hAl : Nonempty Al := nonempty_of_pmf (σl ⟨t, ht⟩ π z xl)
      let hHist : CommonHistory t Xf Al := (fun _ ↦ z, fun _ ↦ hAl.some)
      let xlHist : Fin (t + 1) → Xl := fun _ ↦ xl
      have hHistBR := h.2.2 t π hHist xlHist (markovToHistoryLeaderStrategy σl')
        (markovToHistoryFollowerPrescriptionStrategy σf') (by
          intro s π' h' xlPrefix'
          have hEq :
              (fun x ↦ markovToHistoryLeaderStrategy σl' s π' h' (extendHistory xlPrefix' x)) =
                σl' s π' (h'.1 (Fin.last s.val)) := by
            funext x
            simp [markovToHistoryLeaderStrategy_apply, extendHistory_last]
          rw [hEq, markovToHistoryFollowerPrescriptionStrategy_apply]
          exact hStageBR s π' (h'.1 (Fin.last s.val)))
      simpa [leaderHistoryRewardToGo_markov_eq, hHist, xlHist] using hHistBR
    · have hge : T ≤ t := not_lt.mp ht
      rw [leaderRewardToGo_of_ge G σl' σf' hge, leaderRewardToGo_of_ge G σl σf hge]

end ForwardAndEquilibrium

end Papers.arxiv_2201_05959

end
