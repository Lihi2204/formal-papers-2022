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

public import Papers.arxiv_2201_05959.Model
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Ring

/-!
# Common-Agent Prescriptions, Mean-Field Evolution, Bayes Belief Update, and History Independence

This module formalizes the common-agent prescription approach, the mean-field population update
operator $\phi$, the Bayes posterior belief update operator $F$ on the leader's private state, and
conditional independence of leader and follower state histories given common information from
Deepanshu Vasal and Randall Berry, *"Master Equation for Discrete-Time Stackelberg Mean Field Games
with single leader"* (`arXiv:2201.05959v1`).

## Main declarations

- `Papers.arxiv_2201_05959.LeaderPrescription`, `Papers.arxiv_2201_05959.FollowerPrescription`,
  `Papers.arxiv_2201_05959.StagePrescription`,
  `Papers.arxiv_2201_05959.MarkovCommonAgentPolicy`: Markovian common-agent prescriptions and
  policies of type $\theta$.
- `Papers.arxiv_2201_05959.CommonHistory`, `Papers.arxiv_2201_05959.equivCommonAgentLeader`,
  `Papers.arxiv_2201_05959.equivCommonAgentFollower`: common information histories and bijections
  between player behavioral strategies and common-agent prescription generators.
- `Papers.arxiv_2201_05959.meanFieldUpdateWeight`, `Papers.arxiv_2201_05959.meanFieldUpdate`:
  mean-field population update $z_{t+1} = \phi(\pi_t, z_t, \gamma_t)$ on `PMF Xf`.
- `Papers.arxiv_2201_05959.beliefUpdate`, `Papers.arxiv_2201_05959.marginalizedBeliefUpdate`,
  `Papers.arxiv_2201_05959.beliefUpdate_cancel_phi`,
  `Papers.arxiv_2201_05959.marginalizedBeliefUpdate_cancel_phi`,
  `Papers.arxiv_2201_05959.exists_beliefUpdate_independent_of_theta`: action-conditioned and
  action-marginalized Bayes belief updates on `PMF Xl` and cancellation of the mean-field transition
  factor $\phi$.
- `Papers.arxiv_2201_05959.leaderHistoryWeight`,
  `Papers.arxiv_2201_05959.followerHistoryWeight`,
  `Papers.arxiv_2201_05959.jointHistoryWeight`,
  `Papers.arxiv_2201_05959.condLeaderHistoryDist`,
  `Papers.arxiv_2201_05959.condFollowerHistoryDist`,
  `Papers.arxiv_2201_05959.condJointHistoryDist`,
  `Papers.arxiv_2201_05959.toReal_condJointHistoryDist_eq_mul`: factorization of conditional
  joint state histories into leader and follower conditional `PMF` marginals.

## Source correspondence

- Section III-B (`Common agent approach`, `Main2.tex` lines 370–400):
  - Behavioral-to-prescription equivalence (line 372): `CommonHistory`,
    `LeaderHistoryPrescription`, `FollowerHistoryPrescription`, `equivCommonAgentLeader`,
    `equivCommonAgentFollower`.
  - Markovian common-agent policy and mean-field update (`Main2.tex` lines 374–380):
    `LeaderPrescription`, `FollowerPrescription`, `StagePrescription`, `MarkovCommonAgentPolicy`,
    `meanFieldUpdateWeight`, `sum_meanFieldUpdateWeight_eq_one`, `meanFieldUpdate`.
  - Lemma 1 (`Main2.tex` lines 383–396): `beliefPriorPush`, `leaderActionProb`,
    `beliefUpdateNumer`, `beliefUpdate`, `marginalizedBeliefUpdate`, `beliefUpdate_cancel_phi`,
    `marginalizedBeliefUpdate_cancel_phi`, `exists_beliefUpdate_independent_of_theta`.
- Appendix A (Claim 1, `Main2.tex` lines 1055–1093):
  `historyPrefix`, `leaderHistoryWeight`, `followerHistoryWeight`, `jointHistoryWeight`,
  `jointHistoryWeight_eq_mul`, `sum_jointHistoryWeight_eq_mul`,
  `condLeaderHistoryDist`, `condFollowerHistoryDist`, `condJointHistoryDist`,
  `toReal_condJointHistoryDist_eq_mul`.

## Formalization notes

1. **Action conditioning in Lemma 1 (`Main2.tex` lines 383–396)**: The statement writes
   $F(\pi_t, z_t, \gamma_t^l, a_t^l)$ conditioned on the observed leader action $a_t^l$ (as used
   throughout Section IV and Appendices B–F), whereas the displayed proof equation additionally sums
   over $a_t^l$; both the action-conditioned posterior (`beliefUpdate`, `beliefUpdate_cancel_phi`)
   and the action-marginalized posterior (`marginalizedBeliefUpdate`,
   `marginalizedBeliefUpdate_cancel_phi`) are proved here.
2. **Positive-probability Bayes conditioning and off-path fallback (`Main2.tex` lines 274,
   392–393)**: Under the *a.s.* convention (`Main2.tex` line 274), the Bayes ratio in
   `beliefUpdate_cancel_phi` and `exists_beliefUpdate_independent_of_theta` assumes nonzero
   mean-field transition probability (`phiVal ≠ 0`) and positive leader-action probability
   (`0 < leaderActionProb π γl al`); on zero-probability off-path actions, `beliefUpdate` falls back
   to `beliefPriorPush`.
-/

public section

namespace Papers.arxiv_2201_05959

open scoped BigOperators ENNReal

/-! ### 1. Prescriptions, Common-Agent Policies, and Mean-Field Update $\phi$ -/

/-- Markovian leader prescription $\gamma_t^l : \mathcal{X}^l \to \mathcal{P}(\mathcal{A}^l)$
mapping the leader's current private state to an action distribution. -/
@[nolint defsWithUnderscore]
abbrev LeaderPrescription (Xl Al : Type*) :=
  Xl → PMF Al

/-- Markovian follower prescription $\gamma_t^f : \mathcal{X}^f \to \mathcal{P}(\mathcal{A}^f)$
mapping a follower's current private state to an action distribution. -/
@[nolint defsWithUnderscore]
abbrev FollowerPrescription (Xf Af : Type*) :=
  Xf → PMF Af

/-- Joint stage prescription pair $\gamma_t = (\gamma_t^l, \gamma_t^f)$ generated by the common
agent at stage `t`. -/
@[nolint defsWithUnderscore]
abbrev StagePrescription (Xl Xf Al Af : Type*) :=
  LeaderPrescription Xl Al × FollowerPrescription Xf Af

/-- Markovian common-agent policy profile $\theta = (\theta_t)_{t \in [T]}$ mapping the stage index,
leader belief $\pi_t$, and mean-field state $z_t$ to a joint stage prescription
$\gamma_t = \theta_t[\pi_t, z_t]$. -/
@[nolint defsWithUnderscore]
abbrev MarkovCommonAgentPolicy (T : ℕ) (Xl Xf Al Af : Type*) :=
  Fin T → LeaderBelief Xl → MeanFieldState Xf → StagePrescription Xl Xf Al Af

/-- Common information history $(z_{1:t+1}, a_{1:t}^l) \in \mathcal{Z}^{t+1} \times
(\mathcal{A}^l)^t$ observed publicly by all players at stage `t`. -/
@[nolint defsWithUnderscore]
abbrev CommonHistory (t : ℕ) (Xf Al : Type*) :=
  (Fin (t + 1) → MeanFieldState Xf) × (Fin t → Al)

/-- History-level leader prescription $\gamma_t^l : (\mathcal{X}^l)^{t+1} \to
\mathcal{P}(\mathcal{A}^l)$ mapping the leader's private state history to an action distribution. -/
@[nolint defsWithUnderscore]
abbrev LeaderHistoryPrescription (t : ℕ) (Xl Al : Type*) :=
  (Fin (t + 1) → Xl) → PMF Al

/-- History-level follower prescription $\gamma_t^f : (\mathcal{X}^f)^{t+1} \to
\mathcal{P}(\mathcal{A}^f)$ mapping a follower's private state history to an action distribution. -/
@[nolint defsWithUnderscore]
abbrev FollowerHistoryPrescription (t : ℕ) (Xf Af : Type*) :=
  (Fin (t + 1) → Xf) → PMF Af

/-- Bijection between history-dependent leader behavioral strategies and common-agent leader
prescription generators. -/
@[expose, nolint defsWithUnderscore]
def equivCommonAgentLeader (t : ℕ) (Xl Xf Al : Type*) :
    (CommonHistory t Xf Al × (Fin (t + 1) → Xl) → PMF Al) ≃
      (CommonHistory t Xf Al → LeaderHistoryPrescription t Xl Al) :=
  Equiv.curry (CommonHistory t Xf Al) (Fin (t + 1) → Xl) (PMF Al)

@[simp]
theorem equivCommonAgentLeader_apply (t : ℕ) (Xl Xf Al : Type*)
    (σl : CommonHistory t Xf Al × (Fin (t + 1) → Xl) → PMF Al)
    (h : CommonHistory t Xf Al) (xHist : Fin (t + 1) → Xl) :
    equivCommonAgentLeader t Xl Xf Al σl h xHist = σl (h, xHist) :=
  rfl

@[simp]
theorem equivCommonAgentLeader_symm_apply (t : ℕ) (Xl Xf Al : Type*)
    (ψl : CommonHistory t Xf Al → LeaderHistoryPrescription t Xl Al)
    (hx : CommonHistory t Xf Al × (Fin (t + 1) → Xl)) :
    (equivCommonAgentLeader t Xl Xf Al).symm ψl hx = ψl hx.1 hx.2 :=
  rfl

/-- Bijection between history-dependent follower behavioral strategies and common-agent follower
prescription generators. -/
@[expose, nolint defsWithUnderscore]
def equivCommonAgentFollower (t : ℕ) (Xf Al Af : Type*) :
    (CommonHistory t Xf Al × (Fin (t + 1) → Xf) → PMF Af) ≃
      (CommonHistory t Xf Al → FollowerHistoryPrescription t Xf Af) :=
  Equiv.curry (CommonHistory t Xf Al) (Fin (t + 1) → Xf) (PMF Af)

@[simp]
theorem equivCommonAgentFollower_apply (t : ℕ) (Xf Al Af : Type*)
    (σf : CommonHistory t Xf Al × (Fin (t + 1) → Xf) → PMF Af)
    (h : CommonHistory t Xf Al) (xHist : Fin (t + 1) → Xf) :
    equivCommonAgentFollower t Xf Al Af σf h xHist = σf (h, xHist) :=
  rfl

@[simp]
theorem equivCommonAgentFollower_symm_apply (t : ℕ) (Xf Al Af : Type*)
    (ψf : CommonHistory t Xf Al → FollowerHistoryPrescription t Xf Af)
    (hx : CommonHistory t Xf Al × (Fin (t + 1) → Xf)) :
    (equivCommonAgentFollower t Xf Al Af).symm ψf hx = ψf hx.1 hx.2 :=
  rfl

section MeanFieldUpdate

variable {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Xf] [Fintype Al] [Fintype Af]

/-- Pointwise probability mass of the next mean-field population state
$\phi(\pi_t, z_t, \gamma_t)(x') = \sum_{x_t^f, x_t^l, a_t^f, a_t^l} z_t(x_t^f) \pi_t(x_t^l)
Q^f(x' \mid z_t, x_t^f, a_t^l, a_t^f) \gamma_t^f(a_t^f \mid x_t^f)
\gamma_t^l(a_t^l \mid x_t^l)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def meanFieldUpdateWeight
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (x' : Xf) : ℝ :=
  ∑ xf : Xf, ∑ xl : Xl, ∑ af : Af, ∑ al : Al,
    (z xf).toReal * (π xl).toReal * (Qf z xf al af x').toReal *
      (γf xf af).toReal * (γl xl al).toReal

theorem meanFieldUpdateWeight_def
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (x' : Xf) :
    meanFieldUpdateWeight Qf π z γl γf x' =
      ∑ xf : Xf, ∑ xl : Xl, ∑ af : Af, ∑ al : Al,
        (z xf).toReal * (π xl).toReal * (Qf z xf al af x').toReal *
          (γf xf af).toReal * (γl xl al).toReal :=
  rfl

theorem meanFieldUpdateWeight_nonneg
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (x' : Xf) :
    0 ≤ meanFieldUpdateWeight Qf π z γl γf x' :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            ENNReal.toReal_nonneg)
          ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg

/-- The mean-field update weights sum to `1` over all next follower states `x' : Xf`. -/
theorem sum_meanFieldUpdateWeight_eq_one
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) :
    (∑ x' : Xf, meanFieldUpdateWeight Qf π z γl γf x') = 1 := by
  have h_inner :
      ∀ (xf : Xf) (xl : Xl) (af : Af) (al : Al),
        (∑ x' : Xf,
          (z xf).toReal * (π xl).toReal * (Qf z xf al af x').toReal *
            (γf xf af).toReal * (γl xl al).toReal) =
          (z xf).toReal * (π xl).toReal * (γf xf af).toReal * (γl xl al).toReal := by
    intro xf xl af al
    calc
      (∑ x' : Xf,
          (z xf).toReal * (π xl).toReal * (Qf z xf al af x').toReal *
            (γf xf af).toReal * (γl xl al).toReal) =
          ((z xf).toReal * (π xl).toReal * (γf xf af).toReal * (γl xl al).toReal) *
            ∑ x' : Xf, (Qf z xf al af x').toReal := by
        rw [Finset.mul_sum]; congr 1; ext x'; ring
      _ = (z xf).toReal * (π xl).toReal * (γf xf af).toReal * (γl xl al).toReal := by
        rw [PMF.sum_toReal_eq_one, mul_one]
  unfold meanFieldUpdateWeight
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext xf; rw [Finset.sum_comm]
    arg 2; ext xl; rw [Finset.sum_comm]
    arg 2; ext af; rw [Finset.sum_comm]
  simp_rw [h_inner, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, ← Finset.mul_sum,
    PMF.sum_toReal_eq_one, mul_one, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one,
    PMF.sum_toReal_eq_one]

/-- Mean-field population update operator $z_{t+1} = \phi(\pi_t, z_t, \gamma_t)$. -/
@[nolint defsWithUnderscore]
noncomputable def meanFieldUpdate
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) : MeanFieldState Xf :=
  mkPMF (meanFieldUpdateWeight Qf π z γl γf)
    (meanFieldUpdateWeight_nonneg Qf π z γl γf)
    (sum_meanFieldUpdateWeight_eq_one Qf π z γl γf)

theorem meanFieldUpdate_def
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (x' : Xf) :
    ((meanFieldUpdate Qf π z γl γf) x').toReal = meanFieldUpdateWeight Qf π z γl γf x' :=
  toReal_mkPMF_apply _ _ _ x'

@[simp]
theorem toReal_meanFieldUpdate_apply
    (Qf : FollowerKernel Xf Al Af) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (γf : FollowerPrescription Xf Af) (x' : Xf) :
    ((meanFieldUpdate Qf π z γl γf) x').toReal =
      ∑ xf : Xf, ∑ xl : Xl, ∑ af : Af, ∑ al : Al,
        (z xf).toReal * (π xl).toReal * (Qf z xf al af x').toReal *
          (γf xf af).toReal * (γl xl al).toReal :=
  toReal_mkPMF_apply _ _ _ x'

end MeanFieldUpdate

/-! ### 2. Bayes Belief Update $F$ and Cancellation of $\phi$ -/

section BeliefPriorPush

variable {Xl Xf Al : Type*} [Fintype Xl]

/-- Prior-weighted one-step leader state pushforward
$\sum_{x_t^l} \pi_t(x_t^l) Q^l(x_{t+1}^l \mid z_t, x_t^l, a_t^l)$, used as the canonical off-path
fallback belief when `leaderActionProb π γl al = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def beliefPriorPush
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf) (al : Al) :
    LeaderBelief Xl :=
  π.bind (fun xl ↦ Ql z xl al)

theorem beliefPriorPush_def
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (al : Al) (xl' : Xl) :
    ((beliefPriorPush Ql π z al) xl').toReal =
      ∑ xl : Xl, (π xl).toReal * (Ql z xl al xl').toReal :=
  toReal_bind_apply π (fun xl ↦ Ql z xl al) xl'

@[simp]
theorem toReal_beliefPriorPush_apply
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (al : Al) (xl' : Xl) :
    ((beliefPriorPush Ql π z al) xl').toReal =
      ∑ xl : Xl, (π xl).toReal * (Ql z xl al xl').toReal :=
  toReal_bind_apply π (fun xl ↦ Ql z xl al) xl'

end BeliefPriorPush

section BeliefUpdate

variable {Xl Xf Al : Type*} [Fintype Xl]

/-- Prior probability $\sum_{x_t^l} \pi_t(x_t^l) \gamma_t^l(a_t^l \mid x_t^l)$ of observing leader
action `al` under common belief `π` and leader prescription `γl`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leaderActionProb (π : LeaderBelief Xl) (γl : LeaderPrescription Xl Al)
    (al : Al) : ℝ :=
  ∑ xl : Xl, (π xl).toReal * (γl xl al).toReal

theorem leaderActionProb_def (π : LeaderBelief Xl) (γl : LeaderPrescription Xl Al) (al : Al) :
    leaderActionProb π γl al = ∑ xl : Xl, (π xl).toReal * (γl xl al).toReal :=
  rfl

theorem leaderActionProb_nonneg (π : LeaderBelief Xl) (γl : LeaderPrescription Xl Al) (al : Al) :
    0 ≤ leaderActionProb π γl al :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

@[simp]
theorem sum_leaderActionProb_eq_one [Fintype Al]
    (π : LeaderBelief Xl) (γl : LeaderPrescription Xl Al) :
    (∑ al : Al, leaderActionProb π γl al) = 1 := by
  unfold leaderActionProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]

/-- Unnormalized Bayes numerator $\sum_{x_t^l} \pi_t(x_t^l) \gamma_t^l(a_t^l \mid x_t^l)
Q^l(x_{t+1}^l \mid z_t, x_t^l, a_t^l)$ for the leader belief update given action `al`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def beliefUpdateNumer
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) (xl' : Xl) : ℝ :=
  ∑ xl : Xl, (π xl).toReal * (γl xl al).toReal * (Ql z xl al xl').toReal

theorem beliefUpdateNumer_def
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) (xl' : Xl) :
    beliefUpdateNumer Ql π z γl al xl' =
      ∑ xl : Xl, (π xl).toReal * (γl xl al).toReal * (Ql z xl al xl').toReal :=
  rfl

theorem beliefUpdateNumer_nonneg
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) (xl' : Xl) :
    0 ≤ beliefUpdateNumer Ql π z γl al xl' :=
  Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

/-- Summing `beliefUpdateNumer` over `xl' : Xl` recovers `leaderActionProb π γl al`. -/
@[simp]
theorem sum_beliefUpdateNumer_eq
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) :
    (∑ xl' : Xl, beliefUpdateNumer Ql π z γl al xl') = leaderActionProb π γl al := by
  unfold beliefUpdateNumer leaderActionProb
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Action-conditioned Bayes belief update operator $\pi_{t+1} = F(\pi_t, z_t, \gamma_t^l, a_t^l)$,
returning the Bayes posterior whenever `0 < leaderActionProb π γl al` and `beliefPriorPush` on
zero-probability actions. -/
@[nolint defsWithUnderscore]
noncomputable def beliefUpdate
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) : LeaderBelief Xl :=
  mkPMF
    (fun xl' ↦
      if 0 < leaderActionProb π γl al then
        beliefUpdateNumer Ql π z γl al xl' / leaderActionProb π γl al
      else
        ((beliefPriorPush Ql π z al) xl').toReal)
    (fun xl' ↦ by
      split_ifs with h
      · exact div_nonneg (beliefUpdateNumer_nonneg Ql π z γl al xl') h.le
      · exact ENNReal.toReal_nonneg)
    (by
      by_cases h : 0 < leaderActionProb π γl al
      · simp only [h, ite_true, ← Finset.sum_div, sum_beliefUpdateNumer_eq]
        exact div_self h.ne'
      · simp only [h, ite_false, PMF.sum_toReal_eq_one])

theorem beliefUpdate_def
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) (xl' : Xl) :
    ((beliefUpdate Ql π z γl al) xl').toReal =
      if 0 < leaderActionProb π γl al then
        beliefUpdateNumer Ql π z γl al xl' / leaderActionProb π γl al
      else
        ((beliefPriorPush Ql π z al) xl').toReal :=
  toReal_mkPMF_apply _ _ _ xl'

@[simp]
theorem toReal_beliefUpdate_apply
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) (xl' : Xl) :
    ((beliefUpdate Ql π z γl al) xl').toReal =
      if 0 < leaderActionProb π γl al then
        beliefUpdateNumer Ql π z γl al xl' / leaderActionProb π γl al
      else
        ∑ xl : Xl, (π xl).toReal * (Ql z xl al xl').toReal := by
  rw [beliefUpdate_def, toReal_beliefPriorPush_apply]

theorem toReal_beliefUpdate_apply_of_pos
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al)
    (hpos : 0 < leaderActionProb π γl al) (xl' : Xl) :
    ((beliefUpdate Ql π z γl al) xl').toReal =
      beliefUpdateNumer Ql π z γl al xl' / leaderActionProb π γl al := by
  simp [hpos]

theorem toReal_beliefUpdate_apply_of_zero
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al)
    (hzero : leaderActionProb π γl al = 0) (xl' : Xl) :
    ((beliefUpdate Ql π z γl al) xl').toReal =
      ((beliefPriorPush Ql π z al) xl').toReal := by
  simp [hzero]

/-- Action-marginalized belief update $\sum_{x_t^l, a_t^l} \pi_t(x_t^l)
\gamma_t^l(a_t^l \mid x_t^l) Q^l(x_{t+1}^l \mid z_t, x_t^l, a_t^l)$, whose denominator sums to `1`
over $(x_t^l, a_t^l)$. -/
@[nolint defsWithUnderscore]
noncomputable def marginalizedBeliefUpdate [Fintype Al]
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) : LeaderBelief Xl :=
  mkPMF (fun xl' ↦ ∑ xl : Xl, ∑ al : Al,
      (π xl).toReal * (γl xl al).toReal * (Ql z xl al xl').toReal)
    (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    (by
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext xl; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, ← Finset.mul_sum,
        PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one])

theorem marginalizedBeliefUpdate_def [Fintype Al]
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (xl' : Xl) :
    ((marginalizedBeliefUpdate Ql π z γl) xl').toReal =
      ∑ xl : Xl, ∑ al : Al, (π xl).toReal * (γl xl al).toReal * (Ql z xl al xl').toReal :=
  toReal_mkPMF_apply _ _ _ xl'

@[simp]
theorem toReal_marginalizedBeliefUpdate_apply [Fintype Al]
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (xl' : Xl) :
    ((marginalizedBeliefUpdate Ql π z γl) xl').toReal =
      ∑ xl : Xl, ∑ al : Al, (π xl).toReal * (γl xl al).toReal * (Ql z xl al xl').toReal :=
  toReal_mkPMF_apply _ _ _ xl'

/-- Cancellation of the nonzero mean-field transition factor $\phi$ between numerator and
denominator in the action-conditioned Bayes belief update. -/
theorem beliefUpdate_cancel_phi
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (al : Al) (phiVal : ℝ)
    (hphi : phiVal ≠ 0) (hpos : 0 < leaderActionProb π γl al) (xl' : Xl) :
    (∑ xl : Xl, (π xl).toReal * phiVal * (γl xl al).toReal * (Ql z xl al xl').toReal) /
        (∑ xl : Xl, (π xl).toReal * phiVal * (γl xl al).toReal) =
      ((beliefUpdate Ql π z γl al) xl').toReal := by
  have hnum :
      (∑ xl : Xl, (π xl).toReal * phiVal * (γl xl al).toReal * (Ql z xl al xl').toReal) =
        phiVal * beliefUpdateNumer Ql π z γl al xl' := by
    unfold beliefUpdateNumer; rw [Finset.mul_sum]; congr 1; ext xl; ring
  have hden :
      (∑ xl : Xl, (π xl).toReal * phiVal * (γl xl al).toReal) =
        phiVal * leaderActionProb π γl al := by
    unfold leaderActionProb; rw [Finset.mul_sum]; congr 1; ext xl; ring
  rw [hnum, hden, mul_div_mul_left _ _ hphi, toReal_beliefUpdate_apply_of_pos Ql π z γl al hpos]

/-- Cancellation of the nonzero mean-field transition factor $\phi$ in the action-marginalized
Bayes quotient. -/
theorem marginalizedBeliefUpdate_cancel_phi [Fintype Al]
    (Ql : LeaderKernel Xl Xf Al) (π : LeaderBelief Xl) (z : MeanFieldState Xf)
    (γl : LeaderPrescription Xl Al) (phiVal : ℝ) (hphi : phiVal ≠ 0) (xl' : Xl) :
    (∑ xl : Xl, ∑ al : Al,
        (π xl).toReal * phiVal * (γl xl al).toReal * (Ql z xl al xl').toReal) /
        (∑ xl : Xl, ∑ al : Al, (π xl).toReal * phiVal * (γl xl al).toReal) =
      ((marginalizedBeliefUpdate Ql π z γl) xl').toReal := by
  have hnum :
      (∑ xl : Xl, ∑ al : Al,
        (π xl).toReal * phiVal * (γl xl al).toReal * (Ql z xl al xl').toReal) =
        phiVal * ((marginalizedBeliefUpdate Ql π z γl) xl').toReal := by
    simp only [toReal_marginalizedBeliefUpdate_apply, Finset.mul_sum]
    congr 1; ext xl; congr 1; ext al; ring
  have hden : (∑ xl : Xl, ∑ al : Al, (π xl).toReal * phiVal * (γl xl al).toReal) = phiVal := by
    have hsum1 : (∑ xl : Xl, ∑ al : Al, (π xl).toReal * (γl xl al).toReal) = 1 := by
      simp_rw [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one, PMF.sum_toReal_eq_one]
    calc
      (∑ xl : Xl, ∑ al : Al, (π xl).toReal * phiVal * (γl xl al).toReal) =
          phiVal * (∑ xl : Xl, ∑ al : Al, (π xl).toReal * (γl xl al).toReal) := by
        simp only [Finset.mul_sum]; congr 1; ext xl; congr 1; ext al; ring
      _ = phiVal := by rw [hsum1, mul_one]
  rw [hnum, hden, mul_div_cancel_left₀ _ hphi]

/-- Existence of a strategy-independent Bayes belief update map $F$ computing the posterior of the
leader's next private state from $(\pi_t, z_t, \gamma_t^l, a_t^l)$ alone. -/
theorem exists_beliefUpdate_independent_of_theta (Ql : LeaderKernel Xl Xf Al) :
    ∃ F : LeaderBelief Xl → MeanFieldState Xf → LeaderPrescription Xl Al → Al → LeaderBelief Xl,
      ∀ (π : LeaderBelief Xl) (z : MeanFieldState Xf) (γl : LeaderPrescription Xl Al)
        (al : Al) (phiVal : ℝ),
        phiVal ≠ 0 → 0 < leaderActionProb π γl al →
        ∀ xl' : Xl,
          ((F π z γl al) xl').toReal =
            (∑ xl : Xl, (π xl).toReal * phiVal * (γl xl al).toReal * (Ql z xl al xl').toReal) /
              (∑ xl : Xl, (π xl).toReal * phiVal * (γl xl al).toReal) :=
  ⟨beliefUpdate Ql, fun π z γl al phiVal hphi hpos xl' ↦
    (beliefUpdate_cancel_phi Ql π z γl al phiVal hphi hpos xl').symm⟩

end BeliefUpdate

/-! ### 3. Conditional Independence of Leader and Follower State Histories -/

/-- Prefix restriction $x_{1:n+1}$ of a full state trajectory $x_{1:t+1}$ to the first `n + 1`
stages (`n : Fin (t + 1)`). -/
@[expose, nolint defsWithUnderscore]
def historyPrefix {X : Type*} {t : ℕ} (xHist : Fin (t + 1) → X) (n : Fin (t + 1)) :
    Fin (n.val + 1) → X :=
  fun k ↦ xHist ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.add_le_add_right (Fin.is_le n) 1)⟩

@[simp]
theorem historyPrefix_apply {X : Type*} {t : ℕ} (xHist : Fin (t + 1) → X) (n : Fin (t + 1))
    (k : Fin (n.val + 1)) :
    historyPrefix xHist n k =
      xHist ⟨k.val, Nat.lt_of_lt_of_le k.isLt (Nat.add_le_add_right (Fin.is_le n) 1)⟩ :=
  rfl

/-- Leader state-history weight $Nr^l(x_{1:t+1}^l)$ in the numerator of the conditional
state-history distribution. -/
@[expose, nolint defsWithUnderscore]
noncomputable def leaderHistoryWeight {Xl Xf Al : Type*} {t : ℕ}
    (Q1l : PMF Xl) (Ql : Fin t → LeaderKernel Xl Xf Al)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (xlHist : Fin (t + 1) → Xl) : ℝ :=
  (Q1l (xlHist 0)).toReal * (σl 0 (historyPrefix xlHist 0) (alHist 0)).toReal *
    ∏ n : Fin t,
      (Ql n (zHist n.castSucc) (xlHist n.castSucc) (alHist n.castSucc) (xlHist n.succ)).toReal *
        phiSeq n * (σl n.succ (historyPrefix xlHist n.succ) (alHist n.succ)).toReal

theorem leaderHistoryWeight_def {Xl Xf Al : Type*} {t : ℕ}
    (Q1l : PMF Xl) (Ql : Fin t → LeaderKernel Xl Xf Al)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (xlHist : Fin (t + 1) → Xl) :
    leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlHist =
      (Q1l (xlHist 0)).toReal * (σl 0 (historyPrefix xlHist 0) (alHist 0)).toReal *
        ∏ n : Fin t,
          (Ql n (zHist n.castSucc) (xlHist n.castSucc) (alHist n.castSucc)
              (xlHist n.succ)).toReal *
            phiSeq n * (σl n.succ (historyPrefix xlHist n.succ) (alHist n.succ)).toReal :=
  rfl

/-- Follower state-history weight $Nr^f(x_{1:t+1}^f)$ in the numerator of the conditional
state-history distribution. -/
@[expose, nolint defsWithUnderscore]
noncomputable def followerHistoryWeight {Xf Al Af : Type*} {t : ℕ}
    (Q1f : PMF Xf) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xfHist : Fin (t + 1) → Xf) : ℝ :=
  (Q1f (xfHist 0)).toReal * (σf 0 (historyPrefix xfHist 0) (afHist 0)).toReal *
    ∏ n : Fin t,
      (Qf n (zHist n.castSucc) (xfHist n.castSucc) (alHist n.castSucc) (afHist n.castSucc)
          (xfHist n.succ)).toReal *
        phiSeq n * (σf n.succ (historyPrefix xfHist n.succ) (afHist n.succ)).toReal

theorem followerHistoryWeight_def {Xf Al Af : Type*} {t : ℕ}
    (Q1f : PMF Xf) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xfHist : Fin (t + 1) → Xf) :
    followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfHist =
      (Q1f (xfHist 0)).toReal * (σf 0 (historyPrefix xfHist 0) (afHist 0)).toReal *
        ∏ n : Fin t,
          (Qf n (zHist n.castSucc) (xfHist n.castSucc) (alHist n.castSucc) (afHist n.castSucc)
              (xfHist n.succ)).toReal *
            phiSeq n * (σf n.succ (historyPrefix xfHist n.succ) (afHist n.succ)).toReal :=
  rfl

section JointHistoryWeight

variable {Xl Xf Al Af : Type*} {t : ℕ}

/-- Unfactored joint stage-by-stage history weight $Nr(x_{1:t+1}^l, x_{1:t+1}^f)$ for the leader
and a follower. -/
@[expose, nolint defsWithUnderscore]
noncomputable def jointHistoryWeight
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xlHist : Fin (t + 1) → Xl) (xfHist : Fin (t + 1) → Xf) : ℝ :=
  ((Q1l (xlHist 0)).toReal * (σl 0 (historyPrefix xlHist 0) (alHist 0)).toReal *
    ((Q1f (xfHist 0)).toReal * (σf 0 (historyPrefix xfHist 0) (afHist 0)).toReal)) *
    ∏ n : Fin t,
      ((Ql n (zHist n.castSucc) (xlHist n.castSucc) (alHist n.castSucc) (xlHist n.succ)).toReal *
        phiSeq n * (σl n.succ (historyPrefix xlHist n.succ) (alHist n.succ)).toReal) *
      ((Qf n (zHist n.castSucc) (xfHist n.castSucc) (alHist n.castSucc) (afHist n.castSucc)
          (xfHist n.succ)).toReal *
        phiSeq n * (σf n.succ (historyPrefix xfHist n.succ) (afHist n.succ)).toReal)

theorem jointHistoryWeight_def
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xlHist : Fin (t + 1) → Xl) (xfHist : Fin (t + 1) → Xf) :
    jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlHist xfHist =
      ((Q1l (xlHist 0)).toReal * (σl 0 (historyPrefix xlHist 0) (alHist 0)).toReal *
        ((Q1f (xfHist 0)).toReal * (σf 0 (historyPrefix xfHist 0) (afHist 0)).toReal)) *
        ∏ n : Fin t,
          ((Ql n (zHist n.castSucc) (xlHist n.castSucc) (alHist n.castSucc)
              (xlHist n.succ)).toReal *
            phiSeq n * (σl n.succ (historyPrefix xlHist n.succ) (alHist n.succ)).toReal) *
          ((Qf n (zHist n.castSucc) (xfHist n.castSucc) (alHist n.castSucc) (afHist n.castSucc)
              (xfHist n.succ)).toReal *
            phiSeq n * (σf n.succ (historyPrefix xfHist n.succ) (afHist n.succ)).toReal) :=
  rfl

/-- Numerator factorization $Nr(x_{1:t+1}^l, x_{1:t+1}^f) = Nr^l(x_{1:t+1}^l) Nr^f(x_{1:t+1}^f)$
of the joint state-history weight. -/
theorem jointHistoryWeight_eq_mul
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xlHist : Fin (t + 1) → Xl) (xfHist : Fin (t + 1) → Xf) :
    jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlHist xfHist =
      leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlHist *
        followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfHist := by
  unfold jointHistoryWeight leaderHistoryWeight followerHistoryWeight
  rw [Finset.prod_mul_distrib]
  ring

end JointHistoryWeight

section ConditionalHistoryIndependence

variable {Xl Xf Al Af : Type*} [Fintype Xl] [Fintype Xf] {t : ℕ}

/-- Denominator factorization
$\sum_{x_{1:t+1}^l, x_{1:t+1}^f} Nr(x_{1:t+1}^l, x_{1:t+1}^f) =
\left(\sum_{x_{1:t+1}^l} Nr^l(x_{1:t+1}^l)\right)
\left(\sum_{x_{1:t+1}^f} Nr^f(x_{1:t+1}^f)\right)$. -/
theorem sum_jointHistoryWeight_eq_mul
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af) :
    (∑ xlHist : Fin (t + 1) → Xl, ∑ xfHist : Fin (t + 1) → Xf,
      jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlHist xfHist) =
      (∑ xlHist : Fin (t + 1) → Xl,
        leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlHist) *
      (∑ xfHist : Fin (t + 1) → Xf,
        followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfHist) := by
  simp_rw [jointHistoryWeight_eq_mul]
  rw [Finset.sum_mul_sum]

private theorem condHistoryProb_eq_mul
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) (phiSeq : Fin t → ℝ)
    (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xlHist : Fin (t + 1) → Xl) (xfHist : Fin (t + 1) → Xf) :
    jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlHist xfHist /
        (∑ xlBar : Fin (t + 1) → Xl, ∑ xfBar : Fin (t + 1) → Xf,
          jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlBar xfBar) =
      (leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlHist /
        ∑ xlBar : Fin (t + 1) → Xl,
          leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlBar) *
      (followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfHist /
        ∑ xfBar : Fin (t + 1) → Xf,
          followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfBar) := by
  rw [jointHistoryWeight_eq_mul, sum_jointHistoryWeight_eq_mul, mul_div_mul_comm]

omit [Fintype Xl] [Fintype Xf] in
theorem leaderHistoryWeight_nonneg
    (Q1l : PMF Xl) (Ql : Fin t → LeaderKernel Xl Xf Al)
    (zHist : Fin (t + 1) → MeanFieldState Xf) {phiSeq : Fin t → ℝ}
    (hphi : ∀ n, 0 ≤ phiSeq n) (alHist : Fin (t + 1) → Al)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (xlHist : Fin (t + 1) → Xl) :
    0 ≤ leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlHist :=
  mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Finset.prod_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hphi n)) ENNReal.toReal_nonneg)

omit [Fintype Xf] in
theorem followerHistoryWeight_nonneg
    (Q1f : PMF Xf) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) {phiSeq : Fin t → ℝ}
    (hphi : ∀ n, 0 ≤ phiSeq n) (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (xfHist : Fin (t + 1) → Xf) :
    0 ≤ followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfHist :=
  mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    (Finset.prod_nonneg fun n _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hphi n)) ENNReal.toReal_nonneg)

/-- Normalized conditional posterior `PMF` of the leader's state history $x_{1:t+1}^l$ given a
positive-probability common trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def condLeaderHistoryDist
    (Q1l : PMF Xl) (Ql : Fin t → LeaderKernel Xl Xf Al)
    (zHist : Fin (t + 1) → MeanFieldState Xf) {phiSeq : Fin t → ℝ}
    (hphi : ∀ n, 0 ≤ phiSeq n) (alHist : Fin (t + 1) → Al)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (hL : 0 < ∑ xlBar : Fin (t + 1) → Xl,
      leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlBar) :
    PMF (Fin (t + 1) → Xl) :=
  mkPMF
    (fun xlHist ↦ leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlHist /
      ∑ xlBar : Fin (t + 1) → Xl, leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlBar)
    (fun xlHist ↦ div_nonneg
      (leaderHistoryWeight_nonneg Q1l Ql zHist hphi alHist σl xlHist) hL.le)
    (by rw [← Finset.sum_div, div_self hL.ne'])

/-- Normalized conditional posterior `PMF` of a follower's state history $x_{1:t+1}^f$ given a
positive-probability common trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def condFollowerHistoryDist
    (Q1f : PMF Xf) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) {phiSeq : Fin t → ℝ}
    (hphi : ∀ n, 0 ≤ phiSeq n) (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (hF : 0 < ∑ xfBar : Fin (t + 1) → Xf,
      followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfBar) :
    PMF (Fin (t + 1) → Xf) :=
  mkPMF
    (fun xfHist ↦ followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfHist /
      ∑ xfBar : Fin (t + 1) → Xf,
        followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfBar)
    (fun xfHist ↦ div_nonneg
      (followerHistoryWeight_nonneg Q1f Qf zHist hphi alHist afHist σf xfHist) hF.le)
    (by rw [← Finset.sum_div, div_self hF.ne'])

/-- Normalized conditional joint posterior `PMF` of $(x_{1:t+1}^l, x_{1:t+1}^f)$ given a
positive-probability common trajectory. -/
@[nolint defsWithUnderscore]
noncomputable def condJointHistoryDist
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) {phiSeq : Fin t → ℝ}
    (hphi : ∀ n, 0 ≤ phiSeq n) (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (hL : 0 < ∑ xlBar : Fin (t + 1) → Xl,
      leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlBar)
    (hF : 0 < ∑ xfBar : Fin (t + 1) → Xf,
      followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfBar) :
    PMF ((Fin (t + 1) → Xl) × (Fin (t + 1) → Xf)) :=
  mkPMF
    (fun p ↦ jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf p.1 p.2 /
      (∑ xlBar : Fin (t + 1) → Xl, ∑ xfBar : Fin (t + 1) → Xf,
        jointHistoryWeight Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlBar xfBar))
    (fun p ↦ by
      rw [jointHistoryWeight_eq_mul, sum_jointHistoryWeight_eq_mul]
      exact div_nonneg (mul_nonneg
        (leaderHistoryWeight_nonneg Q1l Ql zHist hphi alHist σl p.1)
        (followerHistoryWeight_nonneg Q1f Qf zHist hphi alHist afHist σf p.2))
        (mul_pos hL hF).le)
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.sum_div]
      rw [sum_jointHistoryWeight_eq_mul, div_self (mul_pos hL hF).ne'])

/-- Conditional independence of leader and follower state histories on `PMF` under positive
marginal denominators: the conditional joint posterior `condJointHistoryDist` factors as the
product of `condLeaderHistoryDist` and `condFollowerHistoryDist`. -/
theorem toReal_condJointHistoryDist_eq_mul
    (Q1l : PMF Xl) (Q1f : PMF Xf)
    (Ql : Fin t → LeaderKernel Xl Xf Al) (Qf : Fin t → FollowerKernel Xf Al Af)
    (zHist : Fin (t + 1) → MeanFieldState Xf) {phiSeq : Fin t → ℝ}
    (hphi : ∀ n, 0 ≤ phiSeq n) (alHist : Fin (t + 1) → Al) (afHist : Fin (t + 1) → Af)
    (σl : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xl) → PMF Al)
    (σf : (n : Fin (t + 1)) → (Fin (n.val + 1) → Xf) → PMF Af)
    (hL : 0 < ∑ xlBar : Fin (t + 1) → Xl,
      leaderHistoryWeight Q1l Ql zHist phiSeq alHist σl xlBar)
    (hF : 0 < ∑ xfBar : Fin (t + 1) → Xf,
      followerHistoryWeight Q1f Qf zHist phiSeq alHist afHist σf xfBar)
    (xlHist : Fin (t + 1) → Xl) (xfHist : Fin (t + 1) → Xf) :
    ((condJointHistoryDist Q1l Q1f Ql Qf zHist hphi alHist afHist σl σf hL hF)
        (xlHist, xfHist)).toReal =
      ((condLeaderHistoryDist Q1l Ql zHist hphi alHist σl hL) xlHist).toReal *
      ((condFollowerHistoryDist Q1f Qf zHist hphi alHist afHist σf hF) xfHist).toReal := by
  simp only [condJointHistoryDist, condLeaderHistoryDist, condFollowerHistoryDist,
    toReal_mkPMF_apply]
  exact condHistoryProb_eq_mul Q1l Q1f Ql Qf zHist phiSeq alHist afHist σl σf xlHist xfHist

end ConditionalHistoryIndependence

end Papers.arxiv_2201_05959

end
