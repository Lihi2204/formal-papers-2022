module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linrui Zhang, Li Shen, Long Yang, Shixiang
   Chen, Bo Yuan, Xueqian Wang, Dacheng Tao, "Penalized Proximal Policy Optimization for Safe
   Reinforcement Learning", arXiv:2205.11814 (v1), https://arxiv.org/abs/2205.11814. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.MarkovDecisionProcess.PerformanceDifference

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Penalized Proximal Policy Optimization (P3O): Core Definitions

Foundational definitions for Constrained Markov Decision Processes (CMDPs), surrogate policy
optimization objectives, exact penalty reformulations, clipped P3O objectives, geometric penalty
schedules, and Decentralized Partially Observed Constrained MDPs (DEC-POCMDPs) from
`arXiv:2205.11814v1`.

## Main declarations

- `Papers.arxiv_2205_11814.CMDP`: finite-state, finite-action discounted CMDP
  $(S, A, R, C, P, \mu, d, \gamma)$ with $m$ transition-dependent cost functions.
- `Papers.arxiv_2205_11814.CMDP.expectedStepReward`, `Papers.arxiv_2205_11814.CMDP.valueFn`,
  `Papers.arxiv_2205_11814.CMDP.actionValueFn`, `Papers.arxiv_2205_11814.CMDP.advantageFn`,
  `Papers.arxiv_2205_11814.CMDP.expectedReturn`, `Papers.arxiv_2205_11814.CMDP.futureStateDist`,
  `Papers.arxiv_2205_11814.CMDP.IsFeasiblePolicy`,
  `Papers.arxiv_2205_11814.CMDP.IsOptimalSafePolicy`: CMDP value, advantage, occupancy, and
  safe optimality predicates.
- `Papers.arxiv_2205_11814.CMDP.surrogateAdvantageObj`,
  `Papers.arxiv_2205_11814.CMDP.surrogateCostConstraint`,
  `Papers.arxiv_2205_11814.CMDP.IsSurrogateFeasible`,
  `Papers.arxiv_2205_11814.CMDP.IsSurrogateOptimal`: surrogate policy iteration problem.
- `Papers.arxiv_2205_11814.importanceRatio`,
  `Papers.arxiv_2205_11814.CMDP.stateDistParamRewardLoss`,
  `Papers.arxiv_2205_11814.CMDP.stateDistParamCostConstraint`,
  `Papers.arxiv_2205_11814.CMDP.stateDistPenalizedObj`,
  `Papers.arxiv_2205_11814.CMDP.paramRewardLoss`,
  `Papers.arxiv_2205_11814.CMDP.paramCostConstraint`,
  `Papers.arxiv_2205_11814.CMDP.penalizedParamObj`,
  `Papers.arxiv_2205_11814.CMDP.samplePenalizedObj`: importance-sampled and $\ell_1$-penalized
  objectives.
- `Papers.arxiv_2205_11814.clipRatio`, `Papers.arxiv_2205_11814.CMDP.clippedRewardLoss`,
  `Papers.arxiv_2205_11814.CMDP.clippedCostLoss`, `Papers.arxiv_2205_11814.CMDP.p3oLoss`:
  clipped PPO-style P3O surrogate objective.
- `Papers.arxiv_2205_11814.penaltyStep`, `Papers.arxiv_2205_11814.penaltySchedule`:
  geometric penalty factor schedule.
- `Papers.arxiv_2205_11814.DecPOCMDP`, `Papers.arxiv_2205_11814.DecPOCMDP.toCMDP`:
  decentralized partially observed CMDP 7-tuple and its induced joint CMDP.

## Source correspondence

Corresponds to `arXiv:2205.11814v1`:
- Section 3 (`content/3_preliminaries.tex:1-8`): `CMDP`, `CMDP.valueFn`, `CMDP.actionValueFn`,
  `CMDP.advantageFn`, `CMDP.expectedReturn`, `CMDP.IsFeasiblePolicy`, `CMDP.IsOptimalSafePolicy`.
- Section 4 (`content/4_methdology.tex:3-156`, Equations `\eqref{cppo1}`–`\eqref{L_C_CLIP}` and
  Algorithms `\ref{algo:cppo}`–`\ref{algo:exact}`): `CMDP.futureStateDist`,
  `CMDP.surrogateAdvantageObj`, `CMDP.surrogateCostConstraint`, `CMDP.IsSurrogateFeasible`,
  `CMDP.IsSurrogateOptimal`, `importanceRatio`, `CMDP.paramRewardLoss`,
  `CMDP.paramCostConstraint`, `CMDP.penalizedParamObj`, `CMDP.samplePenalizedObj`, `clipRatio`,
  `CMDP.clippedRewardLoss`, `CMDP.clippedCostLoss`, `CMDP.p3oLoss`, `penaltyStep`,
  `penaltySchedule`.
- Appendix Section 4 (`content/7_appendix.tex:229-320`,
  Algorithms `\ref{MAP30-alg1}`–`\ref{MAP30-alg2}`): `DecPOCMDP`, `DecPOCMDP.toCMDP`.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2205_11814

/-! ### Constrained Markov Decision Processes -/

/-- A discounted Constrained Markov Decision Process (CMDP) $(S, A, R, C, P, \mu, d, \gamma)$
with transition-dependent reward $R : S \times A \times S \to \mathbb{R}$, $m$ cost functions
$C_i : S \times A \times S \to \mathbb{R}$, cost limits $d_i$, initial distribution $\mu$, and
discount factor $\gamma \in [0, 1)$. -/
@[ext]
structure CMDP (S A : Type*) (m : ℕ) where
  /-- Transition probability kernel $P(s' \mid s, a)$. -/
  P : S → A → PMF S
  /-- Transition-dependent reward function $R(s, a, s')$. -/
  R : S → A → S → ℝ
  /-- Transition-dependent cost functions $C_i(s, a, s')$ for $i \in \{0, \dots, m - 1\}$. -/
  C : Fin m → S → A → S → ℝ
  /-- Initial state probability distribution $\mu$. -/
  μ : PMF S
  /-- Cost upper limits $d_i$ for $i \in \{0, \dots, m - 1\}$. -/
  d : Fin m → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity $0 \le \gamma$. -/
  hγ₀ : 0 ≤ γ
  /-- Strict upper bound $\gamma < 1$. -/
  hγ₁ : γ < 1

namespace CMDP

section CoreOperators
variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : CMDP S A m)

/-- Expected one-step value $\sum_{s' \in S} P(s' \mid s, a)\,f(s, a, s')$ of a
transition-dependent function $f : S \times A \times S \to \mathbb{R}$. -/
def expectedStepReward (f : S → A → S → ℝ) (s : S) (a : A) : ℝ :=
  ∑ s' : S, (M.P s a s').toReal * f s a s'

omit [Fintype A] in
/-- Definitional unfolding of `CMDP.expectedStepReward`. -/
lemma expectedStepReward_def (f : S → A → S → ℝ) :
    M.expectedStepReward f = fun s a ↦ ∑ s' : S, (M.P s a s').toReal * f s a s' := (rfl)

omit [Fintype A] in
/-- Pointwise evaluation formula for `CMDP.expectedStepReward`. -/
@[simp, grind =] lemma expectedStepReward_apply (f : S → A → S → ℝ) (s : S) (a : A) :
    M.expectedStepReward f s a = ∑ s' : S, (M.P s a s').toReal * f s a s' := (rfl)

/-- State value function $V_f^\pi : S \to \mathbb{R}$ of a randomized stationary policy
$\pi : S \to \mathrm{PMF}(A)$. -/
def valueFn (f : S → A → S → ℝ) (π : S → PMF A) : S → ℝ :=
  ProbabilityTheory.randPolicyValue M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π

/-- Definitional unfolding of `CMDP.valueFn`. -/
lemma valueFn_def (f : S → A → S → ℝ) (π : S → PMF A) :
    M.valueFn f π =
      ProbabilityTheory.randPolicyValue M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π := (rfl)

/-- State-action value function $Q_f^\pi : S \times A \to \mathbb{R}$ of a randomized stationary
policy $\pi : S \to \mathrm{PMF}(A)$. -/
def actionValueFn (f : S → A → S → ℝ) (π : S → PMF A) : S × A → ℝ :=
  ProbabilityTheory.randPolicyQValue M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π

/-- Definitional unfolding of `CMDP.actionValueFn`. -/
lemma actionValueFn_def (f : S → A → S → ℝ) (π : S → PMF A) :
    M.actionValueFn f π =
      ProbabilityTheory.randPolicyQValue M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π := (rfl)

/-- Advantage function $A_f^\pi(s, a) = Q_f^\pi(s, a) - V_f^\pi(s)$. -/
def advantageFn (f : S → A → S → ℝ) (π : S → PMF A) (s : S) (a : A) : ℝ :=
  ProbabilityTheory.randPolicyAdvantage M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π s a

/-- Definitional unfolding of `CMDP.advantageFn`. -/
lemma advantageFn_def (f : S → A → S → ℝ) (π : S → PMF A) :
    M.advantageFn f π =
      ProbabilityTheory.randPolicyAdvantage M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π := (rfl)

/-- Pointwise evaluation formula for `CMDP.advantageFn`. -/
@[simp, grind =] lemma advantageFn_apply (f : S → A → S → ℝ) (π : S → PMF A) (s : S) (a : A) :
    M.advantageFn f π s a =
      ProbabilityTheory.randPolicyAdvantage M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ π s a :=
  (rfl)

/-- Expected discounted return $J_f(\pi) = \sum_{s \in S} \mu(s)\,V_f^\pi(s)$ under initial
distribution $\mu$. -/
def expectedReturn (f : S → A → S → ℝ) (π : S → PMF A) : ℝ :=
  ∑ s : S, (M.μ s).toReal * M.valueFn f π s

/-- Definitional unfolding of `CMDP.expectedReturn`. -/
lemma expectedReturn_def (f : S → A → S → ℝ) (π : S → PMF A) :
    M.expectedReturn f π = ∑ s : S, (M.μ s).toReal * M.valueFn f π s := (rfl)

/-- Normalized discounted future state distribution
$d^\pi(s) = (1 - \gamma)\sum_{t=0}^\infty \gamma^t P(s_t = s \mid \pi)$. -/
def futureStateDist (π : S → PMF A) (s : S) : ℝ :=
  ProbabilityTheory.discountedStateDist M.P M.hγ₀ M.hγ₁ (fun s' ↦ (M.μ s').toReal) π s

/-- Definitional unfolding of `CMDP.futureStateDist`. -/
lemma futureStateDist_def (π : S → PMF A) :
    M.futureStateDist π =
      ProbabilityTheory.discountedStateDist M.P M.hγ₀ M.hγ₁ (fun s' ↦ (M.μ s').toReal) π :=
  (rfl)

/-- Pointwise evaluation formula for `CMDP.futureStateDist`. -/
@[simp, grind =] lemma futureStateDist_apply (π : S → PMF A) (s : S) :
    M.futureStateDist π s =
      ProbabilityTheory.discountedStateDist M.P M.hγ₀ M.hγ₁ (fun s' ↦ (M.μ s').toReal) π s :=
  (rfl)

/-- Feasible stationary policy predicate $\pi \in \Pi_C \iff \forall i,\ J_{C_i}(\pi) \le d_i$. -/
def IsFeasiblePolicy (π : S → PMF A) : Prop :=
  ∀ i : Fin m, M.expectedReturn (M.C i) π ≤ M.d i

/-- Definitional unfolding of `CMDP.IsFeasiblePolicy`. -/
lemma isFeasiblePolicy_def (π : S → PMF A) :
    M.IsFeasiblePolicy π = (∀ i : Fin m, M.expectedReturn (M.C i) π ≤ M.d i) := (rfl)

/-- Characterization of `CMDP.IsFeasiblePolicy`. -/
@[simp, grind =] lemma isFeasiblePolicy_iff (π : S → PMF A) :
    M.IsFeasiblePolicy π ↔ ∀ i : Fin m, M.expectedReturn (M.C i) π ≤ M.d i := Iff.rfl

/-- Safe optimal stationary policy predicate $\pi^* \in \arg\max_{\pi \in \Pi_C} J_R(\pi)$. -/
def IsOptimalSafePolicy (πStar : S → PMF A) : Prop :=
  M.IsFeasiblePolicy πStar ∧
    ∀ π : S → PMF A, M.IsFeasiblePolicy π → M.expectedReturn M.R π ≤ M.expectedReturn M.R πStar

/-- Definitional unfolding of `CMDP.IsOptimalSafePolicy`. -/
lemma isOptimalSafePolicy_def (πStar : S → PMF A) :
    M.IsOptimalSafePolicy πStar =
      (M.IsFeasiblePolicy πStar ∧
        ∀ π : S → PMF A, M.IsFeasiblePolicy π →
          M.expectedReturn M.R π ≤ M.expectedReturn M.R πStar) := (rfl)

/-- Characterization of `CMDP.IsOptimalSafePolicy`. -/
@[simp, grind =] lemma isOptimalSafePolicy_iff (πStar : S → PMF A) :
    M.IsOptimalSafePolicy πStar ↔
      M.IsFeasiblePolicy πStar ∧
        ∀ π : S → PMF A, M.IsFeasiblePolicy π →
          M.expectedReturn M.R π ≤ M.expectedReturn M.R πStar := Iff.rfl

/-! ### Surrogate Policy Iteration Objectives -/

/-- Surrogate advantage objective $\mathbb{E}_{s \sim d^\pi, a \sim \pi}[A_R^{\pi_k}(s, a)]$
in problem `\eqref{cppo1}`. -/
def surrogateAdvantageObj (πk π : S → PMF A) : ℝ :=
  ∑ s : S, M.futureStateDist π s * ∑ a : A, (π s a).toReal * M.advantageFn M.R πk s a

/-- Definitional unfolding of `CMDP.surrogateAdvantageObj`. -/
lemma surrogateAdvantageObj_def (πk π : S → PMF A) :
    M.surrogateAdvantageObj πk π =
      ∑ s : S, M.futureStateDist π s * ∑ a : A, (π s a).toReal * M.advantageFn M.R πk s a :=
  (rfl)

/-- Surrogate cost constraint expression
$J_{C_i}(\pi_k) + (1 - \gamma)^{-1}\mathbb{E}_{s \sim d^\pi, a \sim \pi}[A_{C_i}^{\pi_k}(s, a)]$
in problem `\eqref{cppo1}`. -/
def surrogateCostConstraint (πk π : S → PMF A) (i : Fin m) : ℝ :=
  M.expectedReturn (M.C i) πk +
    (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
      ∑ a : A, (π s a).toReal * M.advantageFn (M.C i) πk s a

/-- Definitional unfolding of `CMDP.surrogateCostConstraint`. -/
lemma surrogateCostConstraint_def (πk π : S → PMF A) (i : Fin m) :
    M.surrogateCostConstraint πk π i =
      M.expectedReturn (M.C i) πk +
        (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π s *
          ∑ a : A, (π s a).toReal * M.advantageFn (M.C i) πk s a := (rfl)

/-- Feasibility in the surrogate problem `\eqref{cppo1}`. -/
def IsSurrogateFeasible (πk π : S → PMF A) : Prop :=
  ∀ i : Fin m, M.surrogateCostConstraint πk π i ≤ M.d i

/-- Definitional unfolding of `CMDP.IsSurrogateFeasible`. -/
lemma isSurrogateFeasible_def (πk π : S → PMF A) :
    M.IsSurrogateFeasible πk π =
      (∀ i : Fin m, M.surrogateCostConstraint πk π i ≤ M.d i) := (rfl)

/-- Characterization of `CMDP.IsSurrogateFeasible`. -/
@[simp, grind =] lemma isSurrogateFeasible_iff (πk π : S → PMF A) :
    M.IsSurrogateFeasible πk π ↔ ∀ i : Fin m, M.surrogateCostConstraint πk π i ≤ M.d i :=
  Iff.rfl

/-- Global optimality in the surrogate problem `\eqref{cppo1}` relative to $\pi_k$. -/
def IsSurrogateOptimal (πk πNext : S → PMF A) : Prop :=
  M.IsSurrogateFeasible πk πNext ∧
    ∀ π : S → PMF A, M.IsSurrogateFeasible πk π →
      M.surrogateAdvantageObj πk π ≤ M.surrogateAdvantageObj πk πNext

/-- Definitional unfolding of `CMDP.IsSurrogateOptimal`. -/
lemma isSurrogateOptimal_def (πk πNext : S → PMF A) :
    M.IsSurrogateOptimal πk πNext =
      (M.IsSurrogateFeasible πk πNext ∧
        ∀ π : S → PMF A, M.IsSurrogateFeasible πk π →
          M.surrogateAdvantageObj πk π ≤ M.surrogateAdvantageObj πk πNext) := (rfl)

/-- Characterization of `CMDP.IsSurrogateOptimal`. -/
@[simp, grind =] lemma isSurrogateOptimal_iff (πk πNext : S → PMF A) :
    M.IsSurrogateOptimal πk πNext ↔
      M.IsSurrogateFeasible πk πNext ∧
        ∀ π : S → PMF A, M.IsSurrogateFeasible πk π →
          M.surrogateAdvantageObj πk π ≤ M.surrogateAdvantageObj πk πNext := Iff.rfl

end CoreOperators

/-! ### Importance Sampling Ratio, Penalized Objectives, and Clipped P3O Loss -/

/-- Importance sampling ratio $r(s, a) = \pi(a \mid s) / \pi_k(a \mid s)$ between a candidate
policy $\pi$ and reference policy $\pi_k$. -/
def importanceRatio {S A : Type*} (π πk : S → PMF A) (s : S) (a : A) : ℝ :=
  (π s a).toReal / (πk s a).toReal

/-- Definitional unfolding of `importanceRatio`. -/
lemma importanceRatio_def {S A : Type*} (π πk : S → PMF A) :
    importanceRatio π πk = fun s a ↦ (π s a).toReal / (πk s a).toReal := (rfl)

/-- Pointwise evaluation formula for `importanceRatio`. -/
@[simp, grind =] lemma importanceRatio_apply {S A : Type*} (π πk : S → PMF A) (s : S) (a : A) :
    importanceRatio π πk s a = (π s a).toReal / (πk s a).toReal := (rfl)

/-- Clipping operator $\mathrm{clip}(r, 1 - \epsilon, 1 + \epsilon)
= \max(1 - \epsilon, \min(1 + \epsilon, r))$ for $\epsilon \ge 0$. -/
def clipRatio (r ε : ℝ) : ℝ :=
  max (1 - ε) (min (1 + ε) r)

/-- Definitional unfolding of `clipRatio`. -/
lemma clipRatio_def (r ε : ℝ) : clipRatio r ε = max (1 - ε) (min (1 + ε) r) := (rfl)

/-- Pointwise evaluation formula for `clipRatio`. -/
@[simp, grind =] lemma clipRatio_apply (r ε : ℝ) :
    clipRatio r ε = max (1 - ε) (min (1 + ε) r) := (rfl)

section SurrogateLosses
variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : CMDP S A m)

/-- Importance-sampled reward loss $\mathcal{L}_R^{\pi_{\mathrm{state}}}(\pi)
= \mathbb{E}_{s \sim d^{\pi_{\mathrm{state}}}, a \sim \pi_k}[-r(s, a)\,A_R^{\pi_k}(s, a)]$. -/
def stateDistParamRewardLoss (πState πk π : S → PMF A) : ℝ :=
  ∑ s : S, M.futureStateDist πState s *
    ∑ a : A, (πk s a).toReal * (-importanceRatio π πk s a * M.advantageFn M.R πk s a)

/-- Definitional unfolding of `CMDP.stateDistParamRewardLoss`. -/
lemma stateDistParamRewardLoss_def (πState πk π : S → PMF A) :
    M.stateDistParamRewardLoss πState πk π =
      ∑ s : S, M.futureStateDist πState s *
        ∑ a : A, (πk s a).toReal * (-importanceRatio π πk s a * M.advantageFn M.R πk s a) :=
  (rfl)

/-- Importance-sampled cost constraint function $\mathcal{L}_{C_i}^{\pi_{\mathrm{state}}}(\pi)
= \mathbb{E}_{s \sim d^{\pi_{\mathrm{state}}}, a \sim \pi_k}[r(s, a)\,A_{C_i}^{\pi_k}(s, a)]
  + (1 - \gamma)(J_{C_i}(\pi_k) - d_i)$. -/
def stateDistParamCostConstraint (πState πk π : S → PMF A) (i : Fin m) : ℝ :=
  (∑ s : S, M.futureStateDist πState s *
    ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)) +
    (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i)

/-- Definitional unfolding of `CMDP.stateDistParamCostConstraint`. -/
lemma stateDistParamCostConstraint_def (πState πk π : S → PMF A) (i : Fin m) :
    M.stateDistParamCostConstraint πState πk π i =
      (∑ s : S, M.futureStateDist πState s *
        ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)) +
        (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i) := (rfl)

/-- Exact-penalty surrogate objective $\mathcal{L}^{\pi_{\mathrm{state}}}(\pi)
= \mathcal{L}_R^{\pi_{\mathrm{state}}}(\pi)
  + \kappa \sum_{i=1}^m \max\{0, \mathcal{L}_{C_i}^{\pi_{\mathrm{state}}}(\pi)\}$. -/
def stateDistPenalizedObj (κ : ℝ) (πState πk π : S → PMF A) : ℝ :=
  M.stateDistParamRewardLoss πState πk π +
    κ * ∑ i : Fin m, max 0 (M.stateDistParamCostConstraint πState πk π i)

/-- Definitional unfolding of `CMDP.stateDistPenalizedObj`. -/
lemma stateDistPenalizedObj_def (κ : ℝ) (πState πk π : S → PMF A) :
    M.stateDistPenalizedObj κ πState πk π =
      M.stateDistParamRewardLoss πState πk π +
        κ * ∑ i : Fin m, max 0 (M.stateDistParamCostConstraint πState πk π i) := (rfl)

/-- Unbiased importance-sampled reward objective $\mathcal{L}_R(\pi)$ in problem `\eqref{cppo2}`. -/
def paramRewardLoss (πk π : S → PMF A) : ℝ :=
  M.stateDistParamRewardLoss π πk π

/-- Definitional unfolding of `CMDP.paramRewardLoss`. -/
lemma paramRewardLoss_def (πk π : S → PMF A) :
    M.paramRewardLoss πk π = M.stateDistParamRewardLoss π πk π := (rfl)

/-- Unbiased importance-sampled cost constraint $\mathcal{L}_{C_i}(\pi)$
in problem `\eqref{cppo2}`. -/
def paramCostConstraint (πk π : S → PMF A) (i : Fin m) : ℝ :=
  M.stateDistParamCostConstraint π πk π i

/-- Definitional unfolding of `CMDP.paramCostConstraint`. -/
lemma paramCostConstraint_def (πk π : S → PMF A) (i : Fin m) :
    M.paramCostConstraint πk π i = M.stateDistParamCostConstraint π πk π i := (rfl)

/-- Unbiased exact-penalty objective $\mathcal{L}(\pi)$ in problem `\eqref{cppo3}`. -/
def penalizedParamObj (κ : ℝ) (πk π : S → PMF A) : ℝ :=
  M.stateDistPenalizedObj κ π πk π

/-- Definitional unfolding of `CMDP.penalizedParamObj`. -/
lemma penalizedParamObj_def (κ : ℝ) (πk π : S → PMF A) :
    M.penalizedParamObj κ πk π = M.stateDistPenalizedObj κ π πk π := (rfl)

/-- Sample-trajectory penalized objective $\mathcal{L}^{\pi_k}(\pi)$ in problem `\eqref{cppo4}`
(Problem `\eqref{N}`). -/
def samplePenalizedObj (κ : ℝ) (πk π : S → PMF A) : ℝ :=
  M.stateDistPenalizedObj κ πk πk π

/-- Definitional unfolding of `CMDP.samplePenalizedObj`. -/
lemma samplePenalizedObj_def (κ : ℝ) (πk π : S → PMF A) :
    M.samplePenalizedObj κ πk π = M.stateDistPenalizedObj κ πk πk π := (rfl)

/-- Clipped reward surrogate objective $\mathcal{L}_R^{\mathrm{CLIP}}(\pi)$
in `\eqref{L_R_CLIP}`. -/
def clippedRewardLoss (ε : ℝ) (πk π : S → PMF A) : ℝ :=
  ∑ s : S, M.futureStateDist πk s *
    ∑ a : A, (πk s a).toReal *
      (-min (importanceRatio π πk s a * M.advantageFn M.R πk s a)
        (clipRatio (importanceRatio π πk s a) ε * M.advantageFn M.R πk s a))

/-- Definitional unfolding of `CMDP.clippedRewardLoss`. -/
lemma clippedRewardLoss_def (ε : ℝ) (πk π : S → PMF A) :
    M.clippedRewardLoss ε πk π =
      ∑ s : S, M.futureStateDist πk s *
        ∑ a : A, (πk s a).toReal *
          (-min (importanceRatio π πk s a * M.advantageFn M.R πk s a)
            (clipRatio (importanceRatio π πk s a) ε * M.advantageFn M.R πk s a)) := (rfl)

/-- Clipped cost surrogate objective $\mathcal{L}_{C_i}^{\mathrm{CLIP}}(\pi)$
in `\eqref{L_C_CLIP}`. -/
def clippedCostLoss (ε : ℝ) (πk π : S → PMF A) (i : Fin m) : ℝ :=
  (∑ s : S, M.futureStateDist πk s *
    ∑ a : A, (πk s a).toReal *
      max (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)
        (clipRatio (importanceRatio π πk s a) ε * M.advantageFn (M.C i) πk s a)) +
    (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i)

/-- Definitional unfolding of `CMDP.clippedCostLoss`. -/
lemma clippedCostLoss_def (ε : ℝ) (πk π : S → PMF A) (i : Fin m) :
    M.clippedCostLoss ε πk π i =
      (∑ s : S, M.futureStateDist πk s *
        ∑ a : A, (πk s a).toReal *
          max (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a)
            (clipRatio (importanceRatio π πk s a) ε * M.advantageFn (M.C i) πk s a)) +
        (1 - M.γ) * (M.expectedReturn (M.C i) πk - M.d i) := (rfl)

/-- Penalized Proximal Policy Optimization (P3O) clipped objective
$\mathcal{L}^{\mathrm{P3O}}(\pi) = \mathcal{L}_R^{\mathrm{CLIP}}(\pi)
  + \kappa \sum_{i=1}^m \max\{0, \mathcal{L}_{C_i}^{\mathrm{CLIP}}(\pi)\}$ in `\eqref{cppo5}`. -/
def p3oLoss (κ ε : ℝ) (πk π : S → PMF A) : ℝ :=
  M.clippedRewardLoss ε πk π + κ * ∑ i : Fin m, max 0 (M.clippedCostLoss ε πk π i)

/-- Definitional unfolding of `CMDP.p3oLoss`. -/
lemma p3oLoss_def (κ ε : ℝ) (πk π : S → PMF A) :
    M.p3oLoss κ ε πk π =
      M.clippedRewardLoss ε πk π + κ * ∑ i : Fin m, max 0 (M.clippedCostLoss ε πk π i) := (rfl)

end SurrogateLosses

end CMDP

/-! ### Geometric Penalty Schedule (Algorithm 2) -/

/-- Single inner-loop penalty update $\kappa \mapsto \min\{\rho \kappa, \kappa_{\max}\}$ in
Algorithm `\ref{algo:exact}`. -/
def penaltyStep (ρ κMax κ : ℝ) : ℝ :=
  min (ρ * κ) κMax

/-- Definitional unfolding of `penaltyStep`. -/
lemma penaltyStep_def (ρ κMax κ : ℝ) : penaltyStep ρ κMax κ = min (ρ * κ) κMax := (rfl)

/-- Pointwise evaluation formula for `penaltyStep`. -/
@[simp, grind =] lemma penaltyStep_apply (ρ κMax κ : ℝ) :
    penaltyStep ρ κMax κ = min (ρ * κ) κMax := (rfl)

/-- Iterated geometric penalty factor schedule $\kappa_n$ starting from $\kappa_0$ in
Algorithm `\ref{algo:exact}`. -/
def penaltySchedule (κ₀ ρ κMax : ℝ) : ℕ → ℝ
  | 0 => κ₀
  | n + 1 => penaltyStep ρ κMax (penaltySchedule κ₀ ρ κMax n)

/-- Base value of `penaltySchedule` at step `0`. -/
@[simp, grind =] lemma penaltySchedule_zero (κ₀ ρ κMax : ℝ) :
    penaltySchedule κ₀ ρ κMax 0 = κ₀ := (rfl)

/-- Recursive step of `penaltySchedule` at step `n + 1`. -/
@[simp, grind =] lemma penaltySchedule_succ (κ₀ ρ κMax : ℝ) (n : ℕ) :
    penaltySchedule κ₀ ρ κMax (n + 1) =
      penaltyStep ρ κMax (penaltySchedule κ₀ ρ κMax n) := (rfl)

/-! ### Decentralized Partially Observed Constrained MDPs (DEC-POCMDP) -/

/-- A Decentralized Partially Observed Constrained Markov Decision Process (DEC-POCMDP)
$(S, \{A_i\}, T, \{\Omega_i\}, O, R, C, \mu, d, \gamma)$ for $N$ agents and $m$ global cost
constraints (Appendix Section 4, `content/7_appendix.tex:233-238`). -/
@[ext]
structure DecPOCMDP (S : Type*) (N : ℕ) (A : Fin N → Type*) (Ω : Fin N → Type*) (m : ℕ) where
  /-- Global state transition kernel $T(s' \mid s, \boldsymbol{a})$. -/
  T : S → (∀ i : Fin N, A i) → PMF S
  /-- Joint observation emission kernel $O(\boldsymbol{o} \mid s, \boldsymbol{a})$. -/
  O : S → (∀ i : Fin N, A i) → PMF (∀ i : Fin N, Ω i)
  /-- Global transition-dependent reward $R(s, \boldsymbol{a}, s')$. -/
  R : S → (∀ i : Fin N, A i) → S → ℝ
  /-- Global transition-dependent cost functions $C_j(s, \boldsymbol{a}, s')$. -/
  C : Fin m → S → (∀ i : Fin N, A i) → S → ℝ
  /-- Initial state distribution $\mu$. -/
  μ : PMF S
  /-- Global cost limits $d_j$. -/
  d : Fin m → ℝ
  /-- Discount factor $\gamma \in [0, 1)$. -/
  γ : ℝ
  /-- Nonnegativity $0 \le \gamma$. -/
  hγ₀ : 0 ≤ γ
  /-- Strict upper bound $\gamma < 1$. -/
  hγ₁ : γ < 1

/-- Induced joint-action CMDP $(S, \prod_i A_i, R, C, T, \mu, d, \gamma)$ of a `DecPOCMDP`. -/
def DecPOCMDP.toCMDP {S : Type*} {N : ℕ} {A : Fin N → Type*} {Ω : Fin N → Type*} {m : ℕ}
    (G : DecPOCMDP S N A Ω m) : CMDP S (∀ i : Fin N, A i) m where
  P := G.T
  R := G.R
  C := G.C
  μ := G.μ
  d := G.d
  γ := G.γ
  hγ₀ := G.hγ₀
  hγ₁ := G.hγ₁

/-- Definitional unfolding of `DecPOCMDP.toCMDP`. -/
lemma DecPOCMDP.toCMDP_def {S : Type*} {N : ℕ} {A : Fin N → Type*} {Ω : Fin N → Type*} {m : ℕ}
    (G : DecPOCMDP S N A Ω m) :
    G.toCMDP = ⟨G.T, G.R, G.C, G.μ, G.d, G.γ, G.hγ₀, G.hγ₁⟩ := (rfl)

end Papers.arxiv_2205_11814

end
end
