module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Angiuli, Nils Detering, Jean-Pierre
   Fouque, Mathieu Laurière, Jimin Lin, "Reinforcement Learning Algorithm for Mixed Mean Field
   Control Games", arXiv:2205.02330 (v1), https://arxiv.org/abs/2205.02330. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Control.BellmanDuality
public import PaperLib.Probability.Control.MeanFieldGame.Entropic
public import PaperLib.Probability.StochasticApproximation.StepSize

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Discrete-Time Mean Field Control Games, MKV Q-Learning, and Three-Timescale Schedules

Finite-state, finite-action discrete-time mixed Mean Field Control Games (MFCGs), McKean–Vlasov
(MKV) Q-learning Bellman equations, three-timescale stochastic approximation operators, and
U3-MF-QL learning-rate schedules from Angiuli, Detering, Fouque, Laurière, and Lin
(`arXiv:2205.02330v4`).

1. **Finite-space discrete-time MFCG models**: pointwise policy modification (`modifyPolicy`),
   controlled transition matrices (`mfcgPolicyMatrix`), distribution pushforward and iterates
   (`mfcgPushforward`, `mfcgPushforwardIter`), stationary distributions (`IsMFCGStationaryDist`),
   asymptotic and stationary MFCG costs and equilibria (`mfcgAsymptoticCost`,
   `IsAsymptoticMFCGSolution`, `IsStationaryMFCGSolution`,
   `isAsymptoticMFCGSolution_iff_isStationaryMFCGSolution`), state-action first marginals
   (`firstMarginal`), and finite-horizon extended MFCG costs, backward dynamic programming, and
   greedy policy extraction (`mfcgExtendedCost`, `mfcgExtendedQStar`, `mfcgExtendedVStar`,
   `mfcgExtendedGreedyPolicy`).
2. **Infinite-horizon MKV Q-function, Bellman equation, and three-timescale operators**:
   action-value function (`mfcgActionValue`), contractive MKV Bellman operator
   (`mfcgMKVBellmanOp`, `contractingWith_mfcgMKVBellmanOp`, `mfcgOptimalQ`), Bellman optimality
   verification (`mfcgActionValue_eq_bellman_asymptoticCost`,
   `mfcgAsymptoticCost_greedyOptimalQ_eq_inf`, `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ`),
   greedy selector (`greedyPolicyOfQ`, `greedyTransitionMatrix`), drift operators (`saDriftP`,
   `saDriftT`), simplex invariance (`mem_discreteSimplex_saUpdateP`), and three-timescale
   equilibrium consistency (`threeTimescale_equilibrium_fixedPoint`).
3. **Learning-rate schedules and U3-MF-QL empirical updates**: uniform discrete simplex
   initialization (`uniformDiscreteDist`, `uniformDiscreteDist_mem_discreteSimplex`), polynomial
   learning rates (`learningRatePow`, `qLearningRateIH`, `qLearningRateFH`), strict timescale
   ordering (`learningRatePow_lt_of_gt`, `threeTimescale_rates_strict_order`), vanishing rate
   ratios (`tendsto_ratio_learningRatePow_zero`), sharp Robbins–Monro window
   (`isRobbinsMonroStepSize_learningRatePow_iff`), empirical simplex preservation (`empDistUpdate`,
   `mem_discreteSimplex_empDistUpdate`), and benchmark `(0.85, 0.55, 0.15)` validation
   (`benchmark_rates_valid`).
4. **Non-degenerate intended-domain witness**: explicit 2-state, 2-action (`Fin 2`, `Fin 2`)
   irreducible aperiodic MFCG with cost depending nontrivially on both global and local
   distributions, verified unique stationary distribution, three-timescale equilibrium, and
   strict rate ordering.

## Main declarations

* `Papers.arxiv_2205_02330.modifyPolicy`, `modifyPolicy_self`, `modifyPolicy_of_ne`,
  `modifyPolicy_id`, `mfcgPolicyMatrix`, `isStochasticMatrix_mfcgPolicyMatrix`, `mfcgPushforward`,
  `mfcgPushforwardIter`, `IsMFCGStationaryDist`, `mem_discreteSimplex_mfcgPushforward`,
  `mem_discreteSimplex_mfcgPushforwardIter`: controlled Markov chains and stationarity.
* `Papers.arxiv_2205_02330.mfcgAsymptoticCost`, `summable_mfcgAsymptoticCost`,
  `IsAsymptoticMFCGSolution`, `IsStationaryMFCGSolution`,
  `isAsymptoticMFCGSolution_iff_isStationaryMFCGSolution`: asymptotic and stationary MFCG
  equilibria and their equivalence under ergodicity.
* `Papers.arxiv_2205_02330.firstMarginal`, `mem_discreteSimplex_firstMarginal`,
  `mfcgExtendedCost`, `mfcgExtendedQStar`, `mfcgExtendedVStar`, `mfcgExtendedQStar_eq_bellman`,
  `mfcgExtendedVStar_eq_inf_QStar`, `mfcgExtendedGreedyPolicy`,
  `mfcgExtendedQStar_greedy_eq_VStar`: finite-horizon extended MFCG, backward DP, and greedy
  policy extraction.
* `Papers.arxiv_2205_02330.mfcgActionValue`, `mfcgMKVBellmanOp`,
  `contractingWith_mfcgMKVBellmanOp`, `mfcgOptimalQ`, `mfcgOptimalQ_eq`,
  `mfcgActionValue_eq_bellman_asymptoticCost`, `mfcgAsymptoticCost_greedyOptimalQ_eq_inf`,
  `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ`: infinite-horizon MKV Q-function, contractive
  Bellman operator, and Bellman optimality verification.
* `Papers.arxiv_2205_02330.greedyPolicyOfQ`, `greedyTransitionMatrix`, `saDriftP`, `saDriftT`,
  `sum_saDriftP_eq_zero`, `mem_discreteSimplex_saUpdateP`, `saDriftP_eq_zero_iff_stationary`,
  `saDriftT_eq_zero_iff_bellman`, `threeTimescale_equilibrium_fixedPoint`: three-timescale
  stochastic approximation operators and equilibrium consistency.
* `Papers.arxiv_2205_02330.uniformDiscreteDist`, `uniformDiscreteDist_mem_discreteSimplex`,
  `learningRatePow`, `qLearningRateIH`, `qLearningRateFH`, `learningRatePow_lt_of_gt`,
  `threeTimescale_rates_strict_order`, `tendsto_ratio_learningRatePow_zero`,
  `isRobbinsMonroStepSize_learningRatePow_iff`, `empDistUpdate`,
  `mem_discreteSimplex_empDistUpdate`, `benchmark_rates_valid`: U3-MF-QL initialization,
  learning-rate schedules, Robbins–Monro characterization, and empirical simplex updates.
* `Papers.arxiv_2205_02330.witnessKernel`, `witnessCost`, `witnessStationaryDist`, `witnessQ`,
  `witness_equilibrium`: concrete 2-state, 2-action non-degenerate MFCG witness.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2205.02330v4`):
* , , , :
  `mfcgPolicyMatrix`, `mfcgPushforward`, `mfcgPushforwardIter`, `IsMFCGStationaryDist`,
  `mfcgAsymptoticCost`, `summable_mfcgAsymptoticCost`, `IsAsymptoticMFCGSolution`,
  `IsStationaryMFCGSolution`, `isAsymptoticMFCGSolution_iff_isStationaryMFCGSolution`.
* : `firstMarginal`, `mem_discreteSimplex_firstMarginal`,
  `mfcgExtendedCost`.
* , , : `modifyPolicy`,
  `mfcgActionValue`, `mfcgMKVBellmanOp`, `contractingWith_mfcgMKVBellmanOp`, `mfcgOptimalQ`,
  `mfcgOptimalQ_eq`, `mfcgActionValue_eq_bellman_asymptoticCost`,
  `mfcgAsymptoticCost_greedyOptimalQ_eq_inf`, `mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ`,
  `mfcgExtendedQStar`, `mfcgExtendedVStar`, `mfcgExtendedQStar_eq_bellman`,
  `mfcgExtendedVStar_eq_inf_QStar`, `mfcgExtendedGreedyPolicy`,
  `mfcgExtendedQStar_greedy_eq_VStar`.
* , : `greedyPolicyOfQ`, `greedyTransitionMatrix`,
  `saDriftP`, `saDriftT`, `sum_saDriftP_eq_zero`, `mem_discreteSimplex_saUpdateP`,
  `saDriftP_eq_zero_iff_stationary`, `saDriftT_eq_zero_iff_bellman`,
  `threeTimescale_equilibrium_fixedPoint`.
* , , , ,
  , : `uniformDiscreteDist`,
  `uniformDiscreteDist_mem_discreteSimplex`, `learningRatePow`, `qLearningRateIH`,
  `qLearningRateFH`, `learningRatePow_lt_of_gt`, `threeTimescale_rates_strict_order`,
  `tendsto_ratio_learningRatePow_zero`, `isRobbinsMonroStepSize_learningRatePow_iff`,
  `empDistUpdate`, `mem_discreteSimplex_empDistUpdate`, `benchmark_rates_valid`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_02330

open Finset Filter Matrix PaperLib.ProbabilityTheory ProbabilityTheory Topology
open scoped NNReal

/-! ### 1. Finite-Space Discrete-Time MFCG Models -/

section PolicyModification

variable {X A : Type*}

/-- Pointwise modification $\alpha_{x, a}$ of a stationary policy $\alpha : X \to A$, replacing the
action at state $x$ with $a$ while keeping $\alpha(x')$ for all $x' \ne x$. -/
noncomputable def modifyPolicy (α : X → A) (x : X) (a : A) (x' : X) : A := by
  classical exact if x' = x then a else α x'

/-- Definitional formula for `modifyPolicy`. -/
lemma modifyPolicy_def (α : X → A) (x : X) (a : A) :
    modifyPolicy α x a = fun x' ↦ by classical exact if x' = x then a else α x' := rfl

/-- Pointwise evaluation of `modifyPolicy` under `[DecidableEq X]`. -/
@[simp, grind =]
lemma modifyPolicy_apply [DecidableEq X] (α : X → A) (x : X) (a : A) (x' : X) :
    modifyPolicy α x a x' = if x' = x then a else α x' := by
  by_cases h : x' = x
  · subst h; rw [modifyPolicy_def]; classical simp
  · rw [modifyPolicy_def]; classical simp [h]

/-- Evaluating the modified policy $\alpha_{x, a}$ at the modified state $x$ yields $a$. -/
@[simp, grind =]
lemma modifyPolicy_self (α : X → A) (x : X) (a : A) : modifyPolicy α x a x = a := by classical simp

/-- Evaluating the modified policy $\alpha_{x, a}$ at any state $x' \ne x$ agrees with
$\alpha(x')$. -/
@[simp, grind =]
lemma modifyPolicy_of_ne (α : X → A) {x x' : X} (h : x' ≠ x) (a : A) :
    modifyPolicy α x a x' = α x' := by classical simp [h]

/-- Modifying $\alpha$ at state $x$ with its existing action $\alpha(x)$ leaves $\alpha$
unchanged. -/
@[simp, grind =]
lemma modifyPolicy_id (α : X → A) (x : X) : modifyPolicy α x (α x) = α := by
  classical ext x'
  by_cases h : x' = x
  · subst h; simp
  · simp [h]

end PolicyModification

section PolicyDynamics

variable {X A : Type*}

/-- Controlled state transition matrix $P^{\alpha, \mu}(x, x') = p(x' \mid x, \alpha(x), \mu)$
induced by a stationary feedback policy $\alpha : X \to A$ and global population distribution
$\mu : X \to \mathbb{R}$. -/
def mfcgPolicyMatrix (p : X → A → (X → ℝ) → X → ℝ) (μ : X → ℝ) (α : X → A) : Matrix X X ℝ :=
  Matrix.of fun x x' ↦ p x (α x) μ x'

/-- Definitional formula for `mfcgPolicyMatrix`. -/
lemma mfcgPolicyMatrix_def (p : X → A → (X → ℝ) → X → ℝ) (μ : X → ℝ) (α : X → A) :
    mfcgPolicyMatrix p μ α = Matrix.of fun x x' ↦ p x (α x) μ x' := rfl

/-- Entrywise evaluation of `mfcgPolicyMatrix`. -/
@[simp, grind =]
lemma mfcgPolicyMatrix_apply (p : X → A → (X → ℝ) → X → ℝ) (μ : X → ℝ) (α : X → A) (x x' : X) :
    mfcgPolicyMatrix p μ α x x' = p x (α x) μ x' := rfl

/-- If each transition row $p(x, a, \mu)$ belongs to `discreteSimplex X`, then the controlled
transition matrix `mfcgPolicyMatrix p μ α` is row-stochastic. -/
theorem isStochasticMatrix_mfcgPolicyMatrix [Fintype X] {p : X → A → (X → ℝ) → X → ℝ} {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (α : X → A) :
    IsStochasticMatrix (mfcgPolicyMatrix p μ α) := by
  rw [isStochasticMatrix_iff]
  exact ⟨fun x x' ↦ (mem_discreteSimplex_iff.mp (hp x (α x))).1 x',
    fun x ↦ (mem_discreteSimplex_iff.mp (hp x (α x))).2⟩

/-- One-step distribution pushforward $(\nu P)(x') = \sum_{x \in X} \nu(x)\,P(x, x')$ of a state
distribution $\nu : X \to \mathbb{R}$ under a transition matrix $P \in \mathbb{R}^{X \times X}$. -/
def mfcgPushforward [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) : X → ℝ := ν ᵥ* P

/-- Definitional formula for `mfcgPushforward`. -/
lemma mfcgPushforward_def [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) :
    mfcgPushforward P ν = ν ᵥ* P := rfl

/-- Pointwise evaluation of `mfcgPushforward`. -/
@[simp, grind =]
lemma mfcgPushforward_apply [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) (x' : X) :
    mfcgPushforward P ν x' = ∑ x : X, ν x * P x x' := rfl

/-- Pushing a distribution in `discreteSimplex X` forward through a row-stochastic matrix
preserves membership in `discreteSimplex X`. -/
theorem mem_discreteSimplex_mfcgPushforward [Fintype X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {ν : X → ℝ} (hν : ν ∈ discreteSimplex X) :
    mfcgPushforward P ν ∈ discreteSimplex X := by
  rw [mem_discreteSimplex_iff] at hν ⊢
  refine ⟨fun x' ↦ Finset.sum_nonneg fun x _ ↦ mul_nonneg (hν.1 x) (hP.nonneg x x'), ?_⟩
  simp only [mfcgPushforward_apply]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]; exact hν.2

/-- $t$-step iterated pushforward of an initial distribution $\nu_0 : X \to \mathbb{R}$ under a
transition matrix $P \in \mathbb{R}^{X \times X}$. -/
def mfcgPushforwardIter [Fintype X] (P : Matrix X X ℝ) (ν₀ : X → ℝ) (t : ℕ) : X → ℝ :=
  (mfcgPushforward P)^[t] ν₀

/-- Definitional formula for `mfcgPushforwardIter`. -/
lemma mfcgPushforwardIter_def [Fintype X] (P : Matrix X X ℝ) (ν₀ : X → ℝ) (t : ℕ) :
    mfcgPushforwardIter P ν₀ t = (mfcgPushforward P)^[t] ν₀ := rfl

/-- Base case `t = 0` of `mfcgPushforwardIter`. -/
@[simp, grind =]
lemma mfcgPushforwardIter_zero [Fintype X] (P : Matrix X X ℝ) (ν₀ : X → ℝ) :
    mfcgPushforwardIter P ν₀ 0 = ν₀ := rfl

/-- Step recurrence `t + 1` of `mfcgPushforwardIter`. -/
@[simp, grind =]
lemma mfcgPushforwardIter_succ [Fintype X] (P : Matrix X X ℝ) (ν₀ : X → ℝ) (t : ℕ) :
    mfcgPushforwardIter P ν₀ (t + 1) = mfcgPushforward P (mfcgPushforwardIter P ν₀ t) :=
  Function.iterate_succ_apply' (mfcgPushforward P) t ν₀

/-- Every iterate `mfcgPushforwardIter P ν₀ t` stays in `discreteSimplex X` when `P` is
row-stochastic and `ν₀ ∈ discreteSimplex X`. -/
theorem mem_discreteSimplex_mfcgPushforwardIter [Fintype X] {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {ν₀ : X → ℝ} (hν₀ : ν₀ ∈ discreteSimplex X) (t : ℕ) :
    mfcgPushforwardIter P ν₀ t ∈ discreteSimplex X := by
  induction t with
  | zero => simpa only [mfcgPushforwardIter_zero] using hν₀
  | succ t ih => rw [mfcgPushforwardIter_succ]; exact mem_discreteSimplex_mfcgPushforward hP ih

/-- A distribution $\nu : X \to \mathbb{R}$ is stationary for a transition matrix
$P \in \mathbb{R}^{X \times X}$ if $\nu \in \Delta^{|X|}$ and $\nu P = \nu$. -/
def IsMFCGStationaryDist [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) : Prop :=
  ν ∈ discreteSimplex X ∧ ν ᵥ* P = ν

/-- Definitional formula for `IsMFCGStationaryDist`. -/
lemma isMFCGStationaryDist_def [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) :
    IsMFCGStationaryDist P ν = (ν ∈ discreteSimplex X ∧ ν ᵥ* P = ν) := rfl

/-- Characterization of `IsMFCGStationaryDist`. -/
@[simp, grind =]
lemma isMFCGStationaryDist_iff [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) :
    IsMFCGStationaryDist P ν ↔ ν ∈ discreteSimplex X ∧ ν ᵥ* P = ν := Iff.rfl

/-- Bridge connecting `IsMFCGStationaryDist` with `ProbabilityTheory.IsStationaryMeasure`. -/
lemma isMFCGStationaryDist_iff_isStationaryMeasure [Fintype X] (P : Matrix X X ℝ) (ν : X → ℝ) :
    IsMFCGStationaryDist P ν ↔ ν ∈ discreteSimplex X ∧ IsStationaryMeasure P ν := Iff.rfl

/-- If $\nu$ is stationary for $P$, then every pushforward iterate equals $\nu$. -/
theorem mfcgPushforwardIter_eq_self_of_stationary [Fintype X] {P : Matrix X X ℝ} {ν : X → ℝ}
    (hν : IsMFCGStationaryDist P ν) (t : ℕ) : mfcgPushforwardIter P ν t = ν := by
  induction t with
  | zero => rfl
  | succ t ih => rw [mfcgPushforwardIter_succ, ih, mfcgPushforward_def, hν.2]

end PolicyDynamics

section AsymptoticMFCG

variable {X A : Type*} [Fintype X]

/-- Infinite-horizon discounted asymptotic MFCG objective
$J(\alpha; \mu) = \sum_{t=0}^\infty \gamma^t \sum_{x \in X} \mu_t^{\alpha, \mu}(x)\,
f(x, \alpha(x), \mu, \mu_{\mathrm{lim}})$ for initial distribution $\mu_0$, global distribution
$\mu$, local limiting distribution $\mu_{\mathrm{lim}}$, and policy $\alpha$. -/
noncomputable def mfcgAsymptoticCost (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ μ μ_lim : X → ℝ) (α : X → A) : ℝ :=
  ∑' t : ℕ, γ ^ t *
    ∑ x : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * f x (α x) μ μ_lim

/-- Definitional formula for `mfcgAsymptoticCost`. -/
lemma mfcgAsymptoticCost_def (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ μ μ_lim : X → ℝ) (α : X → A) :
    mfcgAsymptoticCost p f γ μ₀ μ μ_lim α = ∑' t : ℕ, γ ^ t *
      ∑ x : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * f x (α x) μ μ_lim := rfl

/-- Absolute summability of the infinite-horizon discounted series defining `mfcgAsymptoticCost`
whenever `0 ≤ γ < 1`, `μ₀ ∈ discreteSimplex X`, and each transition row `p x a μ` lies in
`discreteSimplex X`. -/
theorem summable_mfcgAsymptoticCost {p : X → A → (X → ℝ) → X → ℝ}
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ₀ μ : X → ℝ} (hμ₀ : μ₀ ∈ discreteSimplex X)
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (μ_lim : X → ℝ) (α : X → A) :
    Summable (fun t : ℕ ↦ γ ^ t *
      ∑ x : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * f x (α x) μ μ_lim) := by
  by_cases hX : IsEmpty X
  · simp [Finset.univ_eq_empty]
  · rw [not_isEmpty_iff] at hX
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun x : X ↦ |f x (α x) μ μ_lim|)
    have hf_le : ∀ x : X, |f x (α x) μ μ_lim| ≤ M := fun x ↦
      Finset.le_sup' (fun x : X ↦ |f x (α x) μ μ_lim|) (Finset.mem_univ x)
    have hP := isStochasticMatrix_mfcgPolicyMatrix hp α
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hγ₀ hγ₁).mul_right M) fun t ↦ ?_
    have hμt := mem_discreteSimplex_iff.mp (mem_discreteSimplex_mfcgPushforwardIter hP hμ₀ t)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ₀ t)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ₀ t)
    calc |∑ x : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * f x (α x) μ μ_lim|
        ≤ ∑ x : X, |mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * f x (α x) μ μ_lim| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * |f x (α x) μ μ_lim| :=
          Finset.sum_congr rfl fun x _ ↦ by rw [abs_mul, abs_of_nonneg (hμt.1 x)]
      _ ≤ ∑ x : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀ t x * M :=
          Finset.sum_le_sum fun x _ ↦ mul_le_mul_of_nonneg_left (hf_le x) (hμt.1 x)
      _ = M := by rw [← Finset.sum_mul, hμt.2, one_mul]

/-- A policy–distribution pair $(\hat\alpha, \hat\mu)$ is an asymptotic infinite-horizon MFCG
solution from initial distribution $\mu_0$ if:
1. $\hat\mu \in \Delta^{|X|}$ is the limiting law of the controlled chain under
   $(\hat\alpha, \hat\mu)$ (fixed-point condition);
2. for every admissible policy $\alpha : X \to A$ whose controlled chain under $\hat\mu$ converges
   to a limiting distribution $\mu^{\alpha, \hat\mu}$, the asymptotic cost satisfies
   $J(\hat\alpha; \hat\mu) \le J(\alpha; \hat\mu)$ (best-response condition). -/
def IsAsymptoticMFCGSolution (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ : X → ℝ)
    (α_hat : X → A) (μ_hat : X → ℝ) : Prop :=
  μ_hat ∈ discreteSimplex X ∧
    Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ_hat α_hat) μ₀) atTop (𝓝 μ_hat) ∧
    ∀ (α : X → A) (μ_lim : X → ℝ),
      Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ_hat α) μ₀) atTop (𝓝 μ_lim) →
        mfcgAsymptoticCost p f γ μ₀ μ_hat μ_hat α_hat ≤
          mfcgAsymptoticCost p f γ μ₀ μ_hat μ_lim α

/-- Definitional formula for `IsAsymptoticMFCGSolution`. -/
lemma isAsymptoticMFCGSolution_def (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ : X → ℝ)
    (α_hat : X → A) (μ_hat : X → ℝ) :
    IsAsymptoticMFCGSolution p f γ μ₀ α_hat μ_hat = (μ_hat ∈ discreteSimplex X ∧
      Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ_hat α_hat) μ₀) atTop (𝓝 μ_hat) ∧
      ∀ (α : X → A) (μ_lim : X → ℝ),
        Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ_hat α) μ₀) atTop (𝓝 μ_lim) →
          mfcgAsymptoticCost p f γ μ₀ μ_hat μ_hat α_hat ≤
            mfcgAsymptoticCost p f γ μ₀ μ_hat μ_lim α) := rfl

/-- Unfolding characterization of `IsAsymptoticMFCGSolution`. -/
@[simp, grind =]
lemma isAsymptoticMFCGSolution_iff (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ : X → ℝ)
    (α_hat : X → A) (μ_hat : X → ℝ) :
    IsAsymptoticMFCGSolution p f γ μ₀ α_hat μ_hat ↔ μ_hat ∈ discreteSimplex X ∧
      Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ_hat α_hat) μ₀) atTop (𝓝 μ_hat) ∧
      ∀ (α : X → A) (μ_lim : X → ℝ),
        Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ_hat α) μ₀) atTop (𝓝 μ_lim) →
          mfcgAsymptoticCost p f γ μ₀ μ_hat μ_hat α_hat ≤
            mfcgAsymptoticCost p f γ μ₀ μ_hat μ_lim α := Iff.rfl

/-- Any limiting distribution of `mfcgPushforwardIter P μ₀` is automatically stationary for `P`. -/
theorem isMFCGStationaryDist_of_tendsto_pushforwardIter {P : Matrix X X ℝ}
    (hP : IsStochasticMatrix P) {μ₀ μ_lim : X → ℝ} (hμ₀ : μ₀ ∈ discreteSimplex X)
    (hlim : Tendsto (mfcgPushforwardIter P μ₀) atTop (𝓝 μ_lim)) :
    IsMFCGStationaryDist P μ_lim := by
  have hmem : μ_lim ∈ discreteSimplex X := isClosed_discreteSimplex.mem_of_tendsto hlim
    (Eventually.of_forall (mem_discreteSimplex_mfcgPushforwardIter hP hμ₀))
  have hcont : Continuous (mfcgPushforward P) := continuous_pi fun x' ↦
    continuous_finsetSum Finset.univ fun x _ ↦ (continuous_apply x).mul continuous_const
  have hshift : Tendsto (fun t ↦ mfcgPushforwardIter P μ₀ (t + 1)) atTop (𝓝 μ_lim) :=
    hlim.comp (tendsto_add_atTop_nat 1)
  have hpush : Tendsto (fun t ↦ mfcgPushforward P (mfcgPushforwardIter P μ₀ t))
      atTop (𝓝 (mfcgPushforward P μ_lim)) := (hcont.tendsto μ_lim).comp hlim
  rw [mfcgPushforward_def] at hpush
  exact ⟨hmem, tendsto_nhds_unique (by simpa only [← mfcgPushforwardIter_succ] using hpush) hshift⟩

/-- A policy–distribution pair $(\hat\alpha, \hat\mu)$ is a stationary infinite-horizon MFCG
solution from initial distribution $\mu_0$ if $\hat\mu$ is stationary for $P^{\hat\alpha, \hat\mu}$
and $J(\hat\alpha; \hat\mu) \le J(\alpha; \hat\mu)$ for every policy $\alpha$ admitting a
stationary distribution $\mu_{\mathrm{stat}}$ under $P^{\alpha, \hat\mu}$. -/
def IsStationaryMFCGSolution (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ : X → ℝ)
    (α_hat : X → A) (μ_hat : X → ℝ) : Prop :=
  IsMFCGStationaryDist (mfcgPolicyMatrix p μ_hat α_hat) μ_hat ∧
    ∀ (α : X → A) (μ_stat : X → ℝ),
      IsMFCGStationaryDist (mfcgPolicyMatrix p μ_hat α) μ_stat →
        mfcgAsymptoticCost p f γ μ₀ μ_hat μ_hat α_hat ≤
          mfcgAsymptoticCost p f γ μ₀ μ_hat μ_stat α

/-- Definitional formula for `IsStationaryMFCGSolution`. -/
lemma isStationaryMFCGSolution_def (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ : X → ℝ)
    (α_hat : X → A) (μ_hat : X → ℝ) :
    IsStationaryMFCGSolution p f γ μ₀ α_hat μ_hat =
      (IsMFCGStationaryDist (mfcgPolicyMatrix p μ_hat α_hat) μ_hat ∧
        ∀ (α : X → A) (μ_stat : X → ℝ),
          IsMFCGStationaryDist (mfcgPolicyMatrix p μ_hat α) μ_stat →
            mfcgAsymptoticCost p f γ μ₀ μ_hat μ_hat α_hat ≤
              mfcgAsymptoticCost p f γ μ₀ μ_hat μ_stat α) := rfl

/-- Unfolding characterization of `IsStationaryMFCGSolution`. -/
@[simp, grind =]
lemma isStationaryMFCGSolution_iff (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ₀ : X → ℝ)
    (α_hat : X → A) (μ_hat : X → ℝ) :
    IsStationaryMFCGSolution p f γ μ₀ α_hat μ_hat ↔
      IsMFCGStationaryDist (mfcgPolicyMatrix p μ_hat α_hat) μ_hat ∧
        ∀ (α : X → A) (μ_stat : X → ℝ),
          IsMFCGStationaryDist (mfcgPolicyMatrix p μ_hat α) μ_stat →
            mfcgAsymptoticCost p f γ μ₀ μ_hat μ_hat α_hat ≤
              mfcgAsymptoticCost p f γ μ₀ μ_hat μ_stat α := Iff.rfl

/-- **Remark 2.1**: when every controlled chain $P^{\alpha, \mu}$
for $\mu \in \Delta^{|X|}$ has a unique stationary distribution and converges from $\mu_0$, the
asymptotic and stationary infinite-horizon MFCG solutions coincide. -/
theorem isAsymptoticMFCGSolution_iff_isStationaryMFCGSolution
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    (γ : ℝ) {μ₀ : X → ℝ} (α_hat : X → A) (μ_hat : X → ℝ)
    (hp : ∀ (μ : X → ℝ) (x : X) (a : A), p x a μ ∈ discreteSimplex X)
    (hμ₀ : μ₀ ∈ discreteSimplex X)
    (herg : ∀ μ α, μ ∈ discreteSimplex X →
      (∃! ν, IsMFCGStationaryDist (mfcgPolicyMatrix p μ α) ν) ∧
        ∃ ν, Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀) atTop (𝓝 ν)) :
    IsAsymptoticMFCGSolution p f γ μ₀ α_hat μ_hat ↔
      IsStationaryMFCGSolution p f γ μ₀ α_hat μ_hat := by
  have hlim_eq_stat : ∀ {μ ν_stat ν_lim : X → ℝ} (α : X → A),
      μ ∈ discreteSimplex X →
      IsMFCGStationaryDist (mfcgPolicyMatrix p μ α) ν_stat →
      Tendsto (mfcgPushforwardIter (mfcgPolicyMatrix p μ α) μ₀) atTop (𝓝 ν_lim) →
      ν_lim = ν_stat := by
    intro μ ν_stat ν_lim α hμ hstat hlim
    obtain ⟨⟨ν₀, _, huniq⟩, _⟩ := herg μ α hμ
    have hlim_stat := isMFCGStationaryDist_of_tendsto_pushforwardIter
      (isStochasticMatrix_mfcgPolicyMatrix (hp μ) α) hμ₀ hlim
    exact (huniq ν_lim hlim_stat).trans (huniq ν_stat hstat).symm
  constructor
  · rintro ⟨hμ_mem, hμ_lim, hbr⟩
    refine ⟨isMFCGStationaryDist_of_tendsto_pushforwardIter
      (isStochasticMatrix_mfcgPolicyMatrix (hp μ_hat) α_hat) hμ₀ hμ_lim, ?_⟩
    intro α μ_stat hstat
    obtain ⟨_, ⟨ν_lim, hlim⟩⟩ := herg μ_hat α hμ_mem
    rw [← hlim_eq_stat α hμ_mem hstat hlim]
    exact hbr α ν_lim hlim
  · rintro ⟨hμ_stat, hbr⟩
    obtain ⟨_, ⟨ν_lim, hlim⟩⟩ := herg μ_hat α_hat hμ_stat.1
    refine ⟨hμ_stat.1, ?_, ?_⟩
    · have heq := hlim_eq_stat α_hat hμ_stat.1 hμ_stat hlim
      exact heq ▸ hlim
    · intro α μ_lim hlim'
      exact hbr α μ_lim (isMFCGStationaryDist_of_tendsto_pushforwardIter
        (isStochasticMatrix_mfcgPolicyMatrix (hp μ_hat) α) hμ₀ hlim')

end AsymptoticMFCG

section ExtendedFiniteHorizon

variable {X A : Type*}

/-- State marginal $\mu(x) = \sum_{a \in A} \nu(x, a)$ of a state-action distribution
$\nu : X \times A \to \mathbb{R}$. -/
def firstMarginal [Fintype A] (ν : X × A → ℝ) (x : X) : ℝ :=
  ∑ a : A, ν (x, a)

/-- Definitional formula for `firstMarginal`. -/
lemma firstMarginal_def [Fintype A] (ν : X × A → ℝ) :
    firstMarginal ν = fun x ↦ ∑ a : A, ν (x, a) := rfl

/-- Pointwise evaluation of `firstMarginal`. -/
@[simp, grind =]
lemma firstMarginal_apply [Fintype A] (ν : X × A → ℝ) (x : X) :
    firstMarginal ν x = ∑ a : A, ν (x, a) := rfl

/-- Taking the first marginal maps `discreteSimplex (X × A)` into `discreteSimplex X`. -/
theorem mem_discreteSimplex_firstMarginal [Fintype X] [Fintype A] {ν : X × A → ℝ}
    (hν : ν ∈ discreteSimplex (X × A)) : firstMarginal ν ∈ discreteSimplex X := by
  rw [mem_discreteSimplex_iff] at hν ⊢
  refine ⟨fun x ↦ Finset.sum_nonneg fun a _ ↦ hν.1 (x, a), ?_⟩
  simp only [firstMarginal_apply]; rw [← Fintype.sum_prod_type]; exact hν.2

/-- Forward state-distribution flow induced by a time-dependent feedback control
$\alpha : \mathrm{Fin}\,T \to X \to A$ and global state-action flow
$\nu : \mathrm{Fin}\,(T + 1) \to X \times A \to \mathbb{R}$ from initial state distribution
$\mu_0$. -/
def mfcgExtendedStateFlow [Fintype X] {T : ℕ} (p : X → A → (X × A → ℝ) → X → ℝ) (μ₀ : X → ℝ)
    (ν : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) : Fin (T + 1) → X → ℝ :=
  Fin.induction (motive := fun _ ↦ X → ℝ) μ₀
    (fun t mCur x' ↦ ∑ x : X, mCur x * p x (α t x) (ν t.castSucc) x')

/-- Initial slice `t = 0` of `mfcgExtendedStateFlow`. -/
@[simp, grind =]
lemma mfcgExtendedStateFlow_zero [Fintype X] {T : ℕ} (p : X → A → (X × A → ℝ) → X → ℝ)
    (μ₀ : X → ℝ) (ν : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) :
    mfcgExtendedStateFlow p μ₀ ν α 0 = μ₀ := Fin.induction_zero _ _

/-- One-step recurrence of `mfcgExtendedStateFlow`. -/
lemma mfcgExtendedStateFlow_succ [Fintype X] {T : ℕ} (p : X → A → (X × A → ℝ) → X → ℝ)
    (μ₀ : X → ℝ) (ν : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) (t : Fin T) (x' : X) :
    mfcgExtendedStateFlow p μ₀ ν α t.succ x' =
      ∑ x : X, mfcgExtendedStateFlow p μ₀ ν α t.castSucc x * p x (α t x) (ν t.castSucc) x' :=
  congrFun (Fin.induction_succ (motive := fun _ ↦ X → ℝ) μ₀
    (fun s mCur z ↦ ∑ x : X, mCur x * p x (α s x) (ν s.castSucc) z) t) x'

section ExtendedDP

variable [Fintype X] [Fintype A]

/-- Finite-horizon extended MFCG objective
$J(\alpha; \nu) = \sum_{t=0}^{T-1} \sum_x \mu_t^{\alpha, \nu}(x)\,
f(x, \alpha_t(x), \nu_t, \nu_t^{\alpha, \nu}) +
\sum_x \mu_T^{\alpha, \nu}(x)\,g(x, \mu_T, \mu_T^{\alpha, \nu})$,
where $\mu_T$ and $\mu_T^{\alpha, \nu}$ are the first marginals of $\nu_T$ and
$\nu_T^{\alpha, \nu}$. -/
def mfcgExtendedCost {T : ℕ} (p : X → A → (X × A → ℝ) → X → ℝ)
    (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (μ₀ : X → ℝ)
    (ν ν_loc : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) : ℝ :=
  (∑ t : Fin T, ∑ x : X, mfcgExtendedStateFlow p μ₀ ν α t.castSucc x *
    f x (α t x) (ν t.castSucc) (ν_loc t.castSucc)) +
    ∑ x : X, mfcgExtendedStateFlow p μ₀ ν α (Fin.last T) x *
      g x (firstMarginal (ν (Fin.last T))) (firstMarginal (ν_loc (Fin.last T)))

/-- Definitional formula for `mfcgExtendedCost`. -/
lemma mfcgExtendedCost_def {T : ℕ} (p : X → A → (X × A → ℝ) → X → ℝ)
    (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (μ₀ : X → ℝ)
    (ν ν_loc : Fin (T + 1) → X × A → ℝ) (α : Fin T → X → A) :
    mfcgExtendedCost p f g μ₀ ν ν_loc α =
      (∑ t : Fin T, ∑ x : X, mfcgExtendedStateFlow p μ₀ ν α t.castSucc x *
        f x (α t x) (ν t.castSucc) (ν_loc t.castSucc)) +
      ∑ x : X, mfcgExtendedStateFlow p μ₀ ν α (Fin.last T) x *
        g x (firstMarginal (ν (Fin.last T))) (firstMarginal (ν_loc (Fin.last T))) := rfl

/-- Backward-recursive optimal value function $V^*_{t, \nu}(x)$ for the finite-horizon extended
MFCG, given global state-action flow $\nu$, modified local state-action flow family
$\nu_{\mathrm{mod}}(t, x, a)$, and terminal local state-action distribution $\nu_{\mathrm{loc}, T}$.
-/
noncomputable def mfcgExtendedVStar [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) : Fin (T + 1) → X → ℝ :=
  Fin.reverseInduction (motive := fun _ ↦ X → ℝ)
    (fun x ↦ g x (firstMarginal (ν (Fin.last T))) (firstMarginal ν_loc_T))
    (fun t vNext x ↦ Finset.univ.inf' Finset.univ_nonempty fun a ↦
      f x a (ν t.castSucc) (ν_mod t x a) + ∑ x' : X, p x a (ν t.castSucc) x' * vNext x')

/-- Terminal slice $V^*_{T, \nu}(x) = g(x, \mu_T, \mu^{\alpha, \nu}_T)$ of `mfcgExtendedVStar`. -/
@[simp, grind =]
lemma mfcgExtendedVStar_last [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (x : X) :
    mfcgExtendedVStar p f g ν ν_mod ν_loc_T (Fin.last T) x =
      g x (firstMarginal (ν (Fin.last T))) (firstMarginal ν_loc_T) :=
  congrFun (Fin.reverseInduction_last (motive := fun _ ↦ X → ℝ)) x

/-- Backward DP step for `mfcgExtendedVStar`. -/
lemma mfcgExtendedVStar_castSucc [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin T) (x : X) :
    mfcgExtendedVStar p f g ν ν_mod ν_loc_T t.castSucc x =
      Finset.univ.inf' Finset.univ_nonempty fun a ↦
        f x a (ν t.castSucc) (ν_mod t x a) +
          ∑ x' : X, p x a (ν t.castSucc) x' *
            mfcgExtendedVStar p f g ν ν_mod ν_loc_T t.succ x' := by
  simp only [mfcgExtendedVStar, Fin.reverseInduction_castSucc]

/-- Time-dependent optimal action-value function $Q^*_{t, \nu}(x, a)$ for the finite-horizon
extended MFCG on `t : Fin (T + 1)`, defined at `t = Fin.last T` by the terminal cost
$g(x, \mu_T, \mu^{\alpha, \nu}_T)$ and at `t.castSucc` by the one-step Bellman lookahead. -/
noncomputable def mfcgExtendedQStar [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) : Fin (T + 1) → X → A → ℝ :=
  Fin.lastCases
    (fun x _ ↦ g x (firstMarginal (ν (Fin.last T))) (firstMarginal ν_loc_T))
    (fun t x a ↦ f x a (ν t.castSucc) (ν_mod t x a) +
      ∑ x' : X, p x a (ν t.castSucc) x' * mfcgExtendedVStar p f g ν ν_mod ν_loc_T t.succ x')

/-- Terminal-time evaluation $Q^*_{T, \nu}(x, a) = g(x, \mu_T, \mu^{\alpha, \nu}_T)$ of
`mfcgExtendedQStar`. -/
@[simp, grind =]
lemma mfcgExtendedQStar_last [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (x : X) (a : A) :
    mfcgExtendedQStar p f g ν ν_mod ν_loc_T (Fin.last T) x a =
      g x (firstMarginal (ν (Fin.last T))) (firstMarginal ν_loc_T) := by simp [mfcgExtendedQStar]

/-- Evaluation of `mfcgExtendedQStar` at any stage `t : Fin T` before terminal time. -/
lemma mfcgExtendedQStar_castSucc [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin T) (x : X) (a : A) :
    mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a =
      f x a (ν t.castSucc) (ν_mod t x a) +
        ∑ x' : X, p x a (ν t.castSucc) x' *
          mfcgExtendedVStar p f g ν ν_mod ν_loc_T t.succ x' := by simp [mfcgExtendedQStar]

/-- Exact finite-horizon value-to-$Q$ duality:
$V^*_{t, \nu}(x) = \min_{a \in A} Q^*_{t, \nu}(x, a)$ for every $t \in \{0, \dots, T\}$ and
$x \in X$. -/
theorem mfcgExtendedVStar_eq_inf_QStar [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin (T + 1)) (x : X) :
    mfcgExtendedVStar p f g ν ν_mod ν_loc_T t x =
      Finset.univ.inf' Finset.univ_nonempty
        (fun a ↦ mfcgExtendedQStar p f g ν ν_mod ν_loc_T t x a) := by
  refine Fin.lastCases (by simp [mfcgExtendedVStar_last, mfcgExtendedQStar_last]) (fun s ↦ ?_) t
  rw [mfcgExtendedVStar_castSucc]
  exact congrArg (Finset.univ.inf' Finset.univ_nonempty) (funext fun a ↦
    (mfcgExtendedQStar_castSucc p f g ν ν_mod ν_loc_T s x a).symm)

/-- Exact finite-horizon Bellman equation for the extended MFCG $Q$-function:
$Q^*_{t, \nu}(x, a) = f(x, a, \nu_t, \nu_{\mathrm{mod}, t}(x, a)) +
\sum_{x' \in X} p(x' \mid x, a, \nu_t)\,\min_{a' \in A} Q^*_{t+1, \nu}(x', a')$. -/
theorem mfcgExtendedQStar_eq_bellman [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin T) (x : X) (a : A) :
    mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a =
      f x a (ν t.castSucc) (ν_mod t x a) +
        ∑ x' : X, p x a (ν t.castSucc) x' *
          Finset.univ.inf' Finset.univ_nonempty
            (fun a' ↦ mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.succ x' a') := by
  rw [mfcgExtendedQStar_castSucc]; congr 1
  exact Finset.sum_congr rfl fun x' _ ↦ by
    rw [mfcgExtendedVStar_eq_inf_QStar p f g ν ν_mod ν_loc_T t.succ x']

/-- Time-dependent greedy feedback policy $\alpha^*_t(x) = \arg\min_{a \in A} Q^*_{t, \nu}(x, a)$
extracted from the finite-horizon extended optimal $Q$-function `mfcgExtendedQStar`. -/
noncomputable def mfcgExtendedGreedyPolicy [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin T) (x : X) : A :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : A ↦ mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a)).choose

/-- Definitional formula for `mfcgExtendedGreedyPolicy`. -/
lemma mfcgExtendedGreedyPolicy_def [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin T) (x : X) :
    mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x =
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun a : A ↦ mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a)).choose := rfl

/-- Evaluating `mfcgExtendedQStar` along `mfcgExtendedGreedyPolicy` recovers
`mfcgExtendedVStar` at every pre-terminal stage `t : Fin T` and state `x : X`. -/
theorem mfcgExtendedQStar_greedy_eq_VStar [Nonempty A] {T : ℕ}
    (p : X → A → (X × A → ℝ) → X → ℝ) (f : X → A → (X × A → ℝ) → (X × A → ℝ) → ℝ)
    (g : X → (X → ℝ) → (X → ℝ) → ℝ) (ν : Fin (T + 1) → X × A → ℝ)
    (ν_mod : Fin T → X → A → X × A → ℝ) (ν_loc_T : X × A → ℝ) (t : Fin T) (x : X) :
    mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x
        (mfcgExtendedGreedyPolicy p f g ν ν_mod ν_loc_T t x) =
      mfcgExtendedVStar p f g ν ν_mod ν_loc_T t.castSucc x := by
  rw [mfcgExtendedVStar_eq_inf_QStar]
  exact (Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun a : A ↦ mfcgExtendedQStar p f g ν ν_mod ν_loc_T t.castSucc x a)).choose_spec.2.symm

end ExtendedDP

end ExtendedFiniteHorizon

/-! ### 2. Infinite-Horizon MKV Q-Function, Bellman Equation, and Three-Timescale Operators -/

section MKVBellman

variable {X A : Type*} [Fintype X]

/-- Infinite-horizon action-value function $Q^\alpha_\mu(x, a)$ for a stationary policy
$\alpha : X \to A$, global distribution $\mu$, modified local distribution $\mu_{x, a}$, and
unmodified local distribution $\mu^\alpha$:
$Q^\alpha_\mu(x, a) = f(x, a, \mu, \mu_{x, a}) +
\sum_{t=0}^\infty \gamma^{t+1} \sum_{x'} (p(x, a, \mu) (P^{\alpha, \mu})^t)(x')\,
f(x', \alpha(x'), \mu, \mu^\alpha)$. -/
noncomputable def mfcgActionValue (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ) (α : X → A) (x : X) (a : A) : ℝ :=
  f x a μ (μ_xa x a) + γ * mfcgAsymptoticCost p f γ (p x a μ) μ μ_loc α

/-- Definitional formula for `mfcgActionValue`. -/
lemma mfcgActionValue_def (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ) (α : X → A) (x : X) (a : A) :
    mfcgActionValue p f γ μ μ_loc μ_xa α x a =
      f x a μ (μ_xa x a) + γ * mfcgAsymptoticCost p f γ (p x a μ) μ μ_loc α := rfl

/-- Pointwise evaluation of `mfcgActionValue`. -/
@[simp, grind =]
lemma mfcgActionValue_apply (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ) (α : X → A) (x : X) (a : A) :
    mfcgActionValue p f γ μ μ_loc μ_xa α x a =
      f x a μ (μ_xa x a) + γ * mfcgAsymptoticCost p f γ (p x a μ) μ μ_loc α := rfl

private lemma isMDPTransitionKernel_of_mem_discreteSimplex {p : X → A → (X → ℝ) → X → ℝ}
    {μ : X → ℝ} (hp : ∀ x a, p x a μ ∈ discreteSimplex X) :
    IsMDPTransitionKernel (fun x a x' ↦ p x a μ x') := by
  rw [isMDPTransitionKernel_iff]
  exact fun a ↦ ⟨fun x x' ↦ (mem_discreteSimplex_iff.mp (hp x a)).1 x',
    fun x ↦ (mem_discreteSimplex_iff.mp (hp x a)).2⟩

section MKVOperator

variable [Fintype A]

/-- Infinite-horizon McKean–Vlasov Bellman operator
$(\mathcal{B}_{\mu, \mu_{\cdot,\cdot}} Q)(x, a) = f(x, a, \mu, \mu_{x, a}) +
\gamma \sum_{x' \in X} p(x' \mid x, a, \mu) \min_{a' \in A} Q(x', a')$
acting on $Q : X \times A \to \mathbb{R}$. -/
noncomputable def mfcgMKVBellmanOp [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (μ_xa : X → A → X → ℝ) (Q : X × A → ℝ) (xa : X × A) : ℝ :=
  f xa.1 xa.2 μ (μ_xa xa.1 xa.2) +
    γ * ∑ x' : X, p xa.1 xa.2 μ x' * Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (x', a'))

/-- Definitional formula for `mfcgMKVBellmanOp`. -/
lemma mfcgMKVBellmanOp_def [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (μ_xa : X → A → X → ℝ) (Q : X × A → ℝ) :
    mfcgMKVBellmanOp p f γ μ μ_xa Q = fun xa ↦ f xa.1 xa.2 μ (μ_xa xa.1 xa.2) +
      γ * ∑ x' : X, p xa.1 xa.2 μ x' *
        Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (x', a')) := rfl

/-- Pointwise evaluation of `mfcgMKVBellmanOp`. -/
@[simp, grind =]
lemma mfcgMKVBellmanOp_apply [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (μ_xa : X → A → X → ℝ) (Q : X × A → ℝ) (xa : X × A) :
    mfcgMKVBellmanOp p f γ μ μ_xa Q xa = f xa.1 xa.2 μ (μ_xa xa.1 xa.2) +
      γ * ∑ x' : X, p xa.1 xa.2 μ x' *
        Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (x', a')) := rfl

/-- Bridge identifying `mfcgMKVBellmanOp` with `ProbabilityTheory.mdpBellmanQOp` at fixed global
distribution $\mu$ and modified local distribution family $\mu_{x, a}$. -/
lemma mfcgMKVBellmanOp_eq_mdpBellmanQOp [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ : X → ℝ) (μ_xa : X → A → X → ℝ) :
    mfcgMKVBellmanOp p f γ μ μ_xa =
      mdpBellmanQOp (fun x a x' ↦ p x a μ x') (fun x a ↦ f x a μ (μ_xa x a)) γ := rfl

/-- For fixed global distribution $\mu$, fixed modified local distributions $\mu_{x, a}$,
stochastic transition rows `p x a μ ∈ discreteSimplex X`, and $0 \le \gamma < 1$, the MKV Bellman
operator `mfcgMKVBellmanOp` is a $\gamma$-contraction under the supremum metric. -/
theorem contractingWith_mfcgMKVBellmanOp [Nonempty A] {p : X → A → (X → ℝ) → X → ℝ}
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : X → ℝ} (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (μ_xa : X → A → X → ℝ) :
    ContractingWith ⟨γ, hγ₀⟩ (mfcgMKVBellmanOp p f γ μ μ_xa) := by
  rw [mfcgMKVBellmanOp_eq_mdpBellmanQOp]
  exact contractingWith_mdpBellmanQOp (isMDPTransitionKernel_of_mem_discreteSimplex hp)
    (fun x a ↦ f x a μ (μ_xa x a)) hγ₀ hγ₁

/-- Unique Banach fixed point $Q^*_{\mu, \mu_{\cdot,\cdot}}$ of `mfcgMKVBellmanOp` in the
contractive regime `0 ≤ γ < 1` and `∀ x a, p x a μ ∈ discreteSimplex X` (and `0` outside that
regime). -/
noncomputable def mfcgOptimalQ [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ : X → ℝ) (μ_xa : X → A → X → ℝ) : X × A → ℝ :=
  mdpOptimalQValue (fun x a x' ↦ p x a μ x') (fun x a ↦ f x a μ (μ_xa x a)) γ

/-- Definitional formula for `mfcgOptimalQ`. -/
lemma mfcgOptimalQ_def [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ) (μ : X → ℝ) (μ_xa : X → A → X → ℝ) :
    mfcgOptimalQ p f γ μ μ_xa =
      mdpOptimalQValue (fun x a x' ↦ p x a μ x') (fun x a ↦ f x a μ (μ_xa x a)) γ := rfl

/-- Exact infinite-horizon MKV Bellman equation satisfied by `mfcgOptimalQ`:
$Q^*(x, a) = f(x, a, \mu, \mu_{x, a}) + \gamma \sum_{x'} p(x' \mid x, a, \mu)
\min_{a'} Q^*(x', a')$. -/
theorem mfcgOptimalQ_eq [Nonempty A] {p : X → A → (X → ℝ) → X → ℝ}
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : X → ℝ} (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (μ_xa : X → A → X → ℝ)
    (x : X) (a : A) :
    mfcgOptimalQ p f γ μ μ_xa (x, a) = f x a μ (μ_xa x a) +
      γ * ∑ x' : X, p x a μ x' *
        Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ mfcgOptimalQ p f γ μ μ_xa (x', a')) := by
  have hfp := congr_fun (mdpBellmanQOp_mdpOptimalQValue
    (isMDPTransitionKernel_of_mem_discreteSimplex hp)
    (fun x a ↦ f x a μ (μ_xa x a)) hγ₀ hγ₁) (x, a)
  simpa only [mfcgOptimalQ_def, mdpBellmanQOp_apply] using hfp.symm

/-- Uniqueness of the MKV Bellman fixed point: any $Q$ solving
`mfcgMKVBellmanOp p f γ μ μ_xa Q = Q` equals `mfcgOptimalQ p f γ μ μ_xa`. -/
theorem eq_mfcgOptimalQ_of_fixedPt [Nonempty A] {p : X → A → (X → ℝ) → X → ℝ}
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    {μ : X → ℝ} (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (μ_xa : X → A → X → ℝ)
    {Q : X × A → ℝ} (hQ : mfcgMKVBellmanOp p f γ μ μ_xa Q = Q) : Q = mfcgOptimalQ p f γ μ μ_xa :=
  eq_mdpOptimalQValue_of_fixedPt (isMDPTransitionKernel_of_mem_discreteSimplex hp)
    (fun x a ↦ f x a μ (μ_xa x a)) hγ₀ hγ₁ hQ

end MKVOperator

private lemma single_mem_discreteSimplex [DecidableEq X] (x : X) :
    (Pi.single x (1 : ℝ) : X → ℝ) ∈ discreteSimplex X := by
  rw [mem_discreteSimplex_iff]
  refine ⟨fun y ↦ ?_, by simp⟩
  by_cases hy : y = x
  · subst hy; simp
  · simp [Pi.single_eq_of_ne hy]

private lemma mfcgPushforwardIter_linear [DecidableEq X]
    (P : Matrix X X ℝ) (ν₀ : X → ℝ) (t : ℕ) (z : X) :
    mfcgPushforwardIter P ν₀ t z =
      ∑ x' : X, ν₀ x' * mfcgPushforwardIter P (Pi.single x' 1) t z := by
  induction t generalizing z with
  | zero =>
    simp [mfcgPushforwardIter_zero, Pi.single_apply]
  | succ t ih =>
    simp only [mfcgPushforwardIter_succ, mfcgPushforward_apply]
    conv_lhs => arg 2; ext y; rw [ih y, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ mul_assoc _ _ _

private lemma mfcgAsymptoticCost_linear [DecidableEq X]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (ν₀ μ_loc : X → ℝ) (α : X → A) :
    mfcgAsymptoticCost p f γ ν₀ μ μ_loc α =
      ∑ x' : X, ν₀ x' * mfcgAsymptoticCost p f γ (Pi.single x' 1) μ μ_loc α := by
  have hsum : ∀ x' : X, Summable (fun t : ℕ ↦ ∑ z : X, γ ^ t *
      (mfcgPushforwardIter (mfcgPolicyMatrix p μ α) (Pi.single x' 1) t z *
        f z (α z) μ μ_loc)) := fun x' ↦ by
    simpa only [Finset.mul_sum] using
      summable_mfcgAsymptoticCost f hγ₀ hγ₁ (single_mem_discreteSimplex x') hp μ_loc α
  simp only [mfcgAsymptoticCost_def, Finset.mul_sum]
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (s := Finset.univ) fun x' _ ↦ (hsum x').mul_left (ν₀ x')]
  refine tsum_congr fun t ↦ ?_
  conv_lhs => arg 2; ext z; rw [mfcgPushforwardIter_linear, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- One-step Bellman expansion of `mfcgActionValue` in terms of single-state asymptotic costs. -/
theorem mfcgActionValue_eq_bellman_asymptoticCost [DecidableEq X]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X)
    (μ_loc : X → ℝ) (μ_xa : X → A → X → ℝ) (α : X → A) (x : X) (a : A) :
    mfcgActionValue p f γ μ μ_loc μ_xa α x a =
      f x a μ (μ_xa x a) +
        γ * ∑ x' : X, p x a μ x' * mfcgAsymptoticCost p f γ (Pi.single x' 1) μ μ_loc α := by
  rw [mfcgActionValue_apply, mfcgAsymptoticCost_linear f hγ₀ hγ₁ hp (p x a μ) μ_loc α]

/-- Greedy policy $\alpha^Q(x) = \arg\min_{a \in A} Q(x, a)$ selecting a minimizer of
$a \mapsto Q(x, a)$ at each state $x \in X$. -/
noncomputable def greedyPolicyOfQ [Fintype A] [Nonempty A] (Q : X × A → ℝ) (x : X) : A :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A ↦ Q (x, a))).choose

omit [Fintype X] in
/-- Definitional formula for `greedyPolicyOfQ`. -/
lemma greedyPolicyOfQ_def [Fintype A] [Nonempty A] (Q : X × A → ℝ) :
    greedyPolicyOfQ Q = fun x ↦
      (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A ↦ Q (x, a))).choose := rfl

omit [Fintype X] in
/-- At every state $x \in X$, `greedyPolicyOfQ Q x` attains $\min_{a \in A} Q(x, a)$. -/
theorem apply_greedyPolicyOfQ [Fintype A] [Nonempty A] (Q : X × A → ℝ) (x : X) :
    Q (x, greedyPolicyOfQ Q x) = Finset.univ.inf' Finset.univ_nonempty (fun a : A ↦ Q (x, a)) :=
  (Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A ↦ Q (x, a))).choose_spec.2.symm

omit [Fintype X] in
/-- For every action $a \in A$, `Q (x, greedyPolicyOfQ Q x) ≤ Q (x, a)`. -/
theorem apply_greedyPolicyOfQ_le [Fintype A] [Nonempty A] (Q : X × A → ℝ) (x : X) (a : A) :
    Q (x, greedyPolicyOfQ Q x) ≤ Q (x, a) := by
  rw [apply_greedyPolicyOfQ Q x]
  exact Finset.inf'_le (fun a' : A ↦ Q (x, a')) (Finset.mem_univ a)

omit [Fintype X] in
/-- If $a^*$ is the strict unique minimizer of $a \mapsto Q(x, a)$, then
`greedyPolicyOfQ Q x = a^*`. -/
theorem greedyPolicyOfQ_eq_of_lt [Fintype A] [Nonempty A] {Q : X × A → ℝ} {x : X} {astar : A}
    (hlt : ∀ a : A, a ≠ astar → Q (x, astar) < Q (x, a)) :
    greedyPolicyOfQ Q x = astar := by
  by_contra hne
  exact (hlt (greedyPolicyOfQ Q x) hne).not_ge (apply_greedyPolicyOfQ_le Q x astar)

/-- Starting from a point mass $\delta_x$, the infinite-horizon asymptotic cost of the greedy
policy $\alpha^* = \arg\min_{a'} Q^*(x, a')$ equals $\min_{a' \in A} Q^*(x, a')$. -/
theorem mfcgAsymptoticCost_greedyOptimalQ_eq_inf [DecidableEq X] [Fintype A] [Nonempty A]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (μ_loc : X → ℝ) (x : X) :
    let Qstar := mfcgOptimalQ p f γ μ (fun _ _ ↦ μ_loc)
    let αstar := greedyPolicyOfQ Qstar
    mfcgAsymptoticCost p f γ (Pi.single x 1) μ μ_loc αstar =
      Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Qstar (x, a')) := by
  intro Qstar αstar
  let J : X → ℝ := fun z ↦ mfcgAsymptoticCost p f γ (Pi.single z 1) μ μ_loc αstar
  let V : X → ℝ := fun z ↦ Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Qstar (z, a'))
  have hJ : ∀ z : X,
      J z = f z (αstar z) μ μ_loc + γ * ∑ x' : X, p z (αstar z) μ x' * J x' := by
    intro z
    have hsum := summable_mfcgAsymptoticCost f hγ₀ hγ₁ (single_mem_discreteSimplex z) hp μ_loc αstar
    have hpush : mfcgPushforward (mfcgPolicyMatrix p μ αstar) (Pi.single z 1) =
      p z (αstar z) μ := by
      ext y; simp [mfcgPushforward_apply, mfcgPolicyMatrix_apply, Pi.single_apply]
    dsimp only [J]
    rw [mfcgAsymptoticCost_def, hsum.tsum_eq_zero_add]
    simp only [pow_zero, one_mul, mfcgPushforwardIter_zero, Pi.single_apply, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    congr 1
    have htail : (∑' t : ℕ, γ ^ (t + 1) *
        ∑ y : X, mfcgPushforwardIter (mfcgPolicyMatrix p μ αstar) (Pi.single z 1) (t + 1) y *
          f y (αstar y) μ μ_loc) =
        γ * mfcgAsymptoticCost p f γ (p z (αstar z) μ) μ μ_loc αstar := by
      rw [mfcgAsymptoticCost_def, ← tsum_mul_left]
      refine tsum_congr fun t ↦ ?_
      rw [pow_succ', mul_assoc, mfcgPushforwardIter_def, Function.iterate_succ_apply,
        ← mfcgPushforwardIter_def, hpush]
    rw [htail, mfcgAsymptoticCost_linear f hγ₀ hγ₁ hp (p z (αstar z) μ) μ_loc αstar]
  have hV : ∀ z : X,
      V z = f z (αstar z) μ μ_loc + γ * ∑ x' : X, p z (αstar z) μ x' * V x' := by
    intro z; dsimp only [V]; rw [← apply_greedyPolicyOfQ Qstar z]
    exact mfcgOptimalQ_eq f hγ₀ hγ₁ hp (fun _ _ ↦ μ_loc) z (αstar z)
  have hX : Nonempty X := ⟨x⟩
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun z : X ↦ |J z - V z|)
  have hM_le : M ≤ γ * M := by
    refine Finset.sup'_le _ _ fun z _ ↦ ?_
    have hdiff : J z - V z = γ * ∑ x' : X, p z (αstar z) μ x' * (J x' - V x') := by
      rw [hJ z, hV z, add_sub_add_left_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (γ * ·) (Finset.sum_congr rfl fun x' _ ↦ (mul_sub _ _ _).symm)
    have hpz := mem_discreteSimplex_iff.mp (hp z (αstar z))
    rw [hdiff, abs_mul, abs_of_nonneg hγ₀]
    refine mul_le_mul_of_nonneg_left ?_ hγ₀
    calc |∑ x' : X, p z (αstar z) μ x' * (J x' - V x')|
        ≤ ∑ x' : X, |p z (αstar z) μ x' * (J x' - V x')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x' : X, p z (αstar z) μ x' * |J x' - V x'| :=
        Finset.sum_congr rfl fun x' _ ↦ by rw [abs_mul, abs_of_nonneg (hpz.1 x')]
      _ ≤ ∑ x' : X, p z (αstar z) μ x' * M := Finset.sum_le_sum fun x' _ ↦
        mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun w : X ↦ |J w - V w|) (Finset.mem_univ x')) (hpz.1 x')
      _ = M := by rw [← Finset.sum_mul, hpz.2, one_mul]
  have hM_zero : M = 0 := by
    have hnonneg : 0 ≤ M :=
      le_trans (abs_nonneg _) (Finset.le_sup' (fun z : X ↦ |J z - V z|) (Finset.mem_univ x))
    nlinarith
  have hle : |J x - V x| ≤ M :=
    Finset.le_sup' (fun z : X ↦ |J z - V z|) (Finset.mem_univ x)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith [abs_nonneg (J x - V x)]))

/-- The MKV action-value function `mfcgActionValue` evaluated at the greedy optimal policy
`greedyPolicyOfQ (mfcgOptimalQ ...)` coincides identically with `mfcgOptimalQ`. -/
theorem mfcgActionValue_greedyOptimalQ_eq_mfcgOptimalQ [Fintype A] [Nonempty A]
    {p : X → A → (X → ℝ) → X → ℝ} (f : X → A → (X → ℝ) → (X → ℝ) → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (μ_loc : X → ℝ) (x : X) (a : A) :
    mfcgActionValue p f γ μ μ_loc (fun _ _ ↦ μ_loc)
        (greedyPolicyOfQ (mfcgOptimalQ p f γ μ (fun _ _ ↦ μ_loc))) x a =
      mfcgOptimalQ p f γ μ (fun _ _ ↦ μ_loc) (x, a) := by
  classical
  rw [mfcgActionValue_eq_bellman_asymptoticCost f hγ₀ hγ₁ hp μ_loc (fun _ _ ↦ μ_loc) _ x a,
    mfcgOptimalQ_eq f hγ₀ hγ₁ hp (fun _ _ ↦ μ_loc) x a]
  congr 2
  exact Finset.sum_congr rfl fun x' _ ↦ by
    rw [mfcgAsymptoticCost_greedyOptimalQ_eq_inf f hγ₀ hγ₁ hp μ_loc x']

end MKVBellman

section ThreeTimescaleOperators

variable {X A : Type*} [Fintype A]

/-- Greedy transition matrix $P^{\mu, Q}(x, x') = p(x' \mid x, \arg\min_a Q(x, a), \mu)$ induced
by global distribution $\mu$ and action-value table $Q$. -/
noncomputable def greedyTransitionMatrix [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) : Matrix X X ℝ :=
  mfcgPolicyMatrix p μ (greedyPolicyOfQ Q)

/-- Definitional formula for `greedyTransitionMatrix`. -/
lemma greedyTransitionMatrix_def [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) :
    greedyTransitionMatrix p μ Q = mfcgPolicyMatrix p μ (greedyPolicyOfQ Q) := rfl

/-- Entrywise evaluation of `greedyTransitionMatrix`. -/
@[simp, grind =]
lemma greedyTransitionMatrix_apply [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (x x' : X) :
    greedyTransitionMatrix p μ Q x x' = p x (greedyPolicyOfQ Q x) μ x' := rfl

section DriftOperators

variable [Fintype X]

/-- Whenever each transition row `p x a μ` lies in `discreteSimplex X`, the greedy transition
matrix `greedyTransitionMatrix p μ Q` is row-stochastic. -/
theorem isStochasticMatrix_greedyTransitionMatrix [Nonempty A]
    {p : X → A → (X → ℝ) → X → ℝ} {μ : X → ℝ}
    (hp : ∀ x a, p x a μ ∈ discreteSimplex X) (Q : X × A → ℝ) :
    IsStochasticMatrix (greedyTransitionMatrix p μ Q) :=
  isStochasticMatrix_mfcgPolicyMatrix hp (greedyPolicyOfQ Q)

/-- Distribution stochastic-approximation drift operator
$\mathcal{P}(\mu, Q, \nu)(x) = (\nu P^{\mu, Q})(x) - \nu(x)$. -/
noncomputable def saDriftP [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ) (x : X) : ℝ :=
  (ν ᵥ* greedyTransitionMatrix p μ Q) x - ν x

/-- Definitional formula for `saDriftP`. -/
lemma saDriftP_def [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ) :
    saDriftP p μ Q ν = fun x ↦ (ν ᵥ* greedyTransitionMatrix p μ Q) x - ν x := rfl

/-- Pointwise evaluation of `saDriftP`. -/
@[simp, grind =]
lemma saDriftP_apply [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ) (x : X) :
    saDriftP p μ Q ν x = (ν ᵥ* greedyTransitionMatrix p μ Q) x - ν x := rfl

/-- $Q$-table stochastic-approximation drift operator
$\mathcal{T}(\mu, Q, \nu)(x, a) = f(x, a, \mu, \nu) +
\gamma \sum_{x'} p(x' \mid x, a, \mu) \min_{a'} Q(x', a') - Q(x, a)$. -/
noncomputable def saDriftT [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ) (xa : X × A) : ℝ :=
  f xa.1 xa.2 μ ν +
    γ * ∑ x' : X, p xa.1 xa.2 μ x' * Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (x', a')) -
    Q xa

/-- Definitional formula for `saDriftT`. -/
lemma saDriftT_def [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ) :
    saDriftT p f γ μ Q ν = fun xa ↦
      f xa.1 xa.2 μ ν +
        γ * ∑ x' : X, p xa.1 xa.2 μ x' *
          Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (x', a')) -
        Q xa := rfl

/-- Pointwise evaluation of `saDriftT`. -/
@[simp, grind =]
lemma saDriftT_apply [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ) (xa : X × A) :
    saDriftT p f γ μ Q ν xa =
      f xa.1 xa.2 μ ν +
        γ * ∑ x' : X, p xa.1 xa.2 μ x' *
          Finset.univ.inf' Finset.univ_nonempty (fun a' ↦ Q (x', a')) -
        Q xa := rfl

/-- Mass conservation of the distribution drift operator:
$\sum_{x \in X} \mathcal{P}(\mu, Q, \nu)(x) = 0$ whenever $P^{\mu, Q}$ is row-stochastic. -/
theorem sum_saDriftP_eq_zero [Nonempty A] {p : X → A → (X → ℝ) → X → ℝ}
    {μ : X → ℝ} {Q : X × A → ℝ} (hP : IsStochasticMatrix (greedyTransitionMatrix p μ Q))
    (ν : X → ℝ) :
    ∑ x : X, saDriftP p μ Q ν x = 0 := by
  simp only [saDriftP_apply, Finset.sum_sub_distrib]
  have hsum : ∑ x : X, (ν ᵥ* greedyTransitionMatrix p μ Q) x = ∑ x : X, ν x := by
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]
  rw [hsum, sub_self]

/-- Simplex invariance of the discrete distribution update $\nu' = \nu + \rho\,\mathcal{P}(\mu, Q,
\nu)$: for `0 ≤ ρ ≤ 1`, row-stochastic $P^{\mu, Q}$, and $\nu \in \Delta^{|X|}$, the updated
distribution remains in `discreteSimplex X`. -/
theorem mem_discreteSimplex_saUpdateP [Nonempty A] {p : X → A → (X → ℝ) → X → ℝ}
    {μ : X → ℝ} {Q : X × A → ℝ} (hP : IsStochasticMatrix (greedyTransitionMatrix p μ Q))
    {ν : X → ℝ} (hν : ν ∈ discreteSimplex X) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    ν + ρ • saDriftP p μ Q ν ∈ discreteSimplex X := by
  have hpush : ν ᵥ* greedyTransitionMatrix p μ Q ∈ discreteSimplex X :=
    mem_discreteSimplex_mfcgPushforward hP hν
  have hconv : (1 - ρ) • ν + ρ • (ν ᵥ* greedyTransitionMatrix p μ Q) ∈ discreteSimplex X :=
    convex_discreteSimplex hν hpush (sub_nonneg.mpr hρ₁) hρ₀ (by ring)
  have heq : ν + ρ • saDriftP p μ Q ν =
      (1 - ρ) • ν + ρ • (ν ᵥ* greedyTransitionMatrix p μ Q) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, saDriftP_apply]
    ring
  rw [heq]
  exact hconv

/-- Zero-drift characterization for $\mathcal{P}$: $\mathcal{P}(\mu, Q, \nu) = 0$ if and only if
$\nu P^{\mu, Q} = \nu$ (and, for $\nu \in \Delta^{|X|}$, iff $\nu$ is stationary for $P^{\mu, Q}$).
-/
theorem saDriftP_eq_zero_iff_stationary [Nonempty A] {p : X → A → (X → ℝ) → X → ℝ}
    (μ : X → ℝ) (Q : X × A → ℝ) {ν : X → ℝ} (hν : ν ∈ discreteSimplex X) :
    saDriftP p μ Q ν = 0 ↔ IsMFCGStationaryDist (greedyTransitionMatrix p μ Q) ν := by
  rw [isMFCGStationaryDist_iff, and_iff_right hν]
  constructor
  · intro h
    ext x
    have hx := congr_fun h x
    simp only [saDriftP_apply, Pi.zero_apply, sub_eq_zero] at hx
    exact hx
  · intro h
    ext x
    simp only [saDriftP_apply, Pi.zero_apply, sub_eq_zero]
    exact congr_fun h x

/-- Zero-drift characterization for $\mathcal{T}$: $\mathcal{T}(\mu, Q, \mu^\alpha) = 0$ if and
only if $Q$ satisfies the Bellman fixed-point equation at $(\mu, \mu^\alpha)$. -/
theorem saDriftT_eq_zero_iff_bellman [Nonempty A] (p : X → A → (X → ℝ) → X → ℝ)
    (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ : X → ℝ) (Q : X × A → ℝ) (μ_loc : X → ℝ) :
    saDriftT p f γ μ Q μ_loc = 0 ↔
      mfcgMKVBellmanOp p f γ μ (fun _ _ ↦ μ_loc) Q = Q := by
  constructor
  · intro h
    ext xa
    have hxa := congr_fun h xa
    simp only [saDriftT_apply, Pi.zero_apply, sub_eq_zero] at hxa
    simpa only [mfcgMKVBellmanOp_apply] using hxa
  · intro h
    ext xa
    have hxa := congr_fun h xa
    simp only [mfcgMKVBellmanOp_apply] at hxa
    simp only [saDriftT_apply, Pi.zero_apply, sub_eq_zero]
    exact hxa

/-- **Three-timescale equilibrium consistency theorem**: suppose that for every $(\mu, Q)$, the
fastest-timescale equilibrium $\mu^{Q, \mu}$ is the unique stationary distribution of $P^{\mu, Q}$;
suppose the intermediate-timescale equilibrium $Q^{\mu_\infty}$ solves
$\mathcal{T}(\mu_\infty, Q^{\mu_\infty}, \mu^{Q^{\mu_\infty}, \mu_\infty}) = 0$; and suppose the
slowest-timescale equilibrium $\mu_\infty \in \Delta^{|X|}$ solves
$\mathcal{P}(\mu_\infty, Q^{\mu_\infty}, \mu_\infty) = 0$. Then necessarily
$\mu_\infty = \mu^{Q^{\mu_\infty}, \mu_\infty}$, $\mu_\infty$ is stationary for
$P^{\mu_\infty, Q^{\mu_\infty}}$, and $Q^{\mu_\infty}$ solves the Bellman fixed-point equation at
$(\mu_\infty, \mu_\infty)$. -/
theorem threeTimescale_equilibrium_fixedPoint [Nonempty A]
    (p : X → A → (X → ℝ) → X → ℝ) (f : X → A → (X → ℝ) → (X → ℝ) → ℝ) (γ : ℝ)
    (μ_fast : (X × A → ℝ) → (X → ℝ) → X → ℝ)
    (huniq : ∀ (μ : X → ℝ) (Q : X × A → ℝ) (ν : X → ℝ),
      IsMFCGStationaryDist (greedyTransitionMatrix p μ Q) ν ↔ ν = μ_fast Q μ)
    (Q_mid : (X → ℝ) → X × A → ℝ)
    {μ_inf : X → ℝ} (hμ_inf_simplex : μ_inf ∈ discreteSimplex X)
    (hQ_eq : saDriftT p f γ μ_inf (Q_mid μ_inf) (μ_fast (Q_mid μ_inf) μ_inf) = 0)
    (hμ_eq : saDriftP p μ_inf (Q_mid μ_inf) μ_inf = 0) :
    μ_inf = μ_fast (Q_mid μ_inf) μ_inf ∧
      IsMFCGStationaryDist (greedyTransitionMatrix p μ_inf (Q_mid μ_inf)) μ_inf ∧
      mfcgMKVBellmanOp p f γ μ_inf (fun _ _ ↦ μ_inf) (Q_mid μ_inf) = Q_mid μ_inf := by
  have hstat : IsMFCGStationaryDist (greedyTransitionMatrix p μ_inf (Q_mid μ_inf)) μ_inf :=
    (saDriftP_eq_zero_iff_stationary μ_inf (Q_mid μ_inf) hμ_inf_simplex).mp hμ_eq
  have heq : μ_inf = μ_fast (Q_mid μ_inf) μ_inf :=
    (huniq μ_inf (Q_mid μ_inf) μ_inf).mp hstat
  have hbell : mfcgMKVBellmanOp p f γ μ_inf (fun _ _ ↦ μ_inf) (Q_mid μ_inf) = Q_mid μ_inf := by
    rw [← heq] at hQ_eq
    exact (saDriftT_eq_zero_iff_bellman p f γ μ_inf (Q_mid μ_inf) μ_inf).mp hQ_eq
  exact ⟨heq, hstat, hbell⟩

end DriftOperators

end ThreeTimescaleOperators

/-! ### 3. Learning-Rate Schedules and U3-MF-QL Discrete Updates -/

section LearningRates

/-- Uniform distribution $s \mapsto 1 / |S|$ on a finite type $S$, used to initialize the
empirical state and state-action distributions in U3-MF-QL (`alg:rl_infinite`, `alg:rl_finite`). -/
noncomputable def uniformDiscreteDist (S : Type*) [Fintype S] : S → ℝ :=
  fun _ ↦ 1 / (Fintype.card S : ℝ)

/-- Definitional formula for `uniformDiscreteDist`. -/
lemma uniformDiscreteDist_def (S : Type*) [Fintype S] :
    uniformDiscreteDist S = fun _ ↦ 1 / (Fintype.card S : ℝ) := rfl

/-- Pointwise evaluation of `uniformDiscreteDist`. -/
@[simp, grind =]
lemma uniformDiscreteDist_apply (S : Type*) [Fintype S] (s : S) :
    uniformDiscreteDist S s = 1 / (Fintype.card S : ℝ) := rfl

/-- On any nonempty finite type $S$, `uniformDiscreteDist S` belongs to `discreteSimplex S`. -/
theorem uniformDiscreteDist_mem_discreteSimplex (S : Type*) [Fintype S] [Nonempty S] :
    uniformDiscreteDist S ∈ discreteSimplex S := by
  rw [mem_discreteSimplex_iff]
  have hcard : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), by simp [uniformDiscreteDist, hcard]⟩

/-- Polynomial learning-rate schedule $\rho_k(\omega) = 1 / (1 + k)^\omega$ for exponent
$\omega \in \mathbb{R}$ and counter $k \in \mathbb{N}$. -/
noncomputable def learningRatePow (ω : ℝ) (k : ℕ) : ℝ :=
  1 / (1 + (k : ℝ)) ^ ω

/-- Definitional formula for `learningRatePow`. -/
lemma learningRatePow_def (ω : ℝ) (k : ℕ) :
    learningRatePow ω k = 1 / (1 + (k : ℝ)) ^ ω := rfl

/-- Pointwise evaluation of `learningRatePow`. -/
@[simp, grind =]
lemma learningRatePow_apply (ω : ℝ) (k : ℕ) :
    learningRatePow ω k = 1 / (1 + (k : ℝ)) ^ ω := rfl

/-- Bridge identifying `learningRatePow ω` with `ProbabilityTheory.polyStepSize 1 1 ω`. -/
lemma learningRatePow_eq_polyStepSize (ω : ℝ) :
    learningRatePow ω = polyStepSize 1 1 ω := by
  ext k
  rw [learningRatePow_apply, polyStepSize_apply, add_comm]

/-- For every exponent $\omega \in \mathbb{R}$ and index $k \in \mathbb{N}$,
`0 < learningRatePow ω k`. -/
theorem learningRatePow_pos (ω : ℝ) (k : ℕ) : 0 < learningRatePow ω k := by
  rw [learningRatePow_eq_polyStepSize]
  exact polyStepSize_pos one_pos one_pos k

/-- For every $\omega \ge 0$ and $k \in \mathbb{N}$, `learningRatePow ω k ≤ 1`. -/
theorem learningRatePow_le_one {ω : ℝ} (hω : 0 ≤ ω) (k : ℕ) : learningRatePow ω k ≤ 1 := by
  rw [learningRatePow_apply]
  have h1 : (1 : ℝ) ≤ (1 + (k : ℝ)) ^ ω :=
    Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k]) hω
  exact div_le_one_of_le₀ h1 (by positivity)

/-- Infinite-horizon U3-MF-QL state-action $Q$-learning rate
$\rho^Q_{x, a, t, k} = (1 + \#|(x, a, k, t)|)^{-\omega^Q}$ as a function of the visit count. -/
noncomputable def qLearningRateIH (ωQ : ℝ) (visits : ℕ) : ℝ :=
  learningRatePow ωQ visits

/-- Definitional formula for `qLearningRateIH`. -/
lemma qLearningRateIH_def (ωQ : ℝ) (visits : ℕ) :
    qLearningRateIH ωQ visits = learningRatePow ωQ visits := rfl

/-- Pointwise evaluation of `qLearningRateIH`. -/
@[simp, grind =]
lemma qLearningRateIH_apply (ωQ : ℝ) (visits : ℕ) :
    qLearningRateIH ωQ visits = 1 / (1 + (visits : ℝ)) ^ ωQ := rfl

/-- Finite-horizon U3-MF-QL stage-$t$ $Q$-learning rate
$\rho^{Q_t}_{x, a, k} = (1 + T \cdot \#|(x, a, k, t)|)^{-\omega^Q}$ as a function of the horizon
$T$ and visit count. -/
noncomputable def qLearningRateFH (ωQ : ℝ) (T visits : ℕ) : ℝ :=
  learningRatePow ωQ (T * visits)

/-- Definitional formula for `qLearningRateFH`. -/
lemma qLearningRateFH_def (ωQ : ℝ) (T visits : ℕ) :
    qLearningRateFH ωQ T visits = learningRatePow ωQ (T * visits) := rfl

/-- Pointwise evaluation of `qLearningRateFH`. -/
@[simp, grind =]
lemma qLearningRateFH_apply (ωQ : ℝ) (T visits : ℕ) :
    qLearningRateFH ωQ T visits = 1 / (1 + ((T * visits : ℕ) : ℝ)) ^ ωQ := rfl

/-- Strict exponent monotonicity of `learningRatePow`: if $\omega_1 > \omega_2$ and $1 \le k$,
then `learningRatePow ω₁ k < learningRatePow ω₂ k`. -/
theorem learningRatePow_lt_of_gt {ω₁ ω₂ : ℝ} (hω : ω₂ < ω₁) {k : ℕ} (hk : 1 ≤ k) :
    learningRatePow ω₁ k < learningRatePow ω₂ k := by
  rw [learningRatePow_apply, learningRatePow_apply]
  have hbase : (1 : ℝ) < 1 + (k : ℝ) := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    linarith
  have hpow : (1 + (k : ℝ)) ^ ω₂ < (1 + (k : ℝ)) ^ ω₁ :=
    Real.rpow_lt_rpow_of_exponent_lt hbase hω
  exact one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos (by linarith) ω₂) hpow

/-- Strict three-timescale rate ordering: if $\omega_\mu > \omega_Q > \omega_{\mathrm{loc}}$,
then $\rho^\mu_k < \rho^Q_k < \rho^{\mathrm{loc}}_k$ for every episode $k \ge 1$. -/
theorem threeTimescale_rates_strict_order {ω_μ ω_Q ω_loc : ℝ}
    (h1 : ω_Q < ω_μ) (h2 : ω_loc < ω_Q) {k : ℕ} (hk : 1 ≤ k) :
    learningRatePow ω_μ k < learningRatePow ω_Q k ∧
      learningRatePow ω_Q k < learningRatePow ω_loc k :=
  ⟨learningRatePow_lt_of_gt h1 hk, learningRatePow_lt_of_gt h2 hk⟩

/-- Asymptotic timescale separation: if $\omega_1 > \omega_2$, then the rate ratio
`learningRatePow ω₁ k / learningRatePow ω₂ k` converges to `0` as `k → ∞`. -/
theorem tendsto_ratio_learningRatePow_zero {ω₁ ω₂ : ℝ} (hω : ω₂ < ω₁) :
    Tendsto (fun k : ℕ ↦ learningRatePow ω₁ k / learningRatePow ω₂ k) atTop (𝓝 0) := by
  have hdiff : 0 < ω₁ - ω₂ := sub_pos.mpr hω
  have htop : Tendsto (fun k : ℕ ↦ 1 + (k : ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(ω₁ - ω₂))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hdiff).comp htop
  refine hlim.congr fun k ↦ ?_
  have hpos : 0 < 1 + (k : ℝ) := by positivity
  rw [learningRatePow_apply, learningRatePow_apply, one_div, one_div, div_inv_eq_mul,
    ← div_eq_inv_mul, ← Real.rpow_sub hpos, neg_sub]

/-- Sharp Robbins–Monro exponent window for `learningRatePow`:
`IsRobbinsMonroStepSize (learningRatePow ω)` holds if and only if $\omega \in (1/2, 1]$. -/
theorem isRobbinsMonroStepSize_learningRatePow_iff (ω : ℝ) :
    IsRobbinsMonroStepSize (learningRatePow ω) ↔ ω ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
  rw [learningRatePow_eq_polyStepSize, isRobbinsMonroStepSize_polyStepSize_iff one_pos one_pos,
    Set.mem_Ioc]

/-- Single-sample empirical distribution update $\mu' = \mu + \rho\,(\delta_x - \mu)$ used in
U3-MF-QL. -/
noncomputable def empDistUpdate {S : Type*} (μ : S → ℝ) (ρ : ℝ) (x : S) : S → ℝ := by
  classical exact μ + ρ • (Pi.single x (1 : ℝ) - μ)

/-- Definitional formula for `empDistUpdate`. -/
lemma empDistUpdate_def {S : Type*} (μ : S → ℝ) (ρ : ℝ) (x : S) :
    empDistUpdate μ ρ x = by classical exact μ + ρ • (Pi.single x (1 : ℝ) - μ) := rfl

/-- Pointwise evaluation of `empDistUpdate` under `[DecidableEq S]`. -/
@[simp, grind =]
lemma empDistUpdate_apply {S : Type*} [DecidableEq S] (μ : S → ℝ) (ρ : ℝ) (x y : S) :
    empDistUpdate μ ρ x y = μ y + ρ * ((if y = x then (1 : ℝ) else 0) - μ y) := by
  classical rw [empDistUpdate_def]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply]
  split_ifs <;> rfl

/-- The empirical distribution update $\mu \mapsto \mu + \rho(\delta_x - \mu)$ preserves membership
in `discreteSimplex S` whenever `0 ≤ ρ ≤ 1`. -/
theorem mem_discreteSimplex_empDistUpdate {S : Type*} [Fintype S] {μ : S → ℝ}
    (hμ : μ ∈ discreteSimplex S) {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (x : S) :
    empDistUpdate μ ρ x ∈ discreteSimplex S := by
  classical
  have hδ : (Pi.single x (1 : ℝ) : S → ℝ) ∈ discreteSimplex S := single_mem_discreteSimplex x
  have hconv : (1 - ρ) • μ + ρ • (Pi.single x (1 : ℝ) : S → ℝ) ∈ discreteSimplex S :=
    convex_discreteSimplex hμ hδ (sub_nonneg.mpr hρ₁) hρ₀ (by ring)
  have heq : empDistUpdate μ ρ x = (1 - ρ) • μ + ρ • (Pi.single x (1 : ℝ) : S → ℝ) := by
    ext y; rw [empDistUpdate_def]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [heq]; exact hconv

/-- Verification of the benchmark U3-MF-QL exponent triplet $(\omega^\mu, \omega^Q,
\omega^{\mathrm{loc}}) = (0.85, 0.55, 0.15)$: strict timescale ordering for every episode $k \ge 1$,
vanishing inter-timescale rate ratios, and the Robbins–Monro condition for $\omega^Q = 0.55$. -/
theorem benchmark_rates_valid :
    (∀ k ≥ 1, learningRatePow (0.85 : ℝ) k < learningRatePow (0.55 : ℝ) k ∧
      learningRatePow (0.55 : ℝ) k < learningRatePow (0.15 : ℝ) k) ∧
      Tendsto (fun k : ℕ ↦ learningRatePow (0.85 : ℝ) k / learningRatePow (0.55 : ℝ) k)
        atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ learningRatePow (0.55 : ℝ) k / learningRatePow (0.15 : ℝ) k)
        atTop (𝓝 0) ∧
      IsRobbinsMonroStepSize (learningRatePow (0.55 : ℝ)) :=
  ⟨fun k hk ↦ threeTimescale_rates_strict_order (by norm_num) (by norm_num) hk,
    tendsto_ratio_learningRatePow_zero (by norm_num),
    tendsto_ratio_learningRatePow_zero (by norm_num),
    (isRobbinsMonroStepSize_learningRatePow_iff (0.55 : ℝ)).mpr ⟨by norm_num, by norm_num⟩⟩

end LearningRates

/-! ### 4. Non-Degenerate Intended-Domain Witness (`Fin 2`, `Fin 2`) -/

section Witness

/-- Concrete 2-state, 2-action irreducible aperiodic transition kernel on `Fin 2`:
action `0` stays in the current state with probability `3/4` and switches with probability `1/4`;
action `1` stays with probability `1/4` and switches with probability `3/4`. -/
noncomputable def witnessKernel (x a : Fin 2) (_ : Fin 2 → ℝ) (x' : Fin 2) : ℝ :=
  if a = 0 then (if x' = x then 3 / 4 else 1 / 4) else (if x' = x then 1 / 4 else 3 / 4)

/-- Definitional formula for `witnessKernel`. -/
lemma witnessKernel_def (x a : Fin 2) (μ : Fin 2 → ℝ) (x' : Fin 2) :
    witnessKernel x a μ x' = if a = 0 then (if x' = x then 3 / 4 else 1 / 4)
      else (if x' = x then 1 / 4 else 3 / 4) := rfl

/-- Every transition row of `witnessKernel` lies in `discreteSimplex (Fin 2)`. -/
theorem witnessKernel_mem_discreteSimplex (x a : Fin 2) (μ : Fin 2 → ℝ) :
    witnessKernel x a μ ∈ discreteSimplex (Fin 2) := by
  rw [mem_discreteSimplex_iff]
  refine ⟨fun x' ↦ ?_, ?_⟩
  · fin_cases x <;> fin_cases a <;> fin_cases x' <;> norm_num [witnessKernel]
  · rw [Fin.sum_univ_two]; fin_cases x <;> fin_cases a <;> norm_num [witnessKernel]

/-- Every transition probability of `witnessKernel` is strictly positive, so every controlled
2-state Markov chain is irreducible and aperiodic. -/
theorem witnessKernel_pos (x a : Fin 2) (μ : Fin 2 → ℝ) (x' : Fin 2) :
    0 < witnessKernel x a μ x' := by
  fin_cases x <;> fin_cases a <;> fin_cases x' <;> norm_num [witnessKernel]

/-- Concrete running cost on `Fin 2 × Fin 2` depending nontrivially on state `x`, action `a`,
global distribution `μ`, and local distribution `μ_loc`:
$f(x, a, \mu, \mu_{\mathrm{loc}}) = (x : \mathbb{R}) / 2 + 2\,(a : \mathbb{R}) + \mu(1)^2 +
\mu_{\mathrm{loc}}(1)$. -/
noncomputable def witnessCost (x a : Fin 2) (μ μ_loc : Fin 2 → ℝ) : ℝ :=
  (x : ℝ) / 2 + 2 * (a : ℝ) + (μ 1) ^ 2 + μ_loc 1

/-- Definitional formula for `witnessCost`. -/
lemma witnessCost_def (x a : Fin 2) (μ μ_loc : Fin 2 → ℝ) :
    witnessCost x a μ μ_loc = (x : ℝ) / 2 + 2 * (a : ℝ) + (μ 1) ^ 2 + μ_loc 1 := rfl

/-- Explicit fast-timescale stationary distribution $\mu^{Q, \mu}$ for the witness kernel as a
function of the greedy actions at states `0` and `1`:
`(1/2, 1/2)` when `greedyPolicyOfQ Q 0 = greedyPolicyOfQ Q 1`, `(3/4, 1/4)` when the actions are
`(0, 1)`, and `(1/4, 3/4)` when the actions are `(1, 0)`. -/
noncomputable def witnessFastDist (Q : Fin 2 × Fin 2 → ℝ) (_ : Fin 2 → ℝ) (x : Fin 2) : ℝ :=
  if greedyPolicyOfQ Q 0 = greedyPolicyOfQ Q 1 then 1 / 2
  else if greedyPolicyOfQ Q 0 = 0 then (if x = 0 then 3 / 4 else 1 / 4)
  else (if x = 0 then 1 / 4 else 3 / 4)

/-- Definitional formula for `witnessFastDist`. -/
lemma witnessFastDist_def (Q : Fin 2 × Fin 2 → ℝ) (μ : Fin 2 → ℝ) (x : Fin 2) :
    witnessFastDist Q μ x = if greedyPolicyOfQ Q 0 = greedyPolicyOfQ Q 1 then 1 / 2
      else if greedyPolicyOfQ Q 0 = 0 then (if x = 0 then 3 / 4 else 1 / 4)
      else (if x = 0 then 1 / 4 else 3 / 4) := rfl

/-- For every $(\mu, Q)$, `witnessFastDist Q μ` is the unique stationary distribution of
`greedyTransitionMatrix witnessKernel μ Q`. -/
theorem witness_unique_stationary (μ : Fin 2 → ℝ) (Q : Fin 2 × Fin 2 → ℝ) (ν : Fin 2 → ℝ) :
    IsMFCGStationaryDist (greedyTransitionMatrix witnessKernel μ Q) ν ↔
      ν = witnessFastDist Q μ := by
  have hcases : ∀ a0 a1 : Fin 2, greedyPolicyOfQ Q 0 = a0 → greedyPolicyOfQ Q 1 = a1 →
      (IsMFCGStationaryDist (greedyTransitionMatrix witnessKernel μ Q) ν ↔
        ν = witnessFastDist Q μ) := by
    intro a0 a1 ha0 ha1
    constructor
    · rintro ⟨hν_mem, hν_eq⟩
      have hsum : ν 0 + ν 1 = 1 := by
        simpa only [Fin.sum_univ_two] using (mem_discreteSimplex_iff.mp hν_mem).2
      have h0 : (ν ᵥ* greedyTransitionMatrix witnessKernel μ Q) 0 = ν 0 := congr_fun hν_eq 0
      simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, greedyTransitionMatrix_apply,
        ha0, ha1] at h0
      ext x; fin_cases a0 <;> fin_cases a1 <;> fin_cases x <;>
        simp only [witnessKernel, witnessFastDist, ha0,
          ha1] at h0 ⊢ <;> norm_num at h0 ⊢ <;> linarith
    · rintro rfl
      refine ⟨?_, ?_⟩
      · rw [mem_discreteSimplex_iff, Fin.sum_univ_two]
        refine ⟨fun x ↦ ?_, ?_⟩
        · fin_cases a0 <;> fin_cases a1 <;> fin_cases x <;>
            simp [witnessFastDist, ha0, ha1] <;> norm_num
        · fin_cases a0 <;> fin_cases a1 <;> simp [witnessFastDist, ha0, ha1] <;> norm_num
      · ext x; simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, greedyTransitionMatrix_apply,
          ha0, ha1]
        fin_cases a0 <;> fin_cases a1 <;> fin_cases x <;>
          simp [witnessFastDist, witnessKernel, ha0, ha1] <;> norm_num
  exact hcases (greedyPolicyOfQ Q 0) (greedyPolicyOfQ Q 1) rfl rfl

/-- Uniform stationary distribution $(1/2, 1/2)$ on `Fin 2`. -/
noncomputable def witnessStationaryDist : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional formula for `witnessStationaryDist`. -/
lemma witnessStationaryDist_def : witnessStationaryDist = fun _ : Fin 2 ↦ (1 / 2 : ℝ) := rfl

/-- `witnessStationaryDist` belongs to `discreteSimplex (Fin 2)`. -/
theorem witnessStationaryDist_mem_discreteSimplex :
    witnessStationaryDist ∈ discreteSimplex (Fin 2) := by
  rw [mem_discreteSimplex_iff, Fin.sum_univ_two]
  exact ⟨fun _ ↦ by norm_num [witnessStationaryDist], by norm_num [witnessStationaryDist]⟩

/-- Explicit equilibrium $Q$-table for the witness MFCG with discount factor $\gamma = 1/2$:
$Q^*(0, 0) = 5/3$, $Q^*(1, 0) = 7/3$, $Q^*(0, 1) = 23/6$, $Q^*(1, 1) = 25/6$. -/
noncomputable def witnessQ (xa : Fin 2 × Fin 2) : ℝ :=
  if xa.2 = 0 then (if xa.1 = 0 then 5 / 3 else 7 / 3) else (if xa.1 = 0 then 23 / 6 else 25 / 6)

/-- Definitional formula for `witnessQ`. -/
lemma witnessQ_def (xa : Fin 2 × Fin 2) : witnessQ xa =
    if xa.2 = 0 then (if xa.1 = 0 then 5 / 3 else 7 / 3) else (if xa.1 =
      0 then 23 / 6 else 25 / 6) := rfl

/-- Under `witnessQ`, the greedy policy selects action `0` at every state `x : Fin 2`. -/
theorem greedyPolicyOfQ_witnessQ (x : Fin 2) : greedyPolicyOfQ witnessQ x = 0 := by
  refine greedyPolicyOfQ_eq_of_lt fun a ha ↦ ?_
  fin_cases x <;> fin_cases a <;> first | exact absurd rfl ha | norm_num [witnessQ]

/-- Non-degenerate intended-domain witness theorem: for the 2-state, 2-action witness MFCG with
$\gamma = 1/2$, the cost depends strictly on both global and local distributions, every controlled
transition kernel is strictly positive, `(witnessStationaryDist, witnessQ)` satisfies the
three-timescale equilibrium conditions and Bellman fixed-point equation, and the benchmark
three-timescale rates `(0.85, 0.55, 0.15)` are strictly ordered. -/
theorem witness_equilibrium :
    (witnessCost 0 0 (fun x ↦ if x = 0 then 1 else 0) witnessStationaryDist ≠
      witnessCost 0 0 witnessStationaryDist witnessStationaryDist) ∧
    (witnessCost 0 0 witnessStationaryDist (fun x ↦ if x = 0 then 1 else 0) ≠
      witnessCost 0 0 witnessStationaryDist witnessStationaryDist) ∧
    (witnessStationaryDist = witnessFastDist witnessQ witnessStationaryDist ∧
      IsMFCGStationaryDist (greedyTransitionMatrix witnessKernel witnessStationaryDist witnessQ)
        witnessStationaryDist ∧
      mfcgMKVBellmanOp witnessKernel witnessCost (1 / 2) witnessStationaryDist
        (fun _ _ ↦ witnessStationaryDist) witnessQ = witnessQ) ∧
    (∀ k ≥ 1, learningRatePow (0.85 : ℝ) k < learningRatePow (0.55 : ℝ) k ∧
      learningRatePow (0.55 : ℝ) k < learningRatePow (0.15 : ℝ) k) := by
  have hQ_eq : saDriftT witnessKernel witnessCost (1 / 2) witnessStationaryDist witnessQ
      (witnessFastDist witnessQ witnessStationaryDist) = 0 := by
    have hfast : witnessFastDist witnessQ witnessStationaryDist = witnessStationaryDist := by
      ext x; simp [witnessFastDist, witnessStationaryDist, greedyPolicyOfQ_witnessQ]
    rw [hfast]; ext ⟨x, a⟩
    have hinf : ∀ x' : Fin 2, Finset.univ.inf' Finset.univ_nonempty
        (fun a' : Fin 2 ↦ witnessQ (x', a')) = witnessQ (x', 0) := fun x' ↦ by
      rw [← apply_greedyPolicyOfQ witnessQ x', greedyPolicyOfQ_witnessQ x']
    simp only [saDriftT_apply, Pi.zero_apply, Fin.sum_univ_two, hinf]
    fin_cases x <;> fin_cases a <;>
      norm_num [witnessCost, witnessKernel, witnessStationaryDist, witnessQ]
  have hμ_eq : saDriftP witnessKernel witnessStationaryDist witnessQ witnessStationaryDist = 0 := by
    rw [saDriftP_eq_zero_iff_stationary witnessStationaryDist witnessQ
      witnessStationaryDist_mem_discreteSimplex, witness_unique_stationary]
    ext x; simp [witnessFastDist, witnessStationaryDist, greedyPolicyOfQ_witnessQ]
  exact ⟨by norm_num [witnessCost, witnessStationaryDist],
    by norm_num [witnessCost, witnessStationaryDist],
    threeTimescale_equilibrium_fixedPoint witnessKernel witnessCost (1 / 2) witnessFastDist
      witness_unique_stationary (fun _ ↦ witnessQ) witnessStationaryDist_mem_discreteSimplex
      hQ_eq hμ_eq, benchmark_rates_valid.1⟩

end Witness

end Papers.arxiv_2205_02330
