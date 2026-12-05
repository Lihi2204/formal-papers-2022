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

public import Papers.arxiv_2205_11814.ExactPenalty
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Boundary Penalty Counterexample for Theorem 1 and Lemma 3

Explicit counterexample on a two-state, two-action, single-constraint CMDP (`counterexampleCMDP`)
parameterized over $\Theta = [0, 1]$ (`Set.Icc (0 : ℝ) 1`) demonstrating that the weak penalty
threshold $\kappa \ge \|\bar\lambda\|_\infty$ stated in Lemma 3
(`\label{exact_penalty_function_lemma2}`, `content/7_appendix.tex:138-161`) and Theorem 1
(`\label{exact-penalty}`, `content/4_methdology.tex:48-53`, `content/7_appendix.tex:164-169`) is
insufficient at the boundary $\kappa = \|\bar\lambda\|_\infty$.

## Main declarations

- `Papers.arxiv_2205_11814.counterexampleCMDP`: concrete 2-state, 2-action, 1-constraint CMDP.
- `Papers.arxiv_2205_11814.counterexamplePolicy`: Bernoulli policy family $\pi_\theta$ on
  $\Theta = [0, 1]$.
- `Papers.arxiv_2205_11814.counterexample_exact_penalty_boundary_failure`: proof that at
  $\bar\theta = 0$ with unique multiplier $\bar\lambda_0 = 1$ and boundary penalty
  $\kappa = \|\bar\lambda\|_\infty = 1$, the infeasible parameter $\widetilde\theta = 1$ is a
  global minimizer of the penalized objective in Problem (Q) over $\Theta = [0, 1]$, refuting the
  weak-inequality conclusion of Lemma 3 and Theorem 1.

## Source correspondence

Corresponds to `arXiv:2205.11814v1`:
- Section 4 (`content/4_methdology.tex:48-53`, Theorem 1):
  `counterexample_exact_penalty_boundary_failure`.
- Appendix Section 2 (`content/7_appendix.tex:138-169`, Lemma 3 and the unnumbered appendix
  restatement of Theorem 1): `counterexample_exact_penalty_boundary_failure`.
- See `README.md#formalization-notes` for discussion.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_11814

/-- Concrete two-state, two-action, single-constraint CMDP with discount factor $\gamma = 0$,
initial state `false`, safe action `false` (reward $0$, cost $0$), risky action `true`
(reward $1$, cost $1$), and cost limit $d_0 = 0$. -/
def counterexampleCMDP : CMDP Bool Bool 1 where
  P _ _ := PMF.pure true
  R s a _ := if !s && a then 1 else 0
  C _ s a _ := if !s && a then 1 else 0
  μ := PMF.pure false
  d _ := 0
  γ := 0
  hγ₀ := le_rfl
  hγ₁ := zero_lt_one

/-- Parameterized policy family $\pi_\theta$ on $\Theta = [0, 1]$ choosing action `true` with
probability $\mathrm{clamp}(\theta, 0, 1)$ and action `false` with complementary probability. -/
def counterexamplePolicy (θ : ℝ) (_ : Bool) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ ENNReal.ofReal (if b then max 0 (min θ 1) else 1 - max 0 (min θ 1)))
    (by
      have h0 : 0 ≤ max (0 : ℝ) (min θ 1) := le_max_left _ _
      have h1 : max (0 : ℝ) (min θ 1) ≤ 1 := max_le zero_le_one (min_le_right _ _)
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add h0 (sub_nonneg.mpr h1), add_sub_cancel, ENNReal.ofReal_one])

private lemma counterexamplePolicy_true_toReal {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (s : Bool) :
    (counterexamplePolicy θ s true).toReal = θ := by
  rw [counterexamplePolicy, PMF.ofFintype_apply]
  simp [min_eq_left hθ₁, hθ₀]

private lemma counterexamplePolicy_false_toReal {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (s : Bool) :
    (counterexamplePolicy θ s false).toReal = 1 - θ := by
  have h1 :
      (counterexamplePolicy θ s true).toReal + (counterexamplePolicy θ s false).toReal = 1 := by
    simpa [Fintype.sum_bool] using PMF.sum_toReal_eq_one (counterexamplePolicy θ s)
  rw [counterexamplePolicy_true_toReal hθ₀ hθ₁ s] at h1
  linarith

private lemma counterexample_valueFn_R (π : Bool → PMF Bool) :
    counterexampleCMDP.valueFn counterexampleCMDP.R π false = (π false true).toReal := by
  have hfix := congr_fun
    (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue counterexampleCMDP.P
      (counterexampleCMDP.expectedStepReward counterexampleCMDP.R)
      counterexampleCMDP.hγ₀ counterexampleCMDP.hγ₁ π) false
  rw [CMDP.valueFn_def]
  simp_rw [ProbabilityTheory.randPolicyBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def, CMDP.expectedStepReward_apply,
    Fintype.sum_bool] at hfix
  simpa [counterexampleCMDP, PMF.pure_apply] using hfix.symm

private lemma counterexample_valueFn_C (π : Bool → PMF Bool) :
    counterexampleCMDP.valueFn (counterexampleCMDP.C 0) π false = (π false true).toReal := by
  have hfix := congr_fun
    (ProbabilityTheory.randPolicyBellmanOp_randPolicyValue counterexampleCMDP.P
      (counterexampleCMDP.expectedStepReward (counterexampleCMDP.C 0))
      counterexampleCMDP.hγ₀ counterexampleCMDP.hγ₁ π) false
  rw [CMDP.valueFn_def]
  simp_rw [ProbabilityTheory.randPolicyBellmanOp_apply,
    ProbabilityTheory.bellmanActionVal_def, CMDP.expectedStepReward_apply,
    Fintype.sum_bool] at hfix
  simpa [counterexampleCMDP, PMF.pure_apply] using hfix.symm

private lemma counterexample_expectedReturn_R (π : Bool → PMF Bool) :
    counterexampleCMDP.expectedReturn counterexampleCMDP.R π = (π false true).toReal := by
  rw [CMDP.expectedReturn_def, Fintype.sum_bool, counterexample_valueFn_R]
  simp [counterexampleCMDP, PMF.pure_apply]

private lemma counterexample_expectedReturn_C (π : Bool → PMF Bool) :
    counterexampleCMDP.expectedReturn (counterexampleCMDP.C 0) π = (π false true).toReal := by
  rw [CMDP.expectedReturn_def, Fintype.sum_bool, counterexample_valueFn_C]
  simp [counterexampleCMDP, PMF.pure_apply]

private lemma counterexample_futureStateDist (π : Bool → PMF Bool) (s : Bool) :
    counterexampleCMDP.futureStateDist π s = if s = false then 1 else 0 := by
  have hflow := ProbabilityTheory.discountedStateDist_flow_eq counterexampleCMDP.P
    counterexampleCMDP.hγ₀ counterexampleCMDP.hγ₁
    (fun s' ↦ (counterexampleCMDP.μ s').toReal) π s
  rw [CMDP.futureStateDist_def, ProbabilityTheory.discountedStateDist_apply]
  simp only [counterexampleCMDP, sub_zero, zero_mul, add_zero, PMF.pure_apply] at hflow ⊢
  cases s <;> simpa using hflow

private lemma counterexample_advantage_R (π : Bool → PMF Bool) (a : Bool) :
    counterexampleCMDP.advantageFn counterexampleCMDP.R π false a =
      (if a then 1 else 0) - (π false true).toReal := by
  rw [CMDP.advantageFn_apply, ProbabilityTheory.randPolicyAdvantage_eq_bellmanActionVal_sub,
    ProbabilityTheory.bellmanActionVal_def, CMDP.expectedStepReward_apply,
    Fintype.sum_bool, ← CMDP.valueFn_def, counterexample_valueFn_R]
  cases a <;> simp [counterexampleCMDP, PMF.pure_apply, zero_mul, add_zero]

private lemma counterexample_advantage_C (π : Bool → PMF Bool) (a : Bool) :
    counterexampleCMDP.advantageFn (counterexampleCMDP.C 0) π false a =
      (if a then 1 else 0) - (π false true).toReal := by
  rw [CMDP.advantageFn_apply, ProbabilityTheory.randPolicyAdvantage_eq_bellmanActionVal_sub,
    ProbabilityTheory.bellmanActionVal_def, CMDP.expectedStepReward_apply,
    Fintype.sum_bool, ← CMDP.valueFn_def, counterexample_valueFn_C]
  cases a <;> simp [counterexampleCMDP, PMF.pure_apply, zero_mul, add_zero]

private lemma counterexample_paramRewardLoss {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    counterexampleCMDP.paramRewardLoss (counterexamplePolicy (1 / 2)) (counterexamplePolicy θ) =
      1 / 2 - θ := by
  rw [CMDP.paramRewardLoss_def, CMDP.stateDistParamRewardLoss_def, Fintype.sum_bool]
  simp only [counterexample_futureStateDist, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    zero_mul, one_mul, Fintype.sum_bool, CMDP.importanceRatio_apply, counterexample_advantage_R]
  rw [counterexamplePolicy_true_toReal (by norm_num) (by norm_num),
    counterexamplePolicy_false_toReal (by norm_num) (by norm_num),
    counterexamplePolicy_true_toReal hθ₀ hθ₁,
    counterexamplePolicy_false_toReal hθ₀ hθ₁]
  ring

private lemma counterexample_paramCostConstraint {θ : ℝ} (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) :
    counterexampleCMDP.paramCostConstraint (counterexamplePolicy (1 / 2))
      (counterexamplePolicy θ) 0 = θ := by
  rw [CMDP.paramCostConstraint_def, CMDP.stateDistParamCostConstraint_def, Fintype.sum_bool]
  simp only [counterexample_futureStateDist, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
    zero_mul, one_mul, Fintype.sum_bool, CMDP.importanceRatio_apply, counterexample_advantage_C,
    counterexample_expectedReturn_C]
  rw [counterexamplePolicy_true_toReal (by norm_num) (by norm_num),
    counterexamplePolicy_false_toReal (by norm_num) (by norm_num),
    counterexamplePolicy_true_toReal hθ₀ hθ₁,
    counterexamplePolicy_false_toReal hθ₀ hθ₁]
  simp only [counterexampleCMDP, sub_zero, one_mul]
  ring

/-- **Boundary Counterexample to Lemma 3 and Theorem 1 at $\kappa = \|\bar\lambda\|_\infty$**:
on `counterexampleCMDP` with parameter space $\Theta = [0, 1]$ (`Set.Icc (0 : ℝ) 1`), reference
policy $\pi_{1/2}$, and $\kappa = 1$:
1. $\bar\theta = 0$ is the unique constrained optimum of `\eqref{cppo2}` and satisfies the KKT
   saddle condition with unique multiplier $\bar\lambda_0 = 1$ ($\|\bar\lambda\|_\infty = 1$).
2. At $\kappa = \|\bar\lambda\|_\infty = 1$, $\widetilde\theta = 1 \in [0, 1]$ is a global minimizer
   of the penalized objective `\eqref{cppo3}` over $\Theta = [0, 1]$.
3. However, $\widetilde\theta = 1$ violates the constraint $\mathcal{L}_{C_0}(1) = 1 > 0$ and is
   neither feasible nor optimal for `\eqref{cppo2}`. -/
theorem counterexample_exact_penalty_boundary_failure :
    let Θ := Set.Icc (0 : ℝ) 1
    let f : Θ → ℝ := fun θ ↦
      counterexampleCMDP.paramRewardLoss (counterexamplePolicy (1 / 2))
        (counterexamplePolicy θ.1)
    let g : Fin 1 → Θ → ℝ := fun i θ ↦
      counterexampleCMDP.paramCostConstraint (counterexamplePolicy (1 / 2))
        (counterexamplePolicy θ.1) i
    let θBar : Θ := ⟨0, by norm_num, by norm_num⟩
    let θTilde : Θ := ⟨1, by norm_num, by norm_num⟩
    let lamBar : Fin 1 → ℝ := fun _ ↦ 1
    IsKKTSaddlePoint f g θBar lamBar ∧
      IsPenalizedMinimizer f g 1 θTilde ∧
      ¬ IsConstrainedFeasible g θTilde ∧
      ¬ IsConstrainedOptimal f g θTilde := by
  intro Θ f g θBar θTilde lamBar
  have hf_val : ∀ θ : Θ, f θ = 1 / 2 - θ.1 :=
    fun θ ↦ counterexample_paramRewardLoss θ.2.1 θ.2.2
  have hg_val : ∀ θ : Θ, g 0 θ = θ.1 :=
    fun θ ↦ counterexample_paramCostConstraint θ.2.1 θ.2.2
  rw [isKKTSaddlePoint_iff, isConstrainedFeasible_iff, isPenalizedMinimizer_iff]
  refine ⟨⟨fun i ↦ ?_, fun _ ↦ zero_le_one, fun i ↦ ?_, fun θ ↦ ?_⟩, ?_, ?_, ?_⟩
  · fin_cases i; simp [hg_val, θBar]
  · fin_cases i; simp [hg_val, θBar]
  · simp only [Fin.sum_univ_one, hf_val, hg_val, θBar, lamBar]
    linarith
  · intro θ
    simp only [Fin.sum_univ_one, hf_val, hg_val, θTilde]
    have hmax1 : max (0 : ℝ) 1 = 1 := max_eq_right zero_le_one
    have hmaxθ : max (0 : ℝ) θ.1 = θ.1 := max_eq_right θ.2.1
    linarith
  · intro hfeas
    rw [isConstrainedFeasible_iff] at hfeas
    have h0 := hfeas 0
    simp only [hg_val, θTilde] at h0
    linarith
  · intro hopt
    rw [isConstrainedOptimal_iff, isConstrainedFeasible_iff] at hopt
    have h0 := hopt.1 0
    simp only [hg_val, θTilde] at h0
    linarith

end Papers.arxiv_2205_11814

end
end
