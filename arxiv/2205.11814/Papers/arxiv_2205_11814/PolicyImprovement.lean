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

public import Papers.arxiv_2205_11814.Defs

/-!
# Performance Difference Lemma, Proposition 1, and Importance-Sampling Reformulation

Formalization of Lemma 1, Proposition 1, and the importance-sampling equivalence between
problems `\eqref{cppo1}`
and `\eqref{cppo2}` in `arXiv:2205.11814v1`.

## Main declarations

- `Papers.arxiv_2205_11814.CMDP.expectedReturn_sub_eq_surrogateAdvantage`:
  transition-dependent Performance Difference Lemma (Lemma 1).
- `Papers.arxiv_2205_11814.CMDP.expectedReturn_eq_add_surrogateAdvantage`,
  `Papers.arxiv_2205_11814.CMDP.expectedReturn_R_eq_add_surrogateAdvantageObj`,
  `Papers.arxiv_2205_11814.CMDP.expectedReturn_C_eq_surrogateCostConstraint`:
  exact return and cost decompositions around reference policy $\pi_k$.
- `Papers.arxiv_2205_11814.CMDP.isSurrogateFeasible_iff_isFeasiblePolicy`,
  `Papers.arxiv_2205_11814.CMDP.isSurrogateOptimal_iff_isOptimalSafePolicy`,
  `Papers.arxiv_2205_11814.CMDP.proposition1_monotonic_improvement_and_safety`:
  Proposition 1 establishing exact equivalence of `\eqref{cppo1}` with the CMDP safe policy
  problem, monotonic return improvement, and hard constraint satisfaction.
- `Papers.arxiv_2205_11814.CMDP.paramRewardLoss_eq_neg_surrogateAdvantageObj`,
  `Papers.arxiv_2205_11814.CMDP.paramCostConstraint_eq_mul_surrogateCostConstraint_sub`,
  `Papers.arxiv_2205_11814.CMDP.paramCostConstraint_nonpos_iff_isSurrogateFeasible`:
  importance-sampling equivalence between problems `\eqref{cppo1}` and `\eqref{cppo2}`.

## Source correspondence

Corresponds to `arXiv:2205.11814v1`:
- Section 4 (`content/4_methdology.tex:3-31`, Equations `\eqref{cppo1}`–`\eqref{cppo2}` and
  Proposition 1): `CMDP.isSurrogateFeasible_iff_isFeasiblePolicy`,
  `CMDP.isSurrogateOptimal_iff_isOptimalSafePolicy`,
  `CMDP.proposition1_monotonic_improvement_and_safety`,
  `CMDP.paramRewardLoss_eq_neg_surrogateAdvantageObj`,
  `CMDP.paramCostConstraint_eq_mul_surrogateCostConstraint_sub`,
  `CMDP.paramCostConstraint_nonpos_iff_isSurrogateFeasible`.
- Appendix Section 1 (`content/7_appendix.tex:6-84`, Lemma `\ref{performance_lemma}` and
  Proposition `\ref{appendixP1}` / `\ref{th:appendix1}`):
  `CMDP.expectedReturn_sub_eq_surrogateAdvantage`,
  `CMDP.expectedReturn_eq_add_surrogateAdvantage`,
  `CMDP.expectedReturn_R_eq_add_surrogateAdvantageObj`,
  `CMDP.expectedReturn_C_eq_surrogateCostConstraint`.

## Formalization Notes

None.
-/

public section
noncomputable section
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2205_11814

namespace CMDP

section Lemma1AndProposition1
variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : CMDP S A m)

/-- **Lemma 1**: for any transition-dependent function
$f : S \times A \times S \to \mathbb{R}$ and any two randomized stationary policies $\pi, \pi'$,
$$J_f(\pi') - J_f(\pi) = \frac{1}{1 - \gamma} \sum_{s \in S} d^{\pi'}(s)
  \sum_{a \in A} \pi'(a \mid s)\,A_f^\pi(s, a).$$ -/
theorem expectedReturn_sub_eq_surrogateAdvantage (f : S → A → S → ℝ) (π π' : S → PMF A) :
    M.expectedReturn f π' - M.expectedReturn f π =
      (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π' s *
        ∑ a : A, (π' s a).toReal * M.advantageFn f π s a := by
  simp only [expectedReturn_def, valueFn_def, advantageFn_def, futureStateDist_def,
    ← Finset.sum_sub_distrib, ← mul_sub]
  exact ProbabilityTheory.sum_mul_randPolicyValue_sub_eq_sum_discountedStateDist_advantage
    M.P (M.expectedStepReward f) M.hγ₀ M.hγ₁ (fun s ↦ (M.μ s).toReal) π π'

/-- Additive performance-difference identity
$J_f(\pi') = J_f(\pi) + (1 - \gamma)^{-1}\mathbb{E}_{s \sim d^{\pi'}, a \sim \pi'}[A_f^\pi(s, a)]$.
-/
theorem expectedReturn_eq_add_surrogateAdvantage (f : S → A → S → ℝ) (π π' : S → PMF A) :
    M.expectedReturn f π' = M.expectedReturn f π +
      (1 - M.γ)⁻¹ * ∑ s : S, M.futureStateDist π' s *
        ∑ a : A, (π' s a).toReal * M.advantageFn f π s a := by
  linarith [M.expectedReturn_sub_eq_surrogateAdvantage f π π']

/-- Reward return identity $J_R(\pi) = J_R(\pi_k) + (1 - \gamma)^{-1}\,
\mathbb{E}_{s \sim d^\pi, a \sim \pi}[A_R^{\pi_k}(s, a)]$ (`content/7_appendix.tex:69`). -/
theorem expectedReturn_R_eq_add_surrogateAdvantageObj (πk π : S → PMF A) :
    M.expectedReturn M.R π =
      M.expectedReturn M.R πk + (1 - M.γ)⁻¹ * M.surrogateAdvantageObj πk π := by
  rw [surrogateAdvantageObj_def]
  exact M.expectedReturn_eq_add_surrogateAdvantage M.R πk π

/-- Cost return identity $J_{C_i}(\pi) = J_{C_i}(\pi_k) + (1 - \gamma)^{-1}\,
\mathbb{E}_{s \sim d^\pi, a \sim \pi}[A_{C_i}^{\pi_k}(s, a)]$ (`content/7_appendix.tex:72`). -/
theorem expectedReturn_C_eq_surrogateCostConstraint (πk π : S → PMF A) (i : Fin m) :
    M.expectedReturn (M.C i) π = M.surrogateCostConstraint πk π i := by
  rw [surrogateCostConstraint_def]
  exact M.expectedReturn_eq_add_surrogateAdvantage (M.C i) πk π

/-- A policy $\pi$ satisfies the surrogate cost constraints `\eqref{cppo1}` relative to $\pi_k$
if and only if $\pi \in \Pi_C$ satisfies the true CMDP cost constraints $J_{C_i}(\pi) \le d_i$. -/
theorem isSurrogateFeasible_iff_isFeasiblePolicy (πk π : S → PMF A) :
    M.IsSurrogateFeasible πk π ↔ M.IsFeasiblePolicy π := by
  simp only [isSurrogateFeasible_iff, isFeasiblePolicy_iff,
    M.expectedReturn_C_eq_surrogateCostConstraint πk π]

/-- Self-evaluation of the surrogate advantage objective at $\pi_k$ vanishes:
$\mathbb{E}_{s \sim d^{\pi_k}, a \sim \pi_k}[A_R^{\pi_k}(s, a)] = 0$. -/
@[simp] theorem surrogateAdvantageObj_self (πk : S → PMF A) :
    M.surrogateAdvantageObj πk πk = 0 := by
  rw [surrogateAdvantageObj_def]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [advantageFn_def, ProbabilityTheory.sum_randPolicyAdvantage_eq_zero, mul_zero]

/-- **Proposition 1 (Problem Equivalence, `\label{appendixP1}` / `\label{th:appendix1}`)**:
solving the surrogate problem `\eqref{cppo1}` around any reference policy $\pi_k$ is equivalent to
solving the original CMDP safe policy optimization problem $\max_{\pi \in \Pi_C} J_R(\pi)$. -/
theorem isSurrogateOptimal_iff_isOptimalSafePolicy (πk πNext : S → PMF A) :
    M.IsSurrogateOptimal πk πNext ↔ M.IsOptimalSafePolicy πNext := by
  have hpos : 0 < (1 - M.γ)⁻¹ := inv_pos.mpr (sub_pos.mpr M.hγ₁)
  simp only [isSurrogateOptimal_iff, isOptimalSafePolicy_iff,
    M.isSurrogateFeasible_iff_isFeasiblePolicy πk]
  refine and_congr_right fun _ ↦ ?_
  refine forall₂_congr fun π _ ↦ ?_
  rw [M.expectedReturn_R_eq_add_surrogateAdvantageObj πk π,
    M.expectedReturn_R_eq_add_surrogateAdvantageObj πk πNext]
  constructor
  · intro h
    exact add_le_add_right (mul_le_mul_of_nonneg_left h hpos.le) _
  · intro h
    exact (mul_le_mul_iff_right₀ hpos).mp (add_le_add_iff_left _ |>.mp h)

/-- **Proposition 1 (Monotonic Return Improvement & Hard Constraint Satisfaction)**:
if the current policy $\pi_k$ is feasible ($\pi_k \in \Pi_C$) and $\pi_{k+1}$ is an optimal
solution to `\eqref{cppo1}` (or any surrogate-feasible policy improving the surrogate advantage),
then $J_R(\pi_{k+1}) \ge J_R(\pi_k)$ and $\pi_{k+1} \in \Pi_C$. -/
theorem proposition1_monotonic_improvement_and_safety {πk πNext : S → PMF A}
    (hk : M.IsFeasiblePolicy πk) (hopt : M.IsSurrogateOptimal πk πNext) :
    M.expectedReturn M.R πk ≤ M.expectedReturn M.R πNext ∧ M.IsFeasiblePolicy πNext := by
  have hsafe := (M.isOptimalSafePolicy_iff πNext).mp
    ((M.isSurrogateOptimal_iff_isOptimalSafePolicy πk πNext).mp hopt)
  exact ⟨hsafe.2 πk hk, hsafe.1⟩

end Lemma1AndProposition1

/-! ### Importance-Sampling Equivalence Between `\eqref{cppo1}` and `\eqref{cppo2}` -/

section ImportanceSampling
variable {S A : Type*} [Fintype S] [Fintype A] {m : ℕ} (M : CMDP S A m)

omit [Fintype S] in
private lemma sum_pi_mul_importanceRatio_eq (πk π : S → PMF A)
    (hac : ∀ s a, πk s a = 0 → π s a = 0) (g : S → A → ℝ) (s : S) :
    ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * g s a) =
      ∑ a : A, (π s a).toReal * g s a := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [importanceRatio_apply, ← mul_assoc]
  by_cases hpa : πk s a = 0
  · have hp'a : π s a = 0 := hac s a hpa
    simp [hpa, hp'a]
  · have hpa_real : (πk s a).toReal ≠ 0 :=
      ENNReal.toReal_ne_zero.mpr ⟨hpa, (πk s).apply_ne_top a⟩
    rw [mul_div_cancel₀ _ hpa_real]

/-- Under support containment $\pi_k(a \mid s) = 0 \implies \pi(a \mid s) = 0$, the
importance-sampled reward objective in `\eqref{cppo2}` equals
$-\mathbb{E}_{s \sim d^\pi, a \sim \pi}[A_R^{\pi_k}(s, a)]$. -/
theorem paramRewardLoss_eq_neg_surrogateAdvantageObj {πk π : S → PMF A}
    (hac : ∀ s a, πk s a = 0 → π s a = 0) :
    M.paramRewardLoss πk π = -M.surrogateAdvantageObj πk π := by
  rw [paramRewardLoss_def, stateDistParamRewardLoss_def, surrogateAdvantageObj_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← mul_neg]
  congr 1
  have hneg : ∀ a : A, (πk s a).toReal * (-importanceRatio π πk s a * M.advantageFn M.R πk s a) =
      -((πk s a).toReal * (importanceRatio π πk s a * M.advantageFn M.R πk s a)) :=
    fun a ↦ by ring
  simp_rw [hneg]
  rw [Finset.sum_neg_distrib, sum_pi_mul_importanceRatio_eq πk π hac]

/-- Under support containment $\pi_k(a \mid s) = 0 \implies \pi(a \mid s) = 0$, the
importance-sampled cost constraint $\mathcal{L}_{C_i}(\pi)$ in `\eqref{cppo2}` equals
$(1 - \gamma)\bigl(\mathrm{surrogateCostConstraint}(\pi_k, \pi, i) - d_i\bigr)$. -/
theorem paramCostConstraint_eq_mul_surrogateCostConstraint_sub {πk π : S → PMF A}
    (hac : ∀ s a, πk s a = 0 → π s a = 0) (i : Fin m) :
    M.paramCostConstraint πk π i =
      (1 - M.γ) * (M.surrogateCostConstraint πk π i - M.d i) := by
  have hne : 1 - M.γ ≠ 0 := sub_ne_zero.mpr M.hγ₁.ne'
  rw [paramCostConstraint_def, stateDistParamCostConstraint_def, surrogateCostConstraint_def]
  have hsum : ∑ s : S, M.futureStateDist π s *
      ∑ a : A, (πk s a).toReal * (importanceRatio π πk s a * M.advantageFn (M.C i) πk s a) =
      ∑ s : S, M.futureStateDist π s *
        ∑ a : A, (π s a).toReal * M.advantageFn (M.C i) πk s a :=
    Finset.sum_congr rfl fun s _ ↦ by
      rw [sum_pi_mul_importanceRatio_eq πk π hac]
  rw [hsum]
  field_simp [hne]
  ring

/-- Feasibility equivalence between `\eqref{cppo2}` ($\mathcal{L}_{C_i}(\pi) \le 0$ for all $i$)
and `\eqref{cppo1}` ($\mathrm{surrogateCostConstraint}(\pi_k, \pi, i) \le d_i$ for all $i$). -/
theorem paramCostConstraint_nonpos_iff_isSurrogateFeasible {πk π : S → PMF A}
    (hac : ∀ s a, πk s a = 0 → π s a = 0) :
    (∀ i : Fin m, M.paramCostConstraint πk π i ≤ 0) ↔ M.IsSurrogateFeasible πk π := by
  have hpos : 0 < 1 - M.γ := sub_pos.mpr M.hγ₁
  rw [isSurrogateFeasible_iff]
  refine forall_congr' fun i ↦ ?_
  rw [M.paramCostConstraint_eq_mul_surrogateCostConstraint_sub hac i]
  constructor
  · intro h
    have hsub : M.surrogateCostConstraint πk π i - M.d i ≤ 0 :=
      nonpos_of_mul_nonpos_right h hpos
    linarith
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)

end ImportanceSampling

end CMDP

end Papers.arxiv_2205_11814

end
end
