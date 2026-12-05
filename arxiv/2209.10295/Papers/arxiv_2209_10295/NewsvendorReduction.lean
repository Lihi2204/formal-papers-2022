module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Joosten, Karl-Heinz Küfer, "Hidden
   Symmetries and Model Reduction in Markov Decision Processes: Explained and Applied to the
   Multi-period Newsvendor Problem", arXiv:2209.10295, https://arxiv.org/abs/2209.10295.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10295.HiddenSymmetry
public import Papers.arxiv_2209_10295.NewsvendorModel

/-!
# Hidden-Symmetry Reduction of the Multi-Period Newsvendor MDP

Formalization of the six-step model-reduction procedure for the infinite-horizon multi-period
newsvendor Markov decision process (`newsvendorMDP P`) at zero discount factor $\gamma = 0$ under
standard Lean axioms:
1. deterministic-case optimal selector $d^*_{\mathrm{det}}(s_t) = F_t$;
2. policy-invariant reward shaping $R'_t(a, d) = R_t(a, d) - R_t(F_t, d)$ and equality of optimal
   policy sets $\Pi_*(\mathcal{M}) = \Pi_*(\mathcal{M}')$;
3. action relabeling $g_{s_t}(a) = a - F_t$ onto the time-independent action space
   $\mathbb{Z}_\delta$ and MDP equivalence between $\mathcal{M}$ and $\mathcal{M}''$;
4. shift-invariance of the relabeled transition dynamics $p''$ under i.i.d. demand deviations,
   inducing a simple visible symmetry on $\mathcal{M}''$ and a hidden symmetry of $\mathcal{M}$;
5. single-state quotient MDP $\overline{\mathcal{M}''}$ over $\mathbb{Z}_\delta$;
6. injective pullback $\Lambda$ of optimal policies (and deterministic selectors) from
   $\overline{\mathcal{M}''}$ to $\mathcal{M}$, nonemptiness of optimal policy sets, and a
   worked three-day numerical instantiation.

## Main declarations

- `Papers.arxiv_2209_10295.NewsvendorParams.deterministicOptSelector`,
  `Papers.arxiv_2209_10295.NewsvendorParams.deterministicOptPolicy`,
  `Papers.arxiv_2209_10295.NewsvendorParams.isAdmissiblePolicy_deterministicOptPolicy`,
  `Papers.arxiv_2209_10295.NewsvendorParams.
    isOptimalPolicy_deterministicOptPolicy_of_deterministic`:
  deterministic-case order selector $d^*_{\mathrm{det}}(t) = F_t$, induced stationary policy,
  admissibility when $0 \in \mathbb{Z}_\delta$, and optimality when $\delta_t \equiv 0$.
- `Papers.arxiv_2209_10295.NewsvendorParams.shapedRewardWithOffset`,
  `Papers.arxiv_2209_10295.NewsvendorParams.shapedNewsvendorReward`,
  `Papers.arxiv_2209_10295.shapedNewsvendorMDP`,
  `Papers.arxiv_2209_10295.sameTransitionStructure_shapedNewsvendorMDP`,
  `Papers.arxiv_2209_10295.isOptimalPolicy_shapedNewsvendorMDP_iff`,
  `Papers.arxiv_2209_10295.isPolicyInvariantShaping_shapedNewsvendorMDP`: reward shaping centered
  at $F_t$ and invariance of the optimal policy set at $\gamma = 0$.
- `Papers.arxiv_2209_10295.relabeledNewsvendorMDP`,
  `Papers.arxiv_2209_10295.newsvendorActionRelabeling`,
  `Papers.arxiv_2209_10295.mdpEquivalence_relabeledNewsvendorMDP`: action relabeling onto
  $\mathbb{Z}_\delta$ and MDP equivalence between `newsvendorMDP P` and `relabeledNewsvendorMDP`.
- `Papers.arxiv_2209_10295.relabeledNewsvendorMDP_dyn_shift_invariant`,
  `Papers.arxiv_2209_10295.relabeledNewsvendorVisibleSymmetry`,
  `Papers.arxiv_2209_10295.relabeledNewsvendorVisibleSymmetry_isSimple`,
  `Papers.arxiv_2209_10295.newsvendorHiddenSymmetry`: time-shift invariance of $p''$ under i.i.d.
  deviations, simple visible symmetry of $\mathcal{M}''$, and hidden symmetry of $\mathcal{M}$.
- `Papers.arxiv_2209_10295.newsvendorQuotientMDP`,
  `Papers.arxiv_2209_10295.newsvendorQuotientStateEquiv`: single-state quotient MDP
  $\overline{\mathcal{M}''}$ and explicit singleton equivalence `Quotient stateRel ≃ Unit`.
- `Papers.arxiv_2209_10295.newsvendorPullbackPolicy`,
  `Papers.arxiv_2209_10295.isOptimalPolicy_newsvendorPullbackPolicy`,
  `Papers.arxiv_2209_10295.newsvendorPullbackPolicy_injOn`,
  `Papers.arxiv_2209_10295.newsvendorPullbackDeterministic`,
  `Papers.arxiv_2209_10295.exists_optimalPolicy_newsvendorQuotientMDP`,
  `Papers.arxiv_2209_10295.exists_optimalPolicy_newsvendorMDP`: policy pullback $\Lambda$,
  optimality preservation, injectivity, deterministic pullback, and nonemptiness of optimal
  policy sets.
- `Papers.arxiv_2209_10295.exampleNewsvendorParams`,
  `Papers.arxiv_2209_10295.exampleNewsvendorParams_pullback_optimal`: worked instance with
  $F_0 = 10$, $F_1 = 20$, $F_2 = 15$, $\mathbb{Z}_\delta = \{-1, 0, 1\}$, $C_p = 5$, and
  $C_s = 7$, verifying shaped rewards, 1-state quotient reduction, and the optimal order policy
  $d^*(t) = F_t - 1$.

## Source correspondence

Corresponds to `sn-article.tex`
(`\label{subsection - applying the procedure}`, lines 759--1036 of `arXiv:2209.10295`):
- Step 1 (lines 783--796):
  `Papers.arxiv_2209_10295.NewsvendorParams.deterministicOptSelector`,
  `Papers.arxiv_2209_10295.NewsvendorParams.deterministicOptPolicy`,
  `Papers.arxiv_2209_10295.NewsvendorParams.isAdmissiblePolicy_deterministicOptPolicy`,
  `Papers.arxiv_2209_10295.NewsvendorParams.
    isOptimalPolicy_deterministicOptPolicy_of_deterministic`.
- Step 2 and Lemma (lines 797--852):
  `Papers.arxiv_2209_10295.NewsvendorParams.shapedRewardWithOffset`,
  `Papers.arxiv_2209_10295.NewsvendorParams.shapedNewsvendorReward`,
  `Papers.arxiv_2209_10295.shapedNewsvendorMDP`,
  `Papers.arxiv_2209_10295.sameTransitionStructure_shapedNewsvendorMDP`,
  `Papers.arxiv_2209_10295.isOptimalPolicy_shapedNewsvendorMDP_iff`,
  `Papers.arxiv_2209_10295.isPolicyInvariantShaping_shapedNewsvendorMDP`.
- Step 3 (lines 880--909):
  `Papers.arxiv_2209_10295.relabeledNewsvendorMDP`,
  `Papers.arxiv_2209_10295.newsvendorActionRelabeling`,
  `Papers.arxiv_2209_10295.mdpEquivalence_relabeledNewsvendorMDP`.
- Step 4 and `\label{lemma -- p'' ist immer gleich unabhaenging vom state}` (lines 924--976):
  `Papers.arxiv_2209_10295.relabeledNewsvendorMDP_dyn_shift_invariant`,
  `Papers.arxiv_2209_10295.relabeledNewsvendorVisibleSymmetry`,
  `Papers.arxiv_2209_10295.relabeledNewsvendorVisibleSymmetry_isSimple`,
  `Papers.arxiv_2209_10295.newsvendorHiddenSymmetry`.
- Step 5 (lines 978--991):
  `Papers.arxiv_2209_10295.newsvendorQuotientMDP`,
  `Papers.arxiv_2209_10295.newsvendorQuotientStateEquiv`.
- Step 6 (lines 1005--1024):
  `Papers.arxiv_2209_10295.newsvendorPullbackPolicy`,
  `Papers.arxiv_2209_10295.isOptimalPolicy_newsvendorPullbackPolicy`,
  `Papers.arxiv_2209_10295.newsvendorPullbackPolicy_injOn`,
  `Papers.arxiv_2209_10295.newsvendorPullbackDeterministic`,
  `Papers.arxiv_2209_10295.exists_optimalPolicy_newsvendorQuotientMDP`,
  `Papers.arxiv_2209_10295.exists_optimalPolicy_newsvendorMDP`.
- Examples `\label{example - 1 reward shaping step}`,
  and quotient example (lines 854--877, 910--919, 992--1001):
  `Papers.arxiv_2209_10295.exampleNewsvendorParams`,
  `Papers.arxiv_2209_10295.exampleNewsvendorParams_shapedReward_values`,
  `Papers.arxiv_2209_10295.exampleNewsvendorParams_relabeled_expectedReward`,
  `Papers.arxiv_2209_10295.exampleNewsvendorParams_quotient_optimal`,
  `Papers.arxiv_2209_10295.exampleNewsvendorParams_pullback_optimal`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.CountableMDP Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10295

section DeterministicSolution

namespace NewsvendorParams

variable (P : NewsvendorParams)

/-- Deterministic-case optimal action selector $d^*_{\mathrm{det}}(s_t) = F_t$ ordering the exact
demand forecast on each day $t \in \mathbb{N}$. -/
@[expose]
def deterministicOptSelector (t : ℕ) : ℤ :=
  P.forecast t

/-- Definitional unfolding of `NewsvendorParams.deterministicOptSelector`. -/
lemma deterministicOptSelector_def (t : ℕ) :
    P.deterministicOptSelector t = P.forecast t := rfl

/-- Evaluation formula for `NewsvendorParams.deterministicOptSelector`. -/
@[simp, grind =]
lemma deterministicOptSelector_apply (t : ℕ) :
    P.deterministicOptSelector t = P.forecast t := rfl

/-- Deterministic stationary policy induced by `P.deterministicOptSelector`. -/
@[expose]
def deterministicOptPolicy : ℕ → PMF ℤ :=
  deterministicPolicy P.deterministicOptSelector

/-- Definitional unfolding of `NewsvendorParams.deterministicOptPolicy`. -/
lemma deterministicOptPolicy_def :
    P.deterministicOptPolicy = deterministicPolicy P.deterministicOptSelector := rfl

/-- Evaluation formula for `NewsvendorParams.deterministicOptPolicy`. -/
@[simp, grind =]
lemma deterministicOptPolicy_apply (t : ℕ) :
    P.deterministicOptPolicy t = PMF.pure (P.forecast t) :=
  deterministicPolicy_apply P.deterministicOptSelector t

/-- When $0 \in \mathbb{Z}_\delta$, the forecast $F_t$ is an admissible order on every day $t$. -/
lemma deterministicOptSelector_mem_admissibleOrders (h0 : (0 : ℤ) ∈ P.devSupport) (t : ℕ) :
    P.deterministicOptSelector t ∈ P.admissibleOrders t := by
  simpa [deterministicOptSelector_apply] using P.forecast_add_mem_admissibleOrders t h0

/-- When $0 \in \mathbb{Z}_\delta$, `P.deterministicOptPolicy` is an admissible stationary policy
for `newsvendorMDP P`. -/
theorem isAdmissiblePolicy_deterministicOptPolicy (h0 : (0 : ℤ) ∈ P.devSupport) :
    (newsvendorMDP P).IsAdmissiblePolicy P.deterministicOptPolicy :=
  (isAdmissiblePolicy_deterministicPolicy_iff (M := newsvendorMDP P)).mpr
    (P.deterministicOptSelector_mem_admissibleOrders h0)

/-- If all demand deviations are deterministically zero (`P.devPMF = fun _ ↦ PMF.pure 0`), then
`0 ∈ P.devSupport`. -/
lemma zero_mem_devSupport_of_devPMF_eq_pure_zero (hdet : P.devPMF = fun _ ↦ PMF.pure 0) :
    (0 : ℤ) ∈ P.devSupport := by
  refine P.devPMF_support 0 0 ?_
  rw [hdet]
  simp

private lemma valueFn_zero_discount_of_deterministic {π : ℕ → PMF ℤ}
    (hπ : (newsvendorMDP P).IsAdmissiblePolicy π)
    (hdet : P.devPMF = fun _ ↦ PMF.pure 0) (t : ℕ) :
    (newsvendorMDP P).valueFn 0 π t =
      ∑ a ∈ P.admissibleOrders t, (π t a).toReal * P.dailyProfitReward t a 0 := by
  have h0 : (0 : ℤ) ∈ P.devSupport := P.zero_mem_devSupport_of_devPMF_eq_pure_zero hdet
  rw [newsvendorMDP_valueFn_zero_discount P hπ t]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp [hdet]
  · intro d _ hd0
    simp [hdet, PMF.pure_apply, hd0]
  · intro hnot
    exact absurd h0 hnot

/-- In the deterministic case ($\delta_t \equiv 0$ for all $t \in \mathbb{N}$), ordering the
forecast $F_t$ via `P.deterministicOptPolicy` is optimal at discount factor $\gamma = 0$. -/
theorem isOptimalPolicy_deterministicOptPolicy_of_deterministic
    (hdet : P.devPMF = fun _ ↦ PMF.pure 0) :
    (newsvendorMDP P).IsOptimalPolicy 0 P.deterministicOptPolicy := by
  have h0 : (0 : ℤ) ∈ P.devSupport := P.zero_mem_devSupport_of_devPMF_eq_pure_zero hdet
  have hadm : (newsvendorMDP P).IsAdmissiblePolicy P.deterministicOptPolicy :=
    P.isAdmissiblePolicy_deterministicOptPolicy h0
  have hdet_val : ∀ t : ℕ,
      (newsvendorMDP P).valueFn 0 P.deterministicOptPolicy t =
        P.dailyProfitReward t (P.forecast t) 0 := fun t ↦ by
    rw [P.valueFn_zero_discount_of_deterministic hadm hdet t,
      Finset.sum_eq_single (P.forecast t)]
    · simp
    · intro a _ hne
      simp [hne]
    · intro hnot
      exact absurd (P.deterministicOptSelector_mem_admissibleOrders h0 t) hnot
  have hle : ∀ (π : ℕ → PMF ℤ) (hπ : (newsvendorMDP P).IsAdmissiblePolicy π) (t : ℕ),
      (newsvendorMDP P).valueFn 0 π t ≤ (newsvendorMDP P).valueFn 0 P.deterministicOptPolicy t := by
    intro π hπ t
    have hsum_one : ∑ a ∈ P.admissibleOrders t, (π t a).toReal = 1 := by
      simpa only [newsvendorMDP_admissible] using hπ.sum_toReal_eq_one t
    rw [P.valueFn_zero_discount_of_deterministic hπ hdet t, hdet_val t]
    calc
      ∑ a ∈ P.admissibleOrders t, (π t a).toReal * P.dailyProfitReward t a 0
        ≤ ∑ a ∈ P.admissibleOrders t,
            (π t a).toReal * P.dailyProfitReward t (P.forecast t) 0 :=
          Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (P.dailyProfitReward_zero_le_forecast t a)
              ENNReal.toReal_nonneg
      _ = (∑ a ∈ P.admissibleOrders t, (π t a).toReal) *
            P.dailyProfitReward t (P.forecast t) 0 := (Finset.sum_mul _ _ _).symm
      _ = P.dailyProfitReward t (P.forecast t) 0 := by rw [hsum_one, one_mul]
  rw [isOptimalPolicy_iff]
  refine ⟨hadm, fun t ↦
    le_antisymm ((newsvendorMDP P).valueFn_le_optValueFn le_rfl zero_lt_one hadm t) ?_⟩
  rw [optValueFn_def]
  refine csSup_le ⟨_, ⟨⟨P.deterministicOptPolicy, hadm⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨π, hπ⟩, rfl⟩
  exact hle π hπ t

end NewsvendorParams

end DeterministicSolution

section RewardShaping

namespace NewsvendorParams

variable (P : NewsvendorParams)

/-- Centered reward function $\mathrm{rew}_t(a, d) - \mathrm{rew}_t(x + F_t, d)$ relative to a
reference offset $x \in \mathbb{Z}$. -/
@[expose]
def shapedRewardWithOffset (rew : ℕ → ℤ → ℤ → ℝ) (x : ℤ) (t : ℕ) (a d : ℤ) : ℝ :=
  rew t a d - rew t (x + P.forecast t) d

/-- Definitional unfolding of `NewsvendorParams.shapedRewardWithOffset`. -/
lemma shapedRewardWithOffset_def (rew : ℕ → ℤ → ℤ → ℝ) (x : ℤ) (t : ℕ) (a d : ℤ) :
    P.shapedRewardWithOffset rew x t a d = rew t a d - rew t (x + P.forecast t) d := rfl

/-- Evaluation formula for `NewsvendorParams.shapedRewardWithOffset`. -/
@[simp, grind =]
lemma shapedRewardWithOffset_apply (rew : ℕ → ℤ → ℤ → ℝ) (x : ℤ) (t : ℕ) (a d : ℤ) :
    P.shapedRewardWithOffset rew x t a d = rew t a d - rew t (x + P.forecast t) d := rfl

/-- Boundedness of `P.rewardRange rew` implies boundedness of
`P.rewardRange (P.shapedRewardWithOffset rew x)` whenever `x ∈ P.devSupport`. -/
theorem isBounded_rewardRange_shapedRewardWithOffset {rew : ℕ → ℤ → ℤ → ℝ}
    (hrew : Bornology.IsBounded (P.rewardRange rew)) {x : ℤ} (hx : x ∈ P.devSupport) :
    Bornology.IsBounded (P.rewardRange (P.shapedRewardWithOffset rew x)) := by
  obtain ⟨R, hR⟩ := hrew.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := R + R)).subset fun r hr ↦ ?_
  obtain ⟨t, a, d, ha, hd, rfl⟩ := hr
  have hx_adm : x + P.forecast t ∈ P.admissibleOrders t := by
    rw [add_comm]
    exact P.forecast_add_mem_admissibleOrders t hx
  have h1 : |rew t a d| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨t, a, d, ha, hd, rfl⟩
  have h2 : |rew t (x + P.forecast t) d| ≤ R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using hR ⟨t, x + P.forecast t, d, hx_adm, hd, rfl⟩
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, shapedRewardWithOffset_apply]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- Shaped daily profit reward $R'_t(a, d) = R_t(a, d) - R_t(F_t, d)$ centered at the
deterministic-case optimal action $F_t$. -/
@[expose]
def shapedNewsvendorReward (t : ℕ) (a d : ℤ) : ℝ :=
  P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d

/-- Definitional unfolding of `NewsvendorParams.shapedNewsvendorReward`. -/
lemma shapedNewsvendorReward_def (t : ℕ) (a d : ℤ) :
    P.shapedNewsvendorReward t a d =
      P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d := rfl

/-- Evaluation formula for `NewsvendorParams.shapedNewsvendorReward`. -/
@[simp, grind =]
lemma shapedNewsvendorReward_apply (t : ℕ) (a d : ℤ) :
    P.shapedNewsvendorReward t a d =
      P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d := rfl

/-- `P.shapedNewsvendorReward` coincides with `P.shapedRewardWithOffset P.dailyProfitReward 0`. -/
lemma shapedNewsvendorReward_eq_shapedRewardWithOffset :
    P.shapedNewsvendorReward = P.shapedRewardWithOffset P.dailyProfitReward 0 := by
  ext t a d
  simp [shapedNewsvendorReward_apply, shapedRewardWithOffset_apply]

/-- Forecast-independence of `P.shapedNewsvendorReward` evaluated at shifted orders $a' + F_t$:
$R'_t(a' + F_t, d) = (\min\{d, a'\} - \min\{d, 0\}) C_s - a' C_p$. -/
lemma shapedNewsvendorReward_forecast_add (t : ℕ) (a' d : ℤ) :
    P.shapedNewsvendorReward t (a' + P.forecast t) d =
      ((min d a' - min d 0 : ℤ) : ℝ) * P.sellingPrice - (a' : ℝ) * P.purchaseCost :=
  P.dailyProfitReward_shift_sub t a' d

/-- Uniform boundedness of `P.rewardRange P.shapedNewsvendorReward` when
$0 \in \mathbb{Z}_\delta$. -/
theorem isBounded_rewardRange_shapedNewsvendorReward (h0 : (0 : ℤ) ∈ P.devSupport) :
    Bornology.IsBounded (P.rewardRange P.shapedNewsvendorReward) := by
  rw [P.shapedNewsvendorReward_eq_shapedRewardWithOffset]
  exact P.isBounded_rewardRange_shapedRewardWithOffset P.isBounded_rewardRange_dailyProfitReward h0

end NewsvendorParams

/-- Reward-shaped countable-state MDP $\mathcal{M}'$ obtained by replacing `P.dailyProfitReward`
with `P.shapedNewsvendorReward`. -/
@[expose]
def shapedNewsvendorMDP (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    CountableMDP ℕ ℤ :=
  newsvendorMDPWithReward P P.shapedNewsvendorReward
    (P.isBounded_rewardRange_shapedNewsvendorReward h0)

/-- Definitional unfolding of `shapedNewsvendorMDP`. -/
lemma shapedNewsvendorMDP_def (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    shapedNewsvendorMDP P h0 =
      newsvendorMDPWithReward P P.shapedNewsvendorReward
        (P.isBounded_rewardRange_shapedNewsvendorReward h0) := rfl

/-- Admissible action set of `shapedNewsvendorMDP P h0` at state `t`. -/
@[simp, grind =]
lemma shapedNewsvendorMDP_admissible (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) :
    (shapedNewsvendorMDP P h0).admissible t = P.admissibleOrders t := rfl

/-- Reward set of `shapedNewsvendorMDP P h0`. -/
@[simp, grind =]
lemma shapedNewsvendorMDP_rewardSet (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    (shapedNewsvendorMDP P h0).rewardSet = P.rewardRange P.shapedNewsvendorReward := rfl

/-- Transition PMF of `shapedNewsvendorMDP P h0`. -/
@[simp, grind =]
lemma shapedNewsvendorMDP_dyn (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) (a : ℤ) (ha : a ∈ (shapedNewsvendorMDP P h0).admissible t) :
    (shapedNewsvendorMDP P h0).dyn t a ha =
      (P.devPMF t).map fun d ↦ (t + 1, P.shapedNewsvendorReward t a d) := rfl

private lemma shapedNewsvendorMDP_expectedReward (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (t : ℕ) (a : ℤ)
    (ha : a ∈ (shapedNewsvendorMDP P h0).admissible t) :
    (shapedNewsvendorMDP P h0).expectedReward t a ha =
      ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.shapedNewsvendorReward t a d :=
  newsvendorMDPWithReward_expectedReward P P.shapedNewsvendorReward
    (P.isBounded_rewardRange_shapedNewsvendorReward h0) t a ha

/-- The original newsvendor MDP `newsvendorMDP P` and the shaped MDP `shapedNewsvendorMDP P h0` have
the exact same admissible action sets and marginal state transition dynamics. -/
theorem sameTransitionStructure_shapedNewsvendorMDP (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) :
    (newsvendorMDP P).SameTransitionStructure (shapedNewsvendorMDP P h0) := by
  rw [sameTransitionStructure_iff]
  refine ⟨fun _ ↦ rfl, fun t a ha ha' l ↦ ?_⟩
  exact (newsvendorMDPWithReward_stateTrans P P.dailyProfitReward
      P.isBounded_rewardRange_dailyProfitReward t a ha l).trans
    (newsvendorMDPWithReward_stateTrans P P.shapedNewsvendorReward
      (P.isBounded_rewardRange_shapedNewsvendorReward h0) t a ha' l).symm

/-- Zero-discount policy value relation between `shapedNewsvendorMDP P h0` and `newsvendorMDP P`:
$V_\pi^{\mathcal{M}'}(s_t) = V_\pi^{\mathcal{M}}(s_t) - V_{d^*_{\mathrm{det}}}^{\mathcal{M}}(s_t)$
for every admissible policy `π`. -/
theorem shapedNewsvendorMDP_valueFn_zero_discount (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) {π : ℕ → PMF ℤ}
    (hπ : (newsvendorMDP P).IsAdmissiblePolicy π) (t : ℕ) :
    (shapedNewsvendorMDP P h0).valueFn 0 π t =
      (newsvendorMDP P).valueFn 0 π t -
        (newsvendorMDP P).valueFn 0 P.deterministicOptPolicy t := by
  have hπ' : (shapedNewsvendorMDP P h0).IsAdmissiblePolicy π :=
    (sameTransitionStructure_shapedNewsvendorMDP P h0).isAdmissiblePolicy_iff.mp hπ
  have hdet_adm : (newsvendorMDP P).IsAdmissiblePolicy P.deterministicOptPolicy :=
    P.isAdmissiblePolicy_deterministicOptPolicy h0
  have hsum_one : ∑ a ∈ P.admissibleOrders t, (π t a).toReal = 1 := by
    simpa only [newsvendorMDP_admissible] using hπ.sum_toReal_eq_one t
  have hdet_val :
      (newsvendorMDP P).valueFn 0 P.deterministicOptPolicy t =
        ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t (P.forecast t) d := by
    rw [newsvendorMDP_valueFn_zero_discount P hdet_adm t, Finset.sum_eq_single (P.forecast t)]
    · simp
    · intro a _ hne
      simp [hne]
    · intro hnot
      exact absurd (P.deterministicOptSelector_mem_admissibleOrders h0 t) hnot
  rw [(shapedNewsvendorMDP P h0).valueFn_zero_discount hπ' t,
    newsvendorMDP_valueFn_zero_discount P hπ t, hdet_val]
  have hexp : ∀ a ∈ ((shapedNewsvendorMDP P h0).admissible t).attach,
      (π t a.1).toReal * (shapedNewsvendorMDP P h0).expectedReward t a.1 a.2 =
        (π t a.1).toReal *
            (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a.1 d) -
          (π t a.1).toReal *
            (∑ d ∈ P.devSupport,
              (P.devPMF t d).toReal * P.dailyProfitReward t (P.forecast t) d) := by
    rintro ⟨a, ha⟩ _
    rw [shapedNewsvendorMDP_expectedReward, ← mul_sub,
      ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun d _ ↦ ?_)
    simp only [NewsvendorParams.shapedNewsvendorReward_apply]
    ring
  rw [Finset.sum_congr rfl hexp,
    Finset.sum_attach ((shapedNewsvendorMDP P h0).admissible t) fun a ↦
      (π t a).toReal *
          (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a d) -
        (π t a).toReal *
          (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t (P.forecast t) d),
    shapedNewsvendorMDP_admissible, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one, one_mul]

/-- Zero-discount optimal value relation between `shapedNewsvendorMDP P h0` and
`newsvendorMDP P`. -/
theorem shapedNewsvendorMDP_optValueFn_zero_discount (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (t : ℕ) :
    (shapedNewsvendorMDP P h0).optValueFn 0 t =
      (newsvendorMDP P).optValueFn 0 t -
        (newsvendorMDP P).valueFn 0 P.deterministicOptPolicy t := by
  have hsame := sameTransitionStructure_shapedNewsvendorMDP P h0
  have hdet_adm : (newsvendorMDP P).IsAdmissiblePolicy P.deterministicOptPolicy :=
    P.isAdmissiblePolicy_deterministicOptPolicy h0
  have hdet_adm' : (shapedNewsvendorMDP P h0).IsAdmissiblePolicy P.deterministicOptPolicy :=
    hsame.isAdmissiblePolicy_iff.mp hdet_adm
  let c : ℝ := (newsvendorMDP P).valueFn 0 P.deterministicOptPolicy t
  apply le_antisymm
  · rw [optValueFn_def]
    refine csSup_le ⟨_, ⟨⟨P.deterministicOptPolicy, hdet_adm'⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨π, hπ'⟩, rfl⟩
    change (shapedNewsvendorMDP P h0).valueFn 0 π t ≤ _
    have hπ : (newsvendorMDP P).IsAdmissiblePolicy π := hsame.isAdmissiblePolicy_iff.mpr hπ'
    rw [shapedNewsvendorMDP_valueFn_zero_discount P h0 hπ t]
    exact sub_le_sub_right ((newsvendorMDP P).valueFn_le_optValueFn le_rfl zero_lt_one hπ t) c
  · rw [sub_le_iff_le_add, optValueFn_def]
    refine csSup_le ⟨_, ⟨⟨P.deterministicOptPolicy, hdet_adm⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨π, hπ⟩, rfl⟩
    change (newsvendorMDP P).valueFn 0 π t ≤ _
    have hπ' : (shapedNewsvendorMDP P h0).IsAdmissiblePolicy π :=
      hsame.isAdmissiblePolicy_iff.mp hπ
    have hval := shapedNewsvendorMDP_valueFn_zero_discount P h0 hπ t
    have hle := (shapedNewsvendorMDP P h0).valueFn_le_optValueFn le_rfl zero_lt_one hπ' t
    linarith

/-- Policy invariance of the optimal stationary policy set at discount factor $\gamma = 0$:
$\Pi_*(\mathcal{M}) = \Pi_*(\mathcal{M}')$. -/
theorem isOptimalPolicy_shapedNewsvendorMDP_iff (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (π : ℕ → PMF ℤ) :
    (newsvendorMDP P).IsOptimalPolicy 0 π ↔ (shapedNewsvendorMDP P h0).IsOptimalPolicy 0 π := by
  have hsame := sameTransitionStructure_shapedNewsvendorMDP P h0
  simp only [isOptimalPolicy_iff, hsame.isAdmissiblePolicy_iff]
  refine and_congr_right fun hπ' ↦ ?_
  have hπ : (newsvendorMDP P).IsAdmissiblePolicy π := hsame.isAdmissiblePolicy_iff.mpr hπ'
  refine forall_congr' fun t ↦ ?_
  rw [shapedNewsvendorMDP_valueFn_zero_discount P h0 hπ t,
    shapedNewsvendorMDP_optValueFn_zero_discount P h0 t, sub_left_inj]

/-- Reward shaping from `newsvendorMDP P` to `shapedNewsvendorMDP P h0` is policy-invariant at
discount factor $\gamma = 0$. -/
theorem isPolicyInvariantShaping_shapedNewsvendorMDP (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) :
    (newsvendorMDP P).IsPolicyInvariantShaping 0 (shapedNewsvendorMDP P h0) :=
  isPolicyInvariantShaping_iff.mpr
    ⟨sameTransitionStructure_shapedNewsvendorMDP P h0,
      isOptimalPolicy_shapedNewsvendorMDP_iff P h0⟩

end RewardShaping

section ActionRelabeling

/-- Action-relabeled countable-state MDP $\mathcal{M}''$ with constant admissible action set
$\mathbb{Z}_\delta$ and shifted transition-reward dynamics
$p''(s_l, r \mid s_t, a') = p'(s_l, r \mid s_t, a' + F_t)$. -/
@[expose]
def relabeledNewsvendorMDP (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    CountableMDP ℕ ℤ where
  admissible _ := P.devSupport
  admissible_nonempty _ := P.devSupport_nonempty
  rewardSet := P.rewardRange P.shapedNewsvendorReward
  rewardSet_bdd := P.isBounded_rewardRange_shapedNewsvendorReward h0
  dyn t a' _ := (P.devPMF t).map fun d ↦ (t + 1, P.shapedNewsvendorReward t (a' + P.forecast t) d)
  dyn_reward_mem t a' ha' _ r hne := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
    obtain ⟨d, hd_supp, hpair⟩ := hne
    have hd_mem : d ∈ P.devSupport := P.devPMF_support t d ((PMF.mem_support_iff _ _).mp hd_supp)
    have ha_adm : a' + P.forecast t ∈ P.admissibleOrders t := by
      rw [add_comm]
      exact P.forecast_add_mem_admissibleOrders t ha'
    exact ⟨t, a' + P.forecast t, d, ha_adm, hd_mem, (Prod.ext_iff.mp hpair).2⟩

/-- Admissible action set of `relabeledNewsvendorMDP P h0` at state `t`. -/
@[simp, grind =]
lemma relabeledNewsvendorMDP_admissible (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) :
    (relabeledNewsvendorMDP P h0).admissible t = P.devSupport := rfl

/-- Reward set of `relabeledNewsvendorMDP P h0`. -/
@[simp, grind =]
lemma relabeledNewsvendorMDP_rewardSet (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    (relabeledNewsvendorMDP P h0).rewardSet = P.rewardRange P.shapedNewsvendorReward := rfl

/-- Transition PMF of `relabeledNewsvendorMDP P h0`. -/
@[simp, grind =]
lemma relabeledNewsvendorMDP_dyn (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) (a' : ℤ) (ha' : a' ∈ (relabeledNewsvendorMDP P h0).admissible t) :
    (relabeledNewsvendorMDP P h0).dyn t a' ha' =
      (P.devPMF t).map fun d ↦ (t + 1, P.shapedNewsvendorReward t (a' + P.forecast t) d) := rfl

/-- Bijective action relabeling
$h = (\mathrm{id}_{\mathbb{N}}, \{a \mapsto a - F_t\}_{t \in \mathbb{N}})$ from
`shapedNewsvendorMDP P h0` to `relabeledNewsvendorMDP P h0`. -/
@[expose]
def newsvendorActionRelabeling (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    (shapedNewsvendorMDP P h0).Relabeling (relabeledNewsvendorMDP P h0) where
  stateEquiv := Equiv.refl ℕ
  actionEquiv t :=
    { toFun := fun a ↦ ⟨a.1 - P.forecast t, P.sub_forecast_mem_devSupport a.2⟩
      invFun := fun a' ↦
        ⟨a'.1 + P.forecast t, by
          rw [shapedNewsvendorMDP_admissible, add_comm]
          exact P.forecast_add_mem_admissibleOrders t a'.2⟩
      left_inv := fun a ↦ Subtype.ext (sub_add_cancel a.1 (P.forecast t))
      right_inv := fun a' ↦ Subtype.ext (add_sub_cancel_right a'.1 (P.forecast t)) }
  dyn_eq t a ha l r := by
    have hsub : a - P.forecast t + P.forecast t = a := sub_add_cancel a (P.forecast t)
    change ((P.devPMF t).map fun d ↦ (t + 1, P.shapedNewsvendorReward t a d)) (l, r) =
      ((P.devPMF t).map fun d ↦
        (t + 1, P.shapedNewsvendorReward t (a - P.forecast t + P.forecast t) d)) (l, r)
    rw [hsub]

/-- State bijection of `newsvendorActionRelabeling P h0` is the identity on `ℕ`. -/
@[simp, grind =]
lemma newsvendorActionRelabeling_stateEquiv (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    (newsvendorActionRelabeling P h0).stateEquiv = Equiv.refl ℕ := rfl

/-- Forward action relabeling map $g_{s_t}(a) = a - F_t$. -/
lemma newsvendorActionRelabeling_actionEquiv_val (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (t : ℕ)
    (a : {a : ℤ // a ∈ (shapedNewsvendorMDP P h0).admissible t}) :
    ((newsvendorActionRelabeling P h0).actionEquiv t a).1 = a.1 - P.forecast t := rfl

/-- Inverse action relabeling map $g_{s_t}^{-1}(a') = a' + F_t$. -/
lemma newsvendorActionRelabeling_symm_actionEquiv_val (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (t : ℕ)
    (a' : {a' : ℤ // a' ∈ (relabeledNewsvendorMDP P h0).admissible t}) :
    (((newsvendorActionRelabeling P h0).actionEquiv t).symm a').1 = a'.1 + P.forecast t := rfl

/-- MDP equivalence at discount factor $\gamma = 0$ between `newsvendorMDP P` and
`relabeledNewsvendorMDP P h0` via policy-invariant reward shaping followed by action relabeling. -/
@[expose]
def mdpEquivalence_relabeledNewsvendorMDP (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    MdpEquivalence 0 (newsvendorMDP P) (relabeledNewsvendorMDP P h0) :=
  MdpEquivalence.shapingThenRelabeling (shapedNewsvendorMDP P h0)
    (isPolicyInvariantShaping_shapedNewsvendorMDP P h0)
    (newsvendorActionRelabeling P h0)

end ActionRelabeling

section NewsvendorHiddenSymmetry

/-- Under i.i.d. demand deviations, the one-step transition-reward mass
$p''(s_{t+1}, r \mid s_t, a')$ of `relabeledNewsvendorMDP P h0` is independent of the day `t`. -/
theorem relabeledNewsvendorMDP_dyn_succ_eq (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) (t₁ t₂ : ℕ) (a' : ℤ)
    (ha'₁ : a' ∈ (relabeledNewsvendorMDP P h0).admissible t₁)
    (ha'₂ : a' ∈ (relabeledNewsvendorMDP P h0).admissible t₂) (r : ℝ) :
    (relabeledNewsvendorMDP P h0).dyn t₁ a' ha'₁ (t₁ + 1, r) =
      (relabeledNewsvendorMDP P h0).dyn t₂ a' ha'₂ (t₂ + 1, r) := by
  obtain ⟨μ, hμ⟩ := hiid
  simp only [relabeledNewsvendorMDP_dyn, hμ, P.shapedNewsvendorReward_forecast_add, PMF.map_apply,
    Prod.mk.injEq, true_and]

/-- Shift-invariance of the relabeled transition dynamics under i.i.d. demand deviations:
$p''(s_l, r \mid s_t, a') = p''(s_{l+k}, r \mid s_{t+k}, a')$ for all $t, l, k \in \mathbb{N}$,
$a' \in \mathbb{Z}_\delta$, and $r \in \mathbb{R}$. -/
theorem relabeledNewsvendorMDP_dyn_shift_invariant (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations) (t l k : ℕ) (a' : ℤ)
    (ha' : a' ∈ (relabeledNewsvendorMDP P h0).admissible t)
    (ha'k : a' ∈ (relabeledNewsvendorMDP P h0).admissible (t + k)) (r : ℝ) :
    (relabeledNewsvendorMDP P h0).dyn t a' ha' (l, r) =
      (relabeledNewsvendorMDP P h0).dyn (t + k) a' ha'k (l + k, r) := by
  by_cases hl : l = t + 1
  · subst hl
    have hsucc : t + 1 + k = t + k + 1 := by omega
    rw [hsucc]
    exact relabeledNewsvendorMDP_dyn_succ_eq P h0 hiid t (t + k) a' ha' ha'k r
  · have hlk : l + k ≠ t + k + 1 := by omega
    simp [relabeledNewsvendorMDP_dyn, PMF.map_apply, hl, hlk]

/-- Visible symmetry of `relabeledNewsvendorMDP P h0` under i.i.d. demand deviations identifying
all states ($\sim_{\mathcal{S}} = \mathbb{N} \times \mathbb{N}$) and identifying state--action
pairs with the same relabeled action ($a_1 = a_2$). -/
@[expose]
def relabeledNewsvendorVisibleSymmetry (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) : (relabeledNewsvendorMDP P h0).VisibleSymmetry where
  stateRel := ⊤
  actionRel :=
    Setoid.ker fun p : Σ t : ℕ, {a' : ℤ // a' ∈ (relabeledNewsvendorMDP P h0).admissible t} ↦
      p.2.1
  actionRel_state _ _ _ := trivial
  lift_action p₁ t₂ _ := ⟨⟨p₁.2.1, p₁.2.2⟩, rfl⟩
  block_dyn_eq p₁ p₂ hrel q r := by
    have hq : ∀ s' : ℕ, Quotient.mk (⊤ : Setoid ℕ) s' = q := fun s' ↦
      Quotient.inductionOn q fun _ ↦ Quotient.sound trivial
    simp only [hq, ↓reduceIte]
    rcases p₁ with ⟨t₁, ⟨a₁, ha₁⟩⟩
    rcases p₂ with ⟨t₂, ⟨a₂, ha₂⟩⟩
    change a₁ = a₂ at hrel
    subst hrel
    rw [tsum_eq_single (t₁ + 1), tsum_eq_single (t₂ + 1)]
    · exact relabeledNewsvendorMDP_dyn_succ_eq P h0 hiid t₁ t₂ a₁ ha₁ ha₂ r
    · intro l hl
      simp [relabeledNewsvendorMDP_dyn, PMF.map_apply, hl]
    · intro l hl
      simp [relabeledNewsvendorMDP_dyn, PMF.map_apply, hl]

/-- The state equivalence relation of `relabeledNewsvendorVisibleSymmetry P h0 hiid` is the
total relation `⊤`. -/
@[simp, grind =]
lemma relabeledNewsvendorVisibleSymmetry_stateRel (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations) :
    (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel = ⊤ := rfl

/-- Two state--action pairs are equivalent under `relabeledNewsvendorVisibleSymmetry P h0 hiid`
if and only if their relabeled actions coincide. -/
@[simp, grind =]
lemma relabeledNewsvendorVisibleSymmetry_actionRel (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations)
    (p₁ p₂ : Σ t : ℕ, {a' : ℤ // a' ∈ (relabeledNewsvendorMDP P h0).admissible t}) :
    (relabeledNewsvendorVisibleSymmetry P h0 hiid).actionRel p₁ p₂ ↔ p₁.2.1 = p₂.2.1 :=
  Iff.rfl

/-- The visible symmetry `relabeledNewsvendorVisibleSymmetry P h0 hiid` is simple: equivalent
state--action pairs always carry the exact same action. -/
theorem relabeledNewsvendorVisibleSymmetry_isSimple (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations) :
    (relabeledNewsvendorVisibleSymmetry P h0 hiid).IsSimple :=
  fun _ _ hrel ↦ hrel

/-- Hidden symmetry of `newsvendorMDP P` at discount factor $\gamma = 0$ witnessing equivalence to
`relabeledNewsvendorMDP P h0` equipped with `relabeledNewsvendorVisibleSymmetry P h0 hiid`. -/
@[expose]
def newsvendorHiddenSymmetry (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) :
    HiddenSymmetry 0 (newsvendorMDP P) (relabeledNewsvendorMDP P h0) where
  equiv := mdpEquivalence_relabeledNewsvendorMDP P h0
  sym := relabeledNewsvendorVisibleSymmetry P h0 hiid

end NewsvendorHiddenSymmetry

section QuotientMDP

/-- Single-state quotient MDP $\overline{\mathcal{M}''}$ over the action space $\mathbb{Z}$
(with admissible set $\mathbb{Z}_\delta$) obtained from the simple visible symmetry of
`relabeledNewsvendorMDP P h0`. -/
@[expose]
def newsvendorQuotientMDP (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) :
    CountableMDP (Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel) ℤ :=
  (relabeledNewsvendorVisibleSymmetry P h0 hiid).simpleQuotientMDP
    (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid)

/-- Explicit bijection identifying the quotient state space of `newsvendorQuotientMDP P h0 hiid`
with `Unit`. -/
def newsvendorQuotientStateEquiv (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) :
    Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel ≃ Unit where
  toFun _ := ()
  invFun _ := Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel 0
  left_inv q := Quotient.inductionOn q fun _ ↦ Quotient.sound trivial
  right_inv u := by
    cases u
    rfl

/-- The quotient state space of `newsvendorQuotientMDP P h0 hiid` has at most one element. -/
theorem newsvendorQuotientState_subsingleton (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) :
    Subsingleton (Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel) :=
  (newsvendorQuotientStateEquiv P h0 hiid).subsingleton

/-- Admissible action set of `newsvendorQuotientMDP P h0 hiid` at any quotient state equals
`P.devSupport`. -/
@[simp, grind =]
lemma newsvendorQuotientMDP_admissible (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (q : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel) :
    (newsvendorQuotientMDP P h0 hiid).admissible q = P.devSupport := by
  refine Quotient.inductionOn q fun t ↦ ?_
  exact (relabeledNewsvendorVisibleSymmetry P h0 hiid).simpleQuotientMDP_admissible_mk
    (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid) t

/-- Membership in `(newsvendorQuotientMDP P h0 hiid).admissible q` coincides with membership in
`P.devSupport`. -/
lemma mem_newsvendorQuotientMDP_admissible_iff (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations)
    (q : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel) (a' : ℤ) :
    a' ∈ (newsvendorQuotientMDP P h0 hiid).admissible q ↔ a' ∈ P.devSupport := by
  rw [newsvendorQuotientMDP_admissible]

/-- Transition-reward probability mass of `newsvendorQuotientMDP P h0 hiid` equals
$p''(s_1, r \mid s_0, a')$. -/
theorem newsvendorQuotientMDP_dyn_apply (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (q q' : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel)
    (a' : ℤ) (ha' : a' ∈ (newsvendorQuotientMDP P h0 hiid).admissible q) (r : ℝ) :
    (newsvendorQuotientMDP P h0 hiid).dyn q a' ha' (q', r) =
      (relabeledNewsvendorMDP P h0).dyn 0 a'
        ((mem_newsvendorQuotientMDP_admissible_iff P h0 hiid q a').mp ha') (1, r) := by
  classical
  have hsub := newsvendorQuotientState_subsingleton P h0 hiid
  have hq0 : q = Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel 0 :=
    hsub.elim _ _
  have hq'1 : q' = Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel 1 :=
    hsub.elim _ _
  subst hq0 hq'1
  have ha0 : a' ∈ (relabeledNewsvendorMDP P h0).admissible 0 :=
    (mem_newsvendorQuotientMDP_admissible_iff P h0 hiid _ a').mp ha'
  have hdyn := (relabeledNewsvendorVisibleSymmetry P h0 hiid).simpleQuotientMDP_dyn_mk
    (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid) 0 a' ha0
  have heq_ha :
      ha' = ((relabeledNewsvendorVisibleSymmetry P h0 hiid).simpleQuotientMDP_admissible_mk
        (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid) 0).symm ▸ ha0 :=
    Subsingleton.elim _ _
  change ((relabeledNewsvendorVisibleSymmetry P h0 hiid).simpleQuotientMDP
    (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid)).dyn _ a' ha' _ = _
  rw [heq_ha, hdyn, PMF.map_apply, tsum_eq_single (1, r)]
  · simp only [Prod.map_apply, id_eq, ↓reduceIte]
  · intro lr hlr
    split_ifs with hq_pair
    · have hr_eq : r = lr.2 := (Prod.ext_iff.mp hq_pair).2
      have hl_ne : lr.1 ≠ 1 := fun hl ↦ hlr (Prod.ext hl hr_eq.symm)
      rw [relabeledNewsvendorMDP_dyn, PMF.map_apply, tsum_eq_zero_iff]
      intro d
      split_ifs with hpair
      · exact absurd ((Prod.ext_iff.mp hpair).1) hl_ne
      · rfl
    · rfl

end QuotientMDP

section PolicyPullback

/-- Policy pullback $\Lambda$ sending a stationary policy `πQ` on `newsvendorQuotientMDP P h0 hiid`
to a stationary order policy on `newsvendorMDP P`. -/
@[expose]
def newsvendorPullbackPolicy (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (πQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → PMF ℤ) :
    ℕ → PMF ℤ :=
  (newsvendorActionRelabeling P h0).pullbackPolicy
    ((relabeledNewsvendorVisibleSymmetry P h0 hiid).simplePullbackPolicy
      (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid) πQ)

/-- Definitional unfolding of `newsvendorPullbackPolicy`. -/
lemma newsvendorPullbackPolicy_def (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (πQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → PMF ℤ) :
    newsvendorPullbackPolicy P h0 hiid πQ =
      (newsvendorActionRelabeling P h0).pullbackPolicy
        ((relabeledNewsvendorVisibleSymmetry P h0 hiid).simplePullbackPolicy
          (relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid) πQ) := rfl

/-- Every pulled-back policy `newsvendorPullbackPolicy P h0 hiid πQ` is admissible for
`newsvendorMDP P`. -/
lemma isAdmissiblePolicy_newsvendorPullbackPolicy (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations)
    (πQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → PMF ℤ) :
    (newsvendorMDP P).IsAdmissiblePolicy (newsvendorPullbackPolicy P h0 hiid πQ) :=
  (sameTransitionStructure_shapedNewsvendorMDP P h0).isAdmissiblePolicy_iff.mpr
    ((newsvendorActionRelabeling P h0).isAdmissiblePolicy_pullbackPolicy _)

/-- Pointwise evaluation formula $\Lambda(\pi)(a \mid s_t) = \pi(a - F_t \mid [s_t])$ on an
admissible quotient policy `πQ` at an admissible order $a \in \mathcal{A}(s_t)$. -/
theorem newsvendorPullbackPolicy_apply (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    {πQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → PMF ℤ}
    (hπQ : (newsvendorQuotientMDP P h0 hiid).IsAdmissiblePolicy πQ)
    {t : ℕ} {a : ℤ} (ha : a ∈ (newsvendorMDP P).admissible t) :
    newsvendorPullbackPolicy P h0 hiid πQ t a =
      πQ (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t)
        (a - P.forecast t) := by
  let sym := relabeledNewsvendorVisibleSymmetry P h0 hiid
  have hsimple := relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid
  have ha' : a ∈ (shapedNewsvendorMDP P h0).admissible t :=
    (sameTransitionStructure_shapedNewsvendorMDP P h0).admissible_eq t ▸ ha
  have hq_adm : sym.IsSimple := hsimple
  have hpull_adm : (relabeledNewsvendorMDP P h0).IsAdmissiblePolicy
      (sym.simplePullbackPolicy hq_adm πQ) :=
    sym.isAdmissiblePolicy_simplePullbackPolicy hq_adm hπQ
  rw [newsvendorPullbackPolicy_def,
    (newsvendorActionRelabeling P h0).pullbackPolicy_apply_of_isAdmissible hpull_adm ha',
    sym.simplePullbackPolicy_apply, newsvendorActionRelabeling_actionEquiv_val,
    newsvendorActionRelabeling_stateEquiv, Equiv.refl_apply]

/-- Optimality preservation under `newsvendorPullbackPolicy` at discount factor $\gamma = 0$: if
`πQ` is optimal in `newsvendorQuotientMDP P h0 hiid`, then `newsvendorPullbackPolicy P h0 hiid πQ`
is optimal in `newsvendorMDP P`. -/
theorem isOptimalPolicy_newsvendorPullbackPolicy (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations)
    {πQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → PMF ℤ}
    (hπQ : (newsvendorQuotientMDP P h0 hiid).IsOptimalPolicy 0 πQ) :
    (newsvendorMDP P).IsOptimalPolicy 0 (newsvendorPullbackPolicy P h0 hiid πQ) := by
  let sym := relabeledNewsvendorVisibleSymmetry P h0 hiid
  have hsimple := relabeledNewsvendorVisibleSymmetry_isSimple P h0 hiid
  have hopt_rel : (relabeledNewsvendorMDP P h0).IsOptimalPolicy 0
      (sym.simplePullbackPolicy hsimple πQ) :=
    sym.isOptimalPolicy_simplePullbackPolicy hsimple le_rfl zero_lt_one hπQ
  have hadm_rel : (relabeledNewsvendorMDP P h0).IsAdmissiblePolicy
      (sym.simplePullbackPolicy hsimple πQ) :=
    ((relabeledNewsvendorMDP P h0).isOptimalPolicy_iff.mp hopt_rel).1
  have hopt_shaped : (shapedNewsvendorMDP P h0).IsOptimalPolicy 0
      (newsvendorPullbackPolicy P h0 hiid πQ) :=
    ((newsvendorActionRelabeling P h0).isOptimalPolicy_pullbackPolicy_iff
      le_rfl zero_lt_one hadm_rel).mpr hopt_rel
  exact (isOptimalPolicy_shapedNewsvendorMDP_iff P h0 _).mpr hopt_shaped

/-- Injectivity of `newsvendorPullbackPolicy` on the set of admissible stationary policies of
`newsvendorQuotientMDP P h0 hiid`. -/
theorem newsvendorPullbackPolicy_injOn (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations) :
    Set.InjOn (newsvendorPullbackPolicy P h0 hiid)
      {πQ | (newsvendorQuotientMDP P h0 hiid).IsAdmissiblePolicy πQ} := by
  intro π₁ hπ₁ π₂ hπ₂ heq
  ext q a'
  refine Quotient.inductionOn q fun t ↦ ?_
  by_cases ha' : a' ∈ P.devSupport
  · have ha : a' + P.forecast t ∈ (newsvendorMDP P).admissible t := by
      rw [newsvendorMDP_admissible, add_comm]
      exact P.forecast_add_mem_admissibleOrders t ha'
    have hval1 := newsvendorPullbackPolicy_apply P h0 hiid hπ₁ ha
    have hval2 := newsvendorPullbackPolicy_apply P h0 hiid hπ₂ ha
    have heq_pt : newsvendorPullbackPolicy P h0 hiid π₁ t (a' + P.forecast t) =
        newsvendorPullbackPolicy P h0 hiid π₂ t (a' + P.forecast t) :=
      DFunLike.congr_fun (congrFun heq t) (a' + P.forecast t)
    rw [hval1, hval2, add_sub_cancel_right] at heq_pt
    exact heq_pt
  · have ha'_q : a' ∉ (newsvendorQuotientMDP P h0 hiid).admissible
        (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t) := by
      rwa [newsvendorQuotientMDP_admissible]
    rw [hπ₁.apply_eq_zero ha'_q, hπ₂.apply_eq_zero ha'_q]

/-- Injectivity of `newsvendorPullbackPolicy` restricted to optimal stationary policies of
`newsvendorQuotientMDP P h0 hiid` at discount factor $\gamma = 0$. -/
theorem newsvendorPullbackPolicy_injOn_isOptimalPolicy (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations) :
    Set.InjOn (newsvendorPullbackPolicy P h0 hiid)
      {πQ | (newsvendorQuotientMDP P h0 hiid).IsOptimalPolicy 0 πQ} :=
  (newsvendorPullbackPolicy_injOn P h0 hiid).mono fun _ hopt ↦
    ((newsvendorQuotientMDP P h0 hiid).isOptimalPolicy_iff.mp hopt).1

/-- Deterministic pullback $\Lambda(d)(s_t) = d([s_t]) + F_t$ sending a quotient action selector
`dQ` to a daily order selector on `ℕ`. -/
@[expose]
def newsvendorPullbackDeterministic (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (dQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → ℤ) (t : ℕ) : ℤ :=
  dQ (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t) + P.forecast t

/-- Definitional unfolding of `newsvendorPullbackDeterministic`. -/
lemma newsvendorPullbackDeterministic_def (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (dQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → ℤ) (t : ℕ) :
    newsvendorPullbackDeterministic P h0 hiid dQ t =
      dQ (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t) + P.forecast t :=
  rfl

/-- Evaluation formula for `newsvendorPullbackDeterministic`. -/
@[simp, grind =]
lemma newsvendorPullbackDeterministic_apply (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hiid : P.IsIIDDeviations)
    (dQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → ℤ) (t : ℕ) :
    newsvendorPullbackDeterministic P h0 hiid dQ t =
      dQ (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t) + P.forecast t :=
  rfl

/-- Pulling back an admissible deterministic quotient policy `deterministicPolicy dQ` yields
the deterministic policy `deterministicPolicy (newsvendorPullbackDeterministic P h0 hiid dQ)`. -/
theorem newsvendorPullbackPolicy_deterministicPolicy (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations)
    {dQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → ℤ}
    (hdQ : ∀ q, dQ q ∈ (newsvendorQuotientMDP P h0 hiid).admissible q) :
    newsvendorPullbackPolicy P h0 hiid (deterministicPolicy dQ) =
      deterministicPolicy (newsvendorPullbackDeterministic P h0 hiid dQ) := by
  have hπQ_adm : (newsvendorQuotientMDP P h0 hiid).IsAdmissiblePolicy (deterministicPolicy dQ) :=
    ((newsvendorQuotientMDP P h0 hiid).isAdmissiblePolicy_deterministicPolicy_iff).mpr hdQ
  have hdet_adm :
      (newsvendorMDP P).IsAdmissiblePolicy
        (deterministicPolicy (newsvendorPullbackDeterministic P h0 hiid dQ)) := by
    rw [(newsvendorMDP P).isAdmissiblePolicy_deterministicPolicy_iff]
    intro t
    have hd_mem : dQ (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t) ∈
        P.devSupport :=
      (mem_newsvendorQuotientMDP_admissible_iff P h0 hiid _ _).mp
        (hdQ (Quotient.mk (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel t))
    rw [newsvendorMDP_admissible, newsvendorPullbackDeterministic_apply, add_comm]
    exact P.forecast_add_mem_admissibleOrders t hd_mem
  ext t a
  by_cases ha : a ∈ (newsvendorMDP P).admissible t
  · rw [newsvendorPullbackPolicy_apply P h0 hiid hπQ_adm ha, deterministicPolicy_apply,
      deterministicPolicy_apply, PMF.pure_apply, PMF.pure_apply,
      newsvendorPullbackDeterministic_apply]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  · rw [(isAdmissiblePolicy_newsvendorPullbackPolicy P h0 hiid _).apply_eq_zero ha,
      hdet_adm.apply_eq_zero ha]

/-- If `deterministicPolicy dQ` is optimal for `newsvendorQuotientMDP P h0 hiid` at $\gamma = 0$,
then `deterministicPolicy (newsvendorPullbackDeterministic P h0 hiid dQ)` is optimal for
`newsvendorMDP P` at $\gamma = 0$. -/
theorem isOptimalPolicy_deterministic_newsvendorPullbackDeterministic (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations)
    {dQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → ℤ}
    (hdQ : (newsvendorQuotientMDP P h0 hiid).IsOptimalPolicy 0 (deterministicPolicy dQ)) :
    (newsvendorMDP P).IsOptimalPolicy 0
      (deterministicPolicy (newsvendorPullbackDeterministic P h0 hiid dQ)) := by
  have hdQ_adm : ∀ q, dQ q ∈ (newsvendorQuotientMDP P h0 hiid).admissible q :=
    ((newsvendorQuotientMDP P h0 hiid).isAdmissiblePolicy_deterministicPolicy_iff).mp
      (((newsvendorQuotientMDP P h0 hiid).isOptimalPolicy_iff.mp hdQ).1)
  rw [← newsvendorPullbackPolicy_deterministicPolicy P h0 hiid hdQ_adm]
  exact isOptimalPolicy_newsvendorPullbackPolicy P h0 hiid hdQ

/-- Nonemptiness of the optimal policy set $\Pi_*(\overline{\mathcal{M}''})$ of the quotient MDP
at discount factor $\gamma = 0$. -/
theorem exists_optimalPolicy_newsvendorQuotientMDP (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations) :
    ∃ dQ : Quotient (relabeledNewsvendorVisibleSymmetry P h0 hiid).stateRel → ℤ,
      (newsvendorQuotientMDP P h0 hiid).IsOptimalPolicy 0 (deterministicPolicy dQ) :=
  (newsvendorQuotientMDP P h0 hiid).exists_isOptimalPolicy_deterministic le_rfl zero_lt_one

/-- Nonemptiness of the optimal policy set $\Pi_*(\mathcal{M})$ of the multi-period newsvendor
MDP at discount factor $\gamma = 0$, obtained by pulling back an optimal deterministic quotient
policy. -/
theorem exists_optimalPolicy_newsvendorMDP (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) (hiid : P.IsIIDDeviations) :
    ∃ d : ℕ → ℤ, (newsvendorMDP P).IsOptimalPolicy 0 (deterministicPolicy d) := by
  obtain ⟨dQ, hdQ⟩ := exists_optimalPolicy_newsvendorQuotientMDP P h0 hiid
  exact ⟨newsvendorPullbackDeterministic P h0 hiid dQ,
    isOptimalPolicy_deterministic_newsvendorPullbackDeterministic P h0 hiid hdQ⟩

end PolicyPullback

section WorkedExample

private def exampleDevSupport : Finset ℤ := {-1, 0, 1}

private def exampleDevPMF : PMF ℤ :=
  PMF.ofFinset (fun d : ℤ ↦ if d ∈ exampleDevSupport then (3 : ℝ≥0∞)⁻¹ else 0) exampleDevSupport
    (by
      simp only [exampleDevSupport, Finset.mem_insert, Finset.mem_singleton]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      simp only [true_or, or_true, ↓reduceIte]
      have h3 : (3 : ℝ≥0∞) ≠ 0 := by norm_num
      have h3top : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.coe_ne_top
      calc
        (3 : ℝ≥0∞)⁻¹ + ((3 : ℝ≥0∞)⁻¹ + (3 : ℝ≥0∞)⁻¹) = 3 * (3 : ℝ≥0∞)⁻¹ := by ring
        _ = 1 := ENNReal.mul_inv_cancel h3 h3top)
    (fun d hd ↦ by simp [hd])

private def exampleForecast : ℕ → ℤ
  | 0 => 10
  | 1 => 20
  | _ + 2 => 15

private lemma exampleForecast_bounds (t : ℕ) :
    10 ≤ exampleForecast t ∧ exampleForecast t ≤ 20 := by
  rcases t with _ | _ | t <;> simp [exampleForecast]

/-- Worked newsvendor parameter instance with forecasts $F_0 = 10$, $F_1 = 20$, $F_2 = 15$ (and
$F_t = 15$ for $t \ge 2$), uniform deviations on $\mathbb{Z}_\delta = \{-1, 0, 1\}$, purchase cost
$C_p = 5$, and selling price $C_s = 7$. -/
def exampleNewsvendorParams : NewsvendorParams where
  devSupport := exampleDevSupport
  devSupport_nonempty := ⟨0, by simp [exampleDevSupport]⟩
  devPMF _ := exampleDevPMF
  devPMF_support _ d hne := by
    by_contra hd
    exact hne (by simp [exampleDevPMF, hd])
  forecast := exampleForecast
  demandBound := 25
  demand_nonneg t d hd := by
    obtain ⟨hlo, _⟩ := exampleForecast_bounds t
    simp only [exampleDevSupport, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact_mod_cast (show (0 : ℤ) ≤ exampleForecast t + -1 by omega)
    · exact_mod_cast (show (0 : ℤ) ≤ exampleForecast t + 0 by omega)
    · exact_mod_cast (show (0 : ℤ) ≤ exampleForecast t + 1 by omega)
  demand_lt_bound t d hd := by
    obtain ⟨_, hhi⟩ := exampleForecast_bounds t
    simp only [exampleDevSupport, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact_mod_cast (show exampleForecast t + -1 < 25 by omega)
    · exact_mod_cast (show exampleForecast t + 0 < 25 by omega)
    · exact_mod_cast (show exampleForecast t + 1 < 25 by omega)
  purchaseCost := 5
  sellingPrice := 7
  purchaseCost_pos := by norm_num
  purchaseCost_lt_sellingPrice := by norm_num

/-- `0` belongs to `exampleNewsvendorParams.devSupport`. -/
lemma exampleNewsvendorParams_zero_mem_devSupport :
    (0 : ℤ) ∈ exampleNewsvendorParams.devSupport := by
  simp [exampleNewsvendorParams, exampleDevSupport]

/-- `exampleNewsvendorParams` has i.i.d. uniform demand deviations on `{-1, 0, 1}`. -/
lemma exampleNewsvendorParams_isIIDDeviations :
    exampleNewsvendorParams.IsIIDDeviations :=
  ⟨exampleDevPMF, fun _ ↦ rfl⟩

/-- Exact numerical values of the shaped reward $R'_0(a, d) = R_0(a, d) - R_0(10, d)$ at state
$s_0$ ($F_0 = 10$) across all admissible orders $a \in \{9, 10, 11\}$ and deviations
$d \in \{-1, 0, 1\}$. -/
theorem exampleNewsvendorParams_shapedReward_values :
    exampleNewsvendorParams.shapedNewsvendorReward 0 9 (-1) = 5 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 9 0 = -2 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 9 1 = -2 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 10 (-1) = 0 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 10 0 = 0 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 10 1 = 0 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 11 (-1) = -5 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 11 0 = -5 ∧
    exampleNewsvendorParams.shapedNewsvendorReward 0 11 1 = 2 := by
  simp only [NewsvendorParams.shapedNewsvendorReward_apply,
    NewsvendorParams.dailyProfitReward_apply, exampleNewsvendorParams, exampleForecast]
  norm_num

/-- State-independent expected immediate rewards in `relabeledNewsvendorMDP exampleNewsvendorParams`
for the three relabeled actions $a' \in \{-1, 0, 1\}$ at every day $t \in \mathbb{N}$:
$1/3$ for $a' = -1$, $0$ for $a' = 0$, and $-8/3$ for $a' = 1$. -/
theorem exampleNewsvendorParams_relabeled_expectedReward (t : ℕ)
    (hm1 : (-1 : ℤ) ∈
      (relabeledNewsvendorMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport).admissible t)
    (h0a : (0 : ℤ) ∈
      (relabeledNewsvendorMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport).admissible t)
    (hp1 : (1 : ℤ) ∈
      (relabeledNewsvendorMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport).admissible t) :
    (relabeledNewsvendorMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport).expectedReward t (-1) hm1 = 1 / 3 ∧
    (relabeledNewsvendorMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport).expectedReward t 0 h0a = 0 ∧
    (relabeledNewsvendorMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport).expectedReward t 1 hp1 = -8 / 3 := by
  let M'' := relabeledNewsvendorMDP exampleNewsvendorParams
    exampleNewsvendorParams_zero_mem_devSupport
  have hexp : ∀ (a' : ℤ) (ha' : a' ∈ M''.admissible t),
      M''.expectedReward t a' ha' =
        (1 / 3 : ℝ) *
          (exampleNewsvendorParams.shapedNewsvendorReward t (a' + exampleForecast t) (-1) +
           exampleNewsvendorParams.shapedNewsvendorReward t (a' + exampleForecast t) 0 +
           exampleNewsvendorParams.shapedNewsvendorReward t (a' + exampleForecast t) 1) := by
    intro a' ha'
    have hrew := newsvendorMDPWithReward_expectedReward exampleNewsvendorParams
      exampleNewsvendorParams.shapedNewsvendorReward
      (exampleNewsvendorParams.isBounded_rewardRange_shapedNewsvendorReward
        exampleNewsvendorParams_zero_mem_devSupport)
      t (a' + exampleForecast t) (by
        rw [newsvendorMDPWithReward_admissible, add_comm]
        exact exampleNewsvendorParams.forecast_add_mem_admissibleOrders t ha')
    have hdyn_eq : M''.dyn t a' ha' =
        (newsvendorMDPWithReward exampleNewsvendorParams
          exampleNewsvendorParams.shapedNewsvendorReward
          (exampleNewsvendorParams.isBounded_rewardRange_shapedNewsvendorReward
            exampleNewsvendorParams_zero_mem_devSupport)).dyn t (a' + exampleForecast t)
          (by
            rw [newsvendorMDPWithReward_admissible, add_comm]
            exact exampleNewsvendorParams.forecast_add_mem_admissibleOrders t ha') := rfl
    rw [CountableMDP.expectedReward_def, hdyn_eq, ← CountableMDP.expectedReward_def, hrew]
    change ∑ d ∈ exampleDevSupport,
      (exampleDevPMF d).toReal *
        exampleNewsvendorParams.shapedNewsvendorReward t (a' + exampleForecast t) d = _
    rw [exampleDevSupport, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton]
    simp only [exampleDevPMF, PMF.ofFinset_apply, exampleDevSupport, Finset.mem_insert,
      Finset.mem_singleton, true_or, or_true, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hexp (-1) hm1]
    have hfor : exampleForecast t = exampleNewsvendorParams.forecast t := rfl
    rw [hfor, exampleNewsvendorParams.shapedNewsvendorReward_forecast_add,
      exampleNewsvendorParams.shapedNewsvendorReward_forecast_add,
      exampleNewsvendorParams.shapedNewsvendorReward_forecast_add]
    simp only [exampleNewsvendorParams]
    norm_num
  · rw [hexp 0 h0a]
    have hfor : exampleForecast t = exampleNewsvendorParams.forecast t := rfl
    rw [hfor, exampleNewsvendorParams.shapedNewsvendorReward_forecast_add,
      exampleNewsvendorParams.shapedNewsvendorReward_forecast_add,
      exampleNewsvendorParams.shapedNewsvendorReward_forecast_add]
    simp only [exampleNewsvendorParams]
    norm_num
  · rw [hexp 1 hp1]
    have hfor : exampleForecast t = exampleNewsvendorParams.forecast t := rfl
    rw [hfor, exampleNewsvendorParams.shapedNewsvendorReward_forecast_add,
      exampleNewsvendorParams.shapedNewsvendorReward_forecast_add,
      exampleNewsvendorParams.shapedNewsvendorReward_forecast_add]
    simp only [exampleNewsvendorParams]
    norm_num

/-- In the single-state quotient MDP `newsvendorQuotientMDP exampleNewsvendorParams`, constantly
choosing deviation offset `-1` is optimal at discount factor $\gamma = 0$. -/
theorem exampleNewsvendorParams_quotient_optimal :
    (newsvendorQuotientMDP exampleNewsvendorParams
        exampleNewsvendorParams_zero_mem_devSupport
        exampleNewsvendorParams_isIIDDeviations).IsOptimalPolicy 0
      (deterministicPolicy fun _ ↦ (-1 : ℤ)) := by
  let h0 := exampleNewsvendorParams_zero_mem_devSupport
  let hiid := exampleNewsvendorParams_isIIDDeviations
  let Q := newsvendorQuotientMDP exampleNewsvendorParams h0 hiid
  let sym := relabeledNewsvendorVisibleSymmetry exampleNewsvendorParams h0 hiid
  have hsimple := relabeledNewsvendorVisibleSymmetry_isSimple exampleNewsvendorParams h0 hiid
  have hexp_mk : ∀ (t : ℕ) (a' : ℤ) (ha' : a' ∈ Q.admissible (Quotient.mk sym.stateRel t)),
      Q.expectedReward (Quotient.mk sym.stateRel t) a' ha' =
        (relabeledNewsvendorMDP exampleNewsvendorParams h0).expectedReward t a'
          ((mem_newsvendorQuotientMDP_admissible_iff exampleNewsvendorParams h0 hiid _ a').mp
            ha') := by
    intro t a' ha'
    have ha_t : a' ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t :=
      (mem_newsvendorQuotientMDP_admissible_iff exampleNewsvendorParams h0 hiid _ a').mp ha'
    have hq_exp := sym.simpleQuotientMDP_expectedReward_mk hsimple t a' ha_t
    have heq_ha : ha' = (sym.simpleQuotientMDP_admissible_mk hsimple t).symm ▸ ha_t :=
      Subsingleton.elim _ _
    change (sym.simpleQuotientMDP hsimple).expectedReward _ a' ha' = _
    rw [heq_ha, hq_exp]
  have hd_adm : Q.IsAdmissiblePolicy (deterministicPolicy fun _ ↦ (-1 : ℤ)) := by
    rw [Q.isAdmissiblePolicy_deterministicPolicy_iff]
    intro q
    rw [newsvendorQuotientMDP_admissible]
    simp [exampleNewsvendorParams, exampleDevSupport]
  have hdet_val : ∀ q : Quotient sym.stateRel,
      Q.valueFn 0 (deterministicPolicy fun _ ↦ (-1 : ℤ)) q = 1 / 3 := fun q ↦ by
    refine Quotient.inductionOn q fun t ↦ ?_
    have hm1_t : (-1 : ℤ) ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t := by
      simp [exampleNewsvendorParams, exampleDevSupport]
    have h0_t : (0 : ℤ) ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t := by
      simp [exampleNewsvendorParams, exampleDevSupport]
    have hp1_t : (1 : ℤ) ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t := by
      simp [exampleNewsvendorParams, exampleDevSupport]
    obtain ⟨hexp_m1, _, _⟩ :=
      exampleNewsvendorParams_relabeled_expectedReward t hm1_t h0_t hp1_t
    have hm1_q : (-1 : ℤ) ∈ Q.admissible (Quotient.mk sym.stateRel t) := by
      rw [newsvendorQuotientMDP_admissible]
      simp [exampleNewsvendorParams, exampleDevSupport]
    rw [Q.valueFn_zero_discount hd_adm (Quotient.mk sym.stateRel t),
      Finset.sum_eq_single ⟨-1, hm1_q⟩]
    · simp only [deterministicPolicy_apply, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
        hexp_mk t (-1) hm1_q, hexp_m1]
    · intro ⟨a', _⟩ _ hne
      have hne' : a' ≠ -1 := fun h ↦ hne (Subtype.ext h)
      rw [deterministicPolicy_apply, PMF.pure_apply]
      split_ifs with h
      · exact absurd h hne'
      · simp
    · intro hnot
      exact absurd (Finset.mem_attach _ _) hnot
  have hle : ∀ (πQ : Quotient sym.stateRel → PMF ℤ) (hπQ : Q.IsAdmissiblePolicy πQ)
      (q : Quotient sym.stateRel),
      Q.valueFn 0 πQ q ≤ Q.valueFn 0 (deterministicPolicy fun _ ↦ (-1 : ℤ)) q := by
    intro πQ hπQ q
    rw [Q.valueFn_zero_discount hπQ q, hdet_val q]
    refine Quotient.inductionOn q fun t ↦ ?_
    have hm1_t : (-1 : ℤ) ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t := by
      simp [exampleNewsvendorParams, exampleDevSupport]
    have h0_t : (0 : ℤ) ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t := by
      simp [exampleNewsvendorParams, exampleDevSupport]
    have hp1_t : (1 : ℤ) ∈ (relabeledNewsvendorMDP exampleNewsvendorParams h0).admissible t := by
      simp [exampleNewsvendorParams, exampleDevSupport]
    obtain ⟨hexp_m1, hexp_0, hexp_p1⟩ :=
      exampleNewsvendorParams_relabeled_expectedReward t hm1_t h0_t hp1_t
    let qt := Quotient.mk sym.stateRel t
    have hbound : ∀ a ∈ (Q.admissible qt).attach,
        (πQ qt a.1).toReal * Q.expectedReward qt a.1 a.2 ≤ (πQ qt a.1).toReal * (1 / 3 : ℝ) := by
      rintro ⟨a', ha'⟩ _
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [hexp_mk t a' ha']
      have ha_mem : a' ∈ exampleDevSupport :=
        (mem_newsvendorQuotientMDP_admissible_iff exampleNewsvendorParams h0 hiid qt a').mp ha'
      simp only [exampleDevSupport, Finset.mem_insert, Finset.mem_singleton] at ha_mem
      rcases ha_mem with rfl | rfl | rfl
      · rw [hexp_m1]
      · rw [hexp_0]
        norm_num
      · rw [hexp_p1]
        norm_num
    calc
      ∑ a ∈ (Q.admissible qt).attach, (πQ qt a.1).toReal * Q.expectedReward qt a.1 a.2
        ≤ ∑ a ∈ (Q.admissible qt).attach, (πQ qt a.1).toReal * (1 / 3 : ℝ) :=
          Finset.sum_le_sum hbound
      _ = ∑ a ∈ Q.admissible qt, (πQ qt a).toReal * (1 / 3 : ℝ) :=
          Finset.sum_attach (Q.admissible qt) fun a ↦ (πQ qt a).toReal * (1 / 3 : ℝ)
      _ = (∑ a ∈ Q.admissible qt, (πQ qt a).toReal) * (1 / 3 : ℝ) := (Finset.sum_mul _ _ _).symm
      _ = 1 / 3 := by rw [hπQ.sum_toReal_eq_one qt, one_mul]
  rw [Q.isOptimalPolicy_iff]
  refine ⟨hd_adm, fun q ↦ le_antisymm (Q.valueFn_le_optValueFn le_rfl zero_lt_one hd_adm q) ?_⟩
  rw [optValueFn_def]
  refine csSup_le ⟨_, ⟨⟨deterministicPolicy fun _ ↦ (-1 : ℤ), hd_adm⟩, rfl⟩⟩ ?_
  rintro _ ⟨⟨πQ, hπQ⟩, rfl⟩
  exact hle πQ hπQ q

/-- Joint non-vacuity and worked reduction theorem: pulling back the constant quotient selector
`dQ(_) = -1` produces the optimal daily order policy $d^*(t) = F_t - 1$ for
`newsvendorMDP exampleNewsvendorParams` at $\gamma = 0$, ordering $9$, $19$, and $14$ newspapers
on days $0$, $1$, and $2$. -/
theorem exampleNewsvendorParams_pullback_optimal :
    let dStar := newsvendorPullbackDeterministic exampleNewsvendorParams
      exampleNewsvendorParams_zero_mem_devSupport exampleNewsvendorParams_isIIDDeviations
      (fun _ ↦ (-1 : ℤ))
    (newsvendorMDP exampleNewsvendorParams).IsOptimalPolicy 0 (deterministicPolicy dStar) ∧
      dStar 0 = 9 ∧ dStar 1 = 19 ∧ dStar 2 = 14 := by
  dsimp only
  refine ⟨isOptimalPolicy_deterministic_newsvendorPullbackDeterministic
      exampleNewsvendorParams exampleNewsvendorParams_zero_mem_devSupport
      exampleNewsvendorParams_isIIDDeviations exampleNewsvendorParams_quotient_optimal, ?_, ?_, ?_⟩
  · rw [newsvendorPullbackDeterministic_apply]
    simp [exampleNewsvendorParams, exampleForecast]
  · rw [newsvendorPullbackDeterministic_apply]
    simp [exampleNewsvendorParams, exampleForecast]
  · rw [newsvendorPullbackDeterministic_apply]
    simp [exampleNewsvendorParams, exampleForecast]

end WorkedExample

end Papers.arxiv_2209_10295

end
