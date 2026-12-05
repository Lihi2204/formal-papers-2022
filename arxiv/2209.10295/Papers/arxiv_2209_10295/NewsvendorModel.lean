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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.VisibleSymmetry

/-!
# Multi-Period Newsvendor Model as a Countable-State MDP

Formalization of the infinite-horizon multi-period newsvendor model and its formulation as a
countable-state Markov decision process (`ProbabilityTheory.CountableMDP ℕ ℤ`) under standard Lean
axioms, together with the reward-shift condition for general reward functions and the absence of
visible symmetries in general.

## Main declarations

- `Papers.arxiv_2209_10295.NewsvendorParams`: parameter bundle `(devSupport, devPMF, forecast,
  demandBound, purchaseCost, sellingPrice)` for the multi-period newsvendor problem.
- `Papers.arxiv_2209_10295.NewsvendorParams.IsIIDDeviations`,
  `Papers.arxiv_2209_10295.NewsvendorParams.admissibleOrders`,
  `Papers.arxiv_2209_10295.NewsvendorParams.dailyProfitReward`,
  `Papers.arxiv_2209_10295.NewsvendorParams.HasRewardShiftCondition`,
  `Papers.arxiv_2209_10295.NewsvendorParams.dailyProfitReward_hasRewardShiftCondition`:
  i.i.d. deviation predicate, admissible order sets $F_t + \mathbb{Z}_\delta$, daily profit reward
  $R_t(a, d) = \min\{F_t + d, a\} C_s - a C_p$, and the general reward-shift condition.
- `Papers.arxiv_2209_10295.newsvendorMDPWithReward`,
  `Papers.arxiv_2209_10295.newsvendorMDP`,
  `Papers.arxiv_2209_10295.newsvendorMDPWithReward_dyn_apply`,
  `Papers.arxiv_2209_10295.newsvendorMDPWithReward_stateTrans`,
  `Papers.arxiv_2209_10295.newsvendorMDPWithReward_expectedReward`,
  `Papers.arxiv_2209_10295.newsvendorMDP_valueFn_zero_discount`: countable-state MDP
  realization, transition dynamics, expected reward, and zero-discount policy value formula.
- `Papers.arxiv_2209_10295.visibleSymmetry_stateRel_shift`,
  `Papers.arxiv_2209_10295.visibleSymmetry_implies_forecast_eq`,
  `Papers.arxiv_2209_10295.exists_newsvendorMDP_no_nontrivial_visibleSymmetry`: time-shift
  propagation of visible state equivalences, forecast equality under i.i.d. deviations, and a
  concrete bounded aperiodic instance admitting no nontrivial visible symmetry.

## Source correspondence

Corresponds to `sn-article.tex`
(`\label{subsection - The Newsvendor Problem as an MDP}`, lines 648–758 of `arXiv:2209.10295`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.CountableMDP Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10295

section ParametersAndRewards

/-- Parameter bundle for a multi-period newsvendor problem: finite nonempty deviation support
$\mathbb{Z}_\delta \subseteq \mathbb{Z}$, time-indexed deviation distributions $\delta_t$,
forecasts $F_t \in \mathbb{Z}$, uniform demand upper bound $C$, purchase cost $C_p > 0$, and
selling price $C_s > C_p$. -/
@[ext]
structure NewsvendorParams where
  /-- Finite support $\mathbb{Z}_\delta \subseteq \mathbb{Z}$ of daily demand deviations. -/
  devSupport : Finset ℤ
  /-- The deviation support $\mathbb{Z}_\delta$ is nonempty. -/
  devSupport_nonempty : devSupport.Nonempty
  /-- Probability mass function of the deviation $\delta_t$ at each day $t \in \mathbb{N}$. -/
  devPMF : ℕ → PMF ℤ
  /-- Every deviation receiving positive mass under `devPMF t` belongs to `devSupport`. -/
  devPMF_support : ∀ (t : ℕ) (d : ℤ), devPMF t d ≠ 0 → d ∈ devSupport
  /-- Demand forecast $F_t$ at day $t \in \mathbb{N}$. -/
  forecast : ℕ → ℤ
  /-- Strict upper bound $C$ on realized daily demand $F_t + d$. -/
  demandBound : ℝ
  /-- Realized demand $F_t + d$ is nonnegative for all $t \in \mathbb{N}$ and
  $d \in \mathbb{Z}_\delta$. -/
  demand_nonneg : ∀ (t : ℕ) (d : ℤ), d ∈ devSupport → (0 : ℝ) ≤ ((forecast t + d : ℤ) : ℝ)
  /-- Realized demand $F_t + d$ is strictly bounded by $C$ for all $t \in \mathbb{N}$ and
  $d \in \mathbb{Z}_\delta$. -/
  demand_lt_bound : ∀ (t : ℕ) (d : ℤ), d ∈ devSupport → ((forecast t + d : ℤ) : ℝ) < demandBound
  /-- Purchase cost $C_p$ per newspaper. -/
  purchaseCost : ℝ
  /-- Selling price $C_s$ per newspaper. -/
  sellingPrice : ℝ
  /-- Purchase cost $C_p$ is strictly positive. -/
  purchaseCost_pos : 0 < purchaseCost
  /-- Purchase cost $C_p$ is strictly less than selling price $C_s$. -/
  purchaseCost_lt_sellingPrice : purchaseCost < sellingPrice

namespace NewsvendorParams

variable (P : NewsvendorParams)

/-- Selling price $C_s$ is strictly positive. -/
lemma sellingPrice_pos : 0 < P.sellingPrice :=
  P.purchaseCost_pos.trans P.purchaseCost_lt_sellingPrice

/-- Strict demand upper bound $C$ is strictly positive. -/
lemma demandBound_pos : 0 < P.demandBound := by
  obtain ⟨d₀, hd₀⟩ := P.devSupport_nonempty
  exact (P.demand_nonneg 0 d₀ hd₀).trans_lt (P.demand_lt_bound 0 d₀ hd₀)

/-- Outside `P.devSupport`, the deviation distribution `P.devPMF t` assigns probability zero. -/
lemma devPMF_apply_eq_zero (t : ℕ) {d : ℤ} (hd : d ∉ P.devSupport) : P.devPMF t d = 0 := by
  by_contra hne
  exact hd (P.devPMF_support t d hne)

/-- The real deviation probabilities `(P.devPMF t d).toReal` sum to `1` over `d ∈ P.devSupport`. -/
lemma sum_devPMF_toReal_eq_one (t : ℕ) :
    ∑ d ∈ P.devSupport, (P.devPMF t d).toReal = 1 := by
  have hsum : ∑ d ∈ P.devSupport, P.devPMF t d = 1 := by
    rw [← (P.devPMF t).tsum_coe]
    exact (tsum_eq_sum (s := P.devSupport) fun d hd ↦ P.devPMF_apply_eq_zero t hd).symm
  rw [← ENNReal.toReal_sum fun d _ ↦ (P.devPMF t).apply_ne_top d, hsum, ENNReal.toReal_one]

/-- Predicate asserting that the deviation distributions `(P.devPMF t)_{t : ℕ}` are identically
distributed across all days $t \in \mathbb{N}$. -/
@[expose]
def IsIIDDeviations : Prop :=
  ∃ μ : PMF ℤ, ∀ t : ℕ, P.devPMF t = μ

/-- Definitional unfolding of `NewsvendorParams.IsIIDDeviations`. -/
lemma isIIDDeviations_def :
    P.IsIIDDeviations = (∃ μ : PMF ℤ, ∀ t : ℕ, P.devPMF t = μ) := rfl

/-- Characterization of `NewsvendorParams.IsIIDDeviations`. -/
@[simp, grind =]
lemma isIIDDeviations_iff :
    P.IsIIDDeviations ↔ ∃ μ : PMF ℤ, ∀ t : ℕ, P.devPMF t = μ := Iff.rfl

/-- Set of admissible order quantities $\mathcal{A}(s_t) = F_t + \mathbb{Z}_\delta$ on day $t$. -/
@[expose]
def admissibleOrders (t : ℕ) : Finset ℤ :=
  P.devSupport.image fun d ↦ P.forecast t + d

/-- Definitional unfolding of `NewsvendorParams.admissibleOrders`. -/
lemma admissibleOrders_def (t : ℕ) :
    P.admissibleOrders t = P.devSupport.image fun d ↦ P.forecast t + d := rfl

/-- Membership characterization for `NewsvendorParams.admissibleOrders`. -/
@[simp, grind =]
lemma mem_admissibleOrders_iff {t : ℕ} {a : ℤ} :
    a ∈ P.admissibleOrders t ↔ ∃ d ∈ P.devSupport, P.forecast t + d = a :=
  Finset.mem_image

/-- Every day $t$ admits at least one admissible order quantity. -/
lemma admissibleOrders_nonempty (t : ℕ) : (P.admissibleOrders t).Nonempty :=
  P.devSupport_nonempty.image _

/-- Shifting the forecast $F_t$ by any deviation $d \in \mathbb{Z}_\delta$ produces an admissible
order on day $t$. -/
lemma forecast_add_mem_admissibleOrders (t : ℕ) {d : ℤ} (hd : d ∈ P.devSupport) :
    P.forecast t + d ∈ P.admissibleOrders t :=
  (P.mem_admissibleOrders_iff).mpr ⟨d, hd, rfl⟩

/-- Subtracting $F_t$ from any admissible order $a \in \mathcal{A}(s_t)$ yields a deviation in
$\mathbb{Z}_\delta$. -/
lemma sub_forecast_mem_devSupport {t : ℕ} {a : ℤ} (ha : a ∈ P.admissibleOrders t) :
    a - P.forecast t ∈ P.devSupport := by
  obtain ⟨d, hd, rfl⟩ := (P.mem_admissibleOrders_iff).mp ha
  simpa using hd

/-- Translating an admissible order on day $t$ by $F_l - F_t$ produces an admissible order on day
$l$. -/
lemma sub_forecast_add_forecast_mem_admissibleOrders {t : ℕ} {a : ℤ}
    (ha : a ∈ P.admissibleOrders t) (l : ℕ) :
    a - P.forecast t + P.forecast l ∈ P.admissibleOrders l := by
  rw [add_comm]
  exact P.forecast_add_mem_admissibleOrders l (P.sub_forecast_mem_devSupport ha)

/-- Every admissible order quantity $a \in \mathcal{A}(s_t)$ is nonnegative. -/
lemma admissibleOrder_nonneg {t : ℕ} {a : ℤ} (ha : a ∈ P.admissibleOrders t) :
    (0 : ℝ) ≤ (a : ℝ) := by
  obtain ⟨d, hd, rfl⟩ := (P.mem_admissibleOrders_iff).mp ha
  exact P.demand_nonneg t d hd

/-- Every admissible order quantity $a \in \mathcal{A}(s_t)$ is strictly bounded by $C$. -/
lemma admissibleOrder_lt_bound {t : ℕ} {a : ℤ} (ha : a ∈ P.admissibleOrders t) :
    (a : ℝ) < P.demandBound := by
  obtain ⟨d, hd, rfl⟩ := (P.mem_admissibleOrders_iff).mp ha
  exact P.demand_lt_bound t d hd

/-- Daily profit reward $R_t(a, d) = \min\{F_t + d, a\} C_s - a C_p$ on day $t$ for order $a$ and
demand deviation $d$. -/
@[expose]
def dailyProfitReward (t : ℕ) (a d : ℤ) : ℝ :=
  ((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice - (a : ℝ) * P.purchaseCost

/-- Definitional unfolding of `NewsvendorParams.dailyProfitReward`. -/
lemma dailyProfitReward_def (t : ℕ) (a d : ℤ) :
    P.dailyProfitReward t a d =
      ((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice - (a : ℝ) * P.purchaseCost := rfl

/-- Evaluation formula for `NewsvendorParams.dailyProfitReward`. -/
@[simp, grind =]
lemma dailyProfitReward_apply (t : ℕ) (a d : ℤ) :
    P.dailyProfitReward t a d =
      ((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice - (a : ℝ) * P.purchaseCost := rfl

/-- Exact forecast-shift difference identity
$R_t(a' + F_t, d) - R_t(F_t, d) = (\min\{d, a'\} - \min\{d, 0\}) C_s - a' C_p$. -/
lemma dailyProfitReward_shift_sub (t : ℕ) (a' d : ℤ) :
    P.dailyProfitReward t (a' + P.forecast t) d - P.dailyProfitReward t (P.forecast t) d =
      ((min d a' - min d 0 : ℤ) : ℝ) * P.sellingPrice - (a' : ℝ) * P.purchaseCost := by
  have h1 : min (P.forecast t + d) (a' + P.forecast t) = min d a' + P.forecast t := by
    rw [add_comm (P.forecast t) d, min_add_add_right]
  have h2 : min (P.forecast t + d) (P.forecast t) = min d 0 + P.forecast t := by
    calc
      min (P.forecast t + d) (P.forecast t) = min (d + P.forecast t) (0 + P.forecast t) := by
        rw [add_comm (P.forecast t) d, zero_add]
      _ = min d 0 + P.forecast t := min_add_add_right d 0 (P.forecast t)
  simp only [dailyProfitReward_apply, h1, h2, Int.cast_add, Int.cast_sub]
  ring

/-- Deterministic optimality at zero deviation: $R_t(a, 0) \le R_t(F_t, 0)$ for all
$a \in \mathbb{Z}$ since $0 < C_p < C_s$. -/
lemma dailyProfitReward_zero_le_forecast (t : ℕ) (a : ℤ) :
    P.dailyProfitReward t a 0 ≤ P.dailyProfitReward t (P.forecast t) 0 := by
  simp only [dailyProfitReward_apply, add_zero]
  by_cases ha : a ≤ P.forecast t
  · have hmin : min (P.forecast t) a = a := min_eq_right ha
    have haR : (a : ℝ) ≤ (P.forecast t : ℝ) := Int.cast_le.mpr ha
    have hdiff : 0 < P.sellingPrice - P.purchaseCost := sub_pos.mpr P.purchaseCost_lt_sellingPrice
    rw [hmin, min_self]
    nlinarith
  · push Not at ha
    have hmin : min (P.forecast t) a = P.forecast t := min_eq_left (le_of_lt ha)
    have haR : (P.forecast t : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr (le_of_lt ha)
    have hp : 0 < P.purchaseCost := P.purchaseCost_pos
    rw [hmin, min_self]
    nlinarith

/-- General reward-shift condition for a time-dependent reward function `rew : ℕ → ℤ → ℤ → ℝ`:
there exists a common offset $x \in \mathbb{Z}_\delta$ such that $x + F_t$ maximizes `rew t · 0`
on $\mathcal{A}(s_t)$ for every $t$, and the centered differences
$\mathrm{rew}_t(a, d) - \mathrm{rew}_t(x + F_t, d)$ are invariant under forecast translation
$a \mapsto a - F_t + F_l$. -/
@[expose]
def HasRewardShiftCondition (rew : ℕ → ℤ → ℤ → ℝ) : Prop :=
  ∃ x ∈ P.devSupport,
    (∀ t : ℕ, ∀ a ∈ P.admissibleOrders t, rew t a 0 ≤ rew t (x + P.forecast t) 0) ∧
    (∀ (t l : ℕ) (a : ℤ), a ∈ P.admissibleOrders t → ∀ d ∈ P.devSupport,
      rew t a d - rew t (x + P.forecast t) d =
        rew l (a - P.forecast t + P.forecast l) d - rew l (x + P.forecast l) d)

/-- Definitional unfolding of `NewsvendorParams.HasRewardShiftCondition`. -/
lemma hasRewardShiftCondition_def (rew : ℕ → ℤ → ℤ → ℝ) :
    P.HasRewardShiftCondition rew =
      (∃ x ∈ P.devSupport,
        (∀ t : ℕ, ∀ a ∈ P.admissibleOrders t, rew t a 0 ≤ rew t (x + P.forecast t) 0) ∧
        (∀ (t l : ℕ) (a : ℤ), a ∈ P.admissibleOrders t → ∀ d ∈ P.devSupport,
          rew t a d - rew t (x + P.forecast t) d =
            rew l (a - P.forecast t + P.forecast l) d - rew l (x + P.forecast l) d)) := rfl

/-- Characterization of `NewsvendorParams.HasRewardShiftCondition`. -/
@[simp, grind =]
lemma hasRewardShiftCondition_iff {rew : ℕ → ℤ → ℤ → ℝ} :
    P.HasRewardShiftCondition rew ↔
      ∃ x ∈ P.devSupport,
        (∀ t : ℕ, ∀ a ∈ P.admissibleOrders t, rew t a 0 ≤ rew t (x + P.forecast t) 0) ∧
        (∀ (t l : ℕ) (a : ℤ), a ∈ P.admissibleOrders t → ∀ d ∈ P.devSupport,
          rew t a d - rew t (x + P.forecast t) d =
            rew l (a - P.forecast t + P.forecast l) d - rew l (x + P.forecast l) d) := Iff.rfl

/-- When $0 \in \mathbb{Z}_\delta$, the standard daily profit reward `P.dailyProfitReward` satisfies
`P.HasRewardShiftCondition` with offset $x = 0$. -/
theorem dailyProfitReward_hasRewardShiftCondition (h0 : (0 : ℤ) ∈ P.devSupport) :
    P.HasRewardShiftCondition P.dailyProfitReward := by
  refine ⟨0, h0, ?_, ?_⟩
  · intro t a _
    rw [zero_add]
    exact P.dailyProfitReward_zero_le_forecast t a
  · intro t l a _ d _
    have ht : a = (a - P.forecast t) + P.forecast t := (sub_add_cancel a (P.forecast t)).symm
    rw [zero_add, zero_add]
    conv_lhs => rw [ht]
    rw [P.dailyProfitReward_shift_sub t (a - P.forecast t) d,
      P.dailyProfitReward_shift_sub l (a - P.forecast t) d]

/-- Set of all possible scalar rewards $\bigcup_{t \in \mathbb{N}} \mathrm{rew}_t(\mathcal{A}(s_t),
\mathbb{Z}_\delta)$ across all days, admissible orders, and deviations. -/
@[expose]
def rewardRange (rew : ℕ → ℤ → ℤ → ℝ) : Set ℝ :=
  {r : ℝ | ∃ (t : ℕ) (a : ℤ) (d : ℤ), a ∈ P.admissibleOrders t ∧ d ∈ P.devSupport ∧ rew t a d = r}

/-- Definitional unfolding of `NewsvendorParams.rewardRange`. -/
lemma rewardRange_def (rew : ℕ → ℤ → ℤ → ℝ) :
    P.rewardRange rew =
      {r : ℝ | ∃ (t : ℕ) (a : ℤ) (d : ℤ),
        a ∈ P.admissibleOrders t ∧ d ∈ P.devSupport ∧ rew t a d = r} := rfl

/-- Membership characterization for `NewsvendorParams.rewardRange`. -/
@[simp, grind =]
lemma mem_rewardRange_iff {rew : ℕ → ℤ → ℤ → ℝ} {r : ℝ} :
    r ∈ P.rewardRange rew ↔
      ∃ (t : ℕ) (a : ℤ) (d : ℤ), a ∈ P.admissibleOrders t ∧ d ∈ P.devSupport ∧ rew t a d = r :=
  Iff.rfl

/-- Uniform boundedness of `P.rewardRange P.dailyProfitReward` by $C(C_s + C_p)$. -/
theorem isBounded_rewardRange_dailyProfitReward :
    Bornology.IsBounded (P.rewardRange P.dailyProfitReward) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ))
    (r := P.demandBound * (P.sellingPrice + P.purchaseCost))).subset fun r hr ↦ ?_
  obtain ⟨t, a, d, ha, hd, rfl⟩ := hr
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, dailyProfitReward_apply]
  have hd_nonneg : (0 : ℝ) ≤ ((P.forecast t + d : ℤ) : ℝ) := P.demand_nonneg t d hd
  have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := P.admissibleOrder_nonneg ha
  have ha_lt : (a : ℝ) < P.demandBound := P.admissibleOrder_lt_bound ha
  have hmin_nonneg : (0 : ℝ) ≤ ((min (P.forecast t + d) a : ℤ) : ℝ) := by
    by_cases hle : P.forecast t + d ≤ a
    · rwa [min_eq_left hle]
    · push Not at hle
      rwa [min_eq_right (le_of_lt hle)]
  have hmin_le : ((min (P.forecast t + d) a : ℤ) : ℝ) ≤ P.demandBound := by
    calc
      ((min (P.forecast t + d) a : ℤ) : ℝ) ≤ (a : ℝ) := Int.cast_le.mpr (min_le_right _ _)
      _ ≤ P.demandBound := le_of_lt ha_lt
  have hterm1 : 0 ≤ ((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice :=
    mul_nonneg hmin_nonneg (le_of_lt P.sellingPrice_pos)
  have hterm2 : 0 ≤ (a : ℝ) * P.purchaseCost :=
    mul_nonneg ha_nonneg (le_of_lt P.purchaseCost_pos)
  calc
    |((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice - (a : ℝ) * P.purchaseCost|
      ≤ |((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice| +
          |(a : ℝ) * P.purchaseCost| := abs_sub _ _
    _ = ((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice + (a : ℝ) * P.purchaseCost := by
          rw [abs_of_nonneg hterm1, abs_of_nonneg hterm2]
    _ ≤ P.demandBound * P.sellingPrice + P.demandBound * P.purchaseCost :=
          add_le_add (mul_le_mul_of_nonneg_right hmin_le (le_of_lt P.sellingPrice_pos))
            (mul_le_mul_of_nonneg_right (le_of_lt ha_lt) (le_of_lt P.purchaseCost_pos))
    _ = P.demandBound * (P.sellingPrice + P.purchaseCost) := by ring

end NewsvendorParams

end ParametersAndRewards

section CountableMDPModel

/-- Countable-state MDP realization $\mathcal{M}_{\mathrm{rew}}$ of the multi-period newsvendor
problem with state space $\mathbb{N}$ ($s_t \leftrightarrow t$), action space $\mathbb{Z}$,
admissible orders $\mathcal{A}(s_t) = F_t + \mathbb{Z}_\delta$, and reward function `rew`. -/
@[expose]
def newsvendorMDPWithReward (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) : CountableMDP ℕ ℤ where
  admissible t := P.admissibleOrders t
  admissible_nonempty t := P.admissibleOrders_nonempty t
  rewardSet := P.rewardRange rew
  rewardSet_bdd := hrew
  dyn t a _ := (P.devPMF t).map fun d ↦ (t + 1, rew t a d)
  dyn_reward_mem t a ha l r hne := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
    obtain ⟨d, hd_supp, hpair⟩ := hne
    have hd_mem : d ∈ P.devSupport := P.devPMF_support t d ((PMF.mem_support_iff _ _).mp hd_supp)
    exact ⟨t, a, d, ha, hd_mem, (Prod.ext_iff.mp hpair).2⟩

/-- Admissible action set of `newsvendorMDPWithReward P rew hrew` at state `t`. -/
@[simp, grind =]
lemma newsvendorMDPWithReward_admissible (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) (t : ℕ) :
    (newsvendorMDPWithReward P rew hrew).admissible t = P.admissibleOrders t := rfl

/-- Reward set of `newsvendorMDPWithReward P rew hrew`. -/
@[simp, grind =]
lemma newsvendorMDPWithReward_rewardSet (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) :
    (newsvendorMDPWithReward P rew hrew).rewardSet = P.rewardRange rew := rfl

/-- Transition PMF of `newsvendorMDPWithReward P rew hrew`. -/
@[simp, grind =]
lemma newsvendorMDPWithReward_dyn (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) (t : ℕ) (a : ℤ)
    (ha : a ∈ (newsvendorMDPWithReward P rew hrew).admissible t) :
    (newsvendorMDPWithReward P rew hrew).dyn t a ha =
      (P.devPMF t).map fun d ↦ (t + 1, rew t a d) := rfl

/-- Transition-reward mass formula $p(s_l, r \mid s_t, a)$ for `newsvendorMDPWithReward`. -/
lemma newsvendorMDPWithReward_dyn_apply (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) (t : ℕ) (a : ℤ)
    (ha : a ∈ (newsvendorMDPWithReward P rew hrew).admissible t) (l : ℕ) (r : ℝ) :
    (newsvendorMDPWithReward P rew hrew).dyn t a ha (l, r) =
      if l = t + 1 then
        ∑ d ∈ @Finset.filter ℤ (fun d ↦ rew t a d = r) (fun _ ↦ Classical.propDecidable _)
          P.devSupport, P.devPMF t d
      else 0 := by
  classical
  rw [newsvendorMDPWithReward_dyn, PMF.map_apply]
  by_cases hl : l = t + 1
  · subst hl
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    rw [tsum_eq_sum (s := P.devSupport), Finset.sum_filter]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      by_cases hr : r = rew t a d <;> simp [hr, eq_comm]
    · intro d hd
      simp [P.devPMF_apply_eq_zero t hd]
  · simp [hl]

/-- Deterministic next-day marginal state transition $p(s_l \mid s_t, a) = \mathbf{1}_{l = t + 1}$
for `newsvendorMDPWithReward`. -/
lemma newsvendorMDPWithReward_stateTrans (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) (t : ℕ) (a : ℤ)
    (ha : a ∈ (newsvendorMDPWithReward P rew hrew).admissible t) (l : ℕ) :
    (newsvendorMDPWithReward P rew hrew).stateTrans t a ha l = if l = t + 1 then 1 else 0 := by
  classical
  rw [CountableMDP.stateTrans_def, newsvendorMDPWithReward_dyn, PMF.map_comp, PMF.map_apply]
  by_cases hl : l = t + 1
  · subst hl
    simp
  · simp [hl]

/-- Expected immediate reward formula
$R^{\mathcal{M}}(s_t, a) = \sum_{d \in \mathbb{Z}_\delta} \mathbb{P}(\delta_t = d)\,
\mathrm{rew}_t(a, d)$ for `newsvendorMDPWithReward`. -/
lemma newsvendorMDPWithReward_expectedReward (P : NewsvendorParams) (rew : ℕ → ℤ → ℤ → ℝ)
    (hrew : Bornology.IsBounded (P.rewardRange rew)) (t : ℕ) (a : ℤ)
    (ha : a ∈ (newsvendorMDPWithReward P rew hrew).admissible t) :
    (newsvendorMDPWithReward P rew hrew).expectedReward t a ha =
      ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * rew t a d := by
  classical
  let M := newsvendorMDPWithReward P rew hrew
  have hterm : ∀ p : ℕ × ℝ,
      p.2 * (M.dyn t a ha p).toReal =
        ∑ d ∈ P.devSupport,
          if p = (t + 1, rew t a d) then rew t a d * (P.devPMF t d).toReal else 0 := by
    intro p
    rw [newsvendorMDPWithReward_dyn, PMF.map_apply,
      tsum_eq_sum (s := P.devSupport) (fun d hd ↦ by simp [P.devPMF_apply_eq_zero t hd]),
      ENNReal.toReal_sum (fun d _ ↦ by
        split_ifs
        · exact (P.devPMF t).apply_ne_top d
        · exact ENNReal.zero_ne_top),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hp : p = (t + 1, rew t a d)
    · rw [hp]
      split_ifs <;> simp
    · split_ifs; simp
  rw [CountableMDP.expectedReward_def, tsum_congr hterm]
  rw [Summable.tsum_finsetSum (fun d _ ↦
    summable_of_ne_finset_zero (s := {(t + 1, rew t a d)}) fun p hp ↦ by
      simp only [Finset.mem_singleton] at hp
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hp)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [tsum_ite_eq (t + 1, rew t a d) (fun _ ↦ rew t a d * (P.devPMF t d).toReal), mul_comm]

/-- Standard countable-state MDP $\mathcal{M}$ of the multi-period newsvendor problem using daily
profit `P.dailyProfitReward`. -/
@[expose]
def newsvendorMDP (P : NewsvendorParams) : CountableMDP ℕ ℤ :=
  newsvendorMDPWithReward P P.dailyProfitReward P.isBounded_rewardRange_dailyProfitReward

/-- Definitional unfolding of `newsvendorMDP`. -/
lemma newsvendorMDP_def (P : NewsvendorParams) :
    newsvendorMDP P =
      newsvendorMDPWithReward P P.dailyProfitReward P.isBounded_rewardRange_dailyProfitReward := rfl

/-- Admissible action set of `newsvendorMDP P` at state `t`. -/
@[simp, grind =]
lemma newsvendorMDP_admissible (P : NewsvendorParams) (t : ℕ) :
    (newsvendorMDP P).admissible t = P.admissibleOrders t := rfl

/-- Expected immediate reward formula for `newsvendorMDP P`. -/
@[simp, grind =]
lemma newsvendorMDP_expectedReward (P : NewsvendorParams) (t : ℕ) (a : ℤ)
    (ha : a ∈ (newsvendorMDP P).admissible t) :
    (newsvendorMDP P).expectedReward t a ha =
      ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a d :=
  newsvendorMDPWithReward_expectedReward P P.dailyProfitReward
    P.isBounded_rewardRange_dailyProfitReward t a ha

/-- Zero-discount policy value formula for `newsvendorMDP P`: at $\gamma = 0$,
$$V_\pi^{\mathcal{M}}(s_t) = \sum_{a \in F_t + \mathbb{Z}_\delta} \pi(a \mid s_t)
\sum_{d \in \mathbb{Z}_\delta} \mathbb{P}(\delta_t = d)\, R_t(a, d).$$ -/
theorem newsvendorMDP_valueFn_zero_discount (P : NewsvendorParams) {π : ℕ → PMF ℤ}
    (hπ : (newsvendorMDP P).IsAdmissiblePolicy π) (t : ℕ) :
    (newsvendorMDP P).valueFn 0 π t =
      ∑ a ∈ P.admissibleOrders t, (π t a).toReal *
        ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a d := by
  rw [(newsvendorMDP P).valueFn_zero_discount hπ t]
  have hexp : ∀ a ∈ ((newsvendorMDP P).admissible t).attach,
      (π t a.1).toReal * (newsvendorMDP P).expectedReward t a.1 a.2 =
        (π t a.1).toReal *
          ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a.1 d := fun a _ ↦ by
    rw [newsvendorMDP_expectedReward]
  rw [Finset.sum_congr rfl hexp,
    Finset.sum_attach ((newsvendorMDP P).admissible t) fun a ↦
      (π t a).toReal * ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a d,
    newsvendorMDP_admissible]

end CountableMDPModel

section NoVisibleSymmetry

/-- Time-shift invariance of visible state equivalences in `newsvendorMDP P`: if
$s_t \sim_{\mathcal{S}} s_l$, then $s_{t+k} \sim_{\mathcal{S}} s_{l+k}$ for every
$k \in \mathbb{N}$. -/
theorem visibleSymmetry_stateRel_shift (P : NewsvendorParams)
    (sim : (newsvendorMDP P).VisibleSymmetry) {t l : ℕ} (hrel : sim.stateRel t l) :
    ∀ k : ℕ, sim.stateRel (t + k) (l + k)
  | 0 => hrel
  | k + 1 => by
    classical
    have ih : sim.stateRel (t + k) (l + k) := visibleSymmetry_stateRel_shift P sim hrel k
    obtain ⟨a₁, ha₁⟩ := (newsvendorMDP P).admissible_nonempty (t + k)
    obtain ⟨a₂, hact⟩ := sim.lift_action ⟨t + k, ⟨a₁, ha₁⟩⟩ (l + k) ih
    obtain ⟨d₀, hd₀_supp⟩ := PMF.support_nonempty (P.devPMF (t + k))
    have hd₀_ne : P.devPMF (t + k) d₀ ≠ 0 := (PMF.mem_support_iff _ _).mp hd₀_supp
    let r₀ : ℝ := P.dailyProfitReward (t + k) a₁ d₀
    let q : Quotient sim.stateRel := Quotient.mk sim.stateRel (t + k + 1)
    have hblock := sim.block_dyn_eq ⟨t + k, ⟨a₁, ha₁⟩⟩ ⟨l + k, a₂⟩ hact q r₀
    have hlhs_ne :
        (∑' s' : ℕ, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q) (Classical.propDecidable _)
          ((newsvendorMDP P).dyn (t + k) a₁ ha₁ (s', r₀)) 0) ≠ 0 := by
      intro hzero
      have hterm0 := (tsum_eq_zero_iff.mp hzero) (t + k + 1)
      have hq_refl : Quotient.mk sim.stateRel (t + k + 1) = q := rfl
      split_ifs at hterm0
      have hd_le : P.devPMF (t + k) d₀ ≤
          (newsvendorMDP P).dyn (t + k) a₁ ha₁ (t + k + 1, r₀) := by
        change P.devPMF (t + k) d₀ ≤
          ((P.devPMF (t + k)).map fun d ↦ (t + k + 1, P.dailyProfitReward (t + k) a₁ d))
            (t + k + 1, r₀)
        rw [PMF.map_apply]
        calc
          P.devPMF (t + k) d₀
            = @ite ℝ≥0∞ ((t + k + 1, r₀) =
                (t + k + 1, P.dailyProfitReward (t + k) a₁ d₀)) (Classical.propDecidable _)
                (P.devPMF (t + k) d₀) 0 := by simp [r₀]
          _ ≤ ∑' d : ℤ, @ite ℝ≥0∞ ((t + k + 1, r₀) =
                (t + k + 1, P.dailyProfitReward (t + k) a₁ d)) (Classical.propDecidable _)
                (P.devPMF (t + k) d) 0 :=
              le_tsum (fun d : ℤ ↦ @ite ℝ≥0∞ ((t + k + 1, r₀) =
                (t + k + 1, P.dailyProfitReward (t + k) a₁ d)) (Classical.propDecidable _)
                (P.devPMF (t + k) d) 0) d₀
      exact hd₀_ne (le_antisymm (hterm0 ▸ hd_le) bot_le)
    have hrhs_ne :
        (∑' s' : ℕ, @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q) (Classical.propDecidable _)
          ((newsvendorMDP P).dyn (l + k) a₂.1 a₂.2 (s', r₀)) 0) ≠ 0 :=
      hblock ▸ hlhs_ne
    have hex : ∃ s' : ℕ,
        @ite ℝ≥0∞ (Quotient.mk sim.stateRel s' = q) (Classical.propDecidable _)
          ((newsvendorMDP P).dyn (l + k) a₂.1 a₂.2 (s', r₀)) 0 ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hrhs_ne (tsum_eq_zero_iff.mpr hnot)
    obtain ⟨s', hs'_ne⟩ := hex
    split_ifs at hs'_ne with hq'
    · have hs'_eq : s' = l + k + 1 := by
        by_contra hne_s
        have hzero_s : (newsvendorMDP P).dyn (l + k) a₂.1 a₂.2 (s', r₀) = 0 := by
          have hdyn := newsvendorMDPWithReward_dyn_apply P P.dailyProfitReward
            P.isBounded_rewardRange_dailyProfitReward (l + k) a₂.1 a₂.2 s' r₀
          exact hdyn.trans (ite_eq_right_iff.mpr fun h ↦ absurd h hne_s)
        exact hs'_ne hzero_s
      subst hs'_eq
      exact sim.stateRel.symm (Quotient.eq.mp hq')
    · exact absurd rfl hs'_ne

private lemma expectedReward_eq_of_actionRel (P : NewsvendorParams)
    (sim : (newsvendorMDP P).VisibleSymmetry)
    {p₁ p₂ : Σ t : ℕ, {a : ℤ // a ∈ (newsvendorMDP P).admissible t}}
    (hact : sim.actionRel p₁ p₂) :
    (newsvendorMDP P).expectedReward p₁.1 p₁.2.1 p₁.2.2 =
      (newsvendorMDP P).expectedReward p₂.1 p₂.2.1 p₂.2.2 := by
  let q := Quotient.mk sim.stateRel p₁.1
  have hu₁ : Quotient.mk sim.actionRel p₁ ∈ sim.quotientMDP.admissible q :=
    (sim.mem_quotientMDP_admissible_mk_iff p₁.1 _).mpr ⟨p₁.2, rfl⟩
  have hu₂ : Quotient.mk sim.actionRel p₂ ∈ sim.quotientMDP.admissible q :=
    (Quotient.sound hact).symm ▸ hu₁
  have h1 := sim.quotientMDP_expectedReward_mk q p₁.1 p₁.2.1 p₁.2.2 hu₁
  have h2 := sim.quotientMDP_expectedReward_mk q p₂.1 p₂.2.1 p₂.2.2 hu₂
  rw [← h1, ← h2]
  congr 1
  exact Quotient.sound hact

private lemma maxExpectedReward_eq_of_stateRel (P : NewsvendorParams)
    (sim : (newsvendorMDP P).VisibleSymmetry) {t l : ℕ} (hrel : sim.stateRel t l) :
    ((newsvendorMDP P).admissible t).attach.sup'
        (Finset.attach_nonempty_iff.mpr ((newsvendorMDP P).admissible_nonempty t))
        (fun a ↦ (newsvendorMDP P).expectedReward t a.1 a.2) =
      ((newsvendorMDP P).admissible l).attach.sup'
        (Finset.attach_nonempty_iff.mpr ((newsvendorMDP P).admissible_nonempty l))
        (fun a ↦ (newsvendorMDP P).expectedReward l a.1 a.2) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a₁ _ ↦ ?_
    obtain ⟨a₂, hact⟩ := sim.lift_action ⟨t, a₁⟩ l hrel
    rw [expectedReward_eq_of_actionRel P sim hact]
    exact Finset.le_sup'
      (fun a : {a : ℤ // a ∈ (newsvendorMDP P).admissible l} ↦
        (newsvendorMDP P).expectedReward l a.1 a.2)
      (Finset.mem_attach _ a₂)
  · refine Finset.sup'_le _ _ fun a₂ _ ↦ ?_
    obtain ⟨a₁, hact⟩ := sim.lift_action ⟨l, a₂⟩ t (sim.stateRel.symm hrel)
    rw [expectedReward_eq_of_actionRel P sim hact]
    exact Finset.le_sup'
      (fun a : {a : ℤ // a ∈ (newsvendorMDP P).admissible t} ↦
        (newsvendorMDP P).expectedReward t a.1 a.2)
      (Finset.mem_attach _ a₁)

private lemma expectedReward_forecast_add (P : NewsvendorParams) (t : ℕ) (a' : ℤ)
    (ha : P.forecast t + a' ∈ (newsvendorMDP P).admissible t) :
    (newsvendorMDP P).expectedReward t (P.forecast t + a') ha =
      (P.forecast t : ℝ) * (P.sellingPrice - P.purchaseCost) +
        ∑ d ∈ P.devSupport, (P.devPMF t d).toReal *
          (((min d a' : ℤ) : ℝ) * P.sellingPrice - (a' : ℝ) * P.purchaseCost) := by
  rw [newsvendorMDP_expectedReward]
  have hterm : ∀ d ∈ P.devSupport,
      (P.devPMF t d).toReal * P.dailyProfitReward t (P.forecast t + a') d =
        (P.devPMF t d).toReal * ((P.forecast t : ℝ) * (P.sellingPrice - P.purchaseCost)) +
          (P.devPMF t d).toReal *
            (((min d a' : ℤ) : ℝ) * P.sellingPrice - (a' : ℝ) * P.purchaseCost) := fun d _ ↦ by
    have hmin : min (P.forecast t + d) (P.forecast t + a') = P.forecast t + min d a' := by
      rw [add_comm (P.forecast t) d, add_comm (P.forecast t) a', min_add_add_right, add_comm]
    simp only [NewsvendorParams.dailyProfitReward_apply, hmin, Int.cast_add]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
    P.sum_devPMF_toReal_eq_one t, one_mul]

/-- Under i.i.d. demand deviations, any visible symmetry relating states $s_t$ and $s_l$ forces
all shifted forecasts $F_{t+k}$ and $F_{l+k}$ to coincide for every $k \in \mathbb{N}$. -/
theorem visibleSymmetry_implies_forecast_eq (P : NewsvendorParams) (hiid : P.IsIIDDeviations)
    (sim : (newsvendorMDP P).VisibleSymmetry) {t l : ℕ} (hrel : sim.stateRel t l) (k : ℕ) :
    P.forecast (t + k) = P.forecast (l + k) := by
  obtain ⟨μ, hμ⟩ := hiid
  have hrel_k : sim.stateRel (t + k) (l + k) := visibleSymmetry_stateRel_shift P sim hrel k
  let baseScore : ℤ → ℝ := fun a' ↦
    ∑ d ∈ P.devSupport, (μ d).toReal *
      (((min d a' : ℤ) : ℝ) * P.sellingPrice - (a' : ℝ) * P.purchaseCost)
  let maxBase : ℝ := P.devSupport.sup' P.devSupport_nonempty baseScore
  have hsup_eq : ∀ s : ℕ,
      ((newsvendorMDP P).admissible s).attach.sup'
          (Finset.attach_nonempty_iff.mpr ((newsvendorMDP P).admissible_nonempty s))
          (fun a ↦ (newsvendorMDP P).expectedReward s a.1 a.2) =
        (P.forecast s : ℝ) * (P.sellingPrice - P.purchaseCost) + maxBase := fun s ↦ by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun ⟨a, ha⟩ _ ↦ ?_
      have hd : a - P.forecast s ∈ P.devSupport := P.sub_forecast_mem_devSupport ha
      have ha_eq : P.forecast s + (a - P.forecast s) = a := add_sub_cancel _ _
      have ha' : P.forecast s + (a - P.forecast s) ∈ (newsvendorMDP P).admissible s :=
        ha_eq.symm ▸ ha
      have hrew_eq : (newsvendorMDP P).expectedReward s a ha =
          (newsvendorMDP P).expectedReward s (P.forecast s + (a - P.forecast s)) ha' := by
        simp only [ha_eq]
      rw [hrew_eq, expectedReward_forecast_add]
      simp only [hμ s]
      exact add_le_add_right (Finset.le_sup' baseScore hd) _
    · obtain ⟨a'₀, ha'₀_mem, ha'₀_eq⟩ := Finset.exists_mem_eq_sup' P.devSupport_nonempty baseScore
      have hadm₀ : P.forecast s + a'₀ ∈ (newsvendorMDP P).admissible s :=
        P.forecast_add_mem_admissibleOrders s ha'₀_mem
      calc
        (P.forecast s : ℝ) * (P.sellingPrice - P.purchaseCost) + maxBase
          = (P.forecast s : ℝ) * (P.sellingPrice - P.purchaseCost) + baseScore a'₀ := by
              dsimp only [maxBase]
              rw [ha'₀_eq]
        _ = (newsvendorMDP P).expectedReward s (P.forecast s + a'₀) hadm₀ := by
              rw [expectedReward_forecast_add]
              simp only [hμ s, baseScore]
        _ ≤ ((newsvendorMDP P).admissible s).attach.sup'
              (Finset.attach_nonempty_iff.mpr ((newsvendorMDP P).admissible_nonempty s))
              (fun a ↦ (newsvendorMDP P).expectedReward s a.1 a.2) :=
              Finset.le_sup'
                (fun a : {a : ℤ // a ∈ (newsvendorMDP P).admissible s} ↦
                  (newsvendorMDP P).expectedReward s a.1 a.2)
                (Finset.mem_attach _ ⟨P.forecast s + a'₀, hadm₀⟩)
  have hmax_eq := maxExpectedReward_eq_of_stateRel P sim hrel_k
  rw [hsup_eq (t + k), hsup_eq (l + k), add_right_cancel_iff] at hmax_eq
  have hdiff_ne : P.sellingPrice - P.purchaseCost ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt P.purchaseCost_lt_sellingPrice)
  exact Int.cast_inj.mp (mul_right_cancel₀ hdiff_ne hmax_eq)

private def twoPointSupport : Finset ℤ := {0, 1}

private def twoPointUniformPMF : PMF ℤ :=
  PMF.ofFinset (fun d : ℤ ↦ if d ∈ twoPointSupport then (2 : ℝ≥0∞)⁻¹ else 0) twoPointSupport
    (by simp [twoPointSupport, ENNReal.inv_two_add_inv_two])
    (fun d hd ↦ by simp [hd])

private def aperiodicForecast (t : ℕ) : ℤ :=
  @ite ℤ (∃ m : ℕ, t = m * m) (Classical.propDecidable _) 1 2

private lemma aperiodicForecast_eq_one_or_two (t : ℕ) :
    aperiodicForecast t = 1 ∨ aperiodicForecast t = 2 := by
  dsimp only [aperiodicForecast]
  split_ifs <;> simp

private lemma aperiodicForecast_not_periodic {t l : ℕ} (htl : t < l) :
    ∃ k : ℕ, aperiodicForecast (t + k) ≠ aperiodicForecast (l + k) := by
  classical
  let m : ℕ := t + l + 1
  have hm_sq : t ≤ m * m := by
    dsimp only [m]
    nlinarith
  refine ⟨m * m - t, ?_⟩
  have ht_eq : t + (m * m - t) = m * m := by omega
  have hl_eq : l + (m * m - t) = m * m + (l - t) := by omega
  have hsq_t : aperiodicForecast (t + (m * m - t)) = 1 := by
    dsimp only [aperiodicForecast]
    exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨m, ht_eq⟩ hnot
  have hnot_sq_l : ¬ ∃ m' : ℕ, l + (m * m - t) = m' * m' := by
    rintro ⟨m', hm'⟩
    rw [hl_eq] at hm'
    by_cases hle : m' ≤ m
    · have : m' * m' ≤ m * m := Nat.mul_le_mul hle hle
      omega
    · push Not at hle
      have : (m + 1) * (m + 1) ≤ m' * m' := Nat.mul_le_mul hle hle
      dsimp only [m] at hm' this
      nlinarith
  have hsq_l : aperiodicForecast (l + (m * m - t)) = 2 := by
    dsimp only [aperiodicForecast]
    exact ite_eq_right_iff.mpr fun hex ↦ absurd hex hnot_sq_l
  rw [hsq_t, hsq_l]
  decide

private def aperiodicNewsvendorParams : NewsvendorParams where
  devSupport := twoPointSupport
  devSupport_nonempty := ⟨0, by simp [twoPointSupport]⟩
  devPMF _ := twoPointUniformPMF
  devPMF_support _ d hne := by
    by_contra hd
    exact hne (by simp [twoPointUniformPMF, hd])
  forecast := aperiodicForecast
  demandBound := 4
  demand_nonneg t d hd := by
    have hF := aperiodicForecast_eq_one_or_two t
    simp only [twoPointSupport, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hF with hF | hF <;> rcases hd with rfl | rfl <;> norm_num [hF]
  demand_lt_bound t d hd := by
    have hF := aperiodicForecast_eq_one_or_two t
    simp only [twoPointSupport, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hF with hF | hF <;> rcases hd with rfl | rfl <;> norm_num [hF]
  purchaseCost := 5
  sellingPrice := 7
  purchaseCost_pos := by norm_num
  purchaseCost_lt_sellingPrice := by norm_num

private lemma aperiodic_expectedReward_forecast (t : ℕ)
    (ha : aperiodicNewsvendorParams.forecast t ∈
      (newsvendorMDP aperiodicNewsvendorParams).admissible t) :
    (newsvendorMDP aperiodicNewsvendorParams).expectedReward t
      (aperiodicNewsvendorParams.forecast t) ha =
        2 * (aperiodicNewsvendorParams.forecast t : ℝ) := by
  rw [newsvendorMDP_expectedReward]
  change ∑ d ∈ twoPointSupport,
    (twoPointUniformPMF d).toReal * aperiodicNewsvendorParams.dailyProfitReward t
      (aperiodicForecast t) d = 2 * (aperiodicForecast t : ℝ)
  rw [twoPointSupport, Finset.sum_pair zero_ne_one]
  simp only [twoPointUniformPMF, PMF.ofFinset_apply, twoPointSupport, Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true, ↓reduceIte, NewsvendorParams.dailyProfitReward_apply,
    add_zero]
  have hF : aperiodicNewsvendorParams.forecast t = aperiodicForecast t := rfl
  have hS : aperiodicNewsvendorParams.sellingPrice = 7 := rfl
  have hP : aperiodicNewsvendorParams.purchaseCost = 5 := rfl
  have hmin1 : min (aperiodicForecast t + 1) (aperiodicForecast t) = aperiodicForecast t :=
    min_eq_right (by omega)
  rw [hF, hS, hP, hmin1, min_self, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

private lemma aperiodic_expectedReward_forecast_add_one (t : ℕ)
    (ha : aperiodicNewsvendorParams.forecast t + 1 ∈
      (newsvendorMDP aperiodicNewsvendorParams).admissible t) :
    (newsvendorMDP aperiodicNewsvendorParams).expectedReward t
      (aperiodicNewsvendorParams.forecast t + 1) ha =
        2 * (aperiodicNewsvendorParams.forecast t : ℝ) - 3 / 2 := by
  rw [newsvendorMDP_expectedReward]
  change ∑ d ∈ twoPointSupport,
    (twoPointUniformPMF d).toReal * aperiodicNewsvendorParams.dailyProfitReward t
      (aperiodicForecast t + 1) d = 2 * (aperiodicForecast t : ℝ) - 3 / 2
  rw [twoPointSupport, Finset.sum_pair zero_ne_one]
  simp only [twoPointUniformPMF, PMF.ofFinset_apply, twoPointSupport, Finset.mem_insert,
    Finset.mem_singleton, true_or, or_true, ↓reduceIte, NewsvendorParams.dailyProfitReward_apply,
    add_zero]
  have hF : aperiodicNewsvendorParams.forecast t = aperiodicForecast t := rfl
  have hS : aperiodicNewsvendorParams.sellingPrice = 7 := rfl
  have hP : aperiodicNewsvendorParams.purchaseCost = 5 := rfl
  have hmin0 : min (aperiodicForecast t) (aperiodicForecast t + 1) = aperiodicForecast t :=
    min_eq_left (by omega)
  rw [hF, hS, hP, hmin0, min_self, ENNReal.toReal_inv, ENNReal.toReal_ofNat, Int.cast_add,
    Int.cast_one]
  ring

/-- Concrete negative witness: there exists a bounded multi-period newsvendor MDP with i.i.d.
demand deviations whose only visible symmetry is the trivial identity symmetry (both `stateRel`
and `actionRel` are equality). -/
theorem exists_newsvendorMDP_no_nontrivial_visibleSymmetry :
    ∃ P : NewsvendorParams, P.IsIIDDeviations ∧
      ∀ sim : (newsvendorMDP P).VisibleSymmetry,
        (∀ t l : ℕ, sim.stateRel t l ↔ t = l) ∧
        (∀ p₁ p₂ : Σ t : ℕ, {a : ℤ // a ∈ (newsvendorMDP P).admissible t},
          sim.actionRel p₁ p₂ ↔ p₁ = p₂) := by
  refine ⟨aperiodicNewsvendorParams, ⟨twoPointUniformPMF, fun _ ↦ rfl⟩, fun sim ↦ ?_⟩
  have hstate : ∀ t l : ℕ, sim.stateRel t l ↔ t = l := by
    intro t l
    refine ⟨fun hrel ↦ ?_, fun heq ↦ heq ▸ sim.stateRel.refl t⟩
    by_contra hne
    rcases lt_trichotomy t l with hlt | rfl | hgt
    · obtain ⟨k, hk⟩ := aperiodicForecast_not_periodic hlt
      exact hk (visibleSymmetry_implies_forecast_eq aperiodicNewsvendorParams
        ⟨twoPointUniformPMF, fun _ ↦ rfl⟩ sim hrel k)
    · exact hne rfl
    · obtain ⟨k, hk⟩ := aperiodicForecast_not_periodic hgt
      exact hk (visibleSymmetry_implies_forecast_eq aperiodicNewsvendorParams
        ⟨twoPointUniformPMF, fun _ ↦ rfl⟩ sim (sim.stateRel.symm hrel) k)
  refine ⟨hstate, fun p₁ p₂ ↦ ⟨fun hact ↦ ?_, fun heq ↦ heq ▸ sim.actionRel.refl p₁⟩⟩
  have ht_eq : p₁.1 = p₂.1 := (hstate p₁.1 p₂.1).mp (sim.actionRel_state p₁ p₂ hact)
  have hexp_eq := expectedReward_eq_of_actionRel aperiodicNewsvendorParams sim hact
  rcases p₁ with ⟨t₁, ⟨a₁, ha₁⟩⟩
  rcases p₂ with ⟨t₂, ⟨a₂, ha₂⟩⟩
  dsimp only at ht_eq hexp_eq
  subst ht_eq
  have ha₁_cases : a₁ = aperiodicNewsvendorParams.forecast t₁ ∨
      a₁ = aperiodicNewsvendorParams.forecast t₁ + 1 := by
    have hmem := ha₁
    simp only [newsvendorMDP_admissible, NewsvendorParams.mem_admissibleOrders_iff,
      aperiodicNewsvendorParams, twoPointSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨d, rfl | rfl, rfl⟩
    · left; exact add_zero _
    · right; rfl
  have ha₂_cases : a₂ = aperiodicNewsvendorParams.forecast t₁ ∨
      a₂ = aperiodicNewsvendorParams.forecast t₁ + 1 := by
    have hmem := ha₂
    simp only [newsvendorMDP_admissible, NewsvendorParams.mem_admissibleOrders_iff,
      aperiodicNewsvendorParams, twoPointSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨d, rfl | rfl, rfl⟩
    · left; exact add_zero _
    · right; rfl
  have ha_eq : a₁ = a₂ := by
    rcases ha₁_cases with rfl | rfl <;> rcases ha₂_cases with rfl | rfl
    · rfl
    · rw [aperiodic_expectedReward_forecast, aperiodic_expectedReward_forecast_add_one] at hexp_eq
      linarith
    · rw [aperiodic_expectedReward_forecast_add_one, aperiodic_expectedReward_forecast] at hexp_eq
      linarith
    · rfl
  subst ha_eq
  rfl

end NoVisibleSymmetry

end Papers.arxiv_2209_10295

end
