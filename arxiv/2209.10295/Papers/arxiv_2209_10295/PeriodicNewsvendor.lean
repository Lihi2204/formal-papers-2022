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

import Mathlib.Data.Int.ModEq

/-!
# 5-Day Cycle Multi-Period Newsvendor Reduction via Hidden Symmetries

Formalization of the cyclic-deviation variant of the multi-period newsvendor problem
(`arXiv:2209.10295`, Section 4.3): periodic and 5-day weekday deviation conditions, policy-invariant
reward shaping and forecast-centered action relabeling establishing MDP equivalence at zero
discount, shift invariance of the relabeled transition dynamics under multiples of the period,
simple visible symmetry modulo the period with finite `Fin period` (and `Fin 5`) quotient state
space, policy pullback $\Lambda(\pi)(a \mid s_t) = \pi(a - F_t \mid [s_t])$ with deterministic
specialization $\Lambda(d)(s_t) = d([s_t]) + F_t$, and a concrete non-degenerate 5-day witness
with bounded aperiodic forecasts and distinct weekday deviation distributions.

## Main declarations

- `Papers.arxiv_2209_10295.IsPeriodicDeviations`,
  `Papers.arxiv_2209_10295.isPeriodicDeviations_iff_add_period`,
  `Papers.arxiv_2209_10295.IsFiveDayPeriodicDeviations`: periodic demand deviation predicates on
  `NewsvendorParams` and equivalence with shift-by-period invariance.
- `Papers.arxiv_2209_10295.periodicShapedMDP`,
  `Papers.arxiv_2209_10295.periodicRelabeledMDP`,
  `Papers.arxiv_2209_10295.periodicMdpEquivalence`: reward-shaped MDP $\mathcal{M}'$,
  action-relabeled MDP $\mathcal{M}''$, and zero-discount equivalence
  $\mathcal{M} \sim \mathcal{M}''$.
- `Papers.arxiv_2209_10295.periodicRelabeledMDP_dyn_shift_invariant`,
  `Papers.arxiv_2209_10295.fiveDayPeriodicRelabeledMDP_dyn_shift_invariant`: invariance of
  $p''(s_l, r \mid s_t, a')$ under time shifts $k$ divisible by the period (in particular $k \in
  5\mathbb{N}_0$).
- `Papers.arxiv_2209_10295.periodicVisibleSymmetry`,
  `Papers.arxiv_2209_10295.fiveDayVisibleSymmetry`,
  `Papers.arxiv_2209_10295.periodicHiddenSymmetry`,
  `Papers.arxiv_2209_10295.fiveDayHiddenSymmetry`,
  `Papers.arxiv_2209_10295.periodicQuotientStateEquiv`,
  `Papers.arxiv_2209_10295.fiveDayQuotientStateEquiv`: simple visible symmetry modulo the period
  and canonical bijections from the quotient state space onto `Fin period` and `Fin 5`.
- `Papers.arxiv_2209_10295.periodicPullbackPolicy`,
  `Papers.arxiv_2209_10295.isOptimalPolicy_periodicPullbackPolicy`,
  `Papers.arxiv_2209_10295.periodicPullbackPolicy_injOn`,
  `Papers.arxiv_2209_10295.periodicPullbackPolicy_deterministicPolicy`,
  `Papers.arxiv_2209_10295.exists_fiveDayNewsvendor_hiddenSymmetry_witness`: policy pullback map
  $\Lambda$ from the quotient MDP, optimality preservation, injectivity, deterministic formula, and
  a concrete 5-day witness with distinct weekday distributions and no visible symmetries on
  $\mathcal{M}$.

## Source correspondence

Corresponds to Section 4.3 (`\label{subsection - 5day newsvendor}`, lines 1037–1085) of
`sn-article.tex` (`arXiv:2209.10295`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory ProbabilityTheory.CountableMDP Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10295

section PeriodicDeviations

/-- Cyclic demand deviation predicate: for a positive period `period`, the deviation distributions
$\delta_{b + \mathrm{period} \cdot k}$ for $k \in \mathbb{N}$ coincide with $\delta_b$ for each
residue class $b \in \{0, \dots, \mathrm{period} - 1\}$. -/
@[expose]
def IsPeriodicDeviations (period : ℕ) (hperiod : 0 < period) (P : NewsvendorParams) : Prop :=
  have _ := hperiod
  ∀ (b : Fin period) (k : ℕ), P.devPMF (b.1 + period * k) = P.devPMF b.1

/-- Definitional unfolding of `IsPeriodicDeviations`. -/
lemma isPeriodicDeviations_def (period : ℕ) (hperiod : 0 < period) (P : NewsvendorParams) :
    IsPeriodicDeviations period hperiod P =
      ∀ (b : Fin period) (k : ℕ), P.devPMF (b.1 + period * k) = P.devPMF b.1 := rfl

/-- `IsPeriodicDeviations period hperiod P` is equivalent to step-by-`period` invariance
`P.devPMF (t + period) = P.devPMF t` for all `t : ℕ`. -/
theorem isPeriodicDeviations_iff_add_period {period : ℕ} (hperiod : 0 < period)
    (P : NewsvendorParams) :
    IsPeriodicDeviations period hperiod P ↔ ∀ t : ℕ, P.devPMF (t + period) = P.devPMF t := by
  constructor
  · intro hper t
    let b : Fin period := ⟨t % period, Nat.mod_lt t hperiod⟩
    have ht : b.1 + period * (t / period) = t := Nat.mod_add_div t period
    have ht_next : b.1 + period * (t / period + 1) = t + period := by
      calc
        b.1 + period * (t / period + 1) = (b.1 + period * (t / period)) + period := by ring
        _ = t + period := by rw [ht]
    calc
      P.devPMF (t + period) = P.devPMF (b.1 + period * (t / period + 1)) := by rw [ht_next]
      _ = P.devPMF b.1 := hper b (t / period + 1)
      _ = P.devPMF (b.1 + period * (t / period)) := (hper b (t / period)).symm
      _ = P.devPMF t := by rw [ht]
  · intro hstep b k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk : b.1 + period * (k + 1) = (b.1 + period * k) + period := by ring
      rw [hk, hstep, ih]

/-- Under `IsPeriodicDeviations period hperiod P`, any two days `t₁` and `t₂` with the same residue
modulo `period` share the same deviation distribution. -/
lemma IsPeriodicDeviations.devPMF_eq_of_mod_eq {period : ℕ} {hperiod : 0 < period}
    {P : NewsvendorParams} (hper : IsPeriodicDeviations period hperiod P)
    {t₁ t₂ : ℕ} (hmod : t₁ % period = t₂ % period) :
    P.devPMF t₁ = P.devPMF t₂ := by
  let b₁ : Fin period := ⟨t₁ % period, Nat.mod_lt t₁ hperiod⟩
  let b₂ : Fin period := ⟨t₂ % period, Nat.mod_lt t₂ hperiod⟩
  have hb : b₁ = b₂ := Fin.ext hmod
  have h1 : P.devPMF t₁ = P.devPMF b₁.1 := by
    have ht₁ : b₁.1 + period * (t₁ / period) = t₁ := Nat.mod_add_div t₁ period
    rw [← ht₁]
    exact hper b₁ (t₁ / period)
  have h2 : P.devPMF t₂ = P.devPMF b₂.1 := by
    have ht₂ : b₂.1 + period * (t₂ / period) = t₂ := Nat.mod_add_div t₂ period
    rw [← ht₂]
    exact hper b₂ (t₂ / period)
  rw [h1, h2, hb]

/-- Characterization of `IsPeriodicDeviations` via equality of `P.devPMF` on congruent days modulo
`period`. -/
theorem isPeriodicDeviations_iff_mod_eq {period : ℕ} (hperiod : 0 < period)
    (P : NewsvendorParams) :
    IsPeriodicDeviations period hperiod P ↔
      ∀ t₁ t₂ : ℕ, t₁ % period = t₂ % period → P.devPMF t₁ = P.devPMF t₂ := by
  refine ⟨fun hper _ _ hmod ↦ hper.devPMF_eq_of_mod_eq hmod, fun hmod b k ↦ ?_⟩
  apply hmod
  simp [Nat.mod_eq_of_lt b.2]

/-- Under `IsPeriodicDeviations period hperiod P`, shifting a day `t` by any multiple `k` of
`period` preserves the deviation distribution `P.devPMF`. -/
lemma IsPeriodicDeviations.devPMF_add_of_dvd {period : ℕ} {hperiod : 0 < period}
    {P : NewsvendorParams} (hper : IsPeriodicDeviations period hperiod P)
    (t : ℕ) {k : ℕ} (hk : period ∣ k) :
    P.devPMF (t + k) = P.devPMF t := by
  apply hper.devPMF_eq_of_mod_eq
  obtain ⟨m, rfl⟩ := hk
  exact Nat.add_mul_mod_self_left t period m

/-- Every i.i.d. deviation sequence is `period`-periodic for any `0 < period`. -/
lemma NewsvendorParams.IsIIDDeviations.isPeriodicDeviations {P : NewsvendorParams}
    (hiid : P.IsIIDDeviations) (period : ℕ) (hperiod : 0 < period) :
    IsPeriodicDeviations period hperiod P := by
  obtain ⟨μ, hμ⟩ := hiid
  intro b k
  rw [hμ, hμ]

/-- 5-day periodic deviation condition: the weekday deviation sequences
$D_b = \{\delta_{b + 5k} \mid k \in \mathbb{N}\}$ are identically distributed within each weekday
$b \in \{0, 1, 2, 3, 4\}$. -/
@[expose]
def IsFiveDayPeriodicDeviations (P : NewsvendorParams) : Prop :=
  IsPeriodicDeviations 5 (by decide) P

/-- Definitional unfolding of `IsFiveDayPeriodicDeviations`. -/
lemma isFiveDayPeriodicDeviations_def (P : NewsvendorParams) :
    IsFiveDayPeriodicDeviations P = IsPeriodicDeviations 5 (by decide) P := rfl

/-- Characterization of `IsFiveDayPeriodicDeviations`. -/
@[simp, grind =]
lemma isFiveDayPeriodicDeviations_iff (P : NewsvendorParams) :
    IsFiveDayPeriodicDeviations P ↔ ∀ (b : Fin 5) (k : ℕ), P.devPMF (b.1 + 5 * k) = P.devPMF b.1 :=
  Iff.rfl

end PeriodicDeviations

section ShapedAndRelabeledMDP

/-- Reward-shaped daily profit $R'_t(a, d) = R_t(a, d) - R_t(F_t, d)$ centered at the
deterministic optimal order $F_t$. -/
@[expose]
def periodicShapedReward (P : NewsvendorParams) (t : ℕ) (a d : ℤ) : ℝ :=
  P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d

/-- Definitional unfolding of `periodicShapedReward`. -/
lemma periodicShapedReward_def (P : NewsvendorParams) (t : ℕ) (a d : ℤ) :
    periodicShapedReward P t a d =
      P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d := rfl

/-- Evaluation formula for `periodicShapedReward`. -/
@[simp, grind =]
lemma periodicShapedReward_apply (P : NewsvendorParams) (t : ℕ) (a d : ℤ) :
    periodicShapedReward P t a d =
      P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d := rfl

/-- Forecast-independent formula for `periodicShapedReward` on shifted orders `a' + F_t`:
$R'_t(a' + F_t, d) = (\min\{d, a'\} - \min\{d, 0\}) C_s - a' C_p$. -/
lemma periodicShapedReward_forecast_add (P : NewsvendorParams) (t : ℕ) (a' d : ℤ) :
    periodicShapedReward P t (a' + P.forecast t) d =
      ((min d a' - min d 0 : ℤ) : ℝ) * P.sellingPrice - (a' : ℝ) * P.purchaseCost := by
  rw [periodicShapedReward_apply, P.dailyProfitReward_shift_sub t a' d]

/-- Uniform boundedness of `P.rewardRange (periodicShapedReward P)`. -/
theorem isBounded_rewardRange_periodicShapedReward (P : NewsvendorParams) :
    Bornology.IsBounded (P.rewardRange (periodicShapedReward P)) := by
  let B : ℝ := P.demandBound * (P.sellingPrice + P.purchaseCost)
  let D : ℝ := P.devSupport.sup' P.devSupport_nonempty fun d : ℤ ↦ |(d : ℝ)|
  have hB : ∀ (t : ℕ) (a d : ℤ), a ∈ P.admissibleOrders t → d ∈ P.devSupport →
      |P.dailyProfitReward t a d| ≤ B := by
    intro t a d ha hd
    have hd_nonneg : (0 : ℝ) ≤ ((P.forecast t + d : ℤ) : ℝ) := P.demand_nonneg t d hd
    have ha_nonneg : (0 : ℝ) ≤ (a : ℝ) := P.admissibleOrder_nonneg ha
    have ha_lt : (a : ℝ) < P.demandBound := P.admissibleOrder_lt_bound ha
    have hmin_nonneg : (0 : ℝ) ≤ ((min (P.forecast t + d) a : ℤ) : ℝ) := by
      by_cases hle : P.forecast t + d ≤ a
      · rwa [min_eq_left hle]
      · push Not at hle
        rwa [min_eq_right (le_of_lt hle)]
    have hmin_le : ((min (P.forecast t + d) a : ℤ) : ℝ) ≤ P.demandBound :=
      (Int.cast_le.mpr (min_le_right _ _)).trans (le_of_lt ha_lt)
    rw [NewsvendorParams.dailyProfitReward_apply]
    calc
      |((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice - (a : ℝ) * P.purchaseCost|
        ≤ |((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice| +
            |(a : ℝ) * P.purchaseCost| := abs_sub _ _
      _ = ((min (P.forecast t + d) a : ℤ) : ℝ) * P.sellingPrice + (a : ℝ) * P.purchaseCost := by
            rw [abs_of_nonneg (mul_nonneg hmin_nonneg (le_of_lt P.sellingPrice_pos)),
              abs_of_nonneg (mul_nonneg ha_nonneg (le_of_lt P.purchaseCost_pos))]
      _ ≤ P.demandBound * P.sellingPrice + P.demandBound * P.purchaseCost :=
            add_le_add (mul_le_mul_of_nonneg_right hmin_le (le_of_lt P.sellingPrice_pos))
              (mul_le_mul_of_nonneg_right (le_of_lt ha_lt) (le_of_lt P.purchaseCost_pos))
      _ = B := by dsimp only [B]; ring
  have hF_bound : ∀ (t : ℕ) (d : ℤ), d ∈ P.devSupport →
      |P.dailyProfitReward t (P.forecast t) d| ≤
        (P.demandBound + D) * P.sellingPrice + (P.demandBound + D) * P.purchaseCost := by
    intro t d hd
    have hd_nonneg : (0 : ℝ) ≤ ((P.forecast t + d : ℤ) : ℝ) := P.demand_nonneg t d hd
    have hd_lt : ((P.forecast t + d : ℤ) : ℝ) < P.demandBound := P.demand_lt_bound t d hd
    have hd_le_D : |(d : ℝ)| ≤ D :=
      Finset.le_sup' (fun x : ℤ ↦ |(x : ℝ)|) hd
    have hF_abs : |(P.forecast t : ℝ)| ≤ P.demandBound + D := by
      have hfd_abs : |(P.forecast t : ℝ) + (d : ℝ)| ≤ P.demandBound := by
        have hcast : ((P.forecast t + d : ℤ) : ℝ) = (P.forecast t : ℝ) + (d : ℝ) := Int.cast_add _ _
        rw [← hcast, abs_of_nonneg hd_nonneg]
        exact le_of_lt hd_lt
      calc
        |(P.forecast t : ℝ)| = |((P.forecast t : ℝ) + (d : ℝ)) - (d : ℝ)| := by ring_nf
        _ ≤ |(P.forecast t : ℝ) + (d : ℝ)| + |(d : ℝ)| := abs_sub _ _
        _ ≤ P.demandBound + D := add_le_add hfd_abs hd_le_D
    have hmin_abs :
        |((min (P.forecast t + d) (P.forecast t) : ℤ) : ℝ)| ≤ P.demandBound + D := by
      by_cases hle : P.forecast t + d ≤ P.forecast t
      · rw [min_eq_left hle, abs_of_nonneg hd_nonneg]
        have hD_nonneg : 0 ≤ D :=
          (abs_nonneg (d : ℝ)).trans (Finset.le_sup' (fun x : ℤ ↦ |(x : ℝ)|) hd)
        linarith
      · push Not at hle
        rw [min_eq_right (le_of_lt hle)]
        exact hF_abs
    rw [NewsvendorParams.dailyProfitReward_apply]
    calc
      |((min (P.forecast t + d) (P.forecast t) : ℤ) : ℝ) * P.sellingPrice -
          (P.forecast t : ℝ) * P.purchaseCost|
        ≤ |((min (P.forecast t + d) (P.forecast t) : ℤ) : ℝ) * P.sellingPrice| +
            |(P.forecast t : ℝ) * P.purchaseCost| := abs_sub _ _
      _ = |((min (P.forecast t + d) (P.forecast t) : ℤ) : ℝ)| * P.sellingPrice +
            |(P.forecast t : ℝ)| * P.purchaseCost := by
            rw [abs_mul, abs_mul, abs_of_pos P.sellingPrice_pos, abs_of_pos P.purchaseCost_pos]
      _ ≤ (P.demandBound + D) * P.sellingPrice + (P.demandBound + D) * P.purchaseCost :=
            add_le_add (mul_le_mul_of_nonneg_right hmin_abs (le_of_lt P.sellingPrice_pos))
              (mul_le_mul_of_nonneg_right hF_abs (le_of_lt P.purchaseCost_pos))
  let B' : ℝ := B + ((P.demandBound + D) * P.sellingPrice + (P.demandBound + D) * P.purchaseCost)
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := B')).subset fun r hr ↦ ?_
  obtain ⟨t, a, d, ha, hd, rfl⟩ := hr
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, periodicShapedReward_apply]
  calc
    |P.dailyProfitReward t a d - P.dailyProfitReward t (P.forecast t) d|
      ≤ |P.dailyProfitReward t a d| + |P.dailyProfitReward t (P.forecast t) d| := abs_sub _ _
    _ ≤ B' := add_le_add (hB t a d ha hd) (hF_bound t d hd)

/-- Reward-shaped newsvendor MDP $\mathcal{M}'$ obtained by replacing $R_t(a, d)$ with
$R_t(a, d) - R_t(F_t, d)$. -/
@[expose]
def periodicShapedMDP (P : NewsvendorParams) : CountableMDP ℕ ℤ :=
  newsvendorMDPWithReward P (periodicShapedReward P) (isBounded_rewardRange_periodicShapedReward P)

/-- Definitional unfolding of `periodicShapedMDP`. -/
lemma periodicShapedMDP_def (P : NewsvendorParams) :
    periodicShapedMDP P =
      newsvendorMDPWithReward P (periodicShapedReward P)
        (isBounded_rewardRange_periodicShapedReward P) := rfl

/-- Admissible action set of `periodicShapedMDP P` at day `t`. -/
@[simp, grind =]
lemma periodicShapedMDP_admissible (P : NewsvendorParams) (t : ℕ) :
    (periodicShapedMDP P).admissible t = P.admissibleOrders t := rfl

/-- Reward-shaping invariance at discount factor $\gamma = 0$: when $0 \in \mathbb{Z}_\delta$,
`newsvendorMDP P` and `periodicShapedMDP P` share the same transition structure and the same
optimal policies at $\gamma = 0$. -/
theorem periodicShapedMDP_isPolicyInvariantShaping (P : NewsvendorParams)
    (h0 : (0 : ℤ) ∈ P.devSupport) :
    (newsvendorMDP P).IsPolicyInvariantShaping 0 (periodicShapedMDP P) := by
  have hsame : (newsvendorMDP P).SameTransitionStructure (periodicShapedMDP P) := by
    rw [sameTransitionStructure_iff]
    refine ⟨fun _ ↦ rfl, fun t a ha ha' l ↦ ?_⟩
    exact (newsvendorMDPWithReward_stateTrans P P.dailyProfitReward
      P.isBounded_rewardRange_dailyProfitReward t a ha l).trans
      (newsvendorMDPWithReward_stateTrans P (periodicShapedReward P)
        (isBounded_rewardRange_periodicShapedReward P) t a ha' l).symm
  rw [isPolicyInvariantShaping_iff]
  refine ⟨hsame, fun π ↦ ?_⟩
  let base : ℕ → ℝ := fun t ↦
    ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t (P.forecast t) d
  have hF_adm : ∀ t : ℕ, P.forecast t ∈ (newsvendorMDP P).admissible t := fun t ↦ by
    rw [newsvendorMDP_admissible, ← add_zero (P.forecast t)]
    exact P.forecast_add_mem_admissibleOrders t h0
  have hval_shaped : ∀ {ρ : ℕ → PMF ℤ},
      (newsvendorMDP P).IsAdmissiblePolicy ρ → ∀ t : ℕ,
        (periodicShapedMDP P).valueFn 0 ρ t = (newsvendorMDP P).valueFn 0 ρ t - base t := by
    intro ρ hρ t
    have hρ' : (periodicShapedMDP P).IsAdmissiblePolicy ρ := hsame.isAdmissiblePolicy_iff.mp hρ
    rw [(periodicShapedMDP P).valueFn_zero_discount hρ' t,
      newsvendorMDP_valueFn_zero_discount P hρ t]
    have hexp : ∀ a ∈ ((periodicShapedMDP P).admissible t).attach,
        (ρ t a.1).toReal * (periodicShapedMDP P).expectedReward t a.1 a.2 =
          (ρ t a.1).toReal *
            (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a.1 d) -
          (ρ t a.1).toReal * base t := fun ⟨a, ha⟩ _ ↦ by
      have hexp_a : (periodicShapedMDP P).expectedReward t a ha =
          ∑ d ∈ P.devSupport, (P.devPMF t d).toReal * periodicShapedReward P t a d := by
        simp only [periodicShapedMDP, newsvendorMDPWithReward_expectedReward]
      rw [hexp_a]
      have hsum_d :
          (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * periodicShapedReward P t a d) =
            (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a d) -
              base t := by
        simp only [periodicShapedReward_apply, mul_sub, Finset.sum_sub_distrib, base]
      rw [hsum_d, mul_sub]
    rw [Finset.sum_congr rfl hexp,
      Finset.sum_attach ((periodicShapedMDP P).admissible t) fun a ↦
        (ρ t a).toReal *
          (∑ d ∈ P.devSupport, (P.devPMF t d).toReal * P.dailyProfitReward t a d) -
        (ρ t a).toReal * base t,
      periodicShapedMDP_admissible, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_one : ∑ a ∈ P.admissibleOrders t, (ρ t a).toReal = 1 := by
      simpa [newsvendorMDP_admissible] using hρ.sum_toReal_eq_one t
    rw [hsum_one, one_mul]
  have hopt_shaped : ∀ t : ℕ,
      (periodicShapedMDP P).optValueFn 0 t = (newsvendorMDP P).optValueFn 0 t - base t := by
    intro t
    have hne_adm : Nonempty {ρ : ℕ → PMF ℤ // (newsvendorMDP P).IsAdmissiblePolicy ρ} :=
      ⟨⟨deterministicPolicy P.forecast,
        (isAdmissiblePolicy_deterministicPolicy_iff (M := newsvendorMDP P)).mpr hF_adm⟩⟩
    have hbdd : BddAbove
        (Set.range fun ρ : {ρ : ℕ → PMF ℤ // (newsvendorMDP P).IsAdmissiblePolicy ρ} ↦
          (newsvendorMDP P).valueFn 0 ρ.1 t) := by
      refine ⟨(newsvendorMDP P).rewardBound / (1 - (0 : ℝ)), ?_⟩
      rintro _ ⟨ρ, rfl⟩
      exact (le_abs_self _).trans ((newsvendorMDP P).abs_valueFn_le le_rfl zero_lt_one ρ.2 t)
    have hrange :
        (Set.range fun ρ : {ρ : ℕ → PMF ℤ // (periodicShapedMDP P).IsAdmissiblePolicy ρ} ↦
          (periodicShapedMDP P).valueFn 0 ρ.1 t) =
        (fun x ↦ x - base t) ''
          (Set.range fun ρ : {ρ : ℕ → PMF ℤ // (newsvendorMDP P).IsAdmissiblePolicy ρ} ↦
            (newsvendorMDP P).valueFn 0 ρ.1 t) := by
      ext v
      constructor
      · rintro ⟨⟨ρ, hρ'⟩, rfl⟩
        have hρ : (newsvendorMDP P).IsAdmissiblePolicy ρ := hsame.isAdmissiblePolicy_iff.mpr hρ'
        exact ⟨(newsvendorMDP P).valueFn 0 ρ t, ⟨⟨ρ, hρ⟩, rfl⟩, (hval_shaped hρ t).symm⟩
      · rintro ⟨_, ⟨⟨ρ, hρ⟩, rfl⟩, rfl⟩
        exact ⟨⟨ρ, hsame.isAdmissiblePolicy_iff.mp hρ⟩, hval_shaped hρ t⟩
    rw [(periodicShapedMDP P).optValueFn_def, (newsvendorMDP P).optValueFn_def,
      hrange, Monotone.map_csSup_of_continuousAt (f := fun x ↦ x - base t)
        (continuous_id.sub continuous_const).continuousAt (fun _ _ hxy ↦ sub_le_sub_right hxy _)
        (Set.range_nonempty _) hbdd]
  rw [(newsvendorMDP P).isOptimalPolicy_iff, (periodicShapedMDP P).isOptimalPolicy_iff]
  refine ⟨fun ⟨hπ, hopt⟩ ↦ ⟨hsame.isAdmissiblePolicy_iff.mp hπ, fun t ↦ ?_⟩,
    fun ⟨hπ', hopt⟩ ↦ ⟨hsame.isAdmissiblePolicy_iff.mpr hπ', fun t ↦ ?_⟩⟩
  · rw [hval_shaped hπ t, hopt_shaped t, hopt t]
  · have hρ := hsame.isAdmissiblePolicy_iff.mpr hπ'
    have h1 := hopt t
    rw [hval_shaped hρ t, hopt_shaped t] at h1
    exact sub_left_inj.mp h1

/-- Action-relabeled newsvendor MDP $\mathcal{M}''$ with constant admissible action set
$\mathcal{A}'(s_t) = \mathbb{Z}_\delta$ and dynamics
$p''(s_l, r \mid s_t, a') = p'(s_l, r \mid s_t, a' + F_t)$. -/
@[expose]
def periodicRelabeledMDP (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    CountableMDP ℕ ℤ where
  admissible _ := have _ := h0; P.devSupport
  admissible_nonempty _ := P.devSupport_nonempty
  rewardSet := P.rewardRange (periodicShapedReward P)
  rewardSet_bdd := isBounded_rewardRange_periodicShapedReward P
  dyn t a' _ := (P.devPMF t).map fun d ↦ (t + 1, periodicShapedReward P t (a' + P.forecast t) d)
  dyn_reward_mem t a' ha' l r hne := by
    rw [← PMF.mem_support_iff, PMF.mem_support_map_iff] at hne
    obtain ⟨d, hd_supp, hpair⟩ := hne
    have hd_mem : d ∈ P.devSupport := P.devPMF_support t d ((PMF.mem_support_iff _ _).mp hd_supp)
    have ha'_ord : a' + P.forecast t ∈ P.admissibleOrders t := by
      rw [add_comm]
      exact P.forecast_add_mem_admissibleOrders t ha'
    exact ⟨t, a' + P.forecast t, d, ha'_ord, hd_mem, (Prod.ext_iff.mp hpair).2⟩

/-- Admissible action set of `periodicRelabeledMDP P h0` at any state `t`. -/
@[simp, grind =]
lemma periodicRelabeledMDP_admissible (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) :
    (periodicRelabeledMDP P h0).admissible t = P.devSupport := rfl

/-- Reward set of `periodicRelabeledMDP P h0`. -/
@[simp, grind =]
lemma periodicRelabeledMDP_rewardSet (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    (periodicRelabeledMDP P h0).rewardSet = P.rewardRange (periodicShapedReward P) := rfl

/-- Transition PMF of `periodicRelabeledMDP P h0`. -/
@[simp, grind =]
lemma periodicRelabeledMDP_dyn (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) (a' : ℤ) (ha' : a' ∈ (periodicRelabeledMDP P h0).admissible t) :
    (periodicRelabeledMDP P h0).dyn t a' ha' =
      (P.devPMF t).map fun d ↦ (t + 1, periodicShapedReward P t (a' + P.forecast t) d) := rfl

/-- Expected immediate reward formula for `periodicRelabeledMDP P h0`. -/
@[simp, grind =]
lemma periodicRelabeledMDP_expectedReward (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t : ℕ) (a' : ℤ) (ha' : a' ∈ (periodicRelabeledMDP P h0).admissible t) :
    (periodicRelabeledMDP P h0).expectedReward t a' ha' =
      ∑ d ∈ P.devSupport,
        (P.devPMF t d).toReal * periodicShapedReward P t (a' + P.forecast t) d := by
  classical
  rw [CountableMDP.expectedReward_def]
  have hterm : ∀ p : ℕ × ℝ,
      p.2 * ((periodicRelabeledMDP P h0).dyn t a' ha' p).toReal =
        ∑ d ∈ P.devSupport,
          if p = (t + 1, periodicShapedReward P t (a' + P.forecast t) d) then
            periodicShapedReward P t (a' + P.forecast t) d * (P.devPMF t d).toReal
          else 0 := by
    intro p
    rw [periodicRelabeledMDP_dyn, PMF.map_apply,
      tsum_eq_sum (s := P.devSupport) (fun d hd ↦ by simp [P.devPMF_apply_eq_zero t hd]),
      ENNReal.toReal_sum (fun d _ ↦ by
        split_ifs
        · exact (P.devPMF t).apply_ne_top d
        · exact ENNReal.zero_ne_top),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    by_cases hp : p = (t + 1, periodicShapedReward P t (a' + P.forecast t) d)
    · rw [hp]
      split_ifs <;> simp
    · split_ifs; simp
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun d _ ↦
    summable_of_ne_finset_zero (s := {(t + 1, periodicShapedReward P t (a' + P.forecast t) d)})
      fun p hp ↦ by
        simp only [Finset.mem_singleton] at hp
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hp)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [tsum_ite_eq (t + 1, periodicShapedReward P t (a' + P.forecast t) d)
    (fun _ ↦ periodicShapedReward P t (a' + P.forecast t) d * (P.devPMF t d).toReal), mul_comm]

/-- Relabeling $h = (\mathrm{id}_{\mathbb{N}}, \{a \mapsto a - F_t\})$ from `periodicShapedMDP P`
to `periodicRelabeledMDP P h0`. -/
@[expose]
def periodicRelabeledMDP_relabeling (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    (periodicShapedMDP P).Relabeling (periodicRelabeledMDP P h0) where
  stateEquiv := Equiv.refl ℕ
  actionEquiv t :=
    { toFun := fun a ↦ ⟨a.1 - P.forecast t, P.sub_forecast_mem_devSupport a.2⟩
      invFun := fun a' ↦
        ⟨a'.1 + P.forecast t, by
          rw [add_comm]
          exact P.forecast_add_mem_admissibleOrders t a'.2⟩
      left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (sub_add_cancel a (P.forecast t))
      right_inv := fun ⟨a', _⟩ ↦ Subtype.ext (add_sub_cancel_right a' (P.forecast t)) }
  dyn_eq t a _ l r := by
    change ((P.devPMF t).map fun d ↦ (t + 1, periodicShapedReward P t a d)) (l, r) =
      ((P.devPMF t).map fun d ↦
        (t + 1, periodicShapedReward P t ((a - P.forecast t) + P.forecast t) d)) (l, r)
    rw [sub_add_cancel]

/-- Zero-discount MDP equivalence $\mathcal{M} \sim \mathcal{M}''$ between `newsvendorMDP P` and
`periodicRelabeledMDP P h0`. -/
@[expose]
def periodicMdpEquivalence (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) :
    MdpEquivalence 0 (newsvendorMDP P) (periodicRelabeledMDP P h0) :=
  MdpEquivalence.shapingThenRelabeling (periodicShapedMDP P)
    (periodicShapedMDP_isPolicyInvariantShaping P h0) (periodicRelabeledMDP_relabeling P h0)

end ShapedAndRelabeledMDP

section ShiftInvariance

private lemma periodicRelabeledMDP_dyn_eq_of_mod_eq {period : ℕ} {hperiod : 0 < period}
    {P : NewsvendorParams} (hper : IsPeriodicDeviations period hperiod P)
    (h0 : (0 : ℤ) ∈ P.devSupport) {t₁ t₂ l₁ l₂ : ℕ}
    (ht_mod : t₁ % period = t₂ % period) (hl_iff : l₁ = t₁ + 1 ↔ l₂ = t₂ + 1)
    (a' : ℤ) (ha₁ : a' ∈ (periodicRelabeledMDP P h0).admissible t₁)
    (ha₂ : a' ∈ (periodicRelabeledMDP P h0).admissible t₂) (r : ℝ) :
    (periodicRelabeledMDP P h0).dyn t₁ a' ha₁ (l₁, r) =
      (periodicRelabeledMDP P h0).dyn t₂ a' ha₂ (l₂, r) := by
  classical
  rw [periodicRelabeledMDP_dyn, periodicRelabeledMDP_dyn, PMF.map_apply, PMF.map_apply]
  refine tsum_congr fun d ↦ ?_
  have hdev : P.devPMF t₁ d = P.devPMF t₂ d :=
    congrFun (congrArg DFunLike.coe (hper.devPMF_eq_of_mod_eq ht_mod)) d
  have hrew : periodicShapedReward P t₁ (a' + P.forecast t₁) d =
      periodicShapedReward P t₂ (a' + P.forecast t₂) d := by
    rw [periodicShapedReward_forecast_add, periodicShapedReward_forecast_add]
  have hpair_iff :
      (l₁, r) = (t₁ + 1, periodicShapedReward P t₁ (a' + P.forecast t₁) d) ↔
        (l₂, r) = (t₂ + 1, periodicShapedReward P t₂ (a' + P.forecast t₂) d) := by
    simp only [Prod.mk.injEq, hrew, hl_iff]
  split_ifs with h1 h2 h2
  · exact hdev
  · exact absurd (hpair_iff.mp h1) h2
  · exact absurd (hpair_iff.mpr h2) h1
  · rfl

/-- Periodic shift invariance of the relabeled transition dynamics $p''$: when `P` has
`period`-periodic deviations, for all $t, l, k \in \mathbb{N}$ with `period ∣ k`,
$a' \in \mathbb{Z}_\delta$, and $r \in \mathbb{R}$,
$$p''(s_l, r \mid s_t, a') = p''(s_{l+k}, r \mid s_{t+k}, a').$$ -/
theorem periodicRelabeledMDP_dyn_shift_invariant {period : ℕ} {hperiod : 0 < period}
    {P : NewsvendorParams} (hper : IsPeriodicDeviations period hperiod P)
    (h0 : (0 : ℤ) ∈ P.devSupport) (t l k : ℕ) (hk : period ∣ k)
    (a' : ℤ) (ha' : a' ∈ (periodicRelabeledMDP P h0).admissible t) (r : ℝ) :
    (periodicRelabeledMDP P h0).dyn t a' ha' (l, r) =
      (periodicRelabeledMDP P h0).dyn (t + k) a' ha' (l + k, r) := by
  have ht_mod : t % period = (t + k) % period := by
    obtain ⟨m, rfl⟩ := hk
    exact (Nat.add_mul_mod_self_left t period m).symm
  have hl_iff : l = t + 1 ↔ l + k = (t + k) + 1 := by omega
  exact periodicRelabeledMDP_dyn_eq_of_mod_eq hper h0 ht_mod hl_iff a' ha' ha' r

/-- 5-day shift invariance of the relabeled transition dynamics $p''$: for all
$t, l, k \in \mathbb{N}$ with $5 \mid k$ ($k \in 5\mathbb{N}_0$), $a' \in \mathbb{Z}_\delta$, and
$r \in \mathbb{R}$, $$p''(s_l, r \mid s_t, a') = p''(s_{l+k}, r \mid s_{t+k}, a').$$ -/
theorem fiveDayPeriodicRelabeledMDP_dyn_shift_invariant {P : NewsvendorParams}
    (h5 : IsFiveDayPeriodicDeviations P) (h0 : (0 : ℤ) ∈ P.devSupport)
    (t l k : ℕ) (hk : 5 ∣ k) (a' : ℤ)
    (ha' : a' ∈ (periodicRelabeledMDP P h0).admissible t) (r : ℝ) :
    (periodicRelabeledMDP P h0).dyn t a' ha' (l, r) =
      (periodicRelabeledMDP P h0).dyn (t + k) a' ha' (l + k, r) :=
  periodicRelabeledMDP_dyn_shift_invariant h5 h0 t l k hk a' ha' r

end ShiftInvariance

section VisibleAndHiddenSymmetry

/-- Equivalence of natural-number time indices modulo `period`:
$(t_1 : \mathbb{Z}) - (t_2 : \mathbb{Z}) \in \mathrm{period} \cdot \mathbb{Z}$ if and only if
$t_1 \bmod \mathrm{period} = t_2 \bmod \mathrm{period}$. -/
lemma sub_mem_zmultiples_iff_mod_eq (period : ℕ) (t₁ t₂ : ℕ) :
    (t₁ : ℤ) - (t₂ : ℤ) ∈ AddSubgroup.zmultiples (period : ℤ) ↔ t₁ % period = t₂ % period := by
  rw [Int.mem_zmultiples_iff, ← Int.modEq_iff_dvd, Int.ModEq]
  norm_cast
  exact eq_comm

/-- State equivalence relation $\sim_{\mathcal{S}}$ identifying days $t_1, t_2 \in \mathbb{N}$
satisfying $t_1 - t_2 \in \mathrm{period} \cdot \mathbb{Z}$. -/
@[expose]
def periodicStateSetoid (period : ℕ) : Setoid ℕ where
  r t₁ t₂ := (t₁ : ℤ) - (t₂ : ℤ) ∈ AddSubgroup.zmultiples (period : ℤ)
  iseqv :=
    { refl := fun t ↦ by
        rw [sub_self]
        exact zero_mem _
      symm := fun {t₁ t₂} h ↦ by
        have hneg : -((t₁ : ℤ) - (t₂ : ℤ)) = (t₂ : ℤ) - (t₁ : ℤ) := neg_sub _ _
        rw [← hneg]
        exact neg_mem h
      trans := fun {t₁ t₂ t₃} h₁₂ h₂₃ ↦ by
        have hadd : ((t₁ : ℤ) - (t₂ : ℤ)) + ((t₂ : ℤ) - (t₃ : ℤ)) = (t₁ : ℤ) - (t₃ : ℤ) :=
          sub_add_sub_cancel _ _ _
        rw [← hadd]
        exact add_mem h₁₂ h₂₃ }

/-- Characterization of `periodicStateSetoid`. -/
lemma periodicStateSetoid_iff (period : ℕ) (t₁ t₂ : ℕ) :
    (periodicStateSetoid period).r t₁ t₂ ↔
      (t₁ : ℤ) - (t₂ : ℤ) ∈ AddSubgroup.zmultiples (period : ℤ) := Iff.rfl

/-- Residue characterization of `periodicStateSetoid`. -/
lemma periodicStateSetoid_iff_mod_eq (period : ℕ) (t₁ t₂ : ℕ) :
    (periodicStateSetoid period).r t₁ t₂ ↔ t₁ % period = t₂ % period :=
  sub_mem_zmultiples_iff_mod_eq period t₁ t₂

/-- State--action equivalence relation $\sim_{\Psi'}$ on `periodicRelabeledMDP P h0` identifying
pairs $(s_{t_1}, a'_1)$ and $(s_{t_2}, a'_2)$ with $t_1 - t_2 \in \mathrm{period} \cdot \mathbb{Z}$
and $a'_1 = a'_2$. -/
@[expose]
def periodicActionSetoid (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) (period : ℕ) :
    Setoid (Σ t : ℕ, {a' : ℤ // a' ∈ (periodicRelabeledMDP P h0).admissible t}) where
  r p₁ p₂ :=
    (p₁.1 : ℤ) - (p₂.1 : ℤ) ∈ AddSubgroup.zmultiples (period : ℤ) ∧ p₁.2.1 = p₂.2.1
  iseqv :=
    { refl := fun _ ↦ ⟨(periodicStateSetoid period).refl _, rfl⟩
      symm := fun h ↦ ⟨(periodicStateSetoid period).symm h.1, h.2.symm⟩
      trans := fun h₁₂ h₂₃ ↦
        ⟨(periodicStateSetoid period).trans h₁₂.1 h₂₃.1, h₁₂.2.trans h₂₃.2⟩ }

/-- Characterization of `periodicActionSetoid`. -/
lemma periodicActionSetoid_iff (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport) (period : ℕ)
    (p₁ p₂ : Σ t : ℕ, {a' : ℤ // a' ∈ (periodicRelabeledMDP P h0).admissible t}) :
    (periodicActionSetoid P h0 period).r p₁ p₂ ↔
      (p₁.1 : ℤ) - (p₂.1 : ℤ) ∈ AddSubgroup.zmultiples (period : ℤ) ∧ p₁.2.1 = p₂.2.1 := Iff.rfl

/-- Simple visible symmetry on `periodicRelabeledMDP P h0` under `period`-periodic deviations,
aggregating days congruent modulo `period` with matching relabeled actions. -/
@[expose]
def periodicVisibleSymmetry {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    (periodicRelabeledMDP P h0).VisibleSymmetry where
  stateRel := periodicStateSetoid period
  actionRel := periodicActionSetoid P h0 period
  actionRel_state _ _ h := h.1
  lift_action p₁ t₂ hrel := ⟨⟨p₁.2.1, p₁.2.2⟩, ⟨hrel, rfl⟩⟩
  block_dyn_eq p₁ p₂ hact q r := by
    classical
    rcases p₁ with ⟨t₁, ⟨a₁', ha₁'⟩⟩
    rcases p₂ with ⟨t₂, ⟨a₂', ha₂'⟩⟩
    rcases hact with ⟨ht_sub, ha_eq⟩
    dsimp only at ht_sub ha_eq
    subst ha_eq
    have ht_mod : t₁ % period = t₂ % period :=
      (sub_mem_zmultiples_iff_mod_eq period t₁ t₂).mp ht_sub
    have hsucc_rel : (periodicStateSetoid period).r (t₁ + 1) (t₂ + 1) := by
      rw [periodicStateSetoid_iff]
      simpa [Nat.cast_add] using ht_sub
    have hq_iff :
        Quotient.mk (periodicStateSetoid period) (t₁ + 1) = q ↔
          Quotient.mk (periodicStateSetoid period) (t₂ + 1) = q := by
      rw [Quotient.sound hsucc_rel]
    have hsum₁ :
        (∑' s' : ℕ, @ite ℝ≥0∞ (Quotient.mk (periodicStateSetoid period) s' = q)
            (Classical.propDecidable _)
            ((periodicRelabeledMDP P h0).dyn t₁ a₁' ha₁' (s', r)) 0) =
          @ite ℝ≥0∞ (Quotient.mk (periodicStateSetoid period) (t₁ + 1) = q)
            (Classical.propDecidable _)
            ((periodicRelabeledMDP P h0).dyn t₁ a₁' ha₁' (t₁ + 1, r)) 0 := by
      rw [tsum_eq_single (t₁ + 1)]
      intro s' hs'
      have hdyn0 : (periodicRelabeledMDP P h0).dyn t₁ a₁' ha₁' (s', r) = 0 := by
        rw [periodicRelabeledMDP_dyn, PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun d ↦ ?_
        have hpair : (s', r) ≠ (t₁ + 1, periodicShapedReward P t₁ (a₁' + P.forecast t₁) d) :=
          fun h ↦ hs' (Prod.ext_iff.mp h).1
        split_ifs with h
        · exact absurd h hpair
        · rfl
      simp only [hdyn0, ite_self]
    have hsum₂ :
        (∑' s' : ℕ, @ite ℝ≥0∞ (Quotient.mk (periodicStateSetoid period) s' = q)
            (Classical.propDecidable _)
            ((periodicRelabeledMDP P h0).dyn t₂ a₁' ha₂' (s', r)) 0) =
          @ite ℝ≥0∞ (Quotient.mk (periodicStateSetoid period) (t₂ + 1) = q)
            (Classical.propDecidable _)
            ((periodicRelabeledMDP P h0).dyn t₂ a₁' ha₂' (t₂ + 1, r)) 0 := by
      rw [tsum_eq_single (t₂ + 1)]
      intro s' hs'
      have hdyn0 : (periodicRelabeledMDP P h0).dyn t₂ a₁' ha₂' (s', r) = 0 := by
        rw [periodicRelabeledMDP_dyn, PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun d ↦ ?_
        have hpair : (s', r) ≠ (t₂ + 1, periodicShapedReward P t₂ (a₁' + P.forecast t₂) d) :=
          fun h ↦ hs' (Prod.ext_iff.mp h).1
        split_ifs with h
        · exact absurd h hpair
        · rfl
      simp only [hdyn0, ite_self]
    rw [hsum₁, hsum₂]
    have hdyn_eq := periodicRelabeledMDP_dyn_eq_of_mod_eq hper h0 ht_mod
      ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩ a₁' ha₁' ha₂' r
    by_cases hq : Quotient.mk (periodicStateSetoid period) (t₁ + 1) = q
    · have hq₂ : Quotient.mk (periodicStateSetoid period) (t₂ + 1) = q := hq_iff.mp hq
      rw [ite_eq_left hq, ite_eq_left hq₂, hdyn_eq]
    · have hq₂ : Quotient.mk (periodicStateSetoid period) (t₂ + 1) ≠ q := fun h ↦ hq (hq_iff.mpr h)
      rw [ite_eq_right hq, ite_eq_right hq₂]

/-- State relation of `periodicVisibleSymmetry`. -/
@[simp, grind =]
lemma periodicVisibleSymmetry_stateRel {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    (periodicVisibleSymmetry P h0 hper).stateRel = periodicStateSetoid period := rfl

/-- Action relation of `periodicVisibleSymmetry`. -/
@[simp, grind =]
lemma periodicVisibleSymmetry_actionRel {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    (periodicVisibleSymmetry P h0 hper).actionRel = periodicActionSetoid P h0 period := rfl

/-- The periodic visible symmetry `periodicVisibleSymmetry` is simple. -/
theorem periodicVisibleSymmetry_isSimple {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    (periodicVisibleSymmetry P h0 hper).IsSimple :=
  fun _ _ h ↦ h.2

/-- 5-day simple visible symmetry on `periodicRelabeledMDP P h0` aggregating Mondays, Tuesdays,
Wednesdays, Thursdays, and Fridays ($t_1 - t_2 \in 5\mathbb{Z}$). -/
@[expose]
def fiveDayVisibleSymmetry (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P) :
    (periodicRelabeledMDP P h0).VisibleSymmetry :=
  periodicVisibleSymmetry P h0 h5

/-- The 5-day visible symmetry `fiveDayVisibleSymmetry` is simple. -/
theorem fiveDayVisibleSymmetry_isSimple (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P) :
    (fiveDayVisibleSymmetry P h0 h5).IsSimple :=
  periodicVisibleSymmetry_isSimple P h0 h5

/-- Hidden symmetry of `newsvendorMDP P` at discount factor `0` under `period`-periodic demand
deviations. -/
@[expose]
def periodicHiddenSymmetry {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    HiddenSymmetry 0 (newsvendorMDP P) (periodicRelabeledMDP P h0) where
  equiv := periodicMdpEquivalence P h0
  sym := periodicVisibleSymmetry P h0 hper

/-- Hidden symmetry of `newsvendorMDP P` at discount factor `0` for the 5-day cycle multi-period
newsvendor problem. -/
@[expose]
def fiveDayHiddenSymmetry (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P) :
    HiddenSymmetry 0 (newsvendorMDP P) (periodicRelabeledMDP P h0) :=
  periodicHiddenSymmetry P h0 h5

/-- Canonical bijection between the quotient state space of `periodicVisibleSymmetry` and
`Fin period`. -/
@[expose]
def periodicQuotientStateEquiv {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    Quotient (periodicVisibleSymmetry P h0 hper).stateRel ≃ Fin period where
  toFun :=
    Quotient.lift
      (fun t : ℕ ↦ (⟨t % period, Nat.mod_lt t hperiod⟩ : Fin period))
      (fun t₁ t₂ hrel ↦ Fin.ext ((sub_mem_zmultiples_iff_mod_eq period t₁ t₂).mp hrel))
  invFun b := Quotient.mk (periodicVisibleSymmetry P h0 hper).stateRel b.1
  left_inv q := by
    refine Quotient.inductionOn q fun t ↦ Quotient.sound ?_
    change ((t % period : ℕ) : ℤ) - (t : ℤ) ∈ AddSubgroup.zmultiples (period : ℤ)
    rw [sub_mem_zmultiples_iff_mod_eq]
    exact Nat.mod_mod t period
  right_inv b := Fin.ext (Nat.mod_eq_of_lt b.2)

/-- Evaluation of `periodicQuotientStateEquiv` on a state class `Quotient.mk _ t`. -/
lemma periodicQuotientStateEquiv_mk {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) (t : ℕ) :
    periodicQuotientStateEquiv P h0 hper
        (Quotient.mk (periodicVisibleSymmetry P h0 hper).stateRel t) =
      ⟨t % period, Nat.mod_lt t hperiod⟩ := rfl

/-- Canonical bijection between the quotient state space of `fiveDayVisibleSymmetry` and `Fin 5`,
showing that the 5-day quotient MDP has exactly 5 states. -/
@[expose]
def fiveDayQuotientStateEquiv (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P) :
    Quotient (fiveDayVisibleSymmetry P h0 h5).stateRel ≃ Fin 5 :=
  periodicQuotientStateEquiv P h0 h5

/-- Evaluation of `fiveDayQuotientStateEquiv` on a state class `Quotient.mk _ t`. -/
lemma fiveDayQuotientStateEquiv_mk (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P) (t : ℕ) :
    fiveDayQuotientStateEquiv P h0 h5
        (Quotient.mk (fiveDayVisibleSymmetry P h0 h5).stateRel t) =
      ⟨t % 5, Nat.mod_lt t (by decide)⟩ := rfl

end VisibleAndHiddenSymmetry

section PolicyPullback

/-- Policy pullback operator $\Lambda$ lifting a stationary policy $\pi$ on the simple quotient
MDP of `periodicVisibleSymmetry` to `newsvendorMDP P` via
$\Lambda(\pi)(a \mid s_t) = \pi(a - F_t \mid [s_t])$. -/
@[expose]
def periodicPullbackPolicy {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P)
    (πQ : Quotient (periodicVisibleSymmetry P h0 hper).stateRel → PMF ℤ) : ℕ → PMF ℤ :=
  (periodicRelabeledMDP_relabeling P h0).pullbackPolicy
    ((periodicVisibleSymmetry P h0 hper).simplePullbackPolicy
      (periodicVisibleSymmetry_isSimple P h0 hper) πQ)

/-- Definitional unfolding of `periodicPullbackPolicy`. -/
lemma periodicPullbackPolicy_def {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P)
    (πQ : Quotient (periodicVisibleSymmetry P h0 hper).stateRel → PMF ℤ) :
    periodicPullbackPolicy P h0 hper πQ =
      (periodicRelabeledMDP_relabeling P h0).pullbackPolicy
        ((periodicVisibleSymmetry P h0 hper).simplePullbackPolicy
          (periodicVisibleSymmetry_isSimple P h0 hper) πQ) := rfl

/-- Every pulled-back policy `periodicPullbackPolicy P h0 hper πQ` is admissible for
`newsvendorMDP P`. -/
lemma isAdmissiblePolicy_periodicPullbackPolicy {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P)
    (πQ : Quotient (periodicVisibleSymmetry P h0 hper).stateRel → PMF ℤ) :
    (newsvendorMDP P).IsAdmissiblePolicy (periodicPullbackPolicy P h0 hper πQ) := by
  have hadm := (periodicRelabeledMDP_relabeling P h0).isAdmissiblePolicy_pullbackPolicy
    ((periodicVisibleSymmetry P h0 hper).simplePullbackPolicy
      (periodicVisibleSymmetry_isSimple P h0 hper) πQ)
  exact (periodicShapedMDP_isPolicyInvariantShaping P h0).sameTransitionStructure
    |>.isAdmissiblePolicy_iff.mpr hadm

/-- Pointwise evaluation formula $\Lambda(\pi)(a \mid s_t) = \pi(a - F_t \mid [s_t])$ for an
admissible quotient policy $\pi$ and an admissible order $a \in F_t + \mathbb{Z}_\delta$. -/
theorem periodicPullbackPolicy_apply_of_isAdmissible {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P)
    {πQ : Quotient (periodicVisibleSymmetry P h0 hper).stateRel → PMF ℤ}
    (hπQ : ((periodicVisibleSymmetry P h0 hper).simpleQuotientMDP
      (periodicVisibleSymmetry_isSimple P h0 hper)).IsAdmissiblePolicy πQ)
    {t : ℕ} {a : ℤ} (ha : a ∈ (newsvendorMDP P).admissible t) :
    periodicPullbackPolicy P h0 hper πQ t a =
      πQ (Quotient.mk (periodicVisibleSymmetry P h0 hper).stateRel t) (a - P.forecast t) := by
  have ha' : a ∈ (periodicShapedMDP P).admissible t := ha
  rw [periodicPullbackPolicy_def,
    (periodicRelabeledMDP_relabeling P h0).pullbackPolicy_apply_of_isAdmissible
      ((periodicVisibleSymmetry P h0 hper).isAdmissiblePolicy_simplePullbackPolicy
        (periodicVisibleSymmetry_isSimple P h0 hper) hπQ) ha',
    (periodicVisibleSymmetry P h0 hper).simplePullbackPolicy_apply]
  rfl

/-- Deterministic specialization of the pullback map $\Lambda$: for any admissible deterministic
quotient policy $d$, $\Lambda(\mathrm{deterministicPolicy}(d)) =
\mathrm{deterministicPolicy}(s_t \mapsto d([s_t]) + F_t)$. -/
theorem periodicPullbackPolicy_deterministicPolicy {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P)
    {d : Quotient (periodicVisibleSymmetry P h0 hper).stateRel → ℤ}
    (hd : ∀ q, d q ∈ ((periodicVisibleSymmetry P h0 hper).simpleQuotientMDP
      (periodicVisibleSymmetry_isSimple P h0 hper)).admissible q) :
    periodicPullbackPolicy P h0 hper (deterministicPolicy d) =
      deterministicPolicy fun t : ℕ ↦
        d (Quotient.mk (periodicVisibleSymmetry P h0 hper).stateRel t) + P.forecast t := by
  have hπQ :
      ((periodicVisibleSymmetry P h0 hper).simpleQuotientMDP
        (periodicVisibleSymmetry_isSimple P h0 hper)).IsAdmissiblePolicy
        (deterministicPolicy d) :=
    (isAdmissiblePolicy_deterministicPolicy_iff
      (M := (periodicVisibleSymmetry P h0 hper).simpleQuotientMDP
        (periodicVisibleSymmetry_isSimple P h0 hper))).mpr hd
  ext t a
  let q := Quotient.mk (periodicVisibleSymmetry P h0 hper).stateRel t
  let a₀ : ℤ := d q + P.forecast t
  have hdq : d q ∈ P.devSupport := by
    have hmem := hd q
    rwa [(periodicVisibleSymmetry P h0 hper).simpleQuotientMDP_admissible_mk
      (periodicVisibleSymmetry_isSimple P h0 hper) t, periodicRelabeledMDP_admissible] at hmem
  have ha₀ : a₀ ∈ (newsvendorMDP P).admissible t := by
    rw [newsvendorMDP_admissible]
    dsimp only [a₀]
    rw [add_comm]
    exact P.forecast_add_mem_admissibleOrders t hdq
  have hmass : periodicPullbackPolicy P h0 hper (deterministicPolicy d) t a₀ = 1 := by
    rw [periodicPullbackPolicy_apply_of_isAdmissible P h0 hper hπQ ha₀]
    dsimp only [a₀]
    rw [add_sub_cancel_right, deterministicPolicy_apply, PMF.pure_apply_self]
  rw [deterministicPolicy_apply]
  by_cases ha : a = a₀
  · rw [ha, hmass, PMF.pure_apply_self]
  · have hsupp :
        (periodicPullbackPolicy P h0 hper (deterministicPolicy d) t).support = {a₀} :=
      (PMF.apply_eq_one_iff _ _).mp hmass
    have hnot : a ∉ (periodicPullbackPolicy P h0 hper (deterministicPolicy d) t).support := by
      rw [hsupp, Set.mem_singleton_iff]
      exact ha
    have hzero : periodicPullbackPolicy P h0 hper (deterministicPolicy d) t a = 0 := by
      by_contra hne
      exact hnot ((PMF.mem_support_iff _ _).mpr hne)
    rw [hzero, PMF.pure_apply_of_ne _ _ ha]

/-- Optimality preservation under `periodicPullbackPolicy`: if $\pi$ is optimal for the simple
quotient MDP of `periodicVisibleSymmetry`, then $\Lambda(\pi)$ is optimal for `newsvendorMDP P`
at discount factor `0`. -/
theorem isOptimalPolicy_periodicPullbackPolicy {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P)
    {πQ : Quotient (periodicVisibleSymmetry P h0 hper).stateRel → PMF ℤ}
    (hπQ : ((periodicVisibleSymmetry P h0 hper).simpleQuotientMDP
      (periodicVisibleSymmetry_isSimple P h0 hper)).IsOptimalPolicy 0 πQ) :
    (newsvendorMDP P).IsOptimalPolicy 0 (periodicPullbackPolicy P h0 hper πQ) := by
  let sym := periodicVisibleSymmetry P h0 hper
  let hsimple := periodicVisibleSymmetry_isSimple P h0 hper
  have hπQ_adm : (sym.simpleQuotientMDP hsimple).IsAdmissiblePolicy πQ :=
    ((sym.simpleQuotientMDP hsimple).isOptimalPolicy_iff.mp hπQ).1
  have hrel_opt : (periodicRelabeledMDP P h0).IsOptimalPolicy 0
      (sym.simplePullbackPolicy hsimple πQ) :=
    sym.isOptimalPolicy_simplePullbackPolicy hsimple le_rfl zero_lt_one hπQ
  have hshaped_opt : (periodicShapedMDP P).IsOptimalPolicy 0
      (periodicPullbackPolicy P h0 hper πQ) :=
    ((periodicRelabeledMDP_relabeling P h0).isOptimalPolicy_pullbackPolicy_iff le_rfl zero_lt_one
      (sym.isAdmissiblePolicy_simplePullbackPolicy hsimple hπQ_adm)).mpr hrel_opt
  exact ((periodicShapedMDP_isPolicyInvariantShaping P h0).isOptimalPolicy_iff _).mpr hshaped_opt

/-- Injectivity of `periodicPullbackPolicy` on the set of admissible stationary policies of the
simple quotient MDP. -/
theorem periodicPullbackPolicy_injOn {period : ℕ} {hperiod : 0 < period}
    (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (hper : IsPeriodicDeviations period hperiod P) :
    Set.InjOn (periodicPullbackPolicy P h0 hper)
      {πQ | ((periodicVisibleSymmetry P h0 hper).simpleQuotientMDP
        (periodicVisibleSymmetry_isSimple P h0 hper)).IsAdmissiblePolicy πQ} := by
  let sym := periodicVisibleSymmetry P h0 hper
  let hsimple := periodicVisibleSymmetry_isSimple P h0 hper
  intro π₁ hπ₁ π₂ hπ₂ heq
  ext q d
  refine Quotient.inductionOn q fun t ↦ ?_
  by_cases hd : d ∈ P.devSupport
  · have ha : P.forecast t + d ∈ (newsvendorMDP P).admissible t :=
      P.forecast_add_mem_admissibleOrders t hd
    have h1 := periodicPullbackPolicy_apply_of_isAdmissible P h0 hper hπ₁ ha
    have h2 := periodicPullbackPolicy_apply_of_isAdmissible P h0 hper hπ₂ ha
    rw [heq] at h1
    have hval := h1.symm.trans h2
    rwa [add_sub_cancel_left] at hval
  · have hd_not : d ∉ (sym.simpleQuotientMDP hsimple).admissible (Quotient.mk sym.stateRel t) := by
      rwa [sym.simpleQuotientMDP_admissible_mk hsimple t, periodicRelabeledMDP_admissible]
    rw [hπ₁.apply_eq_zero hd_not, hπ₂.apply_eq_zero hd_not]

/-- Policy pullback operator $\Lambda$ for the 5-day cycle newsvendor problem. -/
@[expose]
def fiveDayPullbackPolicy (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P)
    (πQ : Quotient (fiveDayVisibleSymmetry P h0 h5).stateRel → PMF ℤ) : ℕ → PMF ℤ :=
  periodicPullbackPolicy P h0 h5 πQ

/-- Optimality preservation under `fiveDayPullbackPolicy`. -/
theorem isOptimalPolicy_fiveDayPullbackPolicy (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P)
    {πQ : Quotient (fiveDayVisibleSymmetry P h0 h5).stateRel → PMF ℤ}
    (hπQ : ((fiveDayVisibleSymmetry P h0 h5).simpleQuotientMDP
      (fiveDayVisibleSymmetry_isSimple P h0 h5)).IsOptimalPolicy 0 πQ) :
    (newsvendorMDP P).IsOptimalPolicy 0 (fiveDayPullbackPolicy P h0 h5 πQ) :=
  isOptimalPolicy_periodicPullbackPolicy P h0 h5 hπQ

/-- Injectivity of `fiveDayPullbackPolicy` on admissible policies of the 5-state quotient MDP. -/
theorem fiveDayPullbackPolicy_injOn (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
    (h5 : IsFiveDayPeriodicDeviations P) :
    Set.InjOn (fiveDayPullbackPolicy P h0 h5)
      {πQ | ((fiveDayVisibleSymmetry P h0 h5).simpleQuotientMDP
        (fiveDayVisibleSymmetry_isSimple P h0 h5)).IsAdmissiblePolicy πQ} :=
  periodicPullbackPolicy_injOn P h0 h5

end PolicyPullback

section FiveDayWitness

private def witnessDevSupport : Finset ℤ := {0, 1}

private def weekdayZeroProbNum : Fin 5 → ℕ := ![1, 2, 3, 4, 5]

private lemma weekdayZeroProbNum_apply (b : Fin 5) :
    weekdayZeroProbNum b = b.1 + 1 := by
  fin_cases b <;> rfl

private lemma weekdayZeroProbNum_lt (b : Fin 5) : weekdayZeroProbNum b < 40 := by
  rw [weekdayZeroProbNum_apply]
  omega

private def weekdayDevPMF (b : Fin 5) : PMF ℤ :=
  PMF.ofFinset
    (fun d : ℤ ↦
      if d = 0 then ((weekdayZeroProbNum b : ℝ≥0∞) / 40)
      else if d = 1 then (((40 - weekdayZeroProbNum b : ℕ) : ℝ≥0∞) / 40)
      else 0)
    witnessDevSupport
    (by
      rw [witnessDevSupport, Finset.sum_pair zero_ne_one]
      have hle : weekdayZeroProbNum b ≤ 40 := le_of_lt (weekdayZeroProbNum_lt b)
      simp only [↓reduceIte, one_ne_zero, ← ENNReal.add_div, ← Nat.cast_add,
        Nat.add_sub_of_le hle, Nat.cast_ofNat]
      exact ENNReal.div_self (by norm_num) (by norm_num))
    (fun d hd ↦ by
      simp only [witnessDevSupport, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
      simp [hd.1, hd.2])

private lemma weekdayDevPMF_zero_toReal (b : Fin 5) :
    (weekdayDevPMF b 0).toReal = (weekdayZeroProbNum b : ℝ) / 40 := by
  simp [weekdayDevPMF, PMF.ofFinset_apply, ENNReal.toReal_div]

private lemma weekdayDevPMF_one_toReal (b : Fin 5) :
    (weekdayDevPMF b 1).toReal = (40 - (weekdayZeroProbNum b : ℝ)) / 40 := by
  simp only [weekdayDevPMF, PMF.ofFinset_apply, witnessDevSupport, ↓reduceIte, one_ne_zero,
    ENNReal.toReal_div]
  rw [ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    Nat.cast_sub (le_of_lt (weekdayZeroProbNum_lt b))]
  rfl

private lemma weekdayDevPMF_injective : Function.Injective weekdayDevPMF := by
  intro b₁ b₂ heq
  have h0 : (weekdayDevPMF b₁ 0).toReal = (weekdayDevPMF b₂ 0).toReal :=
    congrArg ENNReal.toReal (congrFun (congrArg DFunLike.coe heq) 0)
  rw [weekdayDevPMF_zero_toReal, weekdayDevPMF_zero_toReal, weekdayZeroProbNum_apply,
    weekdayZeroProbNum_apply] at h0
  have hnat : b₁.1 + 1 = b₂.1 + 1 := by
    exact_mod_cast (div_left_inj₀ (by norm_num : (40 : ℝ) ≠ 0)).mp h0
  exact Fin.ext (by omega)

private def witnessForecast (t : ℕ) : ℤ :=
  @ite ℤ (∃ m : ℕ, t = m * m) (Classical.propDecidable _) 1 2

private lemma witnessForecast_eq_one_or_two (t : ℕ) :
    witnessForecast t = 1 ∨ witnessForecast t = 2 := by
  dsimp only [witnessForecast]
  split_ifs <;> simp

private lemma witnessForecast_not_periodic {t l : ℕ} (htl : t < l) :
    ∃ k : ℕ, witnessForecast (t + k) ≠ witnessForecast (l + k) := by
  classical
  let m : ℕ := t + l + 1
  have hm_sq : t ≤ m * m := by
    dsimp only [m]
    nlinarith
  refine ⟨m * m - t, ?_⟩
  have ht_eq : t + (m * m - t) = m * m := by omega
  have hl_eq : l + (m * m - t) = m * m + (l - t) := by omega
  have hsq_t : witnessForecast (t + (m * m - t)) = 1 := by
    dsimp only [witnessForecast]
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
  have hsq_l : witnessForecast (l + (m * m - t)) = 2 := by
    dsimp only [witnessForecast]
    exact ite_eq_right_iff.mpr fun hex ↦ absurd hex hnot_sq_l
  rw [hsq_t, hsq_l]
  decide

private def fiveDayWitnessParams : NewsvendorParams where
  devSupport := witnessDevSupport
  devSupport_nonempty := ⟨0, by simp [witnessDevSupport]⟩
  devPMF t := weekdayDevPMF ⟨t % 5, Nat.mod_lt t (by decide)⟩
  devPMF_support _ d hne := by
    by_contra hd
    have hnot : d ≠ 0 ∧ d ≠ 1 := by
      simpa [witnessDevSupport, Finset.mem_insert, Finset.mem_singleton, not_or] using hd
    exact hne (by simp [weekdayDevPMF, PMF.ofFinset_apply, hnot.1, hnot.2])
  forecast := witnessForecast
  demandBound := 4
  demand_nonneg t d hd := by
    have hF := witnessForecast_eq_one_or_two t
    simp only [witnessDevSupport, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hF with hF | hF <;> rcases hd with rfl | rfl <;> norm_num [hF]
  demand_lt_bound t d hd := by
    have hF := witnessForecast_eq_one_or_two t
    simp only [witnessDevSupport, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hF with hF | hF <;> rcases hd with rfl | rfl <;> norm_num [hF]
  purchaseCost := 5
  sellingPrice := 7
  purchaseCost_pos := by norm_num
  purchaseCost_lt_sellingPrice := by norm_num

private lemma fiveDayWitness_h0 : (0 : ℤ) ∈ fiveDayWitnessParams.devSupport := by
  simp [fiveDayWitnessParams, witnessDevSupport]

private lemma fiveDayWitness_isFiveDayPeriodic :
    IsFiveDayPeriodicDeviations fiveDayWitnessParams := by
  intro b k
  simp [fiveDayWitnessParams, Nat.mod_eq_of_lt b.2]

private lemma fiveDayWitness_expectedReward_forecast (t : ℕ)
    (ha : fiveDayWitnessParams.forecast t ∈
      (newsvendorMDP fiveDayWitnessParams).admissible t) :
    (newsvendorMDP fiveDayWitnessParams).expectedReward t
      (fiveDayWitnessParams.forecast t) ha =
        2 * (witnessForecast t : ℝ) := by
  rw [newsvendorMDP_expectedReward]
  change ∑ d ∈ witnessDevSupport,
    (weekdayDevPMF ⟨t % 5, Nat.mod_lt t (by decide)⟩ d).toReal *
      fiveDayWitnessParams.dailyProfitReward t (witnessForecast t) d =
    2 * (witnessForecast t : ℝ)
  rw [witnessDevSupport, Finset.sum_pair zero_ne_one]
  rw [weekdayDevPMF_zero_toReal, weekdayDevPMF_one_toReal]
  simp only [NewsvendorParams.dailyProfitReward_apply, add_zero]
  have hF : fiveDayWitnessParams.forecast t = witnessForecast t := rfl
  have hS : fiveDayWitnessParams.sellingPrice = 7 := rfl
  have hP : fiveDayWitnessParams.purchaseCost = 5 := rfl
  have hmin1 : min (witnessForecast t + 1) (witnessForecast t) = witnessForecast t :=
    min_eq_right (by omega)
  rw [hF, hS, hP, hmin1, min_self]
  ring

private lemma fiveDayWitness_expectedReward_forecast_add_one (t : ℕ)
    (ha : fiveDayWitnessParams.forecast t + 1 ∈
      (newsvendorMDP fiveDayWitnessParams).admissible t) :
    (newsvendorMDP fiveDayWitnessParams).expectedReward t
      (fiveDayWitnessParams.forecast t + 1) ha =
        2 * (witnessForecast t : ℝ) +
          (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
  rw [newsvendorMDP_expectedReward]
  change ∑ d ∈ witnessDevSupport,
    (weekdayDevPMF ⟨t % 5, Nat.mod_lt t (by decide)⟩ d).toReal *
      fiveDayWitnessParams.dailyProfitReward t (witnessForecast t + 1) d =
    2 * (witnessForecast t : ℝ) + (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40
  rw [witnessDevSupport, Finset.sum_pair zero_ne_one]
  rw [weekdayDevPMF_zero_toReal, weekdayDevPMF_one_toReal, weekdayZeroProbNum_apply]
  simp only [NewsvendorParams.dailyProfitReward_apply, add_zero, Nat.cast_add, Nat.cast_one]
  have hF : fiveDayWitnessParams.forecast t = witnessForecast t := rfl
  have hS : fiveDayWitnessParams.sellingPrice = 7 := rfl
  have hP : fiveDayWitnessParams.purchaseCost = 5 := rfl
  have hmin0 : min (witnessForecast t) (witnessForecast t + 1) = witnessForecast t :=
    min_eq_left (by omega)
  rw [hF, hS, hP, hmin0, min_self, Int.cast_add, Int.cast_one]
  ring

private lemma fiveDayWitness_maxExpectedReward (t : ℕ) :
    ((newsvendorMDP fiveDayWitnessParams).admissible t).attach.sup'
        (Finset.attach_nonempty_iff.mpr
          ((newsvendorMDP fiveDayWitnessParams).admissible_nonempty t))
        (fun a ↦ (newsvendorMDP fiveDayWitnessParams).expectedReward t a.1 a.2) =
      2 * (witnessForecast t : ℝ) +
        (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
  have hbonus : 0 < (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
    have hmod : ((t % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast Nat.mod_lt t (by decide)
    linarith
  have hadm1 : fiveDayWitnessParams.forecast t + 1 ∈
      (newsvendorMDP fiveDayWitnessParams).admissible t := by
    rw [newsvendorMDP_admissible]
    exact fiveDayWitnessParams.forecast_add_mem_admissibleOrders t
      (by simp [fiveDayWitnessParams, witnessDevSupport])
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun ⟨a, ha⟩ _ ↦ ?_
    have ha_cases : a = fiveDayWitnessParams.forecast t ∨
        a = fiveDayWitnessParams.forecast t + 1 := by
      have hmem := ha
      simp only [newsvendorMDP_admissible, NewsvendorParams.mem_admissibleOrders_iff,
        fiveDayWitnessParams, witnessDevSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with ⟨d, rfl | rfl, rfl⟩
      · left; exact add_zero _
      · right; rfl
    rcases ha_cases with rfl | rfl
    · rw [fiveDayWitness_expectedReward_forecast]
      linarith
    · rw [fiveDayWitness_expectedReward_forecast_add_one]
  · calc
      2 * (witnessForecast t : ℝ) + (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40
        = (newsvendorMDP fiveDayWitnessParams).expectedReward t
            (fiveDayWitnessParams.forecast t + 1) hadm1 :=
          (fiveDayWitness_expectedReward_forecast_add_one t hadm1).symm
      _ ≤ ((newsvendorMDP fiveDayWitnessParams).admissible t).attach.sup'
            (Finset.attach_nonempty_iff.mpr
              ((newsvendorMDP fiveDayWitnessParams).admissible_nonempty t))
            (fun a ↦ (newsvendorMDP fiveDayWitnessParams).expectedReward t a.1 a.2) :=
          Finset.le_sup'
            (fun a : {a : ℤ // a ∈ (newsvendorMDP fiveDayWitnessParams).admissible t} ↦
              (newsvendorMDP fiveDayWitnessParams).expectedReward t a.1 a.2)
            (Finset.mem_attach _ ⟨fiveDayWitnessParams.forecast t + 1, hadm1⟩)

private lemma fiveDayWitness_expectedReward_eq_of_actionRel
    (sim : (newsvendorMDP fiveDayWitnessParams).VisibleSymmetry)
    {p₁ p₂ : Σ t : ℕ, {a : ℤ // a ∈ (newsvendorMDP fiveDayWitnessParams).admissible t}}
    (hact : sim.actionRel p₁ p₂) :
    (newsvendorMDP fiveDayWitnessParams).expectedReward p₁.1 p₁.2.1 p₁.2.2 =
      (newsvendorMDP fiveDayWitnessParams).expectedReward p₂.1 p₂.2.1 p₂.2.2 := by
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

private lemma fiveDayWitness_maxExpectedReward_eq_of_stateRel
    (sim : (newsvendorMDP fiveDayWitnessParams).VisibleSymmetry)
    {t l : ℕ} (hrel : sim.stateRel t l) :
    ((newsvendorMDP fiveDayWitnessParams).admissible t).attach.sup'
        (Finset.attach_nonempty_iff.mpr
          ((newsvendorMDP fiveDayWitnessParams).admissible_nonempty t))
        (fun a ↦ (newsvendorMDP fiveDayWitnessParams).expectedReward t a.1 a.2) =
      ((newsvendorMDP fiveDayWitnessParams).admissible l).attach.sup'
        (Finset.attach_nonempty_iff.mpr
          ((newsvendorMDP fiveDayWitnessParams).admissible_nonempty l))
        (fun a ↦ (newsvendorMDP fiveDayWitnessParams).expectedReward l a.1 a.2) := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun a₁ _ ↦ ?_
    obtain ⟨a₂, hact⟩ := sim.lift_action ⟨t, a₁⟩ l hrel
    rw [fiveDayWitness_expectedReward_eq_of_actionRel sim hact]
    exact Finset.le_sup'
      (fun a : {a : ℤ // a ∈ (newsvendorMDP fiveDayWitnessParams).admissible l} ↦
        (newsvendorMDP fiveDayWitnessParams).expectedReward l a.1 a.2)
      (Finset.mem_attach _ a₂)
  · refine Finset.sup'_le _ _ fun a₂ _ ↦ ?_
    obtain ⟨a₁, hact⟩ := sim.lift_action ⟨l, a₂⟩ t (sim.stateRel.symm hrel)
    rw [fiveDayWitness_expectedReward_eq_of_actionRel sim hact]
    exact Finset.le_sup'
      (fun a : {a : ℤ // a ∈ (newsvendorMDP fiveDayWitnessParams).admissible t} ↦
        (newsvendorMDP fiveDayWitnessParams).expectedReward t a.1 a.2)
      (Finset.mem_attach _ a₁)

private lemma fiveDayWitness_no_nontrivial_visibleSymmetry
    (sim : (newsvendorMDP fiveDayWitnessParams).VisibleSymmetry) :
    (∀ t l : ℕ, sim.stateRel t l ↔ t = l) ∧
      (∀ p₁ p₂ : Σ t : ℕ, {a : ℤ // a ∈ (newsvendorMDP fiveDayWitnessParams).admissible t},
        sim.actionRel p₁ p₂ ↔ p₁ = p₂) := by
  have hforecast_eq : ∀ {t l : ℕ}, sim.stateRel t l → witnessForecast t = witnessForecast l := by
    intro t l hrel
    have hmax := fiveDayWitness_maxExpectedReward_eq_of_stateRel sim hrel
    rw [fiveDayWitness_maxExpectedReward t, fiveDayWitness_maxExpectedReward l] at hmax
    have hreal40 :
        80 * (witnessForecast t : ℝ) + (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) =
          80 * (witnessForecast l : ℝ) + (80 - 7 * (((l % 5 : ℕ) : ℝ) + 1)) := by
      linarith
    have hint :
        80 * witnessForecast t + (80 - 7 * (((t % 5 : ℕ) : ℤ) + 1)) =
          80 * witnessForecast l + (80 - 7 * (((l % 5 : ℕ) : ℤ) + 1)) := by
      exact_mod_cast hreal40
    have ht_mod : ((t % 5 : ℕ) : ℤ) < 5 := by exact_mod_cast Nat.mod_lt t (by decide)
    have hl_mod : ((l % 5 : ℕ) : ℤ) < 5 := by exact_mod_cast Nat.mod_lt l (by decide)
    omega
  have hstate : ∀ t l : ℕ, sim.stateRel t l ↔ t = l := by
    intro t l
    refine ⟨fun hrel ↦ ?_, fun heq ↦ heq ▸ sim.stateRel.refl t⟩
    by_contra hne
    rcases lt_trichotomy t l with hlt | rfl | hgt
    · obtain ⟨k, hk⟩ := witnessForecast_not_periodic hlt
      exact hk (hforecast_eq (visibleSymmetry_stateRel_shift fiveDayWitnessParams sim hrel k))
    · exact hne rfl
    · obtain ⟨k, hk⟩ := witnessForecast_not_periodic hgt
      exact hk (hforecast_eq
        (visibleSymmetry_stateRel_shift fiveDayWitnessParams sim (sim.stateRel.symm hrel) k))
  refine ⟨hstate, fun p₁ p₂ ↦ ⟨fun hact ↦ ?_, fun heq ↦ heq ▸ sim.actionRel.refl p₁⟩⟩
  have ht_eq : p₁.1 = p₂.1 := (hstate p₁.1 p₂.1).mp (sim.actionRel_state p₁ p₂ hact)
  have hexp_eq := fiveDayWitness_expectedReward_eq_of_actionRel sim hact
  rcases p₁ with ⟨t₁, ⟨a₁, ha₁⟩⟩
  rcases p₂ with ⟨t₂, ⟨a₂, ha₂⟩⟩
  dsimp only at ht_eq hexp_eq
  subst ht_eq
  have ha₁_cases : a₁ = fiveDayWitnessParams.forecast t₁ ∨
      a₁ = fiveDayWitnessParams.forecast t₁ + 1 := by
    have hmem := ha₁
    simp only [newsvendorMDP_admissible, NewsvendorParams.mem_admissibleOrders_iff,
      fiveDayWitnessParams, witnessDevSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨d, rfl | rfl, rfl⟩
    · left; exact add_zero _
    · right; rfl
  have ha₂_cases : a₂ = fiveDayWitnessParams.forecast t₁ ∨
      a₂ = fiveDayWitnessParams.forecast t₁ + 1 := by
    have hmem := ha₂
    simp only [newsvendorMDP_admissible, NewsvendorParams.mem_admissibleOrders_iff,
      fiveDayWitnessParams, witnessDevSupport, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with ⟨d, rfl | rfl, rfl⟩
    · left; exact add_zero _
    · right; rfl
  have hbonus : 0 < (80 - 7 * (((t₁ % 5 : ℕ) : ℝ) + 1)) / 40 := by
    have hmod : ((t₁ % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast Nat.mod_lt t₁ (by decide)
    linarith
  have ha_eq : a₁ = a₂ := by
    rcases ha₁_cases with rfl | rfl <;> rcases ha₂_cases with rfl | rfl
    · rfl
    · rw [fiveDayWitness_expectedReward_forecast,
        fiveDayWitness_expectedReward_forecast_add_one] at hexp_eq
      linarith
    · rw [fiveDayWitness_expectedReward_forecast_add_one,
        fiveDayWitness_expectedReward_forecast] at hexp_eq
      linarith
    · rfl
  subst ha_eq
  rfl

private lemma fiveDayWitness_quotient_optimal :
    let sym := fiveDayVisibleSymmetry fiveDayWitnessParams fiveDayWitness_h0
      fiveDayWitness_isFiveDayPeriodic
    let hsimple := fiveDayVisibleSymmetry_isSimple fiveDayWitnessParams fiveDayWitness_h0
      fiveDayWitness_isFiveDayPeriodic
    (sym.simpleQuotientMDP hsimple).IsOptimalPolicy 0 (deterministicPolicy fun _ ↦ (1 : ℤ)) := by
  let sym := fiveDayVisibleSymmetry fiveDayWitnessParams fiveDayWitness_h0
    fiveDayWitness_isFiveDayPeriodic
  let hsimple := fiveDayVisibleSymmetry_isSimple fiveDayWitnessParams fiveDayWitness_h0
    fiveDayWitness_isFiveDayPeriodic
  let Q := sym.simpleQuotientMDP hsimple
  let πQ : Quotient sym.stateRel → PMF ℤ := deterministicPolicy fun _ ↦ (1 : ℤ)
  have hd_adm : ∀ q : Quotient sym.stateRel, (1 : ℤ) ∈ Q.admissible q := fun q ↦ by
    refine Quotient.inductionOn q fun t ↦ ?_
    rw [sym.simpleQuotientMDP_admissible_mk hsimple t, periodicRelabeledMDP_admissible]
    simp [fiveDayWitnessParams, witnessDevSupport]
  have hπQ_adm : Q.IsAdmissiblePolicy πQ :=
    (isAdmissiblePolicy_deterministicPolicy_iff (M := Q)).mpr hd_adm
  have hexp_zero : ∀ (t : ℕ) (ha : (0 : ℤ) ∈ (periodicRelabeledMDP fiveDayWitnessParams
      fiveDayWitness_h0).admissible t),
      (periodicRelabeledMDP fiveDayWitnessParams fiveDayWitness_h0).expectedReward t 0 ha = 0 := by
    intro t ha
    rw [periodicRelabeledMDP_expectedReward]
    simp
  have hexp_one : ∀ (t : ℕ) (ha : (1 : ℤ) ∈ (periodicRelabeledMDP fiveDayWitnessParams
      fiveDayWitness_h0).admissible t),
      (periodicRelabeledMDP fiveDayWitnessParams fiveDayWitness_h0).expectedReward t 1 ha =
        (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
    intro t ha
    rw [periodicRelabeledMDP_expectedReward]
    change ∑ d ∈ witnessDevSupport,
      (weekdayDevPMF ⟨t % 5, Nat.mod_lt t (by decide)⟩ d).toReal *
        periodicShapedReward fiveDayWitnessParams t
          (1 + fiveDayWitnessParams.forecast t) d =
      (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40
    rw [witnessDevSupport, Finset.sum_pair zero_ne_one, weekdayDevPMF_zero_toReal,
      weekdayDevPMF_one_toReal, weekdayZeroProbNum_apply]
    simp only [periodicShapedReward_forecast_add, Nat.cast_add, Nat.cast_one]
    have hS : fiveDayWitnessParams.sellingPrice = 7 := rfl
    have hP : fiveDayWitnessParams.purchaseCost = 5 := rfl
    rw [hS, hP]
    norm_num
    ring
  rw [Q.isOptimalPolicy_iff]
  refine ⟨hπQ_adm, fun q ↦ ?_⟩
  refine Quotient.inductionOn q fun t ↦ ?_
  let q₀ := Quotient.mk sym.stateRel t
  have hadm_eq : Q.admissible q₀ = witnessDevSupport := by
    rw [sym.simpleQuotientMDP_admissible_mk hsimple t, periodicRelabeledMDP_admissible]
    rfl
  have hmem_iff : ∀ a : ℤ, a ∈ Q.admissible q₀ ↔
      a ∈ (periodicRelabeledMDP fiveDayWitnessParams fiveDayWitness_h0).admissible t := fun a ↦ by
    rw [sym.simpleQuotientMDP_admissible_mk hsimple t]
  have hval_πQ : Q.valueFn 0 πQ q₀ = (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
    rw [Q.valueFn_zero_discount hπQ_adm q₀]
    let term : ℤ → ℝ := fun a ↦
      if ha : a ∈ Q.admissible q₀ then
        (πQ q₀ a).toReal *
          (periodicRelabeledMDP fiveDayWitnessParams fiveDayWitness_h0).expectedReward t a
            ((hmem_iff a).mp ha)
      else 0
    have hterm_πQ : ∀ a ∈ (Q.admissible q₀).attach,
        (πQ q₀ a.1).toReal * Q.expectedReward q₀ a.1 a.2 = term a.1 := fun ⟨a, ha⟩ _ ↦ by
      dsimp only [term]
      rw [dite_eq_left ha,
        sym.simpleQuotientMDP_expectedReward_mk hsimple t a ((hmem_iff a).mp ha)]
    rw [Finset.sum_congr rfl hterm_πQ, Finset.sum_attach (Q.admissible q₀) term,
      Finset.sum_eq_single (1 : ℤ)]
    · dsimp only [term]
      rw [dite_eq_left (hd_adm q₀)]
      simp only [πQ, deterministicPolicy_apply, PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
      exact hexp_one t _
    · intro a _ hne
      dsimp only [term]
      by_cases ha : a ∈ Q.admissible q₀
      · rw [dite_eq_left ha]
        simp [πQ, deterministicPolicy_apply, PMF.pure_apply, hne]
      · exact dite_eq_right ha
    · intro hnot
      exact absurd (hd_adm q₀) hnot
  have hopt_le : Q.optValueFn 0 q₀ ≤ (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
    rw [Q.optValueFn_def]
    refine csSup_le ⟨Q.valueFn 0 πQ q₀, ⟨⟨πQ, hπQ_adm⟩, rfl⟩⟩ ?_
    rintro _ ⟨⟨ρ, hρ⟩, rfl⟩
    dsimp only
    rw [Q.valueFn_zero_discount hρ q₀]
    have hbonus : 0 < (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
      have hmod : ((t % 5 : ℕ) : ℝ) < 5 := by exact_mod_cast Nat.mod_lt t (by decide)
      linarith
    have hterm : ∀ a ∈ (Q.admissible q₀).attach,
        (ρ q₀ a.1).toReal * Q.expectedReward q₀ a.1 a.2 ≤
          (ρ q₀ a.1).toReal * ((80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40) := fun ⟨a, ha⟩ _ ↦ by
      refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      rw [sym.simpleQuotientMDP_expectedReward_mk hsimple t a ((hmem_iff a).mp ha)]
      have ha_cases : a = 0 ∨ a = 1 := by
        rw [hadm_eq, witnessDevSupport, Finset.mem_insert, Finset.mem_singleton] at ha
        exact ha
      rcases ha_cases with rfl | rfl
      · rw [hexp_zero t _]
        exact le_of_lt hbonus
      · rw [hexp_one t _]
    calc
      ∑ a ∈ (Q.admissible q₀).attach, (ρ q₀ a.1).toReal * Q.expectedReward q₀ a.1 a.2
        ≤ ∑ a ∈ (Q.admissible q₀).attach,
            (ρ q₀ a.1).toReal * ((80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40) :=
          Finset.sum_le_sum hterm
      _ = ∑ a ∈ Q.admissible q₀,
            (ρ q₀ a).toReal * ((80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40) :=
          Finset.sum_attach (Q.admissible q₀) fun a ↦
            (ρ q₀ a).toReal * ((80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40)
      _ = (∑ a ∈ Q.admissible q₀, (ρ q₀ a).toReal) * ((80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40) :=
          (Finset.sum_mul _ _ _).symm
      _ = (80 - 7 * (((t % 5 : ℕ) : ℝ) + 1)) / 40 := by
          rw [hρ.sum_toReal_eq_one q₀, one_mul]
  exact le_antisymm (Q.valueFn_le_optValueFn le_rfl zero_lt_one hπQ_adm q₀)
    (hopt_le.trans_eq hval_πQ.symm)

/-- Concrete non-degenerate 5-day cycle witness: there exists a multi-period newsvendor instance
with bounded aperiodic demand forecasts $F_t \in \{1, 2\}$, five pairwise distinct weekday
deviation distributions for $b \in \{0, 1, 2, 3, 4\}$, no nontrivial visible symmetry on the
original MDP $\mathcal{M}$, a 5-state simple quotient MDP (`Quotient ... ≃ Fin 5`), and an
optimal quotient policy whose pullback $\Lambda(\pi_Q)$ is optimal for $\mathcal{M}$ at
discount factor `0`. -/
theorem exists_fiveDayNewsvendor_hiddenSymmetry_witness :
    ∃ (P : NewsvendorParams) (h0 : (0 : ℤ) ∈ P.devSupport)
      (h5 : IsFiveDayPeriodicDeviations P)
      (πQ : Quotient (fiveDayVisibleSymmetry P h0 h5).stateRel → PMF ℤ),
      (∀ b₁ b₂ : Fin 5, P.devPMF b₁.1 = P.devPMF b₂.1 → b₁ = b₂) ∧
      (∀ (sim : (newsvendorMDP P).VisibleSymmetry) (t l : ℕ), sim.stateRel t l ↔ t = l) ∧
      (∀ (sim : (newsvendorMDP P).VisibleSymmetry)
        (p₁ p₂ : Σ t : ℕ, {a : ℤ // a ∈ (newsvendorMDP P).admissible t}),
        sim.actionRel p₁ p₂ ↔ p₁ = p₂) ∧
      Nonempty (Quotient (fiveDayVisibleSymmetry P h0 h5).stateRel ≃ Fin 5) ∧
      ((fiveDayVisibleSymmetry P h0 h5).simpleQuotientMDP
        (fiveDayVisibleSymmetry_isSimple P h0 h5)).IsOptimalPolicy 0 πQ ∧
      (newsvendorMDP P).IsOptimalPolicy 0 (fiveDayPullbackPolicy P h0 h5 πQ) := by
  refine ⟨fiveDayWitnessParams, fiveDayWitness_h0, fiveDayWitness_isFiveDayPeriodic,
    deterministicPolicy fun _ ↦ (1 : ℤ),
    fun b₁ b₂ heq ↦ weekdayDevPMF_injective (by
      simpa [fiveDayWitnessParams, Nat.mod_eq_of_lt b₁.2, Nat.mod_eq_of_lt b₂.2] using heq),
    (fiveDayWitness_no_nontrivial_visibleSymmetry · |>.1),
    (fiveDayWitness_no_nontrivial_visibleSymmetry · |>.2),
    ⟨fiveDayQuotientStateEquiv fiveDayWitnessParams fiveDayWitness_h0
      fiveDayWitness_isFiveDayPeriodic⟩,
    fiveDayWitness_quotient_optimal,
    isOptimalPolicy_fiveDayPullbackPolicy fiveDayWitnessParams fiveDayWitness_h0
      fiveDayWitness_isFiveDayPeriodic fiveDayWitness_quotient_optimal⟩

end FiveDayWitness

end Papers.arxiv_2209_10295

end
