module

/- Source paper attribution (adapted work):
   Adapted from: Théo Moins, Julyan Arbel, Anne Dutfoy, and Stéphane Girard,
   "On the use of a local R-hat to improve MCMC convergence diagnostic",
   arXiv:2205.06694, https://arxiv.org/abs/2205.06694.
   Copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied.
-/

public import Mathlib.Probability.CDF
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Moments.Variance

/-!
# Population Local R-Hat Diagnostic and Closed-Form Identities

This module formalizes the population theory of the localized Gelman--Rubin convergence
diagnostic $R(x)$ and its supremum $R_\infty = \sup_x R(x)$ across $m$ chains, anchored to
Section 2.1, Section 3.1, Appendix B.1, and Appendix D of Théo Moins, Julyan Arbel,
Anne Dutfoy, and Stéphane Girard, *"On the use of a local $\hat{R}$ to improve MCMC
convergence diagnostic"* (`arXiv:2205.06694`).

## Main declarations

* `Papers.arxiv_2205_06694.withinVar`, `Papers.arxiv_2205_06694.betweenVar`,
  `Papers.arxiv_2205_06694.localRVal`: algebraic population within-chain variance,
  between-chain variance, and local $R$-value on $m$-tuples of probability values, together with
  pairwise-difference identities (`Papers.arxiv_2205_06694.betweenVar_eq_pairwise_sum`,
  `Papers.arxiv_2205_06694.betweenVar_eq_half_sum_sq`,
  `Papers.arxiv_2205_06694.localRVal_eq_pairwise_sum`), ratio identities
  (`Papers.arxiv_2205_06694.localRVal_sq_eq_ratio`,
  `Papers.arxiv_2205_06694.localRVal_sq_eq_mean_survival_ratio`), survival symmetry
  (`Papers.arxiv_2205_06694.localRVal_one_sub`), constancy characterizations
  (`Papers.arxiv_2205_06694.betweenVar_eq_zero_iff`,
  `Papers.arxiv_2205_06694.withinVar_eq_zero_iff`), and tail bounds
  (`Papers.arxiv_2205_06694.localRVal_sq_sub_one_le_of_le`,
  `Papers.arxiv_2205_06694.localRVal_sq_sub_one_le_of_one_sub_le`).
* `Papers.arxiv_2205_06694.indLe`, `Papers.arxiv_2205_06694.indLeVec`,
  `Papers.arxiv_2205_06694.condMean`, `Papers.arxiv_2205_06694.condVar`,
  `Papers.arxiv_2205_06694.popWithinVar`, `Papers.arxiv_2205_06694.popBetweenVar`,
  `Papers.arxiv_2205_06694.popR`: measure-theoretic indicator random variables, conditional
  chain moments, and population total-variance quantities on a probability space $(\Omega, P)$.
* `Papers.arxiv_2205_06694.law_of_total_variance`: discrete-conditioning law of total variance
  $\mathrm{Var}[Y] = \mathbb{E}[\mathrm{Var}[Y \mid Z]] + \mathrm{Var}[\mathbb{E}[Y \mid Z]]$.
* `Papers.arxiv_2205_06694.popWithinVar_indLe_eq_withinVar`,
  `Papers.arxiv_2205_06694.popBetweenVar_indLe_eq_betweenVar`,
  `Papers.arxiv_2205_06694.popR_indLe_eq_localRVal`,
  `Papers.arxiv_2205_06694.popR_indLe_eq_pairwise_sum`,
  `Papers.arxiv_2205_06694.popR_indLe_cdf_eq_pairwise_sum`: univariate closed-form
  representation of $W(x)$, $B(x)$, and $R(x)$ in terms of the chain cumulative distribution
  functions $F_j(x)$.
* `Papers.arxiv_2205_06694.popWithinVar_indLeVec_eq_withinVar`,
  `Papers.arxiv_2205_06694.popBetweenVar_indLeVec_eq_betweenVar`,
  `Papers.arxiv_2205_06694.popR_indLeVec_eq_localRVal`,
  `Papers.arxiv_2205_06694.popR_indLeVec_eq_pairwise_sum`: multivariate closed-form extension
  on $\mathbb{R}^d$.
* `Papers.arxiv_2205_06694.localR`, `Papers.arxiv_2205_06694.localRInf`: functional local
  $R(x)$ and supremum $R_\infty$, together with lower bound $R(x) \ge 1$
  (`Papers.arxiv_2205_06694.localR_ge_one`), equality characterization
  (`Papers.arxiv_2205_06694.localR_eq_one_iff_of_continuous`,
  `Papers.arxiv_2205_06694.forall_betweenVar_eq_zero_iff`), tail convergence $R(x) \to 1$ as
  $|x| \to \infty$ (`Papers.arxiv_2205_06694.tendsto_localR_atTop`,
  `Papers.arxiv_2205_06694.tendsto_localR_atBot`), continuity under overlapping supports
  (`Papers.arxiv_2205_06694.continuous_localR_of_overlapping`), and finiteness of $R_\infty$
  (`Papers.arxiv_2205_06694.bddAbove_range_localR_of_overlapping`).
* `Papers.arxiv_2205_06694.singleDeviant`, `Papers.arxiv_2205_06694.localR_singleDeviant`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_neg`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_le_at_start`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_eq_at_start`,
  `Papers.arxiv_2205_06694.localRInf_singleDeviant_eq_sSup_Ici`,
  `Papers.arxiv_2205_06694.le_localRInf_singleDeviant_of_start`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_le_at_end`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_eq_at_end`,
  `Papers.arxiv_2205_06694.localRInf_singleDeviant_eq_sSup_Iic`,
  `Papers.arxiv_2205_06694.le_localRInf_singleDeviant_of_end`: closed-form formulas, symmetry,
  and support-bound reductions when $m - 1$ chains share distribution $G$ and one chain follows
  $G_m$.

## Source correspondence

Anchored to `arXiv:2205.06694`:

* Equation `eq:LTV` (`content/local_rhat.tex`, lines 12--16):
  `Papers.arxiv_2205_06694.law_of_total_variance`.
* Proposition `prop-calcul-R` / Equation `eq:R_theorique` (`content/local_rhat.tex`,
  lines 36--43; `content/appendix.tex`, lines 102--124):
  `Papers.arxiv_2205_06694.popWithinVar_indLe_eq_withinVar`,
  `Papers.arxiv_2205_06694.popBetweenVar_indLe_eq_betweenVar`,
  `Papers.arxiv_2205_06694.popR_indLe_eq_localRVal`,
  `Papers.arxiv_2205_06694.popR_indLe_eq_pairwise_sum`,
  `Papers.arxiv_2205_06694.popR_indLe_cdf_eq_pairwise_sum`.
* Multivariate Equation `eq:R_theorique_multi` (`content/multivariate.tex`, lines 7--17):
  `Papers.arxiv_2205_06694.popWithinVar_indLeVec_eq_withinVar`,
  `Papers.arxiv_2205_06694.popBetweenVar_indLeVec_eq_betweenVar`,
  `Papers.arxiv_2205_06694.popR_indLeVec_eq_localRVal`,
  `Papers.arxiv_2205_06694.popR_indLeVec_eq_pairwise_sum`.
* Proposition `prop-first` (`content/local_rhat.tex`, lines 47--61; `content/appendix.tex`,
  lines 125--145): `Papers.arxiv_2205_06694.localR_ge_one`,
  `Papers.arxiv_2205_06694.localR_eq_one_iff_of_continuous`,
  `Papers.arxiv_2205_06694.tendsto_localR_atTop`,
  `Papers.arxiv_2205_06694.tendsto_localR_atBot`,
  `Papers.arxiv_2205_06694.continuous_localR_of_overlapping`,
  `Papers.arxiv_2205_06694.bddAbove_range_localR_of_overlapping`.
* Lemma `lem-support` (`content/appendix.tex`, lines 683--720):
  `Papers.arxiv_2205_06694.localR_singleDeviant`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_neg`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_le_at_start`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_eq_at_start`,
  `Papers.arxiv_2205_06694.localRInf_singleDeviant_eq_sSup_Ici`,
  `Papers.arxiv_2205_06694.le_localRInf_singleDeviant_of_start`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_le_at_end`,
  `Papers.arxiv_2205_06694.localR_singleDeviant_eq_at_end`,
  `Papers.arxiv_2205_06694.localRInf_singleDeviant_eq_sSup_Iic`,
  `Papers.arxiv_2205_06694.le_localRInf_singleDeviant_of_end`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06694

open Function MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal

/-! ### 1. Core Algebraic and Population Definitions on Tuples of Probability Values -/

section Algebraic

variable {m : ℕ}

/-- Average within-chain Bernoulli variance $\frac{1}{m}\sum_{j=1}^m p_j(1 - p_j)$ associated
with an $m$-tuple of probability values $p : \mathrm{Fin}\, m \to \mathbb{R}$. -/
def withinVar (p : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, p j * (1 - p j)

/-- Between-chain variance
$\frac{1}{m}\sum_{j=1}^m p_j^2 - \left(\frac{1}{m}\sum_{j=1}^m p_j\right)^2$ associated with an
$m$-tuple of real values $p : \mathrm{Fin}\, m \to \mathbb{R}$. -/
def betweenVar (p : Fin m → ℝ) : ℝ :=
  (1 / (m : ℝ)) * ∑ j : Fin m, p j ^ 2 - ((1 / (m : ℝ)) * ∑ j : Fin m, p j) ^ 2

/-- Algebraic local $R$-value $\sqrt{1 + B/W}$ on a tuple $p : \mathrm{Fin}\, m \to \mathbb{R}$.
When `withinVar p = 0`, Lean's division convention `betweenVar p / 0 = 0` yields
`localRVal p = 1`, matching the continuous extension at points where all chains satisfy
$F_j(x) = 0$ or all satisfy $F_j(x) = 1$. -/
def localRVal (p : Fin m → ℝ) : ℝ :=
  √(1 + betweenVar p / withinVar p)

/-- Explicit formula for `withinVar`. -/
theorem withinVar_def (p : Fin m → ℝ) :
    withinVar p = (1 / (m : ℝ)) * ∑ j : Fin m, p j * (1 - p j) :=
  (rfl)

/-- Explicit formula for `betweenVar`. -/
theorem betweenVar_def (p : Fin m → ℝ) :
    betweenVar p =
      (1 / (m : ℝ)) * ∑ j : Fin m, p j ^ 2 - ((1 / (m : ℝ)) * ∑ j : Fin m, p j) ^ 2 :=
  (rfl)

/-- Explicit formula for `localRVal`. -/
theorem localRVal_def (p : Fin m → ℝ) :
    localRVal p = √(1 + betweenVar p / withinVar p) :=
  (rfl)

@[simp, grind =]
theorem withinVar_zero (m : ℕ) : withinVar (0 : Fin m → ℝ) = 0 := by
  simp [withinVar_def]

@[simp]
theorem withinVar_ones (m : ℕ) : withinVar (fun _ : Fin m ↦ (1 : ℝ)) = 0 := by
  simp [withinVar_def]

@[simp]
theorem betweenVar_const (m : ℕ) (c : ℝ) : betweenVar (fun _ : Fin m ↦ c) = 0 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [betweenVar_def]
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    simp only [betweenVar_def, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

@[simp]
theorem localRVal_const (m : ℕ) (c : ℝ) : localRVal (fun _ : Fin m ↦ c) = 1 := by
  simp [localRVal_def]

/-- If every entry $p_j$ lies in $[0, 1]$, then `withinVar p` is non-negative. -/
theorem withinVar_nonneg {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) :
    0 ≤ withinVar p := by
  rw [withinVar_def]
  refine mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ ?_)
  exact mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2)

/-- Double-sum identity expressing `betweenVar p` as $\frac{1}{2m^2}\sum_{j,k} (p_j - p_k)^2$. -/
theorem betweenVar_eq_half_sum_sq (p : Fin m → ℝ) :
    betweenVar p = (1 / (2 * (m : ℝ) ^ 2)) * ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [betweenVar_def]
  · have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hsum :
        ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 =
          2 * (m : ℝ) * ∑ j : Fin m, p j ^ 2 - 2 * (∑ j : Fin m, p j) ^ 2 := by
      calc
        ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2
            = ∑ j : Fin m, ∑ k : Fin m, (p j ^ 2 - 2 * (p j * p k) + p k ^ 2) := by
              refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
              ring
        _ = ∑ j : Fin m,
              ((m : ℝ) * p j ^ 2 - 2 * (p j * ∑ k : Fin m, p k) + ∑ k : Fin m, p k ^ 2) := by
              refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← mul_sum, ← mul_sum]
        _ = (m : ℝ) * ∑ j : Fin m, p j ^ 2 -
              2 * ((∑ j : Fin m, p j) * ∑ k : Fin m, p k) +
              (m : ℝ) * ∑ k : Fin m, p k ^ 2 := by
              rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
                Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul]
        _ = 2 * (m : ℝ) * ∑ j : Fin m, p j ^ 2 - 2 * (∑ j : Fin m, p j) ^ 2 := by ring
    rw [hsum, betweenVar_def]
    field_simp

/-- Ordered-pair identity expressing `betweenVar p` as
$\frac{1}{m^2}\sum_{j < k} (p_j - p_k)^2$. -/
theorem betweenVar_eq_pairwise_sum (p : Fin m → ℝ) :
    betweenVar p =
      (1 / (m : ℝ) ^ 2) * ∑ j : Fin m, ∑ k ∈ univ.filter (j < ·), (p j - p k) ^ 2 := by
  have hpair :
      ∑ j : Fin m, ∑ k : Fin m, (p j - p k) ^ 2 =
        2 * ∑ j : Fin m, ∑ k ∈ univ.filter (j < ·), (p j - p k) ^ 2 := by
    have hsplit :
        ∀ j : Fin m,
          ∑ k : Fin m, (p j - p k) ^ 2 =
            ∑ k ∈ univ.filter (j < ·), (p j - p k) ^ 2 +
              ∑ k ∈ univ.filter (· < j), (p j - p k) ^ 2 := by
      intro j
      rw [← sum_filter_add_sum_filter_not univ (j < ·)]
      congr 1
      have hsub :
          ∑ k ∈ univ.filter (fun k ↦ ¬j < k), (p j - p k) ^ 2 =
            ∑ k ∈ univ.filter (· ≤ j), (p j - p k) ^ 2 := by
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp [not_lt]
      have hle : univ.filter (· ≤ j) = insert j (univ.filter (· < j)) := by
        ext k
        simp [le_iff_eq_or_lt, eq_comm]
      rw [hsub, hle, sum_insert (by simp)]
      simp
    simp_rw [hsplit, sum_add_distrib]
    have hswap :
        ∑ j : Fin m, ∑ k ∈ univ.filter (· < j), (p j - p k) ^ 2 =
          ∑ k : Fin m, ∑ j ∈ univ.filter (k < ·), (p k - p j) ^ 2 := by
      calc
        ∑ j : Fin m, ∑ k ∈ univ.filter (· < j), (p j - p k) ^ 2
            = ∑ j : Fin m, ∑ k : Fin m, if k < j then (p j - p k) ^ 2 else 0 :=
              sum_congr rfl fun j _ ↦ sum_filter _ _
        _ = ∑ k : Fin m, ∑ j : Fin m, if k < j then (p j - p k) ^ 2 else 0 := sum_comm
        _ = ∑ k : Fin m, ∑ j ∈ univ.filter (k < ·), (p k - p j) ^ 2 := by
              refine sum_congr rfl fun k _ ↦ ?_
              rw [← sum_filter]
              exact sum_congr rfl fun j _ ↦ by ring
    rw [hswap]
    ring
  rw [betweenVar_eq_half_sum_sq, hpair]
  ring

/-- The between-chain variance `betweenVar p` is non-negative for every tuple $p$. -/
theorem betweenVar_nonneg (p : Fin m → ℝ) : 0 ≤ betweenVar p := by
  rw [betweenVar_eq_half_sum_sq]
  exact mul_nonneg (by positivity) (sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _)

/-- If every entry $p_j$ lies in $[0, 1]$, then `localRVal p ≥ 1`. -/
theorem localRVal_ge_one {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) :
    1 ≤ localRVal p := by
  rw [localRVal_def]
  have hle : 1 ≤ 1 + betweenVar p / withinVar p :=
    le_add_of_nonneg_right (div_nonneg (betweenVar_nonneg p) (withinVar_nonneg hp))
  exact Real.le_sqrt_of_sq_le (by simpa using hle)

/-- Squared local $R$-value when every entry $p_j$ lies in $[0, 1]$. -/
theorem localRVal_sq {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) :
    localRVal p ^ 2 = 1 + betweenVar p / withinVar p := by
  rw [localRVal_def, Real.sq_sqrt]
  exact add_nonneg zero_le_one (div_nonneg (betweenVar_nonneg p) (withinVar_nonneg hp))

/-- Closed-form pairwise-difference formula for `localRVal p`. -/
theorem localRVal_eq_pairwise_sum [NeZero m] (p : Fin m → ℝ) :
    localRVal p =
      √(1 + (∑ j : Fin m, ∑ k ∈ univ.filter (j < ·), (p j - p k) ^ 2) /
          ((m : ℝ) * ∑ j : Fin m, p j * (1 - p j))) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [localRVal_def, betweenVar_eq_pairwise_sum, withinVar_def]
  congr 2
  by_cases hsum : ∑ j : Fin m, p j * (1 - p j) = 0
  · simp [hsum]
  · field_simp [hm, hsum]

/-- Sum identity `withinVar p + betweenVar p = p̄ (1 - p̄)` where `p̄` is the mean of `p`. -/
theorem withinVar_add_betweenVar [NeZero m] (p : Fin m → ℝ) :
    withinVar p + betweenVar p =
      ((1 / (m : ℝ)) * ∑ j : Fin m, p j) * ((1 / (m : ℝ)) * ∑ j : Fin m, (1 - p j)) := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [withinVar_def, betweenVar_def]
  have h1 : ∑ j : Fin m, (1 - p j) = (m : ℝ) - ∑ j : Fin m, p j := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have h2 : ∑ j : Fin m, p j * (1 - p j) = ∑ j : Fin m, p j - ∑ j : Fin m, p j ^ 2 := by
    have hcongr : ∀ j : Fin m, p j * (1 - p j) = p j - p j ^ 2 := fun j ↦ by ring
    simp_rw [hcongr, sum_sub_distrib]
  rw [h1, h2]
  field_simp [hm]
  ring

/-- Ratio formula `localRVal p ^ 2 = (withinVar p + betweenVar p) / withinVar p` when
`withinVar p ≠ 0` and all entries lie in $[0, 1]$. -/
theorem localRVal_sq_eq_ratio {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1)
    (hw : withinVar p ≠ 0) :
    localRVal p ^ 2 = (withinVar p + betweenVar p) / withinVar p := by
  rw [localRVal_sq hp, add_div, div_self hw]

/-- Mean-survival product ratio formula for `localRVal p ^ 2` when `withinVar p ≠ 0`. -/
theorem localRVal_sq_eq_mean_survival_ratio [NeZero m] {p : Fin m → ℝ}
    (hp : ∀ j, p j ∈ Set.Icc 0 1) (hw : withinVar p ≠ 0) :
    localRVal p ^ 2 =
      (((1 / (m : ℝ)) * ∑ j : Fin m, p j) * ((1 / (m : ℝ)) * ∑ j : Fin m, (1 - p j))) /
        ((1 / (m : ℝ)) * ∑ j : Fin m, p j * (1 - p j)) := by
  rw [localRVal_sq_eq_ratio hp hw, withinVar_add_betweenVar, withinVar_def]

@[simp]
theorem withinVar_one_sub (p : Fin m → ℝ) :
    withinVar (fun j ↦ 1 - p j) = withinVar p := by
  simp only [withinVar_def, sub_sub_cancel]
  exact congrArg _ (sum_congr rfl fun j _ ↦ by ring)

@[simp]
theorem betweenVar_one_sub (p : Fin m → ℝ) :
    betweenVar (fun j ↦ 1 - p j) = betweenVar p := by
  rw [betweenVar_eq_half_sum_sq, betweenVar_eq_half_sum_sq]
  exact congrArg _ (sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ by ring)

/-- Survival symmetry: replacing $p_j$ by $1 - p_j$ leaves `localRVal` unchanged. -/
@[simp]
theorem localRVal_one_sub (p : Fin m → ℝ) :
    localRVal (fun j ↦ 1 - p j) = localRVal p := by
  simp [localRVal_def]

/-- If all entries of $p$ are equal, then `localRVal p = 1`. -/
theorem localRVal_eq_one_of_const {p : Fin m → ℝ} (h : ∀ j k, p j = p k) :
    localRVal p = 1 := by
  have hb : betweenVar p = 0 := by
    rw [betweenVar_eq_half_sum_sq]
    have hzero : ∀ j k : Fin m, (p j - p k) ^ 2 = 0 := fun j k ↦ by simp [h j k]
    simp [hzero]
  simp [localRVal_def, hb]

/-- Characterization of zero between-chain variance for a non-empty tuple of values. -/
theorem betweenVar_eq_zero_iff [NeZero m] (p : Fin m → ℝ) :
    betweenVar p = 0 ↔ ∀ j k, p j = p k := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [betweenVar_eq_half_sum_sq, mul_eq_zero]
  have hc : (1 : ℝ) / (2 * (m : ℝ) ^ 2) ≠ 0 := by positivity
  simp only [hc, false_or, sum_eq_zero_iff_of_nonneg (fun j _ ↦ sum_nonneg fun k _ ↦ sq_nonneg _)]
  constructor
  · intro h j k
    have hj := h j (mem_univ j)
    rw [sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)] at hj
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hj k (mem_univ k)))
  · exact fun h j _ ↦ sum_eq_zero fun k _ ↦ by simp [h j k]

/-- Characterization of zero within-chain variance for entries in $[0, 1]$. -/
theorem withinVar_eq_zero_iff [NeZero m] {p : Fin m → ℝ} (hp : ∀ j, p j ∈ Set.Icc 0 1) :
    withinVar p = 0 ↔ ∀ j, p j = 0 ∨ p j = 1 := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  rw [withinVar_def, mul_eq_zero]
  have hc : (1 : ℝ) / (m : ℝ) ≠ 0 := one_div_ne_zero hm
  simp only [hc, false_or,
    sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2)),
    mem_univ, forall_true_left, mul_eq_zero, sub_eq_zero]
  exact forall_congr' fun _ ↦ or_congr Iff.rfl eq_comm

/-- Uniform bound on `localRVal p ^ 2 - 1` when all $p_j \in [0, \varepsilon]$ with
$0 \le \varepsilon < 1$ (valid even when `withinVar p = 0`). -/
theorem localRVal_sq_sub_one_le_of_le {p : Fin m → ℝ} {ε : ℝ}
    (hp : ∀ j, p j ∈ Set.Icc 0 ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    localRVal p ^ 2 - 1 ≤ ε / (1 - ε) := by
  have hp01 : ∀ j, p j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hp j).1, (hp j).2.trans hε1.le⟩
  rw [localRVal_sq hp01, add_sub_cancel_left]
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  rcases eq_or_ne m 0 with rfl | hm
  · simp only [withinVar_def, Nat.cast_zero, div_zero, zero_mul]
    exact div_nonneg hε0 h1ε.le
  · have : NeZero m := ⟨hm⟩
    by_cases hw : withinVar p = 0
    · rw [hw, div_zero]
      exact div_nonneg hε0 h1ε.le
    · have hw_pos : 0 < withinVar p := lt_of_le_of_ne (withinVar_nonneg hp01) (Ne.symm hw)
      rw [div_le_div_iff₀ hw_pos h1ε]
      have hb_le : betweenVar p ≤ (1 / (m : ℝ)) * ∑ j : Fin m, p j ^ 2 := by
        rw [betweenVar_def]
        linarith [sq_nonneg ((1 / (m : ℝ)) * ∑ j : Fin m, p j)]
      have hterm : ∀ j : Fin m, p j ^ 2 * (1 - ε) ≤ p j * (1 - p j) * ε := fun j ↦ by
        have hdiff : 0 ≤ p j * (ε - p j) := mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2)
        nlinarith
      calc
        betweenVar p * (1 - ε)
            ≤ ((1 / (m : ℝ)) * ∑ j : Fin m, p j ^ 2) * (1 - ε) :=
              mul_le_mul_of_nonneg_right hb_le h1ε.le
        _ = (1 / (m : ℝ)) * ∑ j : Fin m, p j ^ 2 * (1 - ε) := by rw [mul_assoc, ← sum_mul]
        _ ≤ (1 / (m : ℝ)) * ∑ j : Fin m, p j * (1 - p j) * ε :=
              mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hterm j) (by positivity)
        _ = ε * withinVar p := by
              rw [withinVar_def, ← sum_mul]
              ring

/-- Uniform bound on `localRVal p ^ 2 - 1` when all $p_j \in [1 - \varepsilon, 1]$ with
$0 \le \varepsilon < 1$. -/
theorem localRVal_sq_sub_one_le_of_one_sub_le {p : Fin m → ℝ} {ε : ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (1 - ε) 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    localRVal p ^ 2 - 1 ≤ ε / (1 - ε) := by
  rw [← localRVal_one_sub]
  exact localRVal_sq_sub_one_le_of_le
    (fun j ↦ ⟨sub_nonneg.mpr (hp j).2, by linarith [(hp j).1]⟩) hε0 hε1

end Algebraic

/-! ### 2. Probabilistic Law-of-Total-Variance Model and Closed-Form Population R(x) -/

section Indicators

variable {Ω : Type*}

/-- Univariate indicator random variable $\mathbb{I}\{\theta(\omega) \le x\}$. -/
def indLe (θ : Ω → ℝ) (x : ℝ) (ω : Ω) : ℝ :=
  if θ ω ≤ x then 1 else 0

/-- Multivariate indicator random variable
$\mathbb{I}\{\theta_1(\omega) \le x_1, \dots, \theta_d(\omega) \le x_d\}$. -/
def indLeVec {d : ℕ} (θ : Ω → Fin d → ℝ) (x : Fin d → ℝ) (ω : Ω) : ℝ :=
  if ∀ i, θ ω i ≤ x i then 1 else 0

/-- Explicit formula for `indLe`. -/
theorem indLe_def (θ : Ω → ℝ) (x : ℝ) (ω : Ω) :
    indLe θ x ω = if θ ω ≤ x then 1 else 0 :=
  (rfl)

/-- Explicit formula for `indLeVec`. -/
theorem indLeVec_def {d : ℕ} (θ : Ω → Fin d → ℝ) (x : Fin d → ℝ) (ω : Ω) :
    indLeVec θ x ω = if ∀ i, θ ω i ≤ x i then 1 else 0 :=
  (rfl)

@[simp, grind =]
theorem indLe_sq (θ : Ω → ℝ) (x : ℝ) (ω : Ω) :
    (indLe θ x ω) ^ 2 = indLe θ x ω := by
  by_cases h : θ ω ≤ x <;> simp [indLe_def, h]

@[simp, grind =]
theorem indLeVec_sq {d : ℕ} (θ : Ω → Fin d → ℝ) (x : Fin d → ℝ) (ω : Ω) :
    (indLeVec θ x ω) ^ 2 = indLeVec θ x ω := by
  by_cases h : ∀ i, θ ω i ≤ x i <;> simp [indLeVec_def, h]

private lemma indLe_eq_indicator (θ : Ω → ℝ) (x : ℝ) :
    indLe θ x = {ω | θ ω ≤ x}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases h : θ ω ≤ x <;> simp [indLe_def, h]

private lemma indLeVec_eq_indicator {d : ℕ} (θ : Ω → Fin d → ℝ) (x : Fin d → ℝ) :
    indLeVec θ x = {ω | ∀ i, θ ω i ≤ x i}.indicator (fun _ ↦ (1 : ℝ)) := by
  ext ω
  by_cases h : ∀ i, θ ω i ≤ x i <;> simp [indLeVec_def, h]

end Indicators

section PopulationModel

variable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}

/-- Conditional expectation $\mathbb{E}[Y \mid Z = j]$ of $Y$ given chain index $Z = j$. -/
def condMean (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) (j : Fin m) : ℝ :=
  ∫ ω, Y ω ∂(P[|{ω | Z ω = j}])

/-- Conditional variance $\mathrm{Var}[Y \mid Z = j]$ of $Y$ given chain index $Z = j$. -/
def condVar (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) (j : Fin m) : ℝ :=
  variance Y (P[|{ω | Z ω = j}])

/-- Population within-chain variance $W = \mathbb{E}[\mathrm{Var}[Y \mid Z]]$. -/
def popWithinVar (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) : ℝ :=
  ∑ j : Fin m, P.real {ω | Z ω = j} * condVar P Z Y j

/-- Population between-chain variance $B = \mathrm{Var}[\mathbb{E}[Y \mid Z]]$. -/
def popBetweenVar (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) : ℝ :=
  ∑ j : Fin m, P.real {ω | Z ω = j} *
    (condMean P Z Y j - ∑ k : Fin m, P.real {ω | Z ω = k} * condMean P Z Y k) ^ 2

/-- Population Gelman--Rubin ratio $R = \sqrt{1 + B/W}$ for a random variable $Y$ across chains
indexed by $Z$. -/
def popR (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) : ℝ :=
  √(1 + popBetweenVar P Z Y / popWithinVar P Z Y)

/-- Explicit formula for `condMean`. -/
theorem condMean_def (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) (j : Fin m) :
    condMean P Z Y j = ∫ ω, Y ω ∂(P[|{ω | Z ω = j}]) :=
  (rfl)

/-- Explicit formula for `condVar`. -/
theorem condVar_def (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) (j : Fin m) :
    condVar P Z Y j = variance Y (P[|{ω | Z ω = j}]) :=
  (rfl)

/-- Explicit formula for `popWithinVar`. -/
theorem popWithinVar_def (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) :
    popWithinVar P Z Y = ∑ j : Fin m, P.real {ω | Z ω = j} * condVar P Z Y j :=
  (rfl)

/-- Explicit formula for `popBetweenVar`. -/
theorem popBetweenVar_def (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) :
    popBetweenVar P Z Y =
      ∑ j : Fin m, P.real {ω | Z ω = j} *
        (condMean P Z Y j - ∑ k : Fin m, P.real {ω | Z ω = k} * condMean P Z Y k) ^ 2 :=
  (rfl)

/-- Explicit formula for `popR`. -/
theorem popR_def (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) :
    popR P Z Y = √(1 + popBetweenVar P Z Y / popWithinVar P Z Y) :=
  (rfl)

/-- Non-negativity of `popWithinVar`. -/
theorem popWithinVar_nonneg (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) :
    0 ≤ popWithinVar P Z Y := by
  rw [popWithinVar_def]
  exact sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (variance_nonneg _ _)

/-- Non-negativity of `popBetweenVar`. -/
theorem popBetweenVar_nonneg (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ) :
    0 ≤ popBetweenVar P Z Y := by
  rw [popBetweenVar_def]
  exact sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)

/-- When `popWithinVar P Z Y ≠ 0`, `popR P Z Y` equals $\sqrt{(W + B)/W}$. -/
theorem popR_eq_sqrt_add_div (P : Measure Ω) (Z : Ω → Fin m) (Y : Ω → ℝ)
    (hw : popWithinVar P Z Y ≠ 0) :
    popR P Z Y = √((popWithinVar P Z Y + popBetweenVar P Z Y) / popWithinVar P Z Y) := by
  rw [popR_def, add_div, div_self hw]

private lemma integral_eq_sum_cond_fiber (P : Measure Ω) [IsFiniteMeasure P]
    {Z : Ω → Fin m} (hZ : Measurable Z) {f : Ω → ℝ} (hf : Integrable f P) :
    ∫ ω, f ω ∂P = ∑ j : Fin m, P.real {ω | Z ω = j} * ∫ ω, f ω ∂(P[|{ω | Z ω = j}]) := by
  have huniv : (⋃ j : Fin m, {ω : Ω | Z ω = j}) = Set.univ := by ext ω; simp
  have hmeas : ∀ j : Fin m, MeasurableSet {ω : Ω | Z ω = j} :=
    fun j ↦ hZ (measurableSet_singleton j)
  have hdisj : Pairwise (Disjoint on fun j : Fin m ↦ {ω : Ω | Z ω = j}) :=
    fun _ _ hjk ↦ Set.disjoint_left.mpr fun _ hj hk ↦ hjk (hj.symm.trans hk)
  rw [← setIntegral_univ, ← huniv,
    integral_iUnion_fintype hmeas hdisj (fun _ ↦ hf.integrableOn)]
  refine sum_congr rfl fun j _ ↦ ?_
  by_cases hj : P {ω | Z ω = j} = 0
  · simp [measureReal_def, hj, Measure.restrict_eq_zero.mpr hj]
  · have htop : P {ω | Z ω = j} ≠ ∞ := measure_ne_top P _
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ← mul_assoc]
    have hmul : P.real {ω | Z ω = j} * ((P {ω | Z ω = j})⁻¹).toReal = 1 := by
      rw [measureReal_def, ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hj htop, ENNReal.toReal_one]
    rw [hmul, one_mul]

/-- Discrete-conditioning law of total variance: for any square-integrable real random variable
$Y$ and finite-valued measurable chain index $Z$ with positive-probability fibers,
$\mathrm{Var}[Y] = \mathbb{E}[\mathrm{Var}[Y \mid Z]] + \mathrm{Var}[\mathbb{E}[Y \mid Z]]$. -/
theorem law_of_total_variance (P : Measure Ω) [IsProbabilityMeasure P]
    {Z : Ω → Fin m} {Y : Ω → ℝ} (hY : MemLp Y 2 P) (hZ : Measurable Z)
    (hP : ∀ j, P {ω | Z ω = j} ≠ 0) :
    variance Y P = popWithinVar P Z Y + popBetweenVar P Z Y := by
  have hprob_cond : ∀ j, IsProbabilityMeasure (P[|{ω | Z ω = j}]) :=
    fun j ↦ cond_isProbabilityMeasure (hP j)
  have hY_cond : ∀ j, MemLp Y 2 (P[|{ω | Z ω = j}]) := fun j ↦ by
    rw [ProbabilityTheory.cond]
    exact (hY.restrict _).smul_measure (ENNReal.inv_ne_top.mpr (hP j))
  have hmean : ∫ ω, Y ω ∂P = ∑ k : Fin m, P.real {ω | Z ω = k} * condMean P Z Y k :=
    integral_eq_sum_cond_fiber P hZ (hY.integrable one_le_two)
  have hsq :
      ∫ ω, Y ω ^ 2 ∂P = ∑ j : Fin m, P.real {ω | Z ω = j} * ∫ ω, Y ω ^ 2 ∂(P[|{ω | Z ω = j}]) :=
    integral_eq_sum_cond_fiber P hZ hY.integrable_sq
  have hsum_prob : ∑ j : Fin m, P.real {ω | Z ω = j} = 1 := by
    have huniv : (⋃ j ∈ (univ : Finset (Fin m)), {ω : Ω | Z ω = j}) = Set.univ := by ext ω; simp
    have hdisj : Set.PairwiseDisjoint (↑(univ : Finset (Fin m))) (fun j : Fin m ↦ {ω | Z ω = j}) :=
      fun _ _ _ _ hjk ↦ Set.disjoint_left.mpr fun _ hj hk ↦ hjk (hj.symm.trans hk)
    have hmeas : ∀ j ∈ (univ : Finset (Fin m)), MeasurableSet {ω : Ω | Z ω = j} :=
      fun j _ ↦ hZ (measurableSet_singleton j)
    rw [← measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top P _), huniv,
      probReal_univ]
  rw [variance_eq_sub hY]
  change ∫ ω, Y ω ^ 2 ∂P - (∫ ω, Y ω ∂P) ^ 2 = popWithinVar P Z Y + popBetweenVar P Z Y
  rw [hsq, hmean, popWithinVar_def, popBetweenVar_def]
  have hcond_var :
      ∀ j : Fin m,
        condVar P Z Y j = ∫ ω, Y ω ^ 2 ∂(P[|{ω | Z ω = j}]) - (condMean P Z Y j) ^ 2 := fun j ↦ by
    have : IsProbabilityMeasure (P[|{ω | Z ω = j}]) := hprob_cond j
    rw [condVar_def, variance_eq_sub (hY_cond j)]
    rfl
  simp_rw [hcond_var]
  set μ := ∑ k : Fin m, P.real {ω | Z ω = k} * condMean P Z Y k
  have hmean_μ : ∑ j : Fin m, P.real {ω | Z ω = j} * condMean P Z Y j = μ := rfl
  have hexp :
      ∑ j : Fin m, P.real {ω | Z ω = j} * (condMean P Z Y j - μ) ^ 2 =
        ∑ j : Fin m, P.real {ω | Z ω = j} * (condMean P Z Y j) ^ 2 - μ ^ 2 := by
    calc
      ∑ j : Fin m, P.real {ω | Z ω = j} * (condMean P Z Y j - μ) ^ 2
          = ∑ j : Fin m,
              (P.real {ω | Z ω = j} * (condMean P Z Y j) ^ 2 -
                2 * μ * (P.real {ω | Z ω = j} * condMean P Z Y j) +
                μ ^ 2 * P.real {ω | Z ω = j}) :=
            sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ j : Fin m, P.real {ω | Z ω = j} * (condMean P Z Y j) ^ 2 -
            2 * μ * (∑ j : Fin m, P.real {ω | Z ω = j} * condMean P Z Y j) +
            μ ^ 2 * ∑ j : Fin m, P.real {ω | Z ω = j} := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum]
      _ = ∑ j : Fin m, P.real {ω | Z ω = j} * (condMean P Z Y j) ^ 2 - μ ^ 2 := by
            rw [hmean_μ, hsum_prob]
            ring
  have hsplit_w :
      ∑ j : Fin m, P.real {ω | Z ω = j} *
          (∫ ω, Y ω ^ 2 ∂(P[|{ω | Z ω = j}]) - (condMean P Z Y j) ^ 2) =
        (∑ j : Fin m, P.real {ω | Z ω = j} * ∫ ω, Y ω ^ 2 ∂(P[|{ω | Z ω = j}])) -
          ∑ j : Fin m, P.real {ω | Z ω = j} * (condMean P Z Y j) ^ 2 := by
    simp_rw [mul_sub]
    exact sum_sub_distrib _ _
  rw [hexp, hsplit_w]
  ring

private lemma indicator_event_eq {s : Set Ω} (hs : MeasurableSet s)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) = μ.real s ∧
      variance (s.indicator (fun _ ↦ (1 : ℝ))) μ = μ.real s * (1 - μ.real s) := by
  have hmem : MemLp (s.indicator (fun _ ↦ (1 : ℝ))) 2 μ := by
    refine MemLp.of_bound (measurable_const.indicator hs).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hω : ω ∈ s <;> simp [hω]
  have hint : ∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real s := integral_indicator_one hs
  refine ⟨hint, ?_⟩
  rw [variance_eq_sub hmem]
  have hsq : (s.indicator (fun _ ↦ (1 : ℝ))) ^ 2 = s.indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  change (∫ ω, ((s.indicator (fun _ ↦ (1 : ℝ))) ^ 2) ω ∂μ) -
      (∫ ω, s.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ) ^ 2 = μ.real s * (1 - μ.real s)
  rw [hsq, hint]
  ring

private lemma cond_isProb_of_uniform [NeZero m] (P : Measure Ω) [IsFiniteMeasure P]
    {Z : Ω → Fin m} (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (j : Fin m) :
    IsProbabilityMeasure (P[|{ω | Z ω = j}]) := by
  refine cond_isProbabilityMeasure fun hj0 ↦ ?_
  have h1 : P.real {ω | Z ω = j} = 0 := by simp [measureReal_def, hj0]
  have hm_pos : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
  have h2 : 0 < (1 : ℝ) / (m : ℝ) := by positivity
  linarith [hPZ j]

private lemma popWithinVar_indicator_eq_withinVar [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ))
    {s : Set Ω} (hs : MeasurableSet s) {p : Fin m → ℝ}
    (hp : ∀ j, (P[|{ω | Z ω = j}]).real s = p j) :
    popWithinVar P Z (s.indicator (fun _ ↦ (1 : ℝ))) = withinVar p := by
  rw [popWithinVar_def, withinVar_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have : IsProbabilityMeasure (P[|{ω | Z ω = j}]) := cond_isProb_of_uniform P hPZ j
  rw [hPZ j, condVar_def, (indicator_event_eq hs (P[|{ω | Z ω = j}])).2, hp j]

private lemma popBetweenVar_indicator_eq_betweenVar [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ))
    {s : Set Ω} (hs : MeasurableSet s) {p : Fin m → ℝ}
    (hp : ∀ j, (P[|{ω | Z ω = j}]).real s = p j) :
    popBetweenVar P Z (s.indicator (fun _ ↦ (1 : ℝ))) = betweenVar p := by
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hcm : ∀ j, condMean P Z (s.indicator (fun _ ↦ (1 : ℝ))) j = p j := fun j ↦ by
    have : IsProbabilityMeasure (P[|{ω | Z ω = j}]) := cond_isProb_of_uniform P hPZ j
    rw [condMean_def, (indicator_event_eq hs (P[|{ω | Z ω = j}])).1, hp j]
  rw [popBetweenVar_def]
  simp_rw [hPZ, hcm, ← mul_sum]
  set μ := (1 / (m : ℝ)) * ∑ k : Fin m, p k
  have hμ : ∑ j : Fin m, p j = (m : ℝ) * μ := by dsimp [μ]; field_simp [hm]
  calc
    (1 / (m : ℝ)) * ∑ j : Fin m, (p j - μ) ^ 2
        = (1 / (m : ℝ)) * ∑ j : Fin m, (p j ^ 2 - 2 * μ * p j + μ ^ 2) :=
          congrArg _ (sum_congr rfl fun _ _ ↦ by ring)
    _ = (1 / (m : ℝ)) *
          (∑ j : Fin m, p j ^ 2 - 2 * μ * ∑ j : Fin m, p j + (m : ℝ) * μ ^ 2) := by
          rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
            Fintype.card_fin, nsmul_eq_mul]
    _ = betweenVar p := by
          rw [betweenVar_def, hμ]
          field_simp [hm]
          ring

/-- Population within-chain variance of the indicator $I_x = \mathbb{I}\{\theta \le x\}$ under
uniform chain weights $\mathbb{P}(Z = j) = 1/m$ equals `withinVar (fun j ↦ F j x)`. -/
theorem popWithinVar_indLe_eq_withinVar [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → ℝ → ℝ} (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | θ ω ≤ x} = F j x)
    (x : ℝ) :
    popWithinVar P Z (indLe θ x) = withinVar (fun j ↦ F j x) := by
  rw [indLe_eq_indicator]
  exact popWithinVar_indicator_eq_withinVar P hPZ (hθ measurableSet_Iic) (fun j ↦ hF j x)

/-- Population between-chain variance of the indicator $I_x = \mathbb{I}\{\theta \le x\}$ under
uniform chain weights $\mathbb{P}(Z = j) = 1/m$ equals `betweenVar (fun j ↦ F j x)`. -/
theorem popBetweenVar_indLe_eq_betweenVar [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → ℝ → ℝ} (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | θ ω ≤ x} = F j x)
    (x : ℝ) :
    popBetweenVar P Z (indLe θ x) = betweenVar (fun j ↦ F j x) := by
  rw [indLe_eq_indicator]
  exact popBetweenVar_indicator_eq_betweenVar P hPZ (hθ measurableSet_Iic) (fun j ↦ hF j x)

/-- Population local $R(x)$ of the indicator $I_x = \mathbb{I}\{\theta \le x\}$ under uniform
chain weights $\mathbb{P}(Z = j) = 1/m$ equals `localRVal (fun j ↦ F j x)`. -/
theorem popR_indLe_eq_localRVal [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → ℝ → ℝ} (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | θ ω ≤ x} = F j x)
    (x : ℝ) :
    popR P Z (indLe θ x) = localRVal (fun j ↦ F j x) := by
  rw [popR_def, localRVal_def, popWithinVar_indLe_eq_withinVar P hPZ hθ hF x,
    popBetweenVar_indLe_eq_betweenVar P hPZ hθ hF x]

/-- Closed-form pairwise-difference representation of the population local $R(x)$ in terms of the
conditional cumulative distribution functions $F_j(x) = \mathbb{P}(\theta \le x \mid Z = j)$. -/
theorem popR_indLe_eq_pairwise_sum [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → ℝ → ℝ} (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | θ ω ≤ x} = F j x)
    (x : ℝ) :
    popR P Z (indLe θ x) =
      √(1 + (∑ j : Fin m, ∑ k ∈ univ.filter (j < ·), (F j x - F k x) ^ 2) /
          ((m : ℝ) * ∑ j : Fin m, F j x * (1 - F j x))) := by
  rw [popR_indLe_eq_localRVal P hPZ hθ hF x, localRVal_eq_pairwise_sum]

/-- Specialization of the closed-form population local $R(x)$ directly to Mathlib's `cdf` of the
conditional law `(P[|{ω | Z ω = j}]).map θ`. -/
theorem popR_indLe_cdf_eq_pairwise_sum [NeZero m]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ) (x : ℝ) :
    popR P Z (indLe θ x) =
      √(1 + (∑ j : Fin m, ∑ k ∈ univ.filter (j < ·),
              (cdf ((P[|{ω | Z ω = j}]).map θ) x - cdf ((P[|{ω | Z ω = k}]).map θ) x) ^ 2) /
          ((m : ℝ) * ∑ j : Fin m,
              cdf ((P[|{ω | Z ω = j}]).map θ) x *
                (1 - cdf ((P[|{ω | Z ω = j}]).map θ) x))) := by
  refine popR_indLe_eq_pairwise_sum P hPZ hθ (fun j y ↦ ?_) x
  have : IsProbabilityMeasure (P[|{ω | Z ω = j}]) := cond_isProb_of_uniform P hPZ j
  have : IsProbabilityMeasure ((P[|{ω | Z ω = j}]).map θ) :=
    (Measure.isProbabilityMeasure_map_iff hθ.aemeasurable).mpr inferInstance
  rw [cdf_eq_real, map_measureReal_apply hθ measurableSet_Iic]
  rfl

private lemma measurableSet_forall_le {d : ℕ} {θ : Ω → Fin d → ℝ} (hθ : Measurable θ)
    (x : Fin d → ℝ) : MeasurableSet {ω : Ω | ∀ i, θ ω i ≤ x i} := by
  have heq : {ω : Ω | ∀ i, θ ω i ≤ x i} = ⋂ i : Fin d, {ω : Ω | θ ω i ≤ x i} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ ((measurable_pi_apply i).comp hθ) measurableSet_Iic

/-- Multivariate population within-chain variance of
$I_{\boldsymbol{x}} = \mathbb{I}\{\theta_1 \le x_1, \dots, \theta_d \le x_d\}$ under uniform
chain weights equals `withinVar (fun j ↦ F j x)`. -/
theorem popWithinVar_indLeVec_eq_withinVar [NeZero m] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → Fin d → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → (Fin d → ℝ) → ℝ}
    (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | ∀ i, θ ω i ≤ x i} = F j x)
    (x : Fin d → ℝ) :
    popWithinVar P Z (indLeVec θ x) = withinVar (fun j ↦ F j x) := by
  rw [indLeVec_eq_indicator]
  exact popWithinVar_indicator_eq_withinVar P hPZ (measurableSet_forall_le hθ x) (fun j ↦ hF j x)

/-- Multivariate population between-chain variance of
$I_{\boldsymbol{x}} = \mathbb{I}\{\theta_1 \le x_1, \dots, \theta_d \le x_d\}$ under uniform
chain weights equals `betweenVar (fun j ↦ F j x)`. -/
theorem popBetweenVar_indLeVec_eq_betweenVar [NeZero m] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → Fin d → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → (Fin d → ℝ) → ℝ}
    (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | ∀ i, θ ω i ≤ x i} = F j x)
    (x : Fin d → ℝ) :
    popBetweenVar P Z (indLeVec θ x) = betweenVar (fun j ↦ F j x) := by
  rw [indLeVec_eq_indicator]
  exact popBetweenVar_indicator_eq_betweenVar P hPZ (measurableSet_forall_le hθ x) (fun j ↦ hF j x)

/-- Multivariate population local $R(\boldsymbol{x})$ equals `localRVal (fun j ↦ F j x)`. -/
theorem popR_indLeVec_eq_localRVal [NeZero m] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → Fin d → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → (Fin d → ℝ) → ℝ}
    (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | ∀ i, θ ω i ≤ x i} = F j x)
    (x : Fin d → ℝ) :
    popR P Z (indLeVec θ x) = localRVal (fun j ↦ F j x) := by
  rw [popR_def, localRVal_def, popWithinVar_indLeVec_eq_withinVar P hPZ hθ hF x,
    popBetweenVar_indLeVec_eq_betweenVar P hPZ hθ hF x]

/-- Multivariate closed-form representation of the population local $R(\boldsymbol{x})$ on
$\mathbb{R}^d$ in terms of the joint cumulative distribution functions $F_j(\boldsymbol{x})$. -/
theorem popR_indLeVec_eq_pairwise_sum [NeZero m] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → Fin m} {θ : Ω → Fin d → ℝ}
    (hPZ : ∀ j, P.real {ω | Z ω = j} = 1 / (m : ℝ)) (hθ : Measurable θ)
    {F : Fin m → (Fin d → ℝ) → ℝ}
    (hF : ∀ j x, (P[|{ω | Z ω = j}]).real {ω | ∀ i, θ ω i ≤ x i} = F j x)
    (x : Fin d → ℝ) :
    popR P Z (indLeVec θ x) =
      √(1 + (∑ j : Fin m, ∑ k ∈ univ.filter (j < ·), (F j x - F k x) ^ 2) /
          ((m : ℝ) * ∑ j : Fin m, F j x * (1 - F j x))) := by
  rw [popR_indLeVec_eq_localRVal P hPZ hθ hF x, localRVal_eq_pairwise_sum]

end PopulationModel

/-! ### 3. Functional Local R(x), Supremum R_∞, and Population Properties -/

section FunctionalLocalR

variable {m : ℕ} {α : Type*}

/-- Pointwise local $R$-function $R(x) = \mathrm{localRVal}(F_1(x), \dots, F_m(x))$ associated
with an $m$-tuple of functions $F : \mathrm{Fin}\, m \to \alpha \to \mathbb{R}$. -/
def localR (F : Fin m → α → ℝ) (x : α) : ℝ :=
  localRVal (fun j ↦ F j x)

/-- Supremum diagnostic $R_\infty = \sup_x R(x)$ over the domain $\alpha$. -/
def localRInf (F : Fin m → α → ℝ) : ℝ :=
  sSup (Set.range (localR F))

/-- Explicit formula for `localR`. -/
theorem localR_def (F : Fin m → α → ℝ) (x : α) :
    localR F x = localRVal (fun j ↦ F j x) :=
  (rfl)

/-- Explicit formula for `localRInf`. -/
theorem localRInf_def (F : Fin m → α → ℝ) :
    localRInf F = sSup (Set.range (localR F)) :=
  (rfl)

@[simp]
theorem localR_one_sub (F : Fin m → α → ℝ) (x : α) :
    localR (fun j y ↦ 1 - F j y) x = localR F x :=
  localRVal_one_sub (fun j ↦ F j x)

/-- Lower bound $R(x) \ge 1$ whenever all $F_j(x)$ lie in $[0, 1]$. -/
theorem localR_ge_one {F : Fin m → α → ℝ} {x : α} (hF : ∀ j, F j x ∈ Set.Icc 0 1) :
    1 ≤ localR F x :=
  localRVal_ge_one hF

/-- Pointwise vanishing of `betweenVar (fun j ↦ F j x)` across all $x$ is equivalent to pairwise
equality $F_j = F_k$ of the functions. -/
theorem forall_betweenVar_eq_zero_iff [NeZero m] (F : Fin m → α → ℝ) :
    (∀ x, betweenVar (fun j ↦ F j x) = 0) ↔ ∀ j k, F j = F k := by
  simp_rw [betweenVar_eq_zero_iff]
  exact ⟨fun h j k ↦ funext fun x ↦ h x j k, fun h x j k ↦ congrFun (h j k) x⟩

private lemma false_of_cdf_lt_interior [NeZero m] {μ : Fin m → Measure ℝ}
    (h1 : ∀ z, localR (fun i ↦ cdf (μ i)) z = 1) {z : ℝ} {a b : Fin m}
    (hab : cdf (μ a) z < cdf (μ b) z) {c : Fin m}
    (hc0 : 0 < cdf (μ c) z) (hc1 : cdf (μ c) z < 1) : False := by
  have hw_pos : 0 < withinVar (fun i ↦ cdf (μ i) z) := by
    rw [withinVar_def]
    have hm_pos : 0 < (1 : ℝ) / (m : ℝ) := by
      have : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m))
      positivity
    refine mul_pos hm_pos (sum_pos' (fun i _ ↦ mul_nonneg (cdf_nonneg _ _)
      (sub_nonneg.mpr (cdf_le_one _ _))) ⟨c, mem_univ c, ?_⟩)
    exact mul_pos hc0 (sub_pos.mpr hc1)
  have hb_pos : 0 < betweenVar (fun i ↦ cdf (μ i) z) := by
    by_contra hb_le
    have hb0 : betweenVar (fun i ↦ cdf (μ i) z) = 0 :=
      le_antisymm (not_lt.mp hb_le) (betweenVar_nonneg _)
    exact hab.ne ((betweenVar_eq_zero_iff _).mp hb0 a b)
  have hsq : localR (fun i ↦ cdf (μ i)) z ^ 2 = 1 := by rw [h1 z, one_pow]
  rw [localR_def, localRVal_sq (fun i ↦ ⟨cdf_nonneg _ _, cdf_le_one _ _⟩)] at hsq
  linarith [div_pos hb_pos hw_pos]

/-- For Borel measures $\mu_1, \dots, \mu_m$ on $\mathbb{R}$ with continuous cumulative
distribution functions, $R(x) = 1$ for all $x \in \mathbb{R}$ if and only if all cumulative
distribution functions coincide. -/
theorem localR_eq_one_iff_of_continuous [NeZero m] {μ : Fin m → Measure ℝ}
    (hcont : ∀ j, Continuous (cdf (μ j))) :
    (∀ x, localR (fun j ↦ cdf (μ j)) x = 1) ↔ ∀ j k, cdf (μ j) = cdf (μ k) := by
  constructor
  · intro h j k
    ext x
    by_contra hne
    suffices ∀ a b : Fin m, cdf (μ a) x < cdf (μ b) x → False by
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact this j k hab
      · exact this k j hba
    intro a b hab
    by_cases hb_lt1 : cdf (μ b) x < 1
    · exact false_of_cdf_lt_interior h hab
        (lt_of_le_of_lt (cdf_nonneg (μ a) x) hab) hb_lt1
    · have hb_eq1 : cdf (μ b) x = 1 := le_antisymm (cdf_le_one (μ b) x) (not_lt.mp hb_lt1)
      let target := (1 + cdf (μ a) x) / 2
      have ht_gt_a : cdf (μ a) x < target := by dsimp [target]; linarith
      have ht_lt1 : target < 1 := by dsimp [target]; linarith
      have ht_pos : 0 < target := lt_of_le_of_lt (cdf_nonneg (μ a) x) ht_gt_a
      have hev : ∀ᶠ y in atBot, cdf (μ b) y < target :=
        (tendsto_cdf_atBot (μ b)).eventually (gt_mem_nhds ht_pos)
      rcases mem_atBot_sets.mp hev with ⟨x₀, hx₀⟩
      have hivt : Set.Icc (cdf (μ b) (min x₀ x)) (cdf (μ b) x) ⊆
          cdf (μ b) '' Set.Icc (min x₀ x) x :=
        intermediate_value_Icc (min_le_right x₀ x) (hcont b).continuousOn
      have hmem : target ∈ Set.Icc (cdf (μ b) (min x₀ x)) (cdf (μ b) x) := by
        rw [hb_eq1]
        exact ⟨(hx₀ _ (min_le_left x₀ x)).le, ht_lt1.le⟩
      rcases hivt hmem with ⟨z, hz_Icc, hbz⟩
      have haz : cdf (μ a) z ≤ cdf (μ a) x := monotone_cdf (μ a) hz_Icc.2
      exact false_of_cdf_lt_interior (z := z) (a := a) (b := b) (c := b) h
        (by linarith) (by linarith) (by linarith)
  · intro h x
    exact localRVal_eq_one_of_const fun j k ↦ by dsimp; rw [h j k]

private lemma exists_eps_for_dist_one {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ε / (1 - ε) < δ := by
  let ε := min (1 / 2) (δ / (2 + 2 * δ))
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hδ (by linarith))
  have hε_lt1 : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨ε, hε_pos, hε_lt1, ?_⟩
  have hle : ε ≤ δ / (2 + 2 * δ) := min_le_right _ _
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε_lt1
  have hden : 0 < 2 + 2 * δ := by linarith
  rw [div_lt_iff₀ h1ε]
  have hmul : ε * (2 + 2 * δ) ≤ δ := (le_div_iff₀ hden).mp hle
  nlinarith

private lemma dist_localRVal_one_lt_of_le {p : Fin m → ℝ} {ε δ : ℝ}
    (hp : ∀ j, p j ∈ Set.Icc 0 ε) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεδ : ε / (1 - ε) < δ) :
    dist (localRVal p) 1 < δ := by
  have hp01 : ∀ j, p j ∈ Set.Icc 0 1 := fun j ↦ ⟨(hp j).1, (hp j).2.trans hε1.le⟩
  have hge1 : 1 ≤ localRVal p := localRVal_ge_one hp01
  have hsq : localRVal p ^ 2 - 1 ≤ ε / (1 - ε) := localRVal_sq_sub_one_le_of_le hp hε0 hε1
  have hdiff : localRVal p - 1 ≤ localRVal p ^ 2 - 1 := by nlinarith
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge1)]
  linarith

private lemma dist_localRVal_one_lt_of_one_sub_le {p : Fin m → ℝ} {ε δ : ℝ}
    (hp : ∀ j, p j ∈ Set.Icc (1 - ε) 1) (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hεδ : ε / (1 - ε) < δ) :
    dist (localRVal p) 1 < δ := by
  rw [← localRVal_one_sub]
  exact dist_localRVal_one_lt_of_le
    (fun j ↦ ⟨sub_nonneg.mpr (hp j).2, by linarith [(hp j).1]⟩) hε0 hε1 hεδ

/-- Lower-tail convergence: $R(x) \to 1$ as $x \to -\infty$ for any $m$-tuple of cumulative
distribution functions. -/
theorem tendsto_localR_atBot (μ : Fin m → Measure ℝ) :
    Tendsto (localR (fun j ↦ cdf (μ j))) atBot (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rcases exists_eps_for_dist_one hδ with ⟨ε, hε_pos, hε_lt1, hεδ⟩
  have hev : ∀ᶠ x in atBot, ∀ j : Fin m, cdf (μ j) x ≤ ε :=
    eventually_all.mpr fun j ↦ (tendsto_cdf_atBot (μ j)).eventually (ge_mem_nhds hε_pos)
  filter_upwards [hev] with x hx
  exact dist_localRVal_one_lt_of_le (fun j ↦ ⟨cdf_nonneg _ _, hx j⟩) hε_pos.le hε_lt1 hεδ

/-- Upper-tail convergence: $R(x) \to 1$ as $x \to +\infty$ for any $m$-tuple of cumulative
distribution functions. -/
theorem tendsto_localR_atTop (μ : Fin m → Measure ℝ) :
    Tendsto (localR (fun j ↦ cdf (μ j))) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rcases exists_eps_for_dist_one hδ with ⟨ε, hε_pos, hε_lt1, hεδ⟩
  have hev : ∀ᶠ x in atTop, ∀ j : Fin m, 1 - ε ≤ cdf (μ j) x :=
    eventually_all.mpr fun j ↦ (tendsto_cdf_atTop (μ j)).eventually (le_mem_nhds (by linarith))
  filter_upwards [hev] with x hx
  exact dist_localRVal_one_lt_of_one_sub_le
    (fun j ↦ ⟨hx j, cdf_le_one _ _⟩) hε_pos.le hε_lt1 hεδ

/-- Continuity of the population local $R(x)$ when all cumulative distribution functions
`cdf (μ j)` are continuous and share an overlapping interior support point $x_0$ where
$0 < F_j(x_0) < 1$ for every $j$. -/
theorem continuous_localR_of_overlapping [NeZero m] {μ : Fin m → Measure ℝ}
    (hcont : ∀ j, Continuous (cdf (μ j)))
    (hoverlap : ∃ x₀, ∀ j, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1) :
    Continuous (localR (fun j ↦ cdf (μ j))) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases hoverlap with ⟨x₀, hx₀⟩
  have hp01 : ∀ y j, cdf (μ j) y ∈ Set.Icc 0 1 :=
    fun y j ↦ ⟨cdf_nonneg (μ j) y, cdf_le_one (μ j) y⟩
  by_cases hw : withinVar (fun j ↦ cdf (μ j) x) = 0
  · have hall := (withinVar_eq_zero_iff (hp01 x)).mp hw
    have hall_same : (∀ j, cdf (μ j) x = 0) ∨ (∀ j, cdf (μ j) x = 1) := by
      rcases le_or_gt x x₀ with hxx₀ | hx₀x
      · left
        intro j
        rcases hall j with hj0 | hj1
        · exact hj0
        · linarith [monotone_cdf (μ j) hxx₀, (hx₀ j).2]
      · right
        intro j
        rcases hall j with hj0 | hj1
        · linarith [monotone_cdf (μ j) hx₀x.le, (hx₀ j).1]
        · exact hj1
    have hrx : localR (fun j ↦ cdf (μ j)) x = 1 := by
      rcases hall_same with h0 | h1
      · exact localRVal_eq_one_of_const fun j k ↦ (h0 j).trans (h0 k).symm
      · exact localRVal_eq_one_of_const fun j k ↦ (h1 j).trans (h1 k).symm
    rw [ContinuousAt, hrx, Metric.tendsto_nhds]
    intro δ hδ
    rcases exists_eps_for_dist_one hδ with ⟨ε, hε_pos, hε_lt1, hεδ⟩
    rcases hall_same with h0 | h1
    · have hev : ∀ᶠ y in 𝓝 x, ∀ j : Fin m, cdf (μ j) y ≤ ε := by
        refine eventually_all.mpr fun j ↦ ?_
        have hc : Tendsto (cdf (μ j)) (𝓝 x) (𝓝 0) := h0 j ▸ (hcont j).continuousAt
        exact hc.eventually (ge_mem_nhds hε_pos)
      filter_upwards [hev] with y hy
      exact dist_localRVal_one_lt_of_le (fun j ↦ ⟨cdf_nonneg _ _, hy j⟩) hε_pos.le hε_lt1 hεδ
    · have hev : ∀ᶠ y in 𝓝 x, ∀ j : Fin m, 1 - ε ≤ cdf (μ j) y := by
        refine eventually_all.mpr fun j ↦ ?_
        have hc : Tendsto (cdf (μ j)) (𝓝 x) (𝓝 1) := h1 j ▸ (hcont j).continuousAt
        exact hc.eventually (le_mem_nhds (by linarith))
      filter_upwards [hev] with y hy
      exact dist_localRVal_one_lt_of_one_sub_le
        (fun j ↦ ⟨hy j, cdf_le_one _ _⟩) hε_pos.le hε_lt1 hεδ
  · have hcont_w : Continuous (fun y ↦ withinVar (fun j ↦ cdf (μ j) y)) := by
      simp only [withinVar_def]
      fun_prop
    have hcont_b : Continuous (fun y ↦ betweenVar (fun j ↦ cdf (μ j) y)) := by
      simp only [betweenVar_def]
      fun_prop
    refine Real.continuous_sqrt.continuousAt.comp ?_
    exact continuousAt_const.add (hcont_b.continuousAt.div hcont_w.continuousAt hw)

/-- Finiteness (boundedness above) of $R_\infty = \sup_{x \in \mathbb{R}} R(x)$ when all
cumulative distribution functions `cdf (μ j)` are continuous with overlapping supports. -/
theorem bddAbove_range_localR_of_overlapping [NeZero m] {μ : Fin m → Measure ℝ}
    (hcont : ∀ j, Continuous (cdf (μ j)))
    (hoverlap : ∃ x₀, ∀ j, 0 < cdf (μ j) x₀ ∧ cdf (μ j) x₀ < 1) :
    BddAbove (Set.range (localR (fun j ↦ cdf (μ j)))) := by
  have hc : Continuous (localR (fun j ↦ cdf (μ j))) :=
    continuous_localR_of_overlapping hcont hoverlap
  have hbot : ∀ᶠ x in atBot, localR (fun j ↦ cdf (μ j)) x < 2 :=
    (tendsto_localR_atBot μ).eventually (gt_mem_nhds (by norm_num))
  have htop : ∀ᶠ x in atTop, localR (fun j ↦ cdf (μ j)) x < 2 :=
    (tendsto_localR_atTop μ).eventually (gt_mem_nhds (by norm_num))
  rcases mem_atBot_sets.mp hbot with ⟨a, ha⟩
  rcases mem_atTop_sets.mp htop with ⟨b, hb⟩
  have hcomp : IsCompact (localR (fun j ↦ cdf (μ j)) '' Set.Icc (min a b) (max a b)) :=
    isCompact_Icc.image hc
  rcases hcomp.bddAbove with ⟨M, hM⟩
  refine ⟨max M 2, ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hxa : x ≤ min a b
  · exact (ha x (hxa.trans (min_le_left a b))).le.trans (le_max_right M 2)
  · by_cases hxb : max a b ≤ x
    · exact (hb x ((le_max_right a b).trans hxb)).le.trans (le_max_right M 2)
    · push Not at hxa hxb
      exact (hM ⟨x, ⟨hxa.le, hxb.le⟩, rfl⟩).trans (le_max_left M 2)

end FunctionalLocalR

/-! ### 4. Single-Deviant Chain Family and Support Endpoint Bounds -/

section SingleDeviant

variable {α : Type*}

/-- Tuple of $m$ functions in which the first $m - 1$ chains follow $G$ and the $m$-th chain
(index `j.val + 1 = m`) follows $G_m$. -/
def singleDeviant (m : ℕ) (G Gm : α → ℝ) : Fin m → α → ℝ :=
  fun j ↦ if j.val + 1 = m then Gm else G

/-- Explicit formula for `singleDeviant`. -/
theorem singleDeviant_def (m : ℕ) (G Gm : α → ℝ) (j : Fin m) :
    singleDeviant m G Gm j = if j.val + 1 = m then Gm else G :=
  (rfl)

@[simp, grind =]
theorem singleDeviant_apply (m : ℕ) (G Gm : α → ℝ) (j : Fin m) (x : α) :
    singleDeviant m G Gm j x = if j.val + 1 = m then Gm x else G x := by
  by_cases hj : j.val + 1 = m <;> simp [singleDeviant_def, hj]

/-- Closed-form expression for `localR (singleDeviant m G Gm) x` when $m \ge 2$ and the first
$m - 1$ chains share $G$ while the $m$-th chain follows $G_m$. -/
theorem localR_singleDeviant {m : ℕ} (hm : 2 ≤ m) (G Gm : α → ℝ) (x : α) :
    localR (singleDeviant m G Gm) x =
      √(1 + ((m - 1 : ℝ) * (G x - Gm x) ^ 2) /
          ((m : ℝ) * ((m - 1 : ℝ) * G x * (1 - G x) + Gm x * (1 - Gm x)))) := by
  have : NeZero m := ⟨by omega⟩
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast_iff : ∀ j : Fin m, j.val + 1 = m ↔ j = last := fun j ↦
    ⟨fun hj ↦ Fin.ext (by dsimp [last]; omega), fun hj ↦ by subst hj; dsimp [last]; omega⟩
  have hcard_erase : ((univ.erase last : Finset (Fin m)).card : ℝ) = (m - 1 : ℝ) := by
    rw [card_erase_of_mem (mem_univ last), card_univ, Fintype.card_fin, Nat.cast_sub (by omega),
      Nat.cast_one]
  have hdenom :
      ∑ j : Fin m, singleDeviant m G Gm j x * (1 - singleDeviant m G Gm j x) =
        (m - 1 : ℝ) * G x * (1 - G x) + Gm x * (1 - Gm x) := by
    rw [← add_sum_erase univ _ (mem_univ last)]
    have hlast_val : singleDeviant m G Gm last x = Gm x := by
      simp [singleDeviant_apply, (hlast_iff last).mpr rfl]
    have herase :
        ∑ j ∈ univ.erase last, singleDeviant m G Gm j x * (1 - singleDeviant m G Gm j x) =
          ∑ _j ∈ univ.erase last, G x * (1 - G x) := by
      refine sum_congr rfl fun j hj ↦ ?_
      simp [singleDeviant_apply, mt (hlast_iff j).mp (ne_of_mem_erase hj)]
    rw [hlast_val, herase, sum_const, nsmul_eq_mul, hcard_erase]
    ring
  have hnum :
      ∑ j : Fin m, ∑ k ∈ univ.filter (j < ·),
          (singleDeviant m G Gm j x - singleDeviant m G Gm k x) ^ 2 =
        (m - 1 : ℝ) * (G x - Gm x) ^ 2 := by
    rw [← add_sum_erase univ _ (mem_univ last)]
    have hlast_empty : univ.filter (last < ·) = ∅ := by
      ext k
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_lt, Fin.le_def, last]
      omega
    rw [hlast_empty, sum_empty, zero_add]
    have hinner :
        ∀ j ∈ univ.erase last,
          ∑ k ∈ univ.filter (j < ·),
              (singleDeviant m G Gm j x - singleDeviant m G Gm k x) ^ 2 =
            (G x - Gm x) ^ 2 := by
      intro j hj
      have hj_ne : j ≠ last := ne_of_mem_erase hj
      have hj_val_ne : j.val ≠ m - 1 := fun hv ↦ hj_ne (Fin.ext hv)
      have hj_lt_last : j < last := Fin.lt_def.mpr (by change j.val < m - 1; have := j.isLt; omega)
      have hmem_last : last ∈ univ.filter (j < ·) := by simp [hj_lt_last]
      rw [← add_sum_erase _ _ hmem_last]
      have hj_val : singleDeviant m G Gm j x = G x := by
        simp [singleDeviant_apply, mt (hlast_iff j).mp hj_ne]
      have hlast_val : singleDeviant m G Gm last x = Gm x := by
        simp [singleDeviant_apply, (hlast_iff last).mpr rfl]
      have hrest :
          ∑ k ∈ (univ.filter (j < ·)).erase last,
              (singleDeviant m G Gm j x - singleDeviant m G Gm k x) ^ 2 = 0 := by
        refine sum_eq_zero fun k hk ↦ ?_
        have hk_val : singleDeviant m G Gm k x = G x := by
          simp [singleDeviant_apply, mt (hlast_iff k).mp (ne_of_mem_erase hk)]
        rw [hj_val, hk_val]
        ring
      rw [hrest, add_zero, hj_val, hlast_val]
    rw [sum_congr rfl hinner, sum_const, nsmul_eq_mul, hcard_erase]
  rw [localR_def, localRVal_eq_pairwise_sum, hnum, hdenom]

/-- Evenness of `localR (singleDeviant m G Gm)` when $G(-x) = 1 - G(x)$ and
$G_m(-x) = 1 - G_m(x)$. -/
theorem localR_singleDeviant_neg {α : Type*} [Neg α] (m : ℕ) {G Gm : α → ℝ}
    (hG : ∀ x, G (-x) = 1 - G x) (hGm : ∀ x, Gm (-x) = 1 - Gm x) (x : α) :
    localR (singleDeviant m G Gm) (-x) = localR (singleDeviant m G Gm) x := by
  have heq :
      (fun j : Fin m ↦ singleDeviant m G Gm j (-x)) =
        fun j : Fin m ↦ 1 - singleDeviant m G Gm j x := by
    ext j
    by_cases hj : j.val + 1 = m <;> simp [singleDeviant_apply, hj, hG x, hGm x]
  rw [localR_def, heq, localRVal_one_sub, ← localR_def]

/-- Value of `localR (singleDeviant m G Gm) am` at the starting point $a_m$ of $G_m$ when
$G_m(a_m) = 0$ and $0 \le G(a_m) < 1$. -/
theorem localR_singleDeviant_eq_at_start {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {am : ℝ}
    (hG0 : 0 ≤ G am) (hG1 : G am < 1) (hGm : Gm am = 0) :
    localR (singleDeviant m G Gm) am = √(1 + G am / ((m : ℝ) * (1 - G am))) := by
  rw [localR_singleDeviant hm, hGm]
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m - 1 : ℝ) := by linarith
  have h1G_pos : 0 < 1 - G am := sub_pos.mpr hG1
  congr 2
  rcases eq_or_lt_of_le hG0 with h0 | hpos
  · rw [← h0]; simp
  · have hm_ne : (m : ℝ) ≠ 0 := by linarith
    field_simp [hm1_pos.ne', hpos.ne', h1G_pos.ne', hm_ne]
    ring

/-- Upper bound on `localR (singleDeviant m G Gm) x` for all $x \le a_m$ when $G$ is a monotone
non-negative function with $G(a_m) < 1$ and $G_m$ vanishes on $(-\infty, a_m]$. -/
theorem localR_singleDeviant_le_at_start {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {am : ℝ}
    (hG_mono : Monotone G) (hG_nonneg : ∀ x ≤ am, 0 ≤ G x)
    (ham : ∀ x ≤ am, Gm x = 0) (hGam : G am < 1) :
    (∀ x ≤ am, localR (singleDeviant m G Gm) x ≤ √(1 + G am / ((m : ℝ) * (1 - G am)))) ∧
      localR (singleDeviant m G Gm) am = √(1 + G am / ((m : ℝ) * (1 - G am))) := by
  have heq_am : localR (singleDeviant m G Gm) am = √(1 + G am / ((m : ℝ) * (1 - G am))) :=
    localR_singleDeviant_eq_at_start hm (hG_nonneg am le_rfl) hGam (ham am le_rfl)
  refine ⟨fun x hx ↦ ?_, heq_am⟩
  have hGx_le : G x ≤ G am := hG_mono hx
  have hGx_lt1 : G x < 1 := hGx_le.trans_lt hGam
  rw [localR_singleDeviant_eq_at_start hm (hG_nonneg x hx) hGx_lt1 (ham x hx)]
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hd1 : 0 < (m : ℝ) * (1 - G x) := mul_pos hm_pos (sub_pos.mpr hGx_lt1)
  have hd2 : 0 < (m : ℝ) * (1 - G am) := mul_pos hm_pos (sub_pos.mpr hGam)
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- When $G$ is monotone and non-negative on $(-\infty, a_m]$ with $G(a_m) < 1$, $G_m$ vanishes
on $(-\infty, a_m]$, and the range of `localR` is bounded above, the global supremum $R_\infty$
coincides with the supremum over $[a_m, \infty)$. -/
theorem localRInf_singleDeviant_eq_sSup_Ici {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {am : ℝ}
    (hG_mono : Monotone G) (hG_nonneg : ∀ x ≤ am, 0 ≤ G x)
    (ham : ∀ x ≤ am, Gm x = 0) (hGam : G am < 1)
    (hbdd : BddAbove (Set.range (localR (singleDeviant m G Gm)))) :
    localRInf (singleDeviant m G Gm) =
      sSup (localR (singleDeviant m G Gm) '' Set.Ici am) := by
  have hstart := localR_singleDeviant_le_at_start hm hG_mono hG_nonneg ham hGam
  have hsub :
      localR (singleDeviant m G Gm) '' Set.Ici am ⊆
        Set.range (localR (singleDeviant m G Gm)) := Set.image_subset_range _ _
  have hbdd_Ici : BddAbove (localR (singleDeviant m G Gm) '' Set.Ici am) := hbdd.mono hsub
  have hne_Ici : (localR (singleDeviant m G Gm) '' Set.Ici am).Nonempty :=
    ⟨localR (singleDeviant m G Gm) am, am, Set.mem_Ici.mpr le_rfl, rfl⟩
  rw [localRInf_def]
  refine le_antisymm ?_ (csSup_le_csSup hbdd hne_Ici hsub)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  rcases le_or_gt x am with hx | hx
  · exact ((hstart.1 x hx).trans_eq hstart.2.symm).trans
      (le_csSup hbdd_Ici ⟨am, Set.mem_Ici.mpr le_rfl, rfl⟩)
  · exact le_csSup hbdd_Ici ⟨x, Set.mem_Ici.mpr hx.le, rfl⟩

/-- Lower bound $R_\infty \ge \sqrt{1 + \frac{G(a_m)}{m(1 - G(a_m))}}$ when the range of
`localR (singleDeviant m G Gm)` is bounded above. -/
theorem le_localRInf_singleDeviant_of_start {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {am : ℝ}
    (hG0 : 0 ≤ G am) (hGam : G am < 1) (ham : Gm am = 0)
    (hbdd : BddAbove (Set.range (localR (singleDeviant m G Gm)))) :
    √(1 + G am / ((m : ℝ) * (1 - G am))) ≤ localRInf (singleDeviant m G Gm) := by
  rw [localRInf_def, ← localR_singleDeviant_eq_at_start hm hG0 hGam ham]
  exact le_csSup hbdd ⟨am, rfl⟩

/-- Value of `localR (singleDeviant m G Gm) b` at the upper endpoint $b$ of $G$ when
$G(b) = 1$ and $0 < G_m(b) \le 1$. -/
theorem localR_singleDeviant_eq_at_end {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {b : ℝ}
    (hGb : G b = 1) (hGm0 : 0 < Gm b) (hGm1 : Gm b ≤ 1) :
    localR (singleDeviant m G Gm) b = √(1 + ((m - 1 : ℝ) * (1 - Gm b)) / ((m : ℝ) * Gm b)) := by
  rw [localR_singleDeviant hm, hGb]
  congr 2
  rcases eq_or_lt_of_le hGm1 with h1 | hlt1
  · rw [h1]; simp
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1Gm : 1 - Gm b ≠ 0 := (sub_pos.mpr hlt1).ne'
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    field_simp [hGm0.ne', h1Gm, hm_ne]
    ring

/-- Upper bound on `localR (singleDeviant m G Gm) x` for all $x \ge b$ when $G$ equals $1$ on
$[b, \infty)$ and $G_m$ is monotone and bounded above by $1$ on $[b, \infty)$ with $0 < G_m(b)$. -/
theorem localR_singleDeviant_le_at_end {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {b : ℝ}
    (hGm_mono : Monotone Gm) (hGm_le_one : ∀ x ≥ b, Gm x ≤ 1)
    (hb : ∀ x ≥ b, G x = 1) (hGmb : 0 < Gm b) :
    (∀ x ≥ b,
        localR (singleDeviant m G Gm) x ≤
          √(1 + ((m - 1 : ℝ) * (1 - Gm b)) / ((m : ℝ) * Gm b))) ∧
      localR (singleDeviant m G Gm) b =
        √(1 + ((m - 1 : ℝ) * (1 - Gm b)) / ((m : ℝ) * Gm b)) := by
  have heq_b :
      localR (singleDeviant m G Gm) b =
        √(1 + ((m - 1 : ℝ) * (1 - Gm b)) / ((m : ℝ) * Gm b)) :=
    localR_singleDeviant_eq_at_end hm (hb b le_rfl) hGmb (hGm_le_one b le_rfl)
  refine ⟨fun x hx ↦ ?_, heq_b⟩
  have hGmx_ge : Gm b ≤ Gm x := hGm_mono hx
  have hGmx_pos : 0 < Gm x := hGmb.trans_le hGmx_ge
  rw [localR_singleDeviant_eq_at_end hm (hb x hx) hGmx_pos (hGm_le_one x hx)]
  refine Real.sqrt_le_sqrt (add_le_add_right ?_ 1)
  have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_nonneg : (0 : ℝ) ≤ (m - 1 : ℝ) := by linarith
  have hd1 : 0 < (m : ℝ) * Gm x := mul_pos hm_pos hGmx_pos
  have hd2 : 0 < (m : ℝ) * Gm b := mul_pos hm_pos hGmb
  rw [div_le_div_iff₀ hd1 hd2]
  have hdiff : 0 ≤ ((m - 1 : ℝ) * (m : ℝ)) * (Gm x - Gm b) :=
    mul_nonneg (mul_nonneg hm1_nonneg hm_pos.le) (sub_nonneg.mpr hGmx_ge)
  linarith

/-- When $G$ equals $1$ on $[b, \infty)$, $G_m$ is monotone and bounded above by $1$ on
$[b, \infty)$ with $0 < G_m(b)$, and the range of `localR` is bounded above, the global supremum
$R_\infty$ coincides with the supremum over $(-\infty, b]$. -/
theorem localRInf_singleDeviant_eq_sSup_Iic {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {b : ℝ}
    (hGm_mono : Monotone Gm) (hGm_le_one : ∀ x ≥ b, Gm x ≤ 1)
    (hb : ∀ x ≥ b, G x = 1) (hGmb : 0 < Gm b)
    (hbdd : BddAbove (Set.range (localR (singleDeviant m G Gm)))) :
    localRInf (singleDeviant m G Gm) =
      sSup (localR (singleDeviant m G Gm) '' Set.Iic b) := by
  have hend := localR_singleDeviant_le_at_end hm hGm_mono hGm_le_one hb hGmb
  have hsub :
      localR (singleDeviant m G Gm) '' Set.Iic b ⊆
        Set.range (localR (singleDeviant m G Gm)) := Set.image_subset_range _ _
  have hbdd_Iic : BddAbove (localR (singleDeviant m G Gm) '' Set.Iic b) := hbdd.mono hsub
  have hne_Iic : (localR (singleDeviant m G Gm) '' Set.Iic b).Nonempty :=
    ⟨localR (singleDeviant m G Gm) b, b, Set.mem_Iic.mpr le_rfl, rfl⟩
  rw [localRInf_def]
  refine le_antisymm ?_ (csSup_le_csSup hbdd hne_Iic hsub)
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  rcases le_or_gt x b with hx | hx
  · exact le_csSup hbdd_Iic ⟨x, Set.mem_Iic.mpr hx, rfl⟩
  · exact ((hend.1 x hx.le).trans_eq hend.2.symm).trans
      (le_csSup hbdd_Iic ⟨b, Set.mem_Iic.mpr le_rfl, rfl⟩)

/-- Lower bound $R_\infty \ge \sqrt{1 + \frac{(m - 1)(1 - G_m(b))}{m G_m(b)}}$ when the range of
`localR (singleDeviant m G Gm)` is bounded above. -/
theorem le_localRInf_singleDeviant_of_end {m : ℕ} (hm : 2 ≤ m) {G Gm : ℝ → ℝ} {b : ℝ}
    (hb : G b = 1) (hGmb : 0 < Gm b) (hGm1 : Gm b ≤ 1)
    (hbdd : BddAbove (Set.range (localR (singleDeviant m G Gm)))) :
    √(1 + ((m - 1 : ℝ) * (1 - Gm b)) / ((m : ℝ) * Gm b)) ≤
      localRInf (singleDeviant m G Gm) := by
  rw [localRInf_def, ← localR_singleDeviant_eq_at_end hm hb hGmb hGm1]
  exact le_csSup hbdd ⟨b, rfl⟩

end SingleDeviant

end Papers.arxiv_2205_06694
