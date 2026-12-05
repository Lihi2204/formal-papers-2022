module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei-Ting Wang, Chung-Han Hsieh, "On
   Data-Driven Log-Optimal Portfolio: A Sliding Window Approach", arXiv:2206.12148 (v1),
   https://arxiv.org/abs/2206.12148v1, DOI: https://doi.org/10.1016/j.ifacol.2022.11.098. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12148.Formulation

import Mathlib.Order.Interval.Finset.Nat

/-!
# Portfolio Performance Metrics

This module formalizes Section 4.1 (Performance Metrics) of Pei-Ting Wang and Chung-Han Hsieh,
*"On Data-Driven Log-Optimal Portfolio: A Sliding Window Approach"*, `arXiv:2206.12148v1` (2022),
under standard Lean axioms.

## Main declarations

- **Single-period, cumulative, and logarithmic returns**:
  - `portfolioRealizedReturn`: single-period portfolio realized return $(V(k + 1) - V(k)) / V(k)$,
    with gross return identity (`one_add_portfolioRealizedReturn`), account-value specialization
    (`portfolioRealizedReturn_accountValue`), and log-return link
    (`periodLogReturn_eq_log_one_add_realizedReturn`).
  - `cumulativeReturn`: realized cumulative return $(V(N) - V(0)) / V(0)$, with product
    compounding (`one_add_cumulativeReturn_eq_prod`), account-value specialization
    (`cumulativeReturn_accountValue`), and positive-scale invariance
    (`cumulativeReturn_scale_invariant`).
  - `realizedLogGrowth`: realized logarithmic growth rate $\log(V(N) / V(0))$, with telescoping
    sum decomposition (`realizedLogGrowth_eq_sum_periodLogReturn`), exponential conversion
    (`cumulativeReturn_eq_exp_realizedLogGrowth_sub_one`), first-order upper bound
    (`realizedLogGrowth_le_cumulativeReturn`, `realizedLogGrowth_eq_cumulativeReturn_iff`),
    account-value formula (`realizedLogGrowth_accountValue`), and scale invariance
    (`realizedLogGrowth_scale_invariant`).
- **Excess returns, sample moments, and Sharpe ratios**:
  - `excessReturn`, `sampleMeanReturn` (`sampleMeanReturn_sub_const`), and `sampleStdReturn`
    (`sampleStdReturn_nonneg`, `sampleStdReturn_sub_const`).
  - `realizedSharpeRatio` and `multiPeriodSharpeRatio`, with excess-mean equivalence
    (`realizedSharpeRatio_eq_excessMean_div`), annualized scaling form
    (`multiPeriodSharpeRatio_eq_annualized_ratio`), and scale invariance
    (`realizedSharpeRatio_scale_invariant`).
- **Maximum percentage drawdown**:
  - `drawdownPairs` (`mem_drawdownPairs_iff`, `drawdownPairs_nonempty`), `maxDrawdown`, and
    `runningPeak`.
  - Characterization and bounds: `le_maxDrawdown`, `maxDrawdown_le_iff`,
    `neg_cumulativeReturn_le_maxDrawdown`, `maxDrawdown_lt_one`, `maxDrawdown_nonpos_of_monotone`,
    `maxDrawdown_pos_of_drop`, `maxDrawdown_scale_invariant`, and `maxDrawdown_eq_runningPeak`.
- **Non-vacuity benchmark witness**:
  - `benchmarkMetrics_twoPeriod`: explicit evaluation of all Section 4.1 metrics on a two-period
    account trajectory with an intermediate peak-to-trough drawdown.

## Source correspondence

Anchored to `MTNS22_freq_submitted_ver.tex` (`arXiv:2206.12148v1`):

- **Section 4.1 (Performance Metrics)**: `portfolioRealizedReturn`, `cumulativeReturn`,
  `realizedLogGrowth`, `excessReturn`, `sampleMeanReturn`, `sampleStdReturn`,
  `realizedSharpeRatio`, `multiPeriodSharpeRatio`, `drawdownPairs`, `maxDrawdown`, `runningPeak`,
  and all associated algebraic identities, bounds, and scale-invariance properties.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2206_12148

/-! ### Portfolio realized return, cumulative return, and realized log-growth rate -/

section ReturnMetrics

/-- Single-period portfolio realized return $R^p(k) = (V(k + 1) - V(k)) / V(k)$ in period $k$
for an account value trajectory $V : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def portfolioRealizedReturn (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  (V (k + 1) - V k) / V k

/-- Definitional unfolding of `portfolioRealizedReturn`. -/
theorem portfolioRealizedReturn_def (V : ℕ → ℝ) (k : ℕ) :
    portfolioRealizedReturn V k = (V (k + 1) - V k) / V k := rfl

/-- Pointwise evaluation formula for `portfolioRealizedReturn`. -/
@[simp, grind =]
lemma portfolioRealizedReturn_apply (V : ℕ → ℝ) (k : ℕ) :
    portfolioRealizedReturn V k = (V (k + 1) - V k) / V k := rfl

/-- Gross single-period portfolio return identity $1 + R^p(k) = V(k + 1) / V(k)$ whenever
$V(k) \neq 0$. -/
theorem one_add_portfolioRealizedReturn {V : ℕ → ℝ} {k : ℕ} (hVk : V k ≠ 0) :
    1 + portfolioRealizedReturn V k = V (k + 1) / V k := by
  rw [portfolioRealizedReturn_apply]
  field_simp
  ring

private lemma portfolioRealizedReturn_scale_invariant {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ)
    (k : ℕ) :
    portfolioRealizedReturn (fun t ↦ c * V t) k = portfolioRealizedReturn V k := by
  rw [portfolioRealizedReturn_apply, portfolioRealizedReturn_apply]
  have h : (c * V (k + 1) - c * V k) / (c * V k) =
      (c * (V (k + 1) - V k)) / (c * V k) := by ring
  rw [h, mul_div_mul_left _ _ hc]

/-- Along `accountValue V₀ K X`, whenever $V(k) \neq 0$, the single-period portfolio realized
return equals the portfolio-weighted asset return $\sum_{i=1}^m K_i(k) X_i(k)$. -/
theorem portfolioRealizedReturn_accountValue {m : ℕ} {V₀ : ℝ} {K : ℕ → Fin m → ℝ}
    {X : ℕ → Fin m → ℝ} {k : ℕ} (hVk : accountValue V₀ K X k ≠ 0) :
    portfolioRealizedReturn (accountValue V₀ K X) k = ∑ i, K k i * X k i := by
  rw [portfolioRealizedReturn_apply, accountValue_succ]
  have h : ((1 + ∑ i, K k i * X k i) * accountValue V₀ K X k - accountValue V₀ K X k) /
      accountValue V₀ K X k =
      ((∑ i, K k i * X k i) * accountValue V₀ K X k) / accountValue V₀ K X k := by ring
  rw [h, mul_div_cancel_right₀ _ hVk]

/-- Link between per-period logarithmic return and single-period realized return:
$g(k) = \log(1 + R^p(k))$ whenever $V(k) \neq 0$. -/
theorem periodLogReturn_eq_log_one_add_realizedReturn {V : ℕ → ℝ} {k : ℕ} (hVk : V k ≠ 0) :
    periodLogReturn V k = Real.log (1 + portfolioRealizedReturn V k) := by
  rw [periodLogReturn_apply, one_add_portfolioRealizedReturn hVk]

/-- Realized cumulative return $(V(N) - V(0)) / V(0)$ up to stage $N$. -/
noncomputable def cumulativeReturn (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  (V N - V 0) / V 0

/-- Definitional unfolding of `cumulativeReturn`. -/
theorem cumulativeReturn_def (V : ℕ → ℝ) (N : ℕ) :
    cumulativeReturn V N = (V N - V 0) / V 0 := rfl

/-- Pointwise evaluation formula for `cumulativeReturn`. -/
@[simp, grind =]
lemma cumulativeReturn_apply (V : ℕ → ℝ) (N : ℕ) :
    cumulativeReturn V N = (V N - V 0) / V 0 := rfl

/-- Gross cumulative return identity $1 + (V(N) - V(0)) / V(0) = V(N) / V(0)$ whenever
$V(0) \neq 0$. -/
theorem one_add_cumulativeReturn_eq_div {V : ℕ → ℝ} (N : ℕ) (hV0 : V 0 ≠ 0) :
    1 + cumulativeReturn V N = V N / V 0 := by
  rw [cumulativeReturn_apply]
  field_simp
  ring

/-- Multiplicative compounding formula $1 + (V(N) - V(0)) / V(0) = \prod_{k=0}^{N-1} (1 + R^p(k))$
when $V(k) \neq 0$ for all $k \le N$. -/
theorem one_add_cumulativeReturn_eq_prod {V : ℕ → ℝ} {N : ℕ} (hV : ∀ k ≤ N, V k ≠ 0) :
    1 + cumulativeReturn V N = ∏ k ∈ Finset.range N, (1 + portfolioRealizedReturn V k) := by
  induction N with
  | zero =>
    rw [Finset.prod_range_zero, one_add_cumulativeReturn_eq_div 0 (hV 0 le_rfl),
      div_self (hV 0 le_rfl)]
  | succ N ih =>
    have hV0 : V 0 ≠ 0 := hV 0 (Nat.zero_le (N + 1))
    have hVN : V N ≠ 0 := hV N (Nat.le_succ N)
    rw [Finset.prod_range_succ, ← ih (fun k hk ↦ hV k (hk.trans (Nat.le_succ N))),
      one_add_cumulativeReturn_eq_div (N + 1) hV0, one_add_cumulativeReturn_eq_div N hV0,
      one_add_portfolioRealizedReturn hVN]
    field_simp

/-- Realized cumulative return along `accountValue V₀ K X` when $V_0 \neq 0$. -/
theorem cumulativeReturn_accountValue {m : ℕ} {V₀ : ℝ} (hV₀ : V₀ ≠ 0)
    (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) (N : ℕ) :
    cumulativeReturn (accountValue V₀ K X) N =
      (∏ k ∈ Finset.range N, (1 + ∑ i, K k i * X k i)) - 1 := by
  rw [cumulativeReturn_apply, accountValue_zero, accountValue_eq_prod]
  field_simp

/-- Scale invariance of `cumulativeReturn` under nonzero scaling $V \mapsto c V$. -/
theorem cumulativeReturn_scale_invariant {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ) (N : ℕ) :
    cumulativeReturn (fun k ↦ c * V k) N = cumulativeReturn V N := by
  rw [cumulativeReturn_apply, cumulativeReturn_apply]
  have h : (c * V N - c * V 0) / (c * V 0) = (c * (V N - V 0)) / (c * V 0) := by ring
  rw [h, mul_div_mul_left _ _ hc]

/-- Realized logarithmic growth rate $\log(V(N) / V(0))$ up to stage $N$. -/
noncomputable def realizedLogGrowth (V : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.log (V N / V 0)

/-- Definitional unfolding of `realizedLogGrowth`. -/
theorem realizedLogGrowth_def (V : ℕ → ℝ) (N : ℕ) :
    realizedLogGrowth V N = Real.log (V N / V 0) := rfl

/-- Pointwise evaluation formula for `realizedLogGrowth`. -/
@[simp, grind =]
lemma realizedLogGrowth_apply (V : ℕ → ℝ) (N : ℕ) :
    realizedLogGrowth V N = Real.log (V N / V 0) := rfl

/-- Decomposition of realized log-growth rate into the sum of per-period log-returns over
$k = 0, \dots, N - 1$ when $V(k) > 0$ for all $k \le N$. -/
theorem realizedLogGrowth_eq_sum_periodLogReturn {V : ℕ → ℝ} {N : ℕ}
    (hV : ∀ k ≤ N, 0 < V k) :
    realizedLogGrowth V N = ∑ k ∈ Finset.range N, periodLogReturn V k := by
  rw [realizedLogGrowth_apply, sum_periodLogReturn_eq_log_div hV]

/-- Expression of realized cumulative return via the exponential of realized log-growth when
$V(0) > 0$ and $V(N) > 0$. -/
theorem cumulativeReturn_eq_exp_realizedLogGrowth_sub_one {V : ℕ → ℝ} {N : ℕ}
    (hV0 : 0 < V 0) (hVN : 0 < V N) :
    cumulativeReturn V N = Real.exp (realizedLogGrowth V N) - 1 := by
  rw [realizedLogGrowth_apply, Real.exp_log (div_pos hVN hV0), cumulativeReturn_apply]
  field_simp

/-- Realized log-growth rate is bounded above by realized cumulative return whenever $V(0) > 0$
and $V(N) > 0$. -/
theorem realizedLogGrowth_le_cumulativeReturn {V : ℕ → ℝ} {N : ℕ}
    (hV0 : 0 < V 0) (hVN : 0 < V N) :
    realizedLogGrowth V N ≤ cumulativeReturn V N := by
  rw [realizedLogGrowth_apply, cumulativeReturn_apply]
  have hle : Real.log (V N / V 0) ≤ V N / V 0 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hVN hV0)
  have hsub : V N / V 0 - 1 = (V N - V 0) / V 0 := by
    rw [sub_div, div_self hV0.ne']
  linarith

/-- Equality `realizedLogGrowth V N = cumulativeReturn V N` holds for $V(0) > 0, V(N) > 0$ if
and only if terminal wealth equals initial wealth ($V(N) = V(0)$). -/
theorem realizedLogGrowth_eq_cumulativeReturn_iff {V : ℕ → ℝ} {N : ℕ}
    (hV0 : 0 < V 0) (hVN : 0 < V N) :
    realizedLogGrowth V N = cumulativeReturn V N ↔ V N = V 0 := by
  rw [realizedLogGrowth_apply, cumulativeReturn_apply]
  have hsub : (V N - V 0) / V 0 = V N / V 0 - 1 := by
    rw [sub_div, div_self hV0.ne']
  rw [hsub]
  refine ⟨fun heq ↦ ?_, fun heq ↦ by simp [heq, div_self hV0.ne']⟩
  by_contra hne
  have hdiv_ne : V N / V 0 ≠ 1 := fun h ↦ hne ((div_eq_one_iff_eq hV0.ne').mp h)
  have hlt : V N / V 0 < Real.exp (V N / V 0 - 1) := by
    have h := Real.add_one_lt_exp (sub_ne_zero.mpr hdiv_ne)
    linarith
  rw [← heq, Real.exp_log (div_pos hVN hV0)] at hlt
  exact lt_irrefl _ hlt

/-- Realized log-growth rate along `accountValue V₀ K X` when $V_0 \neq 0$. -/
theorem realizedLogGrowth_accountValue {m : ℕ} {V₀ : ℝ} (hV₀ : V₀ ≠ 0)
    (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) (N : ℕ) :
    realizedLogGrowth (accountValue V₀ K X) N =
      Real.log (∏ k ∈ Finset.range N, (1 + ∑ i, K k i * X k i)) := by
  rw [realizedLogGrowth_apply, accountValue_zero, accountValue_eq_prod,
    mul_div_cancel_left₀ _ hV₀]

/-- Scale invariance of `realizedLogGrowth` under nonzero scaling $V \mapsto c V$. -/
theorem realizedLogGrowth_scale_invariant {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ) (N : ℕ) :
    realizedLogGrowth (fun k ↦ c * V k) N = realizedLogGrowth V N := by
  rw [realizedLogGrowth_apply, realizedLogGrowth_apply, mul_div_mul_left _ _ hc]

end ReturnMetrics

/-! ### Excess return, sample moments, and Sharpe ratios -/

section SharpeMetrics

/-- Single-period portfolio excess return $R^p(k) - r_f$ relative to risk-free rate $r_f$. -/
noncomputable def excessReturn (V : ℕ → ℝ) (rf : ℝ) (k : ℕ) : ℝ :=
  portfolioRealizedReturn V k - rf

/-- Definitional unfolding of `excessReturn`. -/
theorem excessReturn_def (V : ℕ → ℝ) (rf : ℝ) (k : ℕ) :
    excessReturn V rf k = portfolioRealizedReturn V k - rf := rfl

/-- Pointwise evaluation formula for `excessReturn`. -/
@[simp, grind =]
lemma excessReturn_apply (V : ℕ → ℝ) (rf : ℝ) (k : ℕ) :
    excessReturn V rf k = portfolioRealizedReturn V k - rf := rfl

/-- Sample mean return $\frac{1}{N} \sum_{k=0}^{N-1} R(k)$ over $N$ stages. -/
noncomputable def sampleMeanReturn (R : ℕ → ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, R k

/-- Definitional unfolding of `sampleMeanReturn`. -/
theorem sampleMeanReturn_def (R : ℕ → ℝ) (N : ℕ) :
    sampleMeanReturn R N = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, R k := rfl

/-- Pointwise evaluation formula for `sampleMeanReturn`. -/
@[simp, grind =]
lemma sampleMeanReturn_apply (R : ℕ → ℝ) (N : ℕ) :
    sampleMeanReturn R N = (1 / (N : ℝ)) * ∑ k ∈ Finset.range N, R k := rfl

/-- Subtracting a constant $c$ from each period return shifts `sampleMeanReturn` by $-c$ when
$N > 0$. -/
theorem sampleMeanReturn_sub_const {N : ℕ} (hN : 0 < N) (R : ℕ → ℝ) (c : ℝ) :
    sampleMeanReturn (fun k ↦ R k - c) N = sampleMeanReturn R N - c := by
  rw [sampleMeanReturn_apply, sampleMeanReturn_apply, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp

/-- Sample standard deviation $\sqrt{\frac{1}{N - 1} \sum_{k=0}^{N-1} (R(k) - \overline{R})^2}$
of period returns over $N$ stages. -/
noncomputable def sampleStdReturn (R : ℕ → ℝ) (N : ℕ) : ℝ :=
  Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ k ∈ Finset.range N, (R k - sampleMeanReturn R N) ^ 2)

/-- Definitional unfolding of `sampleStdReturn`. -/
theorem sampleStdReturn_def (R : ℕ → ℝ) (N : ℕ) :
    sampleStdReturn R N =
      Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ k ∈ Finset.range N, (R k - sampleMeanReturn R N) ^ 2) :=
  rfl

/-- Pointwise evaluation formula for `sampleStdReturn`. -/
@[simp, grind =]
lemma sampleStdReturn_apply (R : ℕ → ℝ) (N : ℕ) :
    sampleStdReturn R N =
      Real.sqrt ((1 / ((N : ℝ) - 1)) * ∑ k ∈ Finset.range N, (R k - sampleMeanReturn R N) ^ 2) :=
  rfl

/-- Nonnegativity of `sampleStdReturn`. -/
theorem sampleStdReturn_nonneg (R : ℕ → ℝ) (N : ℕ) :
    0 ≤ sampleStdReturn R N :=
  Real.sqrt_nonneg _

/-- Shift invariance of `sampleStdReturn` under subtracting a constant $c$ when $N > 0$. -/
theorem sampleStdReturn_sub_const {N : ℕ} (hN : 0 < N) (R : ℕ → ℝ) (c : ℝ) :
    sampleStdReturn (fun k ↦ R k - c) N = sampleStdReturn R N := by
  rw [sampleStdReturn_apply, sampleStdReturn_apply, sampleMeanReturn_sub_const hN]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Realized per-period Sharpe ratio $(\overline{R^p} - r_f) / \sigma$, where $\overline{R^p}$
is the sample mean of realized portfolio returns and $\sigma$ is the sample standard deviation
of excess returns. -/
noncomputable def realizedSharpeRatio (V : ℕ → ℝ) (rf : ℝ) (N : ℕ) : ℝ :=
  (sampleMeanReturn (portfolioRealizedReturn V) N - rf) /
    sampleStdReturn (excessReturn V rf) N

/-- Definitional unfolding of `realizedSharpeRatio`. -/
theorem realizedSharpeRatio_def (V : ℕ → ℝ) (rf : ℝ) (N : ℕ) :
    realizedSharpeRatio V rf N =
      (sampleMeanReturn (portfolioRealizedReturn V) N - rf) /
        sampleStdReturn (excessReturn V rf) N := rfl

/-- Pointwise evaluation formula for `realizedSharpeRatio`. -/
@[simp, grind =]
lemma realizedSharpeRatio_apply (V : ℕ → ℝ) (rf : ℝ) (N : ℕ) :
    realizedSharpeRatio V rf N =
      (sampleMeanReturn (portfolioRealizedReturn V) N - rf) /
        sampleStdReturn (excessReturn V rf) N := rfl

/-- Equivalence between `realizedSharpeRatio` and the ratio of sample mean excess return to
sample standard deviation of excess returns for $N > 0$. -/
theorem realizedSharpeRatio_eq_excessMean_div {N : ℕ} (hN : 0 < N) (V : ℕ → ℝ) (rf : ℝ) :
    realizedSharpeRatio V rf N =
      sampleMeanReturn (excessReturn V rf) N / sampleStdReturn (excessReturn V rf) N := by
  rw [realizedSharpeRatio_apply]
  have hmean : sampleMeanReturn (excessReturn V rf) N =
      sampleMeanReturn (portfolioRealizedReturn V) N - rf := by
    simpa [excessReturn_apply] using
      sampleMeanReturn_sub_const hN (portfolioRealizedReturn V) rf
  rw [hmean]

/-- Scale invariance of `realizedSharpeRatio` under nonzero scaling $V \mapsto c V$. -/
theorem realizedSharpeRatio_scale_invariant {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ) (rf : ℝ)
    (N : ℕ) :
    realizedSharpeRatio (fun k ↦ c * V k) rf N = realizedSharpeRatio V rf N := by
  have hret : portfolioRealizedReturn (fun k ↦ c * V k) = portfolioRealizedReturn V := by
    ext k
    exact portfolioRealizedReturn_scale_invariant hc V k
  have hex : excessReturn (fun k ↦ c * V k) rf = excessReturn V rf := by
    ext k
    rw [excessReturn_apply, excessReturn_apply, hret]
  rw [realizedSharpeRatio_apply, realizedSharpeRatio_apply, hret, hex]

/-- $N$-period realized Sharpe ratio $\sqrt{N} \cdot \mathrm{SR}$. -/
noncomputable def multiPeriodSharpeRatio (V : ℕ → ℝ) (rf : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt N * realizedSharpeRatio V rf N

/-- Definitional unfolding of `multiPeriodSharpeRatio`. -/
theorem multiPeriodSharpeRatio_def (V : ℕ → ℝ) (rf : ℝ) (N : ℕ) :
    multiPeriodSharpeRatio V rf N = Real.sqrt N * realizedSharpeRatio V rf N := rfl

/-- Pointwise evaluation formula for `multiPeriodSharpeRatio`. -/
@[simp, grind =]
lemma multiPeriodSharpeRatio_apply (V : ℕ → ℝ) (rf : ℝ) (N : ℕ) :
    multiPeriodSharpeRatio V rf N = Real.sqrt N * realizedSharpeRatio V rf N := rfl

/-- Equivalence between the annualized ratio $(N (\overline{R^p} - r_f)) / (\sqrt{N} \sigma)$
and `multiPeriodSharpeRatio` for $N > 0$. -/
theorem multiPeriodSharpeRatio_eq_annualized_ratio {N : ℕ} (hN : 0 < N) (V : ℕ → ℝ) (rf : ℝ) :
    (N * (sampleMeanReturn (portfolioRealizedReturn V) N - rf)) /
        (Real.sqrt N * sampleStdReturn (excessReturn V rf) N) =
      multiPeriodSharpeRatio V rf N := by
  rw [multiPeriodSharpeRatio_apply, realizedSharpeRatio_apply]
  set μ : ℝ := sampleMeanReturn (portfolioRealizedReturn V) N - rf
  set σ : ℝ := sampleStdReturn (excessReturn V rf) N
  have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg N)
  have hsqrt_ne : Real.sqrt N ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsq
    exact (Nat.cast_ne_zero.mpr hN.ne') hsq.symm
  calc ((N : ℝ) * μ) / (Real.sqrt N * σ)
      = ((Real.sqrt N * Real.sqrt N) * μ) / (Real.sqrt N * σ) := by rw [hsq]
    _ = (Real.sqrt N * (Real.sqrt N * μ)) / (Real.sqrt N * σ) := by rw [mul_assoc]
    _ = (Real.sqrt N * μ) / σ := mul_div_mul_left (Real.sqrt N * μ) σ hsqrt_ne
    _ = Real.sqrt N * (μ / σ) := mul_div_assoc (Real.sqrt N) μ σ

end SharpeMetrics

/-! ### Maximum percentage drawdown -/

section DrawdownMetrics

/-- Finite set of ordered stage pairs $(\ell, k)$ with $0 \le \ell < k \le N$. -/
def drawdownPairs (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 < p.2

/-- Definitional unfolding of `drawdownPairs`. -/
theorem drawdownPairs_def (N : ℕ) :
    drawdownPairs N =
      (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.1 < p.2 := rfl

/-- Membership characterization for `drawdownPairs`. -/
@[simp, grind =]
lemma mem_drawdownPairs_iff {N : ℕ} {p : ℕ × ℕ} :
    p ∈ drawdownPairs N ↔ p.1 < p.2 ∧ p.2 ≤ N := by
  rw [drawdownPairs_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  omega

/-- For $N > 0$, `drawdownPairs N` is nonempty, witnessed by $(0, 1)$. -/
theorem drawdownPairs_nonempty {N : ℕ} (hN : 0 < N) : (drawdownPairs N).Nonempty :=
  ⟨(0, 1), mem_drawdownPairs_iff.mpr ⟨Nat.zero_lt_one, hN⟩⟩

/-- Maximum percentage drawdown $d^* = \max_{0 \le \ell < k \le N} \frac{V(\ell) - V(k)}{V(\ell)}$
over horizon $N > 0$. -/
noncomputable def maxDrawdown (V : ℕ → ℝ) {N : ℕ} (hN : 0 < N) : ℝ :=
  (drawdownPairs N).sup' (drawdownPairs_nonempty hN) fun p ↦ (V p.1 - V p.2) / V p.1

/-- Definitional unfolding of `maxDrawdown`. -/
theorem maxDrawdown_def (V : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    maxDrawdown V hN =
      (drawdownPairs N).sup' (drawdownPairs_nonempty hN) fun p ↦ (V p.1 - V p.2) / V p.1 := rfl

/-- Every pairwise relative drop $(V(\ell) - V(k)) / V(\ell)$ with $\ell < k \le N$ is bounded
above by `maxDrawdown V hN`. -/
theorem le_maxDrawdown (V : ℕ → ℝ) {N : ℕ} (hN : 0 < N) {l k : ℕ}
    (hlk : l < k) (hkN : k ≤ N) :
    (V l - V k) / V l ≤ maxDrawdown V hN := by
  rw [maxDrawdown_def]
  have hp : (l, k) ∈ drawdownPairs N := mem_drawdownPairs_iff.mpr ⟨hlk, hkN⟩
  exact Finset.le_sup' (fun p : ℕ × ℕ ↦ (V p.1 - V p.2) / V p.1) hp

/-- Upper-bound characterization of `maxDrawdown V hN` in terms of all ordered pairs
$0 \le \ell < k \le N$. -/
theorem maxDrawdown_le_iff (V : ℕ → ℝ) {N : ℕ} (hN : 0 < N) (b : ℝ) :
    maxDrawdown V hN ≤ b ↔ ∀ l k, l < k → k ≤ N → (V l - V k) / V l ≤ b := by
  rw [maxDrawdown_def, Finset.sup'_le_iff]
  simp only [mem_drawdownPairs_iff, Prod.forall, and_imp]

/-- Negated cumulative return is at most `maxDrawdown V hN` since $(0, N)$ is an admissible
pair for $N > 0$. -/
theorem neg_cumulativeReturn_le_maxDrawdown (V : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    -cumulativeReturn V N ≤ maxDrawdown V hN := by
  rw [cumulativeReturn_apply, ← neg_div, neg_sub]
  exact le_maxDrawdown V hN hN le_rfl

/-- When account values remain strictly positive across $0 \le k \le N$, the maximum percentage
drawdown is strictly less than $1$ ($100\%$). -/
theorem maxDrawdown_lt_one {V : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (hV : ∀ k ≤ N, 0 < V k) :
    maxDrawdown V hN < 1 := by
  rw [maxDrawdown_def, Finset.sup'_lt_iff]
  intro p hp
  obtain ⟨hlk, hkN⟩ := mem_drawdownPairs_iff.mp hp
  have hVl : 0 < V p.1 := hV p.1 (hlk.le.trans hkN)
  have hVk : 0 < V p.2 := hV p.2 hkN
  rw [div_lt_one hVl]
  linarith

/-- If $V$ is monotone nondecreasing on $\{0, \dots, N\}$ and strictly positive, then
`maxDrawdown V hN ≤ 0`. -/
theorem maxDrawdown_nonpos_of_monotone {V : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hmono : MonotoneOn V (Set.Iic N)) (hV : ∀ k ≤ N, 0 < V k) :
    maxDrawdown V hN ≤ 0 := by
  rw [maxDrawdown_le_iff]
  intro l k hlk hkN
  have hVl : 0 < V l := hV l (hlk.le.trans hkN)
  have hle : V l ≤ V k := hmono (hlk.le.trans hkN) hkN hlk.le
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hVl.le

/-- If there exist stages $\ell < k \le N$ with $V(k) < V(\ell)$ and $V$ is strictly positive,
then `maxDrawdown V hN > 0`. -/
theorem maxDrawdown_pos_of_drop {V : ℕ → ℝ} {N : ℕ} (hN : 0 < N)
    (hdrop : ∃ l k, l < k ∧ k ≤ N ∧ V k < V l) (hV : ∀ k ≤ N, 0 < V k) :
    0 < maxDrawdown V hN := by
  obtain ⟨l, k, hlk, hkN, hlt⟩ := hdrop
  have hVl : 0 < V l := hV l (hlk.le.trans hkN)
  exact lt_of_lt_of_le (div_pos (sub_pos.mpr hlt) hVl) (le_maxDrawdown V hN hlk hkN)

/-- Scale invariance of `maxDrawdown` under nonzero scaling $V \mapsto c V$. -/
theorem maxDrawdown_scale_invariant {c : ℝ} (hc : c ≠ 0) (V : ℕ → ℝ) {N : ℕ} (hN : 0 < N) :
    maxDrawdown (fun k ↦ c * V k) hN = maxDrawdown V hN := by
  rw [maxDrawdown_def, maxDrawdown_def]
  refine Finset.sup'_congr (drawdownPairs_nonempty hN) rfl fun p _ ↦ ?_
  have h : (c * V p.1 - c * V p.2) / (c * V p.1) =
      (c * (V p.1 - V p.2)) / (c * V p.1) := by ring
  rw [h, mul_div_mul_left _ _ hc]

/-- Running peak wealth $\max_{0 \le \ell < k} V(\ell)$ strictly prior to stage $k > 0$. -/
noncomputable def runningPeak (V : ℕ → ℝ) (k : ℕ) (hk : 0 < k) : ℝ :=
  (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne') V

/-- Definitional unfolding of `runningPeak`. -/
theorem runningPeak_def (V : ℕ → ℝ) (k : ℕ) (hk : 0 < k) :
    runningPeak V k hk = (Finset.range k).sup' (Finset.nonempty_range_iff.mpr hk.ne') V := rfl

/-- Running-peak representation of maximum percentage drawdown:
$d^* = \max_{1 \le k \le N} \left(1 - \frac{V(k)}{\max_{0 \le \ell < k} V(\ell)}\right)$
whenever $V(k) > 0$ for all $k \le N$. -/
theorem maxDrawdown_eq_runningPeak {V : ℕ → ℝ} {N : ℕ} (hN : 0 < N) (hV : ∀ k ≤ N, 0 < V k) :
    maxDrawdown V hN =
      (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun k ↦
        if hk : 0 < k then 1 - V k / runningPeak V k hk else 0 := by
  refine le_antisymm ?_ ?_
  · rw [maxDrawdown_le_iff]
    intro l k hlk hkN
    have hk : 0 < k := lt_of_le_of_lt (Nat.zero_le l) hlk
    have hle_sup : (if hk' : 0 < k then 1 - V k / runningPeak V k hk' else 0) ≤
        (Finset.Icc 1 N).sup' (Finset.nonempty_Icc.mpr hN) fun t ↦
          if ht : 0 < t then 1 - V t / runningPeak V t ht else 0 :=
      Finset.le_sup'
        (fun t ↦ if ht : 0 < t then 1 - V t / runningPeak V t ht else 0)
        (Finset.mem_Icc.mpr ⟨hk, hkN⟩)
    split_ifs at hle_sup
    have hVl : 0 < V l := hV l (hlk.le.trans hkN)
    have hVk : 0 < V k := hV k hkN
    have hpeak_ge : V l ≤ runningPeak V k hk := by
      rw [runningPeak_def]
      exact Finset.le_sup' V (Finset.mem_range.mpr hlk)
    have hdiv_le : V k / runningPeak V k hk ≤ V k / V l :=
      div_le_div_of_nonneg_left hVk.le hVl hpeak_ge
    have hsub : (V l - V k) / V l = 1 - V k / V l := by
      rw [sub_div, div_self hVl.ne']
    linarith
  · rw [Finset.sup'_le_iff]
    intro k hk_mem
    obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk_mem
    have hk : 0 < k := hk1
    split_ifs
    obtain ⟨l, hl_mem, hl_eq⟩ :=
      Finset.exists_mem_eq_sup' (Finset.nonempty_range_iff.mpr hk.ne') V
    have hlk : l < k := Finset.mem_range.mp hl_mem
    have hVl : 0 < V l := hV l (hlk.le.trans hkN)
    have hpeak : runningPeak V k hk = V l := by
      rw [runningPeak_def, hl_eq]
    rw [hpeak]
    have hsub : 1 - V k / V l = (V l - V k) / V l := by
      rw [sub_div, div_self hVl.ne']
    rw [hsub]
    exact le_maxDrawdown V hN hlk hkN

end DrawdownMetrics

/-! ### Non-vacuity benchmark witness -/

section BenchmarkWitness

/-- Explicit evaluation of all Section 4.1 performance metrics on a non-monotone two-period
account trajectory $V(0) = 1, V(1) = 5/4, V(2) = 1$ with risk-free rate $r_f = 0$, verifying
joint non-vacuity and exact agreement with the running-peak drawdown formula. -/
theorem benchmarkMetrics_twoPeriod :
    let V : ℕ → ℝ := fun k ↦ if k = 1 then 5 / 4 else 1
    let h2 : 0 < 2 := by decide
    cumulativeReturn V 2 = 0 ∧
      realizedLogGrowth V 2 = 0 ∧
      sampleMeanReturn (portfolioRealizedReturn V) 2 = 1 / 40 ∧
      sampleStdReturn (excessReturn V 0) 2 = (9 / 40) * Real.sqrt 2 ∧
      realizedSharpeRatio V 0 2 = 1 / (9 * Real.sqrt 2) ∧
      multiPeriodSharpeRatio V 0 2 = 1 / 9 ∧
      maxDrawdown V h2 = 1 / 5 := by
  intro V h2
  have hR0 : portfolioRealizedReturn V 0 = 1 / 4 := by
    norm_num [portfolioRealizedReturn_apply, V]
  have hR1 : portfolioRealizedReturn V 1 = -(1 / 5) := by
    norm_num [portfolioRealizedReturn_apply, V]
  have hmean : sampleMeanReturn (portfolioRealizedReturn V) 2 = 1 / 40 := by
    rw [sampleMeanReturn_apply, Finset.sum_range_succ, Finset.sum_range_one, hR0, hR1]
    norm_num
  have hstd : sampleStdReturn (excessReturn V 0) 2 = (9 / 40) * Real.sqrt 2 := by
    rw [sampleStdReturn_apply]
    have hmean_ex : sampleMeanReturn (excessReturn V 0) 2 = 1 / 40 := by
      simpa [excessReturn_apply] using hmean
    rw [hmean_ex, Finset.sum_range_succ, Finset.sum_range_one, excessReturn_apply,
      excessReturn_apply, hR0, hR1]
    simp only [Nat.cast_ofNat]
    have harg : (1 / ((2 : ℝ) - 1)) *
        (((1 / 4 - 0) - 1 / 40) ^ 2 + ((-(1 / 5) - 0) - 1 / 40) ^ 2) =
        (9 / 40) ^ 2 * 2 := by norm_num
    rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hsr : realizedSharpeRatio V 0 2 = 1 / (9 * Real.sqrt 2) := by
    rw [realizedSharpeRatio_apply, hmean, hstd]
    ring
  have hmpsr : multiPeriodSharpeRatio V 0 2 = 1 / 9 := by
    rw [multiPeriodSharpeRatio_apply, hsr]
    simp only [Nat.cast_ofNat]
    have hsq : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp
  have hmdd : maxDrawdown V h2 = 1 / 5 := by
    refine le_antisymm ?_ ?_
    · rw [maxDrawdown_le_iff]
      intro l k hlk hk2
      have hl2 : l < 2 := lt_of_lt_of_le hlk hk2
      interval_cases l <;> interval_cases k <;> norm_num [V] at hlk ⊢
    · have hle := le_maxDrawdown V h2 (by decide : 1 < 2) le_rfl
      norm_num [V] at hle
      exact hle
  refine ⟨?_, ?_, hmean, hstd, hsr, hmpsr, hmdd⟩
  · norm_num [cumulativeReturn_apply, V]
  · simp [realizedLogGrowth_apply, V]

end BenchmarkWitness

end Papers.arxiv_2206_12148
