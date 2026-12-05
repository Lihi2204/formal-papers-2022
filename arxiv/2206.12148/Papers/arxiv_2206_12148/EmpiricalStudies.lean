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

public import Papers.arxiv_2206_12148.SlidingWindow
public import Papers.arxiv_2206_12148.PerformanceMetrics

/-!
# Empirical Studies and Window-Size Design for Data-Driven Log-Optimal Portfolios

This module formalizes Section 4.2 (Empirical Case Studies: Three-Asset Portfolio, Time-Reversal
Bear-Market Symmetry, Joint Standing-Assumptions Non-Vacuity, and Time-Varying Outperformance)
and Section 5 (Window Size as a Design Variable) of Pei-Ting Wang and Chung-Han Hsieh, *"On
Data-Driven Log-Optimal Portfolio: A Sliding Window Approach"*, `arXiv:2206.12148v1` (2022), in
standard Lean axioms.

## Main declarations

- **Time-reversal bear-market transformation**:
  - `timeReversePrices` (`timeReversePrices_def`, `timeReversePrices_apply`,
    `timeReversePrices_pos`, `timeReversePrices_involutive`): horizon time-reversal
    $k \mapsto s_i(N - k)$ mapping bull-market trajectories to bear-market trajectories.
  - `one_add_realizedReturn_timeReversePrices`, `log_one_add_realizedReturn_timeReversePrices`:
    gross return inversion $1 + \tilde{x}_i(k) = (1 + x_i(N - 1 - k))^{-1}$ and log-return
    negation under time-reversal.
  - `realizedLogGrowth_single_timeReversePrices`: sign reversal of single-asset buy-and-hold
    realized log-growth over horizon $N$.
  - `dominance_reversal_timeReversePrices`: reversal of strict single-period return dominance
    between assets under time-reversal.
- **Window-size design optimization**:
  - `optimalWindowTerminalWealth` (`optimalWindowTerminalWealth_def`,
    `le_optimalWindowTerminalWealth`, `exists_optimalWindowTerminalWealth`): maximum terminal
    wealth over a nonempty finite candidate set of lookback window sizes.
  - `optimalWindowLogGrowth` (`optimalWindowLogGrowth_def`, `le_optimalWindowLogGrowth`,
    `exists_optimalWindowLogGrowth`, `optimalWindowLogGrowth_eq_log_optimalWindowTerminalWealth`,
    `exists_optimalWindow_joint`): maximum realized log-growth over candidate window sizes and
    joint attainment with terminal wealth.
- **Three-asset portfolio benchmarks and outperformance witnesses**:
  - `thirdUnitPortfolio` (`thirdUnitPortfolio_def`, `thirdUnitPortfolio_apply`,
    `thirdUnitPortfolio_mem_portfolioSimplex`): third standard basis portfolio
    $e_3 = [0, 0, 1]^T \in \mathcal{K}$.
  - `exists_threeAsset_slidingWindow_outperforms_classical`: joint non-vacuity of all standing
    assumptions on a three-asset, four-period market where the initial sliding-window optimizer
    matches `thirdUnitPortfolio`, adapts time-varyingly across stages, and strictly outperforms
    constant `thirdUnitPortfolio` in terminal wealth, realized log-growth, cumulative return, and
    realized Sharpe ratio.
  - `exists_threeAsset_bearMarket_slidingWindow_witness`: bear-market witness via
    `timeReversePrices` in which all three assets suffer net losses over the trading horizon
    (giving negative cumulative return and realized log-growth for constant `thirdUnitPortfolio`),
    while the sliding-window strategy with $M = 1$ achieves strictly positive cumulative return
    and realized log-growth.

## Source correspondence

Anchored to `MTNS22_freq_submitted_ver.tex` (`arXiv:2206.12148v1`):

- **Section 4.2, Example 1 & Section 4.2.1 (Three-Asset Portfolio & Sliding Window Comparison)**:
  `thirdUnitPortfolio`, `exists_threeAsset_slidingWindow_outperforms_classical`.
- **Section 4.2, Example 2 & Fig. 4 (Flipped Upside-Down Prices / Bear-Market Case)**:
  `timeReversePrices`, `one_add_realizedReturn_timeReversePrices`,
  `log_one_add_realizedReturn_timeReversePrices`, `realizedLogGrowth_single_timeReversePrices`,
  `dominance_reversal_timeReversePrices`, `exists_threeAsset_bearMarket_slidingWindow_witness`.
- **Section 4.2.1 & Section 5 (Optimal Window Sizes $M$ as a Design Variable)**:
  `optimalWindowTerminalWealth`, `le_optimalWindowTerminalWealth`,
  `exists_optimalWindowTerminalWealth`, `optimalWindowLogGrowth`, `le_optimalWindowLogGrowth`,
  `exists_optimalWindowLogGrowth`, `optimalWindowLogGrowth_eq_log_optimalWindowTerminalWealth`,
  `exists_optimalWindow_joint`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2206_12148

/-! ### Time-reversal bear-market transformation -/

section TimeReversal

/-- Time-reversed price trajectory $k \mapsto s_i(N - k)$ over horizon $N$, transforming an
upward-trending bull-market price path into a downward-trending bear-market path. -/
def timeReversePrices {m : ℕ} (s : Fin m → ℕ → ℝ) (N : ℕ) (i : Fin m) (k : ℕ) : ℝ :=
  s i (N - k)

/-- Definitional unfolding of `timeReversePrices`. -/
theorem timeReversePrices_def {m : ℕ} (s : Fin m → ℕ → ℝ) (N : ℕ) (i : Fin m) (k : ℕ) :
    timeReversePrices s N i k = s i (N - k) := rfl

/-- Pointwise evaluation formula for `timeReversePrices`. -/
@[simp, grind =]
lemma timeReversePrices_apply {m : ℕ} (s : Fin m → ℕ → ℝ) (N : ℕ) (i : Fin m) (k : ℕ) :
    timeReversePrices s N i k = s i (N - k) := rfl

/-- Strict positivity of `timeReversePrices s N i k` for all $k$ whenever $s_i(t) > 0$ for all
$t \le N$. -/
theorem timeReversePrices_pos {m : ℕ} {s : Fin m → ℕ → ℝ} {N : ℕ} {i : Fin m}
    (hs : ∀ t ≤ N, 0 < s i t) (k : ℕ) :
    0 < timeReversePrices s N i k := by
  rw [timeReversePrices_apply]
  exact hs (N - k) (Nat.sub_le N k)

/-- Time-reversal is an involution on stages $k \le N$. -/
theorem timeReversePrices_involutive {m : ℕ} (s : Fin m → ℕ → ℝ) {N : ℕ} (i : Fin m)
    {k : ℕ} (hk : k ≤ N) :
    timeReversePrices (timeReversePrices s N) N i k = s i k := by
  rw [timeReversePrices_apply, timeReversePrices_apply, Nat.sub_sub_self hk]

/-- Gross realized return under horizon time-reversal equals the reciprocal gross return at the
reflected stage $N - 1 - k$ for $k < N$. -/
theorem one_add_realizedReturn_timeReversePrices {m : ℕ} {s : Fin m → ℕ → ℝ} {N k : ℕ}
    (hk : k < N) {i : Fin m} (hs1 : s i (N - k) ≠ 0) (hs2 : s i (N - 1 - k) ≠ 0) :
    1 + realizedReturn (timeReversePrices s N) k i =
      (1 + realizedReturn s (N - 1 - k) i)⁻¹ := by
  have h1 : timeReversePrices s N i k ≠ 0 := by
    rw [timeReversePrices_apply]
    exact hs1
  rw [one_add_realizedReturn_eq_div h1, one_add_realizedReturn_eq_div hs2, inv_div,
    timeReversePrices_apply, timeReversePrices_apply]
  have hsub1 : N - (k + 1) = N - 1 - k := by omega
  have hsub2 : N - 1 - k + 1 = N - k := by omega
  rw [hsub1, hsub2]

/-- Per-period asset log-return under horizon time-reversal is the negation of the original
asset log-return at reflected stage $N - 1 - k$ for $k < N$. -/
theorem log_one_add_realizedReturn_timeReversePrices {m : ℕ} {s : Fin m → ℕ → ℝ} {N k : ℕ}
    (hk : k < N) {i : Fin m} (hs : ∀ t ≤ N, 0 < s i t) :
    Real.log (1 + realizedReturn (timeReversePrices s N) k i) =
      -Real.log (1 + realizedReturn s (N - 1 - k) i) := by
  have hs1 : s i (N - k) ≠ 0 := (hs (N - k) (Nat.sub_le N k)).ne'
  have hs2 : s i (N - 1 - k) ≠ 0 := (hs (N - 1 - k) (by omega)).ne'
  rw [one_add_realizedReturn_timeReversePrices hk hs1 hs2, Real.log_inv]

/-- Single-asset buy-and-hold realized log-growth over horizon $N$ negates under horizon
time-reversal when $V_0 > 0$ and all prices up to $N$ are strictly positive. -/
theorem realizedLogGrowth_single_timeReversePrices {m : ℕ} {V₀ : ℝ} (hV₀ : 0 < V₀)
    {s : Fin m → ℕ → ℝ} {N : ℕ} (i₀ : Fin m) (hs : ∀ i t, t ≤ N → 0 < s i t) :
    realizedLogGrowth
        (constAccountValue V₀ (Pi.single i₀ 1) (realizedReturn (timeReversePrices s N))) N =
      -realizedLogGrowth (constAccountValue V₀ (Pi.single i₀ 1) (realizedReturn s)) N := by
  rw [realizedLogGrowth_accountValue hV₀.ne', realizedLogGrowth_accountValue hV₀.ne']
  have hsum : ∀ X : ℕ → Fin m → ℝ,
      (∏ k ∈ Finset.range N, (1 + ∑ i, (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i * X k i)) =
        ∏ k ∈ Finset.Ico 0 N, (1 + X k i₀) := by
    intro X
    rw [Nat.Ico_zero_eq_range]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [Pi.single_apply]
  rw [hsum (realizedReturn (timeReversePrices s N)), hsum (realizedReturn s)]
  have hprod_rev :
      (∏ k ∈ Finset.Ico 0 N, (1 + realizedReturn (timeReversePrices s N) k i₀)) =
        s i₀ 0 / s i₀ N := by
    rw [prod_one_add_realizedReturn_eq_div
      (fun t _ _ ↦ timeReversePrices_pos (hs i₀) t) (Nat.zero_le N),
      timeReversePrices_apply, timeReversePrices_apply, Nat.sub_self, Nat.sub_zero]
  have hprod_orig :
      (∏ k ∈ Finset.Ico 0 N, (1 + realizedReturn s k i₀)) = s i₀ N / s i₀ 0 :=
    prod_one_add_realizedReturn_eq_div (fun t _ htN ↦ hs i₀ t htN) (Nat.zero_le N)
  rw [hprod_rev, hprod_orig, ← inv_div (s i₀ N) (s i₀ 0), Real.log_inv]

/-- Horizon time-reversal reverses strict single-period return dominance between any two assets
at stage $k < N$: asset $i$ beats $i_0$ in the original market at $N - 1 - k$ if and only if
$i_0$ beats $i$ in the time-reversed market at $k$. -/
theorem dominance_reversal_timeReversePrices {m : ℕ} {s : Fin m → ℕ → ℝ} {N k : ℕ}
    (hk : k < N) {i₀ i : Fin m} (hi₀ : ∀ t ≤ N, 0 < s i₀ t) (hi : ∀ t ≤ N, 0 < s i t) :
    realizedReturn s (N - 1 - k) i₀ < realizedReturn s (N - 1 - k) i ↔
      realizedReturn (timeReversePrices s N) k i <
        realizedReturn (timeReversePrices s N) k i₀ := by
  have hj1 : N - 1 - k ≤ N := by omega
  have hj2 : N - 1 - k + 1 ≤ N := by omega
  have hpos_i₀ : 0 < 1 + realizedReturn s (N - 1 - k) i₀ :=
    one_add_realizedReturn_pos (hi₀ _ hj1) (hi₀ _ hj2)
  have hpos_i : 0 < 1 + realizedReturn s (N - 1 - k) i :=
    one_add_realizedReturn_pos (hi _ hj1) (hi _ hj2)
  have hrev_i₀ : 1 + realizedReturn (timeReversePrices s N) k i₀ =
      (1 + realizedReturn s (N - 1 - k) i₀)⁻¹ :=
    one_add_realizedReturn_timeReversePrices hk
      (hi₀ (N - k) (Nat.sub_le N k)).ne' (hi₀ (N - 1 - k) hj1).ne'
  have hrev_i : 1 + realizedReturn (timeReversePrices s N) k i =
      (1 + realizedReturn s (N - 1 - k) i)⁻¹ :=
    one_add_realizedReturn_timeReversePrices hk
      (hi (N - k) (Nat.sub_le N k)).ne' (hi (N - 1 - k) hj1).ne'
  rw [← add_lt_add_iff_left 1, ← inv_lt_inv₀ hpos_i hpos_i₀, ← hrev_i, ← hrev_i₀,
    add_lt_add_iff_left]

end TimeReversal

/-! ### Window-size design optimization -/

section WindowSizeDesign

/-- Maximum terminal wealth over a nonempty finite candidate set `Ms` of lookback window sizes
starting at stage $k_0$ over an $N$-step trading horizon. -/
noncomputable def optimalWindowTerminalWealth {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    (Ms : Finset ℕ) (hMs : Ms.Nonempty) (k₀ N : ℕ) : ℝ :=
  Ms.sup' hMs fun M ↦ slidingWindowAccountValue V₀ s M k₀ N

/-- Definitional unfolding of `optimalWindowTerminalWealth`. -/
theorem optimalWindowTerminalWealth_def {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    (Ms : Finset ℕ) (hMs : Ms.Nonempty) (k₀ N : ℕ) :
    optimalWindowTerminalWealth V₀ s Ms hMs k₀ N =
      Ms.sup' hMs fun M ↦ slidingWindowAccountValue V₀ s M k₀ N := rfl

/-- Every candidate window size $M \in \mathcal{M}$ achieves terminal wealth at most
`optimalWindowTerminalWealth V₀ s Ms hMs k₀ N`. -/
theorem le_optimalWindowTerminalWealth {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    {Ms : Finset ℕ} (hMs : Ms.Nonempty) (k₀ N : ℕ) {M : ℕ} (hM : M ∈ Ms) :
    slidingWindowAccountValue V₀ s M k₀ N ≤
      optimalWindowTerminalWealth V₀ s Ms hMs k₀ N := by
  rw [optimalWindowTerminalWealth_def]
  exact Finset.le_sup' (fun M' ↦ slidingWindowAccountValue V₀ s M' k₀ N) hM

/-- Existence of an optimal window size $M^* \in \mathcal{M}$ attaining
`optimalWindowTerminalWealth`. -/
theorem exists_optimalWindowTerminalWealth {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    {Ms : Finset ℕ} (hMs : Ms.Nonempty) (k₀ N : ℕ) :
    ∃ MStar ∈ Ms,
      optimalWindowTerminalWealth V₀ s Ms hMs k₀ N =
        slidingWindowAccountValue V₀ s MStar k₀ N := by
  rw [optimalWindowTerminalWealth_def]
  obtain ⟨MStar, hMStar, heq⟩ :=
    Finset.exists_mem_eq_sup' hMs fun M ↦ slidingWindowAccountValue V₀ s M k₀ N
  exact ⟨MStar, hMStar, heq⟩

/-- Maximum realized logarithmic growth rate over a nonempty finite candidate set `Ms` of
lookback window sizes starting at stage $k_0$ over an $N$-step trading horizon. -/
noncomputable def optimalWindowLogGrowth {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    (Ms : Finset ℕ) (hMs : Ms.Nonempty) (k₀ N : ℕ) : ℝ :=
  Ms.sup' hMs fun M ↦ realizedLogGrowth (slidingWindowAccountValue V₀ s M k₀) N

/-- Definitional unfolding of `optimalWindowLogGrowth`. -/
theorem optimalWindowLogGrowth_def {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    (Ms : Finset ℕ) (hMs : Ms.Nonempty) (k₀ N : ℕ) :
    optimalWindowLogGrowth V₀ s Ms hMs k₀ N =
      Ms.sup' hMs fun M ↦ realizedLogGrowth (slidingWindowAccountValue V₀ s M k₀) N := rfl

/-- Every candidate window size $M \in \mathcal{M}$ achieves realized log-growth at most
`optimalWindowLogGrowth V₀ s Ms hMs k₀ N`. -/
theorem le_optimalWindowLogGrowth {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    {Ms : Finset ℕ} (hMs : Ms.Nonempty) (k₀ N : ℕ) {M : ℕ} (hM : M ∈ Ms) :
    realizedLogGrowth (slidingWindowAccountValue V₀ s M k₀) N ≤
      optimalWindowLogGrowth V₀ s Ms hMs k₀ N := by
  rw [optimalWindowLogGrowth_def]
  exact Finset.le_sup' (fun M' ↦ realizedLogGrowth (slidingWindowAccountValue V₀ s M' k₀) N) hM

/-- Existence of an optimal window size $M^* \in \mathcal{M}$ attaining
`optimalWindowLogGrowth`. -/
theorem exists_optimalWindowLogGrowth {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    {Ms : Finset ℕ} (hMs : Ms.Nonempty) (k₀ N : ℕ) :
    ∃ MStar ∈ Ms,
      optimalWindowLogGrowth V₀ s Ms hMs k₀ N =
        realizedLogGrowth (slidingWindowAccountValue V₀ s MStar k₀) N := by
  rw [optimalWindowLogGrowth_def]
  obtain ⟨MStar, hMStar, heq⟩ :=
    Finset.exists_mem_eq_sup' hMs fun M ↦
      realizedLogGrowth (slidingWindowAccountValue V₀ s M k₀) N
  exact ⟨MStar, hMStar, heq⟩

/-- For admissible candidate window sizes $0 < M \le k_0$ and strictly positive prices, the
optimal realized log-growth over `Ms` equals $\log(V^*(N) / V_0)$ where $V^*(N)$ is the
optimal terminal wealth over `Ms`. -/
theorem optimalWindowLogGrowth_eq_log_optimalWindowTerminalWealth {m : ℕ} (hm : 0 < m)
    {V₀ : ℝ} (hV₀ : 0 < V₀) (s : Fin m → ℕ → ℝ) {Ms : Finset ℕ} (hMs : Ms.Nonempty)
    (k₀ N : ℕ) (hWindow : ∀ M ∈ Ms, 0 < M ∧ M ≤ k₀)
    (hs : ∀ i t, t ≤ k₀ + N → 0 < s i t) :
    optimalWindowLogGrowth V₀ s Ms hMs k₀ N =
      Real.log (optimalWindowTerminalWealth V₀ s Ms hMs k₀ N / V₀) := by
  have hlog_M : ∀ M ∈ Ms,
      realizedLogGrowth (slidingWindowAccountValue V₀ s M k₀) N =
        Real.log (slidingWindowAccountValue V₀ s M k₀ N / V₀) := fun M _ ↦ by
    rw [realizedLogGrowth_apply, slidingWindowAccountValue_zero]
  refine le_antisymm ?_ ?_
  · rw [optimalWindowLogGrowth_def, Finset.sup'_le_iff]
    intro M hM
    have hVpos : 0 < slidingWindowAccountValue V₀ s M k₀ N :=
      slidingWindowAccountValue_pos hm hV₀ s (hWindow M hM).1 (hWindow M hM).2 hs
    rw [hlog_M M hM]
    exact Real.log_le_log (div_pos hVpos hV₀)
      (div_le_div_of_nonneg_right (le_optimalWindowTerminalWealth V₀ s hMs k₀ N hM) hV₀.le)
  · obtain ⟨MStar, hMStar, heq⟩ := exists_optimalWindowTerminalWealth V₀ s hMs k₀ N
    rw [heq, ← hlog_M MStar hMStar]
    exact le_optimalWindowLogGrowth V₀ s hMs k₀ N hMStar

/-- Joint window-size optimality: under admissible candidate window sizes $0 < M \le k_0$ and
strictly positive prices, there exists a single design window $M^* \in \mathcal{M}$ simultaneously
maximizing terminal wealth and realized log-growth. -/
theorem exists_optimalWindow_joint {m : ℕ} (hm : 0 < m) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (s : Fin m → ℕ → ℝ) {Ms : Finset ℕ} (hMs : Ms.Nonempty) (k₀ N : ℕ)
    (hWindow : ∀ M ∈ Ms, 0 < M ∧ M ≤ k₀) (hs : ∀ i t, t ≤ k₀ + N → 0 < s i t) :
    ∃ MStar ∈ Ms,
      optimalWindowTerminalWealth V₀ s Ms hMs k₀ N =
        slidingWindowAccountValue V₀ s MStar k₀ N ∧
      optimalWindowLogGrowth V₀ s Ms hMs k₀ N =
        realizedLogGrowth (slidingWindowAccountValue V₀ s MStar k₀) N := by
  obtain ⟨MStar, hMStar, hwealth⟩ := exists_optimalWindowTerminalWealth V₀ s hMs k₀ N
  refine ⟨MStar, hMStar, hwealth, ?_⟩
  rw [optimalWindowLogGrowth_eq_log_optimalWindowTerminalWealth hm hV₀ s hMs k₀ N hWindow hs,
    hwealth, realizedLogGrowth_apply, slidingWindowAccountValue_zero]

end WindowSizeDesign

/-! ### Three-asset portfolio benchmarks and outperformance witnesses -/

section ThreeAssetBenchmarks

/-- Third standard unit portfolio $e_3 = [0, 0, 1]^T \in \mathbb{R}^3$ allocating $100\%$ of
capital to the third asset. -/
noncomputable def thirdUnitPortfolio : Fin 3 → ℝ := Pi.single 2 1

/-- Definitional unfolding of `thirdUnitPortfolio`. -/
theorem thirdUnitPortfolio_def :
    thirdUnitPortfolio = (Pi.single 2 1 : Fin 3 → ℝ) := rfl

/-- Pointwise evaluation formula for `thirdUnitPortfolio`. -/
@[simp, grind =]
lemma thirdUnitPortfolio_apply (i : Fin 3) :
    thirdUnitPortfolio i = (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) i := rfl

/-- The benchmark portfolio `thirdUnitPortfolio` belongs to `portfolioSimplex 3`. -/
theorem thirdUnitPortfolio_mem_portfolioSimplex :
    thirdUnitPortfolio ∈ portfolioSimplex 3 := by
  rw [thirdUnitPortfolio_def, mem_portfolioSimplex_iff]
  refine ⟨fun i ↦ ?_, by simp⟩
  fin_cases i <;> simp

private lemma slidingWindowWeight_one_eq_pi_single {m : ℕ} (hm : 0 < m)
    (s : Fin m → ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t)
    {i₀ : Fin m} (hstrict : ∀ i ≠ i₀, realizedReturn s (k - 1) i < realizedReturn s (k - 1) i₀) :
    slidingWindowWeight s 1 k = Pi.single i₀ 1 := by
  refine eq_pi_single_of_isMaxOn_of_strict_window_dom s Nat.one_pos hk hs
    (fun j hj i ↦ ?_) (fun i hi ↦ ⟨k - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hstrict i hi⟩)
    (slidingWindowWeight_mem_portfolioSimplex hm s 1 k)
    (isMaxOn_slidingWindowWeight hm s Nat.one_pos hk hs)
  have hj_eq : j = k - 1 := by
    rw [Finset.mem_Ico] at hj
    omega
  subst hj_eq
  by_cases hi : i = i₀
  · subst hi; exact le_rfl
  · exact (hstrict i hi).le

private def bullBenchmarkPrices (i : Fin 3) (t : ℕ) : ℝ :=
  match i.1, t with
  | 0, 0 => 1
  | 0, 1 => 1
  | 0, 2 => 1
  | 0, 3 => 3
  | 0, 4 => 6
  | 0, 5 => 6
  | 0, _ => 6
  | 1, 0 => 1
  | 1, 1 => 1
  | 1, 2 => 1
  | 1, 3 => 2
  | 1, 4 => 6
  | 1, 5 => 12
  | 1, _ => 24
  | _, 0 => 1
  | _, 1 => 1
  | _, 2 => 2
  | _, 3 => 2
  | _, 4 => 2
  | _, 5 => 2
  | _, _ => 4

private lemma bullBenchmarkPrices_pos (i : Fin 3) (t : ℕ) : 0 < bullBenchmarkPrices i t := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rcases t with _ | _ | _ | _ | _ | _ | t <;>
    norm_num [bullBenchmarkPrices]

private lemma bullBenchmarkPrices_bounds (t : ℕ) (i : Fin 3) :
    -(1 / 2 : ℝ) ≤ realizedReturn bullBenchmarkPrices t i ∧
      realizedReturn bullBenchmarkPrices t i ≤ 2 := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rcases t with _ | _ | _ | _ | _ | _ | t <;>
    norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]

/-- Joint non-vacuity and outperformance witness on a three-asset, four-period market ($V_0 = 1$,
$r_f = 0$, $M = 1$, $k_0 = 2$): all standing positivity and return-interval assumptions hold
jointly, the initial window optimizer equals `thirdUnitPortfolio` ($e_3 = [0, 0, 1]^T$), the
sliding-window weights vary across stages, and the sliding-window strategy strictly outperforms
constant `thirdUnitPortfolio` in terminal wealth, realized log-growth, cumulative return, and
realized Sharpe ratio. -/
theorem exists_threeAsset_slidingWindow_outperforms_classical :
    ∃ (s : Fin 3 → ℕ → ℝ) (xMin xMax : Fin 3 → ℝ),
      (∀ i, -1 < xMin i) ∧
      (∀ i t, 0 < s i t) ∧
      (∀ t i, xMin i ≤ realizedReturn s t i ∧ realizedReturn s t i ≤ xMax i) ∧
      slidingWindowWeight s 1 2 = thirdUnitPortfolio ∧
      slidingWindowStrategy s 1 2 0 ≠ slidingWindowStrategy s 1 2 1 ∧
      constAccountValue 1 thirdUnitPortfolio (fun t ↦ realizedReturn s (2 + t)) 4 <
        slidingWindowAccountValue 1 s 1 2 4 ∧
      realizedLogGrowth
          (constAccountValue 1 thirdUnitPortfolio (fun t ↦ realizedReturn s (2 + t))) 4 <
        realizedLogGrowth (slidingWindowAccountValue 1 s 1 2) 4 ∧
      cumulativeReturn
          (constAccountValue 1 thirdUnitPortfolio (fun t ↦ realizedReturn s (2 + t))) 4 <
        cumulativeReturn (slidingWindowAccountValue 1 s 1 2) 4 ∧
      realizedSharpeRatio
          (constAccountValue 1 thirdUnitPortfolio (fun t ↦ realizedReturn s (2 + t))) 0 4 <
        realizedSharpeRatio (slidingWindowAccountValue 1 s 1 2) 0 4 := by
  refine ⟨bullBenchmarkPrices, fun _ ↦ -(1 / 2), fun _ ↦ 2,
    fun _ ↦ by norm_num, bullBenchmarkPrices_pos, bullBenchmarkPrices_bounds, ?_⟩
  have hpos : ∀ k, ∀ i t, t ≤ k → 0 < bullBenchmarkPrices i t :=
    fun _ i t _ ↦ bullBenchmarkPrices_pos i t
  have hw2 : slidingWindowWeight bullBenchmarkPrices 1 2 = thirdUnitPortfolio := by
    rw [thirdUnitPortfolio_def]
    refine slidingWindowWeight_one_eq_pi_single (by decide) bullBenchmarkPrices
      (by decide) (hpos 2) fun i hi ↦ ?_
    fin_cases i
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
    · exact (hi rfl).elim
  have hw3 : slidingWindowWeight bullBenchmarkPrices 1 3 = Pi.single 0 1 := by
    refine slidingWindowWeight_one_eq_pi_single (by decide) bullBenchmarkPrices
      (by decide) (hpos 3) fun i hi ↦ ?_
    fin_cases i
    · exact (hi rfl).elim
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
  have hw4 : slidingWindowWeight bullBenchmarkPrices 1 4 = Pi.single 1 1 := by
    refine slidingWindowWeight_one_eq_pi_single (by decide) bullBenchmarkPrices
      (by decide) (hpos 4) fun i hi ↦ ?_
    fin_cases i
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
    · exact (hi rfl).elim
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
  have hw5 : slidingWindowWeight bullBenchmarkPrices 1 5 = Pi.single 1 1 := by
    refine slidingWindowWeight_one_eq_pi_single (by decide) bullBenchmarkPrices
      (by decide) (hpos 5) fun i hi ↦ ?_
    fin_cases i
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
    · exact (hi rfl).elim
    · norm_num [realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
  have htv : slidingWindowStrategy bullBenchmarkPrices 1 2 0 ≠
      slidingWindowStrategy bullBenchmarkPrices 1 2 1 := by
    rw [slidingWindowStrategy_apply, slidingWindowStrategy_apply, hw2, hw3, thirdUnitPortfolio_def]
    intro heq
    have h0 := congrFun heq 0
    norm_num at h0
  let Vcl := constAccountValue 1 thirdUnitPortfolio
    (fun t ↦ realizedReturn bullBenchmarkPrices (2 + t))
  let Vsw := slidingWindowAccountValue 1 bullBenchmarkPrices 1 2
  have hVcl_val : Vcl 4 = 2 := by
    change constAccountValue 1 thirdUnitPortfolio
      (fun t ↦ realizedReturn bullBenchmarkPrices (2 + t)) 4 = 2
    simp only [accountValue_succ, accountValue_zero, thirdUnitPortfolio_def,
      Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
      bullBenchmarkPrices]
    norm_num
  have hVsw_val : Vsw 4 = 8 := by
    change slidingWindowAccountValue 1 bullBenchmarkPrices 1 2 4 = 8
    simp only [slidingWindowAccountValue_succ, slidingWindowAccountValue_zero,
      slidingWindowStrategy_apply, hw2, hw3, hw4, hw5, thirdUnitPortfolio_def,
      Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
      bullBenchmarkPrices]
    norm_num
  have hVcl_pos : ∀ k, 0 < Vcl k := fun k ↦ by
    refine accountValue_pos one_pos fun t _ ↦
      one_add_dotProduct_pos thirdUnitPortfolio_mem_portfolioSimplex fun i ↦
        neg_one_lt_realizedReturn (bullBenchmarkPrices_pos i _) (bullBenchmarkPrices_pos i _)
  have hVsw_pos : ∀ k, 0 < Vsw k := fun k ↦
    slidingWindowAccountValue_pos (by decide) one_pos bullBenchmarkPrices
      (by decide) (by decide) (fun i t _ ↦ bullBenchmarkPrices_pos i t)
  have hRcl : ∀ t < 4, portfolioRealizedReturn Vcl t = if t = 3 then 1 else 0 := fun t ht ↦ by
    rw [portfolioRealizedReturn_accountValue (hVcl_pos t).ne']
    interval_cases t <;>
    · simp only [thirdUnitPortfolio_def, Fin.sum_univ_three, Pi.single_apply,
        realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
      norm_num
  have hRsw : ∀ t < 4, portfolioRealizedReturn Vsw t = if t = 0 then 0 else 1 := fun t ht ↦ by
    change portfolioRealizedReturn
      (accountValue 1 (slidingWindowStrategy bullBenchmarkPrices 1 2)
        (fun u ↦ realizedReturn bullBenchmarkPrices (2 + u))) t = _
    rw [portfolioRealizedReturn_accountValue (hVsw_pos t).ne', slidingWindowStrategy_apply]
    interval_cases t
    · rw [hw2, thirdUnitPortfolio_def]
      simp [Pi.single_apply, realizedReturn_apply, stockReturn_apply, bullBenchmarkPrices]
    · rw [hw3]
      simp only [Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
        bullBenchmarkPrices]
      norm_num
    · rw [hw4]
      simp only [Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
        bullBenchmarkPrices]
      norm_num
    · rw [hw5]
      simp only [Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
        bullBenchmarkPrices]
      norm_num
  have hsq4 : Real.sqrt 4 = 2 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hSRcl : realizedSharpeRatio Vcl 0 4 = 1 / 2 := by
    have hmean : sampleMeanReturn (portfolioRealizedReturn Vcl) 4 = 1 / 4 := by
      rw [sampleMeanReturn_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, hRcl 0 (by decide), hRcl 1 (by decide),
        hRcl 2 (by decide), hRcl 3 (by decide)]
      norm_num
    have hstd : sampleStdReturn (excessReturn Vcl 0) 4 = 1 / 2 := by
      rw [sampleStdReturn_apply]
      have hmean_ex : sampleMeanReturn (excessReturn Vcl 0) 4 = 1 / 4 := by
        simpa [excessReturn_apply] using hmean
      rw [hmean_ex, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, excessReturn_apply, excessReturn_apply, excessReturn_apply,
        excessReturn_apply, hRcl 0 (by decide), hRcl 1 (by decide), hRcl 2 (by decide),
        hRcl 3 (by decide)]
      norm_num
      rw [hsq4]
      norm_num
    rw [realizedSharpeRatio_apply, hmean, hstd]
    norm_num
  have hSRsw : realizedSharpeRatio Vsw 0 4 = 3 / 2 := by
    have hmean : sampleMeanReturn (portfolioRealizedReturn Vsw) 4 = 3 / 4 := by
      rw [sampleMeanReturn_apply, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, hRsw 0 (by decide), hRsw 1 (by decide),
        hRsw 2 (by decide), hRsw 3 (by decide)]
      norm_num
    have hstd : sampleStdReturn (excessReturn Vsw 0) 4 = 1 / 2 := by
      rw [sampleStdReturn_apply]
      have hmean_ex : sampleMeanReturn (excessReturn Vsw 0) 4 = 3 / 4 := by
        simpa [excessReturn_apply] using hmean
      rw [hmean_ex, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one, excessReturn_apply, excessReturn_apply, excessReturn_apply,
        excessReturn_apply, hRsw 0 (by decide), hRsw 1 (by decide), hRsw 2 (by decide),
        hRsw 3 (by decide)]
      norm_num
      rw [hsq4]
      norm_num
    rw [realizedSharpeRatio_apply, hmean, hstd]
    norm_num
  have hVcl0 : Vcl 0 = 1 := accountValue_zero _ _ _
  have hVsw0 : Vsw 0 = 1 := slidingWindowAccountValue_zero _ _ _ _
  refine ⟨hw2, htv, ?_, ?_, ?_, ?_⟩
  · change Vcl 4 < Vsw 4
    linarith [hVcl_val, hVsw_val]
  · change realizedLogGrowth Vcl 4 < realizedLogGrowth Vsw 4
    rw [realizedLogGrowth_apply, realizedLogGrowth_apply, hVcl0, hVsw0, hVcl_val, hVsw_val,
      div_one, div_one]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · change cumulativeReturn Vcl 4 < cumulativeReturn Vsw 4
    rw [cumulativeReturn_apply, cumulativeReturn_apply, hVcl0, hVsw0, hVcl_val, hVsw_val]
    norm_num
  · change realizedSharpeRatio Vcl 0 4 < realizedSharpeRatio Vsw 0 4
    linarith [hSRcl, hSRsw]

private noncomputable def bearTargetPrices (i : Fin 3) (t : ℕ) : ℝ :=
  match i.1, t with
  | 0, 0 => 3
  | 0, 1 => 4
  | 0, 2 => 4
  | 0, 3 => 6
  | 0, 4 => 15 / 2
  | 0, 5 => 15 / 4
  | 0, _ => 3
  | 1, 0 => 9
  | 1, 1 => 12
  | 1, 2 => 12
  | 1, 3 => 4
  | 1, 4 => 6
  | 1, 5 => 15 / 2
  | 1, _ => 9
  | _, 0 => 5
  | _, 1 => 32 / 5
  | _, 2 => 8
  | _, 3 => 10
  | _, 4 => 5
  | _, 5 => 5
  | _, _ => 5

private noncomputable def bearSourcePrices (i : Fin 3) (t : ℕ) : ℝ :=
  if t ≤ 6 then bearTargetPrices i (6 - t) else bearTargetPrices i 0

private lemma bearTargetPrices_pos (i : Fin 3) (t : ℕ) : 0 < bearTargetPrices i t := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rcases t with _ | _ | _ | _ | _ | _ | t <;>
    norm_num [bearTargetPrices]

private lemma bearSourcePrices_pos (i : Fin 3) (t : ℕ) : 0 < bearSourcePrices i t := by
  rw [bearSourcePrices]
  split_ifs
  · exact bearTargetPrices_pos i (6 - t)
  · exact bearTargetPrices_pos i 0

private lemma timeReversePrices_bearSourcePrices :
    timeReversePrices bearSourcePrices 6 = bearTargetPrices := by
  ext i k
  rw [timeReversePrices_apply, bearSourcePrices]
  split_ifs with h
  · by_cases hk : k ≤ 6
    · rw [Nat.sub_sub_self hk]
    · have h6k : 6 - k = 0 := by omega
      rw [h6k]
      rcases i with ⟨i, hi⟩
      interval_cases i <;> rcases k with _ | _ | _ | _ | _ | _ | k <;>
        first | omega | norm_num [bearTargetPrices]
  · exact absurd (Nat.sub_le 6 k) h

private lemma bearTargetPrices_bounds (t : ℕ) (i : Fin 3) :
    -(3 / 4 : ℝ) ≤ realizedReturn bearTargetPrices t i ∧
      realizedReturn bearTargetPrices t i ≤ 1 / 2 := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;> rcases t with _ | _ | _ | _ | _ | _ | t <;>
    norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]

/-- Bear-market outperformance witness via horizon time-reversal: on a three-asset trajectory
obtained via `timeReversePrices`, every asset suffers a net price drop over the four-stage
trading horizon (`s i 6 < s i 2`) and constant buy-and-hold `thirdUnitPortfolio` suffers strictly
negative cumulative return and realized log-growth, yet the sliding-window strategy with $M = 1$
achieves strictly positive cumulative return and realized log-growth. -/
theorem exists_threeAsset_bearMarket_slidingWindow_witness :
    ∃ (sOrig : Fin 3 → ℕ → ℝ) (xMin xMax : Fin 3 → ℝ),
      let s := timeReversePrices sOrig 6
      (∀ i, -1 < xMin i) ∧
      (∀ i t, 0 < sOrig i t) ∧
      (∀ i t, 0 < s i t) ∧
      (∀ t i, xMin i ≤ realizedReturn s t i ∧ realizedReturn s t i ≤ xMax i) ∧
      (∀ i : Fin 3, s i 6 < s i 2) ∧
      slidingWindowWeight s 1 2 = thirdUnitPortfolio ∧
      cumulativeReturn
          (constAccountValue 1 thirdUnitPortfolio (fun t ↦ realizedReturn s (2 + t))) 4 < 0 ∧
      realizedLogGrowth
          (constAccountValue 1 thirdUnitPortfolio (fun t ↦ realizedReturn s (2 + t))) 4 < 0 ∧
      0 < cumulativeReturn (slidingWindowAccountValue 1 s 1 2) 4 ∧
      0 < realizedLogGrowth (slidingWindowAccountValue 1 s 1 2) 4 := by
  refine ⟨bearSourcePrices, fun _ ↦ -(3 / 4), fun _ ↦ 1 / 2, ?_⟩
  dsimp only
  rw [timeReversePrices_bearSourcePrices]
  refine ⟨fun _ ↦ by norm_num, bearSourcePrices_pos, bearTargetPrices_pos,
    bearTargetPrices_bounds, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [bearTargetPrices]
  have hpos : ∀ k, ∀ i t, t ≤ k → 0 < bearTargetPrices i t :=
    fun _ i t _ ↦ bearTargetPrices_pos i t
  have hw2 : slidingWindowWeight bearTargetPrices 1 2 = thirdUnitPortfolio := by
    rw [thirdUnitPortfolio_def]
    refine slidingWindowWeight_one_eq_pi_single (by decide) bearTargetPrices
      (by decide) (hpos 2) fun i hi ↦ ?_
    fin_cases i
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
    · exact (hi rfl).elim
  have hw3 : slidingWindowWeight bearTargetPrices 1 3 = Pi.single 0 1 := by
    refine slidingWindowWeight_one_eq_pi_single (by decide) bearTargetPrices
      (by decide) (hpos 3) fun i hi ↦ ?_
    fin_cases i
    · exact (hi rfl).elim
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
  have hw4 : slidingWindowWeight bearTargetPrices 1 4 = Pi.single 1 1 := by
    refine slidingWindowWeight_one_eq_pi_single (by decide) bearTargetPrices
      (by decide) (hpos 4) fun i hi ↦ ?_
    fin_cases i
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
    · exact (hi rfl).elim
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
  have hw5 : slidingWindowWeight bearTargetPrices 1 5 = Pi.single 1 1 := by
    refine slidingWindowWeight_one_eq_pi_single (by decide) bearTargetPrices
      (by decide) (hpos 5) fun i hi ↦ ?_
    fin_cases i
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
    · exact (hi rfl).elim
    · norm_num [realizedReturn_apply, stockReturn_apply, bearTargetPrices]
  let Vcl := constAccountValue 1 thirdUnitPortfolio
    (fun t ↦ realizedReturn bearTargetPrices (2 + t))
  let Vsw := slidingWindowAccountValue 1 bearTargetPrices 1 2
  have hVcl_val : Vcl 4 = 5 / 8 := by
    change constAccountValue 1 thirdUnitPortfolio
      (fun t ↦ realizedReturn bearTargetPrices (2 + t)) 4 = 5 / 8
    simp only [accountValue_succ, accountValue_zero, thirdUnitPortfolio_def,
      Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
      bearTargetPrices]
    norm_num
  have hVsw_val : Vsw 4 = 75 / 32 := by
    change slidingWindowAccountValue 1 bearTargetPrices 1 2 4 = 75 / 32
    simp only [slidingWindowAccountValue_succ, slidingWindowAccountValue_zero,
      slidingWindowStrategy_apply, hw2, hw3, hw4, hw5, thirdUnitPortfolio_def,
      Fin.sum_univ_three, Pi.single_apply, realizedReturn_apply, stockReturn_apply,
      bearTargetPrices]
    norm_num
  have hVcl0 : Vcl 0 = 1 := accountValue_zero _ _ _
  have hVsw0 : Vsw 0 = 1 := slidingWindowAccountValue_zero _ _ _ _
  refine ⟨hw2, ?_, ?_, ?_, ?_⟩
  · change cumulativeReturn Vcl 4 < 0
    rw [cumulativeReturn_apply, hVcl0, hVcl_val]
    norm_num
  · change realizedLogGrowth Vcl 4 < 0
    rw [realizedLogGrowth_apply, hVcl0, hVcl_val, div_one]
    exact Real.log_neg (by norm_num) (by norm_num)
  · change 0 < cumulativeReturn Vsw 4
    rw [cumulativeReturn_apply, hVsw0, hVsw_val]
    norm_num
  · change 0 < realizedLogGrowth Vsw 4
    rw [realizedLogGrowth_apply, hVsw0, hVsw_val, div_one]
    exact Real.log_pos (by norm_num)

end ThreeAssetBenchmarks

end Papers.arxiv_2206_12148
