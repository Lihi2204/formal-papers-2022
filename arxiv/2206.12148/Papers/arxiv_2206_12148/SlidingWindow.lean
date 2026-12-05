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

/-!
# Sliding Window Algorithm for Data-Driven Log-Optimal Portfolios

This module formalizes Section 3 (Sliding Window Algorithm, Eq. (2), and Algorithm 1) of
Pei-Ting Wang and Chung-Han Hsieh, *"On Data-Driven Log-Optimal Portfolio: A Sliding Window
Approach"*, `arXiv:2206.12148v1` (2022), under standard Lean axioms.

## Main declarations

- **Realized multi-asset return process**: `realizedReturn`, `realizedReturn_def`,
  `realizedReturn_apply`, `one_add_realizedReturn_eq_div`, `one_add_realizedReturn_pos`,
  `neg_one_lt_realizedReturn`, and telescoping return product
  `prod_one_add_realizedReturn_eq_div`.
- **Sliding window empirical objective & optimization**: `slidingWindowObjective`,
  `slidingWindowObjective_def`, `slidingWindowObjective_apply`,
  `slidingWindowObjective_eq_discreteExpectedLogGrowth`, `concaveOn_slidingWindowObjective`,
  `continuousOn_slidingWindowObjective`, `exists_isMaxOn_slidingWindowObjective`, canonical
  optimizer `slidingWindowWeight` (`slidingWindowWeight_def`, `slidingWindowWeight_spec`,
  `slidingWindowWeight_mem_portfolioSimplex`, `isMaxOn_slidingWindowWeight`,
  `isMaxOn_slidingWindowObjective_iff_kkt`, `slidingWindowWeight_kkt`,
  `slidingWindowWeight_kkt_eq_of_pos`), and uniqueness under window separation
  (`eq_of_isMaxOn_slidingWindowObjective`).
- **Single-asset window dominance**: vertex optimality under weak window dominance
  (`isMaxOn_pi_single_of_window_dom`) and unique vertex optimality under strict window dominance
  (`eq_pi_single_of_isMaxOn_of_strict_window_dom`).
- **Sliding window trading strategy & account trajectory**: `slidingWindowStrategy`
  (`slidingWindowStrategy_def`, `slidingWindowStrategy_apply`,
  `slidingWindowStrategy_mem_portfolioSimplex`), `slidingWindowAccountValue`
  (`slidingWindowAccountValue_def`, `slidingWindowAccountValue_zero`,
  `slidingWindowAccountValue_succ`, `slidingWindowAccountValue_pos`,
  `constAccountValue_le_slidingWindow_at_step`,
  `slidingWindowAccountValue_eq_mul_compoundedPortfolioWealth`), and non-vacuity benchmark
  `slidingWindowAccountValue_geometricBenchmark`.

## Source correspondence

Anchored to `MTNS22_freq_submitted_ver.tex` (`arXiv:2206.12148v1`):

- **Section 3, Eq. (2) (Realized returns)**: `realizedReturn`, `one_add_realizedReturn_eq_div`,
  `one_add_realizedReturn_pos`, `neg_one_lt_realizedReturn`, `prod_one_add_realizedReturn_eq_div`.
- **Section 3, Algorithm 1 (Sliding Window Algorithm)**: `slidingWindowObjective`,
  `slidingWindowObjective_eq_discreteExpectedLogGrowth`, `concaveOn_slidingWindowObjective`,
  `continuousOn_slidingWindowObjective`, `exists_isMaxOn_slidingWindowObjective`,
  `slidingWindowWeight`, `slidingWindowWeight_spec`, `slidingWindowWeight_mem_portfolioSimplex`,
  `isMaxOn_slidingWindowWeight`, `isMaxOn_slidingWindowObjective_iff_kkt`,
  `slidingWindowWeight_kkt`, `slidingWindowWeight_kkt_eq_of_pos`,
  `eq_of_isMaxOn_slidingWindowObjective`, `isMaxOn_pi_single_of_window_dom`,
  `eq_pi_single_of_isMaxOn_of_strict_window_dom`, `slidingWindowStrategy`,
  `slidingWindowAccountValue`, `slidingWindowAccountValue_pos`,
  `constAccountValue_le_slidingWindow_at_step`,
  `slidingWindowAccountValue_eq_mul_compoundedPortfolioWealth`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2206_12148

/-! ### Realized multi-asset return process -/

section RealizedReturns

/-- Realized simple return $(s_i(k + 1) - s_i(k)) / s_i(k)$ of asset $i$ at stage $k$ for a
multi-asset price process $s : \mathrm{Fin}\,m \to \mathbb{N} \to \mathbb{R}$. -/
noncomputable def realizedReturn {m : ℕ} (s : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m) : ℝ :=
  stockReturn (s i) k

/-- Definitional unfolding of `realizedReturn`. -/
theorem realizedReturn_def {m : ℕ} (s : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m) :
    realizedReturn s k i = stockReturn (s i) k := rfl

/-- Pointwise evaluation formula for `realizedReturn`. -/
@[simp, grind =]
lemma realizedReturn_apply {m : ℕ} (s : Fin m → ℕ → ℝ) (k : ℕ) (i : Fin m) :
    realizedReturn s k i = stockReturn (s i) k := rfl

/-- Gross realized return identity $1 + x_i(k) = s_i(k + 1) / s_i(k)$ whenever
$s_i(k) \neq 0$. -/
theorem one_add_realizedReturn_eq_div {m : ℕ} {s : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}
    (hs : s i k ≠ 0) :
    1 + realizedReturn s k i = s i (k + 1) / s i k :=
  one_add_stockReturn_eq_div hs

/-- Strictly positive prices $s_i(k) > 0$ and $s_i(k + 1) > 0$ imply strictly positive gross
realized return $1 + x_i(k) > 0$. -/
theorem one_add_realizedReturn_pos {m : ℕ} {s : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}
    (hsk : 0 < s i k) (hsk1 : 0 < s i (k + 1)) :
    0 < 1 + realizedReturn s k i :=
  one_add_stockReturn_pos hsk hsk1

/-- Strictly positive prices imply $x_i(k) > -1$ for the realized asset return. -/
theorem neg_one_lt_realizedReturn {m : ℕ} {s : Fin m → ℕ → ℝ} {k : ℕ} {i : Fin m}
    (hsk : 0 < s i k) (hsk1 : 0 < s i (k + 1)) :
    -1 < realizedReturn s k i :=
  neg_one_lt_stockReturn hsk hsk1

/-- Telescoping product of gross realized returns over $[a, b)$ equals $s_i(b) / s_i(a)$ when
$a \le b$ and $s_i(t) > 0$ for all $a \le t \le b$. -/
theorem prod_one_add_realizedReturn_eq_div {m : ℕ} {s : Fin m → ℕ → ℝ} {i : Fin m} {a b : ℕ}
    (hs : ∀ t, a ≤ t → t ≤ b → 0 < s i t) (hab : a ≤ b) :
    (∏ j ∈ Finset.Ico a b, (1 + realizedReturn s j i)) = s i b / s i a := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp [div_self (hs a le_rfl le_rfl).ne']
  | succ b hab ih =>
    rw [Finset.prod_Ico_succ_top hab,
      ih (fun t hat htb ↦ hs t hat (htb.trans (Nat.le_succ b))),
      one_add_realizedReturn_eq_div (hs b hab (Nat.le_succ b)).ne']
    have ha : s i a ≠ 0 := (hs a le_rfl (hab.trans (Nat.le_succ b))).ne'
    have hb : s i b ≠ 0 := (hs b hab (Nat.le_succ b)).ne'
    field_simp

end RealizedReturns

/-! ### Sliding window empirical objective and optimization -/

section SlidingWindowOptimization

/-- Empirical log-growth objective over the $M$-period lookback window $[k - M, k)$ at stage $k$:
$\frac{1}{M} \sum_{j = k - M}^{k - 1} \log(1 + K^T x(j))$. -/
noncomputable def slidingWindowObjective {m : ℕ} (s : Fin m → ℕ → ℝ) (M k : ℕ)
    (K : Fin m → ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ∑ j ∈ Finset.Ico (k - M) k, Real.log (1 + ∑ i, K i * realizedReturn s j i)

/-- Definitional unfolding of `slidingWindowObjective`. -/
theorem slidingWindowObjective_def {m : ℕ} (s : Fin m → ℕ → ℝ) (M k : ℕ) (K : Fin m → ℝ) :
    slidingWindowObjective s M k K =
      (1 / (M : ℝ)) *
        ∑ j ∈ Finset.Ico (k - M) k, Real.log (1 + ∑ i, K i * realizedReturn s j i) := rfl

/-- Pointwise evaluation formula for `slidingWindowObjective`. -/
@[simp, grind =]
lemma slidingWindowObjective_apply {m : ℕ} (s : Fin m → ℕ → ℝ) (M k : ℕ) (K : Fin m → ℝ) :
    slidingWindowObjective s M k K =
      (1 / (M : ℝ)) *
        ∑ j ∈ Finset.Ico (k - M) k, Real.log (1 + ∑ i, K i * realizedReturn s j i) := rfl

private lemma uniformWindow_sum_eq {M k : ℕ} (hMk : M ≤ k) (f : ℕ → ℝ) :
    (∑ j : Fin M, (1 / (M : ℝ)) * f (k - M + (j : ℕ))) =
      (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (k - M) k, f j := by
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j ↦ f (k - M + j)) M,
    Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hMk]

/-- Equivalence between `slidingWindowObjective s M k K` (for $M \le k$) and
`discreteExpectedLogGrowth` with uniform weights $1/M$ over the window returns
$j \mapsto x(k - M + j)$. -/
theorem slidingWindowObjective_eq_discreteExpectedLogGrowth {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hMk : M ≤ k) (K : Fin m → ℝ) :
    slidingWindowObjective s M k K =
      discreteExpectedLogGrowth (fun j : Fin M ↦ realizedReturn s (k - M + j.1))
        (fun _ : Fin M ↦ (1 / (M : ℝ))) K := by
  rw [slidingWindowObjective_apply, discreteExpectedLogGrowth_apply]
  exact (uniformWindow_sum_eq hMk
    (fun j ↦ Real.log (1 + ∑ i, K i * realizedReturn s j i))).symm

private lemma neg_one_lt_windowReturn {m : ℕ} {s : Fin m → ℕ → ℝ} {M k : ℕ}
    (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) (j : Fin M) (i : Fin m) :
    -1 < realizedReturn s (k - M + j.1) i := by
  have hj1 : k - M + j.1 ≤ k := by omega
  have hj2 : k - M + j.1 + 1 ≤ k := by omega
  exact neg_one_lt_realizedReturn (hs i _ hj1) (hs i _ hj2)

private lemma isProbDist_uniformWindow {M : ℕ} (hM : 0 < M) :
    ProbabilityTheory.IsProbDist (fun _ : Fin M ↦ (1 / (M : ℝ))) := by
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
  simp [hM.ne']

/-- Concavity of `slidingWindowObjective s M k` on `portfolioSimplex m` when $M > 0$,
$M \le k$, and $s_i(t) > 0$ for all $t \le k$. -/
theorem concaveOn_slidingWindowObjective {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) :
    ConcaveOn ℝ (portfolioSimplex m) (slidingWindowObjective s M k) := by
  have hconc := (concaveOn_discreteExpectedLogGrowth
    (fun j : Fin M ↦ realizedReturn s (k - M + j.1))
    (neg_one_lt_windowReturn hMk hs)
    (fun _ : Fin M ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one)).smul (div_pos one_pos (Nat.cast_pos.mpr hM)).le
  refine ⟨hconc.1, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  have heq : ∀ K, slidingWindowObjective s M k K =
      (1 / (M : ℝ)) • discreteExpectedLogGrowth
        (fun j : Fin M ↦ realizedReturn s (k - M + j.1)) (fun _ : Fin M ↦ (1 : ℝ)) K :=
    fun K ↦ by
      rw [slidingWindowObjective_apply, smul_eq_mul, discreteExpectedLogGrowth_apply,
        Fin.sum_univ_eq_sum_range
          (fun j ↦ (1 : ℝ) * Real.log (1 + ∑ i, K i * realizedReturn s (k - M + j) i)) M,
        Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hMk]
      simp only [one_mul]
  simpa only [heq] using hconc.2 hK₁ hK₂ ha hb hab

/-- Continuity of `slidingWindowObjective s M k` on `portfolioSimplex m` when $M > 0$,
$M \le k$, and $s_i(t) > 0$ for all $t \le k$. -/
theorem continuousOn_slidingWindowObjective {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) :
    ContinuousOn (slidingWindowObjective s M k) (portfolioSimplex m) := by
  have hcont := continuousOn_discreteExpectedLogGrowth
    (fun j : Fin M ↦ realizedReturn s (k - M + j.1))
    (neg_one_lt_windowReturn hMk hs)
    (fun _ : Fin M ↦ (1 : ℝ))
  have hdiv : ContinuousOn
      (fun K ↦ discreteExpectedLogGrowth
        (fun j : Fin M ↦ realizedReturn s (k - M + j.1)) (fun _ : Fin M ↦ (1 : ℝ)) K /
        (M : ℝ))
      (portfolioSimplex m) :=
    hcont.div continuousOn_const fun _ _ ↦ Nat.cast_ne_zero.mpr hM.ne'
  refine hdiv.congr fun K _ ↦ ?_
  dsimp only
  rw [slidingWindowObjective_apply, discreteExpectedLogGrowth_apply,
    Fin.sum_univ_eq_sum_range
      (fun j ↦ (1 : ℝ) * Real.log (1 + ∑ i, K i * realizedReturn s (k - M + j) i)) M,
    Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hMk, one_div, mul_comm]
  simp only [one_mul, div_eq_mul_inv]

/-- Existence of a sliding-window log-optimal portfolio $K^* \in \mathcal{K}$ maximizing
`slidingWindowObjective s M k` when $m > 0$, $M > 0$, $M \le k$, and $s_i(t) > 0$ for $t \le k$. -/
theorem exists_isMaxOn_slidingWindowObjective {m : ℕ} (hm : 0 < m)
    (s : Fin m → ℕ → ℝ) {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k)
    (hs : ∀ i t, t ≤ k → 0 < s i t) :
    ∃ KStar ∈ portfolioSimplex m,
      IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) KStar :=
  (isCompact_portfolioSimplex m).exists_isMaxOn (nonempty_portfolioSimplex hm)
    (continuousOn_slidingWindowObjective s hM hMk hs)

private lemma pi_single_mem_portfolioSimplex {m : ℕ} (i₀ : Fin m) :
    Pi.single i₀ (1 : ℝ) ∈ portfolioSimplex m := by
  rw [mem_portfolioSimplex_iff]
  refine ⟨fun i ↦ ?_, by simp⟩
  by_cases hi : i = i₀
  · subst hi; simp
  · simp [Pi.single_eq_of_ne hi]

/-- Canonical noncomputable sliding-window optimizer $K^*(k)$ selecting a global maximizer of
`slidingWindowObjective s M k` on `portfolioSimplex m` when $m > 0$, $M > 0$, $M \le k$, and
$s_i(t) > 0$ for all $t \le k$, and falling back to `Pi.single 0 1` when $m > 0$ (or `0` when
$m = 0$). -/
noncomputable def slidingWindowWeight {m : ℕ} (s : Fin m → ℕ → ℝ) (M k : ℕ) : Fin m → ℝ :=
  if h : 0 < m ∧ 0 < M ∧ M ≤ k ∧ ∀ i t, t ≤ k → 0 < s i t then
    Classical.choose (exists_isMaxOn_slidingWindowObjective h.1 s h.2.1 h.2.2.1 h.2.2.2)
  else if hm : 0 < m then
    Pi.single ⟨0, hm⟩ 1
  else
    0

/-- Definitional unfolding of `slidingWindowWeight`. -/
theorem slidingWindowWeight_def {m : ℕ} (s : Fin m → ℕ → ℝ) (M k : ℕ) :
    slidingWindowWeight s M k =
      if h : 0 < m ∧ 0 < M ∧ M ≤ k ∧ ∀ i t, t ≤ k → 0 < s i t then
        Classical.choose (exists_isMaxOn_slidingWindowObjective h.1 s h.2.1 h.2.2.1 h.2.2.2)
      else if hm : 0 < m then
        Pi.single ⟨0, hm⟩ 1
      else
        0 := rfl

/-- Joint specification lemma for `slidingWindowWeight s M k` under the standing window
conditions: simplex membership together with global optimality on `portfolioSimplex m`. -/
theorem slidingWindowWeight_spec {m : ℕ} (hm : 0 < m) (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) :
    slidingWindowWeight s M k ∈ portfolioSimplex m ∧
      IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m)
        (slidingWindowWeight s M k) := by
  have h : 0 < m ∧ 0 < M ∧ M ≤ k ∧ ∀ i t, t ≤ k → 0 < s i t := ⟨hm, hM, hMk, hs⟩
  rw [slidingWindowWeight_def]
  split_ifs
  exact Classical.choose_spec
    (exists_isMaxOn_slidingWindowObjective h.1 s h.2.1 h.2.2.1 h.2.2.2)

/-- Whenever $m > 0$, `slidingWindowWeight s M k` lies in `portfolioSimplex m`. -/
theorem slidingWindowWeight_mem_portfolioSimplex {m : ℕ} (hm : 0 < m)
    (s : Fin m → ℕ → ℝ) (M k : ℕ) :
    slidingWindowWeight s M k ∈ portfolioSimplex m := by
  rw [slidingWindowWeight_def]
  split_ifs with h
  · exact (Classical.choose_spec
      (exists_isMaxOn_slidingWindowObjective h.1 s h.2.1 h.2.2.1 h.2.2.2)).1
  · exact pi_single_mem_portfolioSimplex ⟨0, hm⟩

/-- Under the standing window conditions ($m > 0$, $M > 0$, $M \le k$, and $s_i(t) > 0$ for
$t \le k$), `slidingWindowWeight s M k` maximizes `slidingWindowObjective s M k` on
`portfolioSimplex m`. -/
theorem isMaxOn_slidingWindowWeight {m : ℕ} (hm : 0 < m) (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) :
    IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) (slidingWindowWeight s M k) :=
  (slidingWindowWeight_spec hm s hM hMk hs).2

/-- Necessary and sufficient Karush–Kuhn–Tucker optimality condition for the sliding-window
objective on `portfolioSimplex m`. -/
theorem isMaxOn_slidingWindowObjective_iff_kkt {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t)
    {KStar : Fin m → ℝ} (hKStar : KStar ∈ portfolioSimplex m) :
    IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) KStar ↔
      ∀ i, (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (k - M) k,
        ((1 + realizedReturn s j i) / (1 + ∑ l, KStar l * realizedReturn s j l)) ≤ 1 := by
  have hiff := isMaxOn_discreteExpectedLogGrowth_iff_kkt
    (fun j : Fin M ↦ realizedReturn s (k - M + j.1))
    (neg_one_lt_windowReturn hMk hs)
    (isProbDist_uniformWindow hM)
    hKStar
  have hmax_iff :
      IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) KStar ↔
        IsMaxOn (discreteExpectedLogGrowth (fun j : Fin M ↦ realizedReturn s (k - M + j.1))
          (fun _ : Fin M ↦ (1 / (M : ℝ)))) (portfolioSimplex m) KStar := by
    simp only [isMaxOn_iff, slidingWindowObjective_eq_discreteExpectedLogGrowth s hMk]
  rw [hmax_iff, hiff]
  refine forall_congr' fun i ↦ ?_
  rw [uniformWindow_sum_eq hMk
    (fun j ↦ (1 + realizedReturn s j i) / (1 + ∑ l, KStar l * realizedReturn s j l))]

/-- Karush–Kuhn–Tucker first-order optimality inequality satisfied by
`slidingWindowWeight s M k`. -/
theorem slidingWindowWeight_kkt {m : ℕ} (hm : 0 < m) (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) :
    ∀ i, (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (k - M) k,
      ((1 + realizedReturn s j i) /
        (1 + ∑ l, slidingWindowWeight s M k l * realizedReturn s j l)) ≤ 1 :=
  (isMaxOn_slidingWindowObjective_iff_kkt s hM hMk hs
    (slidingWindowWeight_mem_portfolioSimplex hm s M k)).mp
    (isMaxOn_slidingWindowWeight hm s hM hMk hs)

/-- Complementary slackness equality for `slidingWindowWeight s M k`: any asset receiving
strictly positive weight $K^*_i(k) > 0$ achieves unit marginal expected gross-return ratio over
the sliding window $[k - M, k)$. -/
theorem slidingWindowWeight_kkt_eq_of_pos {m : ℕ} (hm : 0 < m) (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t)
    {i : Fin m} (hi : 0 < slidingWindowWeight s M k i) :
    (1 / (M : ℝ)) * ∑ j ∈ Finset.Ico (k - M) k,
      ((1 + realizedReturn s j i) /
        (1 + ∑ l, slidingWindowWeight s M k l * realizedReturn s j l)) = 1 := by
  have hmax : IsMaxOn (discreteExpectedLogGrowth
      (fun j : Fin M ↦ realizedReturn s (k - M + j.1)) (fun _ : Fin M ↦ (1 / (M : ℝ))))
      (portfolioSimplex m) (slidingWindowWeight s M k) := by
    simpa only [isMaxOn_iff, slidingWindowObjective_eq_discreteExpectedLogGrowth s hMk] using
      isMaxOn_slidingWindowWeight hm s hM hMk hs
  have heq := discreteExpectedLogGrowth_kkt_eq_of_pos
    (neg_one_lt_windowReturn hMk hs) (isProbDist_uniformWindow hM)
    (slidingWindowWeight_mem_portfolioSimplex hm s M k) hmax hi
  rwa [uniformWindow_sum_eq hMk (fun j ↦ (1 + realizedReturn s j i) /
    (1 + ∑ l, slidingWindowWeight s M k l * realizedReturn s j l))] at heq

/-- Uniqueness of the sliding-window log-optimal portfolio in `portfolioSimplex m` when the
window returns $\{x(j) : j \in [k - M, k)\}$ separate portfolios on `portfolioSimplex m`. -/
theorem eq_of_isMaxOn_slidingWindowObjective {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t)
    (hsep : ∀ K₁ ∈ portfolioSimplex m, ∀ K₂ ∈ portfolioSimplex m,
      (∀ j ∈ Finset.Ico (k - M) k,
        ∑ i, K₁ i * realizedReturn s j i = ∑ i, K₂ i * realizedReturn s j i) → K₁ = K₂)
    {K₁ K₂ : Fin m → ℝ} (hK₁ : K₁ ∈ portfolioSimplex m) (hK₂ : K₂ ∈ portfolioSimplex m)
    (hmax₁ : IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) K₁)
    (hmax₂ : IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) K₂) :
    K₁ = K₂ := by
  refine eq_of_isMaxOn_discreteExpectedLogGrowth
    (fun j : Fin M ↦ realizedReturn s (k - M + j.1))
    (neg_one_lt_windowReturn hMk hs)
    (fun _ : Fin M ↦ (1 / (M : ℝ)))
    (fun _ ↦ by positivity)
    (fun K₁' hK₁' K₂' hK₂' heq ↦ hsep K₁' hK₁' K₂' hK₂' fun j hj ↦ ?_)
    hK₁ hK₂ ?_ ?_
  · obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hd : j - (k - M) < M := by omega
    have hsub : k - M + (j - (k - M)) = j := by omega
    simpa [hsub] using heq ⟨j - (k - M), hd⟩ (by positivity)
  · simpa only [isMaxOn_iff, slidingWindowObjective_eq_discreteExpectedLogGrowth s hMk] using hmax₁
  · simpa only [isMaxOn_iff, slidingWindowObjective_eq_discreteExpectedLogGrowth s hMk] using hmax₂

end SlidingWindowOptimization

/-! ### Single-asset dominance over a window -/

section WindowDominance

private lemma dotProduct_le_of_dom {m : ℕ} {K x : Fin m → ℝ}
    (hK : K ∈ portfolioSimplex m) {i₀ : Fin m} (hdom : ∀ i, x i ≤ x i₀) :
    ∑ i, K i * x i ≤ x i₀ := by
  calc ∑ i, K i * x i
      ≤ ∑ i, K i * x i₀ := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hdom i) ((mem_portfolioSimplex_iff.mp hK).1 i)
    _ = (∑ i, K i) * x i₀ := (Finset.sum_mul Finset.univ K (x i₀)).symm
    _ = x i₀ := by rw [(mem_portfolioSimplex_iff.mp hK).2, one_mul]

private lemma sum_pi_single_mul {m : ℕ} (i₀ : Fin m) (x : Fin m → ℝ) :
    (∑ i, (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i * x i) = x i₀ := by
  simp [Pi.single_apply]

/-- If asset $i_0$ dominates every asset $i$ across all periods $j \in [k - M, k)$ of the
sliding window ($x_i(j) \le x_{i_0}(j)$), then concentrating full weight on $i_0$
(`Pi.single i₀ 1`) belongs to `portfolioSimplex m` and maximizes `slidingWindowObjective s M k`
on `portfolioSimplex m`. -/
theorem isMaxOn_pi_single_of_window_dom {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) {i₀ : Fin m}
    (hdom : ∀ j ∈ Finset.Ico (k - M) k, ∀ i, realizedReturn s j i ≤ realizedReturn s j i₀) :
    Pi.single i₀ (1 : ℝ) ∈ portfolioSimplex m ∧
      IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) (Pi.single i₀ 1) := by
  refine ⟨pi_single_mem_portfolioSimplex i₀, ?_⟩
  rw [isMaxOn_iff]
  intro K hK
  rw [slidingWindowObjective_eq_discreteExpectedLogGrowth s hMk K,
    slidingWindowObjective_eq_discreteExpectedLogGrowth s hMk (Pi.single i₀ 1),
    discreteExpectedLogGrowth_apply, discreteExpectedLogGrowth_apply]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hj_mem : k - M + j.1 ∈ Finset.Ico (k - M) k :=
    Finset.mem_Ico.mpr ⟨Nat.le_add_right (k - M) j.1, by omega⟩
  have hpos : 0 < 1 + ∑ i, K i * realizedReturn s (k - M + j.1) i :=
    one_add_dotProduct_pos hK (neg_one_lt_windowReturn hMk hs j)
  have hle : 1 + ∑ i, K i * realizedReturn s (k - M + j.1) i ≤
      1 + ∑ i, (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i * realizedReturn s (k - M + j.1) i := by
    rw [sum_pi_single_mul]
    exact add_le_add_right (dotProduct_le_of_dom hK (hdom _ hj_mem)) 1
  exact Real.log_le_log hpos hle

/-- If $M > 0$, asset $i_0$ weakly dominates all assets across $[k - M, k)$, and for every
$i \neq i_0$ there is at least one window period $j \in [k - M, k)$ with strict dominance
$x_i(j) < x_{i_0}(j)$, then `Pi.single i₀ 1` is the unique maximizer of
`slidingWindowObjective s M k` on `portfolioSimplex m`. -/
theorem eq_pi_single_of_isMaxOn_of_strict_window_dom {m : ℕ} (s : Fin m → ℕ → ℝ)
    {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k) (hs : ∀ i t, t ≤ k → 0 < s i t) {i₀ : Fin m}
    (hdom : ∀ j ∈ Finset.Ico (k - M) k, ∀ i, realizedReturn s j i ≤ realizedReturn s j i₀)
    (hstrict : ∀ i ≠ i₀,
      ∃ j ∈ Finset.Ico (k - M) k, realizedReturn s j i < realizedReturn s j i₀)
    {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m)
    (hmax : IsMaxOn (slidingWindowObjective s M k) (portfolioSimplex m) K) :
    K = Pi.single i₀ 1 := by
  have hdom_max := (isMaxOn_pi_single_of_window_dom s hMk hs hdom).2
  have hobj_eq : slidingWindowObjective s M k K =
      slidingWindowObjective s M k (Pi.single i₀ 1) :=
    le_antisymm (hdom_max hK) (hmax (pi_single_mem_portfolioSimplex i₀))
  rw [slidingWindowObjective_apply, slidingWindowObjective_apply,
    mul_right_inj' (by positivity)] at hobj_eq
  have hlog_le : ∀ j ∈ Finset.Ico (k - M) k,
      Real.log (1 + ∑ i, K i * realizedReturn s j i) ≤
        Real.log (1 + ∑ i, (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i * realizedReturn s j i) :=
    fun j hj ↦ by
      have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
      have hx : ∀ i, -1 < realizedReturn s j i :=
        fun i ↦ neg_one_lt_realizedReturn (hs i j hj_lt.le) (hs i (j + 1) hj_lt)
      have hposK : 0 < 1 + ∑ i, K i * realizedReturn s j i := one_add_dotProduct_pos hK hx
      rw [sum_pi_single_mul]
      exact Real.log_le_log hposK (add_le_add_right (dotProduct_le_of_dom hK (hdom j hj)) 1)
  have hlog_eq := (Finset.sum_eq_sum_iff_of_le hlog_le).mp hobj_eq
  have hK_zero : ∀ i ≠ i₀, K i = 0 := fun i hi ↦ by
    obtain ⟨j, hj, hlt⟩ := hstrict i hi
    have hj_lt : j < k := (Finset.mem_Ico.mp hj).2
    have hx : ∀ i', -1 < realizedReturn s j i' :=
      fun i' ↦ neg_one_lt_realizedReturn (hs i' j hj_lt.le) (hs i' (j + 1) hj_lt)
    have hposK : 0 < 1 + ∑ i', K i' * realizedReturn s j i' := one_add_dotProduct_pos hK hx
    have hpos0 :
        0 < 1 + ∑ i', (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i' * realizedReturn s j i' := by
      rw [sum_pi_single_mul]
      linarith [hx i₀]
    have hdot_eq : 1 + ∑ i', K i' * realizedReturn s j i' =
        1 + ∑ i', (Pi.single i₀ (1 : ℝ) : Fin m → ℝ) i' * realizedReturn s j i' :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr hposK) (Set.mem_Ioi.mpr hpos0) (hlog_eq j hj)
    rw [sum_pi_single_mul] at hdot_eq
    have hdiff_zero : ∑ i', K i' * (realizedReturn s j i₀ - realizedReturn s j i') = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (mem_portfolioSimplex_iff.mp hK).2, one_mul]
      linarith
    have hterm_nonneg : ∀ i' ∈ Finset.univ,
        0 ≤ K i' * (realizedReturn s j i₀ - realizedReturn s j i') := fun i' _ ↦
      mul_nonneg ((mem_portfolioSimplex_iff.mp hK).1 i') (sub_nonneg.mpr (hdom j hj i'))
    have hterm_eq := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hdiff_zero
      i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm_eq).resolve_right (sub_ne_zero.mpr hlt.ne')
  ext i
  by_cases hi : i = i₀
  · subst hi
    rw [Pi.single_eq_same]
    have hsum := (mem_portfolioSimplex_iff.mp hK).2
    rwa [Finset.sum_eq_single i (fun i' _ hi' ↦ hK_zero i' hi')
      (fun h ↦ (h (Finset.mem_univ i)).elim)] at hsum
  · rw [Pi.single_eq_of_ne hi]
    exact hK_zero i hi

end WindowDominance

/-! ### Sliding window trading strategy and account value trajectory -/

section SlidingWindowDynamics

/-- Time-varying sliding-window portfolio strategy starting at stage $k_0$: at relative step
$t \in \mathbb{N}$, applies the empirical log-optimal weight `slidingWindowWeight s M (k₀ + t)`
computed from the preceding $M$ realized returns. -/
noncomputable def slidingWindowStrategy {m : ℕ} (s : Fin m → ℕ → ℝ) (M k₀ : ℕ) (t : ℕ) :
    Fin m → ℝ :=
  slidingWindowWeight s M (k₀ + t)

/-- Definitional unfolding of `slidingWindowStrategy`. -/
theorem slidingWindowStrategy_def {m : ℕ} (s : Fin m → ℕ → ℝ) (M k₀ t : ℕ) :
    slidingWindowStrategy s M k₀ t = slidingWindowWeight s M (k₀ + t) := rfl

/-- Pointwise evaluation formula for `slidingWindowStrategy`. -/
@[simp, grind =]
lemma slidingWindowStrategy_apply {m : ℕ} (s : Fin m → ℕ → ℝ) (M k₀ t : ℕ) :
    slidingWindowStrategy s M k₀ t = slidingWindowWeight s M (k₀ + t) := rfl

/-- When $m > 0$, `slidingWindowStrategy s M k₀ t` lies in `portfolioSimplex m` at every
trading step $t$. -/
theorem slidingWindowStrategy_mem_portfolioSimplex {m : ℕ} (hm : 0 < m)
    (s : Fin m → ℕ → ℝ) (M k₀ t : ℕ) :
    slidingWindowStrategy s M k₀ t ∈ portfolioSimplex m :=
  slidingWindowWeight_mem_portfolioSimplex hm s M (k₀ + t)

/-- Account value trajectory $V(N)$ generated by the sliding-window strategy starting from
initial capital $V_0$ at base stage $k_0$ over $N$ trading steps. -/
noncomputable def slidingWindowAccountValue {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    (M k₀ : ℕ) : ℕ → ℝ :=
  accountValue V₀ (slidingWindowStrategy s M k₀) (fun t ↦ realizedReturn s (k₀ + t))

/-- Definitional unfolding of `slidingWindowAccountValue`. -/
theorem slidingWindowAccountValue_def {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ)
    (M k₀ N : ℕ) :
    slidingWindowAccountValue V₀ s M k₀ N =
      accountValue V₀ (slidingWindowStrategy s M k₀) (fun t ↦ realizedReturn s (k₀ + t)) N :=
  rfl

/-- Initial sliding-window account value at step `0` equals `V₀`. -/
@[simp, grind =]
lemma slidingWindowAccountValue_zero {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ) (M k₀ : ℕ) :
    slidingWindowAccountValue V₀ s M k₀ 0 = V₀ := by
  rw [slidingWindowAccountValue_def, accountValue_zero]

/-- One-step update for `slidingWindowAccountValue`. -/
@[simp, grind =]
lemma slidingWindowAccountValue_succ {m : ℕ} (V₀ : ℝ) (s : Fin m → ℕ → ℝ) (M k₀ t : ℕ) :
    slidingWindowAccountValue V₀ s M k₀ (t + 1) =
      (1 + ∑ i, slidingWindowStrategy s M k₀ t i * realizedReturn s (k₀ + t) i) *
        slidingWindowAccountValue V₀ s M k₀ t := by
  rw [slidingWindowAccountValue_def, accountValue_succ, slidingWindowAccountValue_def]

/-- Strict positivity of `slidingWindowAccountValue V₀ s M k₀ N` when $m > 0$, $V_0 > 0$,
$M > 0$, $M \le k_0$, and $s_i(t) > 0$ for all $t \le k_0 + N$. -/
theorem slidingWindowAccountValue_pos {m : ℕ} (hm : 0 < m) {V₀ : ℝ} (hV₀ : 0 < V₀)
    (s : Fin m → ℕ → ℝ) {M k₀ : ℕ} (hM : 0 < M) (hMk₀ : M ≤ k₀) {N : ℕ}
    (hs : ∀ i t, t ≤ k₀ + N → 0 < s i t) :
    0 < slidingWindowAccountValue V₀ s M k₀ N := by
  rw [slidingWindowAccountValue_def]
  refine accountValue_pos hV₀ fun t ht ↦ one_add_dotProduct_pos ?_ fun i ↦ ?_
  · rw [slidingWindowStrategy_apply]
    exact (slidingWindowWeight_spec hm s hM (hMk₀.trans (Nat.le_add_right k₀ t))
      (fun i u hu ↦ hs i u (by omega))).1
  · exact neg_one_lt_realizedReturn (hs i (k₀ + t) (by omega)) (hs i (k₀ + t + 1) (by omega))

private lemma constAccountValue_eq_prod {m : ℕ} (V₀ : ℝ) (K : Fin m → ℝ)
    (X : ℕ → Fin m → ℝ) (k : ℕ) :
    constAccountValue V₀ K X k = V₀ * ∏ t ∈ Finset.range k, (1 + ∑ i, K i * X t i) :=
  accountValue_eq_prod V₀ (fun _ ↦ K) X k

/-- At any stage $k \ge M$, the $M$-period compounded wealth over the lookback window
$[k - M, k)$ under any constant simplex portfolio $K \in \mathcal{K}$ is at most that achieved
by the sliding-window optimizer `slidingWindowWeight s M k`. -/
theorem constAccountValue_le_slidingWindow_at_step {m : ℕ} (hm : 0 < m)
    {V₀ : ℝ} (hV₀ : 0 < V₀) (s : Fin m → ℕ → ℝ) {M k : ℕ} (hM : 0 < M) (hMk : M ≤ k)
    (hs : ∀ i t, t ≤ k → 0 < s i t) {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m) :
    constAccountValue V₀ K (fun t ↦ realizedReturn s (k - M + t)) M ≤
      constAccountValue V₀ (slidingWindowWeight s M k)
        (fun t ↦ realizedReturn s (k - M + t)) M := by
  have hKStar : slidingWindowWeight s M k ∈ portfolioSimplex m :=
    slidingWindowWeight_mem_portfolioSimplex hm s M k
  have hpos_of_mem : ∀ K' ∈ portfolioSimplex m,
      0 < constAccountValue V₀ K' (fun t ↦ realizedReturn s (k - M + t)) M := fun K' hK' ↦
    accountValue_pos hV₀ fun t ht ↦ one_add_dotProduct_pos hK' fun i ↦
      neg_one_lt_realizedReturn (hs i (k - M + t) (by omega))
        (hs i (k - M + t + 1) (by omega))
  have hlog_eq : ∀ K' ∈ portfolioSimplex m,
      Real.log (constAccountValue V₀ K' (fun t ↦ realizedReturn s (k - M + t)) M / V₀) =
        (M : ℝ) * slidingWindowObjective s M k K' := fun K' hK' ↦ by
    have hterm : ∀ t ∈ Finset.range M,
        0 < 1 + ∑ i, K' i * realizedReturn s (k - M + t) i := fun t ht ↦ by
      have htM : t < M := Finset.mem_range.mp ht
      exact one_add_dotProduct_pos hK' fun i ↦
        neg_one_lt_realizedReturn (hs i (k - M + t) (by omega))
          (hs i (k - M + t + 1) (by omega))
    rw [constAccountValue_eq_prod, mul_div_cancel_left₀ _ hV₀.ne',
      Real.log_prod fun t ht ↦ (hterm t ht).ne', slidingWindowObjective_apply,
      Finset.sum_Ico_eq_sum_range, Nat.sub_sub_self hMk, ← mul_assoc,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hM.ne'), one_mul]
  have hobj : slidingWindowObjective s M k K ≤
      slidingWindowObjective s M k (slidingWindowWeight s M k) :=
    isMaxOn_slidingWindowWeight hm s hM hMk hs hK
  have hlog_le :
      Real.log (constAccountValue V₀ K (fun t ↦ realizedReturn s (k - M + t)) M / V₀) ≤
        Real.log (constAccountValue V₀ (slidingWindowWeight s M k)
          (fun t ↦ realizedReturn s (k - M + t)) M / V₀) := by
    rw [hlog_eq K hK, hlog_eq (slidingWindowWeight s M k) hKStar]
    exact mul_le_mul_of_nonneg_left hobj (Nat.cast_nonneg M)
  have hdiv_le :
      constAccountValue V₀ K (fun t ↦ realizedReturn s (k - M + t)) M / V₀ ≤
        constAccountValue V₀ (slidingWindowWeight s M k)
          (fun t ↦ realizedReturn s (k - M + t)) M / V₀ :=
    (Real.log_le_log_iff (div_pos (hpos_of_mem K hK) hV₀)
      (div_pos (hpos_of_mem (slidingWindowWeight s M k) hKStar) hV₀)).mp hlog_le
  exact (div_le_div_iff_of_pos_right hV₀).mp hdiv_le

/-- Bridge identifying `slidingWindowAccountValue` with $V_0$ times
`ProbabilityTheory.compoundedPortfolioWealth`. -/
theorem slidingWindowAccountValue_eq_mul_compoundedPortfolioWealth {m : ℕ} (hm : 0 < m)
    (V₀ : ℝ) (s : Fin m → ℕ → ℝ) (M k₀ N : ℕ) :
    slidingWindowAccountValue V₀ s M k₀ N =
      V₀ * ProbabilityTheory.compoundedPortfolioWealth
        (fun t (_ : Unit) ↦ slidingWindowStrategy s M k₀ t)
        (fun t i (_ : Unit) ↦ 1 + realizedReturn s (k₀ + (t - 1)) i) N () := by
  rw [slidingWindowAccountValue_def]
  exact accountValue_eq_mul_compoundedPortfolioWealth V₀ (slidingWindowStrategy s M k₀)
    (fun t ↦ realizedReturn s (k₀ + t)) fun t _ ↦
      slidingWindowStrategy_mem_portfolioSimplex hm s M k₀ t

end SlidingWindowDynamics

/-! ### Non-vacuity benchmark witness for sliding window dynamics -/

section BenchmarkWitness

/-- On a two-asset market (`Fin 2`) with a geometric-growth risky asset $s_0(t) = 2^t$ (constant
realized return $+1$) and a riskless zero-return asset $s_1(t) = 1$, for any window size
$M \ge 1$ and base stage $k_0 \ge M$, the sliding-window optimizer selects full investment in
asset `0` at every stage and compounds initial wealth $V_0 = 1$ to $2^N$ after $N$ steps. -/
theorem slidingWindowAccountValue_geometricBenchmark {M k₀ : ℕ} (hM : 0 < M) (hMk₀ : M ≤ k₀) :
    let s : Fin 2 → ℕ → ℝ := fun i t ↦ if i = 0 then (2 : ℝ) ^ t else 1
    (∀ k, M ≤ k → slidingWindowWeight s M k = Pi.single 0 1) ∧
      ∀ N, slidingWindowAccountValue 1 s M k₀ N = (2 : ℝ) ^ N := by
  intro s
  have hs_pos : ∀ i t, 0 < s i t := fun i t ↦ by
    fin_cases i
    · dsimp [s]; positivity
    · dsimp [s]; norm_num
  have hret0 : ∀ j, realizedReturn s j 0 = 1 := fun j ↦ by
    rw [realizedReturn_apply, stockReturn_apply]
    dsimp [s]
    have h2 : (2 : ℝ) ^ j ≠ 0 := by positivity
    rw [pow_succ]
    field_simp
    ring
  have hret1 : ∀ j, realizedReturn s j 1 = 0 := fun j ↦ by
    rw [realizedReturn_apply, stockReturn_apply]
    dsimp [s]
    norm_num
  have hweight : ∀ k, M ≤ k → slidingWindowWeight s M k = Pi.single 0 1 := fun k hMk ↦ by
    refine eq_pi_single_of_isMaxOn_of_strict_window_dom s hM hMk
      (fun i t _ ↦ hs_pos i t) (fun j _ i ↦ ?_) (fun i hi ↦ ?_)
      (slidingWindowWeight_mem_portfolioSimplex (by decide) s M k)
      (isMaxOn_slidingWindowWeight (by decide) s hM hMk (fun i t _ ↦ hs_pos i t))
    · fin_cases i
      · exact le_rfl
      · change realizedReturn s j 1 ≤ realizedReturn s j 0
        rw [hret1, hret0]
        norm_num
    · have hi1 : i = 1 := by omega
      subst hi1
      refine ⟨k - M, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩
      rw [hret1, hret0]
      norm_num
  refine ⟨hweight, fun N ↦ ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rw [slidingWindowAccountValue_succ, ih, slidingWindowStrategy_apply,
      hweight (k₀ + N) (hMk₀.trans (Nat.le_add_right k₀ N)), sum_pi_single_mul, hret0]
    ring

end BenchmarkWitness

end Papers.arxiv_2206_12148
