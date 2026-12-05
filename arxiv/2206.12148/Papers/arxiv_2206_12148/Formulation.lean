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

public import PaperLib.Probability.Finance.KellyPortfolio.Optimality
public import PaperLib.Probability.Finance.KellyPortfolio.Supermartingale
public import PaperLib.Optimization.FirstOrder.SimplexMixture.Basic
public import PaperLib.Probability.Finance.FundamentalTheorem

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Problem Formulation and Concave Program for Data-Driven Log-Optimal Portfolios

This module formalizes Section 2 (Problem Formulation, Section 2.1 Portfolio Weight and Account
Value Dynamics, and Section 2.2 Data-Driven Log-Optimal Portfolio Problem) of Pei-Ting Wang and
Chung-Han Hsieh, *"On Data-Driven Log-Optimal Portfolio: A Sliding Window Approach"*,
`arXiv:2206.12148v1` (2022), under standard Lean axioms.

## Main declarations

- **Portfolio simplex (`portfolioSimplex`)**: long-only, fully invested simplex weights on
  `Fin m → ℝ`, bridged to `ProbabilityTheory.IsProbDist` and `Convexity.StdSimplex`, together with
  convexity (`convex_portfolioSimplex`), compactness (`isCompact_portfolioSimplex`), nonemptiness
  (`nonempty_portfolioSimplex`), and coordinate bounds (`portfolioSimplex_mem_Icc`).
- **Asset returns and bounds**: simple stock returns (`stockReturn`), deterministic riskless
  returns (`risklessReturn`), componentwise return interval bounds (`WithinReturnBounds`), and
  positivity/interval bounds on portfolio gross returns (`one_add_dotProduct_pos`,
  `one_add_dotProduct_bounds`).
- **Account value dynamics and per-period log-returns**: recursive account wealth (`accountValue`,
  `constAccountValue`), closed-form product formula (`accountValue_eq_prod`), bridge to
  `ProbabilityTheory.compoundedPortfolioWealth` (`accountValue_eq_mul_compoundedPortfolioWealth`),
  strict positivity (`accountValue_pos`), initial-capital scaling (`accountValue_smul_init`),
  per-period log-return (`periodLogReturn`, `periodLogReturn_accountValue`), and telescoping sum
  (`sum_periodLogReturn_eq_log_div`).
- **Data-driven log-optimal portfolio concave program**: discrete expected log-growth objective
  (`discreteExpectedLogGrowth`), equivalence with `ProbabilityTheory.expectedLogGrowth` under
  `ProbabilityTheory.finiteWeightMeasure` (`discreteExpectedLogGrowth_eq_expectedLogGrowth`) and
  expected per-period log-return (`integral_periodLogReturn_eq_discreteExpectedLogGrowth`),
  concavity (`concaveOn_discreteExpectedLogGrowth`), continuity
  (`continuousOn_discreteExpectedLogGrowth`), existence of maximizers
  (`exists_isMaxOn_discreteExpectedLogGrowth`,
  `exists_isMaxOn_discreteExpectedLogGrowth_of_two_le`),
  Karush–Kuhn–Tucker characterization (`isMaxOn_discreteExpectedLogGrowth_iff_kkt`,
  `discreteExpectedLogGrowth_kkt_eq_of_pos`), and uniqueness under support separation
  (`eq_of_isMaxOn_discreteExpectedLogGrowth`).
- **Time-varying vs. constant weight generality**: upper bounds showing constant simplex
  portfolios embed into time-varying simplex strategies for both terminal wealth
  (`constAccountValue_le_sup_timeVarying`) and cumulative log-return
  (`sum_log_const_le_timeVarying`).

## Source correspondence

Anchored to `MTNS22_freq_submitted_ver.tex` (`arXiv:2206.12148v1`):

- **Section 2 (Problem Formulation)**: `stockReturn`, `risklessReturn`, `WithinReturnBounds`,
  `one_add_dotProduct_pos`, `one_add_dotProduct_bounds`.
- **Section 2.1 (Portfolio Weight and Account Value Dynamics)**: `portfolioSimplex`,
  `accountValue`, `constAccountValue`, `accountValue_eq_prod`,
  `accountValue_eq_mul_compoundedPortfolioWealth`, `accountValue_pos`, `accountValue_smul_init`,
  `periodLogReturn`, `periodLogReturn_accountValue`, `sum_periodLogReturn_eq_log_div`.
- **Section 2.2 (Data-Driven Log-Optimal Portfolio Problem, Eq. (1), and Remark 2.1)**:
  `discreteExpectedLogGrowth`, `discreteExpectedLogGrowth_eq_expectedLogGrowth`,
  `integral_periodLogReturn_eq_discreteExpectedLogGrowth`, `concaveOn_discreteExpectedLogGrowth`,
  `continuousOn_discreteExpectedLogGrowth`, `exists_isMaxOn_discreteExpectedLogGrowth`,
  `isMaxOn_discreteExpectedLogGrowth_iff_kkt`, `discreteExpectedLogGrowth_kkt_eq_of_pos`,
  `eq_of_isMaxOn_discreteExpectedLogGrowth`, `constAccountValue_le_sup_timeVarying`,
  `sum_log_const_le_timeVarying`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2206_12148

/-! ### Portfolio unit simplex -/

section PortfolioSimplex

/-- The unit portfolio simplex $\{K \in \mathbb{R}^m : K_i \ge 0,\ \sum_{i=1}^m K_i = 1\}$ of
long-only, cash-financed portfolio weights over $m$ assets. -/
def portfolioSimplex (m : ℕ) : Set (Fin m → ℝ) :=
  {K : Fin m → ℝ | (∀ i, 0 ≤ K i) ∧ ∑ i, K i = 1}

/-- Definitional unfolding of `portfolioSimplex`. -/
theorem portfolioSimplex_def (m : ℕ) :
    portfolioSimplex m = {K : Fin m → ℝ | (∀ i, 0 ≤ K i) ∧ ∑ i, K i = 1} := rfl

/-- Membership characterization for `portfolioSimplex`. -/
@[simp, grind =]
lemma mem_portfolioSimplex_iff {m : ℕ} {K : Fin m → ℝ} :
    K ∈ portfolioSimplex m ↔ (∀ i, 0 ≤ K i) ∧ ∑ i, K i = 1 := Iff.rfl

/-- Equivalence between `portfolioSimplex m` membership and `ProbabilityTheory.IsProbDist`. -/
theorem mem_portfolioSimplex_iff_isProbDist {m : ℕ} {K : Fin m → ℝ} :
    K ∈ portfolioSimplex m ↔ ProbabilityTheory.IsProbDist K := Iff.rfl

/-- Equivalence between `portfolioSimplex m` and the weight vectors of `Convexity.StdSimplex`. -/
theorem mem_portfolioSimplex_iff_stdSimplex {m : ℕ} {K : Fin m → ℝ} :
    K ∈ portfolioSimplex m ↔
      K ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin m) ↦ (s.weights : Fin m → ℝ)) :=
  ProbabilityTheory.isProbDist_iff_mem_stdSimplex

/-- The portfolio simplex `portfolioSimplex m` is convex over `ℝ`. -/
theorem convex_portfolioSimplex (m : ℕ) : Convex ℝ (portfolioSimplex m) :=
  PaperLib.Optimization.SimplexMixture.convex_isProbDist

/-- The portfolio simplex `portfolioSimplex m` is compact. -/
theorem isCompact_portfolioSimplex (m : ℕ) : IsCompact (portfolioSimplex m) :=
  PaperLib.Optimization.SimplexMixture.isCompact_isProbDist

/-- When `0 < m`, `portfolioSimplex m` is nonempty, witnessed by concentrating full weight on
asset `0`. -/
theorem nonempty_portfolioSimplex {m : ℕ} (hm : 0 < m) : (portfolioSimplex m).Nonempty := by
  let _ : NeZero m := ⟨hm.ne'⟩
  exact ⟨Pi.single 0 1,
    mem_portfolioSimplex_iff_isProbDist.mpr (ProbabilityTheory.isProbDist_pi_single 0)⟩

/-- Every weight of a simplex portfolio lies in the unit interval $[0, 1]$. -/
theorem portfolioSimplex_mem_Icc {m : ℕ} {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m)
    (i : Fin m) : K i ∈ Set.Icc 0 1 :=
  (mem_portfolioSimplex_iff_isProbDist.mp hK).mem_Icc i

end PortfolioSimplex

/-! ### Asset returns and return bounds -/

section AssetReturns

/-- Single-period simple stock return $(s(k + 1) - s(k)) / s(k)$ for price process
$s : \mathbb{N} \to \mathbb{R}$. -/
noncomputable def stockReturn (s : ℕ → ℝ) (k : ℕ) : ℝ := (s (k + 1) - s k) / s k

/-- Definitional unfolding of `stockReturn`. -/
theorem stockReturn_def (s : ℕ → ℝ) (k : ℕ) :
    stockReturn s k = (s (k + 1) - s k) / s k := rfl

/-- Pointwise evaluation formula for `stockReturn`. -/
@[simp, grind =]
lemma stockReturn_apply (s : ℕ → ℝ) (k : ℕ) :
    stockReturn s k = (s (k + 1) - s k) / s k := rfl

/-- Gross stock return identity $1 + X(k) = s(k + 1) / s(k)$ whenever $s(k) \neq 0$. -/
theorem one_add_stockReturn_eq_div {s : ℕ → ℝ} {k : ℕ} (hs : s k ≠ 0) :
    1 + stockReturn s k = s (k + 1) / s k := by
  rw [stockReturn_apply]
  field_simp
  ring

/-- Strictly positive prices $s(k) > 0$ and $s(k + 1) > 0$ imply strictly positive gross stock
return $1 + X(k) > 0$. -/
theorem one_add_stockReturn_pos {s : ℕ → ℝ} {k : ℕ} (hsk : 0 < s k) (hsk1 : 0 < s (k + 1)) :
    0 < 1 + stockReturn s k := by
  rw [one_add_stockReturn_eq_div hsk.ne']
  exact div_pos hsk1 hsk

/-- Strictly positive prices imply $X(k) > -1$ (single-period loss strictly less than $100\%$). -/
theorem neg_one_lt_stockReturn {s : ℕ → ℝ} {k : ℕ} (hsk : 0 < s k) (hsk1 : 0 < s (k + 1)) :
    -1 < stockReturn s k := by
  linarith [one_add_stockReturn_pos hsk hsk1]

/-- Deterministic per-period return $X(k) = r$ of a riskless asset. -/
def risklessReturn (r : ℝ) (_ : ℕ) : ℝ := r

/-- Definitional unfolding of `risklessReturn`. -/
theorem risklessReturn_def (r : ℝ) (k : ℕ) : risklessReturn r k = r := rfl

/-- Pointwise evaluation formula for `risklessReturn`. -/
@[simp, grind =]
lemma risklessReturn_apply (r : ℝ) (k : ℕ) : risklessReturn r k = r := rfl

/-- A riskless asset with nonnegative return $r \ge 0$ satisfies $X(k) > -1$. -/
theorem neg_one_lt_risklessReturn {r : ℝ} (hr : 0 ≤ r) (k : ℕ) :
    -1 < risklessReturn r k := by
  rw [risklessReturn_apply]
  linarith

/-- Componentwise return interval constraint $x_{\min, i} \le x_i \le x_{\max, i}$ across all
assets. -/
def WithinReturnBounds {m : ℕ} (xMin xMax x : Fin m → ℝ) : Prop :=
  ∀ i, xMin i ≤ x i ∧ x i ≤ xMax i

/-- Definitional unfolding of `WithinReturnBounds`. -/
theorem withinReturnBounds_def {m : ℕ} (xMin xMax x : Fin m → ℝ) :
    WithinReturnBounds xMin xMax x = ∀ i, xMin i ≤ x i ∧ x i ≤ xMax i := rfl

/-- Characterization of `WithinReturnBounds`. -/
@[simp, grind =]
lemma withinReturnBounds_iff {m : ℕ} {xMin xMax x : Fin m → ℝ} :
    WithinReturnBounds xMin xMax x ↔ ∀ i, xMin i ≤ x i ∧ x i ≤ xMax i := Iff.rfl

private lemma one_add_sum_mul_eq_sum_mul_one_add {m : ℕ} {K x : Fin m → ℝ}
    (hK : ∑ i, K i = 1) :
    1 + ∑ i, K i * x i = ∑ i, K i * (1 + x i) := by
  simp_rw [mul_add, mul_one, Finset.sum_add_distrib, hK]

/-- For any simplex portfolio $K \in \mathcal{K}$ and return vector $x$ with $x_i > -1$ for all
$i$, the single-period portfolio gross return $1 + \sum_i K_i x_i$ is strictly positive. -/
theorem one_add_dotProduct_pos {m : ℕ} {K x : Fin m → ℝ} (hK : K ∈ portfolioSimplex m)
    (hx : ∀ i, -1 < x i) : 0 < 1 + ∑ i, K i * x i := by
  rw [one_add_sum_mul_eq_sum_mul_one_add hK.2]
  exact ProbabilityTheory.portfolioGrossReturn_pos (Ω := Unit) (R := fun i _ ↦ 1 + x i) (ω := ())
    (mem_portfolioSimplex_iff_isProbDist.mp hK) fun i ↦ by linarith [hx i]

/-- Under componentwise bounds $x_{\min, i} \le x_i \le x_{\max, i}$ with $x_{\min, i} > -1$, any
simplex portfolio $K \in \mathcal{K}$ satisfies $0 < 1 + \sum_i K_i x_{\min, i} \le
1 + \sum_i K_i x_i \le 1 + \sum_i K_i x_{\max, i}$. -/
theorem one_add_dotProduct_bounds {m : ℕ} {K xMin xMax x : Fin m → ℝ}
    (hK : K ∈ portfolioSimplex m) (hxMin : ∀ i, -1 < xMin i)
    (hx : WithinReturnBounds xMin xMax x) :
    0 < 1 + ∑ i, K i * xMin i ∧
      1 + ∑ i, K i * xMin i ≤ 1 + ∑ i, K i * x i ∧
      1 + ∑ i, K i * x i ≤ 1 + ∑ i, K i * xMax i := by
  refine ⟨one_add_dotProduct_pos hK hxMin, ?_, ?_⟩
  · exact add_le_add_right
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).1 (hK.1 i)) 1
  · exact add_le_add_right
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hx i).2 (hK.1 i)) 1

end AssetReturns

/-! ### Account value dynamics and per-period log-return -/

section AccountDynamics

/-- Recursive account value dynamics $V(k + 1) = (1 + K(k)^T X(k)) V(k)$ with initial value
$V(0) = V_0$. -/
def accountValue {m : ℕ} (V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) : ℕ → ℝ
  | 0 => V₀
  | k + 1 => (1 + ∑ i, K k i * X k i) * accountValue V₀ K X k

/-- Account value trajectory generated by a constant portfolio weight vector $K$. -/
abbrev constAccountValue {m : ℕ} (V₀ : ℝ) (K : Fin m → ℝ) (X : ℕ → Fin m → ℝ) : ℕ → ℝ :=
  accountValue V₀ (fun _ ↦ K) X

/-- Recursive unfolding formula for `accountValue`. -/
theorem accountValue_def {m : ℕ} (V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) (k : ℕ) :
    accountValue V₀ K X k =
      match k with
      | 0 => V₀
      | t + 1 => (1 + ∑ i, K t i * X t i) * accountValue V₀ K X t := by
  cases k <;> rfl

/-- Initial account value at stage `0` equals `V₀`. -/
@[simp, grind =]
lemma accountValue_zero {m : ℕ} (V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) :
    accountValue V₀ K X 0 = V₀ := rfl

/-- One-step account value update $V(k + 1) = (1 + \sum_i K_i(k) X_i(k)) V(k)$. -/
@[simp, grind =]
lemma accountValue_succ {m : ℕ} (V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) (k : ℕ) :
    accountValue V₀ K X (k + 1) = (1 + ∑ i, K k i * X k i) * accountValue V₀ K X k := rfl

/-- Closed-form product expansion $V(k) = V_0 \prod_{t=0}^{k-1} (1 + K(t)^T X(t))$. -/
theorem accountValue_eq_prod {m : ℕ} (V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ)
    (k : ℕ) :
    accountValue V₀ K X k = V₀ * ∏ t ∈ Finset.range k, (1 + ∑ i, K t i * X t i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accountValue_succ, ih, Finset.prod_range_succ]
    ring

/-- Bridge identifying `accountValue` for simplex strategies with $V_0$ times
`ProbabilityTheory.compoundedPortfolioWealth`. -/
theorem accountValue_eq_mul_compoundedPortfolioWealth {m : ℕ}
    (V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ) {k : ℕ}
    (hK : ∀ t < k, K t ∈ portfolioSimplex m) :
    accountValue V₀ K X k =
      V₀ * ProbabilityTheory.compoundedPortfolioWealth
        (fun t (_ : Unit) ↦ K t) (fun t i (_ : Unit) ↦ 1 + X (t - 1) i) k () := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [accountValue_succ, ih fun t ht ↦ hK t (ht.trans (Nat.lt_succ_self k)),
      ProbabilityTheory.compoundedPortfolioWealth_succ,
      ProbabilityTheory.portfolioGrossReturn_apply]
    simp only [Nat.add_sub_cancel]
    rw [← one_add_sum_mul_eq_sum_mul_one_add (hK k (Nat.lt_succ_self k)).2]
    ring

/-- Strict positivity of `accountValue V₀ K X k` when $V_0 > 0$ and every step gross return
$1 + K(t)^T X(t)$ for $t < k$ is strictly positive. -/
theorem accountValue_pos {m : ℕ} {V₀ : ℝ} {K : ℕ → Fin m → ℝ} {X : ℕ → Fin m → ℝ} {k : ℕ}
    (hV₀ : 0 < V₀) (hstep : ∀ t < k, 0 < 1 + ∑ i, K t i * X t i) :
    0 < accountValue V₀ K X k := by
  rw [accountValue_eq_prod]
  exact mul_pos hV₀ (Finset.prod_pos fun t ht ↦ hstep t (Finset.mem_range.mp ht))

/-- Scaling initial capital $V_0$ scales `accountValue` linearly. -/
theorem accountValue_smul_init {m : ℕ} (c V₀ : ℝ) (K : ℕ → Fin m → ℝ) (X : ℕ → Fin m → ℝ)
    (k : ℕ) :
    accountValue (c * V₀) K X k = c * accountValue V₀ K X k := by
  rw [accountValue_eq_prod, accountValue_eq_prod, mul_assoc]

/-- Per-period logarithmic return $g(k) = \log(V(k + 1) / V(k))$. -/
noncomputable def periodLogReturn (V : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.log (V (k + 1) / V k)

/-- Definitional unfolding of `periodLogReturn`. -/
theorem periodLogReturn_def (V : ℕ → ℝ) (k : ℕ) :
    periodLogReturn V k = Real.log (V (k + 1) / V k) := rfl

/-- Pointwise evaluation formula for `periodLogReturn`. -/
@[simp, grind =]
lemma periodLogReturn_apply (V : ℕ → ℝ) (k : ℕ) :
    periodLogReturn V k = Real.log (V (k + 1) / V k) := rfl

/-- Along `accountValue V₀ K X`, whenever $V(k) \neq 0$, the per-period log-return equals
$\log(1 + K(k)^T X(k))$. -/
theorem periodLogReturn_accountValue {m : ℕ} {V₀ : ℝ} {K : ℕ → Fin m → ℝ} {X : ℕ → Fin m → ℝ}
    {k : ℕ} (hVk : accountValue V₀ K X k ≠ 0) :
    periodLogReturn (accountValue V₀ K X) k = Real.log (1 + ∑ i, K k i * X k i) := by
  rw [periodLogReturn_apply, accountValue_succ, mul_div_cancel_right₀ _ hVk]

/-- Telescoping sum of per-period log-returns over $k = 0, \dots, N - 1$ equals
$\log(V(N) / V(0))$ when $V(k) > 0$ for all $k \le N$. -/
theorem sum_periodLogReturn_eq_log_div {V : ℕ → ℝ} {N : ℕ} (hV : ∀ k ≤ N, 0 < V k) :
    ∑ k ∈ Finset.range N, periodLogReturn V k = Real.log (V N / V 0) := by
  induction N with
  | zero => simp [div_self (hV 0 le_rfl).ne']
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (fun k hk ↦ hV k (hk.trans (Nat.le_succ N))),
      periodLogReturn_apply]
    have h0 : V 0 ≠ 0 := (hV 0 (Nat.zero_le (N + 1))).ne'
    have hN : V N ≠ 0 := (hV N (Nat.le_succ N)).ne'
    have hN1 : V (N + 1) ≠ 0 := (hV (N + 1) le_rfl).ne'
    rw [← Real.log_mul (div_ne_zero hN h0) (div_ne_zero hN1 hN)]
    congr 1
    field_simp

end AccountDynamics

/-! ### Data-driven log-optimal portfolio problem and concave program -/

section LogOptimalProgram

/-- Discrete expected logarithmic growth objective
$\sum_{j=1}^J p_j \log(1 + K^T x^j)$ for a portfolio $K \in \mathbb{R}^m$ under return
support points $x : \mathrm{Fin}\,J \to \mathrm{Fin}\,m \to \mathbb{R}$ and probability weights
$p : \mathrm{Fin}\,J \to \mathbb{R}$. -/
noncomputable def discreteExpectedLogGrowth {J m : ℕ} (x : Fin J → Fin m → ℝ)
    (p : Fin J → ℝ) (K : Fin m → ℝ) : ℝ :=
  ∑ j, p j * Real.log (1 + ∑ i, K i * x j i)

/-- Definitional unfolding of `discreteExpectedLogGrowth`. -/
theorem discreteExpectedLogGrowth_def {J m : ℕ} (x : Fin J → Fin m → ℝ)
    (p : Fin J → ℝ) (K : Fin m → ℝ) :
    discreteExpectedLogGrowth x p K = ∑ j, p j * Real.log (1 + ∑ i, K i * x j i) := rfl

/-- Pointwise evaluation formula for `discreteExpectedLogGrowth`. -/
@[simp, grind =]
lemma discreteExpectedLogGrowth_apply {J m : ℕ} (x : Fin J → Fin m → ℝ)
    (p : Fin J → ℝ) (K : Fin m → ℝ) :
    discreteExpectedLogGrowth x p K = ∑ j, p j * Real.log (1 + ∑ i, K i * x j i) := rfl

private lemma discreteExpectedLogGrowth_eq_mixtureLogLik {J m : ℕ}
    (x : Fin J → Fin m → ℝ) (p : Fin J → ℝ) {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m) :
    discreteExpectedLogGrowth x p K =
      PaperLib.Optimization.SimplexMixture.mixtureLogLik (fun j i ↦ 1 + x j i) p K := by
  rw [discreteExpectedLogGrowth_apply, PaperLib.Optimization.SimplexMixture.mixtureLogLik_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PaperLib.Optimization.SimplexMixture.linearResponse_apply,
    ← one_add_sum_mul_eq_sum_mul_one_add hK.2]

/-- Equivalence between `discreteExpectedLogGrowth x p K` and
`ProbabilityTheory.expectedLogGrowth` under `ProbabilityTheory.finiteWeightMeasure p`. -/
theorem discreteExpectedLogGrowth_eq_expectedLogGrowth {J m : ℕ}
    (x : Fin J → Fin m → ℝ) {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m) :
    discreteExpectedLogGrowth x p K =
      ProbabilityTheory.expectedLogGrowth
        (ProbabilityTheory.finiteWeightMeasure p) (fun i j ↦ 1 + x j i) K := by
  rw [ProbabilityTheory.expectedLogGrowth_def,
    ProbabilityTheory.integral_finiteWeightMeasure hp.1, dotProduct,
    discreteExpectedLogGrowth_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.portfolioLogGrowth_apply, ProbabilityTheory.portfolioGrossReturn_apply,
    ← one_add_sum_mul_eq_sum_mul_one_add hK.2]

/-- Expected per-period log-return $\mathbb{E}[g(k)]$ at stage $k$ under
`ProbabilityTheory.finiteWeightMeasure p` equals `discreteExpectedLogGrowth (X k) p K` whenever
$V_0 > 0$ and all return realizations satisfy $X_i(t, j) > -1$. -/
theorem integral_periodLogReturn_eq_discreteExpectedLogGrowth {J m : ℕ}
    {V₀ : ℝ} (hV₀ : 0 < V₀) {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m)
    (X : ℕ → Fin J → Fin m → ℝ) {k : ℕ} (hX : ∀ t ≤ k, ∀ j i, -1 < X t j i)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    (∫ j, periodLogReturn (constAccountValue V₀ K (fun t ↦ X t j)) k
        ∂(ProbabilityTheory.finiteWeightMeasure p)) =
      discreteExpectedLogGrowth (X k) p K := by
  rw [ProbabilityTheory.integral_finiteWeightMeasure hp.1, dotProduct,
    discreteExpectedLogGrowth_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hVk : 0 < constAccountValue V₀ K (fun t ↦ X t j) k :=
    accountValue_pos hV₀ fun t ht ↦ one_add_dotProduct_pos hK (hX t ht.le j)
  rw [periodLogReturn_accountValue hVk.ne']

/-- Concavity of `discreteExpectedLogGrowth x p` on `portfolioSimplex m` when $x_i^j > -1$
and $p_j \ge 0$. -/
theorem concaveOn_discreteExpectedLogGrowth {J m : ℕ} (x : Fin J → Fin m → ℝ)
    (hx : ∀ j i, -1 < x j i) (p : Fin J → ℝ) (hp : ∀ j, 0 ≤ p j) :
    ConcaveOn ℝ (portfolioSimplex m) (discreteExpectedLogGrowth x p) := by
  refine ⟨convex_portfolioSimplex m, fun K₁ hK₁ K₂ hK₂ a b ha hb hab ↦ ?_⟩
  have hcomb : a • K₁ + b • K₂ ∈ portfolioSimplex m :=
    convex_portfolioSimplex m hK₁ hK₂ ha hb hab
  let Kmat : Fin J → Fin m → ℝ := fun j i ↦ 1 + x j i
  have hpos : ∀ K ∈ portfolioSimplex m, ∀ j, p j ≠ 0 →
      0 < PaperLib.Optimization.SimplexMixture.linearResponse Kmat K j := fun K hK j _ ↦ by
    rw [PaperLib.Optimization.SimplexMixture.linearResponse_apply,
      ← one_add_sum_mul_eq_sum_mul_one_add hK.2]
    exact one_add_dotProduct_pos hK (hx j)
  have hconc := (PaperLib.Optimization.SimplexMixture.concaveOn_mixtureLogLik Kmat hp).2
    (hpos K₁ hK₁) (hpos K₂ hK₂) ha hb hab
  rwa [← discreteExpectedLogGrowth_eq_mixtureLogLik x p hK₁,
    ← discreteExpectedLogGrowth_eq_mixtureLogLik x p hK₂,
    ← discreteExpectedLogGrowth_eq_mixtureLogLik x p hcomb] at hconc

/-- Continuity of `discreteExpectedLogGrowth x p` on `portfolioSimplex m` when $x_i^j > -1$. -/
theorem continuousOn_discreteExpectedLogGrowth {J m : ℕ} (x : Fin J → Fin m → ℝ)
    (hx : ∀ j i, -1 < x j i) (p : Fin J → ℝ) :
    ContinuousOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) := by
  let Kmat : Fin J → Fin m → ℝ := fun j i ↦ 1 + x j i
  have hcont : ContinuousOn (PaperLib.Optimization.SimplexMixture.mixtureLogLik Kmat p)
      (portfolioSimplex m) := by
    refine (PaperLib.Optimization.SimplexMixture.continuousOn_mixtureLogLik Kmat p).mono
      fun K hK j _ ↦ ?_
    rw [PaperLib.Optimization.SimplexMixture.linearResponse_apply,
      ← one_add_sum_mul_eq_sum_mul_one_add hK.2]
    exact (one_add_dotProduct_pos hK (hx j)).ne'
  exact hcont.congr fun K hK ↦ discreteExpectedLogGrowth_eq_mixtureLogLik x p hK

/-- Existence of a log-optimal portfolio $K^* \in \mathcal{K}$ maximizing
`discreteExpectedLogGrowth x p` when $m > 0$ and $x_i^j > -1$. -/
theorem exists_isMaxOn_discreteExpectedLogGrowth {J m : ℕ} (hm : 0 < m)
    (x : Fin J → Fin m → ℝ) (hx : ∀ j i, -1 < x j i) (p : Fin J → ℝ) :
    ∃ KStar ∈ portfolioSimplex m,
      IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) KStar :=
  (isCompact_portfolioSimplex m).exists_isMaxOn (nonempty_portfolioSimplex hm)
    (continuousOn_discreteExpectedLogGrowth x hx p)

/-- Existence of a log-optimal portfolio $K^* \in \mathcal{K}$ for $m \ge 2$ assets. -/
theorem exists_isMaxOn_discreteExpectedLogGrowth_of_two_le {J m : ℕ} (hm : 2 ≤ m)
    (x : Fin J → Fin m → ℝ) (hx : ∀ j i, -1 < x j i) (p : Fin J → ℝ) :
    ∃ KStar ∈ portfolioSimplex m,
      IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) KStar :=
  exists_isMaxOn_discreteExpectedLogGrowth (by omega) x hx p

private lemma isMaxOn_iff_isLogOptimalPortfolio {J m : ℕ}
    (x : Fin J → Fin m → ℝ) (hx : ∀ j i, -1 < x j i)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {KStar : Fin m → ℝ} (hKStar : KStar ∈ portfolioSimplex m) :
    IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) KStar ↔
      ProbabilityTheory.IsLogOptimalPortfolio
        (ProbabilityTheory.finiteWeightMeasure p) (fun i j ↦ 1 + x j i) KStar := by
  let P : MeasureTheory.Measure (Fin J) := ProbabilityTheory.finiteWeightMeasure p
  let R : Fin m → Fin J → ℝ := fun i j ↦ 1 + x j i
  have hR_pos : ∀ᵐ j ∂P, ∀ i, 0 < R i j :=
    MeasureTheory.ae_of_all P fun j i ↦ by dsimp only [R]; linarith [hx j i]
  have h_int : ∀ K, ProbabilityTheory.IsProbDist K →
      ProbabilityTheory.IntegrableLogGrowth P R K :=
    fun K _ ↦ ProbabilityTheory.integrableLogGrowth_of_finite R K
  have hadm_iff : ∀ K, ProbabilityTheory.IsAdmissibleKellyPortfolio P R K ↔
      K ∈ portfolioSimplex m := fun K ↦
    (ProbabilityTheory.isAdmissibleKellyPortfolio_iff_isProbDist hR_pos h_int).trans
      mem_portfolioSimplex_iff_isProbDist.symm
  rw [isMaxOn_iff, ProbabilityTheory.isLogOptimalPortfolio_iff,
    and_iff_right ((hadm_iff KStar).mpr hKStar)]
  refine ⟨fun h K hK ↦ ?_, fun h K hK ↦ ?_⟩
  · have hKm : K ∈ portfolioSimplex m := (hadm_iff K).mp hK
    rw [← discreteExpectedLogGrowth_eq_expectedLogGrowth x hp hKm,
      ← discreteExpectedLogGrowth_eq_expectedLogGrowth x hp hKStar]
    exact h K hKm
  · rw [discreteExpectedLogGrowth_eq_expectedLogGrowth x hp hK,
      discreteExpectedLogGrowth_eq_expectedLogGrowth x hp hKStar]
    exact h K ((hadm_iff K).mpr hK)

private lemma integral_div_finiteWeightMeasure_eq {J m : ℕ}
    (x : Fin J → Fin m → ℝ) {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {KStar : Fin m → ℝ} (hKStar : KStar ∈ portfolioSimplex m) (i : Fin m) :
    (∫ j, (1 + x j i) /
        ProbabilityTheory.portfolioGrossReturn KStar (fun i' j' ↦ 1 + x j' i') j
        ∂(ProbabilityTheory.finiteWeightMeasure p)) =
      ∑ j, p j * ((1 + x j i) / (1 + ∑ l, KStar l * x j l)) := by
  rw [ProbabilityTheory.integral_finiteWeightMeasure hp.1, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ProbabilityTheory.portfolioGrossReturn_apply,
    ← one_add_sum_mul_eq_sum_mul_one_add hKStar.2]

/-- Necessary and sufficient Karush–Kuhn–Tucker optimality condition for
`discreteExpectedLogGrowth x p` on `portfolioSimplex m`, bridged via
`ProbabilityTheory.isLogOptimalPortfolio_iff_integral_div_le_one`. -/
theorem isMaxOn_discreteExpectedLogGrowth_iff_kkt {J m : ℕ}
    (x : Fin J → Fin m → ℝ) (hx : ∀ j i, -1 < x j i)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {KStar : Fin m → ℝ} (hKStar : KStar ∈ portfolioSimplex m) :
    IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) KStar ↔
      ∀ i, ∑ j, p j * ((1 + x j i) / (1 + ∑ l, KStar l * x j l)) ≤ 1 := by
  let P : MeasureTheory.Measure (Fin J) := ProbabilityTheory.finiteWeightMeasure p
  let _ : MeasureTheory.IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hp.1 hp.2
  let R : Fin m → Fin J → ℝ := fun i j ↦ 1 + x j i
  have hR_pos : ∀ᵐ j ∂P, ∀ i, 0 < R i j :=
    MeasureTheory.ae_of_all P fun j i ↦ by dsimp only [R]; linarith [hx j i]
  have hR_nonneg : ∀ i, 0 ≤ᵐ[P] R i := fun i ↦
    MeasureTheory.ae_of_all P fun j ↦ by simp only [Pi.zero_apply, R]; linarith [hx j i]
  have hadm : ProbabilityTheory.IsAdmissibleKellyPortfolio P R KStar :=
    (ProbabilityTheory.isAdmissibleKellyPortfolio_iff_isProbDist hR_pos
      (fun K _ ↦ ProbabilityTheory.integrableLogGrowth_of_finite R K)).mpr
      (mem_portfolioSimplex_iff_isProbDist.mp hKStar)
  rw [isMaxOn_iff_isLogOptimalPortfolio x hx hp hKStar,
    ProbabilityTheory.isLogOptimalPortfolio_iff_integral_div_le_one hadm hR_nonneg
      (fun _ ↦ MeasureTheory.Integrable.of_finite)]
  dsimp only [P, R]
  simp_rw [integral_div_finiteWeightMeasure_eq x hp hKStar]

/-- Complementary slackness equality at a log-optimal portfolio $K^* \in \mathcal{K}$: every
asset receiving strictly positive weight $K^*_i > 0$ satisfies
$\sum_{j=1}^J p_j \frac{1 + x_i^j}{1 + K^{*T} x^j} = 1$. -/
theorem discreteExpectedLogGrowth_kkt_eq_of_pos {J m : ℕ}
    {x : Fin J → Fin m → ℝ} (hx : ∀ j i, -1 < x j i)
    {p : Fin J → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    {KStar : Fin m → ℝ} (hKStar : KStar ∈ portfolioSimplex m)
    (hmax : IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) KStar)
    {i : Fin m} (hi : 0 < KStar i) :
    ∑ j, p j * ((1 + x j i) / (1 + ∑ l, KStar l * x j l)) = 1 := by
  let P : MeasureTheory.Measure (Fin J) := ProbabilityTheory.finiteWeightMeasure p
  let _ : MeasureTheory.IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hp.1 hp.2
  let R : Fin m → Fin J → ℝ := fun i' j ↦ 1 + x j i'
  have hR_nonneg : ∀ i', 0 ≤ᵐ[P] R i' := fun i' ↦
    MeasureTheory.ae_of_all P fun j ↦ by simp only [Pi.zero_apply, R]; linarith [hx j i']
  have hopt : ProbabilityTheory.IsLogOptimalPortfolio P R KStar :=
    (isMaxOn_iff_isLogOptimalPortfolio x hx hp hKStar).mp hmax
  rw [← integral_div_finiteWeightMeasure_eq x hp hKStar i]
  exact hopt.integral_div_eq_one_of_pos hR_nonneg
    (fun _ ↦ MeasureTheory.Integrable.of_finite) hi

/-- Uniqueness of the log-optimal portfolio in `portfolioSimplex m` under affine separation of
portfolio returns on the positive-probability support $\{j : p_j > 0\}$, proved via strict
concavity of `Real.log` on $(0, \infty)$. -/
theorem eq_of_isMaxOn_discreteExpectedLogGrowth {J m : ℕ}
    (x : Fin J → Fin m → ℝ) (hx : ∀ j i, -1 < x j i)
    (p : Fin J → ℝ) (hp : ∀ j, 0 ≤ p j)
    (hsep : ∀ K₁ ∈ portfolioSimplex m, ∀ K₂ ∈ portfolioSimplex m,
      (∀ j, 0 < p j → ∑ i, K₁ i * x j i = ∑ i, K₂ i * x j i) → K₁ = K₂)
    {K₁ K₂ : Fin m → ℝ} (hK₁ : K₁ ∈ portfolioSimplex m) (hK₂ : K₂ ∈ portfolioSimplex m)
    (hmax₁ : IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) K₁)
    (hmax₂ : IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex m) K₂) :
    K₁ = K₂ := by
  refine hsep K₁ hK₁ K₂ hK₂ fun j hj ↦ ?_
  let Kmid : Fin m → ℝ := (1 / 2 : ℝ) • K₁ + (1 / 2 : ℝ) • K₂
  have hKmid : Kmid ∈ portfolioSimplex m :=
    convex_portfolioSimplex m hK₁ hK₂ (by norm_num) (by norm_num) (by norm_num)
  let g₁ : Fin J → ℝ := fun t ↦ 1 + ∑ i, K₁ i * x t i
  let g₂ : Fin J → ℝ := fun t ↦ 1 + ∑ i, K₂ i * x t i
  let gmid : Fin J → ℝ := fun t ↦ 1 + ∑ i, Kmid i * x t i
  have hg₁ : ∀ t, 0 < g₁ t := fun t ↦ one_add_dotProduct_pos hK₁ (hx t)
  have hg₂ : ∀ t, 0 < g₂ t := fun t ↦ one_add_dotProduct_pos hK₂ (hx t)
  have hgmid_eq : ∀ t, gmid t = (1 / 2 : ℝ) * g₁ t + (1 / 2 : ℝ) * g₂ t := fun t ↦ by
    dsimp only [gmid, g₁, g₂, Kmid]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  have hterm_nonneg : ∀ t ∈ Finset.univ,
      0 ≤ p t * (Real.log (gmid t) - ((1 / 2 : ℝ) * Real.log (g₁ t) +
        (1 / 2 : ℝ) * Real.log (g₂ t))) := fun t _ ↦ by
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.mpr (hg₁ t)) (Set.mem_Ioi.mpr (hg₂ t))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hconc
    rw [← hgmid_eq t] at hconc
    exact mul_nonneg (hp t) (sub_nonneg.mpr hconc)
  have hsum_nonpos :
      (∑ t, p t * (Real.log (gmid t) - ((1 / 2 : ℝ) * Real.log (g₁ t) +
        (1 / 2 : ℝ) * Real.log (g₂ t)))) ≤ 0 := by
    have h_eq :
        (∑ t, p t * (Real.log (gmid t) - ((1 / 2 : ℝ) * Real.log (g₁ t) +
          (1 / 2 : ℝ) * Real.log (g₂ t)))) =
          discreteExpectedLogGrowth x p Kmid -
            ((1 / 2 : ℝ) * discreteExpectedLogGrowth x p K₁ +
              (1 / 2 : ℝ) * discreteExpectedLogGrowth x p K₂) := by
      simp only [discreteExpectedLogGrowth_apply, gmid, g₁, g₂]
      simp_rw [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.mul_sum]
      refine congrArg₂ (· - ·) rfl (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun t _ ↦ by ring)
        (Finset.sum_congr rfl fun t _ ↦ by ring))
    rw [h_eq]
    have h1 : discreteExpectedLogGrowth x p Kmid ≤ discreteExpectedLogGrowth x p K₁ :=
      hmax₁ hKmid
    have h2 : discreteExpectedLogGrowth x p Kmid ≤ discreteExpectedLogGrowth x p K₂ :=
      hmax₂ hKmid
    linarith
  have hsum_zero :
      (∑ t, p t * (Real.log (gmid t) - ((1 / 2 : ℝ) * Real.log (g₁ t) +
        (1 / 2 : ℝ) * Real.log (g₂ t)))) = 0 :=
    le_antisymm hsum_nonpos (Finset.sum_nonneg hterm_nonneg)
  have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero
    j (Finset.mem_univ j)
  have hlog_eq : Real.log (gmid j) =
      (1 / 2 : ℝ) * Real.log (g₁ j) + (1 / 2 : ℝ) * Real.log (g₂ j) := by
    linarith [(mul_eq_zero.mp hj_zero).resolve_left hj.ne']
  have hg_eq : g₁ j = g₂ j := by
    by_contra hne
    have hlt := strictConcaveOn_log_Ioi.2
      (Set.mem_Ioi.mpr (hg₁ j)) (Set.mem_Ioi.mpr (hg₂ j)) hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hlt
    rw [← hgmid_eq j] at hlt
    linarith
  dsimp only [g₁, g₂] at hg_eq
  linarith

end LogOptimalProgram

/-! ### Generality of time-varying strategies over constant portfolio weights -/

section TimeVaryingGenerality

private lemma abs_one_add_dotProduct_le {m : ℕ} {K x : Fin m → ℝ}
    (hK : K ∈ portfolioSimplex m) :
    |1 + ∑ i, K i * x i| ≤ 1 + ∑ i, |x i| := by
  calc |1 + ∑ i, K i * x i|
      ≤ |1| + |∑ i, K i * x i| := abs_add_le 1 _
    _ ≤ 1 + ∑ i, |K i * x i| := by
        rw [abs_one]
        exact add_le_add_right (Finset.abs_sum_le_sum_abs _ _) 1
    _ = 1 + ∑ i, K i * |x i| := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hK.1 i)]
    _ ≤ 1 + ∑ i, 1 * |x i| := by
        refine add_le_add_right (Finset.sum_le_sum fun i _ ↦ ?_) 1
        exact mul_le_mul_of_nonneg_right (portfolioSimplex_mem_Icc hK i).2 (abs_nonneg _)
    _ = 1 + ∑ i, |x i| := by simp

private lemma abs_accountValue_le {m : ℕ} (V₀ : ℝ) {K : ℕ → Fin m → ℝ}
    (hK : ∀ k, K k ∈ portfolioSimplex m) (X : ℕ → Fin m → ℝ) (N : ℕ) :
    |accountValue V₀ K X N| ≤ |V₀| * ∏ k ∈ Finset.range N, (1 + ∑ i, |X k i|) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [accountValue_succ, abs_mul, Finset.prod_range_succ]
    calc |1 + ∑ i, K N i * X N i| * |accountValue V₀ K X N|
        ≤ (1 + ∑ i, |X N i|) * (|V₀| * ∏ k ∈ Finset.range N, (1 + ∑ i, |X k i|)) :=
          mul_le_mul (abs_one_add_dotProduct_le (hK N)) ih (abs_nonneg _)
            (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ ↦ abs_nonneg _))
      _ = |V₀| * ((∏ k ∈ Finset.range N, (1 + ∑ i, |X k i|)) * (1 + ∑ i, |X N i|)) := by ring

/-- Any constant simplex portfolio $K \in \mathcal{K}$ defines a time-varying simplex strategy
`fun _ ↦ K` achieving identical account value, so its terminal wealth is at most the supremum
over all time-varying simplex strategies. -/
theorem constAccountValue_le_sup_timeVarying {m : ℕ} (V₀ : ℝ)
    {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m) (X : ℕ → Fin m → ℝ) (N : ℕ) :
    constAccountValue V₀ K X N ≤
      sSup {v : ℝ | ∃ Ktv : ℕ → Fin m → ℝ,
        (∀ k, Ktv k ∈ portfolioSimplex m) ∧ v = accountValue V₀ Ktv X N} := by
  refine le_csSup ⟨|V₀| * ∏ k ∈ Finset.range N, (1 + ∑ i, |X k i|), ?_⟩
    ⟨fun _ ↦ K, fun _ ↦ hK, rfl⟩
  rintro v ⟨Ktv, hKtv, rfl⟩
  exact (le_abs_self _).trans (abs_accountValue_le V₀ hKtv X N)

/-- Any constant simplex portfolio $K \in \mathcal{K}$ achieves cumulative realized log-return over
stages $0, \dots, N - 1$ at most the supremum over all time-varying simplex strategies. -/
theorem sum_log_const_le_timeVarying {m N : ℕ} {V₀ : ℝ} (hV₀ : 0 < V₀)
    {K : Fin m → ℝ} (hK : K ∈ portfolioSimplex m) {X : ℕ → Fin m → ℝ}
    (hX : ∀ k < N, ∀ i, -1 < X k i) :
    (∑ k ∈ Finset.range N, periodLogReturn (constAccountValue V₀ K X) k) ≤
      sSup {g : ℝ | ∃ Ktv : ℕ → Fin m → ℝ,
        (∀ k, Ktv k ∈ portfolioSimplex m) ∧
          g = ∑ k ∈ Finset.range N, periodLogReturn (accountValue V₀ Ktv X) k} := by
  refine le_csSup ⟨∑ k ∈ Finset.range N, Real.log (1 + ∑ i, |X k i|), ?_⟩
    ⟨fun _ ↦ K, fun _ ↦ hK, rfl⟩
  rintro g ⟨Ktv, hKtv, rfl⟩
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have hVk_pos : 0 < accountValue V₀ Ktv X k :=
    accountValue_pos hV₀ fun t ht ↦ one_add_dotProduct_pos (hKtv t) (hX t (ht.trans hkN))
  rw [periodLogReturn_accountValue hVk_pos.ne']
  exact Real.log_le_log (one_add_dotProduct_pos (hKtv k) (hX k hkN))
    ((le_abs_self _).trans (abs_one_add_dotProduct_le (hKtv k)))

end TimeVaryingGenerality

/-! ### Non-vacuity benchmark witness on a two-asset market -/

section BenchmarkWitness

/-- On a two-asset market (`Fin 2`) with a riskless asset ($r = 0$) and an equiprobable risky
stock taking returns $+1$ and $-1/2$, the half-Kelly portfolio $K^* = (1/2, 1/2)$ is the unique
global maximizer of `discreteExpectedLogGrowth` on `portfolioSimplex 2`. -/
theorem existsUnique_isMaxOn_binaryKellyBenchmark :
    let x : Fin 2 → Fin 2 → ℝ := fun j i ↦ if i = 0 then 0 else if j = 0 then 1 else -(1 / 2)
    let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let KStar : Fin 2 → ℝ := fun _ ↦ 1 / 2
    KStar ∈ portfolioSimplex 2 ∧
      IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex 2) KStar ∧
      ∀ K ∈ portfolioSimplex 2,
        IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex 2) K → K = KStar := by
  intro x p KStar
  have hKStar : KStar ∈ portfolioSimplex 2 := by
    refine mem_portfolioSimplex_iff.mpr ⟨fun _ ↦ by norm_num [KStar], ?_⟩
    simp [KStar]
  have hp : ProbabilityTheory.IsProbDist p := by
    refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun _ ↦ by norm_num [p], ?_⟩
    simp [p]
  have hx : ∀ j i, -1 < x j i := fun j i ↦ by
    fin_cases j <;> fin_cases i <;> norm_num [x]
  have hmax : IsMaxOn (discreteExpectedLogGrowth x p) (portfolioSimplex 2) KStar := by
    rw [isMaxOn_discreteExpectedLogGrowth_iff_kkt x hx hp hKStar]
    intro i
    fin_cases i <;>
    · simp only [Fin.sum_univ_two, p, x, KStar]
      norm_num
  refine ⟨hKStar, hmax, fun K hK hmaxK ↦ ?_⟩
  refine eq_of_isMaxOn_discreteExpectedLogGrowth x hx p hp.1 ?_ hK hKStar hmaxK hmax
  intro K₁ hK₁ K₂ hK₂ heq
  have h0 : ∑ i, K₁ i * x 0 i = ∑ i, K₂ i * x 0 i := heq 0 (by norm_num [p])
  simp only [Fin.sum_univ_two, x] at h0
  norm_num at h0
  have hs1 : K₁ 0 + K₁ 1 = 1 := by simpa [Fin.sum_univ_two] using hK₁.2
  have hs2 : K₂ 0 + K₂ 1 = 1 := by simpa [Fin.sum_univ_two] using hK₂.2
  ext i
  fin_cases i
  · dsimp; linarith
  · exact h0

end BenchmarkWitness

end Papers.arxiv_2206_12148
