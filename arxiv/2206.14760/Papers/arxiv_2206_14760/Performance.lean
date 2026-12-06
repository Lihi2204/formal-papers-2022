module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14760.Defs

import PaperLib.Optimization.BoxProjection.Basic
import Papers.arxiv_2206_14760.CardinalitySupport

/-!
# Benchmark Feasibility, Dynamic Drift Weights, Transaction Costs, and Ex-Post Measures

Formalization of Section 4 (`ArXiv_KPS.tex:645-940`, Subsections 4.1 and 4.2) of Kaucic, Piccotto,
Sbaiz, and Valentinuz (`arXiv:2206.14760v1`):

1. **Benchmark universes & box-simplex feasibility (Section 4.1–4.2, Table 1)**:
   - Concrete market universe sizes `sp500Count` (`457`), `russell2000Count` (`1318`),
     `russell3000Count` (`2151`), and `msciWorldCount` (`1119`) with cardinalities
     `msciCardinalities` (`{335, 167, 55, 22}`), verifying non-emptiness of `cardBoxSimplexSet`
     under `l_i = 0.001` and `u_i = 0.05` (`experiment_box_bounds_feasible`,
     `orlib_boxSimplex_feasible_witness`, `msci_boxSimplex_feasible_witness`).
2. **Dynamic rebalancing & self-financing drift weights (Eqs. (4.1)–(4.2))**:
   - Pre-rebalance drifted weight vector `driftedWeights` ($\vec x_{t^-}$ in Eq. (4.2)),
     preserving nonnegativity and `SatisfiesBudget` (`driftedWeights_budget`,
     `driftedWeights_nonneg`).
3. **Piecewise transaction cost schedule (Table 6)**:
   - Asset-level trading commission `segmentCost` across dollar thresholds `8000`, `50000`,
     `100000`, `200000` and total portfolio rebalancing cost `transactionCost`, with nonnegativity,
     `500`-dollar per-asset cap, and zero-cost identity at zero turnover.
4. **Ex-post profitability & risk-adjusted measures (Eqs. (4.3)–(4.8))**:
   - `exPostMean`, `exPostStd`, `exPostSharpe` (Eq. (4.3)), `omegaRatio` (Eq. (4.4)),
     recursive `netWealth` (Eq. (4.5)), `portfolioCAGR` (Eq. (4.6)), running `peakWealth` and
     `drawdown` (Eq. (4.7)), percentage cost drag `costImpactPct` (Eq. (4.8)), and multi-period
     witness `exPost_performance_witness`.

## Main declarations

- `Papers.arxiv_2206_14760.sp500Count`, `Papers.arxiv_2206_14760.russell2000Count`,
  `Papers.arxiv_2206_14760.russell3000Count`, `Papers.arxiv_2206_14760.msciWorldCount`,
  `Papers.arxiv_2206_14760.msciCardinalities`
- `Papers.arxiv_2206_14760.experiment_box_bounds_feasible`,
  `Papers.arxiv_2206_14760.orlib_boxSimplex_feasible_witness`,
  `Papers.arxiv_2206_14760.msci_boxSimplex_feasible_witness`
- `Papers.arxiv_2206_14760.driftedWeights`, `Papers.arxiv_2206_14760.driftedWeights_budget`,
  `Papers.arxiv_2206_14760.segmentCost`, `Papers.arxiv_2206_14760.transactionCost`
- `Papers.arxiv_2206_14760.exPostMean`, `Papers.arxiv_2206_14760.exPostStd`,
  `Papers.arxiv_2206_14760.exPostSharpe`, `Papers.arxiv_2206_14760.omegaRatio`,
  `Papers.arxiv_2206_14760.netWealth`, `Papers.arxiv_2206_14760.portfolioCAGR`,
  `Papers.arxiv_2206_14760.peakWealth`, `Papers.arxiv_2206_14760.drawdown`,
  `Papers.arxiv_2206_14760.costImpactPct`, `Papers.arxiv_2206_14760.exPost_performance_witness`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Section 4:
  - Table 1 & Sec. 4.1 (ll. 650–670):
    `Papers.arxiv_2206_14760.sp500Count`, `Papers.arxiv_2206_14760.russell2000Count`,
    `Papers.arxiv_2206_14760.russell3000Count`,
    `Papers.arxiv_2206_14760.orlib_boxSimplex_feasible_witness`
  - Sec. 4.2.1, Eqs. (4.1)–(4.2), Table 6 (ll. 823–856):
    `Papers.arxiv_2206_14760.msciWorldCount`, `Papers.arxiv_2206_14760.msciCardinalities`,
    `Papers.arxiv_2206_14760.msci_boxSimplex_feasible_witness`,
    `Papers.arxiv_2206_14760.driftedWeights`, `Papers.arxiv_2206_14760.segmentCost`,
    `Papers.arxiv_2206_14760.transactionCost`
  - Sec. 4.2.2, Eqs. (4.3)–(4.8) (ll. 860–889):
    `Papers.arxiv_2206_14760.exPostSharpe`, `Papers.arxiv_2206_14760.omegaRatio`,
    `Papers.arxiv_2206_14760.netWealth`, `Papers.arxiv_2206_14760.portfolioCAGR`,
    `Papers.arxiv_2206_14760.drawdown`, `Papers.arxiv_2206_14760.costImpactPct`

## Formalization Notes

- `segmentCost` resolves the integer-dollar bracket gaps of Table 6 (`ArXiv_KPS.tex:841-856`) on
  `ℝ` using half-open intervals `(0, 8000)`, `[8000, 50000)`, `[50000, 100000)`,
  `[100000, 200000)`, and `[200000, ∞)`, with `0` for `tradeAmt ≤ 0` so zero-turnover assets
  incur no fee.
- `exPostStd` uses the unbiased sample standard deviation denominator `(T - 1)` (guarded to `0` for
  `T ≤ 1`) for `σ^{out}` in Eq. (4.3) (`ArXiv_KPS.tex:860-864`). See
  `README.md#formalization-notes` (Item 7).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2206_14760

section BenchmarksAndFeasibility

/-- Constituent count `457` of the S&P 500 benchmark universe. -/
@[nolint defsWithUnderscore]
def sp500Count : ℕ := 457

/-- Constituent count `1318` of the Russell 2000 benchmark universe. -/
@[nolint defsWithUnderscore]
def russell2000Count : ℕ := 1318

/-- Constituent count `2151` of the Russell 3000 benchmark universe. -/
@[nolint defsWithUnderscore]
def russell3000Count : ℕ := 2151

/-- Constituent count `1119` of the MSCI World investible universe. -/
@[nolint defsWithUnderscore]
def msciWorldCount : ℕ := 1119

/-- Tested portfolio cardinalities `{335, 167, 55, 22}` for the MSCI World universe. -/
@[nolint defsWithUnderscore]
def msciCardinalities : Finset ℕ := {335, 167, 55, 22}

/-- Any cardinality `k ∈ [20, 1000]` in an `n`-asset universe (`k ≤ n`) admits a `k`-element
support `K` with nonempty `cardBoxSimplexSet` under uniform bounds `l_i = 0.001` and `u_i = 0.05`.
-/
theorem experiment_box_bounds_feasible {k n : ℕ} (hk_lo : 20 ≤ k) (hk_hi : k ≤ 1000)
    (hkn : k ≤ n) :
    ∃ K : Finset (Fin n), K.card = k ∧
      (cardBoxSimplexSet K (fun _ ↦ (1 / 1000 : ℝ)) (fun _ ↦ (1 / 20 : ℝ))).Nonempty := by
  obtain ⟨K, hKsub, hKcard⟩ :=
    Finset.exists_subset_card_eq (s := Finset.univ (α := Fin n)) (by simpa using hkn)
  refine ⟨K, hKcard, ?_⟩
  let lK : K → ℝ := fun _ ↦ (1 / 1000 : ℝ)
  let uK : K → ℝ := fun _ ↦ (1 / 20 : ℝ)
  have hneK : (BoxProjection.boxSimplexSet lK uK 1).Nonempty := by
    rw [BoxProjection.boxSimplexSet_nonempty_iff]
    refine ⟨fun _ ↦ by norm_num [lK, uK], ?_, ?_⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hKcard, nsmul_eq_mul, lK]
      have hk_le : (k : ℝ) ≤ 1000 := Nat.cast_le.mpr hk_hi
      linarith
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, hKcard, nsmul_eq_mul, uK]
      have hk_ge : (20 : ℝ) ≤ k := Nat.cast_le.mpr hk_lo
      linarith
  obtain ⟨z, hz⟩ := hneK
  rw [BoxProjection.mem_boxSimplexSet_iff, BoxProjection.isBoxSimplexFeasible_iff] at hz
  refine ⟨embedSubset K z,
    mem_cardBoxSimplexSet_iff.mpr ⟨fun i hiK ↦ Or.inr ?_, fun i hiK ↦ ?_, ?_⟩⟩
  · simpa [embedSubset_apply, hiK, lK, uK] using hz.1 ⟨i, hiK⟩
  · simp [embedSubset_apply, hiK]
  · rw [sum_embedSubset, hz.2]

/-- Non-emptiness of the 30% cardinality box-simplex feasible sets (`k = ⌊0.3 n⌋`) for all three
OR-Library benchmark universes (`sp500Count`, `russell2000Count`, `russell3000Count`). -/
theorem orlib_boxSimplex_feasible_witness :
    (∃ K : Finset (Fin sp500Count), K.card = 3 * sp500Count / 10 ∧
      (cardBoxSimplexSet K (fun _ ↦ (1 / 1000 : ℝ)) (fun _ ↦ (1 / 20 : ℝ))).Nonempty) ∧
    (∃ K : Finset (Fin russell2000Count), K.card = 3 * russell2000Count / 10 ∧
      (cardBoxSimplexSet K (fun _ ↦ (1 / 1000 : ℝ)) (fun _ ↦ (1 / 20 : ℝ))).Nonempty) ∧
    (∃ K : Finset (Fin russell3000Count), K.card = 3 * russell3000Count / 10 ∧
      (cardBoxSimplexSet K (fun _ ↦ (1 / 1000 : ℝ)) (fun _ ↦ (1 / 20 : ℝ))).Nonempty) := by
  refine ⟨?_, ?_, ?_⟩
  · exact experiment_box_bounds_feasible (by norm_num [sp500Count]) (by norm_num [sp500Count])
      (by norm_num [sp500Count])
  · exact experiment_box_bounds_feasible (by norm_num [russell2000Count])
      (by norm_num [russell2000Count]) (by norm_num [russell2000Count])
  · exact experiment_box_bounds_feasible (by norm_num [russell3000Count])
      (by norm_num [russell3000Count]) (by norm_num [russell3000Count])

/-- Non-emptiness of `cardBoxSimplexSet` on `msciWorldCount = 1119` for every cardinality in
`msciCardinalities = {335, 167, 55, 22}` under `l_i = 0.001` and `u_i = 0.05`. -/
theorem msci_boxSimplex_feasible_witness :
    ∀ k ∈ msciCardinalities,
      ∃ K : Finset (Fin msciWorldCount), K.card = k ∧
        (cardBoxSimplexSet K (fun _ ↦ (1 / 1000 : ℝ)) (fun _ ↦ (1 / 20 : ℝ))).Nonempty := by
  intro k hk
  simp only [msciCardinalities, Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact experiment_box_bounds_feasible (by norm_num) (by norm_num) (by norm_num [msciWorldCount])
  · exact experiment_box_bounds_feasible (by norm_num) (by norm_num) (by norm_num [msciWorldCount])
  · exact experiment_box_bounds_feasible (by norm_num) (by norm_num) (by norm_num [msciWorldCount])
  · exact experiment_box_bounds_feasible (by norm_num) (by norm_num) (by norm_num [msciWorldCount])

end BenchmarksAndFeasibility

section DriftAndTransactionCosts

variable {n : ℕ}

/-- Self-financing drifted pre-rebalancing weight vector
$x_{t^-, i} = (x_{t-1, i} R^g_{t-1, i}) / \sum_j x_{t-1, j} R^g_{t-1, j}$, guarded to `0` when the
gross portfolio return denominator vanishes. -/
@[nolint defsWithUnderscore]
noncomputable def driftedWeights (xPrev : EuclideanSpace ℝ (Fin n)) (grossRet : Fin n → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  let den := ∑ j : Fin n, xPrev j * grossRet j
  if den = 0 then 0
  else WithLp.toLp 2 fun i ↦ (xPrev i * grossRet i) / den

lemma driftedWeights_def (xPrev : EuclideanSpace ℝ (Fin n)) (grossRet : Fin n → ℝ) :
    driftedWeights xPrev grossRet =
      if ∑ j : Fin n, xPrev j * grossRet j = 0 then 0
      else WithLp.toLp 2 fun i ↦
        (xPrev i * grossRet i) / (∑ j : Fin n, xPrev j * grossRet j) := by rfl

/-- Whenever the gross portfolio return is nonzero, `driftedWeights` satisfies `SatisfiesBudget`. -/
theorem driftedWeights_budget {xPrev : EuclideanSpace ℝ (Fin n)} {grossRet : Fin n → ℝ}
    (hden : ∑ j : Fin n, xPrev j * grossRet j ≠ 0) :
    SatisfiesBudget (driftedWeights xPrev grossRet) := by
  rw [satisfiesBudget_iff, driftedWeights_def, ite_eq_right_iff.mpr fun h ↦ (hden h).elim]
  change (∑ i : Fin n, (xPrev i * grossRet i) / ∑ j : Fin n, xPrev j * grossRet j) = 1
  rw [← Finset.sum_div, div_self hden]

/-- Nonnegativity of `driftedWeights` when prior weights and gross returns are nonnegative and
gross portfolio return is positive. -/
lemma driftedWeights_nonneg {xPrev : EuclideanSpace ℝ (Fin n)} {grossRet : Fin n → ℝ}
    (hx : ∀ i, 0 ≤ xPrev i) (hr : ∀ i, 0 ≤ grossRet i)
    (hden : 0 < ∑ j : Fin n, xPrev j * grossRet j) (i : Fin n) :
    0 ≤ driftedWeights xPrev grossRet i := by
  rw [driftedWeights_def, ite_eq_right_iff.mpr fun h ↦ (hden.ne' h).elim]
  change 0 ≤ (xPrev i * grossRet i) / ∑ j : Fin n, xPrev j * grossRet j
  exact div_nonneg (mul_nonneg (hx i) (hr i)) hden.le

/-- Piecewise dollar transaction cost schedule on traded dollar amount `tradeAmt` (returning `0`
for `tradeAmt ≤ 0`, fixed fee `40` on `(0, 8000)`, `0.5%` on `[8000, 50000)`, `0.4%` on
`[50000, 100000)`, `0.25%` on `[100000, 200000)`, and fixed fee `400` on `[200000, ∞)`). -/
@[nolint defsWithUnderscore]
noncomputable def segmentCost (tradeAmt : ℝ) : ℝ :=
  if tradeAmt ≤ 0 then 0
  else if tradeAmt < 8000 then 40
  else if tradeAmt < 50000 then (5 / 1000 : ℝ) * tradeAmt
  else if tradeAmt < 100000 then (4 / 1000 : ℝ) * tradeAmt
  else if tradeAmt < 200000 then (25 / 10000 : ℝ) * tradeAmt
  else 400

lemma segmentCost_def (tradeAmt : ℝ) :
    segmentCost tradeAmt =
      if tradeAmt ≤ 0 then 0
      else if tradeAmt < 8000 then 40
      else if tradeAmt < 50000 then (5 / 1000 : ℝ) * tradeAmt
      else if tradeAmt < 100000 then (4 / 1000 : ℝ) * tradeAmt
      else if tradeAmt < 200000 then (25 / 10000 : ℝ) * tradeAmt
      else 400 := by rfl

lemma segmentCost_nonneg (tradeAmt : ℝ) : 0 ≤ segmentCost tradeAmt := by
  rw [segmentCost_def]
  split_ifs <;> linarith

lemma segmentCost_le_500 {tradeAmt : ℝ} : segmentCost tradeAmt ≤ 500 := by
  rw [segmentCost_def]
  split_ifs <;> linarith

/-- Total portfolio rebalancing transaction cost $\lambda(x_t, x_{t^-})$ summed across all `n`
assets at portfolio wealth `wealth`. -/
@[nolint defsWithUnderscore]
noncomputable def transactionCost (wealth : ℝ) (xCurr xDrift : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, segmentCost (wealth * |xCurr i - xDrift i|)

lemma transactionCost_def (wealth : ℝ) (xCurr xDrift : EuclideanSpace ℝ (Fin n)) :
    transactionCost wealth xCurr xDrift =
      ∑ i : Fin n, segmentCost (wealth * |xCurr i - xDrift i|) := by rfl

lemma transactionCost_nonneg (wealth : ℝ) (xCurr xDrift : EuclideanSpace ℝ (Fin n)) :
    0 ≤ transactionCost wealth xCurr xDrift := by
  rw [transactionCost_def]
  exact Finset.sum_nonneg fun _ _ ↦ segmentCost_nonneg _

@[simp]
lemma transactionCost_self (wealth : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    transactionCost wealth x x = 0 := by
  rw [transactionCost_def]
  refine Finset.sum_eq_zero fun _ _ ↦ ?_
  simp [segmentCost_def]

end DriftAndTransactionCosts

section ExPostPerformance

/-- Sample arithmetic mean $\mu^{out} = \frac{1}{T} \sum_{t} r_t$ over `T` realized periods (`0`
when `T = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def exPostMean {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  if T = 0 then 0 else (∑ t : Fin T, r t) / T

lemma exPostMean_def {T : ℕ} (r : Fin T → ℝ) :
    exPostMean r = if T = 0 then 0 else (∑ t : Fin T, r t) / T := by rfl

/-- Sample standard deviation $\sigma^{out} = \sqrt{\frac{1}{T - 1} \sum_t (r_t - \mu^{out})^2}$
over `T` realized periods (guarded to `0` when `T ≤ 1`). -/
@[nolint defsWithUnderscore]
noncomputable def exPostStd {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  if T ≤ 1 then 0
  else Real.sqrt ((∑ t : Fin T, (r t - exPostMean r) ^ 2) / ((T : ℝ) - 1))

lemma exPostStd_def {T : ℕ} (r : Fin T → ℝ) :
    exPostStd r =
      if T ≤ 1 then 0
      else Real.sqrt ((∑ t : Fin T, (r t - exPostMean r) ^ 2) / ((T : ℝ) - 1)) := by rfl

lemma exPostStd_nonneg {T : ℕ} (r : Fin T → ℝ) : 0 ≤ exPostStd r := by
  by_cases h : T ≤ 1
  · simp [exPostStd_def, h]
  · simp [exPostStd_def, h, Real.sqrt_nonneg]

/-- Ex-post Sharpe ratio $SR^{out} = \mu^{out} / \sigma^{out}$, guarded to `0` when
`exPostStd r = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def exPostSharpe {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  if exPostStd r = 0 then 0 else exPostMean r / exPostStd r

lemma exPostSharpe_def {T : ℕ} (r : Fin T → ℝ) :
    exPostSharpe r = if exPostStd r = 0 then 0 else exPostMean r / exPostStd r := by rfl

/-- Zero-threshold Omega ratio $(\sum_{r_t > 0} r_t) / (-\sum_{r_t < 0} r_t)$, guarded to `0` when
total losses vanish. -/
@[nolint defsWithUnderscore]
noncomputable def omegaRatio {T : ℕ} (r : Fin T → ℝ) : ℝ :=
  let gains := ∑ t : Fin T, if 0 < r t then r t else 0
  let losses := -∑ t : Fin T, if r t < 0 then r t else 0
  if losses = 0 then 0 else gains / losses

lemma omegaRatio_def {T : ℕ} (r : Fin T → ℝ) :
    omegaRatio r =
      if (-∑ t : Fin T, if r t < 0 then r t else 0) = 0 then 0
      else (∑ t : Fin T, if 0 < r t then r t else 0) /
        (-∑ t : Fin T, if r t < 0 then r t else 0) := by rfl

lemma omegaRatio_nonneg {T : ℕ} (r : Fin T → ℝ) : 0 ≤ omegaRatio r := by
  rw [omegaRatio_def]
  split_ifs with h
  · exact le_rfl
  · refine div_nonneg ?_ ?_
    · refine Finset.sum_nonneg fun t _ ↦ ?_
      split_ifs with hp
      · exact hp.le
      · exact le_rfl
    · rw [neg_nonneg]
      refine Finset.sum_nonpos fun t _ ↦ ?_
      split_ifs with hn
      · exact hn.le
      · exact le_rfl

/-- Recursive net wealth evolution $W_{t+1} = W_t (1 + r_t) - \mathrm{cost}_t$ starting from `w₀`.
-/
@[nolint defsWithUnderscore]
def netWealth (w₀ : ℝ) (r cost : ℕ → ℝ) : ℕ → ℝ
  | 0 => w₀
  | t + 1 => netWealth w₀ r cost t * (1 + r t) - cost t

@[simp, grind =]
lemma netWealth_zero (w₀ : ℝ) (r cost : ℕ → ℝ) : netWealth w₀ r cost 0 = w₀ := by rfl

@[simp, grind =]
lemma netWealth_succ (w₀ : ℝ) (r cost : ℕ → ℝ) (t : ℕ) :
    netWealth w₀ r cost (t + 1) = netWealth w₀ r cost t * (1 + r t) - cost t := by rfl

/-- Monthly compound annual growth rate $(W_T / W_0)^{12 / T} - 1$, guarded to `0` if `w₀ ≤ 0`,
`wEnd < 0`, or `periods = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def portfolioCAGR (w₀ wEnd : ℝ) (periods : ℕ) : ℝ :=
  if 0 < w₀ ∧ 0 ≤ wEnd ∧ 0 < periods then
    (wEnd / w₀) ^ ((12 : ℝ) / periods) - 1
  else 0

lemma portfolioCAGR_def (w₀ wEnd : ℝ) (periods : ℕ) :
    portfolioCAGR w₀ wEnd periods =
      if 0 < w₀ ∧ 0 ≤ wEnd ∧ 0 < periods then
        (wEnd / w₀) ^ ((12 : ℝ) / periods) - 1
      else 0 := by rfl

/-- Strictly positive net wealth growth `0 < w₀ < netWealth w₀ r cost periods` over `0 < periods`
months yields strictly positive `portfolioCAGR`. -/
theorem portfolioCAGR_netWealth_pos_of_lt {w₀ : ℝ} {r cost : ℕ → ℝ} {periods : ℕ}
    (hw₀ : 0 < w₀) (hgrow : w₀ < netWealth w₀ r cost periods) (hT : 0 < periods) :
    0 < portfolioCAGR w₀ (netWealth w₀ r cost periods) periods := by
  have hwEnd : 0 ≤ netWealth w₀ r cost periods := (hw₀.trans hgrow).le
  rw [portfolioCAGR_def]
  simp only [hw₀, hwEnd, hT, and_self, ↓reduceIte, sub_pos]
  have hbase : 1 < netWealth w₀ r cost periods / w₀ := (one_lt_div hw₀).mpr hgrow
  have hexp : (0 : ℝ) < (12 : ℝ) / periods := div_pos (by norm_num) (Nat.cast_pos.mpr hT)
  exact Real.one_lt_rpow hbase hexp

/-- Running peak wealth $W_{peak}(t) = \max_{0 \le s \le t} W_s$. -/
@[nolint defsWithUnderscore]
def peakWealth (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | t + 1 => max (peakWealth w t) (w (t + 1))

@[simp, grind =]
lemma peakWealth_zero (w : ℕ → ℝ) : peakWealth w 0 = w 0 := by rfl

@[simp, grind =]
lemma peakWealth_succ (w : ℕ → ℝ) (t : ℕ) :
    peakWealth w (t + 1) = max (peakWealth w t) (w (t + 1)) := by rfl

lemma le_peakWealth {w : ℕ → ℝ} {s t : ℕ} (hst : s ≤ t) : w s ≤ peakWealth w t := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.le_zero.mp hst
    exact le_rfl
  | succ t ih =>
    rcases Nat.le_succ_iff.mp hst with hle | rfl
    · exact (ih hle).trans (le_max_left _ _)
    · exact le_max_right _ _

/-- Relative drawdown $DD_t = \min\{0, (W_t - W_{peak}(t)) / W_{peak}(t)\}$, guarded to `0` when
`peakWealth w t ≤ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def drawdown (w : ℕ → ℝ) (t : ℕ) : ℝ :=
  let wPeak := peakWealth w t
  if wPeak ≤ 0 then 0 else min 0 ((w t - wPeak) / wPeak)

lemma drawdown_def (w : ℕ → ℝ) (t : ℕ) :
    drawdown w t =
      if peakWealth w t ≤ 0 then 0 else min 0 ((w t - peakWealth w t) / peakWealth w t) := by rfl

lemma drawdown_nonpos (w : ℕ → ℝ) (t : ℕ) : drawdown w t ≤ 0 := by
  rw [drawdown_def]
  split_ifs
  · exact le_rfl
  · exact min_le_left _ _

lemma drawdown_eq_zero_of_eq_peak {w : ℕ → ℝ} {t : ℕ} (h : w t = peakWealth w t) :
    drawdown w t = 0 := by
  rw [drawdown_def]
  split_ifs
  · rfl
  · simp [h]

/-- Mean percentage transaction-cost drag $\Lambda_{\%} = \frac{1}{T} \sum_{t=0}^{T-1}
\frac{\mathrm{cost}_t}{W_t} \cdot 100$ over `T` rebalancing periods (`0` when `T = 0` or `w t ≤ 0`).
-/
@[nolint defsWithUnderscore]
noncomputable def costImpactPct {T : ℕ} (cost w : ℕ → ℝ) : ℝ :=
  if T = 0 then 0
  else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    (if 0 < w t then (cost t / w t) * 100 else 0)

lemma costImpactPct_def {T : ℕ} (cost w : ℕ → ℝ) :
    costImpactPct (T := T) cost w =
      if T = 0 then 0
      else (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        (if 0 < w t then (cost t / w t) * 100 else 0) := by rfl

lemma costImpactPct_nonneg {T : ℕ} {cost w : ℕ → ℝ} (hcost : ∀ t, 0 ≤ cost t) :
    0 ≤ costImpactPct (T := T) cost w := by
  rw [costImpactPct_def]
  split_ifs
  · exact le_rfl
  · refine mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ ?_)
    split_ifs with hw
    · exact mul_nonneg (div_nonneg (hcost t) hw.le) (by norm_num)
    · exact le_rfl

/-- Concrete 3-period intended-domain ex-post witness exhibiting positive `exPostSharpe`,
`1 < omegaRatio`, positive `portfolioCAGR` on `netWealth`, non-positive `drawdown`, and strictly
positive `costImpactPct`. -/
theorem exPost_performance_witness :
    ∃ (r : Fin 3 → ℝ) (w₀ : ℝ) (cost : ℕ → ℝ),
      0 < exPostSharpe r ∧
      1 < omegaRatio r ∧
      0 < portfolioCAGR w₀
        (netWealth w₀ (fun t ↦ if h : t < 3 then r ⟨t, h⟩ else 0) cost 3) 3 ∧
      (∀ t, drawdown (netWealth w₀ (fun s ↦ if h : s < 3 then r ⟨s, h⟩ else 0) cost) t ≤ 0) ∧
      0 < costImpactPct (T := 3) cost
        (netWealth w₀ (fun s ↦ if h : s < 3 then r ⟨s, h⟩ else 0) cost) := by
  let r : Fin 3 → ℝ := ![0.04, -0.01, 0.06]
  let w₀ : ℝ := 10000000
  let cost : ℕ → ℝ := fun _ ↦ 400
  let rNat : ℕ → ℝ := fun s ↦ if h : s < 3 then r ⟨s, h⟩ else 0
  let w : ℕ → ℝ := netWealth w₀ rNat cost
  have hmean : exPostMean r = 0.03 := by
    simp [exPostMean_def, r, Fin.sum_univ_three]
    norm_num
  have hvar_sum : ∑ t : Fin 3, (r t - exPostMean r) ^ 2 = 0.0026 := by
    rw [hmean, Fin.sum_univ_three]
    simp [r]
    norm_num
  have hstd_pos : 0 < exPostStd r := by
    rw [exPostStd_def]
    simp only [show ¬ ((3 : ℕ) ≤ 1) by norm_num, ↓reduceIte, hvar_sum]
    refine Real.sqrt_pos.mpr ?_
    norm_num
  have hsharpe_pos : 0 < exPostSharpe r := by
    rw [exPostSharpe_def, ite_eq_right_iff.mpr fun h ↦ (hstd_pos.ne' h).elim, hmean]
    exact div_pos (by norm_num) hstd_pos
  have homega_gt : 1 < omegaRatio r := by
    rw [omegaRatio_def]
    have hg : (∑ t : Fin 3, if 0 < r t then r t else 0) = 0.10 := by
      rw [Fin.sum_univ_three]
      simp [r]
      norm_num
    have hl : (-∑ t : Fin 3, if r t < 0 then r t else 0) = 0.01 := by
      rw [Fin.sum_univ_three]
      simp [r]
      norm_num
    rw [hg, hl]
    norm_num
  have hw0 : w 0 = 10000000 := rfl
  have hw1 : w 1 = 10399600 := by
    simp [w, netWealth, rNat, r, w₀, cost]; norm_num
  have hw2 : w 2 = 10295204 := by
    rw [show w 2 = w 1 * (1 + rNat 1) - cost 1 from rfl, hw1]
    simp [rNat, r, cost]; norm_num
  have hw3 : w 3 = 10912516.24 := by
    rw [show w 3 = w 2 * (1 + rNat 2) - cost 2 from rfl, hw2]
    simp [rNat, r, cost]; norm_num
  have hcagr_pos : 0 < portfolioCAGR w₀ (netWealth w₀ rNat cost 3) 3 := by
    refine portfolioCAGR_netWealth_pos_of_lt (by norm_num [w₀]) ?_ (by norm_num)
    change w₀ < w 3
    rw [hw3]
    norm_num [w₀]
  have hcost_pos : 0 < costImpactPct (T := 3) cost w := by
    rw [costImpactPct_def]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.cast_ofNat]
    have h0 : 0 < w 0 := by rw [hw0]; norm_num
    have h1 : 0 < w 1 := by rw [hw1]; norm_num
    have h2 : 0 < w 2 := by rw [hw2]; norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ (h h0).elim,
      ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
      ite_eq_left_iff.mpr fun h ↦ (h h2).elim, hw0, hw1, hw2]
    norm_num [cost]
  exact ⟨r, w₀, cost, hsharpe_pos, homega_gt, hcagr_pos,
    fun t ↦ drawdown_nonpos w t, hcost_pos⟩

end ExPostPerformance

end Papers.arxiv_2206_14760
