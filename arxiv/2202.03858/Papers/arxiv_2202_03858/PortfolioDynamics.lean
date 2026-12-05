module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Solving Robust
   Log-Optimal Portfolio: A Supporting Hyperplane Approximation Approach", arXiv:2202.03858,
   https://arxiv.org/abs/2202.03858, DOI: https://doi.org/10.1016/j.ejor.2023.09.040. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Per-Period Asset Returns, Linear Trading Policies, and Account-Value Dynamics

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
discrete-time multi-asset return model, constant-weight linear trading policy, proportional
transaction-cost account-value recursions, and realized portfolio return identities from Sections
2.1–2.3 and Section 5 of Chung-Han Hsieh, *On Solving Robust Log-Optimal Portfolio: A Supporting
Hyperplane Approximation Approach* (`arXiv:2202.03858v1`,
`main.tex`).

## Main declarations

- `assetRateOfReturn`, `one_add_assetRateOfReturn`, `neg_one_lt_assetRateOfReturn_iff`,
  `scenarioMin`, `scenarioMax`, `scenarioMin_le`, `le_scenarioMax`, `scenarioMin_le_scenarioMax`,
  `min_typo_short_survival_counterexample`, `reversed_holding_bounds_iff`.
- `linearPolicy`, `shareCount`, `sum_linearPolicy`, `feeAdjustedReturn`, `mul_feeAdjustedReturn`,
  `accountValue`, `accountValueDollarCost`, `accountValue_eq_prod`,
  `accountValue_zero_cost_eq_prod`, `accountValueDollarCost_eq_accountValue`.
- `realizedPortfolioReturn`, `cumulativePortfolioReturn`, `realizedLogWealthGrowth`,
  `realizedPortfolioReturn_eq_sum`, `one_add_cumulativePortfolioReturn`,
  `realizedLogWealthGrowth_eq_sum`.

## Source correspondence

- `main.tex` (`arXiv:2202.03858v1`):
  - Section 2.1 (, `lines 319–342`): `assetRateOfReturn`,
    `scenarioMin`, `scenarioMax`, `min_typo_short_survival_counterexample`.
  - Sections 2.2–2.3 (`lines 363–410`) and Section 5 (`lines 1620–1638`): `linearPolicy`,
    `shareCount`, `feeAdjustedReturn`, `accountValue`, `accountValueDollarCost`,
    `accountValue_eq_prod`, `accountValueDollarCost_eq_accountValue`, `realizedPortfolioReturn`,
    `cumulativePortfolioReturn`, `realizedLogWealthGrowth`.

## Formalization Notes

- `main.tex:342` defines `$x_{i,\max} := \min_j x_i^j$` rather than `$\max_j x_i^j$`;
  `scenarioMax` uses `Finset.sup'` and `min_typo_short_survival_counterexample` exhibits the
  short-position solvency failure under the printed minimum formula.
- `main.tex:467` prints `$K_{i,\min} \ge 0$` and `$K_{i,\max} \le 0$` for the holding bounds;
  `reversed_holding_bounds_iff` characterizes emptiness/collapse under those reversed signs.
-/

@[expose] public section

namespace Papers.arxiv_2202_03858

/-! ### 1. Per-Period Asset Returns and Scenario Bounds -/

/-- The per-period rate of return `(sNext - sCurr) / sCurr` from current asset price `sCurr` to
next-period asset price `sNext`. -/
noncomputable def assetRateOfReturn (sCurr sNext : ℝ) : ℝ :=
  (sNext - sCurr) / sCurr

theorem assetRateOfReturn_def (sCurr sNext : ℝ) :
    assetRateOfReturn sCurr sNext = (sNext - sCurr) / sCurr := rfl

/-- For any nonzero current price `sCurr`, the gross return `1 + assetRateOfReturn sCurr sNext`
equals the price ratio `sNext / sCurr`. -/
theorem one_add_assetRateOfReturn {sCurr sNext : ℝ} (hs : sCurr ≠ 0) :
    1 + assetRateOfReturn sCurr sNext = sNext / sCurr := by
  rw [assetRateOfReturn_def]; field_simp [hs]; ring

/-- When the current asset price is strictly positive, the per-period rate of return exceeds `-1`
if and only if the next-period asset price is strictly positive. -/
theorem neg_one_lt_assetRateOfReturn_iff {sCurr sNext : ℝ} (hs : 0 < sCurr) :
    -1 < assetRateOfReturn sCurr sNext ↔ 0 < sNext := by
  have h1 : -1 < assetRateOfReturn sCurr sNext ↔ 0 < 1 + assetRateOfReturn sCurr sNext :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, one_add_assetRateOfReturn hs.ne', div_pos_iff_of_pos_right hs]

/-- Minimum return of asset `i` across `m > 0` discrete market scenarios. -/
noncomputable def scenarioMin {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ x j i)

theorem scenarioMin_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (i : Fin n) :
    scenarioMin hm x i = Finset.univ.inf' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ x j i) := rfl

/-- Maximum return of asset `i` across `m > 0` discrete market scenarios. -/
noncomputable def scenarioMax {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (i : Fin n) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ x j i)

theorem scenarioMax_def {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (i : Fin n) :
    scenarioMax hm x i = Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (fun j ↦ x j i) := rfl

/-- `scenarioMin hm x i` bounds every scenario realization from below. -/
theorem scenarioMin_le {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    scenarioMin hm x i ≤ x j i :=
  Finset.inf'_le (fun k ↦ x k i) (Finset.mem_univ j)

/-- `scenarioMax hm x i` bounds every scenario realization from above. -/
theorem le_scenarioMax {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (j : Fin m) (i : Fin n) :
    x j i ≤ scenarioMax hm x i :=
  Finset.le_sup' (fun k ↦ x k i) (Finset.mem_univ j)

@[simp, grind =]
theorem le_scenarioMin_iff {m n : ℕ} {hm : 0 < m} {x : Fin m → Fin n → ℝ} {i : Fin n} {c : ℝ} :
    c ≤ scenarioMin hm x i ↔ ∀ j, c ≤ x j i :=
  ⟨fun h j ↦ h.trans (scenarioMin_le hm x j i), fun h ↦ Finset.le_inf' _ _ fun j _ ↦ h j⟩

@[simp, grind =]
theorem scenarioMax_le_iff {m n : ℕ} {hm : 0 < m} {x : Fin m → Fin n → ℝ} {i : Fin n} {c : ℝ} :
    scenarioMax hm x i ≤ c ↔ ∀ j, x j i ≤ c :=
  ⟨fun h j ↦ (le_scenarioMax hm x j i).trans h, fun h ↦ Finset.sup'_le _ _ fun j _ ↦ h j⟩

/-- For every asset `i`, `scenarioMin hm x i ≤ scenarioMax hm x i`. -/
theorem scenarioMin_le_scenarioMax {m n : ℕ} (hm : 0 < m) (x : Fin m → Fin n → ℝ) (i : Fin n) :
    scenarioMin hm x i ≤ scenarioMax hm x i :=
  (scenarioMin_le hm x ⟨0, hm⟩ i).trans (le_scenarioMax hm x ⟨0, hm⟩ i)

/-- Discrepancy witness for substituting `scenarioMin` in place of `scenarioMax` in the short-side
survival term: in a single-asset two-scenario market with returns `-1/5 > -1` and `2 > -1`, the
cash-financed pure short weight `kL = 0`, `kS = -1` satisfies the survival inequality formed with
`scenarioMin`, yet yields strictly negative gross wealth `1 + (kL + kS) x₁ = -1 < 0` in the second
scenario. -/
theorem min_typo_short_survival_counterexample :
    let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1 / 5, fun _ ↦ 2]
    let kL : Fin 1 → ℝ := 0
    let kS : Fin 1 → ℝ := fun _ ↦ -1
    let hm : 0 < 2 := Nat.zero_lt_two
    (∀ j i, -1 < x j i) ∧
      (∀ i, 0 ≤ kL i) ∧ (∀ i, kS i ≤ 0) ∧ ∑ i, |kL i + kS i| ≤ 1 ∧
      (∑ i, kL i * |min (scenarioMin hm x i) 0|) -
          ∑ i, kS i * max 0 (scenarioMin hm x i) ≤ 1 ∧
      1 + ∑ i, (kL i + kS i) * x 1 i = -1 ∧
      1 + ∑ i, (kL i + kS i) * x 1 i < 0 := by
  dsimp only
  let x : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ -1 / 5, fun _ ↦ 2]
  have hmin : scenarioMin Nat.zero_lt_two x 0 = -1 / 5 := by
    refine le_antisymm (scenarioMin_le _ _ 0 0) ?_
    rw [le_scenarioMin_iff]; intro j; fin_cases j <;> norm_num [x]
  refine ⟨fun j i ↦ by fin_cases j <;> fin_cases i <;> norm_num [x],
    fun _ ↦ le_rfl, fun _ ↦ by norm_num, by simp, ?_, ?_, ?_⟩
  · rw [Fin.sum_univ_one, Fin.sum_univ_one, hmin]; norm_num
  · rw [Fin.sum_univ_one]; norm_num [x]
  · rw [Fin.sum_univ_one]; norm_num [x]

/-- Characterization of holding intervals under reversed sign assumptions `0 ≤ kMin` and
`kMax ≤ 0`: `{w : ℝ | kMin ≤ w ∧ w ≤ kMax} = ∅ ↔ (0 < kMin ∨ kMax < 0)`, and whenever nonempty it
equals `{0}`. -/
theorem reversed_holding_bounds_iff {kMin kMax : ℝ} (hMin : 0 ≤ kMin) (hMax : kMax ≤ 0) :
    ({w : ℝ | kMin ≤ w ∧ w ≤ kMax} = ∅ ↔ 0 < kMin ∨ kMax < 0) ∧
      (({w : ℝ | kMin ≤ w ∧ w ≤ kMax}).Nonempty → {w : ℝ | kMin ≤ w ∧ w ≤ kMax} = {0}) := by
  constructor
  · refine ⟨fun hemp ↦ ?_, fun hlt ↦ Set.eq_empty_of_forall_notMem fun w hw ↦ ?_⟩
    · by_contra hnot
      push Not at hnot
      have hmem : (0 : ℝ) ∈ {w : ℝ | kMin ≤ w ∧ w ≤ kMax} :=
        ⟨le_antisymm hnot.1 hMin ▸ le_rfl, le_antisymm hMax hnot.2 ▸ le_rfl⟩
      rw [hemp] at hmem; exact hmem
    · rcases hlt with hpos | hneg <;> linarith [hw.1, hw.2]
  · rintro ⟨w, hw₁, hw₂⟩
    ext u
    simp only [Set.mem_ofPred, Set.mem_singleton_iff]
    exact ⟨fun ⟨hu₁, hu₂⟩ ↦ by linarith, fun hu ↦ by subst hu; constructor <;> linarith⟩

/-! ### 2. Linear Trading Policy, Transaction-Cost Dynamics, and Realized Returns -/

/-- Constant-weight linear trading policy allocating dollar amount `K i * v` to asset `i`. -/
def linearPolicy {n : ℕ} (K : Fin n → ℝ) (v : ℝ) (i : Fin n) : ℝ := K i * v

theorem linearPolicy_def {n : ℕ} (K : Fin n → ℝ) (v : ℝ) :
    linearPolicy K v = fun i ↦ K i * v := rfl

@[simp, grind =] theorem linearPolicy_apply {n : ℕ} (K : Fin n → ℝ) (v : ℝ) (i : Fin n) :
    linearPolicy K v i = K i * v := rfl

/-- Total dollar allocation across all `n` assets under `linearPolicy`. -/
theorem sum_linearPolicy {n : ℕ} (K : Fin n → ℝ) (v : ℝ) :
    ∑ i, linearPolicy K v i = (∑ i, K i) * v := by simp [Finset.sum_mul]

/-- Number of shares `(K i * v) / S i` invested in asset `i` at asset price `S i`. -/
noncomputable def shareCount {n : ℕ} (K : Fin n → ℝ) (v : ℝ) (S : Fin n → ℝ) (i : Fin n) : ℝ :=
  linearPolicy K v i / S i

theorem shareCount_def {n : ℕ} (K : Fin n → ℝ) (v : ℝ) (S : Fin n → ℝ) :
    shareCount K v S = fun i ↦ linearPolicy K v i / S i := rfl

@[simp, grind =] theorem shareCount_apply {n : ℕ} (K : Fin n → ℝ) (v : ℝ) (S : Fin n → ℝ)
    (i : Fin n) : shareCount K v S i = (K i * v) / S i := rfl

/-- Multiplying the share count of asset `i` by a nonzero price `S i` recovers `linearPolicy`. -/
theorem shareCount_mul_price {n : ℕ} (K : Fin n → ℝ) (v : ℝ) (S : Fin n → ℝ) (i : Fin n)
    (hS : S i ≠ 0) : shareCount K v S i * S i = linearPolicy K v i := by
  simp [div_mul_cancel₀ _ hS]

/-- Fee-adjusted per-period rate of return on asset `i` under proportional transaction cost `c i`:
`X i - c i` when `0 ≤ K i` and `X i + c i` when `K i < 0`. -/
noncomputable def feeAdjustedReturn {n : ℕ} (c K X : Fin n → ℝ) (i : Fin n) : ℝ :=
  if 0 ≤ K i then X i - c i else X i + c i

theorem feeAdjustedReturn_def {n : ℕ} (c K X : Fin n → ℝ) (i : Fin n) :
    feeAdjustedReturn c K X i = if 0 ≤ K i then X i - c i else X i + c i := rfl

/-- On a nonnegative weight `0 ≤ K i`, the fee-adjusted return equals `X i - c i`. -/
theorem feeAdjustedReturn_of_nonneg {n : ℕ} (c K X : Fin n → ℝ) {i : Fin n} (hK : 0 ≤ K i) :
    feeAdjustedReturn c K X i = X i - c i := by simp only [feeAdjustedReturn_def, hK, ↓reduceIte]

/-- On a strictly negative weight `K i < 0`, the fee-adjusted return equals `X i + c i`. -/
theorem feeAdjustedReturn_of_neg {n : ℕ} (c K X : Fin n → ℝ) {i : Fin n} (hK : K i < 0) :
    feeAdjustedReturn c K X i = X i + c i := by
  simp only [feeAdjustedReturn_def, not_le.mpr hK, ↓reduceIte]

@[simp, grind =] theorem feeAdjustedReturn_zero {n : ℕ} (K X : Fin n → ℝ) (i : Fin n) :
    feeAdjustedReturn 0 K X i = X i := by simp [feeAdjustedReturn]

/-- Coordinatewise identity `K i * feeAdjustedReturn c K X i = K i * X i - |K i| * c i` valid for
all real weights `K i` (including `K i = 0`). -/
theorem mul_feeAdjustedReturn {n : ℕ} (c K X : Fin n → ℝ) (i : Fin n) :
    K i * feeAdjustedReturn c K X i = K i * X i - |K i| * c i := by
  rw [feeAdjustedReturn_def]
  split_ifs with hK
  · rw [abs_of_nonneg hK]; ring
  · rw [abs_of_neg (not_le.mp hK)]; ring

/-- Portfolio-level fee-adjusted return identity summing `mul_feeAdjustedReturn` across assets. -/
theorem sum_mul_feeAdjustedReturn {n : ℕ} (c K X : Fin n → ℝ) :
    ∑ i, K i * feeAdjustedReturn c K X i = (∑ i, K i * X i) - ∑ i, |K i| * c i := by
  simp only [mul_feeAdjustedReturn, Finset.sum_sub_distrib]

/-- Multi-period account value trajectory defined via the fee-adjusted return recursion
`V(k + 1) = V(k) + ∑ i, u_i(k) * X̃_i(k)` starting from `V(0) = v₀`. -/
noncomputable def accountValue {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ) :
    ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
      accountValue c K v₀ X k +
        ∑ i, linearPolicy K (accountValue c K v₀ X k) i * feeAdjustedReturn c K (X k) i

@[simp, grind =]
theorem accountValue_zero {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ) :
    accountValue c K v₀ X 0 = v₀ := rfl

@[simp, grind =]
theorem accountValue_succ {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ) (k : ℕ) :
    accountValue c K v₀ X (k + 1) =
      accountValue c K v₀ X k +
        ∑ i, linearPolicy K (accountValue c K v₀ X k) i * feeAdjustedReturn c K (X k) i := rfl

/-- One-step multiplicative update `V(k + 1) = (1 + ∑ i, K i * X̃_i(k)) * V(k)`. -/
theorem accountValue_succ_eq_mul {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ)
    (k : ℕ) :
    accountValue c K v₀ X (k + 1) =
      (1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) * accountValue c K v₀ X k := by
  rw [accountValue_succ]
  have hsum :
      ∑ i, linearPolicy K (accountValue c K v₀ X k) i * feeAdjustedReturn c K (X k) i =
        (∑ i, K i * feeAdjustedReturn c K (X k) i) * accountValue c K v₀ X k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_right_comm]
  rw [hsum]; ring

/-- Closed-form terminal wealth product formula
`V(N) = (∏ k ∈ Finset.range N, (1 + ∑ i, K i * X̃_i(k))) * v₀`. -/
theorem accountValue_eq_prod {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ) (N : ℕ) :
    accountValue c K v₀ X N =
      (∏ k ∈ Finset.range N, (1 + ∑ i, K i * feeAdjustedReturn c K (X k) i)) * v₀ := by
  induction N with
  | zero => simp
  | succ m ih => rw [accountValue_succ_eq_mul, ih, Finset.prod_range_succ]; ring

/-- Zero-cost terminal wealth formula `V(N) = (∏ k ∈ Finset.range N, (1 + ∑ i, K i * X_i(k))) * v₀`
when percentage transaction costs vanish. -/
theorem accountValue_zero_cost_eq_prod {n : ℕ} (K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ)
    (N : ℕ) :
    accountValue 0 K v₀ X N = (∏ k ∈ Finset.range N, (1 + ∑ i, K i * X k i)) * v₀ := by
  simp [accountValue_eq_prod]

/-- Nonnegativity of `accountValue` whenever initial wealth `v₀` and all step gross returns up to
`N` are nonnegative. -/
theorem accountValue_nonneg {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ} {X : ℕ → Fin n → ℝ} {N : ℕ}
    (hv₀ : 0 ≤ v₀) (hstep : ∀ k < N, 0 ≤ 1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) :
    0 ≤ accountValue c K v₀ X N := by
  rw [accountValue_eq_prod]
  exact mul_nonneg (Finset.prod_nonneg fun k hk ↦ hstep k (Finset.mem_range.mp hk)) hv₀

/-- Strict positivity of `accountValue` whenever initial wealth `v₀` and all step gross returns up
to `N` are strictly positive. -/
theorem accountValue_pos {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ} {X : ℕ → Fin n → ℝ} {N : ℕ}
    (hv₀ : 0 < v₀) (hstep : ∀ k < N, 0 < 1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) :
    0 < accountValue c K v₀ X N := by
  rw [accountValue_eq_prod]
  exact mul_pos (Finset.prod_pos fun k hk ↦ hstep k (Finset.mem_range.mp hk)) hv₀

/-- Multi-period account value trajectory defined directly from dollar transaction costs
`V(k + 1) = V(k) + ∑ i, u_i(k) * X_i(k) - ∑ i, |u_i(k)| * c_i`. -/
noncomputable def accountValueDollarCost {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) : ℕ → ℝ
  | 0 => v₀
  | k + 1 =>
      accountValueDollarCost c K v₀ X k +
        (∑ i, linearPolicy K (accountValueDollarCost c K v₀ X k) i * X k i) -
        ∑ i, |linearPolicy K (accountValueDollarCost c K v₀ X k) i| * c i

@[simp, grind =]
theorem accountValueDollarCost_zero {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ) :
    accountValueDollarCost c K v₀ X 0 = v₀ := rfl

@[simp, grind =]
theorem accountValueDollarCost_succ {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ)
    (k : ℕ) :
    accountValueDollarCost c K v₀ X (k + 1) =
      accountValueDollarCost c K v₀ X k +
        (∑ i, linearPolicy K (accountValueDollarCost c K v₀ X k) i * X k i) -
        ∑ i, |linearPolicy K (accountValueDollarCost c K v₀ X k) i| * c i := rfl

/-- Whenever `0 ≤ v₀` and every step gross return up to `N` is nonnegative, the dollar-cost
recursion `accountValueDollarCost` agrees identically with `accountValue`. -/
theorem accountValueDollarCost_eq_accountValue {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} {N : ℕ} (hv₀ : 0 ≤ v₀)
    (hstep : ∀ k < N, 0 ≤ 1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) :
    accountValueDollarCost c K v₀ X N = accountValue c K v₀ X N := by
  induction N with
  | zero => rfl
  | succ m ih =>
      have hstep_m : ∀ k < m, 0 ≤ 1 + ∑ i, K i * feeAdjustedReturn c K (X k) i :=
        fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
      have hvm : 0 ≤ accountValue c K v₀ X m := accountValue_nonneg hv₀ hstep_m
      rw [accountValueDollarCost_succ, ih hstep_m, accountValue_succ_eq_mul]
      set v := accountValue c K v₀ X m
      have h1 : ∑ i, linearPolicy K v i * X m i = (∑ i, K i * X m i) * v := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_right_comm]
      have h2 : ∑ i, |linearPolicy K v i| * c i = (∑ i, |K i| * c i) * v := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [linearPolicy_apply, abs_mul, abs_of_nonneg hvm]; ring
      rw [h1, h2, sum_mul_feeAdjustedReturn]; ring

/-- Realized per-period portfolio return `(V(k + 1) - V(k)) / V(k)` at trading stage `k`. -/
noncomputable def realizedPortfolioReturn {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) (k : ℕ) : ℝ :=
  (accountValue c K v₀ X (k + 1) - accountValue c K v₀ X k) / accountValue c K v₀ X k

theorem realizedPortfolioReturn_def {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ)
    (k : ℕ) :
    realizedPortfolioReturn c K v₀ X k =
      (accountValue c K v₀ X (k + 1) - accountValue c K v₀ X k) / accountValue c K v₀ X k := rfl

/-- `realizedPortfolioReturn` is the per-period `assetRateOfReturn` of `accountValue`. -/
theorem realizedPortfolioReturn_eq_assetRateOfReturn {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) (k : ℕ) :
    realizedPortfolioReturn c K v₀ X k =
      assetRateOfReturn (accountValue c K v₀ X k) (accountValue c K v₀ X (k + 1)) := rfl

/-- Whenever `V(k) ≠ 0`, `realizedPortfolioReturn` equals
`∑ i, K i * feeAdjustedReturn c K (X k) i`. -/
theorem realizedPortfolioReturn_eq_sum_of_ne_zero {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} {k : ℕ} (hvk : accountValue c K v₀ X k ≠ 0) :
    realizedPortfolioReturn c K v₀ X k = ∑ i, K i * feeAdjustedReturn c K (X k) i := by
  rw [realizedPortfolioReturn_def, accountValue_succ_eq_mul]; field_simp [hvk]; ring

/-- For `0 < v₀` and strictly solvent preceding steps, `realizedPortfolioReturn` at stage `k`
equals `∑ i, K i * feeAdjustedReturn c K (X k) i`. -/
theorem realizedPortfolioReturn_eq_sum {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} {k : ℕ} (hv₀ : 0 < v₀)
    (hstep : ∀ j < k, 0 < 1 + ∑ i, K i * feeAdjustedReturn c K (X j) i) :
    realizedPortfolioReturn c K v₀ X k = ∑ i, K i * feeAdjustedReturn c K (X k) i :=
  realizedPortfolioReturn_eq_sum_of_ne_zero (accountValue_pos hv₀ hstep).ne'

/-- Realized cumulative portfolio return `(V(N) - v₀) / v₀` up to horizon `N`. -/
noncomputable def cumulativePortfolioReturn {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) (N : ℕ) : ℝ := (accountValue c K v₀ X N - v₀) / v₀

theorem cumulativePortfolioReturn_def {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ)
    (N : ℕ) : cumulativePortfolioReturn c K v₀ X N = (accountValue c K v₀ X N - v₀) / v₀ := rfl

/-- For `v₀ ≠ 0`, `1 + cumulativePortfolioReturn c K v₀ X N` equals `V(N) / v₀` and the
multi-period gross product. -/
theorem one_add_cumulativePortfolioReturn {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} (N : ℕ) (hv₀ : v₀ ≠ 0) :
    1 + cumulativePortfolioReturn c K v₀ X N = accountValue c K v₀ X N / v₀ ∧
      1 + cumulativePortfolioReturn c K v₀ X N =
        ∏ k ∈ Finset.range N, (1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) := by
  have hratio : 1 + cumulativePortfolioReturn c K v₀ X N = accountValue c K v₀ X N / v₀ := by
    rw [cumulativePortfolioReturn_def]; field_simp [hv₀]; ring
  exact ⟨hratio, by rw [hratio, accountValue_eq_prod, mul_div_cancel_right₀ _ hv₀]⟩

/-- Realized logarithmic wealth growth `log (V(N) / v₀)` over `N` periods. -/
noncomputable def realizedLogWealthGrowth {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ)
    (X : ℕ → Fin n → ℝ) (N : ℕ) : ℝ := Real.log (accountValue c K v₀ X N / v₀)

theorem realizedLogWealthGrowth_def {n : ℕ} (c K : Fin n → ℝ) (v₀ : ℝ) (X : ℕ → Fin n → ℝ)
    (N : ℕ) : realizedLogWealthGrowth c K v₀ X N = Real.log (accountValue c K v₀ X N / v₀) := rfl

/-- For `v₀ ≠ 0`, `realizedLogWealthGrowth` equals `log (1 + cumulativePortfolioReturn)`. -/
theorem realizedLogWealthGrowth_eq_log_one_add_cumulative {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} (N : ℕ) (hv₀ : v₀ ≠ 0) :
    realizedLogWealthGrowth c K v₀ X N =
      Real.log (1 + cumulativePortfolioReturn c K v₀ X N) := by
  rw [realizedLogWealthGrowth_def, (one_add_cumulativePortfolioReturn N hv₀).1]

/-- For `0 < v₀` and strictly solvent steps, `realizedLogWealthGrowth` decomposes into the sum of
per-period logarithmic gross returns. -/
theorem realizedLogWealthGrowth_eq_sum {n : ℕ} {c K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} {N : ℕ} (hv₀ : 0 < v₀)
    (hstep : ∀ k < N, 0 < 1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) :
    realizedLogWealthGrowth c K v₀ X N =
      ∑ k ∈ Finset.range N, Real.log (1 + ∑ i, K i * feeAdjustedReturn c K (X k) i) := by
  rw [realizedLogWealthGrowth_def, accountValue_eq_prod, mul_div_cancel_right₀ _ hv₀.ne',
    Real.log_prod fun k hk ↦ (hstep k (Finset.mem_range.mp hk)).ne']

/-- Zero-cost specialization of `realizedLogWealthGrowth_eq_sum`. -/
theorem realizedLogWealthGrowth_zero_cost_eq_sum {n : ℕ} {K : Fin n → ℝ} {v₀ : ℝ}
    {X : ℕ → Fin n → ℝ} {N : ℕ} (hv₀ : 0 < v₀) (hstep : ∀ k < N, 0 < 1 + ∑ i, K i * X k i) :
    realizedLogWealthGrowth 0 K v₀ X N =
      ∑ k ∈ Finset.range N, Real.log (1 + ∑ i, K i * X k i) := by
  simpa using realizedLogWealthGrowth_eq_sum (c := 0) hv₀ (by simpa using hstep)

end Papers.arxiv_2202_03858
