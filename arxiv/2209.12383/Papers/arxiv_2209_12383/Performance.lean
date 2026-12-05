module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, "On Robustness of Double
   Linear Trading with Transaction Costs", arXiv:2209.12383 (v1),
   https://arxiv.org/abs/2209.12383, DOI: https://doi.org/10.1109/LCSYS.2022.3218541. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_12383.Defs
public import Mathlib.Probability.Independence.Integration

/-!
# Trading Performance: Survivability, Gain-Loss Moments, and Cash-Financing

This module formalizes Sections III-A, III-B, and III-D of Chung-Han Hsieh, *On Robustness of
Double Linear Trading with Transaction Costs* (`arXiv:2209.12383v1`):

* Survivability (Lemma 3.1, `lemma: survivability`): strict positivity $V(k) > 0$ almost surely for
  all stages $k \ge 0$ when $(\alpha, w) \in (0, 1] \times \mathcal{W}$.
* Expected cumulative trading gain-loss and variance (Lemma 3.2, `lemma: expected cumulative gain or
  loss and variance`, Remark 3.3): exact closed-form expectation, variance, and standard deviation
  of $\mathcal{G}_k(\alpha, w, X, \varepsilon) := V(k) - V_0$ under independent bounded returns
  with common mean $\mu$ and variance $\sigma^2$.
* Cash-financing (Lemma 3.8, `lemma: Cash-Financing`): $|\pi(k)| \le V(k)$ almost surely for all
  $k \ge 0$ when $(\alpha, w) \in [0, 1] \times \mathcal{W}$.

## Main declarations

* `Papers.arxiv_2209_12383.minAccountValue`: worst-case lower bound $V_{\min}^*(k)$.
* `Papers.arxiv_2209_12383.survivability`: almost-sure strict positivity $V(k) > 0$.
* `Papers.arxiv_2209_12383.cumGainLoss`, `Papers.arxiv_2209_12383.expectedCumGainLoss`,
  `Papers.arxiv_2209_12383.expectedCumGainLossFormula`,
  `Papers.arxiv_2209_12383.cumGainLossVarianceFormula`,
  `Papers.arxiv_2209_12383.cumGainLossStdFormula`: cumulative trading gain-loss and its
  closed-form expectation, variance, and standard deviation formulas.
* `Papers.arxiv_2209_12383.expected_cumGainLoss_eq`,
  `Papers.arxiv_2209_12383.variance_cumGainLoss_eq`,
  `Papers.arxiv_2209_12383.std_cumGainLoss_eq`: closed-form first and second moment theorems.
* `Papers.arxiv_2209_12383.cash_financing`: almost-sure cash-financing bound $|\pi(k)| \le V(k)$.

## Source correspondence

* Section III-A (Lemma 3.1, `lemma: survivability`): `minAccountValue`, `minAccountValue_pos`,
  `minAccountValue_le_accountValue`, `survivability`, `accountValue_zero_of_alpha_zero_wMax`.
* Section III-B (Lemma 3.2, `lemma: expected cumulative gain or loss and variance`, Remark 3.3):
  `cumGainLoss`, `expectedCumGainLoss`, `expectedCumGainLossFormula`,
  `cumGainLossVarianceFormula`, `cumGainLossStdFormula`, `memLp_two_cumGainLoss`,
  `integrable_cumGainLoss`, `expected_cumGainLoss_eq`, `variance_cumGainLoss_eq_of_var`,
  `variance_cumGainLoss_eq`, `cumGainLossVarianceFormula_nonneg_of_process`, `std_cumGainLoss_eq`,
  `expectedCumGainLoss_and_variance_zero_weight`,
  `expectedCumGainLoss_and_variance_zero_weight_process`,
  `cumGainLossVarianceFormula_zero_cost_zero_var`,
  `variance_cumGainLoss_zero_cost_zero_var_process`,
  `expectedCumGainLossFormula_zero_mean_nonpos`, `expectedCumGainLossFormula_zero_mean_neg`,
  `expectedCumGainLoss_zero_mean_nonpos`, `expectedCumGainLoss_zero_mean_neg`.
* Section III-D (Lemma 3.8, `lemma: Cash-Financing`): `cash_financing`.

## Formalization notes

In `lemma: expected cumulative gain or loss and variance`, the stated variance expression omits the
$V_0^2$ scaling factor (the proof sets $V_0 := 1$ without rescaling at the end) and writes
$+ 2 w \varepsilon$ instead of $- 2 w \varepsilon$ in the cross-term base
$(1 - 2 w \varepsilon - w^2 ((\mu^2 + \sigma^2) - \varepsilon^2))^k$. Both are repaired in
`cumGainLossVarianceFormula` and `variance_cumGainLoss_eq`; see
`Papers/arxiv_2209_12383/README.md` (`## Formalization Notes`) and
`CounterexamplesAndWitnesses.lean` for compiling counterexamples.
-/

public section

namespace Papers.arxiv_2209_12383

open MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal

section Survivability

/-- Worst-case deterministic account value lower bound
$V_{\min}^*(k) := (\alpha (1 + w (X_{\min} - \varepsilon))^k +
(1 - \alpha) (1 - w (X_{\max} + \varepsilon))^k) V_0$. -/
@[expose]
def minAccountValue (V0 α w ε Xmin Xmax : ℝ) (k : ℕ) : ℝ :=
  (α * (1 + w * (Xmin - ε)) ^ k + (1 - α) * (1 - w * (Xmax + ε)) ^ k) * V0

lemma minAccountValue_def (V0 α w ε Xmin Xmax : ℝ) (k : ℕ) :
    minAccountValue V0 α w ε Xmin Xmax k =
      (α * (1 + w * (Xmin - ε)) ^ k + (1 - α) * (1 - w * (Xmax + ε)) ^ k) * V0 :=
  rfl

@[simp]
lemma minAccountValue_zero (V0 α w ε Xmin Xmax : ℝ) :
    minAccountValue V0 α w ε Xmin Xmax 0 = V0 := by
  simp [minAccountValue_def]

/-- Lower bound on the one-period long growth factor when $X_{\min} \le x$, $-1 < X_{\min}$,
$0 \le \varepsilon$, and $w \in \mathcal{W}$. -/
lemma longReturnFactor_pos_of_ge {Xmin Xmax ε w x : ℝ} (hXmin : -1 < Xmin) (hε : 0 ≤ ε)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hx : Xmin ≤ x) :
    0 < 1 + w * (Xmin - ε) ∧ 1 + w * (Xmin - ε) ≤ 1 + w * (x - ε) := by
  rw [mem_admissibleWeightSet_iff] at hw
  refine ⟨?_, by nlinarith [hw.1]⟩
  rcases eq_or_lt_of_le hw.1 with rfl | hw_pos
  · norm_num
  · have h1 : w * (1 + ε) ≤ 1 :=
      (le_div_iff₀ (by linarith)).mp (hw.2.trans (wMax_le_one_div_one_add Xmax ε))
    nlinarith

/-- Lower bound on the one-period short growth factor when $x \le X_{\max}$, $0 < X_{\max}$,
$0 \le \varepsilon$, and $w \in \mathcal{W}$. -/
lemma shortReturnFactor_nonneg_of_le {Xmax ε w x : ℝ} (hXmax : 0 < Xmax) (hε : 0 ≤ ε)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hx : x ≤ Xmax) :
    0 ≤ 1 - w * (Xmax + ε) ∧ 1 - w * (Xmax + ε) ≤ 1 - w * (x + ε) := by
  rw [mem_admissibleWeightSet_iff] at hw
  have h1 : w * (Xmax + ε) ≤ 1 :=
    (le_div_iff₀ (by linarith)).mp (hw.2.trans (wMax_le_one_div_xmax_add Xmax ε))
  exact ⟨by linarith, by nlinarith [hw.1]⟩

/-- Strict positivity of the worst-case lower bound $V_{\min}^*(k)$ when $V_0 > 0$,
$\alpha \in (0, 1]$, and $w \in \mathcal{W}$. -/
lemma minAccountValue_pos {V0 α w ε Xmin Xmax : ℝ} (hV0 : 0 < V0) (hXmin : -1 < Xmin)
    (hXmax : 0 < Xmax) (hε : 0 ≤ ε) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε) (k : ℕ) :
    0 < minAccountValue V0 α w ε Xmin Xmax k := by
  have hterm1 : 0 < α * (1 + w * (Xmin - ε)) ^ k :=
    mul_pos hα.1 (pow_pos (longReturnFactor_pos_of_ge hXmin hε hw le_rfl).1 k)
  have hterm2 : 0 ≤ (1 - α) * (1 - w * (Xmax + ε)) ^ k :=
    mul_nonneg (by linarith [hα.2])
      (pow_nonneg (shortReturnFactor_nonneg_of_le hXmax hε hw le_rfl).1 k)
  rw [minAccountValue_def]
  exact mul_pos (by linarith) hV0

private lemma prod_range_le_prod_range {f g : ℕ → ℝ} (k : ℕ)
    (hf : ∀ j < k, 0 ≤ f j) (hfg : ∀ j < k, f j ≤ g j) :
    ∏ j ∈ Finset.range k, f j ≤ ∏ j ∈ Finset.range k, g j := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hg_nonneg : 0 ≤ ∏ j ∈ Finset.range n, g j := Finset.prod_nonneg fun j hj ↦
      (hf j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))).trans
        (hfg j (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
    exact mul_le_mul
      (ih (fun j hj ↦ hf j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hfg j (Nat.lt_succ_of_lt hj)))
      (hfg n (Nat.lt_succ_self n)) (hf n (Nat.lt_succ_self n)) hg_nonneg

/-- Pathwise lower bound $V_{\min}^*(k) \le V(k)$ whenever
$X_{\min} \le X(j, \omega) \le X_{\max}$ for all stages $j$. -/
lemma minAccountValue_le_accountValue {Ω : Type*} {V0 α w ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    {ω : Ω} (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax) (hε : 0 ≤ ε)
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : ∀ j, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (k : ℕ) :
    minAccountValue V0 α w ε Xmin Xmax k ≤ accountValue V0 α w ε X k ω := by
  have hL_ge : (1 + w * (Xmin - ε)) ^ k ≤ ∏ j ∈ Finset.range k, longReturnFactor X w ε j ω := by
    simp_rw [longReturnFactor_def]
    simpa [Finset.prod_const, Finset.card_range] using prod_range_le_prod_range k
      (fun _ _ ↦ (longReturnFactor_pos_of_ge hXmin hε hw le_rfl).1.le)
      (fun j _ ↦ (longReturnFactor_pos_of_ge hXmin hε hw (hX j).1).2)
  have hS_ge : (1 - w * (Xmax + ε)) ^ k ≤ ∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω := by
    simp_rw [shortReturnFactor_def]
    simpa [Finset.prod_const, Finset.card_range] using prod_range_le_prod_range k
      (fun _ _ ↦ (shortReturnFactor_nonneg_of_le hXmax hε hw le_rfl).1)
      (fun j _ ↦ (shortReturnFactor_nonneg_of_le hXmax hε hw (hX j).2).2)
  rw [minAccountValue_def, accountValue_eq_closed_form]
  have hsum :
      α * (1 + w * (Xmin - ε)) ^ k + (1 - α) * (1 - w * (Xmax + ε)) ^ k ≤
        α * (∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) +
          (1 - α) * (∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω) := by
    nlinarith [hα.1, hα.2]
  nlinarith

/-- **Survivability**: for $\varepsilon \in [0, 1]$ and any pair $(\alpha, w) \in (0, 1] \times
\mathcal{W}$, the double linear policy satisfies $V(k) > 0$ for all $k \ge 0$ almost surely. -/
theorem survivability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V0 α w ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) :
    ∀ᵐ ω ∂P, ∀ k, 0 < accountValue V0 α w ε X k ω := by
  rw [← ae_all_iff] at hX
  filter_upwards [hX] with ω hω k
  have hpos := minAccountValue_pos hV0 hXmin hXmax hε.1 hα hw k
  have hle := minAccountValue_le_accountValue hV0 hXmin hXmax hε.1 ⟨hα.1.le, hα.2⟩ hw hω k
  linarith

/-- Boundary sharpness of Lemma 3.1 (`survivability`) at $\alpha = 0$: when $1 \le X_{\max}$,
$0 \le \varepsilon$, $w = w_{\max}$, and $X(0, \omega) = X_{\max}$, the pure-short account reaches
$V(1, \omega) = 0$. -/
lemma accountValue_zero_of_alpha_zero_wMax {Ω : Type*} {V0 w ε Xmax : ℝ} {X : ℕ → Ω → ℝ}
    {ω : Ω} (hXmax : 1 ≤ Xmax) (hε : 0 ≤ ε) (hw : w = wMax Xmax ε) (hX0 : X 0 ω = Xmax) :
    accountValue V0 0 w ε X 1 ω = 0 := by
  have hpos : 0 < Xmax + ε := by linarith
  have hw_eq : w = 1 / (Xmax + ε) := by
    rw [hw, wMax_def, min_eq_right (one_div_le_one_div_of_le (by linarith) (by linarith))]
  rw [accountValue_eq_closed_form]
  simp only [Finset.range_one, Finset.prod_singleton, shortReturnFactor_def, hX0, hw_eq]
  field_simp [hpos.ne']
  ring

end Survivability

section Moments

/-- Cumulative trading gain-loss function up to stage $k$:
$\mathcal{G}_k(\alpha, w, X, \varepsilon) := V(k) - V_0$. -/
@[expose]
def cumGainLoss {Ω : Type*} (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  accountValue V0 α w ε X k ω - V0

lemma cumGainLoss_def {Ω : Type*} (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    cumGainLoss V0 α w ε X k ω = accountValue V0 α w ε X k ω - V0 :=
  rfl

@[simp]
lemma cumGainLoss_zero {Ω : Type*} (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (ω : Ω) :
    cumGainLoss V0 α w ε X 0 ω = 0 := by
  rw [cumGainLoss_def, accountValue_zero, sub_self]

/-- Expected cumulative trading gain-loss up to stage $k$:
$\overline{\mathcal{G}}_k := \mathbb{E}[\mathcal{G}_k(\alpha, w, X, \varepsilon)]$. -/
@[expose]
noncomputable def expectedCumGainLoss {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) : ℝ :=
  P[cumGainLoss V0 α w ε X k]

lemma expectedCumGainLoss_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) :
    expectedCumGainLoss P V0 α w ε X k = P[cumGainLoss V0 α w ε X k] :=
  rfl

@[simp]
lemma expectedCumGainLoss_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) :
    expectedCumGainLoss P V0 α w ε X 0 = 0 := by
  simp only [expectedCumGainLoss_def, cumGainLoss_zero, integral_zero]

/-- Closed-form expression for the expected cumulative trading gain-loss:
$V_0 (\alpha (1 + w(\mu - \varepsilon))^k + (1 - \alpha)(1 - w(\mu + \varepsilon))^k - 1)$. -/
@[expose]
def expectedCumGainLossFormula (V0 α w μ ε : ℝ) (k : ℕ) : ℝ :=
  V0 * (α * (1 + w * (μ - ε)) ^ k + (1 - α) * (1 - w * (μ + ε)) ^ k - 1)

/-- Closed-form expression for the variance of the cumulative trading gain-loss:
$V_0^2 \Big(\alpha^2 ((1 + w(\mu - \varepsilon))^2 + w^2 \sigma^2)^k +
(1 - \alpha)^2 ((1 - w(\mu + \varepsilon))^2 + w^2 \sigma^2)^k +
2\alpha(1 - \alpha)(1 - 2 w \varepsilon - w^2 ((\mu^2 + \sigma^2) - \varepsilon^2))^k -
2\alpha(1 + w(\mu - \varepsilon))^k - 2(1 - \alpha)(1 - w(\mu + \varepsilon))^k + 1 -
(\alpha(1 + w(\mu - \varepsilon))^k + (1 - α)(1 - w(\mu + \varepsilon))^k - 1)^2\Big)$. -/
@[expose]
def cumGainLossVarianceFormula (V0 α w μ σSq ε : ℝ) (k : ℕ) : ℝ :=
  V0 ^ 2 *
    (α ^ 2 * ((1 + w * (μ - ε)) ^ 2 + w ^ 2 * σSq) ^ k +
      (1 - α) ^ 2 * ((1 - w * (μ + ε)) ^ 2 + w ^ 2 * σSq) ^ k +
      2 * α * (1 - α) * (1 - 2 * w * ε - w ^ 2 * ((μ ^ 2 + σSq) - ε ^ 2)) ^ k -
      2 * α * (1 + w * (μ - ε)) ^ k -
      2 * (1 - α) * (1 - w * (μ + ε)) ^ k + 1 -
      (α * (1 + w * (μ - ε)) ^ k + (1 - α) * (1 - w * (μ + ε)) ^ k - 1) ^ 2)

/-- Closed-form expression for the standard deviation of the cumulative trading gain-loss:
$\sqrt{\mathrm{var}(\mathcal{G}_k(\alpha, w, X, \varepsilon))}$. -/
@[expose]
noncomputable def cumGainLossStdFormula (V0 α w μ σSq ε : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (cumGainLossVarianceFormula V0 α w μ σSq ε k)

lemma expectedCumGainLossFormula_def (V0 α w μ ε : ℝ) (k : ℕ) :
    expectedCumGainLossFormula V0 α w μ ε k =
      V0 * (α * (1 + w * (μ - ε)) ^ k + (1 - α) * (1 - w * (μ + ε)) ^ k - 1) :=
  rfl

@[simp]
lemma expectedCumGainLossFormula_zero (V0 α w μ ε : ℝ) :
    expectedCumGainLossFormula V0 α w μ ε 0 = 0 := by
  simp [expectedCumGainLossFormula_def]

lemma cumGainLossVarianceFormula_def (V0 α w μ σSq ε : ℝ) (k : ℕ) :
    cumGainLossVarianceFormula V0 α w μ σSq ε k =
      V0 ^ 2 *
        (α ^ 2 * ((1 + w * (μ - ε)) ^ 2 + w ^ 2 * σSq) ^ k +
          (1 - α) ^ 2 * ((1 - w * (μ + ε)) ^ 2 + w ^ 2 * σSq) ^ k +
          2 * α * (1 - α) * (1 - 2 * w * ε - w ^ 2 * ((μ ^ 2 + σSq) - ε ^ 2)) ^ k -
          2 * α * (1 + w * (μ - ε)) ^ k -
          2 * (1 - α) * (1 - w * (μ + ε)) ^ k + 1 -
          (α * (1 + w * (μ - ε)) ^ k + (1 - α) * (1 - w * (μ + ε)) ^ k - 1) ^ 2) :=
  rfl

@[simp]
lemma cumGainLossVarianceFormula_zero (V0 α w μ σSq ε : ℝ) :
    cumGainLossVarianceFormula V0 α w μ σSq ε 0 = 0 := by
  rw [cumGainLossVarianceFormula_def]; simp only [pow_zero]; ring

lemma cumGainLossStdFormula_def (V0 α w μ σSq ε : ℝ) (k : ℕ) :
    cumGainLossStdFormula V0 α w μ σSq ε k =
      Real.sqrt (cumGainLossVarianceFormula V0 α w μ σSq ε k) :=
  rfl

@[simp]
lemma cumGainLossStdFormula_zero (V0 α w μ σSq ε : ℝ) :
    cumGainLossStdFormula V0 α w μ σSq ε 0 = 0 := by
  rw [cumGainLossStdFormula_def, cumGainLossVarianceFormula_zero, Real.sqrt_zero]

lemma cumGainLoss_eq_scaled {Ω : Type*} (V0 α w ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    cumGainLoss V0 α w ε X k ω =
      V0 * (α * (∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) +
        (1 - α) * (∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω) - 1) := by
  simp only [cumGainLoss_def, accountValue_eq_closed_form]; ring

private lemma integral_finset_prod_comp_of_continuous {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    P[fun ω ↦ ∏ j ∈ Finset.range k, g (X j ω)] = ∏ j ∈ Finset.range k, P[fun ω ↦ g (X j ω)] := by
  have h_ind : iIndepFun (fun i : Fin k ↦ X i.1) P := hX.precomp Fin.val_injective
  have h1 : (fun ω ↦ ∏ j ∈ Finset.range k, g (X j ω)) =
      fun ω ↦ ∏ i : Fin k, g (X i.1 ω) := by
    ext ω; exact (Fin.prod_univ_eq_prod_range (fun j ↦ g (X j ω)) k).symm
  rw [h1, h_ind.integral_fun_prod_comp (fun i ↦ (hXm i.1).aemeasurable)
    (fun _ ↦ hg.aestronglyMeasurable)]
  exact Fin.prod_univ_eq_prod_range (fun j ↦ P[fun ω ↦ g (X j ω)]) k

private lemma memLp_two_finset_prod_comp_of_bounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j)) {Xmin Xmax : ℝ}
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    {g : ℝ → ℝ} (hg : Continuous g) (k : ℕ) :
    MemLp (fun ω ↦ ∏ j ∈ Finset.range k, g (X j ω)) 2 P := by
  have hmeas : Measurable (fun ω ↦ ∏ j ∈ Finset.range k, g (X j ω)) :=
    Finset.measurable_prod (Finset.range k) fun j _ ↦ hg.measurable.comp (hXm j)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  rw [← ae_all_iff] at hXb
  refine MemLp.of_bound hmeas.aestronglyMeasurable (M ^ k) ?_
  filter_upwards [hXb] with ω hω
  rw [Real.norm_eq_abs, abs_prod]
  have hprod : ∏ j ∈ Finset.range k, |g (X j ω)| ≤ ∏ _j ∈ Finset.range k, M :=
    prod_range_le_prod_range k (fun _ _ ↦ abs_nonneg _)
      fun j _ ↦ by simpa [Real.norm_eq_abs] using hM (X j ω) (hω j)
  simpa [Finset.prod_const, Finset.card_range] using hprod

private lemma integral_longReturnFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : ℝ}
    (hYi : Integrable Y P) (hY_mean : P[Y] = μ) (w ε : ℝ) :
    P[fun ω ↦ 1 + w * (Y ω - ε)] = 1 + w * (μ - ε) := by
  have h1 : (fun ω ↦ 1 + w * (Y ω - ε)) = fun ω ↦ (1 - w * ε) + w * Y ω := by ext ω; ring
  rw [h1, integral_add (by fun_prop) (by fun_prop), integral_const, integral_const_mul, hY_mean]
  simp; ring

private lemma integral_shortReturnFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ : ℝ}
    (hYi : Integrable Y P) (hY_mean : P[Y] = μ) (w ε : ℝ) :
    P[fun ω ↦ 1 - w * (Y ω + ε)] = 1 - w * (μ + ε) := by
  have h1 : (fun ω ↦ 1 - w * (Y ω + ε)) = fun ω ↦ (1 - w * ε) + (-w) * Y ω := by ext ω; ring
  rw [h1, integral_add (by fun_prop) (by fun_prop), integral_const, integral_const_mul, hY_mean]
  simp; ring

private lemma integral_sq_of_variance {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ σSq : ℝ}
    (hY2 : MemLp Y 2 P) (hY_mean : P[Y] = μ) (hY_var : Var[Y; P] = σSq) :
    P[fun ω ↦ Y ω ^ 2] = σSq + μ ^ 2 := by
  have hsub := variance_eq_sub hY2
  rw [hY_var, hY_mean] at hsub
  change σSq = P[fun ω ↦ Y ω ^ 2] - μ ^ 2 at hsub
  linarith

private lemma integral_longReturnFactor_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ σSq : ℝ}
    (hY2 : MemLp Y 2 P) (hY_mean : P[Y] = μ) (hY_var : Var[Y; P] = σSq) (w ε : ℝ) :
    P[fun ω ↦ (1 + w * (Y ω - ε)) ^ 2] = (1 + w * (μ - ε)) ^ 2 + w ^ 2 * σSq := by
  have hYi : Integrable Y P := hY2.integrable one_le_two
  have hYsq_i : Integrable (fun ω ↦ Y ω ^ 2) P := hY2.integrable_sq
  have h1 : (fun ω ↦ (1 + w * (Y ω - ε)) ^ 2) =
      fun ω ↦ ((1 - w * ε) ^ 2 + (2 * w * (1 - w * ε)) * Y ω) + w ^ 2 * Y ω ^ 2 := by
    ext ω; ring
  rw [h1, integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_const, integral_const_mul, integral_const_mul, hY_mean,
    integral_sq_of_variance hY2 hY_mean hY_var]
  simp; ring

private lemma integral_shortReturnFactor_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ σSq : ℝ}
    (hY2 : MemLp Y 2 P) (hY_mean : P[Y] = μ) (hY_var : Var[Y; P] = σSq) (w ε : ℝ) :
    P[fun ω ↦ (1 - w * (Y ω + ε)) ^ 2] = (1 - w * (μ + ε)) ^ 2 + w ^ 2 * σSq := by
  have hYi : Integrable Y P := hY2.integrable one_le_two
  have hYsq_i : Integrable (fun ω ↦ Y ω ^ 2) P := hY2.integrable_sq
  have h1 : (fun ω ↦ (1 - w * (Y ω + ε)) ^ 2) =
      fun ω ↦ ((1 - w * ε) ^ 2 + (-2 * w * (1 - w * ε)) * Y ω) + w ^ 2 * Y ω ^ 2 := by
    ext ω; ring
  rw [h1, integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
    integral_const, integral_const_mul, integral_const_mul, hY_mean,
    integral_sq_of_variance hY2 hY_mean hY_var]
  simp; ring

private lemma integral_long_mul_shortReturnFactor {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} {μ σSq : ℝ}
    (hY2 : MemLp Y 2 P) (hY_mean : P[Y] = μ) (hY_var : Var[Y; P] = σSq) (w ε : ℝ) :
    P[fun ω ↦ (1 + w * (Y ω - ε)) * (1 - w * (Y ω + ε))] =
      1 - 2 * w * ε - w ^ 2 * ((μ ^ 2 + σSq) - ε ^ 2) := by
  have hYsq_i : Integrable (fun ω ↦ Y ω ^ 2) P := hY2.integrable_sq
  have h1 : (fun ω ↦ (1 + w * (Y ω - ε)) * (1 - w * (Y ω + ε))) =
      fun ω ↦ (1 - 2 * w * ε + w ^ 2 * ε ^ 2) + (-w ^ 2) * Y ω ^ 2 := by ext ω; ring
  rw [h1, integral_add (by fun_prop) (by fun_prop), integral_const, integral_const_mul,
    integral_sq_of_variance hY2 hY_mean hY_var]
  simp; ring

private lemma memLp_two_long_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (w ε : ℝ) {Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j)) (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (k : ℕ) :
    MemLp (fun ω ↦ ∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) 2 P := by
  simpa only [longReturnFactor_def] using
    memLp_two_finset_prod_comp_of_bounded hXm hXb (g := fun x ↦ 1 + w * (x - ε)) (by fun_prop) k

private lemma memLp_two_short_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (w ε : ℝ) {Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j)) (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (k : ℕ) :
    MemLp (fun ω ↦ ∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω) 2 P := by
  simpa only [shortReturnFactor_def] using
    memLp_two_finset_prod_comp_of_bounded hXm hXb (g := fun x ↦ 1 - w * (x + ε)) (by fun_prop) k

private lemma integral_prod_const_of_continuous {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    {g : ℝ → ℝ} (hg : Continuous g) {c : ℝ} (hc : ∀ j, P[fun ω ↦ g (X j ω)] = c) (k : ℕ) :
    P[fun ω ↦ ∏ j ∈ Finset.range k, g (X j ω)] = c ^ k := by
  rw [integral_finset_prod_comp_of_continuous hX hXm hg k]
  simp only [hc, Finset.prod_const, Finset.card_range]

private lemma integral_long_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w ε μ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (hμ : ∀ j, P[X j] = μ) (k : ℕ) :
    P[fun ω ↦ ∏ j ∈ Finset.range k, longReturnFactor X w ε j ω] = (1 + w * (μ - ε)) ^ k := by
  simpa only [longReturnFactor_def] using integral_prod_const_of_continuous hX hXm
    (g := fun x ↦ 1 + w * (x - ε)) (by fun_prop)
    (fun j ↦ integral_longReturnFactor
      ((memLp_two_of_ae_bounds (hXm j).aemeasurable (hXb j)).integrable one_le_two) (hμ j) w ε) k

private lemma integral_short_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {w ε μ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (hμ : ∀ j, P[X j] = μ) (k : ℕ) :
    P[fun ω ↦ ∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω] = (1 - w * (μ + ε)) ^ k := by
  simpa only [shortReturnFactor_def] using integral_prod_const_of_continuous hX hXm
    (g := fun x ↦ 1 - w * (x + ε)) (by fun_prop)
    (fun j ↦ integral_shortReturnFactor
      ((memLp_two_of_ae_bounds (hXm j).aemeasurable (hXb j)).integrable one_le_two) (hμ j) w ε) k

/-- Under bounded returns $X(j) \in [X_{\min}, X_{\max}]$ almost everywhere, the cumulative
gain-loss $\mathcal{G}_k(\alpha, w, X, \varepsilon)$ lies in $L^2(P)$. -/
lemma memLp_two_cumGainLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (V0 α w ε : ℝ) {Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (k : ℕ) :
    MemLp (cumGainLoss V0 α w ε X k) 2 P := by
  have heq : cumGainLoss V0 α w ε X k =
      fun ω ↦ V0 * (α * (∏ j ∈ Finset.range k, longReturnFactor X w ε j ω) +
        (1 - α) * (∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω) - 1) :=
    funext (cumGainLoss_eq_scaled V0 α w ε X k)
  rw [heq]
  exact (((memLp_two_long_prod w ε hXm hXb k).const_mul α).add
    ((memLp_two_short_prod w ε hXm hXb k).const_mul (1 - α))).sub (memLp_const 1)
    |>.const_mul V0

/-- Under bounded returns $X(j) \in [X_{\min}, X_{\max}]$ almost everywhere, the cumulative
gain-loss $\mathcal{G}_k(\alpha, w, X, \varepsilon)$ is integrable under $P$. -/
lemma integrable_cumGainLoss {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (V0 α w ε : ℝ) {Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) (k : ℕ) :
    Integrable (cumGainLoss V0 α w ε X k) P :=
  (memLp_two_cumGainLoss V0 α w ε hXm hXb k).integrable one_le_two

/-- **Expected Cumulative Trading Gain-Loss**: under independent bounded returns $X(j)$ with common
mean $\mu$,
$\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon) =
V_0 (\alpha (1 + w(\mu - \varepsilon))^k + (1 - \alpha)(1 - w(\mu + \varepsilon))^k - 1)$. -/
theorem expected_cumGainLoss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε μ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (k : ℕ) :
    expectedCumGainLoss P V0 α w ε X k = expectedCumGainLossFormula V0 α w μ ε k := by
  have hLi := (memLp_two_long_prod w ε hXm hXb k).integrable one_le_two
  have hSi := (memLp_two_short_prod w ε hXm hXb k).integrable one_le_two
  simp only [expectedCumGainLoss_def, cumGainLoss_eq_scaled, expectedCumGainLossFormula_def]
  rw [integral_const_mul, integral_sub (by fun_prop) (by fun_prop),
    integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
    integral_const, integral_long_prod hX hXm hXb hμ k, integral_short_prod hX hXm hXb hμ k]
  simp

/-- **Variance of Cumulative Trading Gain-Loss** (in terms of variance $\sigma^2$): under
independent bounded returns $X(j)$ with common mean $\mu$ and common variance $\sigma^2$,
$\mathrm{var}(\mathcal{G}_k(\alpha, w, X, \varepsilon))$ equals
`cumGainLossVarianceFormula V0 α w μ σSq ε k`. -/
theorem variance_cumGainLoss_eq_of_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε μ σSq Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (hσSq : ∀ j, Var[X j; P] = σSq) (k : ℕ) :
    Var[cumGainLoss V0 α w ε X k; P] = cumGainLossVarianceFormula V0 α w μ σSq ε k := by
  let RL : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.range k, longReturnFactor X w ε j ω
  let RS : Ω → ℝ := fun ω ↦ ∏ j ∈ Finset.range k, shortReturnFactor X w ε j ω
  let Y : Ω → ℝ := fun ω ↦ α * RL ω + (1 - α) * RS ω - 1
  have hL2 : MemLp RL 2 P := memLp_two_long_prod w ε hXm hXb k
  have hS2 : MemLp RS 2 P := memLp_two_short_prod w ε hXm hXb k
  have hY2 : MemLp Y 2 P := ((hL2.const_mul α).add (hS2.const_mul (1 - α))).sub (memLp_const 1)
  have hL_int : P[RL] = (1 + w * (μ - ε)) ^ k := integral_long_prod hX hXm hXb hμ k
  have hS_int : P[RS] = (1 - w * (μ + ε)) ^ k := integral_short_prod hX hXm hXb hμ k
  have hLsq_int : P[fun ω ↦ RL ω ^ 2] = ((1 + w * (μ - ε)) ^ 2 + w ^ 2 * σSq) ^ k := by
    have hpow : (fun ω ↦ RL ω ^ 2) = fun ω ↦ ∏ j ∈ Finset.range k, (1 + w * (X j ω - ε)) ^ 2 := by
      ext ω; simp only [RL, longReturnFactor_def, Finset.prod_pow]
    rw [hpow]
    exact integral_prod_const_of_continuous hX hXm (g := fun x ↦ (1 + w * (x - ε)) ^ 2)
      (by fun_prop)
      (fun j ↦ integral_longReturnFactor_sq
        (memLp_two_of_ae_bounds (hXm j).aemeasurable (hXb j)) (hμ j) (hσSq j) w ε) k
  have hSsq_int : P[fun ω ↦ RS ω ^ 2] = ((1 - w * (μ + ε)) ^ 2 + w ^ 2 * σSq) ^ k := by
    have hpow : (fun ω ↦ RS ω ^ 2) = fun ω ↦ ∏ j ∈ Finset.range k, (1 - w * (X j ω + ε)) ^ 2 := by
      ext ω; simp only [RS, shortReturnFactor_def, Finset.prod_pow]
    rw [hpow]
    exact integral_prod_const_of_continuous hX hXm (g := fun x ↦ (1 - w * (x + ε)) ^ 2)
      (by fun_prop)
      (fun j ↦ integral_shortReturnFactor_sq
        (memLp_two_of_ae_bounds (hXm j).aemeasurable (hXb j)) (hμ j) (hσSq j) w ε) k
  have hLS_int : P[fun ω ↦ RL ω * RS ω] =
      (1 - 2 * w * ε - w ^ 2 * ((μ ^ 2 + σSq) - ε ^ 2)) ^ k := by
    have hmul : (fun ω ↦ RL ω * RS ω) =
        fun ω ↦ ∏ j ∈ Finset.range k, (1 + w * (X j ω - ε)) * (1 - w * (X j ω + ε)) := by
      ext ω; simp only [RL, RS, longReturnFactor_def, shortReturnFactor_def,
        Finset.prod_mul_distrib]
    rw [hmul]
    exact integral_prod_const_of_continuous hX hXm
      (g := fun x ↦ (1 + w * (x - ε)) * (1 - w * (x + ε))) (by fun_prop)
      (fun j ↦ integral_long_mul_shortReturnFactor
        (memLp_two_of_ae_bounds (hXm j).aemeasurable (hXb j)) (hμ j) (hσSq j) w ε) k
  have hY_int : P[Y] = α * (1 + w * (μ - ε)) ^ k + (1 - α) * (1 - w * (μ + ε)) ^ k - 1 := by
    have hLi := hL2.integrable one_le_two
    have hSi := hS2.integrable one_le_two
    dsimp only [Y]
    rw [integral_sub (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
      integral_const_mul, integral_const_mul, integral_const, hL_int, hS_int]
    simp
  have hYsq_int : P[Y ^ 2] =
      α ^ 2 * ((1 + w * (μ - ε)) ^ 2 + w ^ 2 * σSq) ^ k +
        (1 - α) ^ 2 * ((1 - w * (μ + ε)) ^ 2 + w ^ 2 * σSq) ^ k +
        2 * α * (1 - α) * (1 - 2 * w * ε - w ^ 2 * ((μ ^ 2 + σSq) - ε ^ 2)) ^ k -
        2 * α * (1 + w * (μ - ε)) ^ k - 2 * (1 - α) * (1 - w * (μ + ε)) ^ k + 1 := by
    have hLi := hL2.integrable one_le_two
    have hSi := hS2.integrable one_le_two
    have hLsq_i := hL2.integrable_sq
    have hSsq_i := hS2.integrable_sq
    have hLS_i : Integrable (fun ω ↦ RL ω * RS ω) P := hL2.integrable_mul hS2
    have hexp : (Y ^ 2 : Ω → ℝ) = fun ω ↦
        ((((α ^ 2 * RL ω ^ 2 + (1 - α) ^ 2 * RS ω ^ 2) +
          (2 * α * (1 - α)) * (RL ω * RS ω)) + (-2 * α) * RL ω) + (-2 * (1 - α)) * RS ω) + 1 := by
      ext ω; simp only [Pi.pow_apply, Y]; ring
    rw [hexp]
    dsimp only
    rw [integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
      integral_add (by fun_prop) (by fun_prop), integral_add (by fun_prop) (by fun_prop),
      integral_add (by fun_prop) (by fun_prop), integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
      hLsq_int, hSsq_int, hLS_int, hL_int, hS_int]
    simp
    ring
  have hscale : cumGainLoss V0 α w ε X k = fun ω ↦ V0 * Y ω := by
    ext ω; simp [Y, RL, RS, cumGainLoss_eq_scaled]
  rw [hscale, variance_const_mul, variance_eq_sub hY2, hYsq_int, hY_int]
  simp only [cumGainLossVarianceFormula_def]

/-- **Variance of Cumulative Trading Gain-Loss**: under independent bounded returns $X(j)$ with
common mean $\mu$ and common variance $\sigma^2$,
$\mathrm{var}(\mathcal{G}_k(\alpha, w, X, \varepsilon))$ equals
`cumGainLossVarianceFormula V0 α w μ (σ ^ 2) ε k`. -/
theorem variance_cumGainLoss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε μ σ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (hσ : ∀ j, Var[X j; P] = σ ^ 2) (k : ℕ) :
    Var[cumGainLoss V0 α w ε X k; P] = cumGainLossVarianceFormula V0 α w μ (σ ^ 2) ε k :=
  variance_cumGainLoss_eq_of_var hX hXm hXb hμ hσ k

/-- Nonnegativity of `cumGainLossVarianceFormula` whenever the parameters $(\mu, \sigma^2)$ are
realized by an independent bounded return process. -/
lemma cumGainLossVarianceFormula_nonneg_of_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V0 α w ε μ σ Xmin Xmax : ℝ}
    {X : ℕ → Ω → ℝ} (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (hσ : ∀ j, Var[X j; P] = σ ^ 2) (k : ℕ) :
    0 ≤ cumGainLossVarianceFormula V0 α w μ (σ ^ 2) ε k := by
  rw [← variance_cumGainLoss_eq hX hXm hXb hμ hσ k]
  exact variance_nonneg _ _

/-- **Standard Deviation of Cumulative Trading Gain-Loss**:
$\sqrt{\mathrm{var}(\mathcal{G}_k(\alpha, w, X, \varepsilon))}$ matches
`cumGainLossStdFormula V0 α w μ (σ ^ 2) ε k`. -/
theorem std_cumGainLoss_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε μ σ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (hσ : ∀ j, Var[X j; P] = σ ^ 2) (k : ℕ) :
    Real.sqrt Var[cumGainLoss V0 α w ε X k; P] = cumGainLossStdFormula V0 α w μ (σ ^ 2) ε k := by
  rw [variance_cumGainLoss_eq hX hXm hXb hμ hσ k, cumGainLossStdFormula_def]

/-- When $w = 0$ (no trading), both the expected cumulative gain-loss formula and variance
formula vanish. -/
lemma expectedCumGainLoss_and_variance_zero_weight (V0 α μ σSq ε : ℝ) (k : ℕ) :
    expectedCumGainLossFormula V0 α 0 μ ε k = 0 ∧
      cumGainLossVarianceFormula V0 α 0 μ σSq ε k = 0 := by
  simp only [expectedCumGainLossFormula_def, cumGainLossVarianceFormula_def]
  constructor <;> ring

/-- Process-level zero-weight sanity property (Remark 3.3(i)): when $w = 0$ (no trading),
both $\mathbb{E}[\mathcal{G}_k(\alpha, 0, X, \varepsilon)]$ and
$\mathrm{var}(\mathcal{G}_k(\alpha, 0, X, \varepsilon))$ vanish. -/
theorem expectedCumGainLoss_and_variance_zero_weight_process {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (V0 α ε : ℝ) (X : ℕ → Ω → ℝ) (k : ℕ) :
    expectedCumGainLoss P V0 α 0 ε X k = 0 ∧
      Var[cumGainLoss V0 α 0 ε X k; P] = 0 := by
  have hzero : cumGainLoss V0 α 0 ε X k = 0 := by
    ext ω
    simp only [cumGainLoss_eq_scaled, longReturnFactor_def, shortReturnFactor_def,
      zero_mul, add_zero, sub_zero, Finset.prod_const_one, mul_one, Pi.zero_apply]
    ring
  simp [expectedCumGainLoss_def, hzero]

/-- When $\sigma^2 = 0$ and $\varepsilon = 0$, the cumulative gain-loss variance formula
vanishes. -/
lemma cumGainLossVarianceFormula_zero_cost_zero_var (V0 α w μ : ℝ) (k : ℕ) :
    cumGainLossVarianceFormula V0 α w μ 0 0 k = 0 := by
  simp only [cumGainLossVarianceFormula_def]
  have h1 : ((1 + w * (μ - 0)) ^ 2 + w ^ 2 * 0) ^ k = ((1 + w * (μ - 0)) ^ k) ^ 2 := by
    have : (1 + w * (μ - 0)) ^ 2 + w ^ 2 * 0 = (1 + w * (μ - 0)) ^ 2 := by ring
    rw [this, ← pow_mul, mul_comm 2 k, pow_mul]
  have h2 : ((1 - w * (μ + 0)) ^ 2 + w ^ 2 * 0) ^ k = ((1 - w * (μ + 0)) ^ k) ^ 2 := by
    have : (1 - w * (μ + 0)) ^ 2 + w ^ 2 * 0 = (1 - w * (μ + 0)) ^ 2 := by ring
    rw [this, ← pow_mul, mul_comm 2 k, pow_mul]
  have h3 : (1 - 2 * w * 0 - w ^ 2 * ((μ ^ 2 + 0) - 0 ^ 2)) ^ k =
      (1 + w * (μ - 0)) ^ k * (1 - w * (μ + 0)) ^ k := by
    rw [← mul_pow]
    congr 1
    ring
  rw [h1, h2, h3]
  ring

/-- Process-level zero-cost, zero-variance property (Remark 3.3(ii)): when $\varepsilon = 0$
and $\mathrm{var}(X(j)) = 0$ for all $j$, the cumulative gain-loss variance
$\mathrm{var}(\mathcal{G}_k(\alpha, w, X, 0))$ vanishes. -/
theorem variance_cumGainLoss_zero_cost_zero_var_process {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {V0 α w Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hσ : ∀ j, Var[X j; P] = 0) (k : ℕ) :
    Var[cumGainLoss V0 α w 0 X k; P] = 0 := by
  have hae : ∀ j, ∀ᵐ ω ∂P, X j ω = P[X j] := fun j ↦
    ae_eq_integral_of_variance_eq_zero
      (memLp_two_of_ae_bounds (hXm j).aemeasurable (hXb j)) (hσ j)
  rw [← ae_all_iff] at hae
  let c : ℝ := V0 *
    (α * (∏ j ∈ Finset.range k, (1 + w * (P[X j] - 0))) +
      (1 - α) * (∏ j ∈ Finset.range k, (1 - w * (P[X j] + 0))) - 1)
  have hcongr : cumGainLoss V0 α w 0 X k =ᵐ[P] fun _ ↦ c := by
    filter_upwards [hae] with ω hω
    have h1 : (∏ j ∈ Finset.range k, (1 + w * (X j ω - 0))) =
        ∏ j ∈ Finset.range k, (1 + w * (P[X j] - 0)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hω j]
    have h2 : (∏ j ∈ Finset.range k, (1 - w * (X j ω + 0))) =
        ∏ j ∈ Finset.range k, (1 - w * (P[X j] + 0)) :=
      Finset.prod_congr rfl fun j _ ↦ by rw [hω j]
    simp only [cumGainLoss_eq_scaled, longReturnFactor_def, shortReturnFactor_def, c, h1, h2]
  rw [variance_congr hcongr, variance_eq_integral aemeasurable_const]
  simp

/-- When $\mu = 0$,
$\overline{\mathcal{G}}_k(\alpha, w, 0, \varepsilon) = V_0 ((1 - w \varepsilon)^k - 1) \le 0$ for
$\varepsilon \in [0, 1]$ and $w \in \mathcal{W}$. -/
lemma expectedCumGainLossFormula_zero_mean_nonpos {V0 α w ε Xmax : ℝ} (hV0 : 0 < V0)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε) (k : ℕ) :
    expectedCumGainLossFormula V0 α w 0 ε k = V0 * ((1 - w * ε) ^ k - 1) ∧
      expectedCumGainLossFormula V0 α w 0 ε k ≤ 0 := by
  have heq : expectedCumGainLossFormula V0 α w 0 ε k = V0 * ((1 - w * ε) ^ k - 1) := by
    simp only [expectedCumGainLossFormula_def]
    ring
  refine ⟨heq, ?_⟩
  rw [heq]
  have hw0 : 0 ≤ w := nonneg_of_mem_admissibleWeightSet hw
  have hw_le_one : w ≤ 1 := le_one_of_mem_admissibleWeightSet hε.1 hw
  have h1 : 0 ≤ 1 - w * ε := by nlinarith [hw0, hw_le_one, hε.1, hε.2]
  have h2 : 1 - w * ε ≤ 1 := by nlinarith [hw0, hε.1]
  have hpow : (1 - w * ε) ^ k ≤ 1 := pow_le_one₀ h1 h2
  nlinarith

/-- Strict expected loss at zero mean ($\mu = 0$) under positive transaction costs
$\varepsilon \in (0, 1]$, nonzero admissible weight $w \in \mathcal{W} \setminus \{0\}$, and
horizon $k \ge 1$: $\overline{\mathcal{G}}_k(\alpha, w, 0, \varepsilon) < 0$. -/
lemma expectedCumGainLossFormula_zero_mean_neg {V0 α w ε Xmax : ℝ} (hV0 : 0 < V0)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    expectedCumGainLossFormula V0 α w 0 ε k < 0 := by
  have heq := (expectedCumGainLossFormula_zero_mean_nonpos (α := α) hV0 ⟨hε.1.le, hε.2⟩ hw k).1
  rw [heq]
  have hw0 : 0 ≤ w := nonneg_of_mem_admissibleWeightSet hw
  have hw_pos : 0 < w := lt_of_le_of_ne hw0 hw_ne.symm
  have hw_le_one : w ≤ 1 := le_one_of_mem_admissibleWeightSet hε.1.le hw
  have h1 : 0 ≤ 1 - w * ε := by nlinarith [hw0, hw_le_one, hε.1, hε.2]
  have h2 : 1 - w * ε < 1 := by nlinarith [mul_pos hw_pos hε.1]
  have hpow : (1 - w * ε) ^ k < 1 := pow_lt_one₀ h1 h2 (by omega)
  exact mul_neg_of_pos_of_neg hV0 (by linarith)

/-- Process-level nonpositivity at zero mean (Remark 3.3(iii)): for independent bounded returns
with mean $0$, $\varepsilon \in [0, 1]$, and $w \in \mathcal{W}$,
$\mathbb{E}[\mathcal{G}_k(\alpha, w, X, \varepsilon)] = V_0 ((1 - w \varepsilon)^k - 1) \le 0$. -/
theorem expectedCumGainLoss_zero_mean_nonpos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = 0) (k : ℕ) :
    expectedCumGainLoss P V0 α w ε X k = V0 * ((1 - w * ε) ^ k - 1) ∧
      expectedCumGainLoss P V0 α w ε X k ≤ 0 := by
  rw [expected_cumGainLoss_eq hX hXm hXb hμ k]
  exact expectedCumGainLossFormula_zero_mean_nonpos hV0 hε hw k

/-- Process-level strict expected loss at zero mean (Remark 3.3(iii)): for independent bounded
returns with mean $0$, $\varepsilon \in (0, 1]$, $w \in \mathcal{W} \setminus \{0\}$, and
$k \ge 1$, $\mathbb{E}[\mathcal{G}_k(\alpha, w, X, \varepsilon)] < 0$. -/
theorem expectedCumGainLoss_zero_mean_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = 0) {k : ℕ} (hk : 1 ≤ k) :
    expectedCumGainLoss P V0 α w ε X k < 0 := by
  rw [expected_cumGainLoss_eq hX hXm hXb hμ k]
  exact expectedCumGainLossFormula_zero_mean_neg hV0 hε hw hw_ne hk

end Moments

section CashFinancing

/-- **Cash-Financing**: for any $(\alpha, w) \in [0, 1] \times \mathcal{W}$, the double linear
policy satisfies $|\pi(k)| \le V(k)$ for all $k \ge 0$ almost surely. -/
theorem cash_financing {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {V0 α w ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε)
    (hX : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax) :
    ∀ᵐ ω ∂P, ∀ k, |doubleLinearPolicy V0 α w ε X k ω| ≤ accountValue V0 α w ε X k ω := by
  have hw0 : 0 ≤ w := nonneg_of_mem_admissibleWeightSet hw
  rw [← ae_all_iff] at hX
  filter_upwards [hX] with ω hω k
  have hVL : 0 ≤ longAccountValue V0 α w ε X k ω := by
    rw [longAccountValue_def]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (mul_nonneg hα.1 hV0.le)
    rw [longReturnFactor_def]
    exact ((longReturnFactor_pos_of_ge hXmin hε.1 hw (hω j).1).1.trans_le
      (longReturnFactor_pos_of_ge hXmin hε.1 hw (hω j).1).2).le
  have hVS : 0 ≤ shortAccountValue V0 α w ε X k ω := by
    rw [shortAccountValue_def]
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_)
      (mul_nonneg (by linarith [hα.2]) hV0.le)
    rw [shortReturnFactor_def]
    exact (shortReturnFactor_nonneg_of_le hXmax hε.1 hw (hω j).2).1.trans
      (shortReturnFactor_nonneg_of_le hXmax hε.1 hw (hω j).2).2
  have hw_le_one : w ≤ 1 := le_one_of_mem_admissibleWeightSet hε.1 hw
  have hpi : |doubleLinearPolicy V0 α w ε X k ω| =
      w * |longAccountValue V0 α w ε X k ω - shortAccountValue V0 α w ε X k ω| := by
    have h1 : doubleLinearPolicy V0 α w ε X k ω =
        w * (longAccountValue V0 α w ε X k ω - shortAccountValue V0 α w ε X k ω) := by
      rw [doubleLinearPolicy_def, longPolicy_def, shortPolicy_def]
      ring
    rw [h1, abs_mul, abs_of_nonneg hw0]
  rw [hpi, accountValue_def]
  have habs : |longAccountValue V0 α w ε X k ω - shortAccountValue V0 α w ε X k ω| ≤
      longAccountValue V0 α w ε X k ω + shortAccountValue V0 α w ε X k ω := by
    rw [abs_le]
    constructor <;> linarith
  nlinarith [hw0]

end CashFinancing

end Papers.arxiv_2209_12383
