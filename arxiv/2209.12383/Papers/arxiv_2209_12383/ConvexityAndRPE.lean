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

public import Papers.arxiv_2209_12383.Performance
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convexity and Positive Expectation for Double Linear Trading with Transaction Costs

This module formalizes Section III-C of Chung-Han Hsieh, *On Robustness of Double Linear Trading
with Transaction Costs* (`arXiv:2209.12383v1`):

* Convexity (Lemma 3.4, `lemma: convexity`, Remark 3.5): convexity of
  $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ in $w \in \mathcal{W}$ for all
  $(\alpha, w)$ and strict convexity whenever $\alpha \in (0, 1)$, $k > 1$, and
  $(\mu, \varepsilon) \neq (0, 0)$, strict convexity in $\mu$ (Remark 3.5(i)), and the
  first-order optimality / zero-mean minimum properties in $\mu$ (Remark 3.5(ii)).
* Positive expectation (Theorem 3.6, `theorem: Robust Positive Expectation`):
  - Zero transaction costs ($\varepsilon = 0$): $\overline{\mathcal{G}}_k(1/2, w, \mu, 0) > 0$ for
    all $\mu \neq 0$, $w \in \mathcal{W} \setminus \{0\}$, and $k > 1$, with equality at $\mu = 0$.
  - Positive transaction costs ($\varepsilon > 0$): $\overline{\mathcal{G}}_k(\alpha, w, \mu,
    \varepsilon) > 0$ for all $\mu > \mu_+$ or $\mu < \mu_-$ in $[X_{\min}, X_{\max}]$, where
    $\mu_+ := \frac{1}{w}(e^{\frac{1}{k}\log(1/\alpha)} - 1) + \varepsilon$ and
    $\mu_- := \frac{1}{w}(1 - e^{\frac{1}{k}\log(1/(1-\alpha))}) - \varepsilon$.
* Asymptotic threshold behavior (Remark 3.7): $\mu_+ \to \varepsilon$ and $\mu_- \to -\varepsilon$
  as $k \to \infty$, recovering Theorem 3.6(i) from Theorem 3.6(ii) when $\varepsilon = 0$.

## Main declarations

* `expectedCumGainLossFormula_convexOn_weight`, `expectedCumGainLossFormula_strictConvexOn_weight`,
  `expectedCumGainLoss_convexOn_weight`, `expectedCumGainLoss_strictConvexOn_weight`: convexity and
  strict convexity in $w \in \mathcal{W}$ at formula and process levels.
* `expectedCumGainLossFormula_convexOn_mean`, `expectedCumGainLossFormula_strictConvexOn_mean`,
  `deriv_expectedCumGainLoss_mean_eq_zero_iff`, `stationaryMean`,
  `expectedCumGainLossFormula_symm_strict_min_at_zero`,
  `expectedCumGainLossFormula_strict_min_at_stationaryMean`,
  `exists_zero_crossings_expectedCumGainLossFormula`,
  `expectedCumGainLossFormula_pos_outside_roots`: convexity, strict convexity, stationary point
  $\mu_0$ for general $\alpha \in (0, 1)$, zero-crossing roots $\mu_\pm^*$, and positivity outside
  the root interval (Remark 3.5).
* `muPlus`, `muMinus`, `positive_expectation_zero_cost`, `positive_expectation_pos_cost`,
  `expectedCumGainLoss_pos_zero_cost`, `expectedCumGainLoss_pos_pos_cost`: thresholds $\mu_\pm$
  and Positive Expectation Theorem (Theorem 3.6(i)–(ii)).
* `tendsto_muPlus_atTop`, `tendsto_muMinus_atTop`, `tendsto_muPlus_muMinus_zero_cost`,
  `eventually_pos_cost_regime_of_zero_cost`: large-horizon asymptotics of $\mu_\pm$ (Remark 3.7).

## Source correspondence

* Section III-C (Lemma 3.4, `lemma: convexity`, Remark 3.5):
  `expectedCumGainLossFormula_convexOn_weight`,
  `expectedCumGainLossFormula_strictConvexOn_weight`,
  `expectedCumGainLoss_convexOn_weight`,
  `expectedCumGainLoss_strictConvexOn_weight`,
  `expectedCumGainLossFormula_convexOn_mean`,
  `expectedCumGainLossFormula_strictConvexOn_mean`,
  `deriv_expectedCumGainLoss_mean_eq_zero_iff`,
  `stationaryMean`,
  `expectedCumGainLossFormula_symm_strict_min_at_zero`,
  `expectedCumGainLossFormula_strict_min_at_stationaryMean`,
  `exists_zero_crossings_expectedCumGainLossFormula`,
  `expectedCumGainLossFormula_pos_outside_roots`.
* Section III-C (Theorem 3.6, `theorem: Robust Positive Expectation`, Remark 3.7): `muPlus`,
  `muMinus`, `muMinus_neg_and_muPlus_pos`, `positive_expectation_zero_cost`,
  `positive_expectation_pos_cost`, `expectedCumGainLoss_pos_zero_cost`,
  `expectedCumGainLoss_pos_pos_cost`, `tendsto_muPlus_atTop`, `tendsto_muMinus_atTop`,
  `tendsto_muPlus_muMinus_zero_cost`, `eventually_pos_cost_regime_of_zero_cost`.

## Formalization notes

In Lemma 3.4 (`lemma: convexity`), the statement asserts strict convexity in $w \in \mathcal{W}$
for every $\alpha \in (0, 1)$ and $k > 1$ without excluding $(\mu, \varepsilon) = (0, 0)$. When
$\mu = 0$ and $\varepsilon = 0$, $\overline{\mathcal{G}}_k(\alpha, w, 0, 0) = 0$ is constant in $w$
and hence convex but not strictly convex. In Remark 3.5(ii), the displayed equation for the
stationary mean $\mu_0$ at $\alpha \neq 1/2$ writes $e^{\frac{1}{k}\log(\alpha/(1-\alpha))}$
instead of $e^{\frac{1}{k-1}\log((1-\alpha)/\alpha)}$, and existence of two roots $\mu_\pm^*$
inside $[X_{\min}, X_{\max}]$ requires positive endpoint values (e.g., $X_{\min} < \mu_-$ and
$\mu_+ < X_{\max}$). See `CounterexamplesAndWitnesses.lean` and `Papers/arxiv_2209_12383/README.md`
(`## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology ENNReal

namespace Papers.arxiv_2209_12383

section Convexity

private lemma hasDerivAt_expectedCumGainLoss_weight (V0 α μ ε : ℝ) (k : ℕ) (w : ℝ) :
    HasDerivAt (fun u ↦ expectedCumGainLossFormula V0 α u μ ε k)
      (V0 * (α * ((k : ℝ) * (1 + w * (μ - ε)) ^ (k - 1) * (μ - ε)) +
        (1 - α) * ((k : ℝ) * (1 - w * (μ + ε)) ^ (k - 1) * (-(μ + ε))))) w := by
  have h1 : HasDerivAt (fun u ↦ 1 + u * (μ - ε)) (μ - ε) w := by
    simpa using ((hasDerivAt_id' w).mul_const (μ - ε)).const_add 1
  have h2 : HasDerivAt (fun u ↦ 1 - u * (μ + ε)) (-(μ + ε)) w := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id' w).mul_const (μ + ε)).const_sub 1
  have h3 := (h1.pow k).const_mul α
  have h4 := (h2.pow k).const_mul (1 - α)
  have h5 := ((h3.add h4).sub_const 1).const_mul V0
  simpa only [expectedCumGainLossFormula_def, Pi.add_apply, Pi.pow_apply] using h5

private lemma deriv2_expectedCumGainLoss_weight {V0 α μ ε : ℝ} {k : ℕ} (hk : 2 ≤ k) (w : ℝ) :
    (deriv^[2] (fun u ↦ expectedCumGainLossFormula V0 α u μ ε k)) w =
      V0 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) *
        (α * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε) ^ 2 +
          (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) * (μ + ε) ^ 2) := by
  have hderiv_eq : deriv (fun u ↦ expectedCumGainLossFormula V0 α u μ ε k) =
      fun u ↦ V0 * (α * ((k : ℝ) * (1 + u * (μ - ε)) ^ (k - 1) * (μ - ε)) +
        (1 - α) * ((k : ℝ) * (1 - u * (μ + ε)) ^ (k - 1) * (-(μ + ε)))) := by
    ext u
    exact (hasDerivAt_expectedCumGainLoss_weight V0 α μ ε k u).deriv
  have hk_sub : k - 1 - 1 = k - 2 := by omega
  have h1 : HasDerivAt (fun u ↦ 1 + u * (μ - ε)) (μ - ε) w := by
    simpa using ((hasDerivAt_id' w).mul_const (μ - ε)).const_add 1
  have h2 : HasDerivAt (fun u ↦ 1 - u * (μ + ε)) (-(μ + ε)) w := by
    simpa [sub_eq_add_neg] using ((hasDerivAt_id' w).mul_const (μ + ε)).const_sub 1
  have h3 : HasDerivAt
      (fun u ↦ α * ((k : ℝ) * (1 + u * (μ - ε)) ^ (k - 1) * (μ - ε)))
      (α * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε)) * (μ - ε)))
      w := by
    have hp := (h1.pow (k - 1)).const_mul (k : ℝ)
    rw [hk_sub] at hp
    exact (hp.mul_const (μ - ε)).const_mul α
  have h4 : HasDerivAt
      (fun u ↦ (1 - α) * ((k : ℝ) * (1 - u * (μ + ε)) ^ (k - 1) * (-(μ + ε))))
      ((1 - α) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 - w * (μ + ε)) ^ (k - 2) * (-(μ + ε))) *
        (-(μ + ε)))) w := by
    have hp := (h2.pow (k - 1)).const_mul (k : ℝ)
    rw [hk_sub] at hp
    exact (hp.mul_const (-(μ + ε))).const_mul (1 - α)
  have h5 : HasDerivAt
      (fun u ↦ V0 * (α * ((k : ℝ) * (1 + u * (μ - ε)) ^ (k - 1) * (μ - ε)) +
        (1 - α) * ((k : ℝ) * (1 - u * (μ + ε)) ^ (k - 1) * (-(μ + ε)))))
      (V0 * (α * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε)) *
          (μ - ε)) +
        (1 - α) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 - w * (μ + ε)) ^ (k - 2) * (-(μ + ε))) *
          (-(μ + ε))))) w :=
    (h3.add h4).const_mul V0
  change deriv (deriv (fun u ↦ expectedCumGainLossFormula V0 α u μ ε k)) w = _
  rw [hderiv_eq, h5.deriv]
  ring

/-- Expected cumulative gain-loss $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ is
convex in $w \in \mathcal{W}$ for all $k > 1$, $\alpha \in [0, 1]$, and $\mu \in [X_{\min},
X_{\max}]$. -/
theorem expectedCumGainLossFormula_convexOn_weight {V0 α μ ε Xmin Xmax : ℝ} {k : ℕ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hμ : μ ∈ Set.Icc Xmin Xmax) (hk : 1 < k) :
    ConvexOn ℝ (admissibleWeightSet Xmax ε)
      (fun w ↦ expectedCumGainLossFormula V0 α w μ ε k) := by
  have hk2 : 2 ≤ k := hk
  refine convexOn_of_deriv2_nonneg' (convex_Icc 0 (wMax Xmax ε)) ?_ ?_ fun w hw ↦ ?_
  · intro u _
    have hd := (hasDerivAt_expectedCumGainLoss_weight V0 α μ ε k u).differentiableAt
    exact hd.differentiableWithinAt
  · have hderiv_eq : deriv (fun u ↦ expectedCumGainLossFormula V0 α u μ ε k) =
        fun u ↦ V0 * (α * ((k : ℝ) * (1 + u * (μ - ε)) ^ (k - 1) * (μ - ε)) +
          (1 - α) * ((k : ℝ) * (1 - u * (μ + ε)) ^ (k - 1) * (-(μ + ε)))) := by
      ext u; exact (hasDerivAt_expectedCumGainLoss_weight V0 α μ ε k u).deriv
    rw [hderiv_eq]
    intro u _
    fun_prop
  · rw [deriv2_expectedCumGainLoss_weight hk2 w]
    have hL : 0 ≤ 1 + w * (μ - ε) :=
      (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).1.le.trans
        (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).2
    have hS : 0 ≤ 1 - w * (μ + ε) :=
      (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).1.trans
        (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).2
    have h1 : 0 ≤ α * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε) ^ 2 :=
      mul_nonneg (mul_nonneg hα.1 (pow_nonneg hL _)) (sq_nonneg _)
    have h2 : 0 ≤ (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) * (μ + ε) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith [hα.2]) (pow_nonneg hS _)) (sq_nonneg _)
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hV0.le (Nat.cast_nonneg k)) (Nat.cast_nonneg (k - 1)))
      (add_nonneg h1 h2)

/-- **Strict Convexity in Weight**: for $k > 1$, $\alpha \in (0, 1)$,
$\mu \in [X_{\min}, X_{\max}]$, and $(\mu, \varepsilon) \neq (0, 0)$, the expected cumulative
gain-loss $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ is strictly convex in
$w \in \mathcal{W}$. -/
theorem expectedCumGainLossFormula_strictConvexOn_weight {V0 α μ ε Xmin Xmax : ℝ} {k : ℕ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hμ : μ ∈ Set.Icc Xmin Xmax) (hk : 1 < k) (hne : μ ≠ 0 ∨ ε ≠ 0) :
    StrictConvexOn ℝ (admissibleWeightSet Xmax ε)
      (fun w ↦ expectedCumGainLossFormula V0 α w μ ε k) := by
  have hk2 : 2 ≤ k := hk
  refine strictConvexOn_of_deriv2_pos (convex_Icc 0 (wMax Xmax ε)) ?_ fun w hw_int ↦ ?_
  · intro u _
    have hd := (hasDerivAt_expectedCumGainLoss_weight V0 α μ ε k u).differentiableAt
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Icc] at hw_int
    have hw : w ∈ admissibleWeightSet Xmax ε := ⟨hw_int.1.le, hw_int.2.le⟩
    rw [deriv2_expectedCumGainLoss_weight hk2 w]
    have hL_pos : 0 < 1 + w * (μ - ε) :=
      (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).1.trans_le
        (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).2
    have hS_pos : 0 < 1 - w * (μ + ε) := by
      have hw_lt : w < 1 / (Xmax + ε) :=
        hw_int.2.trans_le (wMax_le_one_div_xmax_add Xmax ε)
      have h1 : w * (Xmax + ε) < 1 := (lt_div_iff₀ (by linarith [hXmax, hε.1])).mp hw_lt
      have h2 : w * (μ + ε) ≤ w * (Xmax + ε) :=
        mul_le_mul_of_nonneg_left (by linarith [hμ.2]) hw_int.1.le
      linarith
    have h1_nonneg : 0 ≤ α * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε) ^ 2 :=
      mul_nonneg (mul_nonneg hα.1.le (pow_nonneg hL_pos.le _)) (sq_nonneg _)
    have h2_nonneg : 0 ≤ (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) * (μ + ε) ^ 2 :=
      mul_nonneg (mul_nonneg (by linarith [hα.2]) (pow_nonneg hS_pos.le _)) (sq_nonneg _)
    have hsum_pos : 0 < α * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε) ^ 2 +
        (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) * (μ + ε) ^ 2 := by
      by_cases hme : μ - ε = 0
      · have hpe : μ + ε ≠ 0 := by
          intro hpe0
          rcases hne with hμ0 | hε0
          · exact hμ0 (by linarith)
          · exact hε0 (by linarith)
        have h2_pos : 0 < (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) * (μ + ε) ^ 2 :=
          mul_pos (mul_pos (by linarith [hα.2]) (pow_pos hS_pos _)) (sq_pos_of_ne_zero hpe)
        linarith
      · have h1_pos : 0 < α * (1 + w * (μ - ε)) ^ (k - 2) * (μ - ε) ^ 2 :=
          mul_pos (mul_pos hα.1 (pow_pos hL_pos _)) (sq_pos_of_ne_zero hme)
        linarith
    exact mul_pos (mul_pos (mul_pos hV0 (Nat.cast_pos.mpr (by omega)))
      (Nat.cast_pos.mpr (by omega))) hsum_pos

/-- **Process-Level Convexity in Weight** (Lemma 3.4): under independent bounded returns $X(j)$
with common mean $\mu$, the expected cumulative gain-loss $\overline{\mathcal{G}}_k$ is convex in
$w \in \mathcal{W}$ for all $k > 1$ and $\alpha \in [0, 1]$. -/
theorem expectedCumGainLoss_convexOn_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α μ ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ} {k : ℕ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (hk : 1 < k) :
    ConvexOn ℝ (admissibleWeightSet Xmax ε)
      (fun w ↦ expectedCumGainLoss P V0 α w ε X k) := by
  have hμ_mem : μ ∈ Set.Icc Xmin Xmax := by
    rw [← hμ 0]
    exact integral_mem_Icc_of_ae_bounds
      ((memLp_two_of_ae_bounds (hXm 0).aemeasurable (hXb 0)).integrable one_le_two) (hXb 0)
  have hfun : (fun w ↦ expectedCumGainLoss P V0 α w ε X k) =
      fun w ↦ expectedCumGainLossFormula V0 α w μ ε k :=
    funext fun w ↦ expected_cumGainLoss_eq hX hXm hXb hμ k
  rw [hfun]
  exact expectedCumGainLossFormula_convexOn_weight hV0 hXmin hXmax hε hα hμ_mem hk

/-- **Process-Level Strict Convexity in Weight** (Lemma 3.4): under independent bounded returns
$X(j)$ with common mean $\mu$ and $(\mu, \varepsilon) \neq (0, 0)$, the expected cumulative
gain-loss $\overline{\mathcal{G}}_k$ is strictly convex in $w \in \mathcal{W}$ for all $k > 1$ and
$\alpha \in (0, 1)$. -/
theorem expectedCumGainLoss_strictConvexOn_weight {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α μ ε Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ} {k : ℕ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) (hk : 1 < k) (hne : μ ≠ 0 ∨ ε ≠ 0) :
    StrictConvexOn ℝ (admissibleWeightSet Xmax ε)
      (fun w ↦ expectedCumGainLoss P V0 α w ε X k) := by
  have hμ_mem : μ ∈ Set.Icc Xmin Xmax := by
    rw [← hμ 0]
    exact integral_mem_Icc_of_ae_bounds
      ((memLp_two_of_ae_bounds (hXm 0).aemeasurable (hXb 0)).integrable one_le_two) (hXb 0)
  have hfun : (fun w ↦ expectedCumGainLoss P V0 α w ε X k) =
      fun w ↦ expectedCumGainLossFormula V0 α w μ ε k :=
    funext fun w ↦ expected_cumGainLoss_eq hX hXm hXb hμ k
  rw [hfun]
  exact expectedCumGainLossFormula_strictConvexOn_weight hV0 hXmin hXmax hε hα hμ_mem hk hne

private lemma hasDerivAt_expectedCumGainLoss_mean (V0 α w ε : ℝ) (k : ℕ) (μ : ℝ) :
    HasDerivAt (fun m ↦ expectedCumGainLossFormula V0 α w m ε k)
      (V0 * (α * ((k : ℝ) * (1 + w * (μ - ε)) ^ (k - 1) * w) +
        (1 - α) * ((k : ℝ) * (1 - w * (μ + ε)) ^ (k - 1) * (-w)))) μ := by
  have h1 : HasDerivAt (fun m ↦ 1 + w * (m - ε)) w μ := by
    simpa using (((hasDerivAt_id' μ).sub_const ε).const_mul w).const_add 1
  have h2 : HasDerivAt (fun m ↦ 1 - w * (m + ε)) (-w) μ := by
    simpa [sub_eq_add_neg] using (((hasDerivAt_id' μ).add_const ε).const_mul w).const_sub 1
  have h3 := (h1.pow k).const_mul α
  have h4 := (h2.pow k).const_mul (1 - α)
  have h5 := ((h3.add h4).sub_const 1).const_mul V0
  simpa only [expectedCumGainLossFormula_def, Pi.add_apply, Pi.pow_apply] using h5

private lemma deriv2_expectedCumGainLoss_mean {V0 α w ε : ℝ} {k : ℕ} (hk : 2 ≤ k) (μ : ℝ) :
    (deriv^[2] (fun m ↦ expectedCumGainLossFormula V0 α w m ε k)) μ =
      V0 * (k : ℝ) * ((k - 1 : ℕ) : ℝ) * w ^ 2 *
        (α * (1 + w * (μ - ε)) ^ (k - 2) + (1 - α) * (1 - w * (μ + ε)) ^ (k - 2)) := by
  have hderiv_eq : deriv (fun m ↦ expectedCumGainLossFormula V0 α w m ε k) =
      fun m ↦ V0 * (α * ((k : ℝ) * (1 + w * (m - ε)) ^ (k - 1) * w) +
        (1 - α) * ((k : ℝ) * (1 - w * (m + ε)) ^ (k - 1) * (-w))) := by
    ext m; exact (hasDerivAt_expectedCumGainLoss_mean V0 α w ε k m).deriv
  have hk_sub : k - 1 - 1 = k - 2 := by omega
  have h1 : HasDerivAt (fun m ↦ 1 + w * (m - ε)) w μ := by
    simpa using (((hasDerivAt_id' μ).sub_const ε).const_mul w).const_add 1
  have h2 : HasDerivAt (fun m ↦ 1 - w * (m + ε)) (-w) μ := by
    simpa [sub_eq_add_neg] using (((hasDerivAt_id' μ).add_const ε).const_mul w).const_sub 1
  have h3 : HasDerivAt
      (fun m ↦ α * ((k : ℝ) * (1 + w * (m - ε)) ^ (k - 1) * w))
      (α * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + w * (μ - ε)) ^ (k - 2) * w) * w)) μ := by
    have hp := (h1.pow (k - 1)).const_mul (k : ℝ)
    rw [hk_sub] at hp
    exact (hp.mul_const w).const_mul α
  have h4 : HasDerivAt
      (fun m ↦ (1 - α) * ((k : ℝ) * (1 - w * (m + ε)) ^ (k - 1) * (-w)))
      ((1 - α) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 - w * (μ + ε)) ^ (k - 2) * (-w)) * (-w)))
      μ := by
    have hp := (h2.pow (k - 1)).const_mul (k : ℝ)
    rw [hk_sub] at hp
    exact (hp.mul_const (-w)).const_mul (1 - α)
  have h5 : HasDerivAt
      (fun m ↦ V0 * (α * ((k : ℝ) * (1 + w * (m - ε)) ^ (k - 1) * w) +
        (1 - α) * ((k : ℝ) * (1 - w * (m + ε)) ^ (k - 1) * (-w))))
      (V0 * (α * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 + w * (μ - ε)) ^ (k - 2) * w) * w) +
        (1 - α) * ((k : ℝ) * (((k - 1 : ℕ) : ℝ) * (1 - w * (μ + ε)) ^ (k - 2) * (-w)) * (-w))))
      μ :=
    (h3.add h4).const_mul V0
  change deriv (deriv (fun m ↦ expectedCumGainLossFormula V0 α w m ε k)) μ = _
  rw [hderiv_eq, h5.deriv]
  ring

/-- **Convexity in Mean** (Remark 3.5(i)): for fixed $w \in \mathcal{W}$, $\alpha \in [0, 1]$, and
$k > 1$, the expected cumulative gain-loss $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$
is convex in $\mu \in [X_{\min}, X_{\max}]$. -/
theorem expectedCumGainLossFormula_convexOn_mean {V0 α w ε Xmin Xmax : ℝ} {k : ℕ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hk : 1 < k) :
    ConvexOn ℝ (Set.Icc Xmin Xmax) (fun μ ↦ expectedCumGainLossFormula V0 α w μ ε k) := by
  have hk2 : 2 ≤ k := hk
  refine convexOn_of_deriv2_nonneg' (convex_Icc Xmin Xmax) ?_ ?_ fun μ hμ ↦ ?_
  · intro m _
    have hd := (hasDerivAt_expectedCumGainLoss_mean V0 α w ε k m).differentiableAt
    exact hd.differentiableWithinAt
  · have hderiv_eq : deriv (fun m ↦ expectedCumGainLossFormula V0 α w m ε k) =
        fun m ↦ V0 * (α * ((k : ℝ) * (1 + w * (m - ε)) ^ (k - 1) * w) +
          (1 - α) * ((k : ℝ) * (1 - w * (m + ε)) ^ (k - 1) * (-w))) := by
      ext m; exact (hasDerivAt_expectedCumGainLoss_mean V0 α w ε k m).deriv
    rw [hderiv_eq]
    intro m _
    fun_prop
  · rw [deriv2_expectedCumGainLoss_mean hk2 μ]
    have hL : 0 ≤ 1 + w * (μ - ε) :=
      (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).1.le.trans
        (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).2
    have hS : 0 ≤ 1 - w * (μ + ε) :=
      (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).1.trans
        (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).2
    have h1 : 0 ≤ α * (1 + w * (μ - ε)) ^ (k - 2) :=
      mul_nonneg hα.1 (pow_nonneg hL _)
    have h2 : 0 ≤ (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) :=
      mul_nonneg (by linarith [hα.2]) (pow_nonneg hS _)
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hV0.le (Nat.cast_nonneg k)) (Nat.cast_nonneg (k - 1)))
        (sq_nonneg w))
      (add_nonneg h1 h2)

/-- **Strict Convexity in Mean** (Remark 3.5(i)): for fixed $w \in \mathcal{W}$,
$\alpha \in (0, 1)$, and $k > 1$, the expected cumulative gain-loss
$\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ is strictly convex in
$\mu \in [X_{\min}, X_{\max}]$ whenever $w \neq 0$. -/
theorem expectedCumGainLossFormula_strictConvexOn_mean {V0 α w ε Xmin Xmax : ℝ} {k : ℕ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0) (hk : 1 < k) :
    StrictConvexOn ℝ (Set.Icc Xmin Xmax)
      (fun μ ↦ expectedCumGainLossFormula V0 α w μ ε k) := by
  have hk2 : 2 ≤ k := hk
  refine strictConvexOn_of_deriv2_pos' (convex_Icc Xmin Xmax) ?_ fun μ hμ ↦ ?_
  · intro m _
    have hd := (hasDerivAt_expectedCumGainLoss_mean V0 α w ε k m).differentiableAt
    exact hd.continuousAt.continuousWithinAt
  · rw [deriv2_expectedCumGainLoss_mean hk2 μ]
    have hL_pos : 0 < 1 + w * (μ - ε) :=
      (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).1.trans_le
        (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).2
    have hS_nonneg : 0 ≤ 1 - w * (μ + ε) :=
      (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).1.trans
        (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).2
    have h1 : 0 < α * (1 + w * (μ - ε)) ^ (k - 2) := mul_pos hα.1 (pow_pos hL_pos _)
    have h2 : 0 ≤ (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) :=
      mul_nonneg (by linarith [hα.2]) (pow_nonneg hS_nonneg _)
    exact mul_pos
      (mul_pos (mul_pos (mul_pos hV0 (Nat.cast_pos.mpr (by omega)))
        (Nat.cast_pos.mpr (by omega))) (sq_pos_of_ne_zero hw_ne))
      (by linarith)

/-- **First-Order Stationarity Condition in Mean** (Remark 3.5(ii)): for $V_0 > 0$, $w \neq 0$,
and $k > 1$, the derivative $\frac{\partial}{\partial\mu}\overline{\mathcal{G}}_k(\alpha, w, \mu,
\varepsilon)$ vanishes at $\mu_0$ if and only if
$\alpha (1 + w(\mu_0 - \varepsilon))^{k-1} = (1 - \alpha)(1 - w(\mu_0 + \varepsilon))^{k-1}$.
In particular, when $\alpha = 1/2$, $\mu_0 = 0$ is always a stationary point. -/
lemma deriv_expectedCumGainLoss_mean_eq_zero_iff {V0 α w ε μ₀ : ℝ} (hV0 : 0 < V0) (hw : w ≠ 0)
    {k : ℕ} (hk : 1 < k) :
    deriv (fun m ↦ expectedCumGainLossFormula V0 α w m ε k) μ₀ = 0 ↔
      α * (1 + w * (μ₀ - ε)) ^ (k - 1) = (1 - α) * (1 - w * (μ₀ + ε)) ^ (k - 1) := by
  rw [(hasDerivAt_expectedCumGainLoss_mean V0 α w ε k μ₀).deriv]
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : V0 * ((k : ℝ) * w) ≠ 0 := mul_ne_zero hV0.ne' (mul_ne_zero hk_ne hw)
  have hrew :
      V0 * (α * ((k : ℝ) * (1 + w * (μ₀ - ε)) ^ (k - 1) * w) +
        (1 - α) * ((k : ℝ) * (1 - w * (μ₀ + ε)) ^ (k - 1) * (-w))) =
      (V0 * ((k : ℝ) * w)) *
        (α * (1 + w * (μ₀ - ε)) ^ (k - 1) - (1 - α) * (1 - w * (μ₀ + ε)) ^ (k - 1)) := by
    ring
  rw [hrew, mul_eq_zero, or_iff_right hfac, sub_eq_zero]

private lemma strictConvexOn_lt_of_hasDerivAt_zero {g : ℝ → ℝ} {s : Set ℝ}
    (hg : StrictConvexOn ℝ s g) {x₀ x : ℝ}
    (hx₀ : x₀ ∈ s) (hd : HasDerivAt g 0 x₀) (hx : x ∈ s) (hx_ne : x ≠ x₀) :
    g x₀ < g x := by
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · have hsl := hg.slope_lt_of_hasDerivAt hx hx₀ hlt hd
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hlt)] at hsl
    linarith
  · have hsl := hg.lt_slope_of_hasDerivAt hx₀ hx hgt hd
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hgt)] at hsl
    linarith

/-- **Minimum at $\mu_0 = 0$ in the Balanced Case $\alpha = 1/2$** (Remark 3.5(ii)): for
$\alpha = 1/2$, $\varepsilon \in (0, 1]$, $w \in \mathcal{W} \setminus \{0\}$, and $k > 1$, the
expected cumulative gain-loss $\overline{\mathcal{G}}_k(1/2, w, \mu, \varepsilon)$ attains its
strict minimum on $[X_{\min}, X_{\max}]$ at $\mu_0 = 0$ (assuming $0 \in [X_{\min}, X_{\max}]$),
with negative minimum value $\overline{\mathcal{G}}_k(1/2, w, 0, \varepsilon) < 0$. -/
lemma expectedCumGainLossFormula_symm_strict_min_at_zero {V0 w ε μ Xmin Xmax : ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    (h0_mem : (0 : ℝ) ∈ Set.Icc Xmin Xmax) (hμ_mem : μ ∈ Set.Icc Xmin Xmax) (hμ_ne : μ ≠ 0)
    {k : ℕ} (hk : 1 < k) :
    expectedCumGainLossFormula V0 (1 / 2) w 0 ε k < 0 ∧
      expectedCumGainLossFormula V0 (1 / 2) w 0 ε k <
        expectedCumGainLossFormula V0 (1 / 2) w μ ε k := by
  refine ⟨expectedCumGainLossFormula_zero_mean_neg (α := 1 / 2) hV0 hε hw hw_ne
    (by omega : 1 ≤ k), ?_⟩
  let g : ℝ → ℝ := fun m ↦ expectedCumGainLossFormula V0 (1 / 2) w m ε k
  have hsc : StrictConvexOn ℝ (Set.Icc Xmin Xmax) g :=
    expectedCumGainLossFormula_strictConvexOn_mean hV0 hXmin hXmax
      ⟨hε.1.le, hε.2⟩ (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1) hw hw_ne hk
  have hd0 : HasDerivAt g 0 0 := by
    have h := hasDerivAt_expectedCumGainLoss_mean V0 (1 / 2) w ε k 0
    have hzero : V0 * ((1 / 2 : ℝ) * ((k : ℝ) * (1 + w * (0 - ε)) ^ (k - 1) * w) +
        (1 - 1 / 2) * ((k : ℝ) * (1 - w * (0 + ε)) ^ (k - 1) * (-w))) = 0 := by
      ring
    rwa [hzero] at h
  exact strictConvexOn_lt_of_hasDerivAt_zero hsc h0_mem hd0 hμ_mem hμ_ne

/-- Stationary mean $\mu_0$ minimizing $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$
with respect to $\mu$ for $\alpha \in (0, 1)$, $w \neq 0$, and $k > 1$:
$$\mu_0 := \frac{(r - 1)(1 - w \varepsilon)}{w(r + 1)}, \qquad
r := \exp\!\left(\frac{1}{k - 1}\log\!\left(\frac{1 - \alpha}{\alpha}\right)\right).$$ -/
@[expose]
noncomputable def stationaryMean (α w ε : ℝ) (k : ℕ) : ℝ :=
  ((Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α)) - 1) * (1 - w * ε)) /
    (w * (Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α)) + 1))

lemma stationaryMean_def (α w ε : ℝ) (k : ℕ) :
    stationaryMean α w ε k =
      ((Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α)) - 1) * (1 - w * ε)) /
        (w * (Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α)) + 1)) :=
  rfl

@[simp]
lemma stationaryMean_half (w ε : ℝ) (k : ℕ) :
    stationaryMean 2⁻¹ w ε k = 0 := by
  rw [stationaryMean_def]
  have hdiv : (1 - (2⁻¹ : ℝ)) / (2⁻¹ : ℝ) = 1 := by norm_num
  rw [hdiv, Real.log_one, mul_zero, Real.exp_zero]
  simp

private lemma one_add_w_stationaryMean_sub_eps {α w ε : ℝ} (hw : w ≠ 0) (k : ℕ) :
    let r := Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))
    1 + w * (stationaryMean α w ε k - ε) = 2 * r * (1 - w * ε) / (r + 1) := by
  intro r
  have hr1 : r + 1 ≠ 0 := by
    linarith [Real.exp_pos ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))]
  rw [stationaryMean_def]
  change 1 + w * (((r - 1) * (1 - w * ε)) / (w * (r + 1)) - ε) =
    2 * r * (1 - w * ε) / (r + 1)
  field_simp [hw, hr1]
  ring

private lemma one_sub_w_stationaryMean_add_eps {α w ε : ℝ} (hw : w ≠ 0) (k : ℕ) :
    let r := Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))
    1 - w * (stationaryMean α w ε k + ε) = 2 * (1 - w * ε) / (r + 1) := by
  intro r
  have hr1 : r + 1 ≠ 0 := by
    linarith [Real.exp_pos ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))]
  rw [stationaryMean_def]
  change 1 - w * (((r - 1) * (1 - w * ε)) / (w * (r + 1)) + ε) =
    2 * (1 - w * ε) / (r + 1)
  field_simp [hw, hr1]
  ring

private lemma exp_stationaryRatio_pow {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {k : ℕ} (hk : 1 < k) :
    (Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))) ^ (k - 1) = (1 - α) / α := by
  rw [← Real.exp_nat_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have hk1 : (k : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (k : ℝ) := Nat.one_lt_cast.mpr hk
    linarith
  have harg : ((k : ℝ) - 1) * ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α)) =
      Real.log ((1 - α) / α) := by
    field_simp [hk1]
  rw [harg, Real.exp_log (div_pos (by linarith [hα.2]) hα.1)]

/-- First-order derivative of $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ with respect
to $\mu$ vanishes at $\mu_0 = \mathrm{stationaryMean}(\alpha, w, \varepsilon, k)$
(Remark 3.5(ii)). -/
lemma hasDerivAt_expectedCumGainLoss_mean_stationaryMean {V0 α w ε : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : w ≠ 0) {k : ℕ} (hk : 1 < k) :
    HasDerivAt (fun m ↦ expectedCumGainLossFormula V0 α w m ε k) 0
      (stationaryMean α w ε k) := by
  have hd := hasDerivAt_expectedCumGainLoss_mean V0 α w ε k (stationaryMean α w ε k)
  have hL := one_add_w_stationaryMean_sub_eps (α := α) (ε := ε) hw k
  have hS := one_sub_w_stationaryMean_add_eps (α := α) (ε := ε) hw k
  dsimp only at hL hS
  set r := Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))
  have hr1 : r + 1 ≠ 0 := by
    linarith [Real.exp_pos ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))]
  have hpow : r ^ (k - 1) = (1 - α) / α := exp_stationaryRatio_pow hα hk
  have hstat : α * (1 + w * (stationaryMean α w ε k - ε)) ^ (k - 1) =
      (1 - α) * (1 - w * (stationaryMean α w ε k + ε)) ^ (k - 1) := by
    have hrew2 : 2 * r * (1 - w * ε) = r * (2 * (1 - w * ε)) := by ring
    rw [hL, hS, hrew2, div_pow, div_pow, mul_pow, hpow]
    field_simp [hα.1.ne', pow_ne_zero (k - 1) hr1]
  have hzero : V0 * (α * ((k : ℝ) * (1 + w * (stationaryMean α w ε k - ε)) ^ (k - 1) * w) +
      (1 - α) * ((k : ℝ) * (1 - w * (stationaryMean α w ε k + ε)) ^ (k - 1) * (-w))) = 0 := by
    have h1 : α * ((k : ℝ) * (1 + w * (stationaryMean α w ε k - ε)) ^ (k - 1) * w) =
        (k : ℝ) * w * (α * (1 + w * (stationaryMean α w ε k - ε)) ^ (k - 1)) := by ring
    have h2 : (1 - α) * ((k : ℝ) * (1 - w * (stationaryMean α w ε k + ε)) ^ (k - 1) * (-w)) =
        -((k : ℝ) * w * ((1 - α) * (1 - w * (stationaryMean α w ε k + ε)) ^ (k - 1))) := by ring
    rw [h1, h2, hstat]
    ring
  rwa [hzero] at hd

/-- Zero derivative of $\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ with respect to
$\mu$ at the stationary point $\mu_0 = \mathrm{stationaryMean}(\alpha, w, \varepsilon, k)$
(Remark 3.5(ii)). -/
theorem deriv_expectedCumGainLoss_mean_stationaryMean {V0 α w ε : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : w ≠ 0) {k : ℕ} (hk : 1 < k) :
    deriv (fun m ↦ expectedCumGainLossFormula V0 α w m ε k)
      (stationaryMean α w ε k) = 0 :=
  (hasDerivAt_expectedCumGainLoss_mean_stationaryMean hα hw hk).deriv

private lemma expectedCumGainLossFormula_strictConvexOn_domain {V0 α w ε : ℝ}
    (hV0 : 0 < V0) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw_pos : 0 < w) {k : ℕ} (hk : 1 < k) :
    StrictConvexOn ℝ (Set.Icc (ε - 1 / w) (1 / w - ε))
      (fun μ ↦ expectedCumGainLossFormula V0 α w μ ε k) := by
  have hk2 : 2 ≤ k := hk
  refine strictConvexOn_of_deriv2_pos (convex_Icc _ _) ?_ fun μ hμ ↦ ?_
  · intro m _
    have hd := (hasDerivAt_expectedCumGainLoss_mean V0 α w ε k m).differentiableAt
    exact hd.continuousAt.continuousWithinAt
  · rw [interior_Icc] at hμ
    rw [deriv2_expectedCumGainLoss_mean hk2 μ]
    have hL_pos : 0 < 1 + w * (μ - ε) := by
      have h1 : w * (ε - 1 / w) < w * μ := mul_lt_mul_of_pos_left hμ.1 hw_pos
      have h2 : w * (ε - 1 / w) = w * ε - 1 := by
        field_simp [hw_pos.ne']
      linarith
    have hS_pos : 0 < 1 - w * (μ + ε) := by
      have h1 : w * μ < w * (1 / w - ε) := mul_lt_mul_of_pos_left hμ.2 hw_pos
      have h2 : w * (1 / w - ε) = 1 - w * ε := by
        field_simp [hw_pos.ne']
      linarith
    have h1 : 0 < α * (1 + w * (μ - ε)) ^ (k - 2) := mul_pos hα.1 (pow_pos hL_pos _)
    have h2 : 0 < (1 - α) * (1 - w * (μ + ε)) ^ (k - 2) :=
      mul_pos (by linarith [hα.2]) (pow_pos hS_pos _)
    exact mul_pos
      (mul_pos (mul_pos (mul_pos hV0 (Nat.cast_pos.mpr (by omega)))
        (Nat.cast_pos.mpr (by omega))) (sq_pos_of_ne_zero hw_pos.ne'))
      (by linarith)

private lemma stationaryMean_mem_domain (α : ℝ) {w ε Xmax : ℝ} (hε : 0 ≤ ε)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0) (k : ℕ) :
    stationaryMean α w ε k ∈ Set.Icc (ε - 1 / w) (1 / w - ε) := by
  have hw_pos : 0 < w := lt_of_le_of_ne (nonneg_of_mem_admissibleWeightSet hw) hw_ne.symm
  have hw_le : w * (1 + ε) ≤ 1 :=
    (le_div_iff₀ (by linarith)).mp (hw.2.trans (wMax_le_one_div_one_add Xmax ε))
  have h1wε : 0 < 1 - w * ε := by nlinarith
  rw [stationaryMean_def]
  set r := Real.exp ((1 / ((k : ℝ) - 1)) * Real.log ((1 - α) / α))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr1_pos : 0 < r + 1 := by linarith
  have hlo : -1 < (r - 1) / (r + 1) := by
    rw [lt_div_iff₀ hr1_pos]
    linarith
  have hhi : (r - 1) / (r + 1) < 1 := by
    rw [div_lt_one hr1_pos]
    linarith
  have hrew : ((r - 1) * (1 - w * ε)) / (w * (r + 1)) =
      ((r - 1) / (r + 1)) * ((1 - w * ε) / w) := by
    field_simp [hw_ne, hr1_pos.ne']
  have hfac_pos : 0 < (1 - w * ε) / w := div_pos h1wε hw_pos
  have hlo_eq : ε - 1 / w = -1 * ((1 - w * ε) / w) := by
    field_simp [hw_ne]
    ring
  have hhi_eq : 1 / w - ε = 1 * ((1 - w * ε) / w) := by
    field_simp [hw_ne]
  refine ⟨?_, ?_⟩
  · rw [hrew, hlo_eq]
    exact mul_le_mul_of_nonneg_right hlo.le hfac_pos.le
  · rw [hrew, hhi_eq]
    exact mul_le_mul_of_nonneg_right hhi.le hfac_pos.le

/-- Strict negativity of the expected cumulative gain-loss at the stationary mean
$\mu_0 = \mathrm{stationaryMean}(\alpha, w, \varepsilon, k)$ under positive transaction costs
$\varepsilon \in (0, 1]$, $\alpha \in (0, 1)$, $w \in \mathcal{W} \setminus \{0\}$, and $k > 1$:
$\overline{\mathcal{G}}_k(\alpha, w, \mu_0, \varepsilon) < 0$ (Remark 3.5(ii)). -/
theorem expectedCumGainLossFormula_stationaryMean_neg {V0 α w ε Xmax : ℝ}
    (hV0 : 0 < V0) (hXmax : 0 < Xmax) (hε : ε ∈ Set.Ioc (0 : ℝ) 1)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    {k : ℕ} (hk : 1 < k) :
    expectedCumGainLossFormula V0 α w (stationaryMean α w ε k) ε k < 0 := by
  have hzero_neg := expectedCumGainLossFormula_zero_mean_neg (α := α) hV0 hε hw hw_ne
    (by omega : 1 ≤ k)
  have hw_pos : 0 < w := lt_of_le_of_ne (nonneg_of_mem_admissibleWeightSet hw) hw_ne.symm
  have hS_max : 0 ≤ 1 - w * (Xmax + ε) :=
    (shortReturnFactor_nonneg_of_le hXmax hε.1.le hw le_rfl).1
  have h1wε : 0 < 1 - w * ε := by nlinarith [hw_pos, hXmax]
  by_cases hstat0 : stationaryMean α w ε k = 0
  · rwa [hstat0]
  · have hsc := expectedCumGainLossFormula_strictConvexOn_domain (ε := ε) hV0 hα hw_pos hk
    have hstat_mem := stationaryMean_mem_domain α hε.1.le hw hw_ne k
    have h0_mem : (0 : ℝ) ∈ Set.Icc (ε - 1 / w) (1 / w - ε) := by
      refine ⟨?_, ?_⟩
      · rw [sub_nonpos, le_div_iff₀ hw_pos]
        linarith
      · rw [sub_nonneg, le_div_iff₀ hw_pos]
        linarith
    have hlt := strictConvexOn_lt_of_hasDerivAt_zero hsc hstat_mem
      (hasDerivAt_expectedCumGainLoss_mean_stationaryMean hα hw_ne hk) h0_mem
      (Ne.symm hstat0)
    exact hlt.trans hzero_neg

/-- **Strict Minimum at the Stationary Mean $\mu_0$** (Remark 3.5(ii)): for $V_0 > 0$,
$-1 < X_{\min}$, $0 < X_{\max}$, $\varepsilon \in [0, 1]$, $\alpha \in (0, 1)$,
$w \in \mathcal{W} \setminus \{0\}$, and $k > 1$, the expected cumulative gain-loss
$\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon)$ attains its strict global minimum on
$[X_{\min}, X_{\max}]$ at $\mu_0 = \mathrm{stationaryMean}(\alpha, w, \varepsilon, k)$. -/
theorem expectedCumGainLossFormula_strict_min_at_stationaryMean {V0 α w ε μ Xmin Xmax : ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Icc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    (hμ : μ ∈ Set.Icc Xmin Xmax) {k : ℕ} (hμ_ne : μ ≠ stationaryMean α w ε k)
    (hk : 1 < k) :
    expectedCumGainLossFormula V0 α w (stationaryMean α w ε k) ε k <
      expectedCumGainLossFormula V0 α w μ ε k := by
  have hw_pos : 0 < w := lt_of_le_of_ne (nonneg_of_mem_admissibleWeightSet hw) hw_ne.symm
  have hsc := expectedCumGainLossFormula_strictConvexOn_domain (ε := ε) hV0 hα hw_pos hk
  have hstat_mem := stationaryMean_mem_domain α hε.1 hw hw_ne k
  have hμ_mem : μ ∈ Set.Icc (ε - 1 / w) (1 / w - ε) := by
    have hL : 0 < 1 + w * (μ - ε) :=
      (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).1.trans_le
        (longReturnFactor_pos_of_ge hXmin hε.1 hw hμ.1).2
    have hS : 0 ≤ 1 - w * (μ + ε) :=
      (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).1.trans
        (shortReturnFactor_nonneg_of_le hXmax hε.1 hw hμ.2).2
    refine ⟨?_, ?_⟩
    · rw [sub_le_comm, le_div_iff₀ hw_pos]
      linarith
    · rw [le_sub_iff_add_le, le_div_iff₀ hw_pos]
      linarith
  exact strictConvexOn_lt_of_hasDerivAt_zero hsc hstat_mem
    (hasDerivAt_expectedCumGainLoss_mean_stationaryMean hα hw_ne hk) hμ_mem hμ_ne

/-- Outside the interval $[\mu_-^*, \mu_+^*]$ bounded by two zero-crossings
$\mu_-^* < \mu_0 < \mu_+^*$ where $\overline{\mathcal{G}}_k(\alpha, w, \mu_0, \varepsilon) < 0$,
strict convexity on $[X_{\min}, X_{\max}]$ implies $\overline{\mathcal{G}}_k(\alpha, w, \mu,
\varepsilon) > 0$ for all $\mu \in [X_{\min}, X_{\max}]$ with $\mu < \mu_-^*$ or
$\mu > \mu_+^*$ (Remark 3.5(ii)). -/
lemma expectedCumGainLossFormula_pos_outside_roots
    {V0 α w ε Xmin Xmax μStarMinus μ₀ μStarPlus : ℝ} {k : ℕ}
    (hsc : StrictConvexOn ℝ (Set.Icc Xmin Xmax)
      (fun μ ↦ expectedCumGainLossFormula V0 α w μ ε k))
    (hminus_mem : μStarMinus ∈ Set.Icc Xmin Xmax)
    (hplus_mem : μStarPlus ∈ Set.Icc Xmin Xmax)
    (hminus_lt : μStarMinus < μ₀) (hlt_plus : μ₀ < μStarPlus)
    (hminus_zero : expectedCumGainLossFormula V0 α w μStarMinus ε k = 0)
    (h0_neg : expectedCumGainLossFormula V0 α w μ₀ ε k < 0)
    (hplus_zero : expectedCumGainLossFormula V0 α w μStarPlus ε k = 0)
    {μ : ℝ} (hμ : μ ∈ Set.Icc Xmin Xmax) (hout : μ < μStarMinus ∨ μStarPlus < μ) :
    0 < expectedCumGainLossFormula V0 α w μ ε k := by
  let g : ℝ → ℝ := fun m ↦ expectedCumGainLossFormula V0 α w m ε k
  change 0 < g μ
  have h0_mem : μ₀ ∈ Set.Icc Xmin Xmax :=
    ⟨hminus_mem.1.trans hminus_lt.le, hlt_plus.le.trans hplus_mem.2⟩
  rcases hout with hlt | hgt
  · have hden : 0 < μ₀ - μ := by linarith
    set a : ℝ := (μ₀ - μStarMinus) / (μ₀ - μ)
    set b : ℝ := (μStarMinus - μ) / (μ₀ - μ)
    have ha : 0 < a := div_pos (by linarith) hden
    have hb : 0 < b := div_pos (by linarith) hden
    have hab : a + b = 1 := by
      simp only [a, b]
      field_simp [hden.ne']
      ring
    have hcomb : a • μ + b • μ₀ = μStarMinus := by
      simp only [a, b, smul_eq_mul]
      field_simp [hden.ne']
      ring
    have hsc_lt := hsc.2 hμ h0_mem (by linarith) ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hsc_lt
    change g μStarMinus < a * g μ + b * g μ₀ at hsc_lt
    have hg_minus : g μStarMinus = 0 := hminus_zero
    have hg0 : g μ₀ < 0 := h0_neg
    have hbn : b * g μ₀ < 0 := mul_neg_of_pos_of_neg hb hg0
    have hap : 0 < a * g μ := by linarith
    exact pos_of_mul_pos_right hap ha.le
  · have hden : 0 < μ - μ₀ := by linarith
    set a : ℝ := (μ - μStarPlus) / (μ - μ₀)
    set b : ℝ := (μStarPlus - μ₀) / (μ - μ₀)
    have ha : 0 < a := div_pos (by linarith) hden
    have hb : 0 < b := div_pos (by linarith) hden
    have hab : a + b = 1 := by
      simp only [a, b]
      field_simp [hden.ne']
      ring
    have hcomb : a • μ₀ + b • μ = μStarPlus := by
      simp only [a, b, smul_eq_mul]
      field_simp [hden.ne']
      ring
    have hsc_lt := hsc.2 h0_mem hμ (by linarith) ha hb hab
    rw [hcomb, smul_eq_mul, smul_eq_mul] at hsc_lt
    change g μStarPlus < a * g μ₀ + b * g μ at hsc_lt
    have hg_plus : g μStarPlus = 0 := hplus_zero
    have hg0 : g μ₀ < 0 := h0_neg
    have han : a * g μ₀ < 0 := mul_neg_of_pos_of_neg ha hg0
    have hbp : 0 < b * g μ := by linarith
    exact pos_of_mul_pos_right hbp hb.le

/-- **Existence of Zero-Crossings $\mu_\pm^*$ and Positivity Outside $[\mu_-^*, \mu_+^*]$**
(Remark 3.5(ii)): when $\varepsilon \in (0, 1]$, $\alpha \in (0, 1)$, $w \in \mathcal{W} \setminus
\{0\}$, $k > 1$, the stationary mean $\mu_0 := \mathrm{stationaryMean}(\alpha, w, \varepsilon, k)$
lies in $[X_{\min}, X_{\max}]$, and $\overline{\mathcal{G}}_k$ is strictly positive at both
endpoints $X_{\min}$ and $X_{\max}$, there exist zero-crossings
$\mu_-^* \in (X_{\min}, \mu_0)$ and $\mu_+^* \in (\mu_0, X_{\max})$ such that
$\overline{\mathcal{G}}_k(\alpha, w, \mu_\pm^*, \varepsilon) = 0$ and
$\overline{\mathcal{G}}_k(\alpha, w, \mu, \varepsilon) > 0$ for all $\mu \in [X_{\min}, X_{\max}]$
with $\mu < \mu_-^*$ or $\mu > \mu_+^*$. -/
theorem exists_zero_crossings_expectedCumGainLossFormula
    {V0 α w ε Xmin Xmax : ℝ} (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0) {k : ℕ} (hk : 1 < k)
    (hmin_pos : 0 < expectedCumGainLossFormula V0 α w Xmin ε k)
    (hmax_pos : 0 < expectedCumGainLossFormula V0 α w Xmax ε k)
    (hstat_mem : stationaryMean α w ε k ∈ Set.Icc Xmin Xmax) :
    ∃ μStarMinus ∈ Set.Ioo Xmin (stationaryMean α w ε k),
      ∃ μStarPlus ∈ Set.Ioo (stationaryMean α w ε k) Xmax,
        expectedCumGainLossFormula V0 α w μStarMinus ε k = 0 ∧
          expectedCumGainLossFormula V0 α w μStarPlus ε k = 0 ∧
          ∀ μ ∈ Set.Icc Xmin Xmax,
            (μ < μStarMinus ∨ μStarPlus < μ) →
              0 < expectedCumGainLossFormula V0 α w μ ε k := by
  let g : ℝ → ℝ := fun μ ↦ expectedCumGainLossFormula V0 α w μ ε k
  let μ₀ : ℝ := stationaryMean α w ε k
  have hcont : Continuous g := continuous_iff_continuousAt.mpr fun m ↦
    (hasDerivAt_expectedCumGainLoss_mean V0 α w ε k m).continuousAt
  have h0_neg : g μ₀ < 0 :=
    expectedCumGainLossFormula_stationaryMean_neg hV0 hXmax hε hα hw hw_ne hk
  obtain ⟨μStarMinus, hminus_icc, hminus_zero⟩ :=
    intermediate_value_Icc' hstat_mem.1 hcont.continuousOn ⟨h0_neg.le, hmin_pos.le⟩
  have hminus_ioo : μStarMinus ∈ Set.Ioo Xmin μ₀ :=
    ⟨lt_of_le_of_ne hminus_icc.1 (fun h ↦ by
        have hg : g μStarMinus = 0 := hminus_zero
        rw [h] at hmin_pos
        linarith),
      lt_of_le_of_ne hminus_icc.2 (fun h ↦ by
        have hg : g μStarMinus = 0 := hminus_zero
        rw [← h] at h0_neg
        linarith)⟩
  obtain ⟨μStarPlus, hplus_icc, hplus_zero⟩ :=
    intermediate_value_Icc hstat_mem.2 hcont.continuousOn ⟨h0_neg.le, hmax_pos.le⟩
  have hplus_ioo : μStarPlus ∈ Set.Ioo μ₀ Xmax :=
    ⟨lt_of_le_of_ne hplus_icc.1 (fun h ↦ by
        have hg : g μStarPlus = 0 := hplus_zero
        rw [h] at h0_neg
        linarith),
      lt_of_le_of_ne hplus_icc.2 (fun h ↦ by
        have hg : g μStarPlus = 0 := hplus_zero
        rw [← h] at hmax_pos
        linarith)⟩
  have hsc := expectedCumGainLossFormula_strictConvexOn_mean
    hV0 hXmin hXmax ⟨hε.1.le, hε.2⟩ hα hw hw_ne hk
  have hminus_mem : μStarMinus ∈ Set.Icc Xmin Xmax :=
    ⟨hminus_icc.1, hminus_icc.2.trans hstat_mem.2⟩
  have hplus_mem : μStarPlus ∈ Set.Icc Xmin Xmax :=
    ⟨hstat_mem.1.trans hplus_icc.1, hplus_icc.2⟩
  refine ⟨μStarMinus, hminus_ioo, μStarPlus, hplus_ioo, hminus_zero, hplus_zero, ?_⟩
  exact fun μ hμ hout ↦ expectedCumGainLossFormula_pos_outside_roots hsc hminus_mem hplus_mem
    hminus_ioo.2 hplus_ioo.1 hminus_zero h0_neg hplus_zero hμ hout

end Convexity

section PositiveExpectation

/-- Upper asymptote zero-crossing threshold
$\mu_+ := \frac{1}{w}(e^{\frac{1}{k}\log(1/\alpha)} - 1) + \varepsilon$. -/
@[expose]
noncomputable def muPlus (α w ε : ℝ) (k : ℕ) : ℝ :=
  (1 / w) * (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) - 1) + ε

lemma muPlus_def (α w ε : ℝ) (k : ℕ) :
    muPlus α w ε k = (1 / w) * (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) - 1) + ε :=
  rfl

/-- Lower asymptote zero-crossing threshold
$\mu_- := \frac{1}{w}(1 - e^{\frac{1}{k}\log(1/(1-\alpha))}) - \varepsilon$. -/
@[expose]
noncomputable def muMinus (α w ε : ℝ) (k : ℕ) : ℝ :=
  (1 / w) * (1 - Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) - ε

lemma muMinus_def (α w ε : ℝ) (k : ℕ) :
    muMinus α w ε k = (1 / w) * (1 - Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) - ε :=
  rfl

/-- Elementary inequality $(1 + x)^k + (1 - x)^k > 2$ for all $x \neq 0$ and all integers $k > 1$.
-/
lemma one_add_pow_add_one_sub_pow_gt_two {x : ℝ} (hx : x ≠ 0) {k : ℕ} (hk : 1 < k) :
    2 < (1 + x) ^ k + (1 - x) ^ k := by
  have hpos : ∀ {y : ℝ}, 0 < y → ∀ n : ℕ, 2 ≤ n → 2 < (1 + y) ^ n + (1 - y) ^ n := by
    intro y hy n hn
    induction n, hn using Nat.le_induction with
    | base =>
      have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hy.ne'
      nlinarith
    | succ m hm ih =>
      have hdiff : (1 - y) ^ m < (1 + y) ^ m := by
        have hlt : 1 - y < 1 + y := by linarith
        by_cases h1y : 0 ≤ 1 - y
        · exact pow_lt_pow_left₀ hlt h1y (by omega)
        · push Not at h1y
          have habs : |1 - y| < 1 + y := by
            rw [abs_of_neg h1y]
            linarith
          have h1 : (1 - y) ^ m ≤ |1 - y| ^ m :=
            (le_abs_self ((1 - y) ^ m)).trans_eq (abs_pow (1 - y) m)
          have h2 : |1 - y| ^ m < (1 + y) ^ m := pow_lt_pow_left₀ habs (abs_nonneg _) (by omega)
          linarith
      have hstep : (1 + y) ^ (m + 1) + (1 - y) ^ (m + 1) =
          ((1 + y) ^ m + (1 - y) ^ m) + y * ((1 + y) ^ m - (1 - y) ^ m) := by
        rw [pow_succ, pow_succ]
        ring
      have hmul : 0 < y * ((1 + y) ^ m - (1 - y) ^ m) := mul_pos hy (by linarith)
      linarith
  rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
  · have h := hpos (neg_pos.mpr hx_neg) k hk
    simpa [sub_eq_add_neg, add_comm] using h
  · exact absurd rfl hx
  · exact hpos hx_pos k hk

/-- Sign separation $\mu_- < 0 < \mu_+$ whenever $\alpha \in (0, 1)$, $w > 0$, $\varepsilon > 0$,
and $k > 1$. -/
lemma muMinus_neg_and_muPlus_pos {α w ε : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : 0 < w)
    (hε : 0 < ε) {k : ℕ} (hk : 1 < k) :
    muMinus α w ε k < 0 ∧ 0 < muPlus α w ε k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · have h1 : 1 < 1 / (1 - α) := one_lt_one_div (by linarith [hα.2]) (by linarith [hα.1])
    have hlog : 0 < Real.log (1 / (1 - α)) := Real.log_pos h1
    have hexp : 1 < Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α))) :=
      Real.one_lt_exp_iff.mpr (mul_pos (one_div_pos.mpr hk_pos) hlog)
    have hterm : (1 / w) * (1 - Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) < 0 :=
      mul_neg_of_pos_of_neg (one_div_pos.mpr hw) (by linarith)
    simp only [muMinus]
    linarith
  · have h1 : 1 < 1 / α := one_lt_one_div hα.1 hα.2
    have hlog : 0 < Real.log (1 / α) := Real.log_pos h1
    have hexp : 1 < Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) :=
      Real.one_lt_exp_iff.mpr (mul_pos (one_div_pos.mpr hk_pos) hlog)
    have hterm : 0 < (1 / w) * (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) - 1) :=
      mul_pos (one_div_pos.mpr hw) (by linarith)
    simp only [muPlus]
    linarith

/-- **Positive Expectation Theorem, Part (i) ($\varepsilon = 0$)**: for zero transaction costs,
any balanced pair $(\alpha, w) \in \{1/2\} \times (\mathcal{W} \setminus \{0\})$ and any $k > 1$
yields $\overline{\mathcal{G}}_k(1/2, w, \mu, 0) > 0$ for all $\mu \neq 0$, and
$\overline{\mathcal{G}}_k(1/2, w, 0, 0) = 0$. -/
theorem positive_expectation_zero_cost {V0 w μ : ℝ} (hV0 : 0 < V0) (hw : w ≠ 0)
    {k : ℕ} (hk : 1 < k) :
    (μ ≠ 0 → 0 < expectedCumGainLossFormula V0 (1 / 2) w μ 0 k) ∧
      (μ = 0 → expectedCumGainLossFormula V0 (1 / 2) w μ 0 k = 0) := by
  refine ⟨fun hμ ↦ ?_, fun hμ ↦ ?_⟩
  · have hwm : w * μ ≠ 0 := mul_ne_zero hw hμ
    have hgt := one_add_pow_add_one_sub_pow_gt_two hwm hk
    have hrew : expectedCumGainLossFormula V0 (1 / 2) w μ 0 k =
        (V0 / 2) * ((1 + w * μ) ^ k + (1 - w * μ) ^ k - 2) := by
      rw [expectedCumGainLossFormula_def]
      ring
    rw [hrew]
    exact mul_pos (by linarith) (by linarith)
  · subst hμ
    rw [expectedCumGainLossFormula_def]
    ring

/-- **Positive Expectation Theorem, Part (ii) ($\varepsilon > 0$)**: for positive transaction costs
$\varepsilon \in (0, 1]$, any pair $(\alpha, w) \in (0, 1) \times (\mathcal{W} \setminus \{0\})$,
and any $k > 1$, the expected cumulative gain-loss $\overline{\mathcal{G}}_k(\alpha, w, \mu,
\varepsilon)$ is strictly positive whenever $\mu \in [X_{\min}, X_{\max}]$ satisfies $\mu > \mu_+$
or $\mu < \mu_-$. -/
theorem positive_expectation_pos_cost {V0 α w ε μ Xmin Xmax : ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw_mem : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    (hμ : μ ∈ Set.Icc Xmin Xmax) {k : ℕ} (hk : 1 < k)
    (hregime : muPlus α w ε k < μ ∨ μ < muMinus α w ε k) :
    0 < expectedCumGainLossFormula V0 α w μ ε k := by
  have hw_pos : 0 < w := lt_of_le_of_ne hw_mem.1 hw_ne.symm
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL_nonneg : 0 ≤ 1 + w * (μ - ε) :=
    (longReturnFactor_pos_of_ge hXmin hε.1.le hw_mem hμ.1).1.le.trans
      (longReturnFactor_pos_of_ge hXmin hε.1.le hw_mem hμ.1).2
  have hS_nonneg : 0 ≤ 1 - w * (μ + ε) :=
    (shortReturnFactor_nonneg_of_le hXmax hε.1.le hw_mem hμ.2).1.trans
      (shortReturnFactor_nonneg_of_le hXmax hε.1.le hw_mem hμ.2).2
  rw [expectedCumGainLossFormula_def]
  refine mul_pos hV0 ?_
  rcases hregime with hgt | hlt
  · simp only [muPlus] at hgt
    rw [one_div_mul_eq_div] at hgt
    have h1 : Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) < 1 + w * (μ - ε) := by
      have hdiv : (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) - 1) / w < μ - ε := by linarith
      have hmul : Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) - 1 < (μ - ε) * w :=
        (div_lt_iff₀ hw_pos).mp hdiv
      linarith
    have hpow : (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α))) ^ k < (1 + w * (μ - ε)) ^ k :=
      pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by omega)
    have hexp_k : (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α))) ^ k = 1 / α := by
      rw [← Real.exp_nat_mul]
      have harg : (k : ℝ) * ((1 / (k : ℝ)) * Real.log (1 / α)) = Real.log (1 / α) := by
        field_simp [hk_ne]
      rw [harg, Real.exp_log (one_div_pos.mpr hα.1)]
    rw [hexp_k] at hpow
    have hterm1 : 1 < α * (1 + w * (μ - ε)) ^ k := by
      have := mul_lt_mul_of_pos_left hpow hα.1
      rwa [mul_one_div_cancel hα.1.ne'] at this
    have hterm2 : 0 ≤ (1 - α) * (1 - w * (μ + ε)) ^ k :=
      mul_nonneg (by linarith [hα.2]) (pow_nonneg hS_nonneg k)
    linarith
  · simp only [muMinus] at hlt
    rw [one_div_mul_eq_div] at hlt
    have h1 : Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α))) < 1 - w * (μ + ε) := by
      have hdiv : (1 - Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) / w > μ + ε := by linarith
      have hmul : (μ + ε) * w < 1 - Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α))) :=
        (lt_div_iff₀ hw_pos).mp hdiv
      linarith
    have hpow : (Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) ^ k < (1 - w * (μ + ε)) ^ k :=
      pow_lt_pow_left₀ h1 (Real.exp_pos _).le (by omega)
    have hexp_k : (Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) ^ k = 1 / (1 - α) := by
      rw [← Real.exp_nat_mul]
      have harg : (k : ℝ) * ((1 / (k : ℝ)) * Real.log (1 / (1 - α))) = Real.log (1 / (1 - α)) := by
        field_simp [hk_ne]
      rw [harg, Real.exp_log (one_div_pos.mpr (by linarith [hα.2]))]
    rw [hexp_k] at hpow
    have hterm2 : 1 < (1 - α) * (1 - w * (μ + ε)) ^ k := by
      have h1α : 0 < 1 - α := by linarith [hα.2]
      have := mul_lt_mul_of_pos_left hpow h1α
      rwa [mul_one_div_cancel h1α.ne'] at this
    have hterm1 : 0 ≤ α * (1 + w * (μ - ε)) ^ k :=
      mul_nonneg hα.1.le (pow_nonneg hL_nonneg k)
    linarith

/-- Process-level Positive Expectation Theorem, Part (i) ($\varepsilon = 0$). -/
theorem expectedCumGainLoss_pos_zero_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 w μ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hw : w ≠ 0)
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) {k : ℕ} (hk : 1 < k) :
    (μ ≠ 0 → 0 < expectedCumGainLoss P V0 (1 / 2) w 0 X k) ∧
      (μ = 0 → expectedCumGainLoss P V0 (1 / 2) w 0 X k = 0) := by
  rw [expected_cumGainLoss_eq hX hXm hXb hμ k]
  exact positive_expectation_zero_cost hV0 hw hk

/-- Process-level Positive Expectation Theorem, Part (ii) ($\varepsilon > 0$). -/
theorem expectedCumGainLoss_pos_pos_cost {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {V0 α w ε μ Xmin Xmax : ℝ} {X : ℕ → Ω → ℝ}
    (hV0 : 0 < V0) (hXmin : -1 < Xmin) (hXmax : 0 < Xmax)
    (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hw_mem : w ∈ admissibleWeightSet Xmax ε) (hw_ne : w ≠ 0)
    (hX : iIndepFun X P) (hXm : ∀ j, Measurable (X j))
    (hXb : ∀ j, ∀ᵐ ω ∂P, Xmin ≤ X j ω ∧ X j ω ≤ Xmax)
    (hμ : ∀ j, P[X j] = μ) {k : ℕ} (hk : 1 < k)
    (hregime : muPlus α w ε k < μ ∨ μ < muMinus α w ε k) :
    0 < expectedCumGainLoss P V0 α w ε X k := by
  have hμ_mem : μ ∈ Set.Icc Xmin Xmax := by
    rw [← hμ 0]
    exact integral_mem_Icc_of_ae_bounds
      ((memLp_two_of_ae_bounds (hXm 0).aemeasurable (hXb 0)).integrable one_le_two) (hXb 0)
  rw [expected_cumGainLoss_eq hX hXm hXb hμ k]
  exact positive_expectation_pos_cost hV0 hXmin hXmax hε hα hw_mem hw_ne hμ_mem hk hregime

end PositiveExpectation

section AsymptoticThresholds

/-- **Large-Horizon Limit of $\mu_+$** (Remark 3.7): as $k \to \infty$, $\mu_+ \to \varepsilon$. -/
theorem tendsto_muPlus_atTop {α w : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) (_hw : w ≠ 0) (ε : ℝ) :
    Tendsto (fun k : ℕ ↦ muPlus α w ε k) atTop (𝓝 ε) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / α)) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.mul_const (Real.log (1 / α)))
  have h2 : Tendsto (fun k : ℕ ↦ Real.exp ((1 / (k : ℝ)) * Real.log (1 / α))) atTop (𝓝 1) := by
    have h2' : Tendsto (fun k : ℕ ↦ Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)))
        atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h1
    rwa [Real.exp_zero] at h2'
  have h3 : Tendsto (fun k : ℕ ↦ (1 / w) * (Real.exp ((1 / (k : ℝ)) * Real.log (1 / α)) - 1) + ε)
      atTop (𝓝 ((1 / w) * (1 - 1) + ε)) :=
    ((h2.sub_const 1).const_mul (1 / w)).add_const ε
  simpa [muPlus] using h3

/-- **Large-Horizon Limit of $\mu_-$** (Remark 3.7): as $k \to \infty$, $\mu_- \to -\varepsilon$. -/
theorem tendsto_muMinus_atTop {α w : ℝ} (_hα : α ∈ Set.Ioo (0 : ℝ) 1) (_hw : w ≠ 0) (ε : ℝ) :
    Tendsto (fun k : ℕ ↦ muMinus α w ε k) atTop (𝓝 (-ε)) := by
  have h1 : Tendsto (fun k : ℕ ↦ (1 / (k : ℝ)) * Real.log (1 / (1 - α))) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat.mul_const (Real.log (1 / (1 - α))))
  have h2 :
      Tendsto (fun k : ℕ ↦ Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) atTop (𝓝 1) := by
    have h2' : Tendsto (fun k : ℕ ↦ Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α))))
        atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp h1
    rwa [Real.exp_zero] at h2'
  have h3 : Tendsto
      (fun k : ℕ ↦ (1 / w) * (1 - Real.exp ((1 / (k : ℝ)) * Real.log (1 / (1 - α)))) - ε)
      atTop (𝓝 ((1 / w) * (1 - 1) - ε)) :=
    ((tendsto_const_nhds.sub h2).const_mul (1 / w)).sub_const ε
  simpa [muMinus] using h3

/-- **Zero-Cost Asymptotic Reduction** (Remark 3.7): when $\varepsilon = 0$, both $\mu_+$ and
$\mu_-$ converge to $0$ as $k \to \infty$, so for every $\mu \neq 0$, the positive-cost regime
$\mu > \mu_+$ or $\mu < \mu_-$ holds for all sufficiently large $k$, recovering Theorem 3.6(i)
from Theorem 3.6(ii). -/
theorem tendsto_muPlus_muMinus_zero_cost {α w : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : w ≠ 0) :
    Tendsto (fun k : ℕ ↦ muPlus α w 0 k) atTop (𝓝 0) ∧
      Tendsto (fun k : ℕ ↦ muMinus α w 0 k) atTop (𝓝 0) :=
  ⟨tendsto_muPlus_atTop hα hw 0, by simpa using tendsto_muMinus_atTop hα hw 0⟩

/-- Eventual positive-cost regime $\mu > \mu_+$ or $\mu < \mu_-$ when $\varepsilon = 0$ and
$\mu \neq 0$ (Remark 3.7). -/
theorem eventually_pos_cost_regime_of_zero_cost {μ α w : ℝ} (hμ : μ ≠ 0)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hw : w ≠ 0) :
    ∀ᶠ k : ℕ in atTop, muPlus α w 0 k < μ ∨ μ < muMinus α w 0 k := by
  rcases lt_trichotomy μ 0 with hneg | rfl | hpos
  · exact ((tendsto_muPlus_muMinus_zero_cost hα hw).2.eventually (Ioi_mem_nhds hneg)).mono
      fun _ h ↦ Or.inr h
  · exact absurd rfl hμ
  · exact ((tendsto_muPlus_atTop hα hw 0).eventually (Iio_mem_nhds hpos)).mono
      fun _ h ↦ Or.inl h

end AsymptoticThresholds

end Papers.arxiv_2209_12383
