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

public import Papers.arxiv_2209_12383.ConvexityAndRPE
public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Concrete Return Processes, Formalization Notes Counterexamples, and Non-Vacuity Witnesses

This module constructs concrete i.i.d. Bernoulli return sequences on the infinite product
probability space `ℕ → Bool` (`MeasureTheory.Measure.infinitePi` with
`ProbabilityTheory.fairCoinMeasure` from `PaperLib.Statistics.TimeSeries.WhiteNoise`) to:

1. Witness joint satisfiability of all standing and local paper hypotheses across Sections II–III
   (`Papers.arxiv_2209_12383.intended_domain_joint_witness`).
2. Provide compiling Lean counterexamples under standard Lean axioms for the source discrepancies
   in Section III (`Papers.arxiv_2209_12383.erratum_variance_scaling_counterexample`,
   `Papers.arxiv_2209_12383.erratum_variance_cross_term_counterexample`,
   `Papers.arxiv_2209_12383.erratum_strict_convexity_counterexample`, and
   `Papers.arxiv_2209_12383.erratum_remark35_stationary_eq_counterexample`; see `README.md`
   under `## Formalization Notes`).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped Topology ENNReal

namespace Papers.arxiv_2209_12383

section ConcreteModelsAndCounterexamples

/-- Fair i.i.d. Bernoulli product probability measure on `ℕ → Bool`, built over the canonical
`ProbabilityTheory.fairCoinMeasure` on `Bool`. -/
@[expose]
noncomputable def fairBernoulliProductMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ ↦ ProbabilityTheory.fairCoinMeasure

lemma fairBernoulliProductMeasure_def :
    fairBernoulliProductMeasure =
      Measure.infinitePi fun _ ↦ ProbabilityTheory.fairCoinMeasure :=
  rfl

instance : IsProbabilityMeasure fairBernoulliProductMeasure := by
  rw [fairBernoulliProductMeasure_def]
  infer_instance

/-- Two-point i.i.d. return sequence $X(k, \omega) := \text{if } \omega(k) \text{ then } r_1
\text{ else } r_0$ on the fair Bernoulli product space `ℕ → Bool`. -/
@[expose]
def twoPointReturnProcess (r₀ r₁ : ℝ) (k : ℕ) (ω : ℕ → Bool) : ℝ :=
  if ω k then r₁ else r₀

lemma twoPointReturnProcess_def (r₀ r₁ : ℝ) (k : ℕ) (ω : ℕ → Bool) :
    twoPointReturnProcess r₀ r₁ k ω = if ω k then r₁ else r₀ :=
  rfl

private lemma measurable_twoPointReturnProcess (r₀ r₁ : ℝ) (k : ℕ) :
    Measurable (twoPointReturnProcess r₀ r₁ k) := by
  have h : twoPointReturnProcess r₀ r₁ k = fun ω ↦ if ω k then r₁ else r₀ :=
    funext (twoPointReturnProcess_def r₀ r₁ k)
  rw [h]
  exact (measurable_const.ite (measurableSet_singleton true) measurable_const).comp
    (measurable_pi_apply k)

private lemma iIndepFun_twoPointReturnProcess (r₀ r₁ : ℝ) :
    iIndepFun (twoPointReturnProcess r₀ r₁) fairBernoulliProductMeasure := by
  have h1 : iIndepFun (fun k (ω : ℕ → Bool) ↦ ω k) fairBernoulliProductMeasure :=
    iIndepFun_infinitePi (X := fun _ (b : Bool) ↦ b) (fun _ ↦ measurable_id)
  exact h1.comp (fun _ (b : Bool) ↦ if b then r₁ else r₀) fun _ ↦
    measurable_const.ite (measurableSet_singleton true) measurable_const

private lemma map_twoPointReturnProcess (r₀ r₁ : ℝ) (k : ℕ) :
    fairBernoulliProductMeasure.map (twoPointReturnProcess r₀ r₁ k) =
      ((1 / 2 : ℝ≥0∞) • Measure.dirac r₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac r₀) := by
  have heval : fairBernoulliProductMeasure.map (fun ω : ℕ → Bool ↦ ω k) =
      ProbabilityTheory.fairCoinMeasure := by
    simpa only [fairBernoulliProductMeasure_def] using
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ProbabilityTheory.fairCoinMeasure) k
  have hcoin : ProbabilityTheory.fairCoinMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by
    let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    have h1 : (unitInterval.toNNReal p : ℝ≥0∞) = 1 / 2 := by
      have hp : unitInterval.toNNReal p = 2⁻¹ := by
        ext; norm_num [p]
      rw [hp, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, one_div]
    have h2 : (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) = 1 / 2 := by
      have hp : unitInterval.toNNReal (unitInterval.symm p) = 2⁻¹ := by
        ext; simp [p]; norm_num
      rw [hp, ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat, one_div]
    rw [ProbabilityTheory.fairCoinMeasure_def, ProbabilityTheory.bernoulliMeasure_def]
    change (unitInterval.toNNReal p : ℝ≥0∞) • Measure.dirac true +
        (unitInterval.toNNReal (unitInterval.symm p) : ℝ≥0∞) • Measure.dirac false = _
    rw [h1, h2]
  have hcomp : twoPointReturnProcess r₀ r₁ k =
      (fun b : Bool ↦ if b then r₁ else r₀) ∘ fun ω : ℕ → Bool ↦ ω k := rfl
  have hm_bool : Measurable (fun b : Bool ↦ if b then r₁ else r₀) :=
    measurable_const.ite (measurableSet_singleton true) measurable_const
  rw [hcomp, ← Measure.map_map hm_bool (measurable_pi_apply k), heval, hcoin,
    Measure.map_add _ _ hm_bool, Measure.map_smul, Measure.map_smul,
    Measure.map_dirac' hm_bool, Measure.map_dirac' hm_bool]
  · simp
  all_goals exact hm_bool.aemeasurable

private lemma twoPointReturnProcess_ae_bounds {r₀ r₁ : ℝ} (hle : r₀ ≤ r₁) (k : ℕ) :
    ∀ᵐ ω ∂fairBernoulliProductMeasure,
      r₀ ≤ twoPointReturnProcess r₀ r₁ k ω ∧ twoPointReturnProcess r₀ r₁ k ω ≤ r₁ := by
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  rw [twoPointReturnProcess_def]
  cases ω k <;> simp [hle]

private lemma twoPointReturnProcess_support {r₀ r₁ : ℝ} (k : ℕ) :
    r₀ ∈ (fairBernoulliProductMeasure.map (twoPointReturnProcess r₀ r₁ k)).support ∧
      r₁ ∈ (fairBernoulliProductMeasure.map (twoPointReturnProcess r₀ r₁ k)).support := by
  rw [map_twoPointReturnProcess]
  refine ⟨?_, ?_⟩
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hr0V⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    simp [Measure.dirac_apply' _ hVopen.measurableSet, hr0V]
  · rw [Measure.mem_support_iff_forall]
    intro U hU
    obtain ⟨V, hVU, hVopen, hr1V⟩ := mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    simp [Measure.dirac_apply' _ hVopen.measurableSet, hr1V]

private lemma twoPointReturnProcess_mean_and_var (r₀ r₁ : ℝ) (k : ℕ) :
    fairBernoulliProductMeasure[twoPointReturnProcess r₀ r₁ k] = (r₁ + r₀) / 2 ∧
      Var[twoPointReturnProcess r₀ r₁ k; fairBernoulliProductMeasure] = ((r₁ - r₀) / 2) ^ 2 := by
  have hm := measurable_twoPointReturnProcess r₀ r₁ k
  have hmap := map_twoPointReturnProcess r₀ r₁ k
  have hmean : fairBernoulliProductMeasure[twoPointReturnProcess r₀ r₁ k] = (r₁ + r₀) / 2 := by
    have hid : fairBernoulliProductMeasure[fun ω ↦ id (twoPointReturnProcess r₀ r₁ k ω)] =
        (r₁ + r₀) / 2 := by
      rw [← integral_map hm.aemeasurable aestronglyMeasurable_id, hmap,
        integral_add_measure
          ((integrable_dirac (by simp)).smul_measure (by simp))
          ((integrable_dirac (by simp)).smul_measure (by simp)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num
      ring
    simpa using hid
  have h2 : MemLp (twoPointReturnProcess r₀ r₁ k) 2 fairBernoulliProductMeasure :=
    memLp_two_of_ae_bounds (Xmin := min r₀ r₁) (Xmax := max r₀ r₁) hm.aemeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [twoPointReturnProcess_def]
        cases ω k
        · exact ⟨min_le_left _ _, le_max_left _ _⟩
        · exact ⟨min_le_right _ _, le_max_right _ _⟩)
  have hsq : fairBernoulliProductMeasure[fun ω ↦ (twoPointReturnProcess r₀ r₁ k ω) ^ 2] =
      (r₁ ^ 2 + r₀ ^ 2) / 2 := by
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hm.aemeasurable (by fun_prop), hmap,
      integral_add_measure
        ((integrable_dirac (by simp)).smul_measure (by simp))
        ((integrable_dirac (by simp)).smul_measure (by simp)),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    norm_num
    ring
  refine ⟨hmean, ?_⟩
  rw [variance_eq_sub h2, hmean]
  change fairBernoulliProductMeasure[fun ω ↦ (twoPointReturnProcess r₀ r₁ k ω) ^ 2] -
    ((r₁ + r₀) / 2) ^ 2 = ((r₁ - r₀) / 2) ^ 2
  rw [hsq]
  ring

/-- **Compiling Counterexample 1 (Missing $V_0^2$ Variance Scaling Factor)**:
on the genuine fair i.i.d. Bernoulli return process $X(k) \in \{-1/2, 1/2\}$ with
$X_{\min} = -1/2 < 0 < 1/2 = X_{\max}$ in the topological support of $X(k)$, $\mu = 0$,
$\sigma = 1/2$, $V_0 = 2 > 0$, $\varepsilon = 0$, $\alpha = 1$, $w = 1 \in \mathcal{W}$, and
$k = 1$, the actual variance is `1` whereas the unscaled formula without $V_0^2$ evaluates to
`1 / 4 ≠ 1`. -/
theorem erratum_variance_scaling_counterexample :
    let P := fairBernoulliProductMeasure
    let X := twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2)
    (∀ k, ((-1 : ℝ) / 2) ∈ (P.map (X k)).support ∧ (1 / 2 : ℝ) ∈ (P.map (X k)).support) ∧
      (1 : ℝ) ∈ admissibleWeightSet (1 / 2) 0 ∧
      Var[cumGainLoss 2 1 1 0 X 1; P] = 1 ∧
      cumGainLossVarianceFormula 1 1 1 0 (1 / 4) 0 1 ≠ Var[cumGainLoss 2 1 1 0 X 1; P] := by
  dsimp only
  have hsupp : ∀ k, ((-1 : ℝ) / 2) ∈ (fairBernoulliProductMeasure.map
      (twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2) k)).support ∧
      (1 / 2 : ℝ) ∈ (fairBernoulliProductMeasure.map
      (twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2) k)).support :=
    fun k ↦ twoPointReturnProcess_support (r₀ := (-1 : ℝ) / 2) (r₁ := 1 / 2) k
  have hw : (1 : ℝ) ∈ admissibleWeightSet (1 / 2) 0 := by
    rw [mem_admissibleWeightSet_iff, wMax_def]
    norm_num
  have hvar := variance_cumGainLoss_eq (V0 := 2) (α := 1) (w := 1) (ε := 0) (μ := 0)
    (σ := 1 / 2) (Xmin := (-1 : ℝ) / 2) (Xmax := 1 / 2)
    (iIndepFun_twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2))
    (measurable_twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2))
    (twoPointReturnProcess_ae_bounds (r₀ := (-1 : ℝ) / 2) (r₁ := 1 / 2) (by norm_num))
    (fun j ↦ by
      have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 2) (1 / 2) j).1
      linarith)
    (fun j ↦ by
      have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 2) (1 / 2) j).2
      linarith) 1
  have hval : Var[cumGainLoss 2 1 1 0 (twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2)) 1;
      fairBernoulliProductMeasure] = 1 := by
    rw [hvar, cumGainLossVarianceFormula_def]
    norm_num
  refine ⟨hsupp, hw, hval, ?_⟩
  rw [hval, cumGainLossVarianceFormula_def]
  norm_num

/-- **Compiling Counterexample 2 (Variance Cross-Term Sign $+2w\varepsilon$)**:
on the same fair i.i.d. Bernoulli return process $X(k) \in \{-1/2, 1/2\}$ with $V_0 = 1$,
$\varepsilon = 1/2 \in [0, 1]$, $\alpha = 1/2 \in (0, 1)$, $w = 1/2 \in \mathcal{W}$, and $k = 1$,
the true variance is `0` whereas the expression with $+ 2 w \varepsilon$ in the cross term
evaluates to `1 / 2 ≠ 0`. -/
theorem erratum_variance_cross_term_counterexample :
    let P := fairBernoulliProductMeasure
    let X := twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2)
    (1 / 2 : ℝ) ∈ admissibleWeightSet (1 / 2) (1 / 2) ∧
      Var[cumGainLoss 1 (1 / 2) (1 / 2) (1 / 2) X 1; P] = 0 ∧
      ((1 / 2 : ℝ) ^ 2 * ((1 + (1 / 2) * (0 - 1 / 2)) ^ 2 + (1 / 2) ^ 2 * (1 / 4)) ^ 1 +
        (1 - 1 / 2) ^ 2 * ((1 - (1 / 2) * (0 + 1 / 2)) ^ 2 + (1 / 2) ^ 2 * (1 / 4)) ^ 1 +
        2 * (1 / 2) * (1 - 1 / 2) *
          (1 + 2 * (1 / 2) * (1 / 2) - (1 / 2) ^ 2 * ((0 ^ 2 + 1 / 4) - (1 / 2) ^ 2)) ^ 1 -
        2 * (1 / 2) * (1 + (1 / 2) * (0 - 1 / 2)) ^ 1 -
        2 * (1 - 1 / 2) * (1 - (1 / 2) * (0 + 1 / 2)) ^ 1 + 1 -
        ((1 / 2) * (1 + (1 / 2) * (0 - 1 / 2)) ^ 1 +
          (1 - 1 / 2) * (1 - (1 / 2) * (0 + 1 / 2)) ^ 1 - 1) ^ 2) ≠
        Var[cumGainLoss 1 (1 / 2) (1 / 2) (1 / 2) X 1; P] := by
  dsimp only
  have hw : (1 / 2 : ℝ) ∈ admissibleWeightSet (1 / 2) (1 / 2) := by
    rw [mem_admissibleWeightSet_iff, wMax_def]
    norm_num
  have hvar := variance_cumGainLoss_eq (V0 := 1) (α := 1 / 2) (w := 1 / 2) (ε := 1 / 2) (μ := 0)
    (σ := 1 / 2) (Xmin := (-1 : ℝ) / 2) (Xmax := 1 / 2)
    (iIndepFun_twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2))
    (measurable_twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2))
    (twoPointReturnProcess_ae_bounds (r₀ := (-1 : ℝ) / 2) (r₁ := 1 / 2) (by norm_num))
    (fun j ↦ by
      have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 2) (1 / 2) j).1
      linarith)
    (fun j ↦ by
      have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 2) (1 / 2) j).2
      linarith) 1
  have hval : Var[cumGainLoss 1 (1 / 2) (1 / 2) (1 / 2)
      (twoPointReturnProcess ((-1 : ℝ) / 2) (1 / 2)) 1; fairBernoulliProductMeasure] = 0 := by
    rw [hvar, cumGainLossVarianceFormula_def]
    norm_num
  refine ⟨hw, hval, ?_⟩
  rw [hval]
  norm_num

/-- **Compiling Counterexample 3 (Strict Convexity at $(\mu, \varepsilon) = (0, 0)$)**:
for the symmetric fair i.i.d. Bernoulli return process $X(k) \in \{-1/2, 1/2\}$ ($\mu = 0$),
$\varepsilon = 0$, $\alpha = 1/2 \in (0, 1)$, $V_0 = 1 > 0$, and $k = 2 > 1$, the expected gain-loss
function $w \mapsto \overline{\mathcal{G}}_2(1/2, w, 0, 0)$ vanishes identically on
$\mathcal{W} = [0, 1]$ and is therefore not strictly convex. -/
theorem erratum_strict_convexity_counterexample :
    ¬ StrictConvexOn ℝ (admissibleWeightSet (1 / 2) 0)
      (fun w ↦ expectedCumGainLossFormula 1 (1 / 2) w 0 0 2) := by
  intro hsc
  have hw0 : (0 : ℝ) ∈ admissibleWeightSet (1 / 2) 0 := by
    rw [mem_admissibleWeightSet_iff, wMax_def]
    norm_num
  have hw1 : (1 : ℝ) ∈ admissibleWeightSet (1 / 2) 0 := by
    rw [mem_admissibleWeightSet_iff, wMax_def]
    norm_num
  have hlt := hsc.2 hw0 hw1 (by norm_num)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [expectedCumGainLossFormula_def] at hlt
  norm_num at hlt

/-- **Compiling Counterexample 4 (Asymmetric Stationary Mean Equation in Remark 3.5(ii))**:
for $\alpha = 1/3 \in (0, 1)$, $w = 1/2 \in \mathcal{W}$, $\varepsilon = 1/10$, $X_{\min} = -1/2$,
$X_{\max} = 3/4$, $V_0 = 1$, and $k = 2$, the paper's Remark 3.5(ii) formula uses
$r := \exp(\frac{1}{k}\log(\frac{\alpha}{1-\alpha})) = 1/\sqrt{2}$ and solves
$\frac{1 + w(\mu - \varepsilon)}{1 - w(\mu + \varepsilon)} = r$, yielding an admissible mean
$\mu_{\mathrm{paper}} \in [-1/2, 3/4]$ at which the derivative with respect to $\mu$ does not
vanish and $\overline{\mathcal{G}}_2$ strictly exceeds its true global minimum at
`stationaryMean`. -/
theorem erratum_remark35_stationary_eq_counterexample :
    let r := Real.exp ((1 / (2 : ℝ)) * Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)))
    let μPaper := ((r - 1) * (1 - (1 / 2 : ℝ) * (1 / 10))) / ((1 / 2 : ℝ) * (r + 1))
    (1 / 2 : ℝ) ∈ admissibleWeightSet (3 / 4) (1 / 10) ∧
      μPaper ∈ Set.Icc ((-1 : ℝ) / 2) (3 / 4) ∧
      (1 + (1 / 2 : ℝ) * (μPaper - 1 / 10)) / (1 - (1 / 2 : ℝ) * (μPaper + 1 / 10)) = r ∧
      deriv (fun m ↦ expectedCumGainLossFormula 1 (1 / 3) (1 / 2) m (1 / 10) 2) μPaper ≠ 0 ∧
      deriv (fun m ↦ expectedCumGainLossFormula 1 (1 / 3) (1 / 2) m (1 / 10) 2)
        (stationaryMean (1 / 3) (1 / 2) (1 / 10) 2) = 0 ∧
      expectedCumGainLossFormula 1 (1 / 3) (1 / 2) (stationaryMean (1 / 3) (1 / 2) (1 / 10) 2)
          (1 / 10) 2 <
        expectedCumGainLossFormula 1 (1 / 3) (1 / 2) μPaper (1 / 10) 2 := by
  dsimp only
  set r : ℝ := Real.exp ((1 / (2 : ℝ)) * Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)))
  set μPaper : ℝ := ((r - 1) * (1 - (1 / 2 : ℝ) * (1 / 10))) / ((1 / 2 : ℝ) * (r + 1))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_sq : r ^ 2 = 1 / 2 := by
    have hlog_arg : (1 / 3 : ℝ) / (1 - 1 / 3) = 1 / 2 := by norm_num
    have hsq :
        r ^ 2 =
          Real.exp ((2 : ℝ) * ((1 / (2 : ℝ)) * Real.log ((1 / 3 : ℝ) / (1 - 1 / 3)))) := by
      simpa only [Nat.cast_ofNat] using (Real.exp_nat_mul _ 2).symm
    rw [hsq, hlog_arg]
    have harg : (2 : ℝ) * ((1 / (2 : ℝ)) * Real.log (1 / 2)) = Real.log (1 / 2) := by ring
    rw [harg, Real.exp_log (by norm_num)]
  have hr_lt_one : r < 1 := by
    by_contra h
    push Not at h
    nlinarith
  have hr_gt : (3 / 5 : ℝ) < r := by
    by_contra h
    push Not at h
    nlinarith
  have hw : (1 / 2 : ℝ) ∈ admissibleWeightSet (3 / 4) (1 / 10) := by
    rw [mem_admissibleWeightSet_iff, wMax_def]
    norm_num
  have hden_pos : 0 < (1 / 2 : ℝ) * (r + 1) := by linarith
  have hr1_ne : r + 1 ≠ 0 := by linarith
  have hμ_mem : μPaper ∈ Set.Icc ((-1 : ℝ) / 2) (3 / 4) := by
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hden_pos]
      nlinarith
    · rw [div_le_iff₀ hden_pos]
      nlinarith
  have hshort_ne : 1 - (1 / 2 : ℝ) * (μPaper + 1 / 10) ≠ 0 := by
    have heq :
        1 - (1 / 2 : ℝ) * (μPaper + 1 / 10) =
          2 * (1 - (1 / 2 : ℝ) * (1 / 10)) / (r + 1) := by
      dsimp only [μPaper]
      field_simp [hr1_ne]
      ring
    rw [heq]
    exact div_ne_zero (by norm_num) hr1_ne
  have hratio :
      (1 + (1 / 2 : ℝ) * (μPaper - 1 / 10)) / (1 - (1 / 2 : ℝ) * (μPaper + 1 / 10)) = r := by
    have hL :
        1 + (1 / 2 : ℝ) * (μPaper - 1 / 10) =
          2 * r * (1 - (1 / 2 : ℝ) * (1 / 10)) / (r + 1) := by
      dsimp only [μPaper]
      field_simp [hr1_ne]
      ring
    have hS :
        1 - (1 / 2 : ℝ) * (μPaper + 1 / 10) =
          2 * (1 - (1 / 2 : ℝ) * (1 / 10)) / (r + 1) := by
      dsimp only [μPaper]
      field_simp [hr1_ne]
      ring
    rw [hL, hS]
    field_simp [hr1_ne]
  have hderiv_ne :
      deriv (fun m ↦ expectedCumGainLossFormula 1 (1 / 3) (1 / 2) m (1 / 10) 2) μPaper ≠ 0 := by
    intro hzero
    rw [deriv_expectedCumGainLoss_mean_eq_zero_iff (by norm_num) (by norm_num) (by norm_num)]
      at hzero
    have h21 : (2 - 1 : ℕ) = 1 := rfl
    rw [h21, pow_one, pow_one] at hzero
    have hr2 : r = 2 := by
      rw [← hratio, div_eq_iff hshort_ne]
      linarith
    linarith
  have hderiv_stat :
      deriv (fun m ↦ expectedCumGainLossFormula 1 (1 / 3) (1 / 2) m (1 / 10) 2)
        (stationaryMean (1 / 3) (1 / 2) (1 / 10) 2) = 0 :=
    deriv_expectedCumGainLoss_mean_stationaryMean
      (V0 := 1) (by norm_num) (by norm_num) (by norm_num)
  have hμ_ne_stat : μPaper ≠ stationaryMean (1 / 3) (1 / 2) (1 / 10) 2 := by
    intro heq
    rw [heq] at hderiv_ne
    exact hderiv_ne hderiv_stat
  have hlt :
      expectedCumGainLossFormula 1 (1 / 3) (1 / 2) (stationaryMean (1 / 3) (1 / 2) (1 / 10) 2)
          (1 / 10) 2 <
        expectedCumGainLossFormula 1 (1 / 3) (1 / 2) μPaper (1 / 10) 2 :=
    expectedCumGainLossFormula_strict_min_at_stationaryMean (V0 := 1) (Xmin := (-1 : ℝ) / 2)
      (Xmax := 3 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hw (by norm_num) hμ_mem hμ_ne_stat (by norm_num)
  exact ⟨hw, hμ_mem, hratio, hderiv_ne, hderiv_stat, hlt⟩

/-- **Intended-Domain Joint Non-Vacuity Witness**:
the asymmetric i.i.d. return process $X(k) \in \{-1/4, 3/4\}$ with equal probabilities on
`ℕ → Bool` ($X_{\min} = -1/4, X_{\max} = 3/4$, both endpoints in topological support,
$\mu = 1/4 > 0$, $\sigma = 1/2 > 0$) paired with $V_0 = 10$, $\varepsilon = 1/100$,
$\alpha = 1/2$, $w = 1/2 \in \mathcal{W} \setminus \{0\}$, and $k = 10$ simultaneously satisfies
every hypothesis of Survivability, Moment Formulas, Strict Convexity, endpoint zero-crossing
positivity, Positive Expectation ($\mu > \mu_+$), and Cash-Financing. -/
theorem intended_domain_joint_witness :
    let P := fairBernoulliProductMeasure
    let X := twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4)
    (∀ k, ((-1 : ℝ) / 4) ∈ (P.map (X k)).support ∧ (3 / 4 : ℝ) ∈ (P.map (X k)).support) ∧
      (1 / 2 : ℝ) ∈ admissibleWeightSet (3 / 4) (1 / 100) ∧
      muPlus (1 / 2) (1 / 2) (1 / 100) 10 < (1 / 4 : ℝ) ∧
      0 < expectedCumGainLoss P 10 (1 / 2) (1 / 2) (1 / 100) X 10 ∧
      (∀ᵐ ω ∂P, ∀ j, 0 < accountValue 10 (1 / 2) (1 / 2) (1 / 100) X j ω) ∧
      (∀ᵐ ω ∂P, ∀ j, |doubleLinearPolicy 10 (1 / 2) (1 / 2) (1 / 100) X j ω| ≤
        accountValue 10 (1 / 2) (1 / 2) (1 / 100) X j ω) ∧
      Var[cumGainLoss 10 (1 / 2) (1 / 2) (1 / 100) X 10; P] =
        cumGainLossVarianceFormula 10 (1 / 2) (1 / 2) (1 / 4) ((1 / 2) ^ 2) (1 / 100) 10 ∧
      (0 < expectedCumGainLossFormula 10 (1 / 2) (1 / 2) ((-1 : ℝ) / 4) (1 / 100) 10 ∧
        0 < expectedCumGainLossFormula 10 (1 / 2) (1 / 2) (3 / 4) (1 / 100) 10) := by
  dsimp only
  have hsupp : ∀ k, ((-1 : ℝ) / 4) ∈ (fairBernoulliProductMeasure.map
      (twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4) k)).support ∧
      (3 / 4 : ℝ) ∈ (fairBernoulliProductMeasure.map
      (twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4) k)).support :=
    fun k ↦ twoPointReturnProcess_support (r₀ := (-1 : ℝ) / 4) (r₁ := 3 / 4) k
  have hw : (1 / 2 : ℝ) ∈ admissibleWeightSet (3 / 4) (1 / 100) := by
    rw [mem_admissibleWeightSet_iff, wMax_def]
    norm_num
  have hmu_gt : muPlus (1 / 2) (1 / 2) (1 / 100) 10 < (1 / 4 : ℝ) := by
    simp only [muPlus_def]
    have hlog_lt : Real.log (1 / (1 / 2 : ℝ)) < 1 := by
      have : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
      rw [this]
      have h2 := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)
      linarith
    have hexp_lt : Real.exp ((1 / (10 : ℝ)) * Real.log (1 / (1 / 2 : ℝ))) < 112 / 100 := by
      have harg : (1 / (10 : ℝ)) * Real.log (1 / (1 / 2 : ℝ)) ≤ 1 / 10 := by nlinarith
      have h1 := Real.exp_le_exp.mpr harg
      have hb := Real.exp_bound (x := 1 / 10) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        Nat.cast_one, Nat.cast_ofNat] at hb
      rw [abs_le] at hb
      linarith
    linarith
  have hexp_eq := expected_cumGainLoss_eq (V0 := 10) (α := 1 / 2) (w := 1 / 2) (ε := 1 / 100)
    (μ := 1 / 4) (Xmin := (-1 : ℝ) / 4) (Xmax := 3 / 4)
    (iIndepFun_twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4))
    (measurable_twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4))
    (twoPointReturnProcess_ae_bounds (r₀ := (-1 : ℝ) / 4) (r₁ := 3 / 4) (by norm_num))
    (fun j ↦ by
      have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 4) (3 / 4) j).1
      linarith) 10
  have hpos := positive_expectation_pos_cost (V0 := 10) (α := 1 / 2) (w := 1 / 2) (ε := 1 / 100)
    (μ := 1 / 4) (Xmin := (-1 : ℝ) / 4) (Xmax := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hw (by norm_num) (by norm_num) (by norm_num) (Or.inl hmu_gt)
  have hsurv :
      ∀ᵐ ω ∂fairBernoulliProductMeasure,
        ∀ j, 0 < accountValue 10 (1 / 2) (1 / 2) (1 / 100)
          (twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4)) j ω :=
    survivability (V0 := 10) (α := 1 / 2) (w := 1 / 2) (ε := 1 / 100)
      (Xmin := (-1 : ℝ) / 4) (Xmax := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
      (twoPointReturnProcess_ae_bounds (r₀ := (-1 : ℝ) / 4) (r₁ := 3 / 4) (by norm_num))
  have hcash :
      ∀ᵐ ω ∂fairBernoulliProductMeasure,
        ∀ j, |doubleLinearPolicy 10 (1 / 2) (1 / 2) (1 / 100)
            (twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4)) j ω| ≤
          accountValue 10 (1 / 2) (1 / 2) (1 / 100)
            (twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4)) j ω :=
    cash_financing (V0 := 10) (α := 1 / 2) (w := 1 / 2) (ε := 1 / 100)
      (Xmin := (-1 : ℝ) / 4) (Xmax := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
      (twoPointReturnProcess_ae_bounds (r₀ := (-1 : ℝ) / 4) (r₁ := 3 / 4) (by norm_num))
  have hvar :
      Var[cumGainLoss 10 (1 / 2) (1 / 2) (1 / 100)
          (twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4)) 10; fairBernoulliProductMeasure] =
        cumGainLossVarianceFormula 10 (1 / 2) (1 / 2) (1 / 4) ((1 / 2) ^ 2) (1 / 100) 10 :=
    variance_cumGainLoss_eq (V0 := 10) (α := 1 / 2) (w := 1 / 2) (ε := 1 / 100) (μ := 1 / 4)
      (σ := 1 / 2) (Xmin := (-1 : ℝ) / 4) (Xmax := 3 / 4)
      (iIndepFun_twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4))
      (measurable_twoPointReturnProcess ((-1 : ℝ) / 4) (3 / 4))
      (twoPointReturnProcess_ae_bounds (r₀ := (-1 : ℝ) / 4) (r₁ := 3 / 4) (by norm_num))
      (fun j ↦ by
        have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 4) (3 / 4) j).1
        linarith)
      (fun j ↦ by
        have h := (twoPointReturnProcess_mean_and_var ((-1 : ℝ) / 4) (3 / 4) j).2
        linarith) 10
  have hend_min :
      0 < expectedCumGainLossFormula 10 (1 / 2) (1 / 2) ((-1 : ℝ) / 4) (1 / 100) 10 := by
    rw [expectedCumGainLossFormula_def]
    norm_num
  have hend_max :
      0 < expectedCumGainLossFormula 10 (1 / 2) (1 / 2) (3 / 4) (1 / 100) 10 := by
    rw [expectedCumGainLossFormula_def]
    norm_num
  refine ⟨hsupp, hw, hmu_gt, ?_, hsurv, hcash, hvar, hend_min, hend_max⟩
  rwa [hexp_eq]

end ConcreteModelsAndCounterexamples

end Papers.arxiv_2209_12383
