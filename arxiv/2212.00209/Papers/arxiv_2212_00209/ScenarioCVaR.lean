module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ogun Yurdakul, Farhad Billimoria,
   "Risk-Averse Self-Scheduling of Storage in Decentralized Markets", arXiv:2212.00209,
   https://arxiv.org/abs/2212.00209. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.StochasticProgramming.Basic
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Finance.FundamentalTheorem

import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Scenario Charging-Cost Value-at-Risk, Conditional Value-at-Risk, and Rockafellar–Uryasev LP

This module formalizes the finite-scenario charging-cost risk model, its Rockafellar–Uryasev linear
programming representation, coherence and continuity of scenario Conditional Value-at-Risk
($\mathrm{CVaR}$), non-subadditivity of scenario Value-at-Risk ($\mathrm{VaR}$), and
confidence-level comparative statics and endpoint asymptotics under standard Lean axioms:

1. **Scenario charging cost, empirical scenario law, $\mathrm{VaR}$, and $\mathrm{CVaR}$**:
   `scenarioChargingCost`, the finite Dirac mixture `scenarioLaw` on `ℝ`, `scenarioVaR`, and
   `scenarioCVaR`, together with exact pushforward bridges to
   `ProbabilityTheory.finiteWeightMeasure`, `ProbabilityTheory.rvValueAtRisk`, and
   `ProbabilityTheory.rvExpectedShortfall`.
2. **Rockafellar–Uryasev charging-cost linear program**: the auxiliary epigraph objective
   `cvarLPObj`, feasibility predicate `IsCVaRLPFeasible`, pointwise-minimal excess-loss vector
   `tightCVaRAux`, exact bridge to `ProbabilityTheory.rockafellarUryasevObj`, lower bound over all
   LP-feasible pairs `(zeta, z)`, and exact attainment at `zeta = scenarioVaR` and
   `z = tightCVaRAux`.
3. **Pflug coherence, Lipschitz continuity, and $\mathrm{VaR}$ non-coherence**: bundled coherence
   `isCoherentRiskMeasure_scenarioCVaR` relative to unit cash loss `1 : Ω → ℝ`, convexity and
   continuity on charging schedules, and an explicit three-scenario two-period charging-cost
   counterexample `exists_chargingCost_scenarioVaR_not_subadditive` refuting subadditivity and
   coherence of `scenarioVaR`.
4. **Confidence-level comparative statics and endpoint asymptotics**: quantile and expectation
   lower bounds, monotonicity on `[0, 1)`, the risk-neutral limit $\alpha \to 0^+$ converging to
   expected loss, and finite-scenario tail saturation and the worst-case limit $\alpha \to 1^-$
   converging to maximum scenario loss under strictly positive scenario weights.

## Main declarations

* `Papers.arxiv_2212_00209.scenarioChargingCost`,
  `Papers.arxiv_2212_00209.scenarioLaw`,
  `Papers.arxiv_2212_00209.scenarioVaR`,
  `Papers.arxiv_2212_00209.scenarioCVaR`: scenario charging cost, scenario loss distribution,
  and finite-scenario $\mathrm{VaR}$ and $\mathrm{CVaR}$.
* `Papers.arxiv_2212_00209.cvarLPObj`,
  `Papers.arxiv_2212_00209.IsCVaRLPFeasible`,
  `Papers.arxiv_2212_00209.tightCVaRAux`: Rockafellar–Uryasev charging-cost LP objective,
  feasibility constraints, and optimal auxiliary excess-loss variables.
* `Papers.arxiv_2212_00209.scenarioCVaR_le_cvarLPObj`,
  `Papers.arxiv_2212_00209.cvarLPObj_scenarioVaR_tightCVaRAux`,
  `Papers.arxiv_2212_00209.isLeast_cvarLPObj`,
  `Papers.arxiv_2212_00209.isLeast_scenarioCVaR_range`: Rockafellar–Uryasev LP attainment.
* `Papers.arxiv_2212_00209.isCoherentRiskMeasure_scenarioCVaR`,
  `Papers.arxiv_2212_00209.continuous_scenarioCVaR`,
  `Papers.arxiv_2212_00209.convexOn_scenarioCVaR_chargingCost`,
  `Papers.arxiv_2212_00209.continuous_scenarioCVaR_chargingCost`,
  `Papers.arxiv_2212_00209.exists_chargingCost_scenarioVaR_not_subadditive`,
  `Papers.arxiv_2212_00209.not_isCoherentRiskMeasure_scenarioVaR_fin3`: coherence and continuity
  of $\mathrm{CVaR}$ versus non-subadditivity of $\mathrm{VaR}$.
* `Papers.arxiv_2212_00209.monotoneOn_scenarioCVaR`,
  `Papers.arxiv_2212_00209.tendsto_scenarioCVaR_nhdsWithin_zero`,
  `Papers.arxiv_2212_00209.scenarioCVaR_eq_sup_of_one_sub_le`,
  `Papers.arxiv_2212_00209.tendsto_scenarioCVaR_nhdsWithin_one`: comparative statics in $\alpha$
  and $\alpha \to 0^+$ / $\alpha \to 1^-$ endpoint limits.

## Source correspondence

Corresponds to `ms.tex`:
* `\label{sec3}` (`ms.tex` lines 74–84): scenario $\mathrm{VaR}$ ($\zeta_\alpha$), scenario
  $\mathrm{CVaR}$ ($\phi_\alpha$), Pflug coherence, and $\mathrm{VaR}$ non-coherence.
* `\label{cvaro}` and `\label{cvarc1}` (`ms.tex` lines 78–84): Rockafellar–Uryasev charging-cost LP
  objective $\mathcal{R}_\alpha(\boldsymbol{x})$ and auxiliary constraints.
* `\label{sec4b}` (`ms.tex` lines 158–160): sensitivity to the confidence level $\alpha$,
  risk-neutral limit $\alpha \to 0^+$, and worst-case charging-cost limit $\alpha \to 1^-$.

## Formalization Notes

None.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2212_00209

/-! ### 1. Scenario charging cost, scenario law, VaR, and CVaR -/

section ScenarioLawAndRisk

/-- Scenario charging cost $\sum_{k=1}^K \lambda_k^\omega p_k^c$ incurred in scenario `ω` under
scenario energy prices `lam` and charging schedule `pC`. -/
def scenarioChargingCost {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) (ω : Ω) :
    ℝ :=
  ∑ k : Fin K, lam ω k * pC k

/-- Function-level definitional equality for `scenarioChargingCost`. -/
lemma scenarioChargingCost_def {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) :
    scenarioChargingCost lam pC = fun ω ↦ ∑ k : Fin K, lam ω k * pC k := by
  rfl

/-- Pointwise evaluation of `scenarioChargingCost`. -/
@[simp, grind =]
lemma scenarioChargingCost_apply {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ)
    (ω : Ω) :
    scenarioChargingCost lam pC ω = ∑ k : Fin K, lam ω k * pC k := by
  rfl

/-- Under zero charging power in all periods, the scenario charging cost vanishes identically. -/
@[simp]
theorem scenarioChargingCost_zero {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) :
    scenarioChargingCost lam 0 = 0 := by
  ext ω
  simp

/-- Additivity of `scenarioChargingCost` in the charging schedule `pC`. -/
theorem scenarioChargingCost_add {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ)
    (pC₁ pC₂ : Fin K → ℝ) :
    scenarioChargingCost lam (pC₁ + pC₂) =
      scenarioChargingCost lam pC₁ + scenarioChargingCost lam pC₂ := by
  ext ω
  simp only [scenarioChargingCost_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `scenarioChargingCost` in the charging schedule `pC`. -/
theorem scenarioChargingCost_smul {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (c : ℝ)
    (pC : Fin K → ℝ) :
    scenarioChargingCost lam (c • pC) = c • scenarioChargingCost lam pC := by
  ext ω
  simp only [scenarioChargingCost_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Linear map bundling `pC ↦ scenarioChargingCost lam pC`. -/
def scenarioChargingCostLinearMap {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) :
    (Fin K → ℝ) →ₗ[ℝ] (Ω → ℝ) where
  toFun := scenarioChargingCost lam
  map_add' := scenarioChargingCost_add lam
  map_smul' := scenarioChargingCost_smul lam

/-- Definitional equality for `scenarioChargingCostLinearMap`. -/
lemma scenarioChargingCostLinearMap_def {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) :
    ⇑(scenarioChargingCostLinearMap lam) = scenarioChargingCost lam := by
  rfl

/-- Pointwise evaluation of `scenarioChargingCostLinearMap`. -/
@[simp, grind =]
lemma scenarioChargingCostLinearMap_apply {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ)
    (pC : Fin K → ℝ) :
    scenarioChargingCostLinearMap lam pC = scenarioChargingCost lam pC := by
  rfl

/-- Continuity of `pC ↦ scenarioChargingCost lam pC` with respect to the product topologies. -/
theorem continuous_scenarioChargingCost {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) :
    Continuous (fun pC : Fin K → ℝ ↦ scenarioChargingCost lam pC) := by
  rw [continuous_pi_iff]
  intro ω
  simp only [scenarioChargingCost_apply]
  fun_prop

/-- Nonnegativity of `scenarioChargingCost` under nonnegative prices and nonnegative charging. -/
theorem scenarioChargingCost_nonneg {K : ℕ} {Ω : Type*} {lam : Ω → Fin K → ℝ} {pC : Fin K → ℝ}
    (hlam : 0 ≤ lam) (hpC : 0 ≤ pC) :
    0 ≤ scenarioChargingCost lam pC := by
  intro ω
  rw [Pi.zero_apply, scenarioChargingCost_apply]
  exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hlam ω k) (hpC k)

/-- Empirical scenario distribution $\sum_{\omega \in \Omega} \pi^\omega \delta_{L(\omega)}$ on `ℝ`
induced by scenario weights `pi` and scenario loss profile `L`. -/
noncomputable def scenarioLaw {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (L : Ω → ℝ) :
    MeasureTheory.Measure ℝ :=
  ∑ ω : Ω, ENNReal.ofReal (pi ω) • MeasureTheory.Measure.dirac (L ω)

/-- Definitional expansion of `scenarioLaw`. -/
lemma scenarioLaw_def {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (L : Ω → ℝ) :
    scenarioLaw pi L = ∑ ω : Ω, ENNReal.ofReal (pi ω) • MeasureTheory.Measure.dirac (L ω) := by
  rfl

private lemma sum_dirac_apply {Ω α : Type*} [MeasurableSpace α] (t : Finset Ω) (g : Ω → ℝ≥0∞)
    (f : Ω → α) {s : Set α} (hs : MeasurableSet s) :
    (∑ ω ∈ t, g ω • MeasureTheory.Measure.dirac (f ω)) s =
      ∑ ω ∈ t, g ω * s.indicator 1 (f ω) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.sum_insert hau, Finset.sum_insert hau, add_apply, ih, smul_apply,
      MeasureTheory.Measure.dirac_apply' _ hs, smul_eq_mul]

private lemma integrable_sum_dirac {Ω : Type*} (t : Finset Ω) (pi : Ω → ℝ) (L : Ω → ℝ)
    (f : ℝ → ℝ) :
    MeasureTheory.Integrable f
      (∑ ω ∈ t, ENNReal.ofReal (pi ω) • MeasureTheory.Measure.dirac (L ω)) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.sum_insert hau]
    exact ((MeasureTheory.integrable_dirac (by simp)).smul_measure
      ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_sum_dirac {Ω : Type*} (t : Finset Ω) {pi : Ω → ℝ}
    (hpi : ∀ ω ∈ t, 0 ≤ pi ω) (L : Ω → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ ω ∈ t, ENNReal.ofReal (pi ω) • MeasureTheory.Measure.dirac (L ω)) =
      ∑ ω ∈ t, pi ω * f (L ω) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u hau ih =>
    rw [Finset.sum_insert hau, Finset.sum_insert hau,
      MeasureTheory.integral_add_measure
        ((MeasureTheory.integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        (integrable_sum_dirac u pi L f),
      MeasureTheory.integral_smul_measure, MeasureTheory.integral_dirac,
      ENNReal.toReal_ofReal (hpi a (Finset.mem_insert_self a u)), smul_eq_mul,
      ih (fun ω hω ↦ hpi ω (Finset.mem_insert_of_mem hω))]

/-- Measurable-set evaluation of `scenarioLaw`. -/
lemma scenarioLaw_apply {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (L : Ω → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    scenarioLaw pi L s = ∑ ω : Ω, ENNReal.ofReal (pi ω) * s.indicator 1 (L ω) := by
  rw [scenarioLaw_def]
  exact sum_dirac_apply Finset.univ (fun ω ↦ ENNReal.ofReal (pi ω)) L hs

/-- Every `scenarioLaw pi L` on a finite scenario space is a finite Borel measure on `ℝ`. -/
instance isFiniteMeasure_scenarioLaw {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (L : Ω → ℝ) :
    MeasureTheory.IsFiniteMeasure (scenarioLaw pi L) := by
  constructor
  rw [scenarioLaw_apply pi L MeasurableSet.univ]
  exact ENNReal.sum_lt_top.mpr fun ω _ ↦ by
    simp only [Set.indicator_univ, Pi.one_apply, mul_one, ENNReal.ofReal_lt_top]

/-- When `pi` forms probability weights (`Optimization.IsProbWeights pi`), `scenarioLaw pi L` is a
probability measure on `ℝ`. -/
theorem isProbabilityMeasure_scenarioLaw {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (L : Ω → ℝ) :
    MeasureTheory.IsProbabilityMeasure (scenarioLaw pi L) := by
  constructor
  rw [scenarioLaw_apply pi L MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ hpi.nonneg ω), hpi.sum_eq_one, ENNReal.ofReal_one]

/-- Every real-valued function `f : ℝ → ℝ` is integrable against `scenarioLaw pi L`. -/
theorem integrable_scenarioLaw {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (L : Ω → ℝ) (f : ℝ → ℝ) :
    MeasureTheory.Integrable f (scenarioLaw pi L) := by
  rw [scenarioLaw_def]
  exact integrable_sum_dirac Finset.univ pi L f

/-- The identity map `id : ℝ → ℝ` is integrable against `scenarioLaw pi L`. -/
theorem integrable_id_scenarioLaw {Ω : Type*} [Fintype Ω] (pi : Ω → ℝ) (L : Ω → ℝ) :
    MeasureTheory.Integrable id (scenarioLaw pi L) :=
  integrable_scenarioLaw pi L id

/-- Integration of `f : ℝ → ℝ` against `scenarioLaw pi L` under nonnegative weights `pi` evaluates
to the finite weighted sum `∑ ω, pi ω * f (L ω)`. -/
theorem integral_scenarioLaw {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ} (hpi : ∀ ω : Ω, 0 ≤ pi ω)
    (L : Ω → ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(scenarioLaw pi L) = ∑ ω : Ω, pi ω * f (L ω) := by
  rw [scenarioLaw_def]
  exact integral_sum_dirac Finset.univ (fun ω _ ↦ hpi ω) L f

/-- Pushforward of `ProbabilityTheory.finiteWeightMeasure pi` along a measurable scenario loss
variable `L` coincides with `scenarioLaw pi L`. -/
theorem map_finiteWeightMeasure_eq_scenarioLaw {Ω : Type*} [MeasurableSpace Ω] [Fintype Ω]
    (pi : Ω → ℝ) {L : Ω → ℝ} (hL : Measurable L) :
    (ProbabilityTheory.finiteWeightMeasure pi).map L = scenarioLaw pi L := by
  refine MeasureTheory.Measure.ext fun s hs ↦ ?_
  rw [MeasureTheory.Measure.map_apply hL hs, ProbabilityTheory.finiteWeightMeasure_def,
    sum_dirac_apply Finset.univ (fun ω ↦ ENNReal.ofReal (pi ω)) (fun ω ↦ ω) (hL hs),
    scenarioLaw_apply pi L hs]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hω : L ω ∈ s <;> simp [hω]

/-- Scenario Value-at-Risk $\zeta_\alpha(L)$ at confidence level `α` under scenario weights `pi`. -/
noncomputable def scenarioVaR {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (L : Ω → ℝ) : ℝ :=
  ProbabilityTheory.valueAtRisk (scenarioLaw pi L) α

/-- Function-level definitional equality for `scenarioVaR`. -/
lemma scenarioVaR_def {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) :
    scenarioVaR α pi = fun L ↦ ProbabilityTheory.valueAtRisk (scenarioLaw pi L) α := by
  rfl

/-- Pointwise evaluation of `scenarioVaR`. -/
@[simp, grind =]
lemma scenarioVaR_apply {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (L : Ω → ℝ) :
    scenarioVaR α pi L = ProbabilityTheory.valueAtRisk (scenarioLaw pi L) α := by
  rfl

/-- On a discrete measurable scenario space, `scenarioVaR` agrees with
`ProbabilityTheory.rvValueAtRisk` under `ProbabilityTheory.finiteWeightMeasure pi`. -/
theorem scenarioVaR_eq_rvValueAtRisk {Ω : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (L : Ω → ℝ) :
    scenarioVaR α pi L =
      ProbabilityTheory.rvValueAtRisk (ProbabilityTheory.finiteWeightMeasure pi) α L := by
  rw [scenarioVaR_apply, ProbabilityTheory.rvValueAtRisk_apply,
    map_finiteWeightMeasure_eq_scenarioLaw pi Measurable.of_discrete]

/-- Scenario Conditional Value-at-Risk (Expected Shortfall) $\phi_\alpha(L)$ at confidence level `α`
under scenario weights `pi`. -/
noncomputable def scenarioCVaR {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (L : Ω → ℝ) : ℝ :=
  ProbabilityTheory.expectedShortfall (scenarioLaw pi L) α

/-- Function-level definitional equality for `scenarioCVaR`. -/
lemma scenarioCVaR_def {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) :
    scenarioCVaR α pi = fun L ↦ ProbabilityTheory.expectedShortfall (scenarioLaw pi L) α := by
  rfl

/-- Pointwise evaluation of `scenarioCVaR`. -/
@[simp, grind =]
lemma scenarioCVaR_apply {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (L : Ω → ℝ) :
    scenarioCVaR α pi L = ProbabilityTheory.expectedShortfall (scenarioLaw pi L) α := by
  rfl

/-- On a discrete measurable scenario space, `scenarioCVaR` agrees with
`ProbabilityTheory.rvExpectedShortfall` under `ProbabilityTheory.finiteWeightMeasure pi`. -/
theorem scenarioCVaR_eq_rvExpectedShortfall {Ω : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (L : Ω → ℝ) :
    scenarioCVaR α pi L =
      ProbabilityTheory.rvExpectedShortfall (ProbabilityTheory.finiteWeightMeasure pi) α L := by
  rw [scenarioCVaR_apply, ProbabilityTheory.rvExpectedShortfall_apply,
    map_finiteWeightMeasure_eq_scenarioLaw pi Measurable.of_discrete]

/-- Explicit finite-sum evaluation of `ProbabilityTheory.rockafellarUryasevObj` on `scenarioLaw`. -/
theorem rockafellarUryasevObj_scenarioLaw {Ω : Type*} [Fintype Ω] (α : ℝ) {pi : Ω → ℝ}
    (hpi : ∀ ω : Ω, 0 ≤ pi ω) (L : Ω → ℝ) (t : ℝ) :
    ProbabilityTheory.rockafellarUryasevObj (scenarioLaw pi L) α t =
      t + (1 - α)⁻¹ * ∑ ω : Ω, pi ω * max (L ω - t) 0 := by
  rw [ProbabilityTheory.rockafellarUryasevObj_apply,
    integral_scenarioLaw hpi L (fun x ↦ max (x - t) 0)]

end ScenarioLawAndRisk

/-! ### 2. Rockafellar–Uryasev charging-cost linear program and exact attainment -/

section RockafellarUryasevLP

/-- Rockafellar–Uryasev linear programming objective
$\zeta + \frac{1}{1 - \alpha} \sum_{\omega \in \Omega} \pi^\omega z^\omega$. -/
noncomputable def cvarLPObj {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (zeta : ℝ)
    (z : Ω → ℝ) : ℝ :=
  zeta + (1 / (1 - α)) * ∑ ω : Ω, pi ω * z ω

/-- Function-level definitional equality for `cvarLPObj`. -/
lemma cvarLPObj_def {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) :
    cvarLPObj α pi = fun zeta z ↦ zeta + (1 / (1 - α)) * ∑ ω : Ω, pi ω * z ω := by
  rfl

/-- Pointwise evaluation of `cvarLPObj`. -/
@[simp, grind =]
lemma cvarLPObj_apply {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) (zeta : ℝ) (z : Ω → ℝ) :
    cvarLPObj α pi zeta z = zeta + (1 / (1 - α)) * ∑ ω : Ω, pi ω * z ω := by
  rfl

/-- At `zeta = 0` and `z = 0`, the Rockafellar–Uryasev LP objective evaluates to `0`. -/
theorem cvarLPObj_zero_zero {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) :
    cvarLPObj α pi 0 0 = 0 := by
  simp

/-- Joint continuity of `(zeta, z) ↦ cvarLPObj α pi zeta z`. -/
theorem continuous_cvarLPObj {Ω : Type*} [Fintype Ω] (α : ℝ) (pi : Ω → ℝ) :
    Continuous (fun p : ℝ × (Ω → ℝ) ↦ cvarLPObj α pi p.1 p.2) := by
  simp only [cvarLPObj_apply]
  fun_prop

/-- Feasibility predicate for the Rockafellar–Uryasev charging-cost LP constraints:
$\sum_{k=1}^K \lambda_k^\omega p_k^c - \zeta \le z^\omega$ and $0 \le z^\omega$ for all $\omega$. -/
def IsCVaRLPFeasible {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) (zeta : ℝ)
    (z : Ω → ℝ) : Prop :=
  ∀ ω : Ω, ∑ k : Fin K, lam ω k * pC k - zeta ≤ z ω ∧ 0 ≤ z ω

/-- Definitional equality for `IsCVaRLPFeasible`. -/
lemma isCVaRLPFeasible_def {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ)
    (zeta : ℝ) (z : Ω → ℝ) :
    IsCVaRLPFeasible lam pC zeta z =
      (∀ ω : Ω, ∑ k : Fin K, lam ω k * pC k - zeta ≤ z ω ∧ 0 ≤ z ω) := by
  rfl

/-- Equivalence characterization of `IsCVaRLPFeasible`. -/
@[simp, grind =]
lemma isCVaRLPFeasible_iff {K : ℕ} {Ω : Type*} {lam : Ω → Fin K → ℝ} {pC : Fin K → ℝ}
    {zeta : ℝ} {z : Ω → ℝ} :
    IsCVaRLPFeasible lam pC zeta z ↔
      ∀ ω : Ω, ∑ k : Fin K, lam ω k * pC k - zeta ≤ z ω ∧ 0 ≤ z ω := by
  rfl

/-- Pairwise excess-loss characterization of `IsCVaRLPFeasible` via `max (cost - zeta) 0 ≤ z ω`. -/
theorem isCVaRLPFeasible_iff_max_le {K : ℕ} {Ω : Type*} {lam : Ω → Fin K → ℝ} {pC : Fin K → ℝ}
    {zeta : ℝ} {z : Ω → ℝ} :
    IsCVaRLPFeasible lam pC zeta z ↔
      ∀ ω : Ω, max (scenarioChargingCost lam pC ω - zeta) 0 ≤ z ω := by
  rw [isCVaRLPFeasible_iff]
  exact forall_congr' fun ω ↦ by rw [scenarioChargingCost_apply, max_le_iff]

/-- Under zero charging schedule `pC = 0`, `(zeta, z) = (0, 0)` is LP-feasible. -/
theorem isCVaRLPFeasible_zero_zero {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) :
    IsCVaRLPFeasible lam 0 0 0 := by
  rw [isCVaRLPFeasible_iff]
  intro ω
  simp

/-- Pointwise-minimal feasible auxiliary variable
$z^\omega = \max(\sum_{k=1}^K \lambda_k^\omega p_k^c - \zeta, 0)$ at threshold `zeta`. -/
noncomputable def tightCVaRAux {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ)
    (zeta : ℝ) (ω : Ω) : ℝ :=
  max (scenarioChargingCost lam pC ω - zeta) 0

/-- Function-level definitional equality for `tightCVaRAux`. -/
lemma tightCVaRAux_def {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) (zeta : ℝ) :
    tightCVaRAux lam pC zeta = fun ω ↦ max (scenarioChargingCost lam pC ω - zeta) 0 := by
  rfl

/-- Pointwise evaluation of `tightCVaRAux`. -/
@[simp, grind =]
lemma tightCVaRAux_apply {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) (zeta : ℝ)
    (ω : Ω) :
    tightCVaRAux lam pC zeta ω = max (scenarioChargingCost lam pC ω - zeta) 0 := by
  rfl

/-- For every threshold `zeta`, `tightCVaRAux lam pC zeta` satisfies `IsCVaRLPFeasible`. -/
theorem isCVaRLPFeasible_tightCVaRAux {K : ℕ} {Ω : Type*} (lam : Ω → Fin K → ℝ)
    (pC : Fin K → ℝ) (zeta : ℝ) :
    IsCVaRLPFeasible lam pC zeta (tightCVaRAux lam pC zeta) :=
  isCVaRLPFeasible_iff_max_le.mpr fun _ ↦ le_rfl

/-- Evaluating `cvarLPObj` on `tightCVaRAux` recovers `ProbabilityTheory.rockafellarUryasevObj` for
the charging-cost distribution `scenarioLaw pi (scenarioChargingCost lam pC)`. -/
theorem cvarLPObj_tightCVaRAux_eq_rockafellarUryasevObj {K : ℕ} {Ω : Type*} [Fintype Ω] (α : ℝ)
    {pi : Ω → ℝ} (hpi : ∀ ω : Ω, 0 ≤ pi ω) (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ)
    (zeta : ℝ) :
    cvarLPObj α pi zeta (tightCVaRAux lam pC zeta) =
      ProbabilityTheory.rockafellarUryasevObj
        (scenarioLaw pi (scenarioChargingCost lam pC)) α zeta := by
  rw [cvarLPObj_apply, one_div, rockafellarUryasevObj_scenarioLaw α hpi]
  rfl

/-- For any LP-feasible auxiliary vector `z` and confidence level `α < 1`, replacing `z` by
`tightCVaRAux lam pC zeta` cannot increase `cvarLPObj`. -/
theorem cvarLPObj_tightCVaRAux_le {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    {lam : Ω → Fin K → ℝ} {pC : Fin K → ℝ} {zeta : ℝ} {z : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α < 1) (hz : IsCVaRLPFeasible lam pC zeta z) :
    cvarLPObj α pi zeta (tightCVaRAux lam pC zeta) ≤ cvarLPObj α pi zeta z := by
  rw [cvarLPObj_apply, cvarLPObj_apply]
  have hmax := isCVaRLPFeasible_iff_max_le.mp hz
  have hcoef : 0 ≤ 1 / (1 - α) := one_div_nonneg.mpr (sub_nonneg.mpr hα.le)
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hcoef) zeta
  exact Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hmax ω) (hpi.nonneg ω)

/-- **Finite-scenario Rockafellar–Uryasev variational formula**: for any scenario loss `L : Ω → ℝ`,
`scenarioCVaR α pi L` is the least value of `t ↦ t + (1 - α)⁻¹ * ∑ ω, pi ω * max (L ω - t) 0`. -/
theorem isLeast_scenarioCVaR_range {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (L : Ω → ℝ) :
    IsLeast (Set.range fun t : ℝ ↦ t + (1 - α)⁻¹ * ∑ ω : Ω, pi ω * max (L ω - t) 0)
      (scenarioCVaR α pi L) := by
  let _ := isProbabilityMeasure_scenarioLaw hpi L
  have hLeast := ProbabilityTheory.isLeast_range_rockafellarUryasevObj
    (integrable_id_scenarioLaw pi L) hα
  have hFun : ProbabilityTheory.rockafellarUryasevObj (scenarioLaw pi L) α =
      fun t : ℝ ↦ t + (1 - α)⁻¹ * ∑ ω : Ω, pi ω * max (L ω - t) 0 :=
    funext (rockafellarUryasevObj_scenarioLaw α hpi.nonneg L)
  rwa [hFun, ← scenarioCVaR_apply] at hLeast

/-- **Rockafellar–Uryasev LP lower bound**: every LP-feasible pair `(zeta, z)` yields an objective
value at least `scenarioCVaR α pi (scenarioChargingCost lam pC)`. -/
theorem scenarioCVaR_le_cvarLPObj {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    {lam : Ω → Fin K → ℝ} {pC : Fin K → ℝ} {zeta : ℝ} {z : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hz : IsCVaRLPFeasible lam pC zeta z) :
    scenarioCVaR α pi (scenarioChargingCost lam pC) ≤ cvarLPObj α pi zeta z := by
  let _ := isProbabilityMeasure_scenarioLaw hpi (scenarioChargingCost lam pC)
  calc
    scenarioCVaR α pi (scenarioChargingCost lam pC)
        ≤ ProbabilityTheory.rockafellarUryasevObj
            (scenarioLaw pi (scenarioChargingCost lam pC)) α zeta := by
          rw [scenarioCVaR_apply]
          exact ProbabilityTheory.expectedShortfall_le_rockafellarUryasevObj
            (integrable_id_scenarioLaw pi _) hα zeta
    _ = cvarLPObj α pi zeta (tightCVaRAux lam pC zeta) :=
          (cvarLPObj_tightCVaRAux_eq_rockafellarUryasevObj α hpi.nonneg lam pC zeta).symm
    _ ≤ cvarLPObj α pi zeta z := cvarLPObj_tightCVaRAux_le hpi hα.2 hz

/-- **Rockafellar–Uryasev LP attainment at `scenarioVaR`**: setting `zetaStar = scenarioVaR` and
`z = tightCVaRAux lam pC zetaStar` attains `scenarioCVaR` exactly. -/
theorem cvarLPObj_scenarioVaR_tightCVaRAux {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) :
    let zetaStar := scenarioVaR α pi (scenarioChargingCost lam pC)
    cvarLPObj α pi zetaStar (tightCVaRAux lam pC zetaStar) =
      scenarioCVaR α pi (scenarioChargingCost lam pC) := by
  dsimp only
  let _ := isProbabilityMeasure_scenarioLaw hpi (scenarioChargingCost lam pC)
  rw [cvarLPObj_tightCVaRAux_eq_rockafellarUryasevObj α hpi.nonneg, scenarioVaR_apply,
    scenarioCVaR_apply]
  exact ProbabilityTheory.rockafellarUryasevObj_valueAtRisk (integrable_id_scenarioLaw pi _) hα

/-- **Exact LP characterization of charging-cost CVaR**: `scenarioCVaR` is the minimum value of the
Rockafellar–Uryasev linear program over all feasible `(zeta, z)`. -/
theorem isLeast_cvarLPObj {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) :
    IsLeast {r : ℝ | ∃ zeta z, IsCVaRLPFeasible lam pC zeta z ∧ r = cvarLPObj α pi zeta z}
      (scenarioCVaR α pi (scenarioChargingCost lam pC)) := by
  refine ⟨?_, ?_⟩
  · let zetaStar := scenarioVaR α pi (scenarioChargingCost lam pC)
    exact ⟨zetaStar, tightCVaRAux lam pC zetaStar,
      isCVaRLPFeasible_tightCVaRAux lam pC zetaStar,
      (cvarLPObj_scenarioVaR_tightCVaRAux hpi hα lam pC).symm⟩
  · rintro _ ⟨zeta, z, hz, rfl⟩
    exact scenarioCVaR_le_cvarLPObj hpi hα hz

end RockafellarUryasevLP

/-! ### 3. Pflug coherence, continuity, and VaR non-coherence -/

section CoherenceAndContinuity

/-- **Pflug coherence of scenario CVaR**: for probability weights `pi` and `α ∈ (0, 1)`,
`scenarioCVaR α pi` is a coherent risk measure relative to unit cash loss `1 : Ω → ℝ`. -/
theorem isCoherentRiskMeasure_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.IsCoherentRiskMeasure (1 : Ω → ℝ) (scenarioCVaR α pi) := by
  let _ : MeasurableSpace Ω := ⊤
  let _ : DiscreteMeasurableSpace Ω := ⟨fun _ ↦ trivial⟩
  let P : MeasureTheory.Measure Ω := ProbabilityTheory.finiteWeightMeasure pi
  let _ : MeasureTheory.IsProbabilityMeasure P :=
    ProbabilityTheory.isProbabilityMeasure_finiteWeightMeasure hpi.nonneg hpi.sum_eq_one
  rw [ProbabilityTheory.isCoherentRiskMeasure_iff, ProbabilityTheory.isMonetaryRiskMeasure_iff]
  refine ⟨⟨fun L₁ L₂ hL ↦ ?_, fun L c ↦ ?_⟩, fun c hc L ↦ ?_, fun L₁ L₂ ↦ ?_⟩
  · rw [scenarioCVaR_eq_rvExpectedShortfall, scenarioCVaR_eq_rvExpectedShortfall]
    exact ProbabilityTheory.rvExpectedShortfall_mono_ae hα
      MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite
      (Filter.Eventually.of_forall hL)
  · rw [scenarioCVaR_eq_rvExpectedShortfall, scenarioCVaR_eq_rvExpectedShortfall]
    have hEq : L + c • (1 : Ω → ℝ) = fun ω ↦ L ω + c := by
      ext ω
      simp
    rw [hEq]
    exact ProbabilityTheory.rvExpectedShortfall_add_const hα MeasureTheory.Integrable.of_finite c
  · rw [scenarioCVaR_eq_rvExpectedShortfall, scenarioCVaR_eq_rvExpectedShortfall]
    exact ProbabilityTheory.rvExpectedShortfall_const_smul_of_nonneg hα
      MeasureTheory.Integrable.of_finite hc
  · rw [scenarioCVaR_eq_rvExpectedShortfall, scenarioCVaR_eq_rvExpectedShortfall,
      scenarioCVaR_eq_rvExpectedShortfall]
    exact ProbabilityTheory.rvExpectedShortfall_add_le hα
      MeasureTheory.Integrable.of_finite MeasureTheory.Integrable.of_finite

/-- `scenarioCVaR α pi` is a convex risk measure relative to `1 : Ω → ℝ`. -/
theorem isConvexRiskMeasure_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.IsConvexRiskMeasure (1 : Ω → ℝ) (scenarioCVaR α pi) :=
  (isCoherentRiskMeasure_scenarioCVaR hpi hα).isConvexRiskMeasure

/-- `scenarioCVaR α pi` is a monetary risk measure relative to `1 : Ω → ℝ`. -/
theorem isMonetaryRiskMeasure_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) :
    ProbabilityTheory.IsMonetaryRiskMeasure (1 : Ω → ℝ) (scenarioCVaR α pi) :=
  (isCoherentRiskMeasure_scenarioCVaR hpi hα).isMonetaryRiskMeasure

/-- Scenario CVaR of the zero loss profile vanishes. -/
theorem scenarioCVaR_zero {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) :
    scenarioCVaR α pi 0 = 0 :=
  (isCoherentRiskMeasure_scenarioCVaR hpi hα).map_zero

/-- Scenario CVaR of a deterministic constant loss `c` equals `c`. -/
theorem scenarioCVaR_const {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (c : ℝ) :
    scenarioCVaR α pi (fun _ ↦ c) = c := by
  have hUnit := (isCoherentRiskMeasure_scenarioCVaR hpi hα).map_smul_unit c
  have hFun : c • (1 : Ω → ℝ) = fun _ ↦ c := by
    ext ω
    simp
  rwa [hFun] at hUnit

/-- Cash-translation equivariance of `scenarioCVaR` under adding a constant `c`. -/
theorem scenarioCVaR_add_const {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (L : Ω → ℝ) (c : ℝ) :
    scenarioCVaR α pi (fun ω ↦ L ω + c) = scenarioCVaR α pi L + c := by
  have hAdd := (isCoherentRiskMeasure_scenarioCVaR hpi hα).map_add_smul L c
  have hFun : L + c • (1 : Ω → ℝ) = fun ω ↦ L ω + c := by
    ext ω
    simp
  rwa [hFun] at hAdd

/-- Pointwise monotonicity of `scenarioCVaR` across scenarios. -/
theorem scenarioCVaR_mono {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ} {L₁ L₂ : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hL : L₁ ≤ L₂) :
    scenarioCVaR α pi L₁ ≤ scenarioCVaR α pi L₂ :=
  (isCoherentRiskMeasure_scenarioCVaR hpi hα).monotone hL

/-- Nonnegative positive homogeneity of `scenarioCVaR`. -/
theorem scenarioCVaR_smul_of_nonneg {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) {c : ℝ} (hc : 0 ≤ c)
    (L : Ω → ℝ) :
    scenarioCVaR α pi (c • L) = c * scenarioCVaR α pi L :=
  (isCoherentRiskMeasure_scenarioCVaR hpi hα).map_smul_of_nonneg hc L

/-- Subadditivity of `scenarioCVaR` on scenario loss profiles. -/
theorem scenarioCVaR_add_le {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (L₁ L₂ : Ω → ℝ) :
    scenarioCVaR α pi (L₁ + L₂) ≤ scenarioCVaR α pi L₁ + scenarioCVaR α pi L₂ :=
  (isCoherentRiskMeasure_scenarioCVaR hpi hα).map_add_le L₁ L₂

/-- Nonnegativity of `scenarioCVaR` for nonnegative scenario losses `0 ≤ L`. -/
theorem scenarioCVaR_nonneg {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ} {L : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (hL : 0 ≤ L) :
    0 ≤ scenarioCVaR α pi L :=
  (scenarioCVaR_zero hpi hα).symm.trans_le (scenarioCVaR_mono hpi hα hL)

/-- Nonnegativity of charging-cost CVaR under nonnegative scenario prices and charging power. -/
theorem scenarioCVaR_chargingCost_nonneg {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    {lam : Ω → Fin K → ℝ} {pC : Fin K → ℝ} (hpi : Optimization.IsProbWeights pi)
    (hα : α ∈ Set.Ioo 0 1) (hlam : 0 ≤ lam) (hpC : 0 ≤ pC) :
    0 ≤ scenarioCVaR α pi (scenarioChargingCost lam pC) :=
  scenarioCVaR_nonneg hpi hα (scenarioChargingCost_nonneg hlam hpC)

/-- Under Dirac point-mass weights at scenario `ω₀`, `scenarioCVaR` evaluates `L ω₀`. -/
theorem scenarioCVaR_diracWeights {Ω : Type*} [Fintype Ω] {α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (ω₀ : Ω) (L : Ω → ℝ) :
    scenarioCVaR α (Optimization.diracWeights ω₀) L = L ω₀ := by
  have hpi := Optimization.isProbWeights_dirac (Ω := Ω) ω₀
  have hLeast := isLeast_scenarioCVaR_range hpi hα L
  have hDiracSum : ∀ t : ℝ,
      ∑ ω : Ω, Optimization.diracWeights ω₀ ω * max (L ω - t) 0 = max (L ω₀ - t) 0 := by
    intro t
    rw [Finset.sum_eq_single ω₀]
    · rw [Optimization.diracWeights_self, one_mul]
    · intro ω _ hNe
      rw [Optimization.diracWeights_of_ne hNe, zero_mul]
    · intro hMem
      exact absurd (Finset.mem_univ ω₀) hMem
  refine le_antisymm ?_ ?_
  · refine (hLeast.2 ⟨L ω₀, rfl⟩).trans_eq ?_
    dsimp only
    rw [hDiracSum, sub_self, max_self, mul_zero, add_zero]
  · obtain ⟨t, ht⟩ := hLeast.1
    dsimp only at ht
    rw [← ht, hDiracSum]
    rcases le_or_gt (L ω₀) t with hle | hgt
    · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, add_zero]
      exact hle
    · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
      have h1α : 0 < 1 - α := sub_pos.mpr hα.2
      have hInvGe : 1 ≤ (1 - α)⁻¹ :=
        (one_le_inv₀ h1α).mpr (sub_le_self 1 hα.1.le)
      nlinarith [mul_le_mul_of_nonneg_right hInvGe (sub_pos.mpr hgt).le]

/-- Convexity of the charging-cost CVaR `pC ↦ scenarioCVaR α pi (scenarioChargingCost lam pC)` on
`Set.univ`. -/
theorem convexOn_scenarioCVaR_chargingCost {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (lam : Ω → Fin K → ℝ) :
    ConvexOn ℝ Set.univ (fun pC : Fin K → ℝ ↦ scenarioCVaR α pi (scenarioChargingCost lam pC)) :=
  (isConvexRiskMeasure_scenarioCVaR hpi hα).convexOn.comp_linearMap
    (scenarioChargingCostLinearMap lam)

/-- `scenarioCVaR α pi` is `1`-Lipschitz on `Ω → ℝ` with respect to the supremum metric. -/
theorem lipschitzWith_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) :
    LipschitzWith 1 (scenarioCVaR α pi) := by
  refine LipschitzWith.of_dist_le_mul fun L₁ L₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  refine (isMonetaryRiskMeasure_scenarioCVaR hpi hα).abs_sub_le_of_sub_le ?_ ?_
  · intro ω
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (le_abs_self _).trans (Real.dist_eq (L₁ ω) (L₂ ω) ▸ dist_le_pi_dist L₁ L₂ ω)
  · intro ω
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    exact (le_abs_self _).trans
      (Real.dist_eq (L₂ ω) (L₁ ω) ▸ dist_comm L₁ L₂ ▸ dist_le_pi_dist L₂ L₁ ω)

/-- Continuity of `scenarioCVaR α pi` on `Ω → ℝ`. -/
theorem continuous_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) :
    Continuous (scenarioCVaR α pi) :=
  (lipschitzWith_scenarioCVaR hpi hα).continuous

/-- Continuity of the charging-cost CVaR `pC ↦ scenarioCVaR α pi (scenarioChargingCost lam pC)`. -/
theorem continuous_scenarioCVaR_chargingCost {K : ℕ} {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (lam : Ω → Fin K → ℝ) :
    Continuous (fun pC : Fin K → ℝ ↦ scenarioCVaR α pi (scenarioChargingCost lam pC)) :=
  (continuous_scenarioCVaR hpi hα).comp (continuous_scenarioChargingCost lam)

/-- Identification of `ProbabilityTheory.finiteWeightMeasure (Optimization.uniformWeights (Fin 3))`
with `ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3))`. -/
private lemma finiteWeightMeasure_uniformWeights_fin3 :
    ProbabilityTheory.finiteWeightMeasure (Optimization.uniformWeights (Fin 3)) =
      ProbabilityTheory.uniformOn (Set.univ : Set (Fin 3)) := by
  refine MeasureTheory.Measure.ext_of_singleton fun i ↦ ?_
  rw [ProbabilityTheory.finiteWeightMeasure_singleton, Optimization.uniformWeights_apply,
    Fintype.card_fin, ProbabilityTheory.uniformOn_univ, MeasureTheory.Measure.count_singleton',
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  · norm_num
  · exact measurableSet_singleton i

/-- **Failure of subadditivity for scenario VaR on charging costs**: on three equiprobable
scenarios `Fin 3` and a two-period horizon `Fin 2` at confidence level `α = 1 / 2`, there exist
nonnegative scenario prices `lam` and nonnegative charging schedules `pC₁, pC₂` whose combined
charging schedule has strictly larger scenario VaR than the sum of their individual VaRs. -/
theorem exists_chargingCost_scenarioVaR_not_subadditive :
    ∃ (lam : Fin 3 → Fin 2 → ℝ) (pC₁ pC₂ : Fin 2 → ℝ),
      0 ≤ lam ∧ 0 ≤ pC₁ ∧ 0 ≤ pC₂ ∧
      scenarioVaR (1 / 2) (Optimization.uniformWeights (Fin 3))
          (scenarioChargingCost lam pC₁) +
        scenarioVaR (1 / 2) (Optimization.uniformWeights (Fin 3))
          (scenarioChargingCost lam pC₂) <
        scenarioVaR (1 / 2) (Optimization.uniformWeights (Fin 3))
          (scenarioChargingCost lam (pC₁ + pC₂)) := by
  let lam : Fin 3 → Fin 2 → ℝ := fun ω k ↦
    if k = 0 then Set.indicator {0} 1 ω else Set.indicator {1} 1 ω
  let pC₁ : Fin 2 → ℝ := ![1, 0]
  let pC₂ : Fin 2 → ℝ := ![0, 1]
  refine ⟨lam, pC₁, pC₂, ?_, ?_, ?_, ?_⟩
  · intro ω k
    fin_cases k <;> fin_cases ω <;> simp [lam]
  · intro k
    fin_cases k <;> simp [pC₁]
  · intro k
    fin_cases k <;> simp [pC₂]
  · have hCost₁ : scenarioChargingCost lam pC₁ = Set.indicator {0} 1 := by
      ext ω
      simp [scenarioChargingCost_apply, Fin.sum_univ_two, lam, pC₁]
    have hCost₂ : scenarioChargingCost lam pC₂ = Set.indicator {1} 1 := by
      ext ω
      simp [scenarioChargingCost_apply, Fin.sum_univ_two, lam, pC₂]
    rw [scenarioChargingCost_add, hCost₁, hCost₂, scenarioVaR_eq_rvValueAtRisk,
      scenarioVaR_eq_rvValueAtRisk, scenarioVaR_eq_rvValueAtRisk,
      finiteWeightMeasure_uniformWeights_fin3]
    exact ProbabilityTheory.rvValueAtRisk_add_gt_uniformOn_fin3

/-- Scenario VaR on `Fin 3` with uniform weights at confidence level `1 / 2` is not a coherent risk
measure relative to `1 : Fin 3 → ℝ`. -/
theorem not_isCoherentRiskMeasure_scenarioVaR_fin3 :
    ¬ ProbabilityTheory.IsCoherentRiskMeasure (1 : Fin 3 → ℝ)
        (scenarioVaR (1 / 2) (Optimization.uniformWeights (Fin 3))) := by
  intro hCoh
  obtain ⟨lam, pC₁, pC₂, _, _, _, hlt⟩ := exists_chargingCost_scenarioVaR_not_subadditive
  rw [scenarioChargingCost_add] at hlt
  exact hlt.not_ge (hCoh.map_add_le (scenarioChargingCost lam pC₁) (scenarioChargingCost lam pC₂))

end CoherenceAndContinuity

/-! ### 4. Confidence-level comparative statics and endpoint asymptotics -/

section ComparativeStaticsAndLimits

/-- For probability weights `pi` and `α ∈ (0, 1)`, `scenarioVaR α pi L ≤ scenarioCVaR α pi L`. -/
theorem scenarioVaR_le_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (L : Ω → ℝ) :
    scenarioVaR α pi L ≤ scenarioCVaR α pi L := by
  let _ := isProbabilityMeasure_scenarioLaw hpi L
  rw [scenarioVaR_apply, scenarioCVaR_apply]
  exact ProbabilityTheory.valueAtRisk_le_expectedShortfall (integrable_id_scenarioLaw pi L) hα

/-- At confidence level `α = 0`, `scenarioCVaR 0 pi L` equals the expected scenario loss
`∑ ω, pi ω * L ω`. -/
theorem scenarioCVaR_zero_level {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (L : Ω → ℝ) :
    scenarioCVaR 0 pi L = ∑ ω : Ω, pi ω * L ω := by
  let _ := isProbabilityMeasure_scenarioLaw hpi L
  rw [scenarioCVaR_apply, ProbabilityTheory.expectedShortfall_zero,
    integral_scenarioLaw hpi.nonneg L (fun x ↦ x)]

/-- `α ↦ scenarioCVaR α pi L` is monotone nondecreasing on `[0, 1)`. -/
theorem monotoneOn_scenarioCVaR {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (L : Ω → ℝ) :
    MonotoneOn (fun α ↦ scenarioCVaR α pi L) (Set.Ico 0 1) := by
  let _ := isProbabilityMeasure_scenarioLaw hpi L
  intro α₁ hα₁ α₂ hα₂ hle
  dsimp only
  rw [scenarioCVaR_apply, scenarioCVaR_apply]
  exact ProbabilityTheory.monotoneOn_expectedShortfall (integrable_id_scenarioLaw pi L)
    hα₁ hα₂ hle

/-- Expected scenario loss bounds `scenarioCVaR α pi L` from below for all `α ∈ [0, 1)`. -/
theorem expected_le_scenarioCVaR {Ω : Type*} [Fintype Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ico 0 1) (L : Ω → ℝ) :
    ∑ ω : Ω, pi ω * L ω ≤ scenarioCVaR α pi L := by
  rw [← scenarioCVaR_zero_level hpi L]
  exact monotoneOn_scenarioCVaR hpi L ⟨le_rfl, zero_lt_one⟩ hα hα.1

/-- **Risk-neutral limit ($\alpha \to 0^+$)**: as the confidence level `α` decreases to `0` from
above, `scenarioCVaR α pi L` converges to the expected scenario loss `∑ ω, pi ω * L ω`. -/
theorem tendsto_scenarioCVaR_nhdsWithin_zero {Ω : Type*} [Fintype Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (L : Ω → ℝ) :
    Filter.Tendsto (fun α ↦ scenarioCVaR α pi L) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ ω : Ω, pi ω * L ω)) := by
  let _ : Nonempty Ω := hpi.nonempty
  let E : ℝ := ∑ ω : Ω, pi ω * L ω
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  have hExcess : ∑ ω : Ω, pi ω * max (L ω - m) 0 = E - m := by
    have hCon : ∀ ω ∈ (Finset.univ : Finset Ω), pi ω * max (L ω - m) 0 = pi ω * L ω - pi ω * m := by
      intro ω hω
      rw [max_eq_left (sub_nonneg.mpr (Finset.inf'_le L hω)), mul_sub]
    rw [Finset.sum_congr rfl hCon, Finset.sum_sub_distrib, ← Finset.sum_mul, hpi.sum_eq_one,
      one_mul]
  have hMem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
    Filter.inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one))
  have hUpperLim : Filter.Tendsto (fun α : ℝ ↦ m + (1 - α)⁻¹ * (E - m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds E) := by
    have hCont : ContinuousAt (fun α : ℝ ↦ m + (1 - α)⁻¹ * (E - m)) 0 := by
      fun_prop (disch := norm_num)
    have hAtZero : m + (1 - (0 : ℝ))⁻¹ * (E - m) = E := by ring
    exact (hAtZero ▸ hCont.tendsto).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUpperLim ?_ ?_
  · filter_upwards [hMem] with α hα
    exact expected_le_scenarioCVaR hpi ⟨hα.1.le, hα.2⟩ L
  · filter_upwards [hMem] with α hα
    refine ((isLeast_scenarioCVaR_range hpi hα L).2 ⟨m, rfl⟩).trans_eq ?_
    dsimp only
    rw [hExcess]

/-- **Risk-neutral charging-cost limit ($\alpha \to 0^+$)**: charging-cost CVaR converges to
expected charging cost as `α → 0⁺`. -/
theorem tendsto_scenarioCVaR_chargingCost_nhdsWithin_zero {K : ℕ} {Ω : Type*} [Fintype Ω]
    {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi) (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) :
    Filter.Tendsto (fun α ↦ scenarioCVaR α pi (scenarioChargingCost lam pC))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∑ ω : Ω, pi ω * scenarioChargingCost lam pC ω)) :=
  tendsto_scenarioCVaR_nhdsWithin_zero hpi (scenarioChargingCost lam pC)

/-- **Worst-case upper bound**: for `α ∈ (0, 1)`, `scenarioCVaR α pi L` never exceeds the maximum
scenario loss `Finset.univ.sup' Finset.univ_nonempty L`. -/
theorem scenarioCVaR_le_sup {Ω : Type*} [Fintype Ω] [Nonempty Ω] {α : ℝ} {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1) (L : Ω → ℝ) :
    scenarioCVaR α pi L ≤ Finset.univ.sup' Finset.univ_nonempty L := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  refine ((isLeast_scenarioCVaR_range hpi hα L).2 ⟨M, rfl⟩).trans_eq ?_
  dsimp only
  have hZero : ∑ ω : Ω, pi ω * max (L ω - M) 0 = 0 := by
    refine Finset.sum_eq_zero fun ω hω ↦ ?_
    rw [max_eq_right (sub_nonpos.mpr (Finset.le_sup' L hω)), mul_zero]
  rw [hZero, mul_zero, add_zero]

/-- **Finite-scenario tail saturation**: once `1 - α` is at most the minimum scenario probability
`Finset.univ.inf' Finset.univ_nonempty pi`, `scenarioCVaR α pi L` equals the worst-case scenario
loss `Finset.univ.sup' Finset.univ_nonempty L`. -/
theorem scenarioCVaR_eq_sup_of_one_sub_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] {α : ℝ}
    {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi) (hα : α ∈ Set.Ioo 0 1)
    (hle : 1 - α ≤ Finset.univ.inf' Finset.univ_nonempty pi) (L : Ω → ℝ) :
    scenarioCVaR α pi L = Finset.univ.sup' Finset.univ_nonempty L := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  refine le_antisymm (scenarioCVaR_le_sup hpi hα L) ?_
  obtain ⟨ωStar, hωStar, hM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty L
  obtain ⟨t, ht⟩ := (isLeast_scenarioCVaR_range hpi hα L).1
  dsimp only at ht
  rw [← ht]
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rcases le_or_gt M t with hMt | hMt
  · have hSumNonneg : 0 ≤ ∑ ω : Ω, pi ω * max (L ω - t) 0 :=
      Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hpi.nonneg ω) (le_max_right _ _)
    exact hMt.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr h1α.le) hSumNonneg))
  · have hpiStar : 1 - α ≤ pi ωStar := hle.trans (Finset.inf'_le pi hωStar)
    have hSingle : pi ωStar * (M - t) ≤ ∑ ω : Ω, pi ω * max (L ω - t) 0 := by
      have hTerm : pi ωStar * (M - t) = pi ωStar * max (L ωStar - t) 0 := by
        rw [← hM, max_eq_left (sub_nonneg.mpr hMt.le)]
      rw [hTerm]
      exact Finset.single_le_sum
        (fun ω _ ↦ mul_nonneg (hpi.nonneg ω) (le_max_right (L ω - t) 0)) hωStar
    have hProd : (1 - α) * (M - t) ≤ ∑ ω : Ω, pi ω * max (L ω - t) 0 :=
      (mul_le_mul_of_nonneg_right hpiStar (sub_pos.mpr hMt).le).trans hSingle
    have hScaled := mul_le_mul_of_nonneg_left hProd (inv_nonneg.mpr h1α.le)
    rw [inv_mul_cancel_left₀ h1α.ne'] at hScaled
    linarith

/-- **Worst-case limit ($\alpha \to 1^-$)**: when every scenario has strictly positive probability,
`scenarioCVaR α pi L` converges to the maximum scenario loss as `α` approaches `1` from below. -/
theorem tendsto_scenarioCVaR_nhdsWithin_one {Ω : Type*} [Fintype Ω] [Nonempty Ω] {pi : Ω → ℝ}
    (hpi : Optimization.IsProbWeights pi) (hpos : ∀ ω : Ω, 0 < pi ω) (L : Ω → ℝ) :
    Filter.Tendsto (fun α ↦ scenarioCVaR α pi L) (nhdsWithin 1 (Set.Iio 1))
      (nhds (Finset.univ.sup' Finset.univ_nonempty L)) := by
  let pMin : ℝ := Finset.univ.inf' Finset.univ_nonempty pi
  have hpMin : 0 < pMin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun ω _ ↦ hpos ω
  let a : ℝ := max 0 (1 - pMin)
  have ha_lt_one : a < 1 := max_lt zero_lt_one (sub_lt_self 1 hpMin)
  have hMem : Set.Ioo a 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
    have hEq : Set.Ioo a 1 = Set.Ioi a ∩ Set.Iio 1 := rfl
    rw [hEq]
    exact Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ha_lt_one))
      self_mem_nhdsWithin
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hMem] with α hα
  have hα_Ioo : α ∈ Set.Ioo 0 1 := ⟨(le_max_left 0 (1 - pMin)).trans_lt hα.1, hα.2⟩
  have hle : 1 - α ≤ pMin := by
    linarith [(le_max_right 0 (1 - pMin)).trans_lt hα.1]
  exact (scenarioCVaR_eq_sup_of_one_sub_le hpi hα_Ioo hle L).symm

/-- **Worst-case charging-cost limit ($\alpha \to 1^-$)**: when every scenario has strictly positive
probability, charging-cost CVaR converges to the worst-case scenario charging cost as `α → 1⁻`. -/
theorem tendsto_scenarioCVaR_chargingCost_nhdsWithin_one {K : ℕ} {Ω : Type*} [Fintype Ω]
    [Nonempty Ω] {pi : Ω → ℝ} (hpi : Optimization.IsProbWeights pi) (hpos : ∀ ω : Ω, 0 < pi ω)
    (lam : Ω → Fin K → ℝ) (pC : Fin K → ℝ) :
    Filter.Tendsto (fun α ↦ scenarioCVaR α pi (scenarioChargingCost lam pC))
      (nhdsWithin 1 (Set.Iio 1))
      (nhds (Finset.univ.sup' Finset.univ_nonempty (scenarioChargingCost lam pC))) :=
  tendsto_scenarioCVaR_nhdsWithin_one hpi hpos (scenarioChargingCost lam pC)

end ComparativeStaticsAndLimits

end Papers.arxiv_2212_00209
