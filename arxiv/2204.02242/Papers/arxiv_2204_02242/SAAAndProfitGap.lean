module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v1),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02242.ScenarioEvaluation
public import Papers.arxiv_2204_02242.WindProducerModel
public import Papers.arxiv_2204_02242.WindProducerProperties

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Perfect Information Profit Gap (PIPG), EVPI, and Continuous-LP SAA Scaling (`arXiv:2204.02242v1`)

Formalization of Section 5.3 (Tables 5–6) of Eike Cramer, Leonard Paeleke, Alexander Mitsos, and
Manuel Dahmen, *Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for Profitable and
Reliable Delivery Commitments by Wind Farm Operators* (`arXiv:2204.02242v1`), in
`namespace Papers.arxiv_2204_02242` using only standard Lean axioms:

1. **Perfect Information Profit Gap (`pipg`, `pipgPercent`, `avgPipg`, `worstCasePipg`) and
   Expected Value of Perfect Information (`evpi`)**:
   nonpositivity, zero characterization, worst-case vs. average inequality, direct link to
   `optimalScenarioProfit` and `perfectForesightSpec`, conditional vs. unconditional value of
   information (`uncondOptProfit_le_condOptProfit`), and a strict separation witness
   (`exists_strict_cond_vs_uncond_profit_and_pipg`).
2. **Continuous-LP SAA Optimism Bias and Sample-Size Monotonicity (`withScenarios`)**:
   Lipschitz continuity and Bochner integrability of `optimalScenarioProfit` and
   `optimalObjective`, pointwise leave-one-out subadditivity, Mak–Morton–Wood sample-size
   monotonicity (`integral_optimalObjective_withScenarios_antitone_card_iid`), upward optimism bias
   (`le_integral_optimalObjective_withScenarios`), and both finite-grid and continuous-domain
   `EVPI` bounds (`windProducer_evpi_and_cond_bound`, `windProducer_evpi_nonneg`).

## Main declarations

* `pipg`, `pipgPercent`, `avgPipg`, `worstCasePipg`, `evpi`, `pipg_nonpos`, `pipg_eq_zero_iff`,
  `pipgPercent_nonpos`, `avgPipg_nonpos`, `worstCasePipg_le_avgPipg`,
  `windProducer_pipg_nonpos`, `integral_pipg_le_evpi_neg`, `uncondOptProfit_le_condOptProfit`,
  `exists_strict_cond_vs_uncond_profit_and_pipg`.
* `withScenarios`, `isWellPosed_withScenarios`, `optimalScenarioProfit_withScenarios`,
  `saa_optimalScenarioProfit_le_optimalObjective`,
  `IsOptimal.optimalObjective_withScenarios_eq_saaMaxObj`,
  `optimalObjective_withScenarios_succ_le_avg_succAbove`, `continuous_optimalScenarioProfit`,
  `continuous_optimalObjective_withScenarios`, `integrable_optimalScenarioProfit`,
  `integrable_optimalObjective_withScenarios`,
  `integral_optimalObjective_withScenarios_antitone_card`,
  `integral_optimalObjective_withScenarios_antitone_card_iid`,
  `le_integral_optimalObjective_withScenarios`, `windProducer_evpi_and_cond_bound`,
  `windProducer_evpi_nonneg`.

## Source correspondence

From `ms.tex`:

* Section 5.3, Table  (lines 557–575): `pipg`, `pipgPercent`,
  `avgPipg`, `worstCasePipg`, `evpi`, `windProducer_pipg_nonpos`, `integral_pipg_le_evpi_neg`,
  `uncondOptProfit_le_condOptProfit`, `windProducer_evpi_and_cond_bound`,
  `windProducer_evpi_nonneg`, `exists_strict_cond_vs_uncond_profit_and_pipg`.
* Section 5.3, Table  (lines 577–607):
  `withScenarios`, `saa_optimalScenarioProfit_le_optimalObjective`,
  `optimalObjective_withScenarios_succ_le_avg_succAbove`,
  `integral_optimalObjective_withScenarios_antitone_card`,
  `integral_optimalObjective_withScenarios_antitone_card_iid`,
  `le_integral_optimalObjective_withScenarios`.
-/

public section

namespace Papers.arxiv_2204_02242

open MeasureTheory ProbabilityTheory Finset

/-! ### 1. Perfect Information Profit Gap (PIPG) and Value of Information (Section 5.3) -/

section ProfitGap

/-- Perfect Information Profit Gap (`PIPG`, `ms.tex` line 570 and Table 5): difference between the
actual realized profit and the perfect-foresight optimal profit (`actual - perfect ≤ 0`). -/
def pipg (actualProfit perfectProfit : ℝ) : ℝ :=
  actualProfit - perfectProfit

/-- Percentage Perfect Information Profit Gap (`PIPG [%]` in `ms.tex` Table 5):
`(actual - perfect) / perfect`. -/
noncomputable def pipgPercent (actualProfit perfectProfit : ℝ) : ℝ :=
  (actualProfit - perfectProfit) / perfectProfit

/-- Average PIPG over `nDays` evaluation days (`Average PIPG [EUR]` in Table 5). -/
noncomputable def avgPipg {nDays : ℕ} (actualProfits perfectProfits : Fin nDays → ℝ) : ℝ :=
  sampleMean (fun d ↦ pipg (actualProfits d) (perfectProfits d))

/-- Worst-case daily PIPG (`Max. PIPG [EUR]` in Table 5, i.e., largest-magnitude shortfall /
minimum algebraic PIPG across all `nDays > 0` days). -/
noncomputable def worstCasePipg {nDays : ℕ} (hDays : 0 < nDays)
    (actualProfits perfectProfits : Fin nDays → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hDays⟩, Finset.mem_univ _⟩
    (fun d ↦ pipg (actualProfits d) (perfectProfits d))

/-- Expected Value of Perfect Information (`EVPI = E[perfect] - E[actual]`). -/
noncomputable def evpi {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (actualProfit perfectProfit : Ω → ℝ) : ℝ :=
  (∫ ω, perfectProfit ω ∂μ) - (∫ ω, actualProfit ω ∂μ)

theorem pipg_def (actualProfit perfectProfit : ℝ) :
    pipg actualProfit perfectProfit = actualProfit - perfectProfit := by
  unfold pipg; rfl

theorem pipgPercent_def (actualProfit perfectProfit : ℝ) :
    pipgPercent actualProfit perfectProfit = (actualProfit - perfectProfit) / perfectProfit := by
  unfold pipgPercent; rfl

theorem avgPipg_def {nDays : ℕ} (actualProfits perfectProfits : Fin nDays → ℝ) :
    avgPipg actualProfits perfectProfits =
      (∑ d : Fin nDays, pipg (actualProfits d) (perfectProfits d)) / (nDays : ℝ) := by
  simp only [avgPipg, sampleMean_def]

theorem worstCasePipg_def {nDays : ℕ} (hDays : 0 < nDays)
    (actualProfits perfectProfits : Fin nDays → ℝ) :
    worstCasePipg hDays actualProfits perfectProfits =
      Finset.univ.inf' ⟨⟨0, hDays⟩, Finset.mem_univ _⟩
        (fun d ↦ pipg (actualProfits d) (perfectProfits d)) := by
  unfold worstCasePipg; rfl

theorem evpi_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (actualProfit perfectProfit : Ω → ℝ) :
    evpi μ actualProfit perfectProfit = (∫ ω, perfectProfit ω ∂μ) - (∫ ω, actualProfit ω ∂μ) := by
  unfold evpi; rfl

/-- Nonpositivity of PIPG: whenever actual profit never exceeds perfect-foresight profit,
`pipg ≤ 0`. -/
theorem pipg_nonpos {actualProfit perfectProfit : ℝ} (h : actualProfit ≤ perfectProfit) :
    pipg actualProfit perfectProfit ≤ 0 := by
  rw [pipg_def]
  linarith

/-- Zero characterization of PIPG: `pipg = 0` iff the actual profit matches perfect foresight. -/
theorem pipg_eq_zero_iff (actualProfit perfectProfit : ℝ) :
    pipg actualProfit perfectProfit = 0 ↔ actualProfit = perfectProfit := by
  rw [pipg_def, sub_eq_zero]

/-- Percentage PIPG is bounded above by `0` when `perfectProfit > 0` and
`actualProfit ≤ perfectProfit`. -/
theorem pipgPercent_nonpos {actualProfit perfectProfit : ℝ} (hp : 0 < perfectProfit)
    (h : actualProfit ≤ perfectProfit) :
    pipgPercent actualProfit perfectProfit ≤ 0 := by
  rw [pipgPercent_def]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hp.le

/-- Average PIPG is nonpositive whenever each day's actual profit is at most perfect foresight. -/
theorem avgPipg_nonpos {nDays : ℕ} {actualProfits perfectProfits : Fin nDays → ℝ}
    (h : ∀ d : Fin nDays, actualProfits d ≤ perfectProfits d) :
    avgPipg actualProfits perfectProfits ≤ 0 := by
  rw [avgPipg_def]
  exact div_nonpos_of_nonpos_of_nonneg
    (Finset.sum_nonpos fun d _ ↦ pipg_nonpos (h d)) (Nat.cast_nonneg _)

/-- The worst-case daily PIPG (`Max. PIPG`) is always at least as negative as the average PIPG. -/
theorem worstCasePipg_le_avgPipg {nDays : ℕ} (hDays : 0 < nDays)
    (actualProfits perfectProfits : Fin nDays → ℝ) :
    worstCasePipg hDays actualProfits perfectProfits ≤ avgPipg actualProfits perfectProfits := by
  have hDays_pos : (0 : ℝ) < nDays := Nat.cast_pos.mpr hDays
  rw [worstCasePipg_def, avgPipg_def, le_div_iff₀ hDays_pos]
  calc
    (Finset.univ.inf' ⟨⟨0, hDays⟩, Finset.mem_univ _⟩
          fun d ↦ pipg (actualProfits d) (perfectProfits d)) * (nDays : ℝ)
      = ∑ _d : Fin nDays,
          Finset.univ.inf' ⟨⟨0, hDays⟩, Finset.mem_univ _⟩
            fun d ↦ pipg (actualProfits d) (perfectProfits d) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ d : Fin nDays, pipg (actualProfits d) (perfectProfits d) :=
        Finset.sum_le_sum fun d _ ↦ Finset.inf'_le _ (Finset.mem_univ d)

/-- Exact connection to the two-stage wind producer model (`WindProducerModel.lean`): for any
well-posed specification and any feasible day-ahead bid `bid`, the PIPG on realized wind
production `prod_real` is nonpositive. -/
theorem windProducer_pipg_nonpos {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) (prod_real : Fin nT → Fin nQ → ℝ)
    {bid : Fin nT → ℝ} (hbid : IsFeasibleBid spec bid) :
    pipg (optimalScenarioProfit spec prod_real bid)
      (optimalObjective (perfectForesightSpec spec prod_real)) ≤ 0 :=
  pipg_nonpos (optimalScenarioProfit_le_perfectForesight hspec prod_real hbid)

/-- **Expected Value of Perfect Information (`EVPI`) Bound**: for any non-anticipative bid `bHat`
within feasible set `B` where `actualProfit b ω ≤ perfectProfit ω`, the expected PIPG satisfies
`E[PIPG] ≤ optimalTrueProfit - E[perfectProfit] ≤ 0`, i.e., `EVPI ≥ E[perfectProfit] - opt ≥ 0`. -/
theorem integral_pipg_le_evpi_neg {Ω X : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (B : Finset X) (hB : B.Nonempty) (actualProfit : X → Ω → ℝ) (perfectProfit : Ω → ℝ)
    {bHat : X} (hbHat : bHat ∈ B)
    (hint_act : ∀ b ∈ B, Integrable (actualProfit b) μ) (hint_pf : Integrable perfectProfit μ)
    (hpf : ∀ b ∈ B, ∀ ω, actualProfit b ω ≤ perfectProfit ω) :
    (∫ ω, pipg (actualProfit bHat ω) (perfectProfit ω) ∂μ) ≤
      B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) - (∫ ω, perfectProfit ω ∂μ) ∧
    B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) - (∫ ω, perfectProfit ω ∂μ) ≤ 0 ∧
    0 ≤ evpi μ (actualProfit bHat) perfectProfit := by
  have hpipg_eq :
      ∫ ω, pipg (actualProfit bHat ω) (perfectProfit ω) ∂μ =
        (∫ ω, actualProfit bHat ω ∂μ) - (∫ ω, perfectProfit ω ∂μ) := by
    simp only [pipg_def]
    exact integral_sub (hint_act bHat hbHat) hint_pf
  have hopt_le_pf : B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) ≤ ∫ ω, perfectProfit ω ∂μ := by
    rw [Finset.sup'_le_iff]
    intro b hb
    exact integral_mono (hint_act b hb) hint_pf (hpf b hb)
  have hbHat_le_opt : ∫ ω, actualProfit bHat ω ∂μ ≤
      B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) :=
    Finset.le_sup' (fun b ↦ ∫ ω, actualProfit b ω ∂μ) hbHat
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [evpi_def]
    linarith [hbHat_le_opt, hopt_le_pf]

/-- **Conditional vs. Unconditional Value of Information** (`ms.tex` Sections 5.3 & 6, Table 5):
conditioning day-ahead bid optimization on a finite forecast partition `y : Ω → Y` achieves expected
profit at least as large as optimizing a single unconditional bid across all days (`law of total
expectation` / Jensen's inequality for `sup`). -/
theorem uncondOptProfit_le_condOptProfit {Ω X Y : Type*} [Fintype Y] [MeasurableSpace Ω]
    {μ : Measure Ω} (B : Finset X) (hB : B.Nonempty) (actualProfit : X → Ω → ℝ)
    (y : Ω → Y) (hy : ∀ k : Y, MeasurableSet {ω | y ω = k})
    (hint : ∀ b ∈ B, Integrable (actualProfit b) μ) :
    B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) ≤
      ∑ k : Y, B.sup' hB (fun b ↦ ∫ ω in {ω | y ω = k}, actualProfit b ω ∂μ) := by
  have hpart : ∀ b ∈ B,
      ∫ ω, actualProfit b ω ∂μ = ∑ k : Y, ∫ ω in {ω | y ω = k}, actualProfit b ω ∂μ := by
    intro b hb
    have hdisj : Pairwise (Function.onFun Disjoint fun k : Y ↦ {ω | y ω = k}) := by
      intro k₁ k₂ hne
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ k : Y, {ω | y ω = k}) = Set.univ := by
      ext ω
      simp
    have hint_on : ∀ k : Y, IntegrableOn (actualProfit b) {ω | y ω = k} μ :=
      fun k ↦ (hint b hb).integrableOn
    have hsum := integral_iUnion_fintype hy hdisj hint_on
    rw [hunion, setIntegral_univ] at hsum
    exact hsum
  rw [Finset.sup'_le_iff]
  intro b hb
  rw [hpart b hb]
  exact Finset.sum_le_sum fun k _ ↦
    Finset.le_sup' (fun b' ↦ ∫ ω in {ω | y ω = k}, actualProfit b' ω ∂μ) hb

/-- **Strict Conditional vs. Unconditional Separation Witness** (`ms.tex` Table 5 & 6): explicit
two-day forecast regime (`Bool`: calm vs. windy day) with two feasible bids (`low` vs. `high`)
where conditional day-ahead bidding achieves strictly higher expected actual profit (`30 > 20`) and
strictly better (less negative) expected PIPG (`0 > -10`) than any unconditional bid. -/
theorem exists_strict_cond_vs_uncond_profit_and_pipg :
    let μ : Measure Bool := ((1 / 2 : ENNReal) • Measure.dirac false) +
      ((1 / 2 : ENNReal) • Measure.dirac true)
    let B : Finset Bool := Finset.univ
    let profit : Bool → Bool → ℝ := fun b ω ↦
      if ω = false then (if b = false then 20 else 0)
      else (if b = true then 40 else 20)
    let perfect : Bool → ℝ := fun ω ↦ if ω = false then 20 else 40
    let condBid : Bool → Bool := fun ω ↦ ω
    IsProbabilityMeasure μ ∧
      (B.sup' Finset.univ_nonempty (fun b ↦ ∫ ω, profit b ω ∂μ)) <
        (∫ ω, profit (condBid ω) ω ∂μ) ∧
      (∀ b : Bool, (∫ ω, pipg (profit b ω) (perfect ω) ∂μ) <
        (∫ ω, pipg (profit (condBid ω) ω) (perfect ω) ∂μ)) := by
  intro μ B profit perfect condBid
  have hprob : IsProbabilityMeasure μ := by
    constructor
    simp only [μ, add_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ, Set.indicator_of_mem,
      Pi.one_apply, mul_one]
    exact ENNReal.add_halves 1
  have hint_fn : ∀ f : Bool → ℝ, ∫ ω, f ω ∂μ = (1 / 2 : ℝ) * f false + (1 / 2 : ℝ) * f true := by
    intro f
    have hd : ∀ a : Bool, Integrable f ((1 / 2 : ENNReal) • Measure.dirac a) :=
      fun a ↦ (integrable_dirac (by simp : ‖f a‖ₑ < ⊤)).smul_measure (by norm_num)
    rw [integral_add_measure (hd false) (hd true), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp
  have hsup_val : B.sup' Finset.univ_nonempty (fun b ↦ ∫ ω, profit b ω ∂μ) ≤ 20 :=
    Finset.sup'_le Finset.univ_nonempty _ fun b _ ↦ by
      rw [hint_fn]; cases b <;> simp [profit] <;> norm_num
  have hcond_val : ∫ ω, profit (condBid ω) ω ∂μ = 30 := by
    rw [hint_fn]; simp [profit, condBid]; norm_num
  have hpipg_cond : ∫ ω, pipg (profit (condBid ω) ω) (perfect ω) ∂μ = 0 := by
    rw [hint_fn]; simp [pipg_def, profit, perfect, condBid]
  refine ⟨hprob, by linarith, fun b ↦ ?_⟩
  rw [hpipg_cond, hint_fn]
  cases b <;> simp [pipg_def, profit, perfect]; norm_num

end ProfitGap

/-! ### 2. Problem `(WP)` SAA Optimism Bias, Monotonicity, & Value-of-Information Bridges -/

section WindProducerBridges

/-- Uniform `nS`-scenario instance of Problem `(WP)` inheriting structural market and storage
parameters from a single-scenario template `base : WindProducerSpec 1 nT nQ` with equal weights
`π_s = 1 / nS` and scenario wind trajectories `prods` (`ms.tex` Table 2, Sections 5.2–5.3). -/
noncomputable def withScenarios {nT nQ : ℕ} (base : WindProducerSpec 1 nT nQ)
    (nS : ℕ) (prods : Fin nS → Fin nT → Fin nQ → ℝ) : WindProducerSpec nS nT nQ :=
  ⟨base.δh, base.δq, base.η, base.price, base.ω, fun _ ↦ 1 / (nS : ℝ),
    base.bidMax, base.rateMax, prods, base.socMax, base.soc0⟩

theorem withScenarios_def {nT nQ : ℕ} (base : WindProducerSpec 1 nT nQ)
    (nS : ℕ) (prods : Fin nS → Fin nT → Fin nQ → ℝ) :
    withScenarios base nS prods =
      ⟨base.δh, base.δq, base.η, base.price, base.ω, fun _ ↦ 1 / (nS : ℝ),
        base.bidMax, base.rateMax, prods, base.socMax, base.soc0⟩ := by
  unfold withScenarios; rfl

@[simp] theorem withScenarios_prob {nT nQ : ℕ} (base : WindProducerSpec 1 nT nQ) (nS : ℕ)
    (prods : Fin nS → Fin nT → Fin nQ → ℝ) :
    (withScenarios base nS prods).prob = fun _ ↦ 1 / (nS : ℝ) := by
  unfold withScenarios; rfl

@[simp] theorem withScenarios_prod {nT nQ : ℕ} (base : WindProducerSpec 1 nT nQ) (nS : ℕ)
    (prods : Fin nS → Fin nT → Fin nQ → ℝ) :
    (withScenarios base nS prods).prod = prods := by
  unfold withScenarios; rfl

/-- `withScenarios` specializes on `paperSpec 1 price prod₀` to `paperSpec nS price prods`. -/
theorem withScenarios_paperSpec (nS : ℕ) (price : Fin 24 → ℝ)
    (prod₀ : Fin 1 → Fin 24 → Fin 4 → ℝ) (prods : Fin nS → Fin 24 → Fin 4 → ℝ) :
    withScenarios (paperSpec 1 price prod₀) nS prods = paperSpec nS price prods := by
  unfold withScenarios; rfl

/-- Physical well-posedness is preserved by `withScenarios` whenever `0 < nS`. -/
theorem isWellPosed_withScenarios {nT nQ : ℕ} {base : WindProducerSpec 1 nT nQ}
    (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    (prods : Fin nS → Fin nT → Fin nQ → ℝ) :
    IsWellPosed (withScenarios base nS prods) where
  δh_pos := hbase.δh_pos
  δq_pos := hbase.δq_pos
  η_pos := hbase.η_pos
  η_lt_one := hbase.η_lt_one
  ω_pos := hbase.ω_pos
  bidMax_nonneg := hbase.bidMax_nonneg
  rateMax_nonneg := hbase.rateMax_nonneg
  soc0_nonneg := hbase.soc0_nonneg
  soc0_le_socMax := hbase.soc0_le_socMax
  prob_nonneg _ := by simp only [withScenarios_prob]; positivity
  sum_prob_eq_one := by
    have hne : (nS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnS.ne'
    simp [Finset.sum_const, nsmul_eq_mul, hne]

@[simp] theorem isFeasibleBid_withScenarios {nT nQ : ℕ} (base : WindProducerSpec 1 nT nQ)
    (nS : ℕ) (prods : Fin nS → Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) :
    IsFeasibleBid (withScenarios base nS prods) bid ↔ IsFeasibleBid base bid := Iff.rfl

/-- Single-scenario optimal recourse profit depends only on structural market and storage
parameters, not on scenario weights or ensemble size. -/
@[simp]
theorem optimalScenarioProfit_withScenarios {nT nQ : ℕ} {base : WindProducerSpec 1 nT nQ}
    (hbase : IsWellPosed base) (nS : ℕ) (prods : Fin nS → Fin nT → Fin nQ → ℝ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) :
    optimalScenarioProfit (withScenarios base nS prods) prod_s bid =
      optimalScenarioProfit base prod_s bid := by
  obtain ⟨y₀, hy₀⟩ := exists_isSecondStageOptimal hbase prod_s bid
  have htr : ∀ y : SecondStagePlan nT nQ,
      IsSecondStageFeasible (withScenarios base nS prods) prod_s bid y ↔
        IsSecondStageFeasible base prod_s bid y := fun y ↦
    ⟨fun h ↦ ⟨h.soc_recurrence, h.soc_terminal, h.shortfall_le_negImb, h.negImb_nonneg,
        h.pIn_nonneg, h.pIn_le_rateMax, h.pOut_nonneg, h.pOut_le_rateMax, h.soc_nonneg,
        h.soc_le_socMax⟩,
     fun h ↦ ⟨h.soc_recurrence, h.soc_terminal, h.shortfall_le_negImb, h.negImb_nonneg,
        h.pIn_nonneg, h.pIn_le_rateMax, h.pOut_nonneg, h.pOut_le_rateMax, h.soc_nonneg,
        h.soc_le_socMax⟩⟩
  have hy₀' : IsSecondStageOptimal (withScenarios base nS prods) prod_s bid y₀ :=
    ⟨(htr y₀).mpr hy₀.1, fun y' hy' ↦ hy₀.2 y' ((htr y').mp hy')⟩
  rw [← hy₀'.scenarioProfit_eq_optimalScenarioProfit, ← hy₀.scenarioProfit_eq_optimalScenarioProfit]
  rfl

/-- For any feasible day-ahead bid, the SAA empirical average of single-scenario optimal recourse
profits over `prods` is bounded above by `optimalObjective (withScenarios base nS prods)`. -/
theorem saa_optimalScenarioProfit_le_optimalObjective {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    (prods : Fin nS → Fin nT → Fin nQ → ℝ) {bid : Fin nT → ℝ} (hbid : IsFeasibleBid base bid) :
    saaMaxObj (fun b p ↦ optimalScenarioProfit base p b) prods bid ≤
      optimalObjective (withScenarios base nS prods) := by
  let spec := withScenarios base nS prods
  have hspec := isWellPosed_withScenarios hbase hnS prods
  obtain ⟨x, hx, _, hx_eq⟩ := exists_isFeasible_objective_eq_expected_optimalScenarioProfit
    hspec ((isFeasibleBid_withScenarios base nS prods bid).mpr hbid)
  obtain ⟨xStar, hxStar⟩ := exists_isOptimal hspec
  have hobj_le : objective spec x ≤ optimalObjective spec :=
    hxStar.objective_eq_optimalObjective ▸ hxStar.2 x hx
  have hsaa_eq : saaMaxObj (fun b p ↦ optimalScenarioProfit base p b) prods bid =
      objective spec x := by
    rw [hx_eq, saaMaxObj_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp [one_div, optimalScenarioProfit_withScenarios hbase]
  exact hsaa_eq.trans_le hobj_le

/-- At any global optimum `x` of `withScenarios base nS prods`, `optimalObjective` equals
the uniform SAA objective of `optimalScenarioProfit` evaluated at `x.bid`. -/
theorem IsOptimal.optimalObjective_withScenarios_eq_saaMaxObj {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    (prods : Fin nS → Fin nT → Fin nQ → ℝ) {x : BiddingPlan nS nT nQ}
    (hx : IsOptimal (withScenarios base nS prods) x) :
    optimalObjective (withScenarios base nS prods) =
      saaMaxObj (fun b p ↦ optimalScenarioProfit base p b) prods x.bid := by
  let spec := withScenarios base nS prods
  have hspec := isWellPosed_withScenarios hbase hnS prods
  have hbid : IsFeasibleBid base x.bid := fun t ↦ ⟨hx.1.bid_nonneg t, hx.1.bid_le_bidMax t⟩
  apply le_antisymm
  · rw [← hx.objective_eq_optimalObjective]
    refine (hx.1.objective_le_expected_optimalScenarioProfit hspec).trans_eq ?_
    rw [saaMaxObj_eq, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      simp [one_div, optimalScenarioProfit_withScenarios hbase]
  · exact saa_optimalScenarioProfit_le_optimalObjective hbase hnS prods hbid

/-- **Pointwise leave-one-out subadditivity on the full continuous compact Problem `(WP)` LP**
(`ms.tex` Section 5.3, Table 6): for `0 < nS`, the `(nS + 1)`-scenario optimal two-stage profit
never exceeds the average of all `nS + 1` leave-one-out `nS`-scenario optimal profits over the
full continuous bid domain `[0, bidMax]^{nT}`. -/
theorem optimalObjective_withScenarios_succ_le_avg_succAbove {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    (prods : Fin (nS + 1) → Fin nT → Fin nQ → ℝ) :
    optimalObjective (withScenarios base (nS + 1) prods) ≤
      ((nS + 1 : ℝ))⁻¹ * ∑ k : Fin (nS + 1),
        optimalObjective (withScenarios base nS (fun i : Fin nS ↦ prods (k.succAbove i))) := by
  obtain ⟨xStar, hxStar⟩ :=
    exists_isOptimal (isWellPosed_withScenarios hbase (Nat.succ_pos nS) prods)
  have hbid : IsFeasibleBid base xStar.bid :=
    fun t ↦ ⟨hxStar.1.bid_nonneg t, hxStar.1.bid_le_bidMax t⟩
  rw [hxStar.optimalObjective_withScenarios_eq_saaMaxObj hbase (Nat.succ_pos nS) prods,
    saaMaxObj_succ_eq_avg_succAbove hnS]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_) (by positivity)
  exact saa_optimalScenarioProfit_le_optimalObjective hbase hnS
    (fun i : Fin nS ↦ prods (k.succAbove i)) hbid

private lemma abs_max_zero_sub_le (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| :=
  abs_sub_le_iff.mpr
    ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 b, abs_nonneg (a - b)])
        (by linarith [le_max_right 0 b, le_abs_self (a - b)])),
     sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left 0 a, abs_nonneg (a - b)])
        (by linarith [le_max_right 0 a, neg_le_abs (a - b)]))⟩

private lemma continuous_of_abs_sub_le_mul_dist {E : Type*} [PseudoMetricSpace E] {f : E → ℝ}
    {L : ℝ} (hL : 0 ≤ L) (hLip : ∀ x y, |f x - f y| ≤ L * dist x y) : Continuous f := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / (L + 1), div_pos hε (by linarith), ?_⟩
  intro y hy
  rw [Real.dist_eq]
  have hL1 : 0 < L + 1 := by linarith
  have hlt : L * (ε / (L + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ hL1]; nlinarith
  exact lt_of_le_of_lt ((hLip y x).trans (mul_le_mul_of_nonneg_left hy.le hL)) hlt

private lemma abs_optimalScenarioProfit_sub_le {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec) (bid : Fin nT → ℝ)
    (p₁ p₂ : Fin nT → Fin nQ → ℝ) :
    |optimalScenarioProfit spec p₁ bid - optimalScenarioProfit spec p₂ bid| ≤
      (∑ t : Fin nT, spec.ω * |spec.price t| * (spec.δq * (nQ : ℝ))) * dist p₁ p₂ := by
  have hhalf : ∀ q₁ q₂ : Fin nT → Fin nQ → ℝ,
      optimalScenarioProfit spec q₁ bid - optimalScenarioProfit spec q₂ bid ≤
        (∑ t : Fin nT, spec.ω * |spec.price t| * (spec.δq * (nQ : ℝ))) * dist q₁ q₂ := by
    intro q₁ q₂
    obtain ⟨y₁, hy₁⟩ := exists_isSecondStageOptimal hspec q₁ bid
    let y₂ : SecondStagePlan nT nQ :=
      ⟨y₁.pIn, y₁.pOut, y₁.soc, fun t ↦ max 0 (shortfall spec q₂ bid y₁.pIn y₁.pOut t)⟩
    have hy₂ : IsSecondStageFeasible spec q₂ bid y₂ :=
      ⟨hy₁.1.soc_recurrence, hy₁.1.soc_terminal, fun _ ↦ le_max_right _ _,
        fun _ ↦ le_max_left _ _, hy₁.1.pIn_nonneg, hy₁.1.pIn_le_rateMax, hy₁.1.pOut_nonneg,
        hy₁.1.pOut_le_rateMax, hy₁.1.soc_nonneg, hy₁.1.soc_le_socMax⟩
    rw [← hy₁.scenarioProfit_eq_optimalScenarioProfit]
    have hle2 := hy₂.scenarioProfit_le_optimalScenarioProfit hspec
    have hdiff : scenarioProfit spec bid y₁ - scenarioProfit spec bid y₂ ≤
        (∑ t : Fin nT, spec.ω * |spec.price t| * (spec.δq * (nQ : ℝ))) * dist q₁ q₂ := by
      simp only [scenarioProfit_def, scenarioPenalty_def, y₂]
      rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_le_sum fun t _ ↦ ?_
      have hcoef : 0 ≤ spec.ω * |spec.price t| := mul_nonneg hspec.ω_pos.le (abs_nonneg _)
      have himb : max 0 (shortfall spec q₁ bid y₁.pIn y₁.pOut t) ≤ y₁.negImb t :=
        max_le (hy₁.1.negImb_nonneg t) (hy₁.1.shortfall_le_negImb t)
      have hsf_eq : shortfall spec q₂ bid y₁.pIn y₁.pOut t -
          shortfall spec q₁ bid y₁.pIn y₁.pOut t = spec.δq * ∑ q : Fin nQ, (q₁ t q - q₂ t q) := by
        simp only [shortfall_def, deliveredEnergy_def]
        rw [sub_sub_sub_cancel_left, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun q _ ↦ by ring
      have hsf_diff : |shortfall spec q₂ bid y₁.pIn y₁.pOut t -
          shortfall spec q₁ bid y₁.pIn y₁.pOut t| ≤ spec.δq * (nQ : ℝ) * dist q₁ q₂ := by
        rw [hsf_eq, abs_mul, abs_of_pos hspec.δq_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hspec.δq_pos.le
        calc |∑ q : Fin nQ, (q₁ t q - q₂ t q)|
          _ ≤ ∑ q : Fin nQ, |q₁ t q - q₂ t q| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _q : Fin nQ, dist q₁ q₂ := Finset.sum_le_sum fun q _ ↦
              ((Real.dist_eq _ _).symm.le.trans (dist_le_pi_dist _ _ _)).trans
                (dist_le_pi_dist _ _ _)
          _ = (nQ : ℝ) * dist q₁ q₂ := by simp
      have hm := (le_abs_self _).trans (abs_max_zero_sub_le
        (shortfall spec q₂ bid y₁.pIn y₁.pOut t) (shortfall spec q₁ bid y₁.pIn y₁.pOut t))
      nlinarith
    linarith
  exact abs_sub_le_iff.mpr ⟨hhalf p₁ p₂, by rw [dist_comm]; exact hhalf p₂ p₁⟩

/-- Continuity of `optimalScenarioProfit` with respect to the realized wind trajectory. -/
theorem continuous_optimalScenarioProfit {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) (bid : Fin nT → ℝ) :
    Continuous (fun prod_s : Fin nT → Fin nQ → ℝ ↦ optimalScenarioProfit spec prod_s bid) :=
  continuous_of_abs_sub_le_mul_dist
    (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg hspec.ω_pos.le (abs_nonneg _))
        (mul_nonneg hspec.δq_pos.le (Nat.cast_nonneg _)))
    (abs_optimalScenarioProfit_sub_le hspec bid)

/-- Continuity of `optimalObjective (withScenarios base nS prods)` in the scenario ensemble. -/
theorem continuous_optimalObjective_withScenarios {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS) :
    Continuous (fun prods : Fin nS → Fin nT → Fin nQ → ℝ ↦
      optimalObjective (withScenarios base nS prods)) := by
  let L : ℝ := ∑ t : Fin nT, base.ω * |base.price t| * (base.δq * (nQ : ℝ))
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg hbase.ω_pos.le (abs_nonneg _))
      (mul_nonneg hbase.δq_pos.le (Nat.cast_nonneg _))
  have hhalf : ∀ p₁ p₂ : Fin nS → Fin nT → Fin nQ → ℝ,
      optimalObjective (withScenarios base nS p₁) -
        optimalObjective (withScenarios base nS p₂) ≤ L * dist p₁ p₂ := by
    intro p₁ p₂
    obtain ⟨x₁, hx₁⟩ := exists_isOptimal (isWellPosed_withScenarios hbase hnS p₁)
    have hbid : IsFeasibleBid base x₁.bid := fun t ↦ ⟨hx₁.1.bid_nonneg t, hx₁.1.bid_le_bidMax t⟩
    rw [hx₁.optimalObjective_withScenarios_eq_saaMaxObj hbase hnS p₁]
    have hle2 := saa_optimalScenarioProfit_le_optimalObjective hbase hnS p₂ hbid
    have hsum_le : ∑ s : Fin nS, (optimalScenarioProfit base (p₁ s) x₁.bid -
        optimalScenarioProfit base (p₂ s) x₁.bid) ≤ ∑ _s : Fin nS, L * dist p₁ p₂ :=
      Finset.sum_le_sum fun s _ ↦
        ((le_abs_self _).trans (abs_optimalScenarioProfit_sub_le hbase x₁.bid (p₁ s) (p₂ s))).trans
          (mul_le_mul_of_nonneg_left (dist_le_pi_dist p₁ p₂ s) hL)
    have hne : (nS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnS.ne'
    have hdiff : saaMaxObj (fun b p ↦ optimalScenarioProfit base p b) p₁ x₁.bid -
        saaMaxObj (fun b p ↦ optimalScenarioProfit base p b) p₂ x₁.bid ≤ L * dist p₁ p₂ := by
      simp only [saaMaxObj_eq, ← mul_sub, ← Finset.sum_sub_distrib]
      calc (nS : ℝ)⁻¹ * ∑ s : Fin nS, _
        _ ≤ (nS : ℝ)⁻¹ * ∑ _s : Fin nS, L * dist p₁ p₂ :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = L * dist p₁ p₂ := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hne]
    linarith
  exact continuous_of_abs_sub_le_mul_dist hL fun p₁ p₂ ↦
    abs_sub_le_iff.mpr ⟨hhalf p₁ p₂, by rw [dist_comm]; exact hhalf p₂ p₁⟩

private lemma dist_pi_zero_le_sum {nT nQ : ℕ} (p : Fin nT → Fin nQ → ℝ) :
    dist p 0 ≤ ∑ t : Fin nT, ∑ q : Fin nQ, |p t q| := by
  have hsum_nn : 0 ≤ ∑ t : Fin nT, ∑ q : Fin nQ, |p t q| :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [dist_pi_le_iff hsum_nn]
  intro t
  rw [dist_pi_le_iff hsum_nn]
  intro q
  simpa only [Pi.zero_apply, Real.dist_eq, sub_zero] using
    (Finset.single_le_sum (f := fun q' ↦ |p t q'|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_univ q)).trans
      (Finset.single_le_sum (f := fun t' ↦ ∑ q' : Fin nQ, |p t' q'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t))

/-- Bochner integrability of `ω ↦ optimalScenarioProfit spec (prodReal ω) bid` from integrability
of the coordinate wind trajectories over a finite measure space. -/
theorem integrable_optimalScenarioProfit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) (bid : Fin nT → ℝ) (prodReal : Ω → Fin nT → Fin nQ → ℝ)
    (hint : ∀ t q, Integrable (fun ω ↦ prodReal ω t q) μ) :
    Integrable (fun ω ↦ optimalScenarioProfit spec (prodReal ω) bid) μ := by
  have hae : AEMeasurable prodReal μ :=
    AEMeasurable.of_eval fun t ↦ AEMeasurable.of_eval fun q ↦ (hint t q).aemeasurable
  have hf_meas := ((continuous_optimalScenarioProfit hspec bid).aemeasurable.comp_aemeasurable
    hae).aestronglyMeasurable
  let L : ℝ := ∑ t : Fin nT, spec.ω * |spec.price t| * (spec.δq * (nQ : ℝ))
  let dom : Ω → ℝ := fun ω ↦
    |optimalScenarioProfit spec 0 bid| + L * ∑ t : Fin nT, ∑ q : Fin nQ, |prodReal ω t q|
  have hdom_int : Integrable dom μ := (integrable_const _).add
    ((integrable_finsetSum Finset.univ fun t _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ (hint t q).abs).const_mul L)
  refine hdom_int.mono' hf_meas (ae_of_all _ fun ω ↦ ?_)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg hspec.ω_pos.le (abs_nonneg _))
      (mul_nonneg hspec.δq_pos.le (Nat.cast_nonneg _))
  have hsub := abs_optimalScenarioProfit_sub_le hspec bid (prodReal ω) 0
  have hdist := mul_le_mul_of_nonneg_left (dist_pi_zero_le_sum (prodReal ω)) hL
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (optimalScenarioProfit spec (prodReal ω) bid)
    (optimalScenarioProfit spec 0 bid)]

private lemma integrable_saaMaxObj {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {F : X → Ξ → ℝ} {ξ : Fin N → Ω → Ξ} (x : X)
    (hint : ∀ i : Fin N, Integrable (fun ω ↦ F x (ξ i ω)) μ) :
    Integrable (fun ω ↦ saaMaxObj F (fun i ↦ ξ i ω) x) μ := by
  have hfun : (fun ω ↦ saaMaxObj F (fun i ↦ ξ i ω) x) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F x (ξ i ω) :=
    funext fun ω ↦ saaMaxObj_eq F (fun i ↦ ξ i ω) x
  rw [hfun]
  exact (integrable_finsetSum Finset.univ fun i _ ↦ hint i).const_mul _

private lemma integral_saaMaxObj_eq {Ω X Ξ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0 < N) {F : X → Ξ → ℝ} {ξ : Fin N → Ω → Ξ} (x : X)
    (hint : ∀ i : Fin N, Integrable (fun ω ↦ F x (ξ i ω)) μ)
    (hmean : ∀ i : Fin N, ∫ ω, F x (ξ i ω) ∂μ = ∫ ω, F x (ξ ⟨0, hN⟩ ω) ∂μ) :
    ∫ ω, saaMaxObj F (fun i ↦ ξ i ω) x ∂μ = ∫ ω, F x (ξ ⟨0, hN⟩ ω) ∂μ := by
  have hfun : (fun ω ↦ saaMaxObj F (fun i ↦ ξ i ω) x) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, F x (ξ i ω) :=
    funext fun ω ↦ saaMaxObj_eq F (fun i ↦ ξ i ω) x
  rw [hfun, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint i]
  simp_rw [hmean, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

/-- Bochner integrability of `ω ↦ optimalObjective (withScenarios base nS (fun j ↦ prods j ω))`
from integrability of the scenario wind trajectories over a finite measure space. -/
theorem integrable_optimalObjective_withScenarios {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    (prods : Fin nS → Ω → Fin nT → Fin nQ → ℝ)
    (hint : ∀ j : Fin nS, ∀ t q, Integrable (fun ω ↦ prods j ω t q) μ) :
    Integrable (fun ω ↦ optimalObjective (withScenarios base nS (fun j ↦ prods j ω))) μ := by
  have hae : AEMeasurable (fun ω (j : Fin nS) ↦ prods j ω) μ := AEMeasurable.of_eval fun j ↦
    AEMeasurable.of_eval fun t ↦ AEMeasurable.of_eval fun q ↦ (hint j t q).aemeasurable
  have hf_meas := ((continuous_optimalObjective_withScenarios hbase hnS).aemeasurable
    |>.comp_aemeasurable hae).aestronglyMeasurable
  let R : ℝ := ∑ t : Fin nT, max 0 (base.price t) * base.bidMax * base.δh
  let low : Ω → ℝ := fun ω ↦
    saaMaxObj (fun b p ↦ optimalScenarioProfit base p b) (fun j ↦ prods j ω) (fun _ ↦ 0)
  have hlow_int : Integrable low μ := integrable_saaMaxObj (fun _ ↦ 0)
    fun j ↦ integrable_optimalScenarioProfit hbase (fun _ ↦ 0) (prods j) (hint j)
  refine (hlow_int.abs.add (integrable_const |R|)).mono' hf_meas (ae_of_all _ fun ω ↦ ?_)
  have hspec := isWellPosed_withScenarios hbase hnS (fun j ↦ prods j ω)
  obtain ⟨xOpt, hxOpt⟩ := exists_isOptimal hspec
  have hup : optimalObjective (withScenarios base nS (fun j ↦ prods j ω)) ≤ R :=
    hxOpt.objective_eq_optimalObjective ▸ objective_le_revenue_upper_bound hspec hxOpt.1
  have hlow : low ω ≤ optimalObjective (withScenarios base nS (fun j ↦ prods j ω)) :=
    saa_optimalScenarioProfit_le_optimalObjective hbase hnS (fun j ↦ prods j ω)
      fun _ ↦ ⟨le_rfl, hbase.bidMax_nonneg⟩
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.add_apply]
  exact ⟨by linarith [neg_abs_le (low ω), abs_nonneg R],
    by linarith [le_abs_self R, abs_nonneg (low ω)]⟩

/-- **Mak–Morton–Wood Sample-Size Monotonicity on the full continuous Problem `(WP)` LP**
(`ms.tex` Section 5.3, Table 6): for `0 < nS` and exchangeable integrable scenario trajectories
`prods : Fin (nS + 1) → Ω → Fin nT → Fin nQ → ℝ` over a finite measure space `(Ω, μ)`,
`E[optimalObjective (nS + 1)] ≤ E[optimalObjective nS]`. -/
theorem integral_optimalObjective_withScenarios_antitone_card {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    {prods : Fin (nS + 1) → Ω → Fin nT → Fin nQ → ℝ}
    (hint : ∀ j : Fin (nS + 1), ∀ t q, Integrable (fun ω ↦ prods j ω t q) μ)
    (hident : ∀ k : Fin (nS + 1),
      IdentDistrib (fun ω (i : Fin nS) ↦ prods (k.succAbove i) ω)
        (fun ω (i : Fin nS) ↦ prods (Fin.succ i) ω) μ μ) :
    ∫ ω, optimalObjective (withScenarios base (nS + 1) (fun j ↦ prods j ω)) ∂μ ≤
      ∫ ω, optimalObjective (withScenarios base nS (fun i ↦ prods (Fin.succ i) ω)) ∂μ := by
  have hint_full := integrable_optimalObjective_withScenarios hbase (Nat.succ_pos nS) prods hint
  have hint_loo : ∀ k : Fin (nS + 1),
      Integrable (fun ω ↦
        optimalObjective (withScenarios base nS (fun i : Fin nS ↦ prods (k.succAbove i) ω))) μ :=
    fun k ↦ integrable_optimalObjective_withScenarios hbase hnS (fun i ↦ prods (k.succAbove i))
      fun i t q ↦ hint (k.succAbove i) t q
  have hmono := integral_mono hint_full
    ((integrable_finsetSum Finset.univ fun k _ ↦ hint_loo k).const_mul ((nS + 1 : ℝ))⁻¹)
    fun ω ↦ optimalObjective_withScenarios_succ_le_avg_succAbove hbase hnS (fun j ↦ prods j ω)
  have hopt_meas := (continuous_optimalObjective_withScenarios hbase hnS).measurable
  have hid_int : ∀ k : Fin (nS + 1),
      ∫ ω, optimalObjective (withScenarios base nS (fun i : Fin nS ↦ prods (k.succAbove i) ω)) ∂μ =
        ∫ ω, optimalObjective (withScenarios base nS (fun i : Fin nS ↦ prods (Fin.succ i) ω)) ∂μ :=
    fun k ↦ ((hident k).comp hopt_meas).integral_eq
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint_loo k] at hmono
  simp_rw [hid_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at hmono
  have hN1 : (nS + 1 : ℝ) ≠ 0 := by positivity
  rwa [← mul_assoc, inv_mul_cancel₀ hN1, one_mul] at hmono

/-- **Mak–Morton–Wood Sample-Size Monotonicity for i.i.d. Problem `(WP)` scenarios** (`ms.tex`
Section 5.3, Table 6): for mutually independent, identically distributed scenario processes
`prods`, `E[optimalObjective (nS + 1)] ≤ E[optimalObjective nS]`. -/
theorem integral_optimalObjective_withScenarios_antitone_card_iid {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    {prods : Fin (nS + 1) → Ω → Fin nT → Fin nQ → ℝ}
    (hindep : iIndepFun prods μ)
    (hident : ∀ j : Fin (nS + 1), IdentDistrib (prods j) (prods 0) μ μ)
    (hint : ∀ j : Fin (nS + 1), ∀ t q, Integrable (fun ω ↦ prods j ω t q) μ) :
    ∫ ω, optimalObjective (withScenarios base (nS + 1) (fun j ↦ prods j ω)) ∂μ ≤
      ∫ ω, optimalObjective (withScenarios base nS (fun i ↦ prods (Fin.succ i) ω)) ∂μ := by
  have hae : ∀ j : Fin (nS + 1), AEMeasurable (prods j) μ := fun j ↦ (hident j).aemeasurable_fst
  have hsub_law : ∀ k : Fin (nS + 1),
      μ.map (fun ω (i : Fin nS) ↦ prods (k.succAbove i) ω) =
        Measure.pi (fun _ : Fin nS ↦ μ.map (prods 0)) := fun k ↦ by
    have hmap_k := (hindep.precomp Fin.succAbove_right_injective).map_fun_eq_pi_map
      (fun i ↦ hae (k.succAbove i))
    have hmarg : (fun i : Fin nS ↦ μ.map (prods (k.succAbove i))) =
        fun _ : Fin nS ↦ μ.map (prods 0) := funext fun i ↦ (hident (k.succAbove i)).map_eq
    rwa [hmarg] at hmap_k
  refine integral_optimalObjective_withScenarios_antitone_card hbase hnS hint fun k ↦ ?_
  refine ⟨AEMeasurable.of_eval fun i ↦ hae (k.succAbove i),
    AEMeasurable.of_eval fun i ↦ hae (Fin.succ i), ?_⟩
  rw [hsub_law k, ← Fin.succAbove_zero, hsub_law 0]

/-- **Mak–Morton–Wood Optimism Bias on the full continuous Problem `(WP)` LP** (`ms.tex` Section
5.3, Table 6 line 604): for `0 < nS` and identically distributed integrable scenario processes
`prods : Fin nS → Ω → Fin nT → Fin nQ → ℝ` over a finite measure space `(Ω, μ)`, the expected
finite-scenario optimal objective equals or exceeds the true two-stage stochastic optimum over all
feasible bids `IsFeasibleBid base bid`. -/
theorem le_integral_optimalObjective_withScenarios {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nT nQ : ℕ}
    {base : WindProducerSpec 1 nT nQ} (hbase : IsWellPosed base) {nS : ℕ} (hnS : 0 < nS)
    {prods : Fin nS → Ω → Fin nT → Fin nQ → ℝ}
    (hint : ∀ j : Fin nS, ∀ t q, Integrable (fun ω ↦ prods j ω t q) μ)
    (hident : ∀ j : Fin nS, IdentDistrib (prods j) (prods ⟨0, hnS⟩) μ μ) :
    (∀ bid : Fin nT → ℝ, IsFeasibleBid base bid →
      ∫ ω, optimalScenarioProfit base (prods ⟨0, hnS⟩ ω) bid ∂μ ≤
        ∫ ω, optimalObjective (withScenarios base nS (fun j ↦ prods j ω)) ∂μ) ∧
    sSup {r : ℝ | ∃ bid : Fin nT → ℝ, IsFeasibleBid base bid ∧
      r = ∫ ω, optimalScenarioProfit base (prods ⟨0, hnS⟩ ω) bid ∂μ} ≤
        ∫ ω, optimalObjective (withScenarios base nS (fun j ↦ prods j ω)) ∂μ := by
  have hint_obj := integrable_optimalObjective_withScenarios hbase hnS prods hint
  have hbid_le : ∀ bid : Fin nT → ℝ, IsFeasibleBid base bid →
      ∫ ω, optimalScenarioProfit base (prods ⟨0, hnS⟩ ω) bid ∂μ ≤
        ∫ ω, optimalObjective (withScenarios base nS (fun j ↦ prods j ω)) ∂μ := by
    intro bid hbid
    have hint_j : ∀ j : Fin nS, Integrable (fun ω ↦ optimalScenarioProfit base (prods j ω) bid) μ :=
      fun j ↦ integrable_optimalScenarioProfit hbase bid (prods j) (hint j)
    have hmean_j : ∀ j : Fin nS,
        ∫ ω, optimalScenarioProfit base (prods j ω) bid ∂μ =
          ∫ ω, optimalScenarioProfit base (prods ⟨0, hnS⟩ ω) bid ∂μ :=
      fun j ↦ ((hident j).comp (continuous_optimalScenarioProfit hbase bid).measurable).integral_eq
    have hsaa_mean := integral_saaMaxObj_eq hnS (F := fun b p ↦ optimalScenarioProfit base p b)
      (ξ := prods) bid hint_j hmean_j
    rw [← hsaa_mean]
    exact integral_mono (integrable_saaMaxObj bid hint_j) hint_obj fun ω ↦
      saa_optimalScenarioProfit_le_optimalObjective hbase hnS (fun j ↦ prods j ω) hbid
  have hne : ({r : ℝ | ∃ bid : Fin nT → ℝ, IsFeasibleBid base bid ∧
      r = ∫ ω, optimalScenarioProfit base (prods ⟨0, hnS⟩ ω) bid ∂μ}).Nonempty :=
    ⟨_, fun _ ↦ 0, fun _ ↦ ⟨le_rfl, hbase.bidMax_nonneg⟩, rfl⟩
  exact ⟨hbid_le, csSup_le hne (by rintro r ⟨bid, hbid, rfl⟩; exact hbid_le bid hbid)⟩

private lemma integrable_perfectForesight_optimalObjective {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (prodReal : Ω → Fin nT → Fin nQ → ℝ)
    (hint_prod : ∀ t q, Integrable (fun ω ↦ prodReal ω t q) μ) :
    Integrable (fun ω ↦ optimalObjective (perfectForesightSpec spec (prodReal ω))) μ := by
  let base : WindProducerSpec 1 nT nQ := ⟨spec.δh, spec.δq, spec.η, spec.price, spec.ω,
    fun _ ↦ 1, spec.bidMax, spec.rateMax, fun _ _ _ ↦ 0, spec.socMax, spec.soc0⟩
  have hbase : IsWellPosed base :=
    ⟨hspec.δh_pos, hspec.δq_pos, hspec.η_pos, hspec.η_lt_one, hspec.ω_pos, hspec.bidMax_nonneg,
      hspec.rateMax_nonneg, hspec.soc0_nonneg, hspec.soc0_le_socMax, fun _ ↦ zero_le_one,
      by simp [base]⟩
  have hpf_eq : ∀ ω, perfectForesightSpec spec (prodReal ω) =
      withScenarios base 1 (fun (_ : Fin 1) ↦ prodReal ω) := fun ω ↦ by
    apply WindProducerSpec.ext <;> first | rfl | (ext _; simp [withScenarios_prob]; rfl)
  have hpf_fun : (fun ω ↦ optimalObjective (perfectForesightSpec spec (prodReal ω))) =
      fun ω ↦ optimalObjective (withScenarios base 1 (fun (_ : Fin 1) ↦ prodReal ω)) :=
    funext fun ω ↦ congrArg optimalObjective (hpf_eq ω)
  rw [hpf_fun]
  exact integrable_optimalObjective_withScenarios hbase Nat.one_pos
    (fun (_ : Fin 1) ω ↦ prodReal ω) (fun _ ↦ hint_prod)

/-- **EVPI and Conditional Value-of-Information Bound for Problem `(WP)`** (`ms.tex` Sections 5.3
and 6, Table 5): specializes `integral_pipg_le_evpi_neg` and `uncondOptProfit_le_condOptProfit`
via `optimalScenarioProfit_le_perfectForesight` directly to actual realized second-stage wind
profits against the perfect-foresight benchmark. -/
theorem windProducer_evpi_and_cond_bound {Ω Y : Type*} [Fintype Y] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (B : Finset (Fin nT → ℝ)) (hB : B.Nonempty) (hB_feas : ∀ b ∈ B, IsFeasibleBid spec b)
    {bHat : Fin nT → ℝ} (hbHat : bHat ∈ B)
    (prodReal : Ω → Fin nT → Fin nQ → ℝ)
    (hint_prod : ∀ t q, Integrable (fun ω ↦ prodReal ω t q) μ)
    (y : Ω → Y) (hy : ∀ k : Y, MeasurableSet {ω | y ω = k}) :
    let actualProfit : (Fin nT → ℝ) → Ω → ℝ :=
      fun b ω ↦ optimalScenarioProfit spec (prodReal ω) b
    let perfectProfit : Ω → ℝ :=
      fun ω ↦ optimalObjective (perfectForesightSpec spec (prodReal ω))
    (∫ ω, pipg (actualProfit bHat ω) (perfectProfit ω) ∂μ) ≤
      B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) - (∫ ω, perfectProfit ω ∂μ) ∧
    B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) - (∫ ω, perfectProfit ω ∂μ) ≤ 0 ∧
    0 ≤ evpi μ (actualProfit bHat) perfectProfit ∧
    B.sup' hB (fun b ↦ ∫ ω, actualProfit b ω ∂μ) ≤
      ∑ k : Y, B.sup' hB (fun b ↦ ∫ ω in {ω | y ω = k}, actualProfit b ω ∂μ) := by
  intro actualProfit perfectProfit
  have hint_act : ∀ b ∈ B, Integrable (actualProfit b) μ :=
    fun b _ ↦ integrable_optimalScenarioProfit hspec b prodReal hint_prod
  have hint_pf : Integrable perfectProfit μ :=
    integrable_perfectForesight_optimalObjective hspec prodReal hint_prod
  have hpf : ∀ b ∈ B, ∀ ω, actualProfit b ω ≤ perfectProfit ω :=
    fun b hb ω ↦ optimalScenarioProfit_le_perfectForesight hspec (prodReal ω) (hB_feas b hb)
  have h1 := integral_pipg_le_evpi_neg B hB actualProfit perfectProfit hbHat hint_act hint_pf hpf
  have h2 := uncondOptProfit_le_condOptProfit B hB actualProfit y hy hint_act
  exact ⟨h1.1, h1.2.1, h1.2.2, h2⟩

/-- **Continuous-Domain EVPI Nonnegativity for Problem `(WP)`** (`ms.tex` Section 5.3, Table 5):
over the full continuous feasible bid space `{bid : Fin nT → ℝ | IsFeasibleBid spec bid}`, for any
non-anticipative feasible bid `bHat`, `E[PIPG] ≤ sup_{IsFeasibleBid} E[actual] - E[perfect] ≤ 0`
and `0 ≤ EVPI`. -/
theorem windProducer_evpi_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    {bHat : Fin nT → ℝ} (hbHat : IsFeasibleBid spec bHat)
    (prodReal : Ω → Fin nT → Fin nQ → ℝ)
    (hint_prod : ∀ t q, Integrable (fun ω ↦ prodReal ω t q) μ) :
    let actualProfit : (Fin nT → ℝ) → Ω → ℝ :=
      fun b ω ↦ optimalScenarioProfit spec (prodReal ω) b
    let perfectProfit : Ω → ℝ :=
      fun ω ↦ optimalObjective (perfectForesightSpec spec (prodReal ω))
    let optUncond : ℝ := sSup {r : ℝ | ∃ b : Fin nT → ℝ, IsFeasibleBid spec b ∧
      r = ∫ ω, actualProfit b ω ∂μ}
    (∫ ω, pipg (actualProfit bHat ω) (perfectProfit ω) ∂μ) ≤
      optUncond - (∫ ω, perfectProfit ω ∂μ) ∧
    optUncond - (∫ ω, perfectProfit ω ∂μ) ≤ 0 ∧
    0 ≤ evpi μ (actualProfit bHat) perfectProfit := by
  intro actualProfit perfectProfit optUncond
  have hint_act : ∀ b : Fin nT → ℝ, Integrable (actualProfit b) μ :=
    fun b ↦ integrable_optimalScenarioProfit hspec b prodReal hint_prod
  have hint_pf : Integrable perfectProfit μ :=
    integrable_perfectForesight_optimalObjective hspec prodReal hint_prod
  have hbdd : BddAbove {r : ℝ | ∃ b : Fin nT → ℝ, IsFeasibleBid spec b ∧
      r = ∫ ω, actualProfit b ω ∂μ} := by
    refine ⟨∫ ω, perfectProfit ω ∂μ, ?_⟩
    rintro r ⟨b, hb, rfl⟩
    exact integral_mono (hint_act b) hint_pf
      (fun ω ↦ optimalScenarioProfit_le_perfectForesight hspec (prodReal ω) hb)
  have hne : ({r : ℝ | ∃ b : Fin nT → ℝ, IsFeasibleBid spec b ∧
      r = ∫ ω, actualProfit b ω ∂μ}).Nonempty :=
    ⟨∫ ω, actualProfit bHat ω ∂μ, bHat, hbHat, rfl⟩
  have hbHat_le_opt : ∫ ω, actualProfit bHat ω ∂μ ≤ optUncond :=
    le_csSup hbdd ⟨bHat, hbHat, rfl⟩
  have hopt_le_pf : optUncond ≤ ∫ ω, perfectProfit ω ∂μ := by
    refine csSup_le hne ?_
    rintro r ⟨b, hb, rfl⟩
    exact integral_mono (hint_act b) hint_pf
      (fun ω ↦ optimalScenarioProfit_le_perfectForesight hspec (prodReal ω) hb)
  have hpipg_eq : ∫ ω, pipg (actualProfit bHat ω) (perfectProfit ω) ∂μ =
      (∫ ω, actualProfit bHat ω ∂μ) - (∫ ω, perfectProfit ω ∂μ) := by
    simp only [pipg_def]
    exact integral_sub (hint_act bHat) hint_pf
  refine ⟨by linarith, by linarith, ?_⟩
  rw [evpi_def]
  linarith

end WindProducerBridges

end Papers.arxiv_2204_02242
