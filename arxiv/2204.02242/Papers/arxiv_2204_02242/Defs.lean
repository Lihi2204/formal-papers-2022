module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eike Cramer, Leonard Paeleke, Alexander
   Mitsos, and Manuel Dahmen, "Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for
   Profitable and Reliable Delivery Commitments by Wind Farm Operators", arXiv:2204.02242 (v2),
   https://arxiv.org/abs/2204.02242. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
   statements, and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for `arXiv:2204.02242v2`

Core data structures, problem specifications, decision plans, objective functions, repaired
feasibility and optimality predicates, unconditional complete recourse, and conditional RealNVP
feedforward conditioner definitions for Eike Cramer, Leonard Paeleke, Alexander Mitsos, and
Manuel Dahmen, *Normalizing Flow-based Day-Ahead Wind Power Scenario Generation for Profitable and
Reliable Delivery Commitments by Wind Farm Operators* (`arXiv:2204.02242v2`).

All declarations live in `namespace Papers.arxiv_2204_02242` and use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2204_02242.WindProducerSpec`, `Papers.arxiv_2204_02242.paperSpec`,
  `Papers.arxiv_2204_02242.IsWellPosed`, `Papers.arxiv_2204_02242.isWellPosed_paperSpec`:
  problem specification (Tables 1–2), exact Table 2 instance, and physical well-posedness.
- `Papers.arxiv_2204_02242.SecondStagePlan`, `Papers.arxiv_2204_02242.BiddingPlan`,
  `Papers.arxiv_2204_02242.prevSoc`, `Papers.arxiv_2204_02242.socDelta`,
  `Papers.arxiv_2204_02242.evolveSoc`, `Papers.arxiv_2204_02242.deliveredEnergy`,
  `Papers.arxiv_2204_02242.shortfall`, `Papers.arxiv_2204_02242.bidRevenue`,
  `Papers.arxiv_2204_02242.scenarioPenalty`, `Papers.arxiv_2204_02242.scenarioProfit`,
  `Papers.arxiv_2204_02242.objective`, `Papers.arxiv_2204_02242.absObjective`:
  decision variables (Table 3), cross-hour SOC recurrence, repaired energy balance, and objectives.
- `Papers.arxiv_2204_02242.IsFeasibleBid`, `Papers.arxiv_2204_02242.feasibleBidSet`,
  `Papers.arxiv_2204_02242.IsSecondStageFeasible`, `Papers.arxiv_2204_02242.IsFeasible`,
  `Papers.arxiv_2204_02242.IsSecondStageOptimal`, `Papers.arxiv_2204_02242.IsOptimal`,
  `Papers.arxiv_2204_02242.feasibleBatterySet`, `Papers.arxiv_2204_02242.idleSecondStage`,
  `Papers.arxiv_2204_02242.idlePlan`,
  `Papers.arxiv_2204_02242.isSecondStageFeasible_idleSecondStage`,
  `Papers.arxiv_2204_02242.isFeasible_idlePlan`, `Papers.arxiv_2204_02242.exists_isFeasible`:
  repaired feasibility, optimality, and unconditional complete recourse.
- `Papers.arxiv_2204_02242.concatPrefixCond`, `Papers.arxiv_2204_02242.concatPrefixCondCLM`,
  `Papers.arxiv_2204_02242.affineLayerCLM`, `Papers.arxiv_2204_02242.multidimTanhCLM`,
  `Papers.arxiv_2204_02242.embedSecondHalf`, `Papers.arxiv_2204_02242.embedSecondHalfCLM`,
  `Papers.arxiv_2204_02242.TwoHiddenLayerCondNet`,
  `Papers.arxiv_2204_02242.TwoHiddenLayerCondNet.toANN`,
  `Papers.arxiv_2204_02242.TwoHiddenLayerCondNet.evalCond`,
  `Papers.arxiv_2204_02242.TwoHiddenLayerCondNet.evalCondDeriv`,
  `Papers.arxiv_2204_02242.PaperConditionerPair`: Supplement Section 2 feedforward ANN
  conditioner architecture.

## Source correspondence

From `ms.tex` and `supplement.tex`:

- `ms.tex` Section 5.1, Eq.  (lines 369–377): `absObjective`.
- `ms.tex` Section 5.1, Problem  (`(WP)`, lines 380–404)
  and Tables 1–3 (, ,
  , lines 409–465): `WindProducerSpec`, `paperSpec`, `SecondStagePlan`,
  `BiddingPlan`, `prevSoc`, `socDelta`, `evolveSoc`, `deliveredEnergy`, `shortfall`, `objective`,
  `IsSecondStageFeasible`, `IsFeasible`, `IsOptimal`.
- `supplement.tex` Section 2 (lines 100, 105): `concatPrefixCond`, `embedSecondHalf`,
  `TwoHiddenLayerCondNet`, `PaperConditionerPair`.

## Formalization notes

- In Problem `(WP)` (`arXiv:2204.02242v2`, `ms.tex` lines 392–394), the imbalance constraint is
  printed with `≤` (`Δ^-_{s,t} ≤ ...`) and places `-(P^{out}_{s,t,q} - P^{in}_{s,t,q})` outside
  `\delta_q \sum_{q \in \mathcal{Q}}` (leaving `q` unbound and omitting `δ_q`; Table 3 also lists
  `Δ^-_{s,t}` in `[MW]` rather than `[MWh]`). `deliveredEnergy`, `shortfall`, and
  `IsSecondStageFeasible` formalize the repaired energy-balance inequality
  `shortfall ≤ negImb`; compiling counterexamples to the printed forms are documented under
  `## Formalization Notes` in `Papers/arxiv_2204_02242/README.md`.
-/

public section

namespace Papers.arxiv_2204_02242

/-! ### Section 1: Specification, Decision Plans, and Objectives -/

/-- Specification of an instance of the two-stage wind producer bidding problem `(WP)`. -/
@[ext]
structure WindProducerSpec (nS nT nQ : ℕ) where
  /-- Trading interval duration `δ_h` (h). -/
  δh : ℝ
  /-- Sub-hourly production interval duration `δ_q` (h). -/
  δq : ℝ
  /-- Battery charging and discharging efficiency `η`. -/
  η : ℝ
  /-- Hourly day-ahead electricity price `λ^D_t` (EUR/MWh). -/
  price : Fin nT → ℝ
  /-- Imbalance penalty factor `ω`. -/
  ω : ℝ
  /-- Scenario probability weights `π_s`. -/
  prob : Fin nS → ℝ
  /-- Maximum day-ahead bid capacity `P^{D,max}` (MW). -/
  bidMax : ℝ
  /-- Maximum battery power rate `P^{max}` (MW). -/
  rateMax : ℝ
  /-- Scenario wind power production `P_{s,t,q}` (MW). -/
  prod : Fin nS → Fin nT → Fin nQ → ℝ
  /-- Maximum battery energy capacity `SOC^{max}` (MWh). -/
  socMax : ℝ
  /-- Initial and cyclic terminal battery state of charge `SOC_0` (MWh). -/
  soc0 : ℝ

/-- Exact case-study parameter instance (`24` hours, `4` quarter-hours per hour). -/
@[expose] noncomputable def paperSpec (nS : ℕ) (price : Fin 24 → ℝ)
    (prod : Fin nS → Fin 24 → Fin 4 → ℝ) : WindProducerSpec nS 24 4 :=
  ⟨1, 1 / 4, 91 / 100, price, 3 / 2, fun _ ↦ 1 / (nS : ℝ), 100, 25 / 2, prod, 25, 25 / 2⟩

@[simp] theorem paperSpec_δh (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).δh = 1 := rfl
@[simp] theorem paperSpec_δq (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).δq = 1 / 4 := rfl
@[simp] theorem paperSpec_η (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).η = 91 / 100 := rfl
@[simp] theorem paperSpec_price (nS : ℕ) (price : Fin 24 → ℝ)
    (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).price = price := rfl
@[simp] theorem paperSpec_ω (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).ω = 3 / 2 := rfl
@[simp] theorem paperSpec_prob (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).prob = fun _ ↦ 1 / (nS : ℝ) := rfl
@[simp] theorem paperSpec_bidMax (nS : ℕ) (price : Fin 24 → ℝ)
    (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).bidMax = 100 := rfl
@[simp] theorem paperSpec_rateMax (nS : ℕ) (price : Fin 24 → ℝ)
    (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).rateMax = 25 / 2 := rfl
@[simp] theorem paperSpec_prod (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).prod = prod := rfl
@[simp] theorem paperSpec_socMax (nS : ℕ) (price : Fin 24 → ℝ)
    (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).socMax = 25 := rfl
@[simp] theorem paperSpec_soc0 (nS : ℕ) (price : Fin 24 → ℝ) (prod : Fin nS → Fin 24 → Fin 4 → ℝ) :
    (paperSpec nS price prod).soc0 = 25 / 2 := rfl

/-- Physical well-posedness conditions for `WindProducerSpec`. -/
structure IsWellPosed {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) : Prop where
  /-- Positive trading interval `δ_h > 0`. -/
  δh_pos : 0 < spec.δh
  /-- Positive production interval `δ_q > 0`. -/
  δq_pos : 0 < spec.δq
  /-- Positive efficiency `η > 0`. -/
  η_pos : 0 < spec.η
  /-- Sub-unit efficiency `η < 1`. -/
  η_lt_one : spec.η < 1
  /-- Positive imbalance penalty factor `ω > 0`. -/
  ω_pos : 0 < spec.ω
  /-- Nonnegative bid capacity. -/
  bidMax_nonneg : 0 ≤ spec.bidMax
  /-- Nonnegative battery power capacity. -/
  rateMax_nonneg : 0 ≤ spec.rateMax
  /-- Nonnegative initial state of charge. -/
  soc0_nonneg : 0 ≤ spec.soc0
  /-- Initial state of charge bounded by `socMax`. -/
  soc0_le_socMax : spec.soc0 ≤ spec.socMax
  /-- Nonnegative scenario probabilities. -/
  prob_nonneg : ∀ s, 0 ≤ spec.prob s
  /-- Scenario probabilities sum to `1`. -/
  sum_prob_eq_one : ∑ s : Fin nS, spec.prob s = 1

/-- Any well-posed specification has `0 < nS`, since scenario probabilities sum to `1`. -/
theorem IsWellPosed.nS_pos {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) : 0 < nS := by
  by_contra h; obtain rfl : nS = 0 := by omega
  have hsum := hspec.sum_prob_eq_one; simp at hsum

/-- `paperSpec` is physically well-posed whenever `0 < nS`. -/
theorem isWellPosed_paperSpec {nS : ℕ} (hnS : 0 < nS) (price : Fin 24 → ℝ)
    (prod : Fin nS → Fin 24 → Fin 4 → ℝ) : IsWellPosed (paperSpec nS price prod) where
  δh_pos := by norm_num
  δq_pos := by norm_num
  η_pos := by norm_num
  η_lt_one := by norm_num
  ω_pos := by norm_num
  bidMax_nonneg := by norm_num
  rateMax_nonneg := by norm_num
  soc0_nonneg := by norm_num
  soc0_le_socMax := by norm_num
  prob_nonneg _ := by simp only [paperSpec_prob]; positivity
  sum_prob_eq_one := by
    simp only [paperSpec_prob]
    have hne : (nS : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finset.sum_const, nsmul_eq_mul, hne]

/-- Second-stage recourse decision variables for a single wind scenario. -/
@[ext]
structure SecondStagePlan (nT nQ : ℕ) where
  /-- Battery charging power rate `P^{in}_{t,q}` (MW). -/
  pIn : Fin nT → Fin nQ → ℝ
  /-- Battery discharging power rate `P^{out}_{t,q}` (MW). -/
  pOut : Fin nT → Fin nQ → ℝ
  /-- Battery state of charge `SOC_{t,q}` (MWh). -/
  soc : Fin nT → Fin nQ → ℝ
  /-- Hourly negative production imbalance `Δ^-_t` (MWh). -/
  negImb : Fin nT → ℝ

/-- Complete decision variables of Problem `(WP)`. -/
@[ext]
structure BiddingPlan (nS nT nQ : ℕ) where
  /-- First-stage day-ahead hourly bid `P^D_t` (MW). -/
  bid : Fin nT → ℝ
  /-- Second-stage battery charging power rate `P^{in}_{s,t,q}` (MW). -/
  pIn : Fin nS → Fin nT → Fin nQ → ℝ
  /-- Second-stage battery discharging power rate `P^{out}_{s,t,q}` (MW). -/
  pOut : Fin nS → Fin nT → Fin nQ → ℝ
  /-- Second-stage battery state of charge `SOC_{s,t,q}` (MWh). -/
  soc : Fin nS → Fin nT → Fin nQ → ℝ
  /-- Second-stage hourly negative production imbalance `Δ^-_{s,t}` (MWh). -/
  negImb : Fin nS → Fin nT → ℝ

/-- Extract the second-stage recourse plan of `x` for scenario `s`. -/
@[expose] def BiddingPlan.scenarioPlan {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ) (s : Fin nS) :
    SecondStagePlan nT nQ := ⟨x.pIn s, x.pOut s, x.soc s, x.negImb s⟩

/-- Assemble a `BiddingPlan` from a first-stage bid and scenario-indexed `SecondStagePlan`s. -/
@[expose] def BiddingPlan.ofStages {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) : BiddingPlan nS nT nQ :=
  ⟨bid, fun s ↦ (stage2 s).pIn, fun s ↦ (stage2 s).pOut,
    fun s ↦ (stage2 s).soc, fun s ↦ (stage2 s).negImb⟩

@[simp] theorem BiddingPlan.scenarioPlan_pIn {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ)
    (s : Fin nS) : (x.scenarioPlan s).pIn = x.pIn s := rfl
@[simp] theorem BiddingPlan.scenarioPlan_pOut {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ)
    (s : Fin nS) : (x.scenarioPlan s).pOut = x.pOut s := rfl
@[simp] theorem BiddingPlan.scenarioPlan_soc {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ)
    (s : Fin nS) : (x.scenarioPlan s).soc = x.soc s := rfl
@[simp] theorem BiddingPlan.scenarioPlan_negImb {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ)
    (s : Fin nS) : (x.scenarioPlan s).negImb = x.negImb s := rfl

@[simp] theorem BiddingPlan.ofStages_bid {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) : (BiddingPlan.ofStages bid stage2).bid = bid := rfl
@[simp] theorem BiddingPlan.ofStages_pIn {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) (s : Fin nS) :
    (BiddingPlan.ofStages bid stage2).pIn s = (stage2 s).pIn := rfl
@[simp] theorem BiddingPlan.ofStages_pOut {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) (s : Fin nS) :
    (BiddingPlan.ofStages bid stage2).pOut s = (stage2 s).pOut := rfl
@[simp] theorem BiddingPlan.ofStages_soc {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) (s : Fin nS) :
    (BiddingPlan.ofStages bid stage2).soc s = (stage2 s).soc := rfl
@[simp] theorem BiddingPlan.ofStages_negImb {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) (s : Fin nS) :
    (BiddingPlan.ofStages bid stage2).negImb s = (stage2 s).negImb := rfl

@[simp]
theorem BiddingPlan.scenarioPlan_ofStages {nS nT nQ : ℕ} (bid : Fin nT → ℝ)
    (stage2 : Fin nS → SecondStagePlan nT nQ) (s : Fin nS) :
    (BiddingPlan.ofStages bid stage2).scenarioPlan s = stage2 s := rfl

@[simp]
theorem BiddingPlan.ofStages_scenarioPlan {nS nT nQ : ℕ} (x : BiddingPlan nS nT nQ) :
    BiddingPlan.ofStages x.bid x.scenarioPlan = x := rfl

/-- Previous battery state of charge entering `(t, q)`, wrapping across hour boundaries to
`soc (t - 1) (nQ - 1)` when `q = 0, t > 0` and returning `soc0` at `(0, 0)`. -/
@[expose] def prevSoc {nT nQ : ℕ} (soc0 : ℝ) (soc : Fin nT → Fin nQ → ℝ)
    (t : Fin nT) (q : Fin nQ) : ℝ :=
  if hq : 0 < q.val then soc t ⟨q.val - 1, by omega⟩
  else if ht : 0 < t.val then soc ⟨t.val - 1, by omega⟩ ⟨nQ - 1, by omega⟩
  else soc0

theorem prevSoc_def {nT nQ : ℕ} (soc0 : ℝ) (soc : Fin nT → Fin nQ → ℝ) (t : Fin nT) (q : Fin nQ) :
    prevSoc soc0 soc t q =
      if hq : 0 < q.val then soc t ⟨q.val - 1, by omega⟩
      else if ht : 0 < t.val then soc ⟨t.val - 1, by omega⟩ ⟨nQ - 1, by omega⟩
      else soc0 := rfl

/-- Net battery state-of-charge increment `η * δ_q * P^{in} - (1 / η) * δ_q * P^{out}`. -/
@[expose] noncomputable def socDelta (η δq pIn pOut : ℝ) : ℝ :=
  η * δq * pIn - (1 / η) * δq * pOut

theorem socDelta_def (η δq pIn pOut : ℝ) :
    socDelta η δq pIn pOut = η * δq * pIn - (1 / η) * δq * pOut := rfl

/-- Closed-form battery state of charge at `(t, q)` obtained by summing `socDelta` from `soc0`
up through chronological index `finProdFinEquiv (t, q)`. -/
@[expose] noncomputable def evolveSoc {nT nQ : ℕ} (η δq soc0 : ℝ)
    (pIn pOut : Fin nT → Fin nQ → ℝ) (t : Fin nT) (q : Fin nQ) : ℝ :=
  soc0 + ∑ k : Fin (nT * nQ) with k ≤ finProdFinEquiv (t, q),
    let p := finProdFinEquiv.symm k; socDelta η δq (pIn p.1 p.2) (pOut p.1 p.2)

theorem evolveSoc_def {nT nQ : ℕ} (η δq soc0 : ℝ)
    (pIn pOut : Fin nT → Fin nQ → ℝ) (t : Fin nT) (q : Fin nQ) :
    evolveSoc η δq soc0 pIn pOut t q =
      soc0 + ∑ k : Fin (nT * nQ) with k ≤ finProdFinEquiv (t, q),
        let p := finProdFinEquiv.symm k; socDelta η δq (pIn p.1 p.2) (pOut p.1 p.2) := rfl

/-- Net electricity energy (MWh) delivered in hour `t`:
`δ_q * ∑ q, (P_{t,q} + P^{out}_{t,q} - P^{in}_{t,q})`. -/
@[expose] def deliveredEnergy {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s pIn_s pOut_s : Fin nT → Fin nQ → ℝ) (t : Fin nT) : ℝ :=
  spec.δq * ∑ q : Fin nQ, (prod_s t q + pOut_s t q - pIn_s t q)

theorem deliveredEnergy_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s pIn_s pOut_s : Fin nT → Fin nQ → ℝ) (t : Fin nT) :
    deliveredEnergy spec prod_s pIn_s pOut_s t =
      spec.δq * ∑ q : Fin nQ, (prod_s t q + pOut_s t q - pIn_s t q) := rfl

/-- Hourly delivery shortfall (MWh): committed energy `δ_h * P^D_t` minus `deliveredEnergy`. -/
@[expose] def shortfall {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ)
    (pIn_s pOut_s : Fin nT → Fin nQ → ℝ) (t : Fin nT) : ℝ :=
  spec.δh * bid t - deliveredEnergy spec prod_s pIn_s pOut_s t

theorem shortfall_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ)
    (pIn_s pOut_s : Fin nT → Fin nQ → ℝ) (t : Fin nT) :
    shortfall spec prod_s bid pIn_s pOut_s t =
      spec.δh * bid t - deliveredEnergy spec prod_s pIn_s pOut_s t := rfl

/-- First-stage day-ahead revenue `∑ t, λ^D_t * P^D_t * δ_h` (EUR). -/
@[expose] def bidRevenue {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) (bid : Fin nT → ℝ) : ℝ :=
  ∑ t : Fin nT, spec.price t * bid t * spec.δh

theorem bidRevenue_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) (bid : Fin nT → ℝ) :
    bidRevenue spec bid = ∑ t : Fin nT, spec.price t * bid t * spec.δh := rfl

/-- Second-stage imbalance penalty `∑ t, ω * |λ^D_t| * Δ^-_t` for a single scenario (EUR). -/
@[expose] def scenarioPenalty {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (negImb : Fin nT → ℝ) : ℝ :=
  ∑ t : Fin nT, spec.ω * |spec.price t| * negImb t

theorem scenarioPenalty_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (negImb : Fin nT → ℝ) :
    scenarioPenalty spec negImb = ∑ t : Fin nT, spec.ω * |spec.price t| * negImb t := rfl

/-- Realized single-scenario profit `bidRevenue - scenarioPenalty` (EUR). -/
@[expose] def scenarioProfit {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid : Fin nT → ℝ) (y : SecondStagePlan nT nQ) : ℝ :=
  bidRevenue spec bid - scenarioPenalty spec y.negImb

theorem scenarioProfit_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid : Fin nT → ℝ) (y : SecondStagePlan nT nQ) :
    scenarioProfit spec bid y = bidRevenue spec bid - scenarioPenalty spec y.negImb := rfl

/-- Linear expected-profit objective of Problem `(WP)`. -/
@[expose] def objective {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : ℝ :=
  ∑ t : Fin nT, (spec.price t * x.bid t * spec.δh -
    spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s * x.negImb s t)

theorem objective_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) :
    objective spec x = ∑ t : Fin nT, (spec.price t * x.bid t * spec.δh -
      spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s * x.negImb s t) := rfl

/-- Nonlinear absolute-imbalance expected-profit objective. -/
@[expose] def absObjective {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid : Fin nT → ℝ) (imb : Fin nS → Fin nT → ℝ) : ℝ :=
  ∑ t : Fin nT, (spec.price t * bid t * spec.δh -
    spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s * |imb s t|)

theorem absObjective_def {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid : Fin nT → ℝ) (imb : Fin nS → Fin nT → ℝ) :
    absObjective spec bid imb = ∑ t : Fin nT, (spec.price t * bid t * spec.δh -
      spec.ω * |spec.price t| * ∑ s : Fin nS, spec.prob s * |imb s t|) := rfl

/-! ### Section 2: Feasibility, Complete Recourse, and Optimality -/

/-- First-stage day-ahead bid feasibility `0 ≤ P^D_t ≤ P^{D,max}` for all `t`. -/
@[expose] def IsFeasibleBid {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid : Fin nT → ℝ) : Prop :=
  ∀ t : Fin nT, 0 ≤ bid t ∧ bid t ≤ spec.bidMax

theorem isFeasibleBid_iff {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) (bid : Fin nT → ℝ) :
    IsFeasibleBid spec bid ↔ ∀ t : Fin nT, 0 ≤ bid t ∧ bid t ≤ spec.bidMax := Iff.rfl

/-- Set of feasible first-stage day-ahead bids. -/
@[expose] def feasibleBidSet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) :
    Set (Fin nT → ℝ) :=
  {bid | IsFeasibleBid spec bid}

@[simp]
theorem mem_feasibleBidSet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) (bid : Fin nT → ℝ) :
    bid ∈ feasibleBidSet spec ↔ IsFeasibleBid spec bid := Iff.rfl

/-- Repaired second-stage feasibility for a single scenario `prod_s` and bid `bid`. -/
structure IsSecondStageFeasible {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) (y : SecondStagePlan nT nQ) : Prop where
  /-- Cross-hour battery state-of-charge transition equation. -/
  soc_recurrence : ∀ t q,
    y.soc t q = prevSoc spec.soc0 y.soc t q + socDelta spec.η spec.δq (y.pIn t q) (y.pOut t q)
  /-- Cyclic terminal state-of-charge condition `SOC_{last} = SOC_0`. -/
  soc_terminal : ∀ (ht : 0 < nT) (hq : 0 < nQ),
    y.soc ⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩ = spec.soc0
  /-- Repaired hourly imbalance lower bound `shortfall ≤ Δ^-_t`. -/
  shortfall_le_negImb : ∀ t, shortfall spec prod_s bid y.pIn y.pOut t ≤ y.negImb t
  /-- Nonnegativity `0 ≤ Δ^-_t`. -/
  negImb_nonneg : ∀ t, 0 ≤ y.negImb t
  /-- Nonnegativity `0 ≤ P^{in}_{t,q}`. -/
  pIn_nonneg : ∀ t q, 0 ≤ y.pIn t q
  /-- Upper bound `P^{in}_{t,q} ≤ P^{max}`. -/
  pIn_le_rateMax : ∀ t q, y.pIn t q ≤ spec.rateMax
  /-- Nonnegativity `0 ≤ P^{out}_{t,q}`. -/
  pOut_nonneg : ∀ t q, 0 ≤ y.pOut t q
  /-- Upper bound `P^{out}_{t,q} ≤ P^{max}`. -/
  pOut_le_rateMax : ∀ t q, y.pOut t q ≤ spec.rateMax
  /-- Nonnegativity `0 ≤ SOC_{t,q}`. -/
  soc_nonneg : ∀ t q, 0 ≤ y.soc t q
  /-- Upper bound `SOC_{t,q} ≤ SOC^{max}`. -/
  soc_le_socMax : ∀ t q, y.soc t q ≤ spec.socMax

/-- Repaired feasibility predicate for a complete two-stage plan `x` in Problem `(WP)`. -/
structure IsFeasible {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : Prop where
  /-- Nonnegativity of day-ahead bids `0 ≤ P^D_t`. -/
  bid_nonneg : ∀ t, 0 ≤ x.bid t
  /-- Capacity upper bound `P^D_t ≤ P^{D,max}`. -/
  bid_le_bidMax : ∀ t, x.bid t ≤ spec.bidMax
  /-- Second-stage feasibility in every scenario `s`. -/
  stage2 : ∀ s, IsSecondStageFeasible spec (spec.prod s) x.bid (x.scenarioPlan s)

/-- Global optimality of a second-stage recourse plan `y` for `(prod_s, bid)`. -/
@[expose] def IsSecondStageOptimal {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) (y : SecondStagePlan nT nQ) : Prop :=
  IsSecondStageFeasible spec prod_s bid y ∧
    ∀ y', IsSecondStageFeasible spec prod_s bid y' →
      scenarioProfit spec bid y' ≤ scenarioProfit spec bid y

/-- Global optimality of a two-stage bidding plan `x` for Problem `(WP)`. -/
@[expose] def IsOptimal {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (x : BiddingPlan nS nT nQ) : Prop :=
  IsFeasible spec x ∧ ∀ x', IsFeasible spec x' → objective spec x' ≤ objective spec x

/-- Reduced feasible set of single-scenario battery charging/discharging trajectories. -/
@[expose] def feasibleBatterySet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ) :
    Set ((Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)) :=
  {u | (∀ t q, 0 ≤ u.1 t q ∧ u.1 t q ≤ spec.rateMax) ∧
    (∀ t q, 0 ≤ u.2 t q ∧ u.2 t q ≤ spec.rateMax) ∧
    (∀ t q, 0 ≤ evolveSoc spec.η spec.δq spec.soc0 u.1 u.2 t q ∧
      evolveSoc spec.η spec.δq spec.soc0 u.1 u.2 t q ≤ spec.socMax) ∧
    (∀ (ht : 0 < nT) (hq : 0 < nQ),
      evolveSoc spec.η spec.δq spec.soc0 u.1 u.2
        ⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩ = spec.soc0)}

theorem mem_feasibleBatterySet {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (u : (Fin nT → Fin nQ → ℝ) × (Fin nT → Fin nQ → ℝ)) :
    u ∈ feasibleBatterySet spec ↔
      (∀ t q, 0 ≤ u.1 t q ∧ u.1 t q ≤ spec.rateMax) ∧
      (∀ t q, 0 ≤ u.2 t q ∧ u.2 t q ≤ spec.rateMax) ∧
      (∀ t q, 0 ≤ evolveSoc spec.η spec.δq spec.soc0 u.1 u.2 t q ∧
        evolveSoc spec.η spec.δq spec.soc0 u.1 u.2 t q ≤ spec.socMax) ∧
      (∀ (ht : 0 < nT) (hq : 0 < nQ),
        evolveSoc spec.η spec.δq spec.soc0 u.1 u.2
          ⟨nT - 1, Nat.sub_lt ht Nat.one_pos⟩ ⟨nQ - 1, Nat.sub_lt hq Nat.one_pos⟩ = spec.soc0) :=
  Iff.rfl

/-- Idle-storage second-stage recourse plan with `pIn = 0`, `pOut = 0`, `soc = soc0`, and tight
negative imbalance `max 0 shortfall`. -/
@[expose] noncomputable def idleSecondStage {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) : SecondStagePlan nT nQ :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ spec.soc0,
    fun t ↦ max 0 (shortfall spec prod_s bid (fun _ _ ↦ 0) (fun _ _ ↦ 0) t)⟩

/-- Full two-stage idle-storage plan pairing `bid` with `idleSecondStage` in every scenario. -/
@[expose] noncomputable def idlePlan {nS nT nQ : ℕ} (spec : WindProducerSpec nS nT nQ)
    (bid : Fin nT → ℝ) : BiddingPlan nS nT nQ :=
  BiddingPlan.ofStages bid (fun s ↦ idleSecondStage spec (spec.prod s) bid)

/-- Unconditional complete recourse: `idleSecondStage` is feasible for every `(prod_s, bid)`. -/
theorem isSecondStageFeasible_idleSecondStage {nS nT nQ : ℕ}
    {spec : WindProducerSpec nS nT nQ} (hspec : IsWellPosed spec)
    (prod_s : Fin nT → Fin nQ → ℝ) (bid : Fin nT → ℝ) :
    IsSecondStageFeasible spec prod_s bid (idleSecondStage spec prod_s bid) :=
  ⟨fun _ _ ↦ by simp only [idleSecondStage, prevSoc, socDelta]; split_ifs <;> ring,
    fun _ _ ↦ rfl, fun _ ↦ le_max_right _ _, fun _ ↦ le_max_left _ _,
    fun _ _ ↦ le_rfl, fun _ _ ↦ hspec.rateMax_nonneg, fun _ _ ↦ le_rfl,
    fun _ _ ↦ hspec.rateMax_nonneg, fun _ _ ↦ hspec.soc0_nonneg, fun _ _ ↦ hspec.soc0_le_socMax⟩

/-- Relatively complete recourse: every feasible first-stage bid extends via `idlePlan`. -/
theorem isFeasible_idlePlan {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) {bid : Fin nT → ℝ} (hbid : IsFeasibleBid spec bid) :
    IsFeasible spec (idlePlan spec bid) :=
  ⟨fun t ↦ (hbid t).1, fun t ↦ (hbid t).2,
    fun s ↦ isSecondStageFeasible_idleSecondStage hspec (spec.prod s) bid⟩

/-- Every well-posed instance of Problem `(WP)` has a nonempty feasible set. -/
theorem exists_isFeasible {nS nT nQ : ℕ} {spec : WindProducerSpec nS nT nQ}
    (hspec : IsWellPosed spec) : ∃ x : BiddingPlan nS nT nQ, IsFeasible spec x :=
  ⟨idlePlan spec (fun _ ↦ 0), isFeasible_idlePlan hspec (fun _ ↦ ⟨le_rfl, hspec.bidMax_nonneg⟩)⟩

/-! ### Section 3: Conditional RealNVP Feedforward Conditioner Definitions -/

/-- Concatenation of the first `h` coordinates of `z : Fin (2 * h) → ℝ` with conditional input
`y : Fin m → ℝ`, forming the `(h + m)`-dimensional conditioner network input (`supplement.tex`
lines 100, 105). -/
@[expose] def concatPrefixCond {h m : ℕ} (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ)
    (k : Fin (h + m)) : ℝ :=
  if hk : k.val < h then z ⟨k.val, by omega⟩ else y ⟨k.val - h, by omega⟩

theorem concatPrefixCond_def {h m : ℕ} (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) :
    concatPrefixCond z y = fun k : Fin (h + m) ↦
      if hk : k.val < h then z ⟨k.val, by omega⟩ else y ⟨k.val - h, by omega⟩ := rfl

theorem concatPrefixCond_apply {h m : ℕ} (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ)
    (k : Fin (h + m)) :
    concatPrefixCond z y k =
      if hk : k.val < h then z ⟨k.val, by omega⟩ else y ⟨k.val - h, by omega⟩ := rfl

/-- Continuous linear derivative of `z ↦ concatPrefixCond z y` with respect to `z`. -/
@[expose] def concatPrefixCondCLM (h m : ℕ) : (Fin (2 * h) → ℝ) →L[ℝ] (Fin (h + m) → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin (h + m) ↦
    if hk : k.val < h then
      ContinuousLinearMap.proj (R := ℝ) (⟨k.val, by omega⟩ : Fin (2 * h))
    else 0

theorem concatPrefixCondCLM_apply (h m : ℕ) (v : Fin (2 * h) → ℝ) (k : Fin (h + m)) :
    concatPrefixCondCLM h m v k =
      if hk : k.val < h then v ⟨k.val, by omega⟩ else 0 := by
  dsimp only [concatPrefixCondCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Continuous linear map corresponding to multiplication by `L.weight`. -/
@[expose] noncomputable def affineLayerCLM {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    (Fin m → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' L.weight)

theorem affineLayerCLM_def {m n : ℕ} (L : NeuralNetwork.AffineLayer m n) :
    affineLayerCLM L = LinearMap.toContinuousLinearMap (Matrix.toLin' L.weight) := rfl

/-- Diagonal continuous linear map multiplying coordinate `i` by `(1 - Real.tanh (x i) ^ 2)`. -/
@[expose] noncomputable def multidimTanhCLM {d : ℕ} (x : Fin d → ℝ) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin d ↦
    (1 - Real.tanh (x i) ^ 2) • ContinuousLinearMap.proj (R := ℝ) i

theorem multidimTanhCLM_apply {d : ℕ} (x v : Fin d → ℝ) (i : Fin d) :
    multidimTanhCLM x v i = (1 - Real.tanh (x i) ^ 2) * v i := rfl

/-- Zero-prefix embedding of an `h`-dimensional conditioner output onto coordinates
`h .. 2 * h - 1` of `Fin (2 * h) → ℝ`. -/
@[expose] def embedSecondHalf {h : ℕ} (v : Fin h → ℝ) (i : Fin (2 * h)) : ℝ :=
  if hi : h ≤ i.val then v ⟨i.val - h, by omega⟩ else 0

theorem embedSecondHalf_def {h : ℕ} (v : Fin h → ℝ) :
    embedSecondHalf v = fun i : Fin (2 * h) ↦
      if hi : h ≤ i.val then v ⟨i.val - h, by omega⟩ else 0 := rfl

theorem embedSecondHalf_apply {h : ℕ} (v : Fin h → ℝ) (i : Fin (2 * h)) :
    embedSecondHalf v i = if hi : h ≤ i.val then v ⟨i.val - h, by omega⟩ else 0 := rfl

/-- Continuous linear map form of `embedSecondHalf`. -/
@[expose] def embedSecondHalfCLM (h : ℕ) : (Fin h → ℝ) →L[ℝ] (Fin (2 * h) → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin (2 * h) ↦
    if hi : h ≤ i.val then
      ContinuousLinearMap.proj (R := ℝ) (⟨i.val - h, by omega⟩ : Fin h)
    else 0

theorem embedSecondHalfCLM_apply (h : ℕ) (v : Fin h → ℝ) (i : Fin (2 * h)) :
    embedSecondHalfCLM h v i = if hi : h ≤ i.val then v ⟨i.val - h, by omega⟩ else 0 := by
  dsimp only [embedSecondHalfCLM, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- Fully connected feedforward neural network conditioner with 2 hidden layers of width `w`,
accepting `h` latent prefix inputs plus `m` conditional inputs and outputting `h` parameters
(`supplement.tex` line 105: `h = 9, m = 24, w = 9`). -/
@[ext]
structure TwoHiddenLayerCondNet (h m w : ℕ) where
  /-- Input-to-first-hidden affine layer `ℝ^{h + m} → ℝ^w`. -/
  layer1 : NeuralNetwork.AffineLayer (h + m) w
  /-- First-to-second-hidden affine layer `ℝ^w → ℝ^w`. -/
  layer2 : NeuralNetwork.AffineLayer w w
  /-- Second-hidden-to-output affine layer `ℝ^w → ℝ^h`. -/
  layer3 : NeuralNetwork.AffineLayer w h

/-- Underlying bundled `NeuralNetwork.ANN` of a `TwoHiddenLayerCondNet h m w`. -/
@[expose] def TwoHiddenLayerCondNet.toANN {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w) :
    NeuralNetwork.ANN :=
  ⟨h + m, h, NeuralNetwork.ANNChain.cons net.layer1
    (NeuralNetwork.ANNChain.cons net.layer2 (NeuralNetwork.ANNChain.single net.layer3))⟩

theorem TwoHiddenLayerCondNet.toANN_def {h m w : ℕ} (net : TwoHiddenLayerCondNet h m w) :
    net.toANN = ⟨h + m, h, NeuralNetwork.ANNChain.cons net.layer1
      (NeuralNetwork.ANNChain.cons net.layer2 (NeuralNetwork.ANNChain.single net.layer3))⟩ := rfl

/-- Conditioner map `(Fin (2 * h) → ℝ) → (Fin m → ℝ) → (Fin (2 * h) → ℝ)` realized by `net.toANN`
with `Real.tanh` chosen as a concrete smooth hidden activation (since `supplement.tex` line 105
specifies 2 hidden layers of 9 neurons without fixing a particular smooth activation), placed on
coordinates `h .. 2 * h - 1`. -/
@[expose] noncomputable def TwoHiddenLayerCondNet.evalCond {h m w : ℕ}
    (net : TwoHiddenLayerCondNet h m w) (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) : Fin (2 * h) → ℝ :=
  embedSecondHalf (net.toANN.realize Real.tanh (concatPrefixCond z y))

theorem TwoHiddenLayerCondNet.evalCond_def {h m w : ℕ}
    (net : TwoHiddenLayerCondNet h m w) (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) :
    net.evalCond z y = embedSecondHalf (net.toANN.realize Real.tanh (concatPrefixCond z y)) := rfl

/-- Explicit chain-rule Fréchet derivative of `z ↦ net.evalCond z y` at `z`. -/
@[expose] noncomputable def TwoHiddenLayerCondNet.evalCondDeriv {h m w : ℕ}
    (net : TwoHiddenLayerCondNet h m w) (z : Fin (2 * h) → ℝ) (y : Fin m → ℝ) :
    (Fin (2 * h) → ℝ) →L[ℝ] (Fin (2 * h) → ℝ) :=
  let u₀ := concatPrefixCond z y
  let a₁ := net.layer1.eval u₀
  let u₁ := NeuralNetwork.multidimAct Real.tanh a₁
  let a₂ := net.layer2.eval u₁
  (embedSecondHalfCLM h).comp
    ((affineLayerCLM net.layer3).comp
      ((multidimTanhCLM a₂).comp
        ((affineLayerCLM net.layer2).comp
          ((multidimTanhCLM a₁).comp
            ((affineLayerCLM net.layer1).comp (concatPrefixCondCLM h m))))))

/-- Scale-and-translation pair `(s, t)` of `[33, 9, 9, 9]` feedforward `ANN` conditioners for one
coupling layer of the Supplement Section 2 PCA-18 RealNVP model (`supplement.tex` line 105). -/
@[ext]
structure PaperConditionerPair where
  /-- Scale conditioner network `[33, 9, 9, 9]`. -/
  scaleNet : TwoHiddenLayerCondNet 9 24 9
  /-- Translation conditioner network `[33, 9, 9, 9]`. -/
  shiftNet : TwoHiddenLayerCondNet 9 24 9

end Papers.arxiv_2204_02242
