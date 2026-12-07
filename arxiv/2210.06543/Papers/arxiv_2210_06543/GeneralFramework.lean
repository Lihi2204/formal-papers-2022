module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Letif Mones, Sean Lovett, "A General
   Stochastic Optimization Framework for Convergence Bidding", arXiv:2210.06543,
   https://arxiv.org/abs/2210.06543. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_06543.BidCurves
public import PaperLib.Probability.Decision.RiskMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic

/-!
# General Stochastic Optimization Framework for Convergence Bidding

Formalization of the general price-based stochastic optimization framework (VP-model), its
OPF-coupled bilevel market-clearing formulation, an exact convex economic-dispatch clearing
equilibrium instantiation with price-impact and price-taker regimes, and the revenue /
mean-Expected Shortfall specializations from Mones and Lovett,
"A General Stochastic Optimization Framework for Convergence Bidding" (`arXiv:2210.06543v4`).

## Main declarations

- **Joint price space and cleared revenue**: `PricePairSpace`, `bidClearedRevenue`,
  `bidClearedRevenue_def`, `bidClearedRevenue_apply`, `measurable_bidClearedRevenue`,
  `bidClearedRevenue_zero_vol`.
- **General stochastic optimization problem (Eq. (1))**: `GeneralSO`, `IsFeasibleGeneralSO`,
  `isFeasibleGeneralSO_def`, `isFeasibleGeneralSO_iff`, `generalSOVal`, `generalSOVal_def`,
  `le_generalSOVal_of_feasible`.
- **OPF-coupled bilevel market clearing (Eq. (2))**: `OPFMarketClearing`, `ExogenousMarketState`,
  `opfInducedPrices`, `opfPriceDist`, `IsFeasibleOPFSO`, `opfSOVal`, `opfInducedGeneralSO`,
  `isFeasibleOPFSO_iff_isFeasibleGeneralSO`,
  `isFeasibleOPFSO_iff_isFeasibleGeneralSO_of_priceLawInvariant`,
  `opfSOVal_eq_generalSOVal_of_priceLawInvariant`, `opfSOVal_eq_generalSOVal_of_ae_priceTaker`,
  `opfSOVal_eq_generalSOVal_of_priceTaker`, `opfInducedPrices_integral_eq`,
  `opfInducedPrices_rvExpectedShortfall_eq`.
- **Convex economic-dispatch clearing equilibrium**: `nodalDispatchCost`,
  `IsNodalDispatchEquilibrium`, `isNodalDispatchEquilibrium_minimizes`, `solveNodalDispatch`,
  `sampleDispatchOPFClearing2`, `sampleDispatchOPFClearing2_optimal`,
  `sampleDispatchOPFClearing2_priceImpact`, `sampleDispatchOPFClearing2_outOfMoney_priceTaker`,
  `sampleDispatchOPFClearing2_outOfMoney_opfSOVal_eq`.
- **Revenue stochastic optimization and mean-Expected Shortfall (Eqs. (4)–(5))**:
  `returnGeneralSO`, `isFeasibleGeneralSO_returnGeneralSO_iff`, `tradeoffReturnGeneralSO`,
  `minRiskReturnGeneralSO`, `returnESSOExpectedRev`, `IsFeasibleReturnESSO`,
  `returnESSOGeneralSO`, `isFeasibleReturnESSO_iff_isFeasibleGeneralSO`, `returnESSOVal`,
  `returnESSOVal_eq_generalSOVal`, `samplePriceMeasure2`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2210.06543v4`), Section II-B: `PricePairSpace`,
`bidClearedRevenue` (Eq. (3)), `GeneralSO` and
`IsFeasibleGeneralSO` (Eq. (1)), `OPFMarketClearing` and `IsFeasibleOPFSO` (Eq. (2)),
`returnGeneralSO` (Eq. (4)), `tradeoffReturnGeneralSO`, `minRiskReturnGeneralSO`, and
`IsFeasibleReturnESSO` / `returnESSOVal` (Eq. (5)).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2210_06543

/-! ### Joint Price Space and Bid Cleared Revenue -/

/-- Joint space of nodal spread prices `Δ ∈ ℝ^N` and day-ahead LMPs `λ ∈ ℝ^N` for an `N`-node
electricity market. -/
abbrev PricePairSpace (N : ℕ) : Type :=
  EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)

/-- Cleared financial revenue of convergence bid `b` at a joint price realization `ω = (Δ, λ)` in
`PricePairSpace N`. -/
noncomputable def bidClearedRevenue {S N : ℕ} (b : ConvergenceBid S N)
    (ω : PricePairSpace N) : ℝ :=
  clearedRevenue b ω.1.ofLp ω.2.ofLp

/-- Definitional equality for `bidClearedRevenue`. -/
theorem bidClearedRevenue_def {S N : ℕ} (b : ConvergenceBid S N) (ω : PricePairSpace N) :
    bidClearedRevenue b ω = clearedRevenue b ω.1.ofLp ω.2.ofLp :=
  by rfl

/-- Pointwise evaluation formula for `bidClearedRevenue`. -/
@[simp, grind =]
theorem bidClearedRevenue_apply {S N : ℕ} (b : ConvergenceBid S N) (ω : PricePairSpace N) :
    bidClearedRevenue b ω = clearedRevenue b ω.1.ofLp ω.2.ofLp :=
  by rfl

/-- For every convergence bid `b`, `bidClearedRevenue b` is Borel measurable on
`PricePairSpace N`. -/
theorem measurable_bidClearedRevenue {S N : ℕ} (b : ConvergenceBid S N) :
    Measurable (bidClearedRevenue b) := by
  have hEq : bidClearedRevenue b = fun ω : PricePairSpace N ↦
      ∑ n : Fin N, ∑ s : Fin S,
        ((if b.supplyPrice s n ≤ ω.2.ofLp n then b.supplyVol s n else 0) +
          (if ω.2.ofLp n ≤ b.demandPrice s n then b.demandVol s n else 0)) *
          ω.1.ofLp n := by
    ext ω
    rw [bidClearedRevenue_apply, clearedRevenue_eq_sum_nodes_segments]
  rw [hEq]
  refine Finset.measurable_sum Finset.univ fun n _ ↦ Finset.measurable_sum Finset.univ fun s _ ↦ ?_
  have h1 : Measurable (fun ω : PricePairSpace N ↦ ω.1.ofLp n) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_fst).measurable
  have h2 : Measurable (fun ω : PricePairSpace N ↦ ω.2.ofLp n) :=
    ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) n).comp continuous_snd).measurable
  have hSup : Measurable (fun ω : PricePairSpace N ↦
      if b.supplyPrice s n ≤ ω.2.ofLp n then b.supplyVol s n else 0) :=
    Measurable.ite (measurableSet_le measurable_const h2) measurable_const measurable_const
  have hDem : Measurable (fun ω : PricePairSpace N ↦
      if ω.2.ofLp n ≤ b.demandPrice s n then b.demandVol s n else 0) :=
    Measurable.ite (measurableSet_le h2 measurable_const) measurable_const measurable_const
  exact (hSup.add hDem).mul h1

/-- A bid with identically zero volumes earns zero cleared revenue on `PricePairSpace N`. -/
theorem bidClearedRevenue_zero_vol {S N : ℕ} {b : ConvergenceBid S N}
    (hSup : ∀ s n, b.supplyVol s n = 0) (hDem : ∀ s n, b.demandVol s n = 0)
    (ω : PricePairSpace N) :
    bidClearedRevenue b ω = 0 := by
  rw [bidClearedRevenue_apply, clearedRevenue_zero_vol hSup hDem]

/-! ### General Stochastic Optimization Problem (Eq. 1) -/

/-- General price-based stochastic optimization problem for convergence bidding across `S` segments
and `N` nodes with explicit joint price distribution `priceDist = p(Δ, λ)`: maximize
`objFunctional priceDist (fun ω ↦ phi ω b)` subject to
`riskFunctional priceDist (fun ω ↦ psi ω b) ≤ 0`, `(b.supplyVol, b.demandVol) ∈ volSet`, and
`(b.supplyPrice, b.demandPrice) ∈ priceSet`. -/
@[ext]
structure GeneralSO (S N : ℕ) where
  /-- Joint distribution `p(Δ, λ)` of spread and day-ahead prices. -/
  priceDist : Measure (PricePairSpace N)
  /-- Statistical objective functional `F_{p(Δ, λ)}`. -/
  objFunctional : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ
  /-- Statistical risk functional `G_{p(Δ, λ)}`. -/
  riskFunctional : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ
  /-- Objective utility function `φ(Δ, λ, b)`. -/
  phi : PricePairSpace N → ConvergenceBid S N → ℝ
  /-- Risk-constraint utility function `ψ(Δ, λ, b)`. -/
  psi : PricePairSpace N → ConvergenceBid S N → ℝ
  /-- Feasible set `W` of supply and demand bid volumes. -/
  volSet : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))
  /-- Feasible set `P` of supply and demand bid prices. -/
  priceSet : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))

/-- Feasibility predicate for a convergence bid `b` in `GeneralSO S N`. -/
def IsFeasibleGeneralSO {S N : ℕ} (prob : GeneralSO S N) (b : ConvergenceBid S N) : Prop :=
  prob.riskFunctional prob.priceDist (fun ω ↦ prob.psi ω b) ≤ 0 ∧
    (b.supplyVol, b.demandVol) ∈ prob.volSet ∧
    (b.supplyPrice, b.demandPrice) ∈ prob.priceSet

/-- Definitional equality for `IsFeasibleGeneralSO`. -/
theorem isFeasibleGeneralSO_def {S N : ℕ} (prob : GeneralSO S N) (b : ConvergenceBid S N) :
    IsFeasibleGeneralSO prob b ↔
      prob.riskFunctional prob.priceDist (fun ω ↦ prob.psi ω b) ≤ 0 ∧
        (b.supplyVol, b.demandVol) ∈ prob.volSet ∧
        (b.supplyPrice, b.demandPrice) ∈ prob.priceSet :=
  by rfl

/-- Equivalence characterization of `IsFeasibleGeneralSO`. -/
@[grind =]
theorem isFeasibleGeneralSO_iff {S N : ℕ} (prob : GeneralSO S N) (b : ConvergenceBid S N) :
    IsFeasibleGeneralSO prob b ↔
      prob.riskFunctional prob.priceDist (fun ω ↦ prob.psi ω b) ≤ 0 ∧
        (b.supplyVol, b.demandVol) ∈ prob.volSet ∧
        (b.supplyPrice, b.demandPrice) ∈ prob.priceSet :=
  by rfl

/-- Optimal objective value of `prob : GeneralSO S N` over its feasible convergence bids. -/
noncomputable def generalSOVal {S N : ℕ} (prob : GeneralSO S N) : ℝ :=
  sSup ((fun b ↦ prob.objFunctional prob.priceDist (fun ω ↦ prob.phi ω b)) ''
    {b | IsFeasibleGeneralSO prob b})

/-- Definitional equality for `generalSOVal`. -/
theorem generalSOVal_def {S N : ℕ} (prob : GeneralSO S N) :
    generalSOVal prob =
      sSup ((fun b ↦ prob.objFunctional prob.priceDist (fun ω ↦ prob.phi ω b)) ''
        {b | IsFeasibleGeneralSO prob b}) :=
  by rfl

/-- Any feasible bid `b` has objective value bounded above by `generalSOVal prob` whenever the
feasible objective image is bounded above. -/
theorem le_generalSOVal_of_feasible {S N : ℕ} {prob : GeneralSO S N} {b : ConvergenceBid S N}
    (hb : IsFeasibleGeneralSO prob b)
    (hbdd : BddAbove ((fun b' ↦ prob.objFunctional prob.priceDist (fun ω ↦ prob.phi ω b')) ''
      {b' | IsFeasibleGeneralSO prob b'})) :
    prob.objFunctional prob.priceDist (fun ω ↦ prob.phi ω b) ≤ generalSOVal prob :=
  le_csSup hbdd ⟨b, hb, rfl⟩

/-! ### OPF-Coupled Bilevel / Market-Clearing Formulation (Eq. 2) -/

/-- Deterministic ISO day-ahead and real-time optimal power flow (OPF) price-clearing maps `L`
and `D` linking the participant's bid `b`, `F` physical bids, `V` competing virtual bids, and
exogenous market parameters `(z_λ, z_π)` to nodal day-ahead LMPs `λ` and spread prices `Δ`. -/
@[ext]
structure OPFMarketClearing (S N F V : ℕ) (ZLam ZPi : Type*) where
  /-- Day-ahead market clearing map `L(b, b^phys, b^virt, z_λ)`. -/
  dayAheadLMP : ConvergenceBid S N → (Fin F → ConvergenceBid S N) →
    (Fin V → ConvergenceBid S N) → ZLam → EuclideanSpace ℝ (Fin N)
  /-- Real-time spread map `D(λ, z_π)`. -/
  deltaLMP : EuclideanSpace ℝ (Fin N) → ZPi → EuclideanSpace ℝ (Fin N)

/-- Equivalence identifying `ConvergenceBid S N` with its four `Fin S → Fin N → ℝ` arrays. -/
def convergenceBidEquiv (S N : ℕ) :
    ConvergenceBid S N ≃
      (Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ) ×
        (Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ) where
  toFun b := (b.supplyVol, b.supplyPrice, b.demandVol, b.demandPrice)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv b := by ext <;> rfl
  right_inv _ := rfl

/-- Canonical Borel measurable structure on `ConvergenceBid S N` from its coordinate arrays. -/
instance instMeasurableSpaceConvergenceBid (S N : ℕ) :
    MeasurableSpace (ConvergenceBid S N) :=
  MeasurableSpace.comap (convergenceBidEquiv S N) inferInstance

/-- Exogenous market uncertainty tuple `(b^phys, b^virt, z_λ, z_π)` for `F` physical participants
and `V` competing virtual participants. -/
abbrev ExogenousMarketState (S N F V : ℕ) (ZLam ZPi : Type*) : Type _ :=
  (Fin F → ConvergenceBid S N) × (Fin V → ConvergenceBid S N) × ZLam × ZPi

/-- Joint price pair `(Δ, λ)` in `PricePairSpace N` induced by OPF market clearing `mc` under
participant bid `b` and exogenous outcome `ξ = (b^phys, b^virt, z_λ, z_π)`. -/
def opfInducedPrices {S N F V : ℕ} {ZLam ZPi : Type*}
    (mc : OPFMarketClearing S N F V ZLam ZPi) (b : ConvergenceBid S N)
    (ξ : ExogenousMarketState S N F V ZLam ZPi) : PricePairSpace N :=
  let lam := mc.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1
  (mc.deltaLMP lam ξ.2.2.2, lam)

theorem opfInducedPrices_def {S N F V : ℕ} {ZLam ZPi : Type*}
    (mc : OPFMarketClearing S N F V ZLam ZPi) (b : ConvergenceBid S N)
    (ξ : ExogenousMarketState S N F V ZLam ZPi) :
    opfInducedPrices mc b ξ =
      (mc.deltaLMP (mc.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1) ξ.2.2.2,
        mc.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1) :=
  by rfl

@[simp, grind =]
theorem opfInducedPrices_apply {S N F V : ℕ} {ZLam ZPi : Type*}
    (mc : OPFMarketClearing S N F V ZLam ZPi) (b : ConvergenceBid S N)
    (ξ : ExogenousMarketState S N F V ZLam ZPi) :
    opfInducedPrices mc b ξ =
      (mc.deltaLMP (mc.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1) ξ.2.2.2,
        mc.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1) :=
  by rfl

/-- Bid-conditional joint price distribution `p(Δ, λ | b) = P_exo.map (opfInducedPrices mc b)`
induced by OPF market clearing. -/
noncomputable def opfPriceDist {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (b : ConvergenceBid S N) : Measure (PricePairSpace N) :=
  P_exo.map (opfInducedPrices mc b)

theorem opfPriceDist_def {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (b : ConvergenceBid S N) :
    opfPriceDist mc P_exo b = P_exo.map (opfInducedPrices mc b) :=
  by rfl

@[simp, grind =]
theorem opfPriceDist_apply {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (b : ConvergenceBid S N) :
    opfPriceDist mc P_exo b = P_exo.map (opfInducedPrices mc b) :=
  by rfl

/-- Feasibility predicate for the OPF-coupled bilevel stochastic optimization problem (Eq. (2))
under exogenous uncertainty measure `P_exo`, risk functional `G_stat`, risk utility `psi`, and bid
constraint set `bidSet`. -/
def IsFeasibleOPFSO {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (bidSet : Set (ConvergenceBid S N)) (b : ConvergenceBid S N) : Prop :=
  G_stat (opfPriceDist mc P_exo b) (fun ω ↦ psi ω b) ≤ 0 ∧ b ∈ bidSet

theorem isFeasibleOPFSO_def {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (bidSet : Set (ConvergenceBid S N)) (b : ConvergenceBid S N) :
    IsFeasibleOPFSO mc P_exo G_stat psi bidSet b ↔
      G_stat (opfPriceDist mc P_exo b) (fun ω ↦ psi ω b) ≤ 0 ∧ b ∈ bidSet :=
  by rfl

@[grind =]
theorem isFeasibleOPFSO_iff {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (bidSet : Set (ConvergenceBid S N)) (b : ConvergenceBid S N) :
    IsFeasibleOPFSO mc P_exo G_stat psi bidSet b ↔
      G_stat (opfPriceDist mc P_exo b) (fun ω ↦ psi ω b) ≤ 0 ∧ b ∈ bidSet :=
  by rfl

/-- Optimal objective value of the OPF-coupled bilevel stochastic optimization problem. -/
noncomputable def opfSOVal {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (bidSet : Set (ConvergenceBid S N)) : ℝ :=
  sSup ((fun b ↦ F_stat (opfPriceDist mc P_exo b) (fun ω ↦ phi ω b)) ''
    {b | IsFeasibleOPFSO mc P_exo G_stat psi bidSet b})

/-- Instantiation of `GeneralSO S N` with price distribution `P` and statistical functionals
`F_stat, G_stat`. -/
noncomputable def opfInducedGeneralSO {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b : ConvergenceBid S N) : GeneralSO S N where
  priceDist := opfPriceDist mc P_exo b
  objFunctional := F_stat
  riskFunctional := G_stat
  phi := phi
  psi := psi
  volSet := Wset
  priceSet := Pset

/-- At any bid `b`, feasibility in the OPF-coupled problem coincides with feasibility in
`opfInducedGeneralSO` using the conditional distribution `p(Δ, λ | b)`. -/
theorem isFeasibleOPFSO_iff_isFeasibleGeneralSO {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b : ConvergenceBid S N) :
    IsFeasibleOPFSO mc P_exo G_stat psi
        {b' | (b'.supplyVol, b'.demandVol) ∈ Wset ∧ (b'.supplyPrice, b'.demandPrice) ∈ Pset} b ↔
      IsFeasibleGeneralSO (opfInducedGeneralSO mc P_exo F_stat G_stat phi psi Wset Pset b) b := by
  rw [isFeasibleOPFSO_iff mc, isFeasibleGeneralSO_iff _ b]
  rfl

/-- Whenever the conditional price law `p(Δ, λ | b)` equals a fixed distribution `P₀` on `Wset ×
Pset`, feasibility in Eq. (2) coincides with feasibility in the `GeneralSO` instance under `P₀`. -/
theorem isFeasibleOPFSO_iff_isFeasibleGeneralSO_of_priceLawInvariant
    {S N F V : ℕ} {ZLam ZPi : Type*} [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (P₀ : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (hLaw : ∀ b : ConvergenceBid S N,
      (b.supplyVol, b.demandVol) ∈ Wset → (b.supplyPrice, b.demandPrice) ∈ Pset →
      opfPriceDist mc P_exo b = P₀)
    (b : ConvergenceBid S N) :
    IsFeasibleOPFSO mc P_exo G_stat psi
        {b' | (b'.supplyVol, b'.demandVol) ∈ Wset ∧ (b'.supplyPrice, b'.demandPrice) ∈ Pset} b ↔
      IsFeasibleGeneralSO ⟨P₀, F_stat, G_stat, phi, psi, Wset, Pset⟩ b := by
  rw [isFeasibleOPFSO_iff, isFeasibleGeneralSO_iff]
  constructor
  · rintro ⟨hG, hbW, hbP⟩
    rw [hLaw b hbW hbP] at hG
    exact ⟨hG, hbW, hbP⟩
  · rintro ⟨hG, hbW, hbP⟩
    rw [← hLaw b hbW hbP] at hG
    exact ⟨hG, hbW, hbP⟩

/-- Whenever `p(Δ, λ | b) = P₀` across all bids in `Wset × Pset`, the OPF-coupled optimal value
`opfSOVal` coincides with `generalSOVal` under `P₀`. -/
theorem opfSOVal_eq_generalSOVal_of_priceLawInvariant
    {S N F V : ℕ} {ZLam ZPi : Type*} [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (P₀ : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (hLaw : ∀ b : ConvergenceBid S N,
      (b.supplyVol, b.demandVol) ∈ Wset → (b.supplyPrice, b.demandPrice) ∈ Pset →
      opfPriceDist mc P_exo b = P₀) :
    opfSOVal mc P_exo F_stat G_stat phi psi
        {b' | (b'.supplyVol, b'.demandVol) ∈ Wset ∧ (b'.supplyPrice, b'.demandPrice) ∈ Pset} =
      generalSOVal ⟨P₀, F_stat, G_stat, phi, psi, Wset, Pset⟩ := by
  rw [opfSOVal, generalSOVal_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, rfl⟩
    have hbG := (isFeasibleOPFSO_iff_isFeasibleGeneralSO_of_priceLawInvariant mc P_exo P₀ F_stat
      G_stat phi psi Wset Pset hLaw b).mp hb
    refine ⟨b, hbG, ?_⟩
    rw [hLaw b hbG.2.1 hbG.2.2]
  · rintro ⟨b, hb, rfl⟩
    have hbO := (isFeasibleOPFSO_iff_isFeasibleGeneralSO_of_priceLawInvariant mc P_exo P₀ F_stat
      G_stat phi psi Wset Pset hLaw b).mpr hb
    refine ⟨b, hbO, ?_⟩
    rw [hLaw b hb.2.1 hb.2.2]

/-- Almost-everywhere price-taker reduction on `Wset × Pset`: if `mc.dayAheadLMP b` agrees
`P_exo`-a.e. with a reference bid `b₀` on all bids in `Wset × Pset`, then `opfSOVal` coincides
with `generalSOVal (opfInducedGeneralSO ... b₀)`. -/
theorem opfSOVal_eq_generalSOVal_of_ae_priceTaker {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b₀ : ConvergenceBid S N)
    (hPT : ∀ b : ConvergenceBid S N,
      (b.supplyVol, b.demandVol) ∈ Wset → (b.supplyPrice, b.demandPrice) ∈ Pset →
      ∀ᵐ ξ ∂P_exo, mc.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1 =
        mc.dayAheadLMP b₀ ξ.1 ξ.2.1 ξ.2.2.1) :
    opfSOVal mc P_exo F_stat G_stat phi psi
        {b' | (b'.supplyVol, b'.demandVol) ∈ Wset ∧ (b'.supplyPrice, b'.demandPrice) ∈ Pset} =
      generalSOVal (opfInducedGeneralSO mc P_exo F_stat G_stat phi psi Wset Pset b₀) := by
  have hLaw : ∀ b : ConvergenceBid S N,
      (b.supplyVol, b.demandVol) ∈ Wset → (b.supplyPrice, b.demandPrice) ∈ Pset →
      opfPriceDist mc P_exo b = opfPriceDist mc P_exo b₀ := by
    intro b hbW hbP
    have hAE : opfInducedPrices mc b =ᵐ[P_exo] opfInducedPrices mc b₀ :=
      (hPT b hbW hbP).mono fun ξ hξ ↦ by simp [opfInducedPrices_apply, hξ]
    rw [opfPriceDist_apply, opfPriceDist_apply, Measure.map_congr hAE]
  exact opfSOVal_eq_generalSOVal_of_priceLawInvariant mc P_exo (opfPriceDist mc P_exo b₀)
    F_stat G_stat phi psi Wset Pset hLaw

/-- Price-taker reduction on `Wset × Pset`: if `mc.dayAheadLMP b` coincides with a reference
bid `b₀` on all feasible bids `(b.supplyVol, b.demandVol) ∈ Wset` and
`(b.supplyPrice, b.demandPrice) ∈ Pset`, then `opfSOVal` reduces to `generalSOVal` under
`opfInducedGeneralSO mc P_exo F_stat G_stat phi psi Wset Pset b₀`. -/
theorem opfSOVal_eq_generalSOVal_of_priceTaker {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (phi psi : PricePairSpace N → ConvergenceBid S N → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b₀ : ConvergenceBid S N)
    (hPT : ∀ b : ConvergenceBid S N,
      (b.supplyVol, b.demandVol) ∈ Wset → (b.supplyPrice, b.demandPrice) ∈ Pset →
      ∀ bPhys bVirt zLam, mc.dayAheadLMP b bPhys bVirt zLam = mc.dayAheadLMP b₀ bPhys bVirt zLam) :
    opfSOVal mc P_exo F_stat G_stat phi psi
        {b' | (b'.supplyVol, b'.demandVol) ∈ Wset ∧ (b'.supplyPrice, b'.demandPrice) ∈ Pset} =
      generalSOVal (opfInducedGeneralSO mc P_exo F_stat G_stat phi psi Wset Pset b₀) :=
  opfSOVal_eq_generalSOVal_of_ae_priceTaker mc P_exo F_stat G_stat phi psi Wset Pset b₀
    fun b hbW hbP ↦ ae_of_all _ fun ξ ↦ hPT b hbW hbP ξ.1 ξ.2.1 ξ.2.2.1

/-- Expectation under `opfPriceDist mc P_exo b` equals expectation over exogenous states. -/
theorem opfInducedPrices_integral_eq {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (b : ConvergenceBid S N) (f : PricePairSpace N → ℝ)
    (hMap : AEMeasurable (opfInducedPrices mc b) P_exo)
    (hf : AEStronglyMeasurable f (opfPriceDist mc P_exo b)) :
    ∫ ω, f ω ∂(opfPriceDist mc P_exo b) = ∫ ξ, f (opfInducedPrices mc b ξ) ∂P_exo := by
  rw [opfPriceDist_apply mc P_exo b]
  exact integral_map hMap (by rwa [← opfPriceDist_apply mc P_exo b])

/-- Expected Shortfall under `opfPriceDist mc P_exo b` equals Expected Shortfall over exogenous
market states. -/
theorem opfInducedPrices_rvExpectedShortfall_eq {S N F V : ℕ} {ZLam ZPi : Type*}
    [MeasurableSpace ZLam] [MeasurableSpace ZPi]
    (mc : OPFMarketClearing S N F V ZLam ZPi)
    (P_exo : Measure (ExogenousMarketState S N F V ZLam ZPi))
    (b : ConvergenceBid S N) (β : ℝ) (f : PricePairSpace N → ℝ)
    (hMap : AEMeasurable (opfInducedPrices mc b) P_exo) (hf : Measurable f) :
    ProbabilityTheory.rvExpectedShortfall (opfPriceDist mc P_exo b) β f =
      ProbabilityTheory.rvExpectedShortfall P_exo β (fun ξ ↦ f (opfInducedPrices mc b ξ)) := by
  rw [ProbabilityTheory.rvExpectedShortfall_apply, ProbabilityTheory.rvExpectedShortfall_apply,
    opfPriceDist_apply mc P_exo b, hf.aemeasurable.map_map_of_aemeasurable hMap]
  rfl

/-! ### Convex Economic-Dispatch Clearing Equilibrium Instantiation -/

/-- Quadratic nodal dispatch objective `(d - vSup - vDem)^2 / 2 + c * (d - vSup - vDem) +
pSup * vSup + pDem * vDem` for physical generation `g = d - vSup - vDem` with marginal cost
`c + g` and cleared virtual supply/demand injections `(vSup, vDem)`. -/
noncomputable def nodalDispatchCost (c d pSup pDem vSup vDem : ℝ) : ℝ :=
  (d - vSup - vDem) ^ 2 / 2 + c * (d - vSup - vDem) + pSup * vSup + pDem * vDem

/-- KKT optimality conditions for single-node economic dispatch clearing with cleared virtual
injections `(vSup, vDem)` and dual LMP `lam = c + d - vSup - vDem`. -/
def IsNodalDispatchEquilibrium (c d wSup pSup wDem pDem vSup vDem lam : ℝ) : Prop :=
  (0 ≤ vSup ∧ vSup ≤ wSup) ∧ (wDem ≤ vDem ∧ vDem ≤ 0) ∧
    lam = c + (d - vSup - vDem) ∧
    (0 < vSup → pSup ≤ lam) ∧ (vSup < wSup → lam ≤ pSup) ∧
    (vDem < 0 → lam ≤ pDem) ∧ (wDem < vDem → pDem ≤ lam)

/-- Every KKT equilibrium `(vSup, vDem, lam)` minimizes `nodalDispatchCost` globally over the
box `[0, wSup] × [wDem, 0]`. -/
theorem isNodalDispatchEquilibrium_minimizes {c d wSup pSup wDem pDem vSup vDem lam : ℝ}
    (hEq : IsNodalDispatchEquilibrium c d wSup pSup wDem pDem vSup vDem lam)
    {uSup uDem : ℝ} (huSup : 0 ≤ uSup ∧ uSup ≤ wSup) (huDem : wDem ≤ uDem ∧ uDem ≤ 0) :
    nodalDispatchCost c d pSup pDem vSup vDem ≤ nodalDispatchCost c d pSup pDem uSup uDem := by
  rcases hEq with ⟨hvSup, hvDem, hlam, hS1, hS2, hD1, hD2⟩
  have hSupTerm : 0 ≤ (lam - pSup) * (vSup - uSup) := by
    rcases lt_trichotomy uSup vSup with hlt | heq | hgt
    · have hpos : 0 < vSup := lt_of_le_of_lt huSup.1 hlt
      exact mul_nonneg (sub_nonneg.mpr (hS1 hpos)) (sub_nonneg.mpr hlt.le)
    · simp [heq]
    · have hltw : vSup < wSup := lt_of_lt_of_le hgt huSup.2
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hS2 hltw)) (sub_nonpos.mpr hgt.le)
  have hDemTerm : 0 ≤ (lam - pDem) * (vDem - uDem) := by
    rcases lt_trichotomy vDem uDem with hlt | heq | hgt
    · have hneg : vDem < 0 := lt_of_lt_of_le hlt huDem.2
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hD1 hneg)) (sub_nonpos.mpr hlt.le)
    · simp [heq]
    · have hwlt : wDem < vDem := lt_of_le_of_lt huDem.1 hgt
      exact mul_nonneg (sub_nonneg.mpr (hD2 hwlt)) (sub_nonneg.mpr hgt.le)
  have hsq : 0 ≤ ((vSup - uSup) + (vDem - uDem)) ^ 2 / 2 := by positivity
  have hid : nodalDispatchCost c d pSup pDem uSup uDem - nodalDispatchCost c d pSup pDem vSup vDem =
      ((vSup - uSup) + (vDem - uDem)) ^ 2 / 2 +
        (lam - pSup) * (vSup - uSup) + (lam - pDem) * (vDem - uDem) := by
    rw [hlam, nodalDispatchCost, nodalDispatchCost]
    ring
  linarith

/-- Closed-form unique cleared virtual injections `(vSup, vDem)` solving the single-node convex
economic dispatch optimization problem at base marginal cost `L = c + d`. -/
noncomputable def solveNodalDispatch (L wSup pSup wDem pDem : ℝ) : ℝ × ℝ :=
  if pDem ≤ pSup then
    if pSup < L then (min (max wSup 0) (L - pSup), 0)
    else if L < pDem then (0, max (min wDem 0) (L - pDem))
    else (0, 0)
  else
    let wPlus := max wSup 0
    let wMinus := min wDem 0
    if L - wPlus - wMinus < pSup then
      (max 0 (min wPlus (L - wMinus - pSup)), wMinus)
    else if pDem < L - wPlus - wMinus then
      (wPlus, min 0 (max wMinus (L - wPlus - pDem)))
    else (wPlus, wMinus)

/-- `solveNodalDispatch` satisfies `IsNodalDispatchEquilibrium` (and hence minimizes
`nodalDispatchCost`) for all valid virtual bid parameters `0 ≤ wSup` and `wDem ≤ 0`. -/
theorem solveNodalDispatch_eq_equilibrium {c d wSup pSup wDem pDem : ℝ}
    (hwSup : 0 ≤ wSup) (hwDem : wDem ≤ 0) :
    let sol := solveNodalDispatch (c + d) wSup pSup wDem pDem
    IsNodalDispatchEquilibrium c d wSup pSup wDem pDem sol.1 sol.2 (c + (d - sol.1 - sol.2)) := by
  intro sol
  have hwPlus : max wSup 0 = wSup := max_eq_left hwSup
  have hwMinus : min wDem 0 = wDem := min_eq_left hwDem
  dsimp only [sol]
  rw [solveNodalDispatch]
  simp only [hwPlus, hwMinus]
  set L := c + d
  have hL : c + d = L := rfl
  by_cases hOrd : pDem ≤ pSup
  · simp only [hOrd, ↓reduceIte]
    by_cases hSup : pSup < L
    · simp only [hSup, ↓reduceIte]
      refine ⟨⟨le_min hwSup (sub_nonneg.mpr hSup.le), min_le_left _ _⟩, ⟨hwDem, le_rfl⟩, rfl,
        fun _ ↦ by linarith [min_le_right wSup (L - pSup)],
        fun hlt ↦ by
          have hlt' : L - pSup < wSup := (min_lt_iff.mp hlt).resolve_left (lt_irrefl _)
          have hmin : min wSup (L - pSup) = L - pSup := min_eq_right_of_lt hlt'
          rw [hmin]
          linarith,
        fun hlt ↦ False.elim (lt_irrefl 0 hlt),
        fun _ ↦ by linarith [min_le_right wSup (L - pSup)]⟩
    · simp only [hSup, ↓reduceIte]
      by_cases hDem : L < pDem
      · simp only [hDem, ↓reduceIte]
        refine ⟨⟨le_rfl, hwSup⟩, ⟨le_max_left _ _, max_le hwDem (sub_nonpos.mpr hDem.le)⟩, rfl,
          fun hlt ↦ False.elim (lt_irrefl 0 hlt),
          fun _ ↦ by linarith [le_max_right wDem (L - pDem)],
          fun _ ↦ by linarith [le_max_right wDem (L - pDem)],
          fun hlt ↦ by
            have hlt' : wDem < L - pDem := (lt_max_iff.mp hlt).resolve_left (lt_irrefl _)
            have hmax : max wDem (L - pDem) = L - pDem := max_eq_right_of_lt hlt'
            rw [hmax]
            linarith⟩
      · simp only [hDem, ↓reduceIte]
        refine ⟨⟨le_rfl, hwSup⟩, ⟨hwDem, le_rfl⟩, rfl,
          fun h ↦ False.elim (lt_irrefl 0 h), fun _ ↦ by linarith,
          fun h ↦ False.elim (lt_irrefl 0 h), fun _ ↦ by linarith⟩
  · have hOrd' : pSup < pDem := lt_of_not_ge hOrd
    simp only [hOrd, ↓reduceIte]
    by_cases hLow : L - wSup - wDem < pSup
    · simp only [hLow, ↓reduceIte]
      have hmin : min wSup (L - wDem - pSup) = L - wDem - pSup := min_eq_right (by linarith)
      rw [hmin]
      have hmax_le : max 0 (L - wDem - pSup) ≤ wSup := max_le hwSup (by linarith)
      refine ⟨⟨le_max_left _ _, hmax_le⟩, ⟨le_rfl, hwDem⟩, rfl,
        fun hlt ↦ by
          have hlt' : 0 < L - wDem - pSup := (lt_max_iff.mp hlt).resolve_left (lt_irrefl _)
          have hmax : max 0 (L - wDem - pSup) = L - wDem - pSup := max_eq_right_of_lt hlt'
          rw [hmax]
          linarith,
        fun _ ↦ by linarith [le_max_right 0 (L - wDem - pSup)],
        fun _ ↦ by linarith [le_max_right 0 (L - wDem - pSup)],
        fun hlt ↦ False.elim (lt_irrefl wDem hlt)⟩
    · simp only [hLow, ↓reduceIte]
      by_cases hHigh : pDem < L - wSup - wDem
      · simp only [hHigh, ↓reduceIte]
        have hmax : max wDem (L - wSup - pDem) = L - wSup - pDem := max_eq_right (by linarith)
        rw [hmax]
        have hle_min : wDem ≤ min 0 (L - wSup - pDem) := le_min hwDem (by linarith)
        refine ⟨⟨hwSup, le_rfl⟩, ⟨hle_min, min_le_left _ _⟩, rfl,
          fun _ ↦ by linarith [min_le_right 0 (L - wSup - pDem)],
          fun hlt ↦ False.elim (lt_irrefl wSup hlt),
          fun hlt ↦ by
            have hlt' : L - wSup - pDem < 0 := (min_lt_iff.mp hlt).resolve_left (lt_irrefl _)
            have hmin : min 0 (L - wSup - pDem) = L - wSup - pDem := min_eq_right_of_lt hlt'
            rw [hmin]
            linarith,
          fun _ ↦ by linarith [min_le_right 0 (L - wSup - pDem)]⟩
      · simp only [hHigh, ↓reduceIte]
        refine ⟨⟨hwSup, le_rfl⟩, ⟨le_rfl, hwDem⟩, rfl,
          fun _ ↦ by linarith, fun hlt ↦ False.elim (lt_irrefl wSup hlt),
          fun _ ↦ by linarith, fun hlt ↦ False.elim (lt_irrefl wDem hlt)⟩

/-- Concrete 2-node OPF market-clearing map computing the exact KKT economic-dispatch LMP
determined by physical marginal cost `(bPhys 0).supplyPrice 0 n`, competing virtual net injection,
inelastic load `zLam`, and participant bid `b`. -/
noncomputable def sampleDispatchOPFClearing2 :
    OPFMarketClearing 1 2 1 1 (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) where
  dayAheadLMP b bPhys bVirt zLam := WithLp.toLp 2 fun n ↦
    let c := (bPhys 0).supplyPrice 0 n
    let d := zLam.ofLp n - (bVirt 0).supplyVol 0 n
    let sol := solveNodalDispatch (c + d) (b.supplyVol 0 n) (b.supplyPrice 0 n)
      (b.demandVol 0 n) (b.demandPrice 0 n)
    c + (d - sol.1 - sol.2)
  deltaLMP lam zPi := WithLp.toLp 2 fun n ↦ lam.ofLp n - zPi.ofLp n

/-- For every valid bid `b`, `sampleDispatchOPFClearing2.dayAheadLMP` achieves the global
KKT dispatch minimum at both nodes. -/
theorem sampleDispatchOPFClearing2_optimal {b : ConvergenceBid 1 2} (hb : IsValidBid b)
    (bPhys : Fin 1 → ConvergenceBid 1 2) (bVirt : Fin 1 → ConvergenceBid 1 2)
    (zLam : EuclideanSpace ℝ (Fin 2)) (n : Fin 2) :
    let c := (bPhys 0).supplyPrice 0 n
    let d := zLam.ofLp n - (bVirt 0).supplyVol 0 n
    let sol := solveNodalDispatch (c + d) (b.supplyVol 0 n) (b.supplyPrice 0 n)
      (b.demandVol 0 n) (b.demandPrice 0 n)
    IsNodalDispatchEquilibrium c d (b.supplyVol 0 n) (b.supplyPrice 0 n)
        (b.demandVol 0 n) (b.demandPrice 0 n) sol.1 sol.2
        ((sampleDispatchOPFClearing2.dayAheadLMP b bPhys bVirt zLam).ofLp n) ∧
      ∀ uSup uDem, (0 ≤ uSup ∧ uSup ≤ b.supplyVol 0 n) →
        (b.demandVol 0 n ≤ uDem ∧ uDem ≤ 0) →
        nodalDispatchCost c d (b.supplyPrice 0 n) (b.demandPrice 0 n) sol.1 sol.2 ≤
          nodalDispatchCost c d (b.supplyPrice 0 n) (b.demandPrice 0 n) uSup uDem := by
  intro c d sol
  have hEq : IsNodalDispatchEquilibrium c d (b.supplyVol 0 n) (b.supplyPrice 0 n)
      (b.demandVol 0 n) (b.demandPrice 0 n) sol.1 sol.2
      ((sampleDispatchOPFClearing2.dayAheadLMP b bPhys bVirt zLam).ofLp n) := by
    simpa [sampleDispatchOPFClearing2, c, d, sol] using
      solveNodalDispatch_eq_equilibrium (c := c) (d := d)
        (hwSup := hb.supplyVol_nonneg 0 n) (hwDem := hb.demandVol_nonpos 0 n)
  exact ⟨hEq, fun uSup uDem huS huD ↦ isNodalDispatchEquilibrium_minimizes hEq huS huD⟩

/-- `sampleDispatchOPFClearing2` exhibits genuine price-maker bid impact: submitting a `5` MWh
in-the-money supply bid lowers the day-ahead LMP at node `0` from `25` to `20`. -/
theorem sampleDispatchOPFClearing2_priceImpact :
    let bZero : ConvergenceBid 1 2 :=
      { supplyVol := fun _ _ ↦ 0, supplyPrice := fun _ _ ↦ 0
        demandVol := fun _ _ ↦ 0, demandPrice := fun _ _ ↦ 50 }
    let bLarge : ConvergenceBid 1 2 :=
      { supplyVol := fun _ _ ↦ 5, supplyPrice := fun _ _ ↦ 15
        demandVol := fun _ _ ↦ 0, demandPrice := fun _ _ ↦ 50 }
    let bPhys : Fin 1 → ConvergenceBid 1 2 := fun _ ↦
      { supplyVol := fun _ _ ↦ 0, supplyPrice := fun _ _ ↦ 20
        demandVol := fun _ _ ↦ 0, demandPrice := fun _ _ ↦ 0 }
    let bVirt : Fin 1 → ConvergenceBid 1 2 := fun _ ↦ bZero
    let zLam : EuclideanSpace ℝ (Fin 2) := !₂[5, 5]
    (sampleDispatchOPFClearing2.dayAheadLMP bZero bPhys bVirt zLam).ofLp 0 = 25 ∧
      (sampleDispatchOPFClearing2.dayAheadLMP bLarge bPhys bVirt zLam).ofLp 0 = 20 := by
  intro bZero bLarge bPhys bVirt zLam
  constructor
  · simp [sampleDispatchOPFClearing2, solveNodalDispatch, bZero, bPhys, bVirt, zLam]
    norm_num
  · simp only [sampleDispatchOPFClearing2, bLarge, bPhys, bVirt, zLam, bZero, solveNodalDispatch]
    norm_num

/-- On out-of-the-money bid ranges where `L ≤ pSup` and `pDem ≤ L`, `sampleDispatchOPFClearing2`
behaves as an exact price-taker (`dayAheadLMP b = L`), invariant of `b`. -/
theorem sampleDispatchOPFClearing2_outOfMoney_priceTaker {b : ConvergenceBid 1 2}
    (bPhys : Fin 1 → ConvergenceBid 1 2) (bVirt : Fin 1 → ConvergenceBid 1 2)
    (zLam : EuclideanSpace ℝ (Fin 2))
    (hSupHigh : ∀ n, (bPhys 0).supplyPrice 0 n + (zLam.ofLp n - (bVirt 0).supplyVol 0 n) ≤
      b.supplyPrice 0 n)
    (hDemLow : ∀ n, b.demandPrice 0 n ≤
      (bPhys 0).supplyPrice 0 n + (zLam.ofLp n - (bVirt 0).supplyVol 0 n)) :
    sampleDispatchOPFClearing2.dayAheadLMP b bPhys bVirt zLam =
      WithLp.toLp 2 fun n ↦
        (bPhys 0).supplyPrice 0 n + (zLam.ofLp n - (bVirt 0).supplyVol 0 n) := by
  ext n
  have hS := hSupHigh n
  have hD := hDemLow n
  have hOrd : b.demandPrice 0 n ≤ b.supplyPrice 0 n := hD.trans hS
  have hNotGt : ¬ b.supplyPrice 0 n <
      (bPhys 0).supplyPrice 0 n + (zLam.ofLp n - (bVirt 0).supplyVol 0 n) := not_lt.mpr hS
  have hNotLt : ¬ (bPhys 0).supplyPrice 0 n + (zLam.ofLp n - (bVirt 0).supplyVol 0 n) <
      b.demandPrice 0 n := not_lt.mpr hD
  have hSol : solveNodalDispatch
      ((bPhys 0).supplyPrice 0 n + (zLam.ofLp n - (bVirt 0).supplyVol 0 n))
      (b.supplyVol 0 n) (b.supplyPrice 0 n) (b.demandVol 0 n) (b.demandPrice 0 n) = (0, 0) := by
    simp only [solveNodalDispatch, hOrd, ↓reduceIte, hNotGt, hNotLt]
  change (bPhys 0).supplyPrice 0 n + ((zLam.ofLp n - (bVirt 0).supplyVol 0 n) - _ - _) = _
  rw [hSol]
  ring

private lemma measurable_solveNodalDispatch (wSup pSup wDem pDem : ℝ) :
    Measurable (fun L : ℝ ↦ solveNodalDispatch L wSup pSup wDem pDem) := by
  classical
  have hProd : ∀ f g : ℝ → ℝ, Measurable f → Measurable g → Measurable (fun L ↦ (f L, g L)) :=
    fun f g hf hg ↦ hf.prodMk hg
  by_cases hOrd : pDem ≤ pSup
  · simp only [solveNodalDispatch, hOrd, ↓reduceIte]
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (hProd _ _ (measurable_const.min (measurable_id.sub measurable_const)) measurable_const)
      (Measurable.ite (measurableSet_lt measurable_id measurable_const)
        (hProd _ _ measurable_const (measurable_const.max (measurable_id.sub measurable_const)))
        measurable_const)
  · simp only [solveNodalDispatch, hOrd, ↓reduceIte]
    refine Measurable.ite
      (measurableSet_lt ((measurable_id.sub measurable_const).sub measurable_const)
        measurable_const)
      (hProd _ _ (measurable_const.max (measurable_const.min
        ((measurable_id.sub measurable_const).sub measurable_const))) measurable_const)
      (Measurable.ite
        (measurableSet_lt measurable_const
          ((measurable_id.sub measurable_const).sub measurable_const))
        (hProd _ _ measurable_const (measurable_const.min (measurable_const.max
          ((measurable_id.sub measurable_const).sub measurable_const))))
        measurable_const)

private lemma measurable_opfInducedPrices_sampleDispatch (b : ConvergenceBid 1 2) :
    Measurable (opfInducedPrices sampleDispatchOPFClearing2 b) := by
  have hEquiv : Measurable (convergenceBidEquiv 1 2) := measurable_iff_comap_le.mpr le_rfl
  have hPhys : ∀ n : Fin 2, Measurable (fun ξ : ExogenousMarketState 1 2 1 1
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
      (ξ.1 0).supplyPrice 0 n) := fun n ↦
    ((measurable_pi_apply n).comp ((measurable_pi_apply 0).comp
      (measurable_fst.comp measurable_snd))).comp
      (hEquiv.comp ((measurable_pi_apply 0).comp measurable_fst))
  have hVirt : ∀ n : Fin 2, Measurable (fun ξ : ExogenousMarketState 1 2 1 1
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
      (ξ.2.1 0).supplyVol 0 n) := fun n ↦
    ((measurable_pi_apply n).comp ((measurable_pi_apply 0).comp measurable_fst)).comp
      (hEquiv.comp ((measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)))
  have hZLam : ∀ n : Fin 2, Measurable (fun ξ : ExogenousMarketState 1 2 1 1
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦ ξ.2.2.1.ofLp n) := fun n ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) n).measurable.comp
      (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have hZPi : ∀ n : Fin 2, Measurable (fun ξ : ExogenousMarketState 1 2 1 1
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦ ξ.2.2.2.ofLp n) := fun n ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) n).measurable.comp
      (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hLam : Measurable (fun ξ : ExogenousMarketState 1 2 1 1
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
      sampleDispatchOPFClearing2.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun n ↦ ?_)
    have hD : Measurable (fun ξ : ExogenousMarketState 1 2 1 1
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
        ξ.2.2.1.ofLp n - (ξ.2.1 0).supplyVol 0 n) := (hZLam n).sub (hVirt n)
    have hSol : Measurable (fun ξ : ExogenousMarketState 1 2 1 1
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
        solveNodalDispatch ((ξ.1 0).supplyPrice 0 n + (ξ.2.2.1.ofLp n - (ξ.2.1 0).supplyVol 0 n))
          (b.supplyVol 0 n) (b.supplyPrice 0 n) (b.demandVol 0 n) (b.demandPrice 0 n)) :=
      (measurable_solveNodalDispatch _ _ _ _).comp ((hPhys n).add hD)
    exact (hPhys n).add ((hD.sub (measurable_fst.comp hSol)).sub (measurable_snd.comp hSol))
  have hDel : Measurable (fun ξ : ExogenousMarketState 1 2 1 1
      (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
      sampleDispatchOPFClearing2.deltaLMP
        (sampleDispatchOPFClearing2.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1) ξ.2.2.2) := by
    refine (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun n ↦ ?_)
    have hLamN : Measurable (fun ξ : ExogenousMarketState 1 2 1 1
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ↦
        (sampleDispatchOPFClearing2.dayAheadLMP b ξ.1 ξ.2.1 ξ.2.2.1).ofLp n) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) n).measurable).comp hLam
    exact hLamN.sub (hZPi n)
  exact hDel.prodMk hLam

/-- Instantiating `opfSOVal_eq_generalSOVal_of_priceLawInvariant` on `sampleDispatchOPFClearing2`:
under an exogenous Dirac state supported at marginal cost `20` and load `5`, every out-of-the-money
bid with `30 ≤ supplyPrice` and `demandPrice ≤ 10` experiences identical OPF equilibrium LMP `25`,
so `opfSOVal` reduces to `generalSOVal`. -/
theorem sampleDispatchOPFClearing2_outOfMoney_opfSOVal_eq
    (F_stat G_stat : Measure (PricePairSpace 2) → (PricePairSpace 2 → ℝ) → ℝ)
    (phi psi : PricePairSpace 2 → ConvergenceBid 1 2 → ℝ)
    (Wset : Set ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ))) :
    let bRef : ConvergenceBid 1 2 :=
      { supplyVol := fun _ _ ↦ 0, supplyPrice := fun _ _ ↦ 30
        demandVol := fun _ _ ↦ 0, demandPrice := fun _ _ ↦ 10 }
    let bPhys : Fin 1 → ConvergenceBid 1 2 := fun _ ↦
      { supplyVol := fun _ _ ↦ 0, supplyPrice := fun _ _ ↦ 20
        demandVol := fun _ _ ↦ 0, demandPrice := fun _ _ ↦ 0 }
    let bVirt : Fin 1 → ConvergenceBid 1 2 := fun _ ↦
      { supplyVol := fun _ _ ↦ 0, supplyPrice := fun _ _ ↦ 0
        demandVol := fun _ _ ↦ 0, demandPrice := fun _ _ ↦ 50 }
    let P_exo : Measure (ExogenousMarketState 1 2 1 1
        (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))) :=
      Measure.dirac (bPhys, bVirt, (!₂[5, 5] : EuclideanSpace ℝ (Fin 2)), !₂[2, 2])
    let Pset : Set ((Fin 1 → Fin 2 → ℝ) × (Fin 1 → Fin 2 → ℝ)) :=
      {p | (∀ n, 30 ≤ p.1 0 n) ∧ ∀ n, p.2 0 n ≤ 10}
    opfSOVal sampleDispatchOPFClearing2 P_exo F_stat G_stat phi psi
        {b' | (b'.supplyVol, b'.demandVol) ∈ Wset ∧ (b'.supplyPrice, b'.demandPrice) ∈ Pset} =
      generalSOVal
        (opfInducedGeneralSO sampleDispatchOPFClearing2 P_exo F_stat G_stat phi psi
          Wset Pset bRef) := by
  intro bRef bPhys bVirt P_exo Pset
  refine opfSOVal_eq_generalSOVal_of_priceLawInvariant sampleDispatchOPFClearing2 P_exo
    (opfPriceDist sampleDispatchOPFClearing2 P_exo bRef) F_stat G_stat phi psi Wset Pset
    fun b _ hbP ↦ ?_
  rw [opfPriceDist_apply, opfPriceDist_apply,
    Measure.map_dirac' (measurable_opfInducedPrices_sampleDispatch b),
    Measure.map_dirac' (measurable_opfInducedPrices_sampleDispatch bRef)]
  congr 1
  simp only [opfInducedPrices_apply]
  have hS : sampleDispatchOPFClearing2.dayAheadLMP b bPhys bVirt !₂[5, 5] =
      WithLp.toLp 2 fun n ↦
        (bPhys 0).supplyPrice 0 n + ((!₂[5, 5] : EuclideanSpace ℝ (Fin 2)).ofLp n -
          (bVirt 0).supplyVol 0 n) :=
    sampleDispatchOPFClearing2_outOfMoney_priceTaker bPhys bVirt !₂[5, 5]
      (fun n ↦ by
        fin_cases n
        · have hbS := hbP.1 0
          simp [bPhys, bVirt] at hbS ⊢
          linarith
        · have hbS := hbP.1 1
          simp [bPhys, bVirt] at hbS ⊢
          linarith)
      (fun n ↦ by
        fin_cases n
        · have hbD := hbP.2 0
          simp [bPhys, bVirt] at hbD ⊢
          linarith
        · have hbD := hbP.2 1
          simp [bPhys, bVirt] at hbD ⊢
          linarith)
  have hR : sampleDispatchOPFClearing2.dayAheadLMP bRef bPhys bVirt !₂[5, 5] =
      WithLp.toLp 2 fun n ↦
        (bPhys 0).supplyPrice 0 n + ((!₂[5, 5] : EuclideanSpace ℝ (Fin 2)).ofLp n -
          (bVirt 0).supplyVol 0 n) :=
    sampleDispatchOPFClearing2_outOfMoney_priceTaker bPhys bVirt !₂[5, 5]
      (fun n ↦ by fin_cases n <;> simp [bRef, bPhys, bVirt] <;> norm_num)
      (fun n ↦ by fin_cases n <;> simp [bRef, bPhys, bVirt] <;> norm_num)
  rw [hS, hR]

/-! ### Revenue Stochastic Optimization and Mean-Expected Shortfall Model (Eqs. 4–5) -/

/-- Revenue stochastic optimization problem specializing `GeneralSO S N` to
`φ(Δ, λ, b) = ψ(Δ, λ, b) = bidClearedRevenue b (Δ, λ)` under joint price distribution `P`. -/
noncomputable def returnGeneralSO {S N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))) : GeneralSO S N where
  priceDist := P
  objFunctional := F_stat
  riskFunctional := G_stat
  phi := fun ω b ↦ bidClearedRevenue b ω
  psi := fun ω b ↦ bidClearedRevenue b ω
  volSet := Wset
  priceSet := Pset

theorem returnGeneralSO_def {S N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))) :
    returnGeneralSO P F_stat G_stat Wset Pset =
      { priceDist := P
        objFunctional := F_stat
        riskFunctional := G_stat
        phi := fun ω b ↦ bidClearedRevenue b ω
        psi := fun ω b ↦ bidClearedRevenue b ω
        volSet := Wset
        priceSet := Pset } := by
  rfl

/-- Feasibility characterization for `returnGeneralSO`. -/
theorem isFeasibleGeneralSO_returnGeneralSO_iff {S N : ℕ} (P : Measure (PricePairSpace N))
    (F_stat G_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b : ConvergenceBid S N) :
    IsFeasibleGeneralSO (returnGeneralSO P F_stat G_stat Wset Pset) b ↔
      G_stat P (fun ω ↦ bidClearedRevenue b ω) ≤ 0 ∧
        (b.supplyVol, b.demandVol) ∈ Wset ∧
        (b.supplyPrice, b.demandPrice) ∈ Pset := by
  rw [isFeasibleGeneralSO_iff _ b]
  rfl

/-- Risk-adjusted revenue trade-off formulation (`F = E - γ * R`, empty `G = 0`) as a special
case of `returnGeneralSO`. -/
noncomputable def tradeoffReturnGeneralSO {S N : ℕ} (P : Measure (PricePairSpace N))
    (E_stat R_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ) (gamma : ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))) : GeneralSO S N :=
  returnGeneralSO P (fun Q X ↦ E_stat Q X - gamma * R_stat Q X) (fun _ _ ↦ 0) Wset Pset

/-- Feasibility characterization for `tradeoffReturnGeneralSO`. -/
theorem isFeasibleGeneralSO_tradeoffReturnGeneralSO_iff {S N : ℕ}
    (P : Measure (PricePairSpace N))
    (E_stat R_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ) (gamma : ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b : ConvergenceBid S N) :
    IsFeasibleGeneralSO (tradeoffReturnGeneralSO P E_stat R_stat gamma Wset Pset) b ↔
      (b.supplyVol, b.demandVol) ∈ Wset ∧ (b.supplyPrice, b.demandPrice) ∈ Pset := by
  rw [tradeoffReturnGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff P _ _ Wset Pset b]
  simp only [le_refl, true_and]

/-- Risk minimization formulation with a lower bound `revMin` on expected revenue (`F = -R`,
`G = revMin - E`) as a special case of `returnGeneralSO`. -/
noncomputable def minRiskReturnGeneralSO {S N : ℕ} (P : Measure (PricePairSpace N))
    (E_stat R_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ) (revMin : ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ))) : GeneralSO S N :=
  returnGeneralSO P (fun Q X ↦ -R_stat Q X) (fun Q X ↦ revMin - E_stat Q X) Wset Pset

/-- Feasibility characterization for `minRiskReturnGeneralSO`. -/
theorem isFeasibleGeneralSO_minRiskReturnGeneralSO_iff {S N : ℕ}
    (P : Measure (PricePairSpace N))
    (E_stat R_stat : Measure (PricePairSpace N) → (PricePairSpace N → ℝ) → ℝ) (revMin : ℝ)
    (Wset Pset : Set ((Fin S → Fin N → ℝ) × (Fin S → Fin N → ℝ)))
    (b : ConvergenceBid S N) :
    IsFeasibleGeneralSO (minRiskReturnGeneralSO P E_stat R_stat revMin Wset Pset) b ↔
      revMin ≤ E_stat P (fun ω ↦ bidClearedRevenue b ω) ∧
        (b.supplyVol, b.demandVol) ∈ Wset ∧ (b.supplyPrice, b.demandPrice) ∈ Pset := by
  rw [minRiskReturnGeneralSO, isFeasibleGeneralSO_returnGeneralSO_iff P _ _ Wset Pset b, sub_nonpos]

/-- Expected cleared revenue of a single-segment convergence bid `b` under joint price measure
`P : Measure (PricePairSpace N)`. -/
noncomputable def returnESSOExpectedRev {N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid 1 N) : ℝ :=
  ∫ ω, bidClearedRevenue b ω ∂P

theorem returnESSOExpectedRev_def {N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid 1 N) :
    returnESSOExpectedRev P b = ∫ ω, bidClearedRevenue b ω ∂P :=
  by rfl

@[simp, grind =]
theorem returnESSOExpectedRev_apply {N : ℕ} (P : Measure (PricePairSpace N))
    (b : ConvergenceBid 1 N) :
    returnESSOExpectedRev P b = ∫ ω, bidClearedRevenue b ω ∂P :=
  by rfl

/-- Feasibility predicate for the single-segment mean-Expected Shortfall convergence bidding
problem (Eq. (5)) at quantile level `α` and risk upper bound `rho`. -/
def IsFeasibleReturnESSO {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (b : ConvergenceBid 1 N) : Prop :=
  ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) ≤ rho ∧
    (b.supplyVol, b.demandVol) ∈ Wset ∧
    (b.supplyPrice, b.demandPrice) ∈ Pset

theorem isFeasibleReturnESSO_def {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (b : ConvergenceBid 1 N) :
    IsFeasibleReturnESSO P α rho Wset Pset b ↔
      ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) ≤ rho ∧
        (b.supplyVol, b.demandVol) ∈ Wset ∧
        (b.supplyPrice, b.demandPrice) ∈ Pset :=
  by rfl

@[grind =]
theorem isFeasibleReturnESSO_iff {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (b : ConvergenceBid 1 N) :
    IsFeasibleReturnESSO P α rho Wset Pset b ↔
      ProbabilityTheory.rvExpectedShortfall P (1 - α) (fun ω ↦ -bidClearedRevenue b ω) ≤ rho ∧
        (b.supplyVol, b.demandVol) ∈ Wset ∧
        (b.supplyPrice, b.demandPrice) ∈ Pset :=
  by rfl

/-- Instantiation of `returnGeneralSO` representing the single-segment mean-Expected Shortfall
stochastic optimization problem (Eq. (5)). -/
noncomputable def returnESSOGeneralSO {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : GeneralSO 1 N :=
  returnGeneralSO P
    (fun Q X ↦ ∫ ω, X ω ∂Q)
    (fun Q X ↦ ProbabilityTheory.rvExpectedShortfall Q (1 - α) (fun ω ↦ -X ω) - rho)
    Wset Pset

/-- Feasibility in the mean-Expected Shortfall problem coincides with feasibility in
`returnESSOGeneralSO`. -/
theorem isFeasibleReturnESSO_iff_isFeasibleGeneralSO {N : ℕ}
    (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ)))
    (b : ConvergenceBid 1 N) :
    IsFeasibleReturnESSO P α rho Wset Pset b ↔
      IsFeasibleGeneralSO (returnESSOGeneralSO P α rho Wset Pset) b := by
  rw [isFeasibleReturnESSO_iff P α rho Wset Pset b, returnESSOGeneralSO,
    isFeasibleGeneralSO_returnGeneralSO_iff, sub_nonpos]

/-- Optimal expected revenue of the single-segment mean-Expected Shortfall convergence bidding
problem. -/
noncomputable def returnESSOVal {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) : ℝ :=
  sSup ((returnESSOExpectedRev P) '' {b | IsFeasibleReturnESSO P α rho Wset Pset b})

theorem returnESSOVal_def {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) :
    returnESSOVal P α rho Wset Pset =
      sSup ((returnESSOExpectedRev P) '' {b | IsFeasibleReturnESSO P α rho Wset Pset b}) := by
  rfl

/-- Optimal objective value `returnESSOVal` coincides with `generalSOVal` of
`returnESSOGeneralSO`. -/
theorem returnESSOVal_eq_generalSOVal {N : ℕ} (P : Measure (PricePairSpace N)) (α rho : ℝ)
    (Wset Pset : Set ((Fin 1 → Fin N → ℝ) × (Fin 1 → Fin N → ℝ))) :
    returnESSOVal P α rho Wset Pset =
      generalSOVal (returnESSOGeneralSO P α rho Wset Pset) := by
  rw [returnESSOVal_def, generalSOVal_def]
  congr 1
  ext y
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, (isFeasibleReturnESSO_iff_isFeasibleGeneralSO P α rho Wset Pset b).mp hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b, (isFeasibleReturnESSO_iff_isFeasibleGeneralSO P α rho Wset Pset b).mpr hb, rfl⟩

/-! ### Non-Degenerate 2-Node Price Measure Benchmark -/

/-- Two-node equiprobable empirical joint price distribution on `PricePairSpace 2` supported on
scenario `0`: `(Δ = (6, -4), λ = (32, 24))` and scenario `1`: `(Δ = (2, 2), λ = (28, 30))`. -/
noncomputable def samplePriceMeasure2 : Measure (PricePairSpace 2) :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[6, -4], !₂[32, 24]) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[2, 2], !₂[28, 30])

theorem samplePriceMeasure2_def :
    samplePriceMeasure2 =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[6, -4], !₂[32, 24]) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (!₂[2, 2], !₂[28, 30]) := by
  rfl

/-- `samplePriceMeasure2` is a genuine probability measure on `PricePairSpace 2`. -/
instance isProbabilityMeasure_samplePriceMeasure2 :
    IsProbabilityMeasure samplePriceMeasure2 where
  measure_univ := by
    simp only [samplePriceMeasure2, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      one_div]
    exact ENNReal.inv_two_add_inv_two

end Papers.arxiv_2210_06543
