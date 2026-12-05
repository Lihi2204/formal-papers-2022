module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junesoo Shin, Yannick Werner, Jalal
   Kazempour, "Modeling Gas Flow Directions as State Variables: Does it Provide More Flexibility
   to Power Systems?", arXiv:2204.11246 (v1), https://arxiv.org/abs/2204.11246v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11246.Formulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Compiled-Source Discrepancy Analyses and Concrete Two-Node Counterexamples

Formalization under standard Lean axioms of the two compiled-source formulation discrepancies in
`arXiv:2204.11246v1` together with concrete single-period two-node (`Fin 2`, `T = 1`) gas network
counterexamples and explicit feasibility witnesses for the physically repaired constraints.

## Main declarations

- **Discrepancy 1 — Nodal gas balance pipeline-flow indexing**:
  `literalGasBalanceUni_nonpos_demand_of_no_supplier`,
  `literalGasBalanceBi_nonpos_demand_of_no_supplier`, `twoNodeDemandGasNetwork`,
  `twoNodeDemandSchedule`, `twoNodeDemand_no_literalUni`, `twoNodeDemand_no_literalBi`,
  `twoNodeDemand_repairedUni_feasible`.
- **Discrepancy 2 — Passive-pipeline compressor inequality in bidirectional flow**:
  `literalCompressorBounded_nonneg_weymouthBi`,
  `literalCompressorBounded_nonneg_literalWeymouthBi`, `twoNodeReverseGasNetwork`,
  `twoNodeReverseSchedule`, `twoNodeReverse_no_literalBi`, `twoNodeReverse_activeBi_feasible`.

## Source correspondence

Corresponds to `2-Model.tex` (Subsections 2.2--2.4) and
`3-Tight_approx.tex`:
- Common gas network bounds: `\label{common_gas_constraints}`, `\label{g1}`--`\label{g3}`.
- Unidirectional Weymouth, linepack, and nodal gas balance: `\label{eq:Weymouth}`,
  `\label{LP_gas_bal}`.
- Bidirectional Weymouth, Big-$M$ flow splitting, linepack, and nodal gas balance:
  `\label{eq:MILP_Weymouth}`, `\label{MILP:q1}`--`\label{MILP:q7}`, `\label{MILP_gas_bal}`.

## Formalization Notes

1. In `\label{LP_gas_bal}` and `\label{MILP_gas_bal}` of `arXiv:2204.11246v1`, summing
   `(q^{\mathrm{in}} - q^{\mathrm{out}})` solely over `(m, u) ∈ \mathcal{Z}` equates pipeline
   linepack accumulation with net nodal pipeline outflow rather than routing
   `q^{\mathrm{in}}_{m, u}` out of `m` and `q^{\mathrm{out}}_{v, m}` into `m`; over a positive
   horizon with terminal non-depletion `\label{LP:h4}`, any node without local gas supply and with
   nonnegative GFPP consumption is forced to have nonpositive cumulative gas demand.
2. Enforcing `\label{g3}` (`pr_{u, t} ≤ \Gamma_{m, u} pr_{m, t}`) across passive pipelines with
   `\Gamma_{m, u} = 1` in the bidirectional model forces `pr_{u, t} ≤ pr_{m, t}`, which under
   nonnegative pressures and `\label{eq:MILP_Weymouth}` precludes reverse gas flow
   (`q_{m, u, t} < 0`).
-/

@[expose] public section

namespace Papers.arxiv_2204_11246

section Discrepancies

/-- Discrepancy 1 (unidirectional): over a positive planning horizon `0 < T`, at any gas node `m`
without local gas suppliers and with nonnegative GFPP gas consumption, literal nodal balance
`IsLiteralGasBalanceUni` combined with `IsLinepackUni` forces cumulative gas demand at `m` to be
nonpositive. -/
theorem literalGasBalanceUni_nonpos_demand_of_no_supplier
    {GNode GSupp GLoad Gen : Type*} [DecidableEq GNode] {T : ℕ}
    {net : GasNetwork GNode GSupp GLoad Gen T} {p : Gen → Fin T → ℝ}
    {s : UnidirectionalGasSchedule GNode GSupp T} (hT : 0 < T) (m : GNode)
    (hNoSupp : net.suppsAtNode m = ∅)
    (hGFPP : ∀ i ∈ net.gfppsAtNode m, ∀ t : Fin T, 0 ≤ net.convFactor i * p i t)
    (hBal : IsLiteralGasBalanceUni net p s) (hLP : IsLinepackUni net s) :
    ∑ t : Fin T, ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t ≤ 0 := by
  have hAt : ∀ t : Fin T, ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t =
      -(∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        ∑ e ∈ net.pipelines with e.1 = m, (s.qIn e t - s.qOut e t) := fun t ↦ by
    have ht := hBal m t; rw [hNoSupp, Finset.sum_empty] at ht; linarith
  simp_rw [hAt]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm (t := Finset.filter _ _)]
  have hGNonneg : 0 ≤ ∑ t : Fin T, ∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i hi ↦ hGFPP i hi t
  have hPNonneg : 0 ≤ ∑ e ∈ net.pipelines with e.1 = m, ∑ t : Fin T, (s.qIn e t - s.qOut e t) :=
    Finset.sum_nonneg fun e he ↦ by
      have heZ := (Finset.mem_filter.mp he).1
      linarith [(linepackUni_telescope_last (net := net) (s := s) (e := e) (hLP.2.1 e heZ) hT).1,
        hLP.2.2 e heZ hT]
  linarith

/-- Discrepancy 1 (bidirectional): over a positive planning horizon `0 < T`, at any gas node `m`
without local gas suppliers and with nonnegative GFPP gas consumption, literal nodal balance
`IsLiteralGasBalanceBi` combined with `IsLinepackBi` forces cumulative gas demand at `m` to be
nonpositive. -/
theorem literalGasBalanceBi_nonpos_demand_of_no_supplier
    {GNode GSupp GLoad Gen : Type*} [DecidableEq GNode] {T : ℕ}
    {net : GasNetwork GNode GSupp GLoad Gen T} {p : Gen → Fin T → ℝ}
    {s : BidirectionalGasSchedule GNode GSupp T} (hT : 0 < T) (m : GNode)
    (hNoSupp : net.suppsAtNode m = ∅)
    (hGFPP : ∀ i ∈ net.gfppsAtNode m, ∀ t : Fin T, 0 ≤ net.convFactor i * p i t)
    (hBal : IsLiteralGasBalanceBi net p s) (hLP : IsLinepackBi net s) :
    ∑ t : Fin T, ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t ≤ 0 := by
  have hAt : ∀ t : Fin T, ∑ d ∈ net.gLoadsAtNode m, net.gasDemand d t =
      -(∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t) -
        ∑ e ∈ net.pipelines with e.1 = m,
          (s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) := fun t ↦ by
    have ht := hBal m t; rw [hNoSupp, Finset.sum_empty] at ht; linarith
  simp_rw [hAt]
  rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_comm (t := Finset.filter _ _)]
  have hGNonneg : 0 ≤ ∑ t : Fin T, ∑ i ∈ net.gfppsAtNode m, net.convFactor i * p i t :=
    Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun i hi ↦ hGFPP i hi t
  have hPNonneg : 0 ≤ ∑ e ∈ net.pipelines with e.1 = m,
      ∑ t : Fin T, (s.qIn e t - s.qOut e t + s.qIn e.swap t - s.qOut e.swap t) :=
    Finset.sum_nonneg fun e he ↦ by
      have heZ := (Finset.mem_filter.mp he).1
      exact (linepackBi_telescope_last (net := net) (s := s) (e := e) (hLP.2.1 e heZ) hT).2.mp
        (hLP.2.2 e heZ hT)
  linarith

/-- Concrete single-period two-node (`Fin 2`, `T = 1`) gas network with supplier at node `0`,
positive demand `4` at sink node `1`, and passive pipeline `(0, 1)` (`Γ = 1`, `K = 1`, `S = 1`,
`H0 = 4`, `0 < prMin = 1 < prMax = 6`). -/
def twoNodeDemandGasNetwork : GasNetwork (Fin 2) Unit Unit Empty 1 :=
  ⟨{(0, 1)}, fun m ↦ if m = 0 then {()} else ∅, fun _ ↦ ∅, fun m ↦ if m = 1 then {()} else ∅,
    fun _ ↦ 1, fun _ ↦ 10, fun _ ↦ 1, fun _ ↦ 6, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4,
    Empty.elim, fun _ _ ↦ 4⟩

/-- Concrete unidirectional schedule for `twoNodeDemandGasNetwork` achieving steady-state Weymouth
flow `q = 4` between pressures `pr 0 = 5` and `pr 1 = 3`. -/
def twoNodeDemandSchedule : UnidirectionalGasSchedule (Fin 2) Unit 1 :=
  ⟨fun _ _ ↦ 4, fun m _ ↦ if m = 0 then 5 else 3, fun _ _ ↦ 4, fun _ _ ↦ 4, fun _ _ ↦ 4,
    fun _ _ ↦ 4⟩

/-- No unidirectional gas schedule satisfies both `IsLiteralGasBalanceUni` and `IsLinepackUni` on
`twoNodeDemandGasNetwork`. -/
theorem twoNodeDemand_no_literalUni :
    ¬∃ s : UnidirectionalGasSchedule (Fin 2) Unit 1,
      IsLiteralGasBalanceUni twoNodeDemandGasNetwork Empty.elim s ∧
        IsLinepackUni twoNodeDemandGasNetwork s := by
  rintro ⟨s, hBal, hLP⟩
  have hNonpos := literalGasBalanceUni_nonpos_demand_of_no_supplier
    (net := twoNodeDemandGasNetwork) (p := Empty.elim) (s := s) Nat.one_pos 1
    (by decide) (fun i ↦ i.elim) hBal hLP
  have hDem : (∑ t : Fin 1, ∑ d ∈ twoNodeDemandGasNetwork.gLoadsAtNode 1,
      twoNodeDemandGasNetwork.gasDemand d t) = 4 := by simp [twoNodeDemandGasNetwork]
  linarith

/-- No bidirectional gas schedule satisfies both `IsLiteralGasBalanceBi` and `IsLinepackBi` on
`twoNodeDemandGasNetwork`. -/
theorem twoNodeDemand_no_literalBi :
    ¬∃ s : BidirectionalGasSchedule (Fin 2) Unit 1,
      IsLiteralGasBalanceBi twoNodeDemandGasNetwork Empty.elim s ∧
        IsLinepackBi twoNodeDemandGasNetwork s := by
  rintro ⟨s, hBal, hLP⟩
  have hNonpos := literalGasBalanceBi_nonpos_demand_of_no_supplier
    (net := twoNodeDemandGasNetwork) (p := Empty.elim) (s := s) Nat.one_pos 1
    (by decide) (fun i ↦ i.elim) hBal hLP
  have hDem : (∑ t : Fin 1, ∑ d ∈ twoNodeDemandGasNetwork.gLoadsAtNode 1,
      twoNodeDemandGasNetwork.gasDemand d t) = 4 := by simp [twoNodeDemandGasNetwork]
  linarith

/-- `twoNodeDemandSchedule` satisfies all common bounds, passive Weymouth physics, unidirectional
flow and linepack constraints, and the repaired nodal gas balance on `twoNodeDemandGasNetwork`. -/
theorem twoNodeDemand_repairedUni_feasible :
    IsSupplyPressureBounded twoNodeDemandGasNetwork
        twoNodeDemandSchedule.g twoNodeDemandSchedule.pr ∧
      IsActiveCompressorBounded twoNodeDemandGasNetwork twoNodeDemandSchedule.pr ∧
      IsWeymouthUni twoNodeDemandGasNetwork twoNodeDemandSchedule ∧
      IsFlowUni twoNodeDemandGasNetwork twoNodeDemandSchedule ∧
      IsLinepackUni twoNodeDemandGasNetwork twoNodeDemandSchedule ∧
      IsGasBalanceUni twoNodeDemandGasNetwork Empty.elim twoNodeDemandSchedule := by
  refine ⟨⟨fun _ _ ↦ by norm_num [twoNodeDemandGasNetwork, twoNodeDemandSchedule],
      fun m _ ↦ by fin_cases m <;> norm_num [twoNodeDemandGasNetwork, twoNodeDemandSchedule]⟩,
    fun _ _ hGam ↦ (hGam rfl).elim,
    fun e he _ t ↦ by
      rw [Finset.mem_singleton.mp he]; fin_cases t
      norm_num [twoNodeDemandGasNetwork, twoNodeDemandSchedule],
    ⟨fun _ _ _ ↦ by norm_num [twoNodeDemandSchedule],
      fun _ _ _ ↦ by norm_num [twoNodeDemandSchedule]⟩,
    ⟨fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t
        norm_num [twoNodeDemandGasNetwork, twoNodeDemandSchedule],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t
        simpa [twoNodeDemandGasNetwork, twoNodeDemandSchedule] using
          (prevLinepack_zero (fun _ ↦ 4) (fun _ _ ↦ 4) (0, 1) Nat.one_pos).symm,
      fun _ _ _ ↦ by norm_num [twoNodeDemandGasNetwork, twoNodeDemandSchedule]⟩,
    fun m t ↦ by
      fin_cases m <;> fin_cases t <;>
        simp [twoNodeDemandGasNetwork, twoNodeDemandSchedule, Finset.filter_singleton]⟩

/-- Discrepancy 2: enforcing `IsLiteralCompressorBounded` on a passive pipeline `e ∈ net.pipelines`
with `net.gamma e = 1` and nonnegative downstream pressure `0 ≤ s.pr e.2 t` forces `0 ≤ s.q e t`
under `IsWeymouthBi` (and hence also under `IsLiteralWeymouthBi`), precluding reverse gas flow
`s.q e t < 0`. -/
theorem literalCompressorBounded_nonneg_weymouthBi
    {GNode GSupp GLoad Gen : Type*} {T : ℕ} {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : BidirectionalGasSchedule GNode GSupp T} {e : GNode × GNode} {t : Fin T}
    (hComp : IsLiteralCompressorBounded net s.pr) (hWey : IsWeymouthBi net s)
    (he : e ∈ net.pipelines) (hGam : net.gamma e = 1) (hPr : 0 ≤ s.pr e.2 t) : 0 ≤ s.q e t := by
  have hLe : s.pr e.2 t ≤ s.pr e.1 t := by
    have := hComp e he t; rwa [hGam, one_mul] at this
  have hProdNonneg : 0 ≤ s.q e t * |s.q e t| := by
    rw [hWey e he hGam t]; exact mul_nonneg (sq_nonneg _) (by nlinarith)
  by_contra hNeg; push Not at hNeg; rw [abs_of_neg hNeg] at hProdNonneg; nlinarith

/-- Corollary of `literalCompressorBounded_nonneg_weymouthBi` for `IsLiteralWeymouthBi`. -/
theorem literalCompressorBounded_nonneg_literalWeymouthBi
    {GNode GSupp GLoad Gen : Type*} {T : ℕ} {net : GasNetwork GNode GSupp GLoad Gen T}
    {s : BidirectionalGasSchedule GNode GSupp T} {e : GNode × GNode} {t : Fin T}
    (hComp : IsLiteralCompressorBounded net s.pr) (hWey : IsLiteralWeymouthBi net s)
    (he : e ∈ net.pipelines) (hGam : net.gamma e = 1) (hPr : 0 ≤ s.pr e.2 t) : 0 ≤ s.q e t :=
  literalCompressorBounded_nonneg_weymouthBi hComp (fun e' he' _ t' ↦ hWey e' he' t') he hGam hPr

/-- Concrete single-period two-node (`Fin 2`, `T = 1`) gas network with passive pipeline `(0, 1)`
(`Γ = 1`), gas supplier at node `1`, and positive gas demand `4` at node `0`, requiring reverse
flow from `1` to `0`. -/
def twoNodeReverseGasNetwork : GasNetwork (Fin 2) Unit Unit Empty 1 :=
  ⟨{(0, 1)}, fun m ↦ if m = 1 then {()} else ∅, fun _ ↦ ∅, fun m ↦ if m = 0 then {()} else ∅,
    fun _ ↦ 1, fun _ ↦ 10, fun _ ↦ 1, fun _ ↦ 6, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 4,
    Empty.elim, fun _ _ ↦ 4⟩

/-- Concrete bidirectional schedule for `twoNodeReverseGasNetwork` routing reverse Weymouth flow
`q (0, 1) 0 = -4 < 0` from node `1` (`pr 1 = 5`) to node `0` (`pr 0 = 3`). -/
def twoNodeReverseSchedule : BidirectionalGasSchedule (Fin 2) Unit 1 :=
  ⟨fun _ _ ↦ 4, fun m _ ↦ if m = 0 then 3 else 5, fun _ _ ↦ 4, fun _ _ ↦ -4, fun _ _ ↦ 0,
    fun _ _ ↦ 4, fun e _ ↦ if e = (1, 0) then 4 else 0,
    fun e _ ↦ if e = (1, 0) then 4 else 0, fun _ _ ↦ 0⟩

/-- On `twoNodeReverseGasNetwork`, enforcing `IsLiteralCompressorBounded` renders the bidirectional
gas system infeasible for every Big-$M$ constant `M : ℝ`. -/
theorem twoNodeReverse_no_literalBi (M : ℝ) :
    ¬∃ s : BidirectionalGasSchedule (Fin 2) Unit 1,
      IsSupplyPressureBounded twoNodeReverseGasNetwork s.g s.pr ∧
        IsLiteralCompressorBounded twoNodeReverseGasNetwork s.pr ∧
        IsWeymouthBi twoNodeReverseGasNetwork s ∧ IsFlowSplitBi twoNodeReverseGasNetwork M s ∧
        IsLinepackBi twoNodeReverseGasNetwork s ∧
        IsGasBalanceBi twoNodeReverseGasNetwork Empty.elim s := by
  rintro ⟨s, hSP, hComp, hWey, hSplit, hLP, hBal⟩
  have he : ((0 : Fin 2), (1 : Fin 2)) ∈ twoNodeReverseGasNetwork.pipelines := by decide
  have hPr1 : 0 ≤ s.pr 1 0 := by
    have := (hSP.2 1 0).1; simp only [twoNodeReverseGasNetwork] at this; linarith
  have hqNonneg := literalCompressorBounded_nonneg_weymouthBi hComp hWey he rfl hPr1
  have hqDecomp := hSplit.1 (0, 1) he 0
  have hqPosAvg := hSplit.2.2.2.1 (0, 1) he 0
  have hqNegAvg := hSplit.2.2.2.2.1 (0, 1) he 0
  have hDyn := hLP.2.1 (0, 1) he ⟨0, Nat.one_pos⟩
  rw [prevLinepack_zero] at hDyn
  have hTerm : twoNodeReverseGasNetwork.initLinepack (0, 1) ≤ s.h (0, 1) 0 :=
    hLP.2.2 (0, 1) he Nat.one_pos
  have hBal0 := hBal 0 0
  simp only [Prod.swap_prod_mk, Fin.zero_eta] at hqNegAvg hDyn
  have hBalSimp : -(s.qIn (0, 1) 0 - s.qOut (1, 0) 0) = 4 := by
    have hF1 : Finset.filter (fun e : Fin 2 × Fin 2 ↦ e.1 = 0) {(0, 1)} = {(0, 1)} := by decide
    have hF2 : Finset.filter (fun e : Fin 2 × Fin 2 ↦ e.2 = 0) {(0, 1)} = ∅ := by decide
    simpa [twoNodeReverseGasNetwork, hF1, hF2] using hBal0
  linarith

/-- Replacing `IsLiteralCompressorBounded` by `IsActiveCompressorBounded` on
`twoNodeReverseGasNetwork` restores feasibility, witnessed explicitly by `twoNodeReverseSchedule`
with `M = 10` and strict reverse flow `twoNodeReverseSchedule.q (0, 1) 0 < 0`. -/
theorem twoNodeReverse_activeBi_feasible :
    twoNodeReverseSchedule.q (0, 1) 0 < 0 ∧
      IsSupplyPressureBounded twoNodeReverseGasNetwork
        twoNodeReverseSchedule.g twoNodeReverseSchedule.pr ∧
      IsActiveCompressorBounded twoNodeReverseGasNetwork twoNodeReverseSchedule.pr ∧
      IsWeymouthBi twoNodeReverseGasNetwork twoNodeReverseSchedule ∧
      IsFlowSplitBi twoNodeReverseGasNetwork 10 twoNodeReverseSchedule ∧
      IsLinepackBi twoNodeReverseGasNetwork twoNodeReverseSchedule ∧
      IsGasBalanceBi twoNodeReverseGasNetwork Empty.elim twoNodeReverseSchedule := by
  refine ⟨by norm_num [twoNodeReverseSchedule],
    ⟨fun _ _ ↦ by norm_num [twoNodeReverseGasNetwork, twoNodeReverseSchedule],
      fun m _ ↦ by fin_cases m <;> norm_num [twoNodeReverseGasNetwork, twoNodeReverseSchedule]⟩,
    fun _ _ hGam ↦ (hGam rfl).elim, fun e he _ t ↦ by
      rw [Finset.mem_singleton.mp he]; fin_cases t
      norm_num [twoNodeReverseGasNetwork, twoNodeReverseSchedule],
    ⟨fun _ _ _ ↦ by norm_num [twoNodeReverseSchedule],
      fun _ _ _ ↦ by norm_num [twoNodeReverseSchedule],
      fun _ _ _ ↦ by norm_num [twoNodeReverseSchedule],
      fun e he t ↦ by rw [Finset.mem_singleton.mp he]; fin_cases t; simp [twoNodeReverseSchedule],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t; norm_num [twoNodeReverseSchedule],
      fun _ _ hGam ↦ (hGam rfl).elim, fun _ _ _ ↦ Optimization.isBinary_zero⟩,
    ⟨fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t
        norm_num [twoNodeReverseGasNetwork, twoNodeReverseSchedule],
      fun e he t ↦ by
        rw [Finset.mem_singleton.mp he]; fin_cases t
        simpa [twoNodeReverseGasNetwork, twoNodeReverseSchedule] using
          (prevLinepack_zero (fun _ ↦ 4) (fun _ _ ↦ 4) (0, 1) Nat.one_pos).symm,
      fun _ _ _ ↦ by norm_num [twoNodeReverseGasNetwork, twoNodeReverseSchedule]⟩,
    fun m t ↦ by fin_cases m <;> fin_cases t <;>
      simp [twoNodeReverseGasNetwork, twoNodeReverseSchedule, Finset.filter_singleton]⟩

end Discrepancies

end Papers.arxiv_2204_11246
