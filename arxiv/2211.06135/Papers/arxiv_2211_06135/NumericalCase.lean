module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Shijie Zhu, Yifei Wang, Boyu Han,
   Xiaohe He, "Optimal Demand Shut-offs of AC Microgrid using AO-SBQP Method", arXiv:2211.06135,
   https://arxiv.org/abs/2211.06135. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06135.RelaxedAO2

import Mathlib.Algebra.Order.Star.Real

/-!
# Intended-Domain Witnesses, Errata Counterexamples, and IEEE 30-Bus Case Study

Concrete non-degenerate steady-state AC microgrid witness on the modified IEEE 5-bus network,
exact finite-dimensional counterexamples illustrating the four source discrepancies in Section
4.1–4.2,
and the modified IEEE 30-bus case study dimensions, Table 1–3 numerical consistency, and rounding
certificates from Section 5 of Xu Du, Shijie Zhu, Yifei Wang, Boyu Han, and Xiaohe He, *Optimal
Demand Shut-offs of AC Microgrid using AO-SBQP Method* (`arXiv:2211.06135`,
`ifacconf.tex`).

## Main declarations

- **Modified IEEE 5-bus AC microgrid intended-domain witness**:
  - `Papers.«arxiv-2211.06135».ieee5BusMicrogrid`,
    `Papers.«arxiv-2211.06135».ieee5BusOperatingState`,
    `Papers.«arxiv-2211.06135».ieee5BusOperatingInput`,
    `Papers.«arxiv-2211.06135».ieee5BusOperatingSwitch`,
    `Papers.«arxiv-2211.06135».hasPositiveRanks_ieee5BusMicrogrid`,
    `Papers.«arxiv-2211.06135».isLimitedSupply_ieee5BusMicrogrid`,
    `Papers.«arxiv-2211.06135».isPowerBalance_ieee5BusOperating`,
    `Papers.«arxiv-2211.06135».isMBNLPFeasible_ieee5BusOperating`,
    `Papers.«arxiv-2211.06135».isMPCCFeasible_ieee5BusOperating`,
    `Papers.«arxiv-2211.06135».not_isBQPFeasible_pos_jac_ieee5BusOperating`.
- **Concrete counterexamples for Section 4.1–4.2 errata and local convergence**:
  - `Papers.«arxiv-2211.06135».exists_bqpKKT_nonzero_active_box_rhs_fin2`,
    `Papers.«arxiv-2211.06135».exists_fullRowRank_not_hasBQPLICQ_fin2`,
    `Papers.«arxiv-2211.06135».exists_line_search_ratio_worsens_penalty_fin2`,
    `Papers.«arxiv-2211.06135».exists_bqp_local_convergence_witness_fin2`.
- **Modified IEEE 30-bus case study and Tables 1–3 (Section 5)**:
  - `Papers.«arxiv-2211.06135».ieee30GenBuses`,
    `Papers.«arxiv-2211.06135».ieee30ActiveDemands`,
    `Papers.«arxiv-2211.06135».card_ieee30GenBuses`,
    `Papers.«arxiv-2211.06135».card_ieee30ActiveDemands`,
    `Papers.«arxiv-2211.06135».ieee30_state_dim`,
    `Papers.«arxiv-2211.06135».ieee30_input_dim`,
    `Papers.«arxiv-2211.06135».ieee30_switch_dim`,
    `Papers.«arxiv-2211.06135».ieee30_phys_constraint_dim`,
    `Papers.«arxiv-2211.06135».ieee30_overdetermined`,
    `Papers.«arxiv-2211.06135».ieee30OptimalGenInput`,
    `Papers.«arxiv-2211.06135».sum_ieee30OptimalGenInput_pGen`,
    `Papers.«arxiv-2211.06135».sum_ieee30OptimalGenInput_qGen`,
    `Papers.«arxiv-2211.06135».table1_rounding_guarantees`.

## Source correspondence

Anchored to `ifacconf.tex` (`arXiv:2211.06135`):

- Section 2 (`\label{fig:ieee5bus}`, lines 204–211) and Section 3 (`\label{sec:model}`, lines
  306–387): non-degenerate AC microgrid operating point on `ieee5BusNetwork`
  (`ieee5BusMicrogrid`, `isMBNLPFeasible_ieee5BusOperating`, `isMPCCFeasible_ieee5BusOperating`).
- Section 4.1 (`\label{eq:BQP:affcons}`), Section 4.2 (`\label{prop::LICQ}`,
  `\label{eq:larg of BQP}`, `\label{eq:convergence}`): finite-dimensional counterexamples and
  local basin witness (`not_isBQPFeasible_pos_jac_ieee5BusOperating`,
  `exists_bqpKKT_nonzero_active_box_rhs_fin2`, `exists_fullRowRank_not_hasBQPLICQ_fin2`,
  `exists_line_search_ratio_worsens_penalty_fin2`,
  `exists_bqp_local_convergence_witness_fin2`).
- Section 5.1–5.2 (`\label{sec: numerical result}`, `\label{table:comparison1}`,
  `\label{table:comparison2}`, `\label{table:optimal inputs}`, lines 667–804): modified IEEE
  30-bus dimensions (`60`, `12`, `30`, `264`), overdetermined BQP system `30 < 264`, Table 3
  generator dispatch totals (`1.609` p.u. active, `0.778` p.u. reactive), and Table 1–2
  rounding error certificates.
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Papers.arxiv_2211_06135

open Optimization Complementarity UnitCommitment

/-! ### 1. Non-Degenerate Intended-Domain Witness on the Modified IEEE 5-Bus Microgrid -/

section IEEE5BusWitness

/-- Nominal active power demand $p^d = (1/2, 3/2, 3)$ on `ieee5BusNetwork.demBuses = {1, 2, 3}`. -/
noncomputable def ieee5BusPDemFun : ieee5BusNetwork.demBuses → ℝ :=
  fun k ↦ if k.1 = 1 then 1 / 2 else if k.1 = 2 then 3 / 2 else 3

/-- Nominal reactive power demand $q^d = (1, 1, 2)$ on `ieee5BusNetwork.demBuses = {1, 2, 3}`. -/
def ieee5BusQDemFun : ieee5BusNetwork.demBuses → ℝ :=
  fun k ↦ if k.1 = 1 then 1 else if k.1 = 2 then 1 else 2

/-- Consumer priority ranks $r = (3, 2, 1)$ on `ieee5BusNetwork.demBuses = {1, 2, 3}`. -/
def ieee5BusRankFun : ieee5BusNetwork.demBuses → ℝ :=
  fun k ↦ if k.1 = 1 then 3 else if k.1 = 2 then 2 else 1

/-- Upper generator active and reactive power limits on
`ieee5BusNetwork.genBuses = {0, 2, 3, 4}`. -/
noncomputable def ieee5BusUHi : GenInput ieee5BusNetwork.genBuses where
  pGen k := if k.1 = 0 then 1 else if k.1 = 2 then 2 else 1 / 2
  qGen k := if k.1 = 0 then 2 else if k.1 = 2 then 2 else 1

/-- Lower generator active and reactive power limits on
`ieee5BusNetwork.genBuses = {0, 2, 3, 4}`. -/
def ieee5BusULo : GenInput ieee5BusNetwork.genBuses where
  pGen _ := 0
  qGen _ := -1

/-- Lower bus voltage-angle state box bound ($v_k \ge 1/2$, $\theta_k \ge -1$) on `Fin 5`. -/
noncomputable def ieee5BusXLo : ACBusState (Fin 5) where
  volt _ := 1 / 2
  angle _ := -1

/-- Upper bus voltage-angle state box bound ($v_k \le 3/2$, $\theta_k \le 1$) on `Fin 5`. -/
noncomputable def ieee5BusXHi : ACBusState (Fin 5) where
  volt _ := 3 / 2
  angle _ := 1

/-- Non-degenerate steady-state AC microgrid instance built on `ieee5BusNetwork` (`5` buses, `6`
undirected inductive lines, `4` generator buses, `3` demand buses) with limited generation
capacity (`4 < 5` p.u.) and strictly separated state/input box bounds. -/
noncomputable def ieee5BusMicrogrid : ACMicrogrid (Fin 5) where
  net := ieee5BusNetwork
  pDem := ieee5BusPDemFun
  qDem := ieee5BusQDemFun
  rank := ieee5BusRankFun
  xLo := ieee5BusXLo
  xHi := ieee5BusXHi
  uLo := ieee5BusULo
  uHi := ieee5BusUHi

lemma ieee5BusMicrogrid_net : ieee5BusMicrogrid.net = ieee5BusNetwork := rfl
lemma ieee5BusMicrogrid_pDem : ieee5BusMicrogrid.pDem = ieee5BusPDemFun := rfl
lemma ieee5BusMicrogrid_qDem : ieee5BusMicrogrid.qDem = ieee5BusQDemFun := rfl
lemma ieee5BusMicrogrid_rank : ieee5BusMicrogrid.rank = ieee5BusRankFun := rfl
lemma ieee5BusMicrogrid_xLo : ieee5BusMicrogrid.xLo = ieee5BusXLo := rfl
lemma ieee5BusMicrogrid_xHi : ieee5BusMicrogrid.xHi = ieee5BusXHi := rfl
lemma ieee5BusMicrogrid_uLo : ieee5BusMicrogrid.uLo = ieee5BusULo := rfl
lemma ieee5BusMicrogrid_uHi : ieee5BusMicrogrid.uHi = ieee5BusUHi := rfl

/-- Non-flat bus voltage-angle operating state on `ieee5BusMicrogrid`: $v = (1, 1/2, 1, 1, 1)$
and $\theta = 0$, incurring strictly positive ohmic active and reactive network losses. -/
noncomputable def ieee5BusOperatingState : ACBusState (Fin 5) where
  volt k := if k = 1 then 1 / 2 else 1
  angle _ := 0

/-- Generator dispatch $u = (p^g, q^g)$ on `ieee5BusNetwork` matching `ieee5BusOperatingState`
and `ieee5BusOperatingSwitch`: $(1/2, 1)$ at bus `0`, $(2, 2)$ at bus `2`, and $(0, 0)$ at buses
`3, 4`. -/
noncomputable def ieee5BusOperatingInput : GenInput ieee5BusNetwork.genBuses where
  pGen k := if k.1 = 0 then 1 / 2 else if k.1 = 2 then 2 else 0
  qGen k := if k.1 = 0 then 1 else if k.1 = 2 then 2 else 0

/-- Binary demand-switch vector on `ieee5BusNetwork.demBuses = {1, 2, 3}`: demands `1` and `2`
supplied ($y_1 = y_2 = 1$), demand `3` shed ($y_3 = 0$). -/
def ieee5BusOperatingSwitch : ieee5BusNetwork.demBuses → ℝ :=
  fun k ↦ if k.1 = 3 then 0 else 1

/-- `ieee5BusMicrogrid` has strictly positive consumer priority ranks ($r = (3, 2, 1)$). -/
theorem hasPositiveRanks_ieee5BusMicrogrid : ieee5BusMicrogrid.HasPositiveRanks := by
  intro k
  fin_cases k <;> simp [ieee5BusMicrogrid_rank, ieee5BusRankFun]

/-- `ieee5BusMicrogrid` has nonnegative active demands ($p^d = (1/2, 3/2, 3)$). -/
theorem hasNonnegDemands_ieee5BusMicrogrid : ieee5BusMicrogrid.HasNonnegDemands := by
  intro k
  fin_cases k <;> simp only [ieee5BusMicrogrid_pDem, ieee5BusPDemFun] <;> norm_num

/-- `ieee5BusMicrogrid` satisfies box-bound consistency $\underline{x} \le \overline{x}$ and
$\underline{u} \le \overline{u}$. -/
theorem hasValidBounds_ieee5BusMicrogrid : ieee5BusMicrogrid.HasValidBounds := by
  refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
  · fin_cases k <;> simp only [ieee5BusMicrogrid_xLo, ieee5BusMicrogrid_xHi,
      ieee5BusXLo, ieee5BusXHi] <;> norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_xLo, ieee5BusMicrogrid_xHi,
      ieee5BusXLo, ieee5BusXHi] <;> norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_uLo, ieee5BusMicrogrid_uHi,
      ieee5BusULo, ieee5BusUHi] <;> norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_uLo, ieee5BusMicrogrid_uHi,
      ieee5BusULo, ieee5BusUHi] <;> norm_num

private lemma sum_ieee5Bus_uHi_pGen :
    ∑ k : ieee5BusNetwork.genBuses, ieee5BusUHi.pGen k = 4 := by
  simp only [ieee5BusUHi]
  rw [Finset.sum_coe_sort ieee5BusNetwork.genBuses
    (fun k ↦ if k = 0 then 1 else if k = 2 then 2 else 1 / 2)]
  have hgen : ieee5BusNetwork.genBuses = {0, 2, 3, 4} := rfl
  rw [hgen]
  norm_num

private lemma sum_ieee5Bus_pDem :
    ∑ k : ieee5BusNetwork.demBuses, ieee5BusPDemFun k = 5 := by
  simp only [ieee5BusPDemFun]
  rw [Finset.sum_coe_sort ieee5BusNetwork.demBuses
    (fun k ↦ if k = 1 then 1 / 2 else if k = 2 then 3 / 2 else 3)]
  have hdem : ieee5BusNetwork.demBuses = {1, 2, 3} := rfl
  rw [hdem]
  norm_num

/-- `ieee5BusMicrogrid` satisfies the limited-supply condition
$\sum_{k \in \mathcal{G}} \overline{p_k^g} = 4 < 5 = \sum_{k \in \mathcal{D}} p_k^d$. -/
theorem isLimitedSupply_ieee5BusMicrogrid : ieee5BusMicrogrid.IsLimitedSupply := by
  rw [isLimitedSupply_iff]
  change ∑ k : ieee5BusNetwork.genBuses, ieee5BusUHi.pGen k <
    ∑ k : ieee5BusNetwork.demBuses, ieee5BusPDemFun k
  rw [sum_ieee5Bus_uHi_pGen, sum_ieee5Bus_pDem]
  norm_num

/-- `ieee5BusOperatingSwitch` is binary (`{0, 1}`-valued). -/
theorem isBinaryVec_ieee5BusOperatingSwitch :
    UnitCommitment.IsBinaryVec ieee5BusOperatingSwitch := by
  rw [UnitCommitment.isBinaryVec_iff]
  intro k
  fin_cases k <;> simp [ieee5BusOperatingSwitch]

private lemma ieee5Bus_activeBalance (k : Fin 5) :
    ieee5BusNetwork.nodalPowerFlow ieee5BusOperatingState k 0 =
      ieee5BusMicrogrid.netPowerSupply ieee5BusOperatingInput ieee5BusOperatingSwitch k 0 := by
  rw [nodalPowerFlow_apply_zero, nodalActiveFlow_def, neighbors_def,
    netPowerSupply_apply_zero ieee5BusMicrogrid ieee5BusOperatingInput ieee5BusOperatingSwitch k,
    netActiveSupply_def ieee5BusMicrogrid ieee5BusOperatingInput ieee5BusOperatingSwitch k,
    pGenAtBus_def ieee5BusMicrogrid ieee5BusOperatingInput k,
    pDemAtBus_def ieee5BusMicrogrid ieee5BusOperatingSwitch k]
  change ∑ l ∈ Finset.univ.filter (fun l ↦ (k, l) ∈ ieee5BusNetwork.lines),
      ieee5BusNetwork.lineActiveFlow ieee5BusOperatingState k l =
    (if hk : k ∈ ieee5BusNetwork.genBuses then ieee5BusOperatingInput.pGen ⟨k, hk⟩ else 0) -
      if hk : k ∈ ieee5BusNetwork.demBuses then
        ieee5BusOperatingSwitch ⟨k, hk⟩ ^ 2 * ieee5BusPDemFun ⟨k, hk⟩
      else 0
  simp only [lineActiveFlow_def, angleDiff_def, ieee5BusOperatingState, ieee5BusNetwork_def,
    ieee5BusOperatingInput, ieee5BusOperatingSwitch, ieee5BusPDemFun, Matrix.of_apply]
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := rfl
  rw [huniv]
  fin_cases k <;> simp [-Finset.sum_boole, ieee5BusLines_def, Finset.sum_filter] <;> norm_num

private lemma ieee5Bus_reactiveBalance (k : Fin 5) :
    ieee5BusNetwork.nodalPowerFlow ieee5BusOperatingState k 1 =
      ieee5BusMicrogrid.netPowerSupply ieee5BusOperatingInput ieee5BusOperatingSwitch k 1 := by
  rw [nodalPowerFlow_apply_one, nodalReactiveFlow_def, neighbors_def,
    netPowerSupply_apply_one ieee5BusMicrogrid ieee5BusOperatingInput ieee5BusOperatingSwitch k,
    netReactiveSupply_def ieee5BusMicrogrid ieee5BusOperatingInput ieee5BusOperatingSwitch k,
    qGenAtBus_def ieee5BusMicrogrid ieee5BusOperatingInput k,
    qDemAtBus_def ieee5BusMicrogrid ieee5BusOperatingSwitch k]
  change ∑ l ∈ Finset.univ.filter (fun l ↦ (k, l) ∈ ieee5BusNetwork.lines),
      ieee5BusNetwork.lineReactiveFlow ieee5BusOperatingState k l =
    (if hk : k ∈ ieee5BusNetwork.genBuses then ieee5BusOperatingInput.qGen ⟨k, hk⟩ else 0) -
      if hk : k ∈ ieee5BusNetwork.demBuses then
        ieee5BusOperatingSwitch ⟨k, hk⟩ ^ 2 * ieee5BusQDemFun ⟨k, hk⟩
      else 0
  simp only [lineReactiveFlow_def, angleDiff_def, ieee5BusOperatingState, ieee5BusNetwork_def,
    ieee5BusOperatingInput, ieee5BusOperatingSwitch, ieee5BusQDemFun, Matrix.of_apply]
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := rfl
  rw [huniv]
  fin_cases k <;> simp [ieee5BusLines_def, Finset.sum_filter] <;> norm_num

/-- `(ieee5BusOperatingState, ieee5BusOperatingInput, ieee5BusOperatingSwitch)` satisfies all 10
nonlinear AC power-flow equations $P_k(x) = S_k(u, y)$ across `Fin 5` exactly. -/
theorem isPowerBalance_ieee5BusOperating :
    ieee5BusMicrogrid.IsPowerBalance ieee5BusOperatingState ieee5BusOperatingInput
      ieee5BusOperatingSwitch := by
  change ∀ k, ieee5BusNetwork.nodalPowerFlow ieee5BusOperatingState k =
    ieee5BusMicrogrid.netPowerSupply ieee5BusOperatingInput ieee5BusOperatingSwitch k
  intro k
  ext i
  fin_cases i
  · exact ieee5Bus_activeBalance k
  · exact ieee5Bus_reactiveBalance k

/-- `(ieee5BusOperatingState, ieee5BusOperatingInput, ieee5BusOperatingSwitch)` is MBNLP-feasible
and achieves weighted demand objective $f = 3 \cdot (1/2) + 2 \cdot (3/2) + 0 = 9/2$. -/
theorem isMBNLPFeasible_ieee5BusOperating :
    ieee5BusMicrogrid.IsMBNLPFeasible ieee5BusOperatingState ieee5BusOperatingInput
      ieee5BusOperatingSwitch ∧
      ieee5BusMicrogrid.mbnlpObj ieee5BusOperatingSwitch = 9 / 2 := by
  refine ⟨(isMBNLPFeasible_iff _ _ _ _).mpr ⟨isPowerBalance_ieee5BusOperating,
    ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩,
    ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩,
    isBinaryVec_ieee5BusOperatingSwitch⟩, ?_⟩
  · fin_cases k <;> simp only [ieee5BusMicrogrid_xLo, ieee5BusXLo, ieee5BusOperatingState] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_xLo, ieee5BusXLo, ieee5BusOperatingState] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_xHi, ieee5BusXHi, ieee5BusOperatingState] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_xHi, ieee5BusXHi, ieee5BusOperatingState] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_uLo, ieee5BusULo, ieee5BusOperatingInput] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_uLo, ieee5BusULo, ieee5BusOperatingInput] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_uHi, ieee5BusUHi, ieee5BusOperatingInput] <;>
      norm_num
  · fin_cases k <;> simp only [ieee5BusMicrogrid_uHi, ieee5BusUHi, ieee5BusOperatingInput] <;>
      norm_num
  · change ∑ k : ieee5BusNetwork.demBuses,
      ieee5BusOperatingSwitch k * ieee5BusRankFun k * ieee5BusPDemFun k = 9 / 2
    simp only [ieee5BusOperatingSwitch, ieee5BusRankFun, ieee5BusPDemFun]
    rw [Finset.sum_coe_sort ieee5BusNetwork.demBuses (fun k ↦
      (if k = 3 then (0 : ℝ) else 1) *
        (if k = 1 then 3 else if k = 2 then 2 else 1) *
        (if k = 1 then 1 / 2 else if k = 2 then 3 / 2 else 3))]
    have hdem : ieee5BusNetwork.demBuses = {1, 2, 3} := rfl
    rw [hdem]
    norm_num

/-- `(ieee5BusOperatingState, ieee5BusOperatingInput, ieee5BusOperatingSwitch)` is MPCC-feasible
and its MPCC objective equals `9 / 2`. -/
theorem isMPCCFeasible_ieee5BusOperating :
    ieee5BusMicrogrid.IsMPCCFeasible ieee5BusOperatingState ieee5BusOperatingInput
      ieee5BusOperatingSwitch ∧
      ieee5BusMicrogrid.mpccObj ieee5BusOperatingState ieee5BusOperatingInput
        ieee5BusOperatingSwitch = 9 / 2 := by
  obtain ⟨hmbnlp, hobj⟩ := isMBNLPFeasible_ieee5BusOperating
  exact ⟨(isMPCCFeasible_iff_isMBNLPFeasible _ _ _ _).mpr hmbnlp,
    (mpccObj_eq_mbnlpObj_of_isMBNLPFeasible isLineSupported_ieee5BusNetwork hmbnlp).trans hobj⟩

/-- On `ieee5BusOperatingState`, the negated Jacobian linearization (`A = -∇_y C`, `b = -C`) is
feasible at `ieee5BusOperatingSwitch`, whereas the un-negated Jacobian linearization (`A = ∇_y C`,
`b = C` from `\eqref{eq:BQP:affcons}`) is infeasible for every vector `y`. -/
theorem not_isBQPFeasible_pos_jac_ieee5BusOperating (y : ieee5BusNetwork.demBuses → ℝ) :
    IsBQPFeasible (-ieee5BusMicrogrid.physConstraintJacY ieee5BusOperatingSwitch)
        (-ieee5BusMicrogrid.physConstraintVec ieee5BusOperatingState ieee5BusOperatingInput
          ieee5BusOperatingSwitch)
        ieee5BusOperatingSwitch ieee5BusOperatingSwitch ∧
      ¬ IsBQPFeasible (ieee5BusMicrogrid.physConstraintJacY ieee5BusOperatingSwitch)
        (ieee5BusMicrogrid.physConstraintVec ieee5BusOperatingState ieee5BusOperatingInput
          ieee5BusOperatingSwitch)
        ieee5BusOperatingSwitch y := by
  have hC : ∀ idx, ieee5BusMicrogrid.physConstraintVec ieee5BusOperatingState
      ieee5BusOperatingInput ieee5BusOperatingSwitch idx ≤ 0 :=
    ((isMPCCFeasible_iff _ _ _ _).mp isMPCCFeasible_ieee5BusOperating.1).1
  refine ⟨isBQPFeasible_neg_jac_of_physConstraintVec_nonpos ieee5BusMicrogrid hC
      (isUnitBoxVec_of_isBinaryVec isBinaryVec_ieee5BusOperatingSwitch),
    not_isBQPFeasible_pos_jac_of_lt_bounds ieee5BusMicrogrid ieee5BusOperatingState
      ieee5BusOperatingInput ieee5BusOperatingSwitch y ⟨0, ?_⟩⟩
  simp only [ieee5BusMicrogrid_xLo, ieee5BusMicrogrid_xHi, ieee5BusXLo, ieee5BusXHi]
  norm_num

end IEEE5BusWitness

/-! ### 2. Concrete Counterexamples for Section 4.1–4.2 Errata and Local Basin Convergence -/

section ErrataCounterexamples

/-- **Counterexample to KKT active box-constraint RHS (`\eqref{eq:larg of BQP}`, Erratum 2)**:
on `D = Fin 2` with $Q = -I_2$, $g = (-1, 1)^\top$, $\tilde{y} = (1/4, 3/4)^\top$, $\rho = 1$,
and $A = 0, b = 0$, the binary vector $y^* = (0, 1)^\top$ is the unique global maximizer and
satisfies `IsBQPKKT` with lower bound active at index `0` ($y^*_0 = 0$) and upper bound active at
index `1` ($1 - y^*_1 = 0$), yet the active step coordinates equal
$\Delta y^*_0 = -1/4 \neq 0$ and $-\Delta y^*_1 = -1/4 \neq 0$. -/
theorem exists_bqpKKT_nonzero_active_box_rhs_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (g yTilde yStar : Fin 2 → ℝ) (ρ : ℝ)
      (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ)
      (lam : Fin 1 → ℝ) (mu gamma : Fin 2 → ℝ),
      IsBQPSubproblemOpt Q g yTilde ρ A b yTilde yStar ∧
      IsBQPKKT Q g yTilde ρ A b yStar lam mu gamma ∧
      yStar 0 = 0 ∧ (yStar - yTilde) 0 ≠ 0 ∧
      1 - yStar 1 = 0 ∧ -(yStar - yTilde) 1 ≠ 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let g : Fin 2 → ℝ := ![-1, 1]
  let yTilde : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let yStar : Fin 2 → ℝ := ![0, 1]
  let A : Matrix (Fin 1) (Fin 2) ℝ := 0
  let b : Fin 1 → ℝ := 0
  let lam : Fin 1 → ℝ := 0
  let mu : Fin 2 → ℝ := ![5 / 4, 0]
  let gamma : Fin 2 → ℝ := ![0, 5 / 4]
  have hfeas : IsBQPFeasible A b yTilde yStar := by
    rw [isBQPFeasible_iff]
    refine ⟨fun i ↦ by fin_cases i; simp [A, b], ?_⟩
    rw [isUnitBoxVec_iff]
    intro k; fin_cases k <;> norm_num [yStar]
  have hkkt : IsBQPKKT Q g yTilde 1 A b yStar lam mu gamma := by
    refine ⟨hfeas, fun i ↦ by fin_cases i; norm_num [lam],
      fun k ↦ by fin_cases k <;> norm_num [mu],
      fun k ↦ by fin_cases k <;> norm_num [gamma],
      fun i ↦ by fin_cases i; simp [A, b, lam],
      fun k ↦ by fin_cases k <;> norm_num [mu, yStar],
      fun k ↦ by fin_cases k <;> norm_num [gamma, yStar], ?_⟩
    ext k
    fin_cases k
    · simp [Q, g, yTilde, yStar, A, lam, mu, gamma, complPenaltyGrad_def, Matrix.neg_mulVec,
        Matrix.one_mulVec, Matrix.vecHead, Matrix.vecTail]
      norm_num
    · simp [Q, g, yTilde, yStar, A, lam, mu, gamma, complPenaltyGrad_def, Matrix.neg_mulVec,
        Matrix.one_mulVec, Matrix.vecHead, Matrix.vecTail]
      norm_num
  have hQ : (-Q).PosSemidef := by
    have h1 : -Q = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Q]
    rw [h1]
    exact Matrix.PosDef.one.posSemidef
  refine ⟨Q, g, yTilde, yStar, 1, A, b, lam, mu, gamma,
    isBQPSubproblemOpt_of_isBQPKKT hQ hkkt, hkkt, ?_, ?_, ?_, ?_⟩
  · norm_num [yStar]
  · simp only [Pi.sub_apply, yStar, yTilde, Matrix.cons_val_zero]; norm_num
  · norm_num [yStar]
  · simp only [Pi.sub_apply, yStar, yTilde, Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num

/-- **Counterexample to full-row-rank LICQ sufficiency (Erratum 3)**: the $1 \times 2$ matrix
$A = [1,\; 0]$ has full row rank (`∀ μ, Aᵀ *ᵥ μ = 0 → μ = 0`), yet at the feasible binary point
$y^* = (1, 0)^\top$ with $b = [-1]$ and $\tilde{y} = (0, 0)^\top$, both the affine constraint and
the upper box constraint $1 - y^*_0 = 0$ are active, so active-set LICQ (`HasBQPLICQ`) fails. -/
theorem exists_fullRowRank_not_hasBQPLICQ_fin2 :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (yTilde yStar : Fin 2 → ℝ),
      (∀ μ : Fin 1 → ℝ, Aᵀ *ᵥ μ = 0 → μ = 0) ∧
      IsBQPFeasible A b yTilde yStar ∧
      ¬ HasBQPLICQ A b yTilde yStar := by
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = 0 then (1 : ℝ) else 0
  let b : Fin 1 → ℝ := ![-1]
  let yTilde : Fin 2 → ℝ := ![0, 0]
  let yStar : Fin 2 → ℝ := ![1, 0]
  refine ⟨A, b, yTilde, yStar, ?_, ?_, ?_⟩
  · intro μ hμ
    ext i; fin_cases i
    have h0 := congrFun hμ 0
    simp only [A, mulVec, dotProduct, transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
      ↓reduceIte, one_mul, Pi.zero_apply] at h0
    exact h0
  · rw [isBQPFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i
      simp only [A, b, yTilde, yStar, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Pi.sub_apply]
      norm_num
    · rw [isUnitBoxVec_iff]
      intro k; fin_cases k <;> norm_num [yStar]
  · intro hlicq
    have hdep := hlicq (![1]) (![0, 0]) (![1, 0])
      (fun i hne ↦ by
        fin_cases i
        exfalso; apply hne
        simp only [A, b, yTilde, yStar, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Pi.sub_apply]
        norm_num)
      (fun k hk ↦ by fin_cases k <;> simp_all [yStar])
      (fun k hk ↦ by fin_cases k <;> simp_all [yStar])
      (by
        ext k; fin_cases k
        · simp only [A, mulVec, dotProduct, transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
            Matrix.cons_val_zero, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
          norm_num
        · simp only [A, mulVec, dotProduct, transpose_apply, Fin.sum_univ_one, Matrix.of_apply,
            Matrix.cons_val_fin_one, Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
          norm_num)
    have h1 := congrFun hdep.1 0
    simp at h1

/-- **Counterexample to the line-search ratio formula (Erratum 4)**: at
$\tilde{y} = (1/4, 3/4)^\top$ and $y^* = (1, 0)^\top$ ($\Delta y = y^* - \tilde{y}$), the step size
$\alpha = -(\tilde{y}^\top \nabla\phi(\tilde{y})) / (\Delta y^\top \nabla\phi(\tilde{y}))$
equals $1/3$, which annihilates the linear inner product $y_{\mathrm{ls}}^\top \nabla\phi(\tilde{y})
= 0$ at $y_{\mathrm{ls}} = \tilde{y} + \alpha \Delta y = (1/2, 1/2)^\top$, **strictly increasing**
the complementarity penalty from $\phi(\tilde{y}) = 3/8$ to $\phi(y_{\mathrm{ls}}) = 1/2$. -/
theorem exists_line_search_ratio_worsens_penalty_fin2 :
    ∃ (yTilde yStar : Fin 2 → ℝ),
      UnitCommitment.IsBinaryVec yStar ∧
      0 < complPenalty yTilde ∧
      let α := -(yTilde ⬝ᵥ complPenaltyGrad yTilde) /
        ((yStar - yTilde) ⬝ᵥ complPenaltyGrad yTilde)
      α = 1 / 3 ∧
      (yTilde + α • (yStar - yTilde)) ⬝ᵥ complPenaltyGrad yTilde = 0 ∧
      complPenalty yTilde < complPenalty (yTilde + α • (yStar - yTilde)) := by
  let yTilde : Fin 2 → ℝ := ![1 / 4, 3 / 4]
  let yStar : Fin 2 → ℝ := ![1, 0]
  refine ⟨yTilde, yStar, ?_, ?_, ?_⟩
  · rw [UnitCommitment.isBinaryVec_iff]
    intro k; fin_cases k <;> norm_num [yStar]
  · simp only [complPenalty_eq_sum, Fin.sum_univ_two, yTilde, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  · have hnum : yTilde ⬝ᵥ complPenaltyGrad yTilde = -1 / 4 := by
      simp only [dotProduct, Fin.sum_univ_two, complPenaltyGrad_apply, yTilde,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hden : (yStar - yTilde) ⬝ᵥ complPenaltyGrad yTilde = 3 / 4 := by
      simp only [dotProduct, Fin.sum_univ_two, complPenaltyGrad_apply, Pi.sub_apply,
        yTilde, yStar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    have hα : -(yTilde ⬝ᵥ complPenaltyGrad yTilde) /
        ((yStar - yTilde) ⬝ᵥ complPenaltyGrad yTilde) = 1 / 3 := by
      rw [hnum, hden]; norm_num
    refine ⟨hα, ?_, ?_⟩
    · rw [hα]
      simp only [dotProduct, Fin.sum_univ_two, complPenaltyGrad_apply, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul, yTilde, yStar,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num
    · rw [hα]
      simp only [complPenalty_eq_sum, Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul, yTilde, yStar, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      norm_num

/-- **Concrete 1-Step Local Binary Convergence Witness (`Fin 2`)**: with
$\tilde{y} = (3/4, 1/4)^\top$ in the open $\ell_\infty$-basin $\delta = 1/4 < 1/2$ around
$y^* = (1, 0)^\top$ and penalty $\rho = 3$, every global maximizer $y$ of `bqpSubproblemObj`
equals $y^* = (1, 0)^\top$ in a single step ($\alpha = 1$) with $\phi(y) = 0$. -/
theorem exists_bqp_local_convergence_witness_fin2 :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (g yTilde yStar : Fin 2 → ℝ) (ρ δ : ℝ)
      (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ),
      (-Q).PosSemidef ∧
      UnitCommitment.IsBinaryVec yStar ∧
      IsBQPFeasible A b yTilde yStar ∧
      (∀ k, |yTilde k - yStar k| ≤ δ) ∧ δ < 1 / 2 ∧
      (∀ k, |g k + (Q *ᵥ (yStar - yTilde)) k| < ρ * (1 - 2 * δ)) ∧
      ∀ y, IsBQPSubproblemOpt Q g yTilde ρ A b yTilde y →
        y = yStar ∧ complPenalty y = 0 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := -(1 : Matrix (Fin 2) (Fin 2) ℝ)
  let g : Fin 2 → ℝ := ![1, 0]
  let yTilde : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let yStar : Fin 2 → ℝ := ![1, 0]
  let A : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun (_ : Fin 1) (k : Fin 2) ↦ if k = 0 then (1 : ℝ) else 0
  let b : Fin 1 → ℝ := ![-1 / 4]
  have hQ : (-Q).PosSemidef := by
    have h1 : -Q = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Q]
    rw [h1]
    exact Matrix.PosDef.one.posSemidef
  have hyStar_bin : UnitCommitment.IsBinaryVec yStar := by
    rw [UnitCommitment.isBinaryVec_iff]
    intro k; fin_cases k <;> norm_num [yStar]
  have hyStar_feas : IsBQPFeasible A b yTilde yStar := by
    rw [isBQPFeasible_iff]
    refine ⟨fun i ↦ ?_, isUnitBoxVec_of_isBinaryVec hyStar_bin⟩
    fin_cases i
    simp only [A, b, yTilde, yStar, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Pi.sub_apply]
    norm_num
  have hbasin : ∀ k, |yTilde k - yStar k| ≤ 1 / 4 := by
    intro k
    fin_cases k
    · simp [yTilde, yStar]; norm_num
    · simp [yTilde, yStar]
  have hρ : ∀ k, |g k + (Q *ᵥ (yStar - yTilde)) k| < (3 : ℝ) * (1 - 2 * (1 / 4)) := by
    intro k; fin_cases k
    · simp only [Q, g, yTilde, yStar, neg_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply]
      norm_num
    · simp only [Q, g, yTilde, yStar, neg_mulVec, one_mulVec, Pi.neg_apply, Pi.sub_apply]
      norm_num
  refine ⟨Q, g, yTilde, yStar, 3, 1 / 4, A, b, hQ, hyStar_bin, hyStar_feas,
    hbasin, by norm_num, hρ, fun y hy ↦ ?_⟩
  obtain ⟨hy_eq, -, hpen⟩ := eq_binary_of_isBQPSubproblemOpt_large_penalty hQ hyStar_bin
    hyStar_feas hbasin (by norm_num) hρ hy
  rw [one_smul, add_sub_cancel] at hpen
  exact ⟨hy_eq, hpen⟩

end ErrataCounterexamples

/-! ### 3. Modified IEEE 30-Bus Case Study and Tables 1–3 (Section 5) -/

section IEEE30BusCase

/-- Generator bus subset $\mathcal{G} = \{1, 2, 13, 22, 23, 27\}$ of the modified IEEE 30-bus
network (`Fin 30` 0-based indices `{0, 1, 12, 21, 22, 26}`, Section 5.1, line 676). -/
def ieee30GenBuses : Finset (Fin 30) :=
  {0, 1, 12, 21, 22, 26}

/-- Active-demand bus subset $\{1, 2, 4, 9, 10, 11, 12, 13, 14, 16, 17, 18, 21, 22, 23, 24, 25,
26, 30\}$ (`Fin 30` 0-based indices, Section 5.2, line 803). -/
def ieee30ActiveDemands : Finset (Fin 30) :=
  {0, 1, 3, 8, 9, 10, 11, 12, 13, 15, 16, 17, 20, 21, 22, 23, 24, 25, 29}

/-- The modified IEEE 30-bus system has $|\mathcal{G}| = 6$ generator buses. -/
theorem card_ieee30GenBuses : ieee30GenBuses.card = 6 := by decide

/-- The modified IEEE 30-bus system has `19` active demand buses. -/
theorem card_ieee30ActiveDemands : ieee30ActiveDemands.card = 19 := by decide

/-- State dimension $2|\mathcal{N}| = 60$ for the modified IEEE 30-bus problem (Section 5.1,
line 677). -/
theorem ieee30_state_dim : Fintype.card (Fin 30 × Fin 2) = 60 := by decide

/-- System input dimension $2|\mathcal{G}| = 12$ for the modified IEEE 30-bus problem
(Section 5.1, line 677). -/
theorem ieee30_input_dim : Fintype.card (ieee30GenBuses × Fin 2) = 12 := by decide

/-- Switch dimension $|\mathcal{D}| = 30$ when all 30 buses contain consumers (Section 5.1,
line 677). -/
theorem ieee30_switch_dim : Fintype.card (Finset.univ : Finset (Fin 30)) = 30 := by decide

/-- Physical constraint dimension $8|\mathcal{N}| + 4|\mathcal{G}| = 264$ for the modified IEEE
30-bus MPCC/BQP formulation. -/
theorem ieee30_phys_constraint_dim :
    Fintype.card (PhysConstraintIdx (Fin 30) ieee30GenBuses) = 264 := by
  rw [card_physConstraintIdx, Fintype.card_fin, Fintype.card_coe, card_ieee30GenBuses]

/-- Overdetermined BQP system in the IEEE 30-bus case study (Section 5.1, line 685):
$|\mathcal{D}| = 30 < 264 = 8|\mathcal{N}| + 4|\mathcal{G}|$. -/
theorem ieee30_overdetermined :
    Fintype.card (Finset.univ : Finset (Fin 30)) <
      Fintype.card (PhysConstraintIdx (Fin 30) ieee30GenBuses) := by
  rw [ieee30_switch_dim, ieee30_phys_constraint_dim]
  norm_num

/-- Optimal generator active and reactive power inputs $(p^g, q^g)$ reported in Table 3
(`\label{table:optimal inputs}`, Section 5.2, lines 778–800) for Relaxed II AO-SBQP. -/
noncomputable def ieee30OptimalGenInput : GenInput ieee30GenBuses where
  pGen k :=
    if k.1 = 0 then 400 / 1000
    else if k.1 = 1 then 400 / 1000
    else if k.1 = 12 then 134 / 1000
    else if k.1 = 21 then 250 / 1000
    else if k.1 = 22 then 150 / 1000
    else 275 / 1000
  qGen k :=
    if k.1 = 0 then -37 / 1000
    else if k.1 = 1 then 161 / 1000
    else if k.1 = 12 then 213 / 1000
    else if k.1 = 21 then 246 / 1000
    else if k.1 = 22 then 70 / 1000
    else 125 / 1000

/-- Total optimal active power generation in Table 3 equals
$0.400 + 0.400 + 0.134 + 0.250 + 0.150 + 0.275 = 1.609$ p.u., exceeding the Table 2 Relaxed II
served active demand $1.592$ p.u. by $0.017$ p.u. (network ohmic active loss). -/
theorem sum_ieee30OptimalGenInput_pGen :
    ∑ k : ieee30GenBuses, ieee30OptimalGenInput.pGen k = 1609 / 1000 ∧
      (1592 : ℝ) / 1000 ≤ ∑ k : ieee30GenBuses, ieee30OptimalGenInput.pGen k := by
  have hsum : ∑ k : ieee30GenBuses, ieee30OptimalGenInput.pGen k = 1609 / 1000 := by
    simp only [ieee30OptimalGenInput]
    rw [Finset.sum_coe_sort ieee30GenBuses (fun k : Fin 30 ↦
      if k = 0 then (400 : ℝ) / 1000
      else if k = 1 then 400 / 1000
      else if k = 12 then 134 / 1000
      else if k = 21 then 250 / 1000
      else if k = 22 then 150 / 1000
      else 275 / 1000)]
    have hgen : ieee30GenBuses = {0, 1, 12, 21, 22, 26} := rfl
    rw [hgen]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- Total optimal reactive power generation in Table 3 equals
$-0.037 + 0.161 + 0.213 + 0.246 + 0.070 + 0.125 = 0.778$ p.u., exceeding the Table 2 Relaxed II
served reactive demand $0.709$ p.u. by $0.069$ p.u. (network reactive loss). -/
theorem sum_ieee30OptimalGenInput_qGen :
    ∑ k : ieee30GenBuses, ieee30OptimalGenInput.qGen k = 778 / 1000 ∧
      (709 : ℝ) / 1000 ≤ ∑ k : ieee30GenBuses, ieee30OptimalGenInput.qGen k := by
  have hsum : ∑ k : ieee30GenBuses, ieee30OptimalGenInput.qGen k = 778 / 1000 := by
    simp only [ieee30OptimalGenInput]
    rw [Finset.sum_coe_sort ieee30GenBuses (fun k : Fin 30 ↦
      if k = 0 then (-37 : ℝ) / 1000
      else if k = 1 then 161 / 1000
      else if k = 12 then 213 / 1000
      else if k = 21 then 246 / 1000
      else if k = 22 then 70 / 1000
      else 125 / 1000)]
    have hgen : ieee30GenBuses = {0, 1, 12, 21, 22, 26} := rfl
    rw [hgen]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- **Table 1 Binary-Rounding Guarantees (`\label{table:comparison1}`, Section 5.2)**: for any
unit-box switch vector $y \in [0, 1]^{\mathcal{D}}$ meeting the Table 1 complementarity tolerances
($1.7 \times 10^{-7}$ for Mixed, $1.0 \times 10^{-6}$ for Relaxed I, and $2.2 \times 10^{-8}$
for Relaxed II), the $\ell_1$-distance to the rounded binary switch vector `roundToBinary y` is
bounded by $3.4 \times 10^{-7}$, $2.0 \times 10^{-6}$, and $4.4 \times 10^{-8}$, respectively. -/
theorem table1_rounding_guarantees {D : Type*} [Fintype D] {y : D → ℝ}
    (hy : IsUnitBoxVec y) :
    (complPenalty y ≤ 17 / 100000000 →
      ∑ k : D, |y k - roundToBinary y k| ≤ 34 / 100000000) ∧
    (complPenalty y ≤ 1 / 1000000 →
      ∑ k : D, |y k - roundToBinary y k| ≤ 2 / 1000000) ∧
    (complPenalty y ≤ 22 / 1000000000 →
      ∑ k : D, |y k - roundToBinary y k| ≤ 44 / 1000000000) := by
  have hbound := l1Dist_roundToBinary_le_two_mul_complPenalty hy
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith, fun h ↦ by linarith⟩

end IEEE30BusCase

end Papers.arxiv_2211_06135
