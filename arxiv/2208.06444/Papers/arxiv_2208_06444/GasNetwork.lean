module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Grübel, Richard Krug, Martin Schmidt,
   Winnifried Wollner, "A Successive Linear Relaxation Method for MINLPs with Multivariate
   Lipschitz Continuous Nonlinearities", arXiv:2208.06444 (v1), https://arxiv.org/abs/2208.06444.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Data.Sum.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Relation
public import Papers.arxiv_2208_06444.Algorithm
public import Papers.arxiv_2208_06444.GasLipschitz

import Papers.arxiv_2208_06444.GasPipeBigM
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Stationary Gas Transport Network MINLP and SLR Algorithm Specialization

This module formalizes under standard Lean axioms the stationary gas transport network
optimization model on a directed weakly connected graph $G = (V, A)$ with pipes, short pipes,
valves, compressor stations, and control valves; its exact mixed-integer nonlinear programming
(MINLP) representation with compressor-activity objective $\sum_{a \in A_{\mathrm{cs}}} \Delta p_a$
and per-pipe auxiliary pressure copy variables ensuring non-overlapping nonlinear variable index
sets on arbitrary cyclic topologies; the box-weighted $\ell_1$ Lipschitz seminorms; and end-to-end
finite-termination and relaxed-lower-optimality guarantees of the Successive Linear Relaxation (SLR)
method, together with a concrete weakly connected 6-node cyclic mixed-integer gas network benchmark
witness inhabiting all five arc component types and all three node classes.

## Main declarations

- `Papers.arxiv_2208_06444.GasArc`, `Papers.arxiv_2208_06444.GasNetworkData`,
  `Papers.arxiv_2208_06444.IsEntryNode`, `Papers.arxiv_2208_06444.IsExitNode`,
  `Papers.arxiv_2208_06444.IsInnerNode`, `Papers.arxiv_2208_06444.IsWeaklyConnectedGasNetwork`,
  `Papers.arxiv_2208_06444.IsWellFormedGasNetwork`:
  five-component arc type, pure-data gas network specification, entry/exit/inner node predicates,
  weak graph connectivity, and physical/subsonic well-formedness predicate.
- `Papers.arxiv_2208_06444.GasNetworkState`, `Papers.arxiv_2208_06444.gasNetworkObj`,
  `Papers.arxiv_2208_06444.IsGasNetworkLinearFeasible`,
  `Papers.arxiv_2208_06444.IsGasNetworkFeasible`,
  `Papers.arxiv_2208_06444.IsGasNetworkEpsFeasible`,
  `Papers.arxiv_2208_06444.IsGasNetworkOptimal`,
  `Papers.arxiv_2208_06444.IsGasNetworkRelaxedLowerOptimal`:
  network pressures, arc mass flows, compressor pressure boosts, control-valve pressure drops,
  binary valve indicators, Kirchhoff mass balance, exact and $\varepsilon$-relaxed pipe laws, and
  exact/relaxed-lower compressor-activity optimality.
- `Papers.arxiv_2208_06444.GasNetworkData.toMINLPData`,
  `Papers.arxiv_2208_06444.GasNetworkData.seminorms`,
  `Papers.arxiv_2208_06444.dotProduct_c_toMINLPData`,
  `Papers.arxiv_2208_06444.hasDisjointNonlinearIndices_toMINLPData`,
  `Papers.arxiv_2208_06444.IsWellFormedGasNetwork.isWellFormedMINLP`:
  canonical MINLP embedding preserving objective and feasibility on arbitrary cyclic topologies.
- `Papers.arxiv_2208_06444.isFeasible_toMINLPData_iff`,
  `Papers.arxiv_2208_06444.isEpsFeasible_toMINLPData_iff`,
  `Papers.arxiv_2208_06444.isGlobalOptimal_toMINLPData_iff`,
  `Papers.arxiv_2208_06444.isRelaxedLowerOptimal_toMINLPData_iff`,
  `Papers.arxiv_2208_06444.gasNetworkAlgRun`,
  `Papers.arxiv_2208_06444.gasNetworkAlgRun_spec`,
  `Papers.arxiv_2208_06444.cyclicGasNetwork`,
  `Papers.arxiv_2208_06444.cyclicGasNetwork_algRun_nonvacuous`:
  exact/relaxed feasibility and optimality equivalences, end-to-end SLR convergence and complexity
  specification, and non-vacuous cyclic benchmark witness.

## Source correspondence

- `case-study-gas.tex` (Section 5.1, lines 17–177, equations
  `\eqref{eq:mass-balance}`–`\eqref{eq:gas-equation}` and full stationary gas network MINLP):
  `GasArc`, `GasNetworkData`, `IsEntryNode`, `IsExitNode`, `IsInnerNode`,
  `IsWeaklyConnectedGasNetwork`, `IsWellFormedGasNetwork`, `GasNetworkState`, `gasNetworkObj`,
  `IsGasNetworkLinearFeasible`, `IsGasNetworkFeasible`, `IsGasNetworkEpsFeasible`,
  `IsGasNetworkOptimal`, `IsGasNetworkRelaxedLowerOptimal`,
  `IsGasNetworkLinearFeasible.sum_supply_eq_zero`, `IsGasNetworkLinearFeasible.valve_modes`.
- `algorithm.tex` (Section 3.2, lines 278–284) and
  `case-study-gas.tex` (Sections 5.1–5.3, lines 161–497):
  `GasNetworkData.toMINLPData`, `GasNetworkData.seminorms`, `gasNetworkAlgRun`,
  `gasNetworkAlgRun_spec`.

## Formalization Notes

None (SLR optimality on the embedded MINLP uses `IsGasNetworkRelaxedLowerOptimal`, matching
`Papers.arxiv_2208_06444.Algorithm`).
-/

@[expose] public section

namespace Papers.arxiv_2208_06444

open Matrix

/-! ### Directed gas network arcs, pure-data parameters, node classes, and well-formedness -/

/-- Disjoint union
$A = A_{\mathrm{pi}} \sqcup A_{\mathrm{sp}} \sqcup A_{\mathrm{va}} \sqcup A_{\mathrm{cs}} \sqcup
A_{\mathrm{cv}}$ of pipes, short pipes, valves, compressor stations, and control valves in a
stationary gas transport network. -/
abbrev GasArc (A_pipe A_sp A_va A_cs A_cv : ℕ) : Type :=
  Fin A_pipe ⊕ Fin A_sp ⊕ Fin A_va ⊕ Fin A_cs ⊕ Fin A_cv

section GasNetworkModel

variable {V A_pipe A_sp A_va A_cs A_cv : ℕ}

/-- Constructor embedding a pipe index into `GasArc`. -/
def GasArc.pipe (a : Fin A_pipe) : GasArc A_pipe A_sp A_va A_cs A_cv := Sum.inl a
/-- Constructor embedding a short-pipe index into `GasArc`. -/
def GasArc.sp (a : Fin A_sp) : GasArc A_pipe A_sp A_va A_cs A_cv := Sum.inr (Sum.inl a)
/-- Constructor embedding a valve index into `GasArc`. -/
def GasArc.va (a : Fin A_va) : GasArc A_pipe A_sp A_va A_cs A_cv := Sum.inr (Sum.inr (Sum.inl a))
/-- Constructor embedding a compressor-station index into `GasArc`. -/
def GasArc.cs (a : Fin A_cs) : GasArc A_pipe A_sp A_va A_cs A_cv :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))
/-- Constructor embedding a control-valve index into `GasArc`. -/
def GasArc.cv (a : Fin A_cv) : GasArc A_pipe A_sp A_va A_cs A_cv :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))

/-- Pure-data specification of a stationary gas transport network on `Fin V` nodes with `A_pipe`
pipes, `A_sp` short pipes, `A_va` valves, `A_cs` compressor stations, and `A_cv` control valves. -/
structure GasNetworkData (V A_pipe A_sp A_va A_cs A_cv : ℕ) where
  /-- Tail (inlet) node $u$ of each directed arc $a = (u, v)$. -/
  src : GasArc A_pipe A_sp A_va A_cs A_cv → Fin V
  /-- Head (outlet) node $v$ of each directed arc $a = (u, v)$. -/
  dst : GasArc A_pipe A_sp A_va A_cs A_cv → Fin V
  /-- Nodal gas supply or withdrawal $q_u$ ($> 0$ at entry, $< 0$ at exit, $0$ at inner nodes). -/
  supply : Fin V → ℝ
  /-- Nodal pressure lower bounds $\underline{p}_u$. -/
  pLb : Fin V → ℝ
  /-- Nodal pressure upper bounds $\overline{p}_u$. -/
  pUb : Fin V → ℝ
  /-- Arc mass-flow lower bounds $\underline{q}_a$. -/
  qLb : GasArc A_pipe A_sp A_va A_cs A_cv → ℝ
  /-- Arc mass-flow upper bounds $\overline{q}_a$. -/
  qUb : GasArc A_pipe A_sp A_va A_cs A_cv → ℝ
  /-- Physical pipe parameters for each pipe arc $a \in A_{\mathrm{pi}}$. -/
  pipeParams : Fin A_pipe → PipeParams
  /-- Maximum pressure differential $\Delta \overline{p}_a$ across closed valve $a$. -/
  valveDpUb : Fin A_va → ℝ
  /-- Maximum pressure boost $\Delta \overline{p}_a$ of compressor station $a$. -/
  csDpUb : Fin A_cs → ℝ
  /-- Maximum pressure drop $\Delta \overline{p}_a$ of control valve $a$. -/
  cvDpUb : Fin A_cv → ℝ

/-- A node $u \in V$ is an entry node if gas is supplied to the network ($q_u > 0$). -/
def IsEntryNode (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) : Prop :=
  0 < G.supply u
theorem isEntryNode_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) :
    IsEntryNode G u = (0 < G.supply u) := rfl
@[simp, grind =] theorem isEntryNode_iff {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv}
    {u : Fin V} : IsEntryNode G u ↔ 0 < G.supply u := Iff.rfl

/-- A node $u \in V$ is an exit node if gas is withdrawn from the network ($q_u < 0$). -/
def IsExitNode (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) : Prop :=
  G.supply u < 0
theorem isExitNode_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) :
    IsExitNode G u = (G.supply u < 0) := rfl
@[simp, grind =] theorem isExitNode_iff {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv}
    {u : Fin V} : IsExitNode G u ↔ G.supply u < 0 := Iff.rfl

/-- A node $u \in V$ is an inner node if neither supply nor withdrawal occurs ($q_u = 0$). -/
def IsInnerNode (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) : Prop :=
  G.supply u = 0
theorem isInnerNode_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) :
    IsInnerNode G u = (G.supply u = 0) := rfl
@[simp, grind =] theorem isInnerNode_iff {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv}
    {u : Fin V} : IsInnerNode G u ↔ G.supply u = 0 := Iff.rfl

/-- Every node in a gas network is an entry node, an inner node, or an exit node. -/
theorem entry_or_inner_or_exit (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (u : Fin V) :
    IsEntryNode G u ∨ IsInnerNode G u ∨ IsExitNode G u := by
  rcases lt_trichotomy 0 (G.supply u) with hPos | hZero | hNeg
  · exact Or.inl hPos
  · exact Or.inr (Or.inl hZero.symm)
  · exact Or.inr (Or.inr hNeg)

/-- Extracted inlet-pressure, mass-flow, and outlet-pressure bounds for pipe `a : Fin A_pipe`. -/
noncomputable def GasNetworkData.pipeVarBounds
    (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (a : Fin A_pipe) : PipeVarBounds where
  puLb := G.pLb (G.src (.pipe a))
  puUb := G.pUb (G.src (.pipe a))
  qLb := G.qLb (.pipe a)
  qUb := G.qUb (.pipe a)
  pvLb := G.pLb (G.dst (.pipe a))
  pvUb := G.pUb (G.dst (.pipe a))

/-- Weak connectivity of the underlying directed graph $(V, A)$: every pair of nodes is connected by
a finite undirected walk of network arcs. -/
def IsWeaklyConnectedGasNetwork (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) : Prop :=
  ∀ u v : Fin V,
    Relation.ReflTransGen
      (fun x y ↦ ∃ a, (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x)) u v
theorem isWeaklyConnectedGasNetwork_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    IsWeaklyConnectedGasNetwork G = ∀ u v : Fin V, Relation.ReflTransGen
      (fun x y ↦ ∃ a, (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x)) u v := rfl
@[simp, grind =] theorem isWeaklyConnectedGasNetwork_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} :
    IsWeaklyConnectedGasNetwork G ↔ ∀ u v : Fin V, Relation.ReflTransGen
      (fun x y ↦ ∃ a, (G.src a = x ∧ G.dst a = y) ∨ (G.src a = y ∧ G.dst a = x)) u v := Iff.rfl

/-- Graph-theoretic, physical, and subsonic well-formedness predicate for a gas network `G`. -/
def IsWellFormedGasNetwork (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) : Prop :=
  IsWeaklyConnectedGasNetwork G ∧ (∀ a, G.src a ≠ G.dst a) ∧ (∀ u : Fin V, G.pLb u ≤ G.pUb u) ∧
    (∀ a, G.qLb a ≤ G.qUb a) ∧ (∀ a : Fin A_va, 0 ≤ G.valveDpUb a) ∧
    (∀ a : Fin A_cs, 0 ≤ G.qLb (.cs a) ∧ 0 ≤ G.csDpUb a) ∧
    (∀ a : Fin A_cv, 0 ≤ G.qLb (.cv a) ∧ 0 ≤ G.cvDpUb a) ∧
    (∀ a : Fin A_pipe, IsPhysicalPipe (G.pipeParams a)) ∧
    (∀ a : Fin A_pipe, SatisfiesGasPipeBounds (G.pipeParams a) (G.pipeVarBounds a))
theorem isWellFormedGasNetwork_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    IsWellFormedGasNetwork G =
      (IsWeaklyConnectedGasNetwork G ∧ (∀ a, G.src a ≠ G.dst a) ∧
        (∀ u : Fin V, G.pLb u ≤ G.pUb u) ∧ (∀ a, G.qLb a ≤ G.qUb a) ∧
        (∀ a : Fin A_va, 0 ≤ G.valveDpUb a) ∧
        (∀ a : Fin A_cs, 0 ≤ G.qLb (.cs a) ∧ 0 ≤ G.csDpUb a) ∧
        (∀ a : Fin A_cv, 0 ≤ G.qLb (.cv a) ∧ 0 ≤ G.cvDpUb a) ∧
        (∀ a : Fin A_pipe, IsPhysicalPipe (G.pipeParams a)) ∧
        (∀ a : Fin A_pipe, SatisfiesGasPipeBounds (G.pipeParams a) (G.pipeVarBounds a))) := rfl
@[simp, grind =] theorem isWellFormedGasNetwork_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} :
    IsWellFormedGasNetwork G ↔
      IsWeaklyConnectedGasNetwork G ∧ (∀ a, G.src a ≠ G.dst a) ∧
        (∀ u : Fin V, G.pLb u ≤ G.pUb u) ∧ (∀ a, G.qLb a ≤ G.qUb a) ∧
        (∀ a : Fin A_va, 0 ≤ G.valveDpUb a) ∧
        (∀ a : Fin A_cs, 0 ≤ G.qLb (.cs a) ∧ 0 ≤ G.csDpUb a) ∧
        (∀ a : Fin A_cv, 0 ≤ G.qLb (.cv a) ∧ 0 ≤ G.cvDpUb a) ∧
        (∀ a : Fin A_pipe, IsPhysicalPipe (G.pipeParams a)) ∧
        (∀ a : Fin A_pipe, SatisfiesGasPipeBounds (G.pipeParams a) (G.pipeVarBounds a)) := Iff.rfl

section WellFormedGasProjections
variable {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv}
theorem IsWellFormedGasNetwork.weaklyConnected (h : IsWellFormedGasNetwork G) :
    IsWeaklyConnectedGasNetwork G := h.1
theorem IsWellFormedGasNetwork.noSelfLoops (h : IsWellFormedGasNetwork G)
    (a : GasArc A_pipe A_sp A_va A_cs A_cv) : G.src a ≠ G.dst a := h.2.1 a
theorem IsWellFormedGasNetwork.pLb_le_pUb (h : IsWellFormedGasNetwork G) (u : Fin V) :
    G.pLb u ≤ G.pUb u := h.2.2.1 u
theorem IsWellFormedGasNetwork.qLb_le_qUb (h : IsWellFormedGasNetwork G)
    (a : GasArc A_pipe A_sp A_va A_cs A_cv) : G.qLb a ≤ G.qUb a := h.2.2.2.1 a
theorem IsWellFormedGasNetwork.valveDpUb_nonneg (h : IsWellFormedGasNetwork G) (a : Fin A_va) :
    0 ≤ G.valveDpUb a := h.2.2.2.2.1 a
theorem IsWellFormedGasNetwork.cs_qLb_nonneg (h : IsWellFormedGasNetwork G) (a : Fin A_cs) :
    0 ≤ G.qLb (.cs a) := (h.2.2.2.2.2.1 a).1
theorem IsWellFormedGasNetwork.csDpUb_nonneg (h : IsWellFormedGasNetwork G) (a : Fin A_cs) :
    0 ≤ G.csDpUb a := (h.2.2.2.2.2.1 a).2
theorem IsWellFormedGasNetwork.cv_qLb_nonneg (h : IsWellFormedGasNetwork G) (a : Fin A_cv) :
    0 ≤ G.qLb (.cv a) := (h.2.2.2.2.2.2.1 a).1
theorem IsWellFormedGasNetwork.cvDpUb_nonneg (h : IsWellFormedGasNetwork G) (a : Fin A_cv) :
    0 ≤ G.cvDpUb a := (h.2.2.2.2.2.2.1 a).2
theorem IsWellFormedGasNetwork.physicalPipes (h : IsWellFormedGasNetwork G) (a : Fin A_pipe) :
    IsPhysicalPipe (G.pipeParams a) := h.2.2.2.2.2.2.2.1 a
theorem IsWellFormedGasNetwork.pipeBounds (h : IsWellFormedGasNetwork G) (a : Fin A_pipe) :
    SatisfiesGasPipeBounds (G.pipeParams a) (G.pipeVarBounds a) := h.2.2.2.2.2.2.2.2 a
end WellFormedGasProjections

/-! ### Network decision state, component physics, feasibility, and compressor objective -/

/-- Pure-data decision state $(p, q, \Delta p^{\mathrm{cs}}, \Delta p^{\mathrm{cv}}, z)$ of a
stationary gas transport network. -/
@[ext]
structure GasNetworkState (_G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) where
  /-- Nodal gas pressures $p_u$ for $u \in V$. -/
  press : Fin V → ℝ
  /-- Arc mass flows $q_a$ for $a \in A$. -/
  flow : GasArc A_pipe A_sp A_va A_cs A_cv → ℝ
  /-- Compressor station pressure boosts $\Delta p_a$ for $a \in A_{\mathrm{cs}}$. -/
  dpCs : Fin A_cs → ℝ
  /-- Control valve pressure drops $\Delta p_a$ for $a \in A_{\mathrm{cv}}$. -/
  dpCv : Fin A_cv → ℝ
  /-- Binary valve open/closed indicators $z_a \in \{0, 1\}$ for $a \in A_{\mathrm{va}}$. -/
  valveOpen : Fin A_va → ℝ

/-- Net outflow $\sum_{a \in \delta^{\mathrm{out}}(u)} q_a -
\sum_{a \in \delta^{\mathrm{in}}(u)} q_a$ at node `u : Fin V`. -/
def nodalNetOutflow (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (flow : GasArc A_pipe A_sp A_va A_cs A_cv → ℝ) (u : Fin V) : ℝ :=
  (∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), flow a) -
    (∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), flow a)
theorem nodalNetOutflow_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (flow : GasArc A_pipe A_sp A_va A_cs A_cv → ℝ) (u : Fin V) :
    nodalNetOutflow G flow u =
      (∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), flow a) -
        (∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), flow a) := rfl

/-- Equivalence between the additive mass-balance equation
$q_u + \sum_{a \in \delta^{\mathrm{in}}(u)} q_a = \sum_{a \in \delta^{\mathrm{out}}(u)} q_a$ and
`nodalNetOutflow G flow u = G.supply u`. -/
theorem mass_balance_iff_nodalNetOutflow (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (flow : GasArc A_pipe A_sp A_va A_cs A_cv → ℝ) (u : Fin V) :
    G.supply u + (∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), flow a) =
        (∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), flow a) ↔
      nodalNetOutflow G flow u = G.supply u := by
  rw [nodalNetOutflow_def]; constructor <;> intro h <;> linarith

/-- All linear and binary constraints of the stationary gas network optimization model: Kirchhoff
mass balance, short pipes, valves, compressor stations, control valves, variable bounds, and binary
valve integrality. -/
def IsGasNetworkLinearFeasible (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) : Prop :=
  (∀ u : Fin V, G.supply u + (∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), st.flow a) =
      ∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), st.flow a) ∧
    (∀ a : Fin A_sp, st.press (G.src (.sp a)) = st.press (G.dst (.sp a))) ∧
    (∀ a : Fin A_va, G.qLb (.va a) * st.valveOpen a ≤ st.flow (.va a) ∧
      st.flow (.va a) ≤ G.qUb (.va a) * st.valveOpen a ∧
      st.press (G.src (.va a)) - st.press (G.dst (.va a)) ≤ G.valveDpUb a * (1 - st.valveOpen a) ∧
      st.press (G.dst (.va a)) - st.press (G.src (.va a)) ≤ G.valveDpUb a * (1 - st.valveOpen a)) ∧
    (∀ a : Fin A_cs, st.press (G.dst (.cs a)) = st.press (G.src (.cs a)) + st.dpCs a) ∧
    (∀ a : Fin A_cv, st.press (G.dst (.cv a)) = st.press (G.src (.cv a)) - st.dpCv a) ∧
    (∀ u : Fin V, st.press u ∈ Set.Icc (G.pLb u) (G.pUb u)) ∧
    (∀ a, st.flow a ∈ Set.Icc (G.qLb a) (G.qUb a)) ∧
    (∀ a : Fin A_cs, st.dpCs a ∈ Set.Icc 0 (G.csDpUb a)) ∧
    (∀ a : Fin A_cv, st.dpCv a ∈ Set.Icc 0 (G.cvDpUb a)) ∧
    (∀ a : Fin A_va, st.valveOpen a = 0 ∨ st.valveOpen a = 1)
theorem isGasNetworkLinearFeasible_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) :
    IsGasNetworkLinearFeasible G st =
      ((∀ u : Fin V, G.supply u + (∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), st.flow a) =
          ∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), st.flow a) ∧
        (∀ a : Fin A_sp, st.press (G.src (.sp a)) = st.press (G.dst (.sp a))) ∧
        (∀ a : Fin A_va, G.qLb (.va a) * st.valveOpen a ≤ st.flow (.va a) ∧
          st.flow (.va a) ≤ G.qUb (.va a) * st.valveOpen a ∧
          st.press (G.src (.va a)) - st.press (G.dst (.va a)) ≤
            G.valveDpUb a * (1 - st.valveOpen a) ∧
          st.press (G.dst (.va a)) - st.press (G.src (.va a)) ≤
            G.valveDpUb a * (1 - st.valveOpen a)) ∧
        (∀ a : Fin A_cs, st.press (G.dst (.cs a)) = st.press (G.src (.cs a)) + st.dpCs a) ∧
        (∀ a : Fin A_cv, st.press (G.dst (.cv a)) = st.press (G.src (.cv a)) - st.dpCv a) ∧
        (∀ u : Fin V, st.press u ∈ Set.Icc (G.pLb u) (G.pUb u)) ∧
        (∀ a, st.flow a ∈ Set.Icc (G.qLb a) (G.qUb a)) ∧
        (∀ a : Fin A_cs, st.dpCs a ∈ Set.Icc 0 (G.csDpUb a)) ∧
        (∀ a : Fin A_cv, st.dpCv a ∈ Set.Icc 0 (G.cvDpUb a)) ∧
        (∀ a : Fin A_va, st.valveOpen a = 0 ∨ st.valveOpen a = 1)) := rfl
@[simp, grind =] theorem isGasNetworkLinearFeasible_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {st : GasNetworkState G} :
    IsGasNetworkLinearFeasible G st ↔
      (∀ u : Fin V, G.supply u + (∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), st.flow a) =
          ∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), st.flow a) ∧
        (∀ a : Fin A_sp, st.press (G.src (.sp a)) = st.press (G.dst (.sp a))) ∧
        (∀ a : Fin A_va, G.qLb (.va a) * st.valveOpen a ≤ st.flow (.va a) ∧
          st.flow (.va a) ≤ G.qUb (.va a) * st.valveOpen a ∧
          st.press (G.src (.va a)) - st.press (G.dst (.va a)) ≤
            G.valveDpUb a * (1 - st.valveOpen a) ∧
          st.press (G.dst (.va a)) - st.press (G.src (.va a)) ≤
            G.valveDpUb a * (1 - st.valveOpen a)) ∧
        (∀ a : Fin A_cs, st.press (G.dst (.cs a)) = st.press (G.src (.cs a)) + st.dpCs a) ∧
        (∀ a : Fin A_cv, st.press (G.dst (.cv a)) = st.press (G.src (.cv a)) - st.dpCv a) ∧
        (∀ u : Fin V, st.press u ∈ Set.Icc (G.pLb u) (G.pUb u)) ∧
        (∀ a, st.flow a ∈ Set.Icc (G.qLb a) (G.qUb a)) ∧
        (∀ a : Fin A_cs, st.dpCs a ∈ Set.Icc 0 (G.csDpUb a)) ∧
        (∀ a : Fin A_cv, st.dpCv a ∈ Set.Icc 0 (G.cvDpUb a)) ∧
        (∀ a : Fin A_va, st.valveOpen a = 0 ∨ st.valveOpen a = 1) := Iff.rfl

/-- Exact feasibility of a gas network state: all linear and binary constraints together with the
exact nonlinear pipe pressure law $p_v = p_{v, a}(p_u, q_a / A_a)$ on every pipe. -/
def IsGasNetworkFeasible (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) : Prop :=
  IsGasNetworkLinearFeasible G st ∧
    ∀ a : Fin A_pipe, st.press (G.dst (.pipe a)) =
      pipeOutletPressure (G.pipeParams a) (st.press (G.src (.pipe a)))
        (st.flow (.pipe a) / (G.pipeParams a).crossArea)
theorem isGasNetworkFeasible_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) :
    IsGasNetworkFeasible G st = (IsGasNetworkLinearFeasible G st ∧
      ∀ a : Fin A_pipe, st.press (G.dst (.pipe a)) =
        pipeOutletPressure (G.pipeParams a) (st.press (G.src (.pipe a)))
          (st.flow (.pipe a) / (G.pipeParams a).crossArea)) := rfl
@[simp, grind =] theorem isGasNetworkFeasible_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {st : GasNetworkState G} :
    IsGasNetworkFeasible G st ↔ IsGasNetworkLinearFeasible G st ∧
      ∀ a : Fin A_pipe, st.press (G.dst (.pipe a)) =
        pipeOutletPressure (G.pipeParams a) (st.press (G.src (.pipe a)))
          (st.flow (.pipe a) / (G.pipeParams a).crossArea) := Iff.rfl

/-- $\varepsilon$-relaxed feasibility of a gas network state: all linear and binary constraints hold
exactly and every pipe pressure equation holds within $\pm \varepsilon$. -/
def IsGasNetworkEpsFeasible (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (ε : ℝ)
    (st : GasNetworkState G) : Prop :=
  IsGasNetworkLinearFeasible G st ∧
    ∀ a : Fin A_pipe,
      |pipeOutletPressure (G.pipeParams a) (st.press (G.src (.pipe a)))
          (st.flow (.pipe a) / (G.pipeParams a).crossArea) -
        st.press (G.dst (.pipe a))| ≤ ε
theorem isGasNetworkEpsFeasible_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (ε : ℝ)
    (st : GasNetworkState G) :
    IsGasNetworkEpsFeasible G ε st = (IsGasNetworkLinearFeasible G st ∧
      ∀ a : Fin A_pipe,
        |pipeOutletPressure (G.pipeParams a) (st.press (G.src (.pipe a)))
            (st.flow (.pipe a) / (G.pipeParams a).crossArea) -
          st.press (G.dst (.pipe a))| ≤ ε) := rfl
@[simp, grind =] theorem isGasNetworkEpsFeasible_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {ε : ℝ} {st : GasNetworkState G} :
    IsGasNetworkEpsFeasible G ε st ↔ IsGasNetworkLinearFeasible G st ∧
      ∀ a : Fin A_pipe,
        |pipeOutletPressure (G.pipeParams a) (st.press (G.src (.pipe a)))
            (st.flow (.pipe a) / (G.pipeParams a).crossArea) -
          st.press (G.dst (.pipe a))| ≤ ε := Iff.rfl

theorem IsGasNetworkFeasible.isGasNetworkEpsFeasible
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {ε : ℝ} {st : GasNetworkState G}
    (hst : IsGasNetworkFeasible G st) (hε : 0 ≤ ε) : IsGasNetworkEpsFeasible G ε st :=
  ⟨hst.1, fun a ↦ by simp [hst.2 a, hε]⟩

/-- Compressor-station activity objective $\sum_{a \in A_{\mathrm{cs}}} \Delta p_a$ minimized by the
stationary gas network optimization problem. -/
def gasNetworkObj (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (st : GasNetworkState G) : ℝ :=
  ∑ a : Fin A_cs, st.dpCs a
theorem gasNetworkObj_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) : gasNetworkObj G st = ∑ a : Fin A_cs, st.dpCs a := rfl

/-- Global optimality of a gas network state: exact feasibility together with minimal total
compressor-station pressure boost $\sum_{a \in A_{\mathrm{cs}}} \Delta p_a$ among all exact feasible
states. -/
def IsGasNetworkOptimal (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) : Prop :=
  IsGasNetworkFeasible G st ∧
    ∀ st' : GasNetworkState G, IsGasNetworkFeasible G st' → gasNetworkObj G st ≤ gasNetworkObj G st'
theorem isGasNetworkOptimal_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) :
    IsGasNetworkOptimal G st = (IsGasNetworkFeasible G st ∧
      ∀ st' : GasNetworkState G, IsGasNetworkFeasible G st' →
        gasNetworkObj G st ≤ gasNetworkObj G st') := rfl
@[simp, grind =] theorem isGasNetworkOptimal_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {st : GasNetworkState G} :
    IsGasNetworkOptimal G st ↔ IsGasNetworkFeasible G st ∧
      ∀ st' : GasNetworkState G, IsGasNetworkFeasible G st' →
        gasNetworkObj G st ≤ gasNetworkObj G st' := Iff.rfl

/-- Relaxed lower-bound optimality of a gas network state: $\varepsilon$-feasibility together with
total compressor-station activity $\sum_{a \in A_{\mathrm{cs}}} \Delta p_a$ no larger than every
exact feasible gas network state. -/
def IsGasNetworkRelaxedLowerOptimal (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (ε : ℝ)
    (st : GasNetworkState G) : Prop :=
  IsGasNetworkEpsFeasible G ε st ∧
    ∀ st' : GasNetworkState G, IsGasNetworkFeasible G st' → gasNetworkObj G st ≤ gasNetworkObj G st'
theorem isGasNetworkRelaxedLowerOptimal_def (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (ε : ℝ) (st : GasNetworkState G) :
    IsGasNetworkRelaxedLowerOptimal G ε st = (IsGasNetworkEpsFeasible G ε st ∧
      ∀ st' : GasNetworkState G, IsGasNetworkFeasible G st' →
        gasNetworkObj G st ≤ gasNetworkObj G st') := rfl
@[simp, grind =] theorem isGasNetworkRelaxedLowerOptimal_iff
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {ε : ℝ} {st : GasNetworkState G} :
    IsGasNetworkRelaxedLowerOptimal G ε st ↔ IsGasNetworkEpsFeasible G ε st ∧
      ∀ st' : GasNetworkState G, IsGasNetworkFeasible G st' →
        gasNetworkObj G st ≤ gasNetworkObj G st' := Iff.rfl

/-- Net-outflow reformulation of mass balance in any linearly feasible gas network state. -/
theorem IsGasNetworkLinearFeasible.nodalNetOutflow_eq_supply
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {st : GasNetworkState G}
    (hLin : IsGasNetworkLinearFeasible G st) (u : Fin V) :
    nodalNetOutflow G st.flow u = G.supply u :=
  (mass_balance_iff_nodalNetOutflow G st.flow u).mp (hLin.1 u)

/-- Global mass conservation: in any linearly feasible gas network state, the sum of nodal supplies
and withdrawals over all nodes vanishes ($\sum_{u \in V} q_u = 0$). -/
theorem IsGasNetworkLinearFeasible.sum_supply_eq_zero
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {st : GasNetworkState G}
    (hLin : IsGasNetworkLinearFeasible G st) : ∑ u : Fin V, G.supply u = 0 := by
  have hBal : ∑ u : Fin V, G.supply u = ∑ u : Fin V, nodalNetOutflow G st.flow u :=
    Finset.sum_congr rfl fun u _ ↦ (hLin.nodalNetOutflow_eq_supply u).symm
  rw [hBal]
  simp only [nodalNetOutflow_def, Finset.sum_sub_distrib]
  have hSrc : (∑ u : Fin V, ∑ a ∈ Finset.univ.filter (fun a ↦ G.src a = u), st.flow a) =
      ∑ a, st.flow a := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := G.src) (f := st.flow) (fun _ _ ↦ Finset.mem_univ _))
  have hDst : (∑ u : Fin V, ∑ a ∈ Finset.univ.filter (fun a ↦ G.dst a = u), st.flow a) =
      ∑ a, st.flow a := by
    simpa using (Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := G.dst) (f := st.flow) (fun _ _ ↦ Finset.mem_univ _))
  rw [hSrc, hDst, sub_self]

/-- Valve mode characterization: in any linearly feasible state, an open valve ($z_a = 1$) acts as a
short pipe with $p_u = p_v$, while a closed valve ($z_a = 0$) enforces zero flow $q_a = 0$ and
bounded pressure differential $|p_u - p_v| \le \Delta \overline{p}_a$. -/
theorem IsGasNetworkLinearFeasible.valve_modes
    {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv} {st : GasNetworkState G}
    (hLin : IsGasNetworkLinearFeasible G st) (a : Fin A_va) :
    (st.valveOpen a = 1 → st.press (G.src (.va a)) = st.press (G.dst (.va a))) ∧
      (st.valveOpen a = 0 → st.flow (.va a) = 0 ∧
        |st.press (G.src (.va a)) - st.press (G.dst (.va a))| ≤ G.valveDpUb a) := by
  obtain ⟨hQ1, hQ2, hP1, hP2⟩ := hLin.2.2.1 a
  refine ⟨fun hz1 ↦ ?_, fun hz0 ↦ ?_⟩
  · rw [hz1] at hP1 hP2; linarith
  · rw [hz0] at hQ1 hQ2 hP1 hP2
    exact ⟨by linarith, abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩

end GasNetworkModel

/-! ### Canonical MINLP encoding with compressor objective and per-pipe pressure copies -/

section MINLPEncoding

/-- Structured continuous variable index type: nodal pressures `Fin V`, arc flows `GasArc`,
compressor pressure boosts `Fin A_cs`, control-valve pressure drops `Fin A_cv`, per-pipe
inlet-pressure copies `Fin A_pipe`, and per-pipe outlet-pressure copies `Fin A_pipe`. -/
abbrev GasContVar (V A_pipe A_sp A_va A_cs A_cv : ℕ) : Type :=
  Fin V ⊕ GasArc A_pipe A_sp A_va A_cs A_cv ⊕ Fin A_cs ⊕ Fin A_cv ⊕ Fin A_pipe ⊕ Fin A_pipe

/-- Structured full variable index type combining continuous variables and binary valve variables
`Fin A_va`. -/
abbrev GasAllVar (V A_pipe A_sp A_va A_cs A_cv : ℕ) : Type :=
  GasContVar V A_pipe A_sp A_va A_cs A_cv ⊕ Fin A_va

/-- Structured linear-inequality row index type covering Kirchhoff mass balance, short pipes,
valves, compressor stations, control valves, and per-pipe auxiliary pressure copy equalities. -/
abbrev GasLinRow (V A_pipe A_sp A_va A_cs A_cv : ℕ) : Type :=
  (Fin V ⊕ Fin V) ⊕ (Fin A_sp ⊕ Fin A_sp) ⊕ ((Fin A_va ⊕ Fin A_va) ⊕ (Fin A_va ⊕ Fin A_va)) ⊕
    (Fin A_cs ⊕ Fin A_cs) ⊕ (Fin A_cv ⊕ Fin A_cv) ⊕ ((Fin A_pipe ⊕ Fin A_pipe) ⊕
      (Fin A_pipe ⊕ Fin A_pipe))

/-- Total number of directed arcs in `GasArc`. -/
def gasNumArcs (A_pipe A_sp A_va A_cs A_cv : ℕ) : ℕ :=
  A_pipe + (A_sp + (A_va + (A_cs + A_cv)))

/-- Total number of continuous variables in `GasNetworkData.toMINLPData`. -/
def gasNumContVars (V A_pipe A_sp A_va A_cs A_cv : ℕ) : ℕ :=
  V + (gasNumArcs A_pipe A_sp A_va A_cs A_cv + (A_cs + (A_cv + (A_pipe + A_pipe))))

/-- Total number of linear inequality rows in `GasNetworkData.toMINLPData`. -/
def gasNumLinRows (V A_pipe A_sp A_va A_cs A_cv : ℕ) : ℕ :=
  (V + V) + ((A_sp + A_sp) + (((A_va + A_va) + (A_va + A_va)) +
    ((A_cs + A_cs) + ((A_cv + A_cv) + ((A_pipe + A_pipe) + (A_pipe + A_pipe))))))

/-- Helper equivalence combining component bijections into `Fin (m + n)`. -/
def gasSumFinEquiv {m n : ℕ} {α β : Type*} (eα : α ≃ Fin m) (eβ : β ≃ Fin n) :
    α ⊕ β ≃ Fin (m + n) :=
  (Equiv.sumCongr eα eβ).trans finSumFinEquiv

variable {V A_pipe A_sp A_va A_cs A_cv : ℕ}

/-- Constructive bijection between `GasArc` and `Fin (gasNumArcs ...)`. -/
def gasArcEquiv : GasArc A_pipe A_sp A_va A_cs A_cv ≃ Fin (gasNumArcs A_pipe A_sp A_va A_cs A_cv) :=
  gasSumFinEquiv (Equiv.refl _) (gasSumFinEquiv (Equiv.refl _)
    (gasSumFinEquiv (Equiv.refl _) (gasSumFinEquiv (Equiv.refl _) (Equiv.refl _))))

/-- Constructive bijection between `GasContVar` and `Fin (gasNumContVars ...)`. -/
def gasContVarEquiv :
    GasContVar V A_pipe A_sp A_va A_cs A_cv ≃ Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) :=
  gasSumFinEquiv (Equiv.refl _) (gasSumFinEquiv gasArcEquiv (gasSumFinEquiv (Equiv.refl _)
    (gasSumFinEquiv (Equiv.refl _) (gasSumFinEquiv (Equiv.refl _) (Equiv.refl _)))))

/-- Constructive bijection between all structured variables `GasAllVar` and `Fin n ⊕ Fin A_va`. -/
def gasAllVarEquiv :
    GasAllVar V A_pipe A_sp A_va A_cs A_cv ≃
      (Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va) :=
  Equiv.sumCongr gasContVarEquiv (Equiv.refl _)

/-- Constructive bijection between `GasLinRow` and `Fin (gasNumLinRows ...)`. -/
def gasLinRowEquiv :
    GasLinRow V A_pipe A_sp A_va A_cs A_cv ≃ Fin (gasNumLinRows V A_pipe A_sp A_va A_cs A_cv) :=
  let eVV := gasSumFinEquiv (Equiv.refl (Fin V)) (Equiv.refl (Fin V))
  let eSp := gasSumFinEquiv (Equiv.refl (Fin A_sp)) (Equiv.refl (Fin A_sp))
  let eVa := gasSumFinEquiv (gasSumFinEquiv (Equiv.refl (Fin A_va)) (Equiv.refl (Fin A_va)))
    (gasSumFinEquiv (Equiv.refl (Fin A_va)) (Equiv.refl (Fin A_va)))
  let eCs := gasSumFinEquiv (Equiv.refl (Fin A_cs)) (Equiv.refl (Fin A_cs))
  let eCv := gasSumFinEquiv (Equiv.refl (Fin A_cv)) (Equiv.refl (Fin A_cv))
  let ePi := gasSumFinEquiv (gasSumFinEquiv (Equiv.refl (Fin A_pipe)) (Equiv.refl (Fin A_pipe)))
    (gasSumFinEquiv (Equiv.refl (Fin A_pipe)) (Equiv.refl (Fin A_pipe)))
  gasSumFinEquiv eVV (gasSumFinEquiv eSp (gasSumFinEquiv eVa
    (gasSumFinEquiv eCs (gasSumFinEquiv eCv ePi))))

/-- Structured variable tag for nodal pressure $p_u$. -/
def gasPressVar (u : Fin V) : GasAllVar V A_pipe A_sp A_va A_cs A_cv := Sum.inl (Sum.inl u)
/-- Structured variable tag for arc mass flow $q_a$. -/
def gasFlowVar (a : GasArc A_pipe A_sp A_va A_cs A_cv) : GasAllVar V A_pipe A_sp A_va A_cs A_cv :=
  Sum.inl (Sum.inr (Sum.inl a))
/-- Structured variable tag for compressor station pressure boost $\Delta p_a$. -/
def gasDpCsVar (a : Fin A_cs) : GasAllVar V A_pipe A_sp A_va A_cs A_cv :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inl a)))
/-- Structured variable tag for control valve pressure drop $\Delta p_a$. -/
def gasDpCvVar (a : Fin A_cv) : GasAllVar V A_pipe A_sp A_va A_cs A_cv :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
/-- Structured variable tag for pipe inlet-pressure copy. -/
def gasPuCopyVar (a : Fin A_pipe) : GasAllVar V A_pipe A_sp A_va A_cs A_cv :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
/-- Structured variable tag for pipe outlet-pressure copy. -/
def gasPvCopyVar (a : Fin A_pipe) : GasAllVar V A_pipe A_sp A_va A_cs A_cv :=
  Sum.inl (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))))
/-- Structured variable tag for binary valve open indicator $z_a$. -/
def gasValveOpenVar (a : Fin A_va) : GasAllVar V A_pipe A_sp A_va A_cs A_cv := Sum.inr a

/-- Continuous variable index in `Fin n` of the $a$-th pipe inlet-pressure copy. -/
def pipePuCopyIdx (a : Fin A_pipe) : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) :=
  gasContVarEquiv (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl a)))))
/-- Continuous variable index in `Fin n` of the $a$-th pipe mass flow. -/
def pipeFlowIdx (a : Fin A_pipe) : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) :=
  gasContVarEquiv (Sum.inr (Sum.inl (.pipe a)))
/-- Continuous variable index in `Fin n` of the $a$-th pipe outlet-pressure copy. -/
def pipePvCopyIdx (a : Fin A_pipe) : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) :=
  gasContVarEquiv (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr a)))))

private theorem pipePuCopyIdx_ne_pipeFlowIdx (a b : Fin A_pipe) :
    pipePuCopyIdx (V := V) (A_sp := A_sp) (A_va := A_va) (A_cs := A_cs) (A_cv := A_cv) a ≠
      pipeFlowIdx b := fun h ↦ by cases gasContVarEquiv.injective h
private theorem pipePvCopyIdx_ne_pipePuCopyIdx (a b : Fin A_pipe) :
    pipePvCopyIdx (V := V) (A_sp := A_sp) (A_va := A_va) (A_cs := A_cs) (A_cv := A_cv) a ≠
      pipePuCopyIdx b := fun h ↦ by cases gasContVarEquiv.injective h
private theorem pipePvCopyIdx_ne_pipeFlowIdx (a b : Fin A_pipe) :
    pipePvCopyIdx (V := V) (A_sp := A_sp) (A_va := A_va) (A_cs := A_cs) (A_cv := A_cv) a ≠
      pipeFlowIdx b := fun h ↦ by cases gasContVarEquiv.injective h

/-- Indicator vector on structured variables comparing indices via `gasAllVarEquiv`. -/
def gasSingle (v : GasAllVar V A_pipe A_sp A_va A_cs A_cv) (c : ℝ)
    (w : GasAllVar V A_pipe A_sp A_va A_cs A_cv) : ℝ :=
  if gasAllVarEquiv w = gasAllVarEquiv v then c else 0

/-- Structured objective vector placing weight `1` on each compressor-station boost coordinate
`dpCs a` and `0` on all other coordinates. -/
def gasCostVec : GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ
  | .inl (.inr (.inr (.inl _))) => 1
  | _ => 0

/-- Structured coefficient row of the gas network linear system $A x \ge b$. -/
def GasNetworkData.rowVec (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    GasLinRow V A_pipe A_sp A_va A_cs A_cv → GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ
  | .inl (.inl u) => fun v ↦ match v with
      | .inl (.inr (.inl a)) => (if G.src a = u then 1 else 0) - (if G.dst a = u then 1 else 0)
      | _ => 0
  | .inl (.inr u) => fun v ↦ match v with
      | .inl (.inr (.inl a)) => (if G.dst a = u then 1 else 0) - (if G.src a = u then 1 else 0)
      | _ => 0
  | .inr (.inl (.inl a)) =>
      gasSingle (gasPressVar (G.src (.sp a))) 1 - gasSingle (gasPressVar (G.dst (.sp a))) 1
  | .inr (.inl (.inr a)) =>
      gasSingle (gasPressVar (G.dst (.sp a))) 1 - gasSingle (gasPressVar (G.src (.sp a))) 1
  | .inr (.inr (.inl (.inl (.inl a)))) =>
      gasSingle (gasFlowVar (.va a)) 1 - gasSingle (gasValveOpenVar a) (G.qLb (.va a))
  | .inr (.inr (.inl (.inl (.inr a)))) =>
      gasSingle (gasValveOpenVar a) (G.qUb (.va a)) - gasSingle (gasFlowVar (.va a)) 1
  | .inr (.inr (.inl (.inr (.inl a)))) =>
      let u := G.src (.va a); let v := G.dst (.va a)
      gasSingle (gasPressVar v) 1 - gasSingle (gasPressVar u) 1 -
        gasSingle (gasValveOpenVar a) (G.valveDpUb a)
  | .inr (.inr (.inl (.inr (.inr a)))) =>
      let u := G.src (.va a); let v := G.dst (.va a)
      gasSingle (gasPressVar u) 1 - gasSingle (gasPressVar v) 1 -
        gasSingle (gasValveOpenVar a) (G.valveDpUb a)
  | .inr (.inr (.inr (.inl (.inl a)))) =>
      let u := G.src (.cs a); let v := G.dst (.cs a)
      gasSingle (gasPressVar v) 1 - gasSingle (gasPressVar u) 1 - gasSingle (gasDpCsVar a) 1
  | .inr (.inr (.inr (.inl (.inr a)))) =>
      let u := G.src (.cs a); let v := G.dst (.cs a)
      gasSingle (gasPressVar u) 1 + gasSingle (gasDpCsVar a) 1 - gasSingle (gasPressVar v) 1
  | .inr (.inr (.inr (.inr (.inl (.inl a))))) =>
      let u := G.src (.cv a); let v := G.dst (.cv a)
      gasSingle (gasPressVar v) 1 - gasSingle (gasPressVar u) 1 + gasSingle (gasDpCvVar a) 1
  | .inr (.inr (.inr (.inr (.inl (.inr a))))) =>
      let u := G.src (.cv a); let v := G.dst (.cv a)
      gasSingle (gasPressVar u) 1 - gasSingle (gasDpCvVar a) 1 - gasSingle (gasPressVar v) 1
  | .inr (.inr (.inr (.inr (.inr (.inl (.inl a)))))) =>
      gasSingle (gasPuCopyVar a) 1 - gasSingle (gasPressVar (G.src (.pipe a))) 1
  | .inr (.inr (.inr (.inr (.inr (.inl (.inr a)))))) =>
      gasSingle (gasPressVar (G.src (.pipe a))) 1 - gasSingle (gasPuCopyVar a) 1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))) =>
      gasSingle (gasPvCopyVar a) 1 - gasSingle (gasPressVar (G.dst (.pipe a))) 1
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))) =>
      gasSingle (gasPressVar (G.dst (.pipe a))) 1 - gasSingle (gasPvCopyVar a) 1

/-- Structured right-hand-side vector of the gas network linear system $A x \ge b$. -/
def GasNetworkData.rowRhs (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    GasLinRow V A_pipe A_sp A_va A_cs A_cv → ℝ
  | .inl (.inl u) => G.supply u
  | .inl (.inr u) => -G.supply u
  | .inr (.inl _) => 0
  | .inr (.inr (.inl (.inl _))) => 0
  | .inr (.inr (.inl (.inr (.inl a)))) => -G.valveDpUb a
  | .inr (.inr (.inl (.inr (.inr a)))) => -G.valveDpUb a
  | .inr (.inr (.inr _)) => 0

/-- Structured variable lower bounds $\underline{x}$ of `G.toMINLPData`. -/
def GasNetworkData.varLb (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ
  | .inl (.inl u) => G.pLb u
  | .inl (.inr (.inl a)) => G.qLb a
  | .inl (.inr (.inr (.inl _))) => 0
  | .inl (.inr (.inr (.inr (.inl _)))) => 0
  | .inl (.inr (.inr (.inr (.inr (.inl a))))) => G.pLb (G.src (.pipe a))
  | .inl (.inr (.inr (.inr (.inr (.inr a))))) => G.pLb (G.dst (.pipe a))
  | .inr _ => ((0 : ℤ) : ℝ)

/-- Structured variable upper bounds $\overline{x}$ of `G.toMINLPData`. -/
def GasNetworkData.varUb (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ
  | .inl (.inl u) => G.pUb u
  | .inl (.inr (.inl a)) => G.qUb a
  | .inl (.inr (.inr (.inl a))) => G.csDpUb a
  | .inl (.inr (.inr (.inr (.inl a)))) => G.cvDpUb a
  | .inl (.inr (.inr (.inr (.inr (.inl a))))) => G.pUb (G.src (.pipe a))
  | .inl (.inr (.inr (.inr (.inr (.inr a))))) => G.pUb (G.dst (.pipe a))
  | .inr _ => ((1 : ℤ) : ℝ)

/-- Argument index set `{pipePuCopyIdx a, pipeFlowIdx a}` of the $a$-th pipe nonlinearity. -/
def gasPipeArgIndices (V A_pipe A_sp A_va A_cs A_cv : ℕ) (a : Fin A_pipe) :
    Finset (Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv)) :=
  {pipePuCopyIdx a, pipeFlowIdx a}

theorem card_gasPipeArgIndices (V A_pipe A_sp A_va A_cs A_cv : ℕ) (a : Fin A_pipe) :
    (gasPipeArgIndices V A_pipe A_sp A_va A_cs A_cv a).card = 2 :=
  Finset.card_pair (pipePuCopyIdx_ne_pipeFlowIdx a a)

/-- Canonical `MINLPData` encoding of a stationary gas transport network `G`, with compressor
activity objective $\sum_{a \in A_{\mathrm{cs}}} \Delta p_a$, exact linear constraints for Kirchhoff
mass conservation, short pipes, valves, compressor stations, control valves, and per-pipe pressure
copies, and exact real-gas pipe nonlinearities. -/
noncomputable def GasNetworkData.toMINLPData (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    MINLPData (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) A_va
      (gasNumLinRows V A_pipe A_sp A_va A_cs A_cv) A_pipe where
  c := fun idx ↦ gasCostVec (gasAllVarEquiv.symm idx)
  A := Matrix.of fun r idx ↦ G.rowVec (gasLinRowEquiv.symm r) (gasAllVarEquiv.symm idx)
  b := fun r ↦ G.rowRhs (gasLinRowEquiv.symm r)
  xLb := fun idx ↦ G.varLb (gasAllVarEquiv.symm idx)
  xUb := fun idx ↦ G.varUb (gasAllVarEquiv.symm idx)
  argIndices := gasPipeArgIndices V A_pipe A_sp A_va A_cs A_cv
  rhsIndex := pipePvCopyIdx
  nonlin := fun a u ↦
    let pu := u ⟨pipePuCopyIdx a, by simp [gasPipeArgIndices]⟩
    let q := u ⟨pipeFlowIdx a, by simp [gasPipeArgIndices]⟩
    pipeOutletPressure (G.pipeParams a) pu (q / (G.pipeParams a).crossArea)
  lipConst := fun _ ↦ 1

/-- Coordinate Lipschitz weights on `G.toMINLPData.argIndices a` for pipe `a`. -/
noncomputable def GasNetworkData.pipeCoordWeights
    (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (a : Fin A_pipe)
    (ℓ : G.toMINLPData.argIndices a) : ℝ :=
  let B := G.pipeVarBounds a
  if ℓ.1 = pipePuCopyIdx a then
    pipeWeightPu (G.pipeParams a) B.puLb B.puUb (B.qUb / (G.pipeParams a).crossArea)
  else
    pipeWeightFlow (G.pipeParams a) B.puLb B.qLb B.qUb

private theorem pipeCoordWeights_nonneg (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (a : Fin A_pipe) (ℓ : G.toMINLPData.argIndices a) : 0 ≤ G.pipeCoordWeights a ℓ := by
  dsimp only [GasNetworkData.pipeCoordWeights]
  split_ifs
  · exact pipeWeightPu_nonneg _ _ _ _
  · exact pipeWeightFlow_nonneg _ _ _ _

/-- Box-weighted $\ell_1$ Lipschitz seminorm family for `G.toMINLPData`. -/
noncomputable def GasNetworkData.seminorms (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (a : Fin A_pipe) : Seminorm ℝ (G.toMINLPData.argIndices a → ℝ) :=
  weightedL1Seminorm (G.pipeCoordWeights a) (by exact pipeCoordWeights_nonneg G a)

/-- Non-overlapping nonlinear variable index sets hold unconditionally for `G.toMINLPData` on
every graph topology, including networks with cycles and shared junctions. -/
theorem hasDisjointNonlinearIndices_toMINLPData
    (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) :
    HasDisjointNonlinearIndices G.toMINLPData := by
  intro a₁ a₂ hne
  rw [Finset.disjoint_left]
  intro idx h1 h2
  simp only [GasNetworkData.toMINLPData, gasPipeArgIndices, Finset.mem_insert,
    Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with h | h | h
  · exact hne (by simpa using gasContVarEquiv.injective h)
  · exact pipePvCopyIdx_ne_pipePuCopyIdx a₁ a₂ h
  · exact pipePvCopyIdx_ne_pipeFlowIdx a₁ a₂ h
  · exact pipePvCopyIdx_ne_pipePuCopyIdx a₂ a₁ h.symm
  · exact hne (by simpa using gasContVarEquiv.injective h)
  · exact pipePuCopyIdx_ne_pipeFlowIdx a₁ a₂ h
  · exact pipePvCopyIdx_ne_pipeFlowIdx a₂ a₁ h.symm
  · exact pipePuCopyIdx_ne_pipeFlowIdx a₂ a₁ h.symm
  · exact hne (by simpa [GasArc.pipe] using gasContVarEquiv.injective h)

/-- Every well-formed gas network induces a well-formed MINLP instance (`IsWellFormedMINLP`) with
respect to `G.seminorms`. -/
theorem IsWellFormedGasNetwork.isWellFormedMINLP {G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv}
    (hWF : IsWellFormedGasNetwork G) : IsWellFormedMINLP G.toMINLPData G.seminorms := by
  refine ⟨?_, ?_, ?_, ?_, fun a ↦ isMonotoneSeminorm_weightedL1Seminorm _ _, fun a ↦ ?_⟩
  · intro idx
    simp only [GasNetworkData.toMINLPData]
    rcases gasAllVarEquiv.symm idx with (u | a | a | a | a | a) | _
    · exact hWF.pLb_le_pUb u
    · exact hWF.qLb_le_qUb a
    · exact hWF.csDpUb_nonneg a
    · exact hWF.cvDpUb_nonneg a
    · exact hWF.pLb_le_pUb _
    · exact hWF.pLb_le_pUb _
    · norm_num [GasNetworkData.varLb, GasNetworkData.varUb]
  · intro k
    have hEq : (gasAllVarEquiv (V := V) (A_pipe := A_pipe) (A_sp := A_sp) (A_cs := A_cs)
        (A_cv := A_cv)).symm (Sum.inr k) = Sum.inr k := rfl
    simp only [GasNetworkData.toMINLPData, hEq, GasNetworkData.varLb]; exact ⟨0, rfl⟩
  · intro k
    have hEq : (gasAllVarEquiv (V := V) (A_pipe := A_pipe) (A_sp := A_sp) (A_cs := A_cs)
        (A_cv := A_cv)).symm (Sum.inr k) = Sum.inr k := rfl
    simp only [GasNetworkData.toMINLPData, hEq, GasNetworkData.varUb]; exact ⟨1, rfl⟩
  · intro a hMem
    simp only [GasNetworkData.toMINLPData, gasPipeArgIndices, Finset.mem_insert,
      Finset.mem_singleton] at hMem
    rcases hMem with h | h
    · exact pipePvCopyIdx_ne_pipePuCopyIdx a a h
    · exact pipePvCopyIdx_ne_pipeFlowIdx a a h
  · let P := G.pipeParams a; let B := G.pipeVarBounds a
    have hP := hWF.physicalPipes a; have hB := hWF.pipeBounds a
    have hLip2D := isLipschitzOnBox_pipeOutletPressure_flow hP hB hB.puLb_le_puUb hB.qLb_le_qUb
      Set.Subset.rfl Set.Subset.rfl
    let ℓPu : G.toMINLPData.argIndices a := ⟨pipePuCopyIdx a, by
      simp [GasNetworkData.toMINLPData, gasPipeArgIndices]⟩
    let ℓFl : G.toMINLPData.argIndices a := ⟨pipeFlowIdx a, by
      simp [GasNetworkData.toMINLPData, gasPipeArgIndices]⟩
    have hNeℓ : ℓPu ≠ ℓFl := fun h ↦ pipePuCopyIdx_ne_pipeFlowIdx a a (congrArg Subtype.val h)
    have hUnivPair : (Finset.univ : Finset (G.toMINLPData.argIndices a)) = {ℓPu, ℓFl} := by
      ext ⟨idx, hidx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases (by simpa [GasNetworkData.toMINLPData, gasPipeArgIndices] using hidx :
          idx = pipePuCopyIdx a ∨ idx = pipeFlowIdx a) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hLbPu : projArgs (G.toMINLPData.argIndices a) G.toMINLPData.xLb ℓPu = B.puLb := by
      simp [projArgs_apply, GasNetworkData.toMINLPData, ℓPu, pipePuCopyIdx, gasAllVarEquiv,
        GasNetworkData.varLb, B, GasNetworkData.pipeVarBounds]
    have hUbPu : projArgs (G.toMINLPData.argIndices a) G.toMINLPData.xUb ℓPu = B.puUb := by
      simp [projArgs_apply, GasNetworkData.toMINLPData, ℓPu, pipePuCopyIdx, gasAllVarEquiv,
        GasNetworkData.varUb, B, GasNetworkData.pipeVarBounds]
    have hLbFl : projArgs (G.toMINLPData.argIndices a) G.toMINLPData.xLb ℓFl = B.qLb := by
      simp [projArgs_apply, GasNetworkData.toMINLPData, ℓFl, pipeFlowIdx, gasAllVarEquiv,
        GasNetworkData.varLb, B, GasNetworkData.pipeVarBounds]
    have hUbFl : projArgs (G.toMINLPData.argIndices a) G.toMINLPData.xUb ℓFl = B.qUb := by
      simp [projArgs_apply, GasNetworkData.toMINLPData, ℓFl, pipeFlowIdx, gasAllVarEquiv,
        GasNetworkData.varUb, B, GasNetworkData.pipeVarBounds]
    refine ⟨zero_le_one, fun u hu v hv ↦ ?_⟩
    let u2 : Fin 2 → ℝ := ![u ℓPu, u ℓFl]
    let v2 : Fin 2 → ℝ := ![v ℓPu, v ℓFl]
    have hu2 : u2 ∈ Set.Icc ![B.puLb, B.qLb] ![B.puUb, B.qUb] := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · exact hLbPu ▸ hu.1 ℓPu
      · exact hLbFl ▸ hu.1 ℓFl
      · exact hUbPu ▸ hu.2 ℓPu
      · exact hUbFl ▸ hu.2 ℓFl
    have hv2 : v2 ∈ Set.Icc ![B.puLb, B.qLb] ![B.puUb, B.qUb] := by
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;> fin_cases i
      · exact hLbPu ▸ hv.1 ℓPu
      · exact hLbFl ▸ hv.1 ℓFl
      · exact hUbPu ▸ hv.2 ℓPu
      · exact hUbFl ▸ hv.2 ℓFl
    have hApp := hLip2D.2 u2 hu2 v2 hv2
    have hSemEq : G.seminorms a (u - v) =
        pipeBoxSeminorm P B.puLb B.puUb B.qLb B.qUb (u2 - v2) := by
      simp only [GasNetworkData.seminorms, weightedL1Seminorm_apply, pipeBoxSeminorm_apply]
      rw [hUnivPair, Finset.sum_pair hNeℓ]
      have hFlNe : ℓFl.1 ≠ pipePuCopyIdx a := (pipePuCopyIdx_ne_pipeFlowIdx a a).symm
      simp [GasNetworkData.pipeCoordWeights, ℓPu, hFlNe, u2, v2, P, B]
    change |pipeOutletPressure P (u ℓPu) (u ℓFl / P.crossArea) -
        pipeOutletPressure P (v ℓPu) (v ℓFl / P.crossArea)| ≤ 1 * G.seminorms a (u - v)
    rw [hSemEq]
    simpa only [u2, v2, P, Matrix.cons_val_zero, Matrix.cons_val_one] using hApp

/-- Embeds a `GasNetworkState G` into a full vector for `G.toMINLPData`, setting each pipe's
auxiliary pressure copies equal to the corresponding endpoint nodal pressures. -/
def embedGasState (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (st : GasNetworkState G) :
    Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ :=
  fun idx ↦ match gasAllVarEquiv.symm idx with
    | .inl (.inl u) => st.press u
    | .inl (.inr (.inl a)) => st.flow a
    | .inl (.inr (.inr (.inl a))) => st.dpCs a
    | .inl (.inr (.inr (.inr (.inl a)))) => st.dpCv a
    | .inl (.inr (.inr (.inr (.inr (.inl a))))) => st.press (G.src (.pipe a))
    | .inl (.inr (.inr (.inr (.inr (.inr a))))) => st.press (G.dst (.pipe a))
    | .inr a => st.valveOpen a

/-- Extracts the `GasNetworkState G` coordinates from a vector of `G.toMINLPData`. -/
def extractGasState (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) : GasNetworkState G where
  press u := x (gasAllVarEquiv (gasPressVar u))
  flow a := x (gasAllVarEquiv (gasFlowVar a))
  dpCs a := x (gasAllVarEquiv (gasDpCsVar a))
  dpCv a := x (gasAllVarEquiv (gasDpCvVar a))
  valveOpen a := x (gasAllVarEquiv (gasValveOpenVar a))

theorem extractGasState_embedGasState (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) : extractGasState G (embedGasState G st) = st := by
  ext <;>
    simp [extractGasState, embedGasState, gasPressVar, gasFlowVar, gasDpCsVar, gasDpCvVar,
      gasValveOpenVar]

/-- Exact agreement between the MINLP linear objective `dotProduct G.toMINLPData.c x` and the
compressor-station activity objective `gasNetworkObj G (extractGasState G x)`. -/
theorem dotProduct_c_toMINLPData (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) :
    dotProduct G.toMINLPData.c x = gasNetworkObj G (extractGasState G x) := by
  let f : GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ :=
    fun v ↦ gasCostVec v * x (gasAllVarEquiv v)
  simp only [GasNetworkData.toMINLPData, dotProduct]
  rw [← Equiv.sum_comp gasAllVarEquiv (fun idx ↦ gasCostVec (gasAllVarEquiv.symm idx) * x idx)]
  have hCongr : (∑ v, gasCostVec (gasAllVarEquiv.symm (gasAllVarEquiv v)) * x (gasAllVarEquiv v)) =
      ∑ v, f v := Finset.sum_congr rfl fun v _ ↦ by simp [f]
  rw [hCongr]
  simp [Fintype.sum_sum_type, f, gasCostVec, gasNetworkObj_def, extractGasState, gasDpCsVar]

theorem dotProduct_c_embedGasState (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) :
    dotProduct G.toMINLPData.c (embedGasState G st) = gasNetworkObj G st := by
  rw [dotProduct_c_toMINLPData, extractGasState_embedGasState]

private theorem mulVec_row_eq (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ)
    (r : GasLinRow V A_pipe A_sp A_va A_cs A_cv) :
    (G.toMINLPData.A *ᵥ x) (gasLinRowEquiv r) = ∑ v, G.rowVec r v * x (gasAllVarEquiv v) := by
  simp only [GasNetworkData.toMINLPData, mulVec, dotProduct, Matrix.of_apply]
  rw [Equiv.symm_apply_apply]
  rw [← Equiv.sum_comp gasAllVarEquiv (fun idx ↦ G.rowVec r (gasAllVarEquiv.symm idx) * x idx)]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [Equiv.symm_apply_apply]

private theorem sum_piSingle_mul (a : GasAllVar V A_pipe A_sp A_va A_cs A_cv) (c : ℝ)
    (f : GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ) :
    (∑ v, gasSingle a c v * f v) = c * f a := by
  rw [Finset.sum_eq_single a]
  · simp [gasSingle]
  · intro b _ hb
    have hne : gasAllVarEquiv b ≠ gasAllVarEquiv a := fun h ↦ hb (gasAllVarEquiv.injective h)
    simp [gasSingle, hne]
  · intro h; exact False.elim (h (Finset.mem_univ a))

private theorem int_and_Icc_zero_one_iff {s : ℝ} :
    (((0 : ℤ) : ℝ) ≤ s ∧ s ≤ ((1 : ℤ) : ℝ) ∧ ∃ z : ℤ, s = (z : ℝ)) ↔ (s = 0 ∨ s = 1) := by
  constructor
  · rintro ⟨h0, h1, z, rfl⟩
    have hz0 : (0 : ℤ) ≤ z := Int.cast_le.mp h0
    have hz1 : z ≤ 1 := Int.cast_le.mp h1
    rcases (by omega : z = 0 ∨ z = 1) with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨by norm_num, by norm_num, 0, by norm_num⟩
    · exact ⟨by norm_num, by norm_num, 1, by norm_num⟩

private theorem sum_flowBalPos_eq (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (y : GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ) (u : Fin V) :
    (∑ v, G.rowVec (.inl (.inl u)) v * y v) =
      nodalNetOutflow G (fun a ↦ y (gasFlowVar a)) u := by
  rw [Fintype.sum_sum_type]
  have hInr : (∑ z : Fin A_va, G.rowVec (.inl (.inl u)) (.inr z) * y (.inr z)) = 0 := by
    simp [GasNetworkData.rowVec]
  rw [hInr, add_zero, Fintype.sum_sum_type]
  have hV : (∑ w : Fin V, G.rowVec (.inl (.inl u)) (.inl (.inl w)) * y (.inl (.inl w))) = 0 := by
    simp [GasNetworkData.rowVec]
  rw [hV, zero_add, Fintype.sum_sum_type]
  have hTail : (∑ c : Fin A_cs ⊕ Fin A_cv ⊕ Fin A_pipe ⊕ Fin A_pipe,
      G.rowVec (.inl (.inl u)) (.inl (.inr (.inr c))) * y (.inl (.inr (.inr c)))) = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [GasNetworkData.rowVec]
  rw [hTail, add_zero]
  simp only [GasNetworkData.rowVec, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
    nodalNetOutflow_def, Finset.sum_filter, gasFlowVar]

private theorem sum_flowBalNeg_eq (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (y : GasAllVar V A_pipe A_sp A_va A_cs A_cv → ℝ) (u : Fin V) :
    (∑ v, G.rowVec (.inl (.inr u)) v * y v) = -nodalNetOutflow G (fun a ↦ y (gasFlowVar a)) u := by
  have hNeg : ∀ v, G.rowVec (.inl (.inr u)) v = -G.rowVec (.inl (.inl u)) v := by
    rintro ((w | a | a | a | a | a) | z) <;> simp [GasNetworkData.rowVec]
  simp only [hNeg, neg_mul, Finset.sum_neg_distrib, sum_flowBalPos_eq]

/-- Exact equivalence between `IsLinMixedIntFeasible G.toMINLPData x` and
`IsGasNetworkLinearFeasible G (extractGasState G x)` together with auxiliary copy consistency
`x = embedGasState G (extractGasState G x)`. -/
theorem isLinMixedIntFeasible_toMINLPData_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) :
    IsLinMixedIntFeasible G.toMINLPData x ↔
      IsGasNetworkLinearFeasible G (extractGasState G x) ∧
        x = embedGasState G (extractGasState G x) := by
  let y := fun v ↦ x (gasAllVarEquiv v)
  let st := extractGasState G x
  have hRowIff : (G.toMINLPData.b ≤ G.toMINLPData.A *ᵥ x) ↔
      ∀ r : GasLinRow V A_pipe A_sp A_va A_cs A_cv, G.rowRhs r ≤ ∑ v, G.rowVec r v * y v := by
    refine ⟨fun h r ↦ ?_, fun h rIdx ↦ ?_⟩
    · have hr := h (gasLinRowEquiv r); rw [mulVec_row_eq] at hr
      simpa [GasNetworkData.toMINLPData, y] using hr
    · have hr := h (gasLinRowEquiv.symm rIdx)
      have hmv := mulVec_row_eq G x (gasLinRowEquiv.symm rIdx)
      rw [Equiv.apply_symm_apply] at hmv; rw [hmv]
      simpa only [GasNetworkData.toMINLPData, y] using hr
  have hBndIff : (G.toMINLPData.xLb ≤ x ∧ x ≤ G.toMINLPData.xUb) ↔
      ∀ v, G.varLb v ≤ y v ∧ y v ≤ G.varUb v := by
    refine ⟨fun ⟨h1, h2⟩ v ↦ ⟨by simpa [GasNetworkData.toMINLPData, y] using h1 (gasAllVarEquiv v),
      by simpa [GasNetworkData.toMINLPData, y] using h2 (gasAllVarEquiv v)⟩, fun h ↦
        ⟨fun idx ↦ by simpa [GasNetworkData.toMINLPData, y] using (h (gasAllVarEquiv.symm idx)).1,
          fun idx ↦ by simpa [GasNetworkData.toMINLPData, y] using (h (gasAllVarEquiv.symm idx)).2⟩⟩
  have hMixIff : IsMixedInt x ↔ ∀ a : Fin A_va, ∃ z : ℤ, st.valveOpen a = (z : ℝ) := isMixedInt_iff
  rw [isLinMixedIntFeasible_iff, ← and_assoc (a := G.toMINLPData.xLb ≤ x),
    hRowIff, hBndIff, hMixIff]
  constructor
  · rintro ⟨hRows, hBnds, hIntVa⟩
    have hCopyEq : x = embedGasState G st := by
      ext idx; obtain ⟨v, rfl⟩ := gasAllVarEquiv.surjective idx
      rcases v with (u | a | a | a | a | a) | a
      · simp [embedGasState, st, extractGasState, gasPressVar]
      · simp [embedGasState, st, extractGasState, gasFlowVar]
      · simp [embedGasState, st, extractGasState, gasDpCsVar]
      · simp [embedGasState, st, extractGasState, gasDpCvVar]
      · have h1 := hRows (.inr (.inr (.inr (.inr (.inr (.inl (.inl a)))))))
        have h2 := hRows (.inr (.inr (.inr (.inr (.inr (.inl (.inr a)))))))
        simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib, sum_piSingle_mul, one_mul] at h1 h2
        simpa [embedGasState, st, extractGasState, y, gasPuCopyVar, gasPressVar] using
          (by linarith : y (gasPuCopyVar a) = y (gasPressVar (G.src (.pipe a))))
      · have h1 := hRows (.inr (.inr (.inr (.inr (.inr (.inr (.inl a)))))))
        have h2 := hRows (.inr (.inr (.inr (.inr (.inr (.inr (.inr a)))))))
        simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, sub_mul,
          Finset.sum_sub_distrib, sum_piSingle_mul, one_mul] at h1 h2
        simpa [embedGasState, st, extractGasState, y, gasPvCopyVar, gasPressVar] using
          (by linarith : y (gasPvCopyVar a) = y (gasPressVar (G.dst (.pipe a))))
      · simp [embedGasState, st, extractGasState, gasValveOpenVar]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, fun u ↦ hBnds (gasPressVar u), fun a ↦ hBnds (gasFlowVar a),
      fun a ↦ hBnds (gasDpCsVar a), fun a ↦ hBnds (gasDpCvVar a), fun a ↦
        int_and_Icc_zero_one_iff.mp ⟨(hBnds (gasValveOpenVar a)).1,
          (hBnds (gasValveOpenVar a)).2, hIntVa a⟩⟩, hCopyEq⟩
    · intro u
      have h1 := hRows (.inl (.inl u)); have h2 := hRows (.inl (.inr u))
      rw [sum_flowBalPos_eq, GasNetworkData.rowRhs] at h1
      rw [sum_flowBalNeg_eq, GasNetworkData.rowRhs] at h2
      exact (mass_balance_iff_nodalNetOutflow G st.flow u).mpr
        (by change nodalNetOutflow G (fun a ↦ y (gasFlowVar a)) u = G.supply u; linarith)
    · intro a
      have h1 := hRows (.inr (.inl (.inl a))); have h2 := hRows (.inr (.inl (.inr a)))
      simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, sum_piSingle_mul, one_mul] at h1 h2
      change y (gasPressVar (G.src (.sp a))) = y (gasPressVar (G.dst (.sp a))); linarith
    · intro a
      have h1 := hRows (.inr (.inr (.inl (.inl (.inl a)))))
      have h2 := hRows (.inr (.inr (.inl (.inl (.inr a)))))
      have h3 := hRows (.inr (.inr (.inl (.inr (.inl a)))))
      have h4 := hRows (.inr (.inr (.inl (.inr (.inr a)))))
      simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, sub_mul,
        Finset.sum_sub_distrib, sum_piSingle_mul, one_mul] at h1 h2 h3 h4
      dsimp only [st, extractGasState, y] at h1 h2 h3 h4 ⊢
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    · intro a
      have h1 := hRows (.inr (.inr (.inr (.inl (.inl a)))))
      have h2 := hRows (.inr (.inr (.inr (.inl (.inr a)))))
      simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, Pi.add_apply,
        sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_piSingle_mul,
        one_mul] at h1 h2
      dsimp only [st, extractGasState, y] at h1 h2 ⊢; linarith
    · intro a
      have h1 := hRows (.inr (.inr (.inr (.inr (.inl (.inl a))))))
      have h2 := hRows (.inr (.inr (.inr (.inr (.inl (.inr a))))))
      simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, Pi.add_apply,
        sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_piSingle_mul,
        one_mul] at h1 h2
      dsimp only [st, extractGasState, y] at h1 h2 ⊢; linarith
  · rintro ⟨hLin, hCopyEq⟩
    have hNet := hLin.nodalNetOutflow_eq_supply
    rcases hLin with ⟨_, hSp, hVa, hCs, hCv, hPressBnd, hFlowBnd, hDpCsBnd, hDpCvBnd, hBinVa⟩
    have hyPu : ∀ a : Fin A_pipe, y (gasPuCopyVar a) = st.press (G.src (.pipe a)) := fun a ↦ by
      change x (gasAllVarEquiv (gasPuCopyVar a)) = _; conv_lhs => rw [hCopyEq]
      simp [embedGasState, gasPuCopyVar, st]
    have hyPv : ∀ a : Fin A_pipe, y (gasPvCopyVar a) = st.press (G.dst (.pipe a)) := fun a ↦ by
      change x (gasAllVarEquiv (gasPvCopyVar a)) = _; conv_lhs => rw [hCopyEq]
      simp [embedGasState, gasPvCopyVar, st]
    refine ⟨?_, ?_, fun a ↦ (int_and_Icc_zero_one_iff.mpr (hBinVa a)).2.2⟩
    · rintro ((u | u) | r)
      · rw [sum_flowBalPos_eq, GasNetworkData.rowRhs]; exact (hNet u).symm.le
      · rw [sum_flowBalNeg_eq, GasNetworkData.rowRhs]
        have hb := hNet u; change -G.supply u ≤ -nodalNetOutflow G st.flow u; linarith
      · rcases r with (a | a) | ((a | a) | (a | a)) | (a | a) | (a | a) | ((a | a) | (a | a)) <;>
          simp only [GasNetworkData.rowRhs, GasNetworkData.rowVec, Pi.sub_apply, Pi.add_apply,
            sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_piSingle_mul,
            one_mul, hyPu, hyPv]
        · have hs := hSp a; dsimp [st, extractGasState, y] at hs ⊢; linarith
        · have hs := hSp a; dsimp [st, extractGasState, y] at hs ⊢; linarith
        · have hv := (hVa a).1; dsimp [st, extractGasState, y] at hv ⊢; linarith
        · have hv := (hVa a).2.1; dsimp [st, extractGasState, y] at hv ⊢; linarith
        · have hv := (hVa a).2.2.1; dsimp [st, extractGasState, y] at hv ⊢; linarith
        · have hv := (hVa a).2.2.2; dsimp [st, extractGasState, y] at hv ⊢; linarith
        · have hc := hCs a; dsimp [st, extractGasState, y] at hc ⊢; linarith
        · have hc := hCs a; dsimp [st, extractGasState, y] at hc ⊢; linarith
        · have hc := hCv a; dsimp [st, extractGasState, y] at hc ⊢; linarith
        · have hc := hCv a; dsimp [st, extractGasState, y] at hc ⊢; linarith
        · dsimp [st, extractGasState, y]; linarith
        · dsimp [st, extractGasState, y]; linarith
        · dsimp [st, extractGasState, y]; linarith
        · dsimp [st, extractGasState, y]; linarith
    · rintro ((u | a | a | a | a | a) | a)
      · exact hPressBnd u
      · exact hFlowBnd a
      · exact hDpCsBnd a
      · exact hDpCvBnd a
      · change G.pLb (G.src (.pipe a)) ≤ y (gasPuCopyVar a) ∧
          y (gasPuCopyVar a) ≤ G.pUb (G.src (.pipe a))
        rw [hyPu a]; exact hPressBnd (G.src (.pipe a))
      · change G.pLb (G.dst (.pipe a)) ≤ y (gasPvCopyVar a) ∧
          y (gasPvCopyVar a) ≤ G.pUb (G.dst (.pipe a))
        rw [hyPv a]; exact hPressBnd (G.dst (.pipe a))
      · have hb := int_and_Icc_zero_one_iff.mpr (hBinVa a); exact ⟨hb.1, hb.2.1⟩

/-- Exact MINLP feasibility equivalence for `G.toMINLPData`. -/
theorem isFeasible_toMINLPData_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) :
    IsFeasible G.toMINLPData x ↔
      IsGasNetworkFeasible G (extractGasState G x) ∧ x = embedGasState G (extractGasState G x) := by
  rw [isFeasible_iff, isLinMixedIntFeasible_toMINLPData_iff]
  constructor
  · rintro ⟨⟨hLin, hEmb⟩, hNonlin⟩
    refine ⟨⟨hLin, fun a ↦ ?_⟩, hEmb⟩
    have ha := (hNonlin a).symm; conv at ha => rw [hEmb]
    simpa [GasNetworkData.toMINLPData, projArgs_apply, projRhs_apply, embedGasState,
      pipePuCopyIdx, pipeFlowIdx, pipePvCopyIdx, gasAllVarEquiv] using ha
  · rintro ⟨⟨hLin, hPipes⟩, hEmb⟩
    refine ⟨⟨hLin, hEmb⟩, fun a ↦ ?_⟩; rw [hEmb]
    simpa [GasNetworkData.toMINLPData, projArgs_apply, projRhs_apply, embedGasState,
      pipePuCopyIdx, pipeFlowIdx, pipePvCopyIdx, gasAllVarEquiv] using (hPipes a).symm

theorem isFeasible_embedGasState_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) :
    IsFeasible G.toMINLPData (embedGasState G st) ↔ IsGasNetworkFeasible G st := by
  rw [isFeasible_toMINLPData_iff, extractGasState_embedGasState, and_iff_left rfl]

/-- Exact $\varepsilon$-relaxed MINLP feasibility equivalence for `G.toMINLPData`. -/
theorem isEpsFeasible_toMINLPData_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (ε : ℝ)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) :
    IsEpsFeasible G.toMINLPData ε x ↔
      IsGasNetworkEpsFeasible G ε (extractGasState G x) ∧
        x = embedGasState G (extractGasState G x) := by
  rw [isEpsFeasible_iff, isLinMixedIntFeasible_toMINLPData_iff]
  constructor
  · rintro ⟨⟨hLin, hEmb⟩, hRes⟩
    refine ⟨⟨hLin, fun a ↦ ?_⟩, hEmb⟩
    have ha := hRes a; conv at ha => rw [hEmb]
    simpa [GasNetworkData.toMINLPData, projArgs_apply, projRhs_apply, embedGasState,
      pipePuCopyIdx, pipeFlowIdx, pipePvCopyIdx, gasAllVarEquiv] using ha
  · rintro ⟨⟨hLin, hPipes⟩, hEmb⟩
    refine ⟨⟨hLin, hEmb⟩, fun a ↦ ?_⟩; rw [hEmb]
    simpa [GasNetworkData.toMINLPData, projArgs_apply, projRhs_apply, embedGasState,
      pipePuCopyIdx, pipeFlowIdx, pipePvCopyIdx, gasAllVarEquiv] using hPipes a

theorem isEpsFeasible_embedGasState_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (ε : ℝ)
    (st : GasNetworkState G) :
    IsEpsFeasible G.toMINLPData ε (embedGasState G st) ↔ IsGasNetworkEpsFeasible G ε st := by
  rw [isEpsFeasible_toMINLPData_iff, extractGasState_embedGasState, and_iff_left rfl]

/-- Global optimality equivalence between `G.toMINLPData` and `IsGasNetworkOptimal G`. -/
theorem isGlobalOptimal_toMINLPData_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) :
    IsGlobalOptimal G.toMINLPData x ↔
      IsGasNetworkOptimal G (extractGasState G x) ∧ x = embedGasState G (extractGasState G x) := by
  rw [isGlobalOptimal_iff, isFeasible_toMINLPData_iff, isGasNetworkOptimal_iff]
  constructor
  · rintro ⟨⟨hFeas, hEmb⟩, hOpt⟩
    refine ⟨⟨hFeas, fun st' hst' ↦ ?_⟩, hEmb⟩
    have hLe := hOpt (embedGasState G st') ((isFeasible_embedGasState_iff G st').mpr hst')
    rwa [dotProduct_c_toMINLPData, dotProduct_c_embedGasState] at hLe
  · rintro ⟨⟨hFeas, hOpt⟩, hEmb⟩
    refine ⟨⟨hFeas, hEmb⟩, fun y hy ↦ ?_⟩
    rw [dotProduct_c_toMINLPData, dotProduct_c_toMINLPData]
    exact hOpt (extractGasState G y) ((isFeasible_toMINLPData_iff G y).mp hy).1

theorem isGlobalOptimal_embedGasState_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (st : GasNetworkState G) :
    IsGlobalOptimal G.toMINLPData (embedGasState G st) ↔ IsGasNetworkOptimal G st := by
  rw [isGlobalOptimal_toMINLPData_iff, extractGasState_embedGasState, and_iff_left rfl]

/-- Relaxed-lower-optimality equivalence between `G.toMINLPData` and
`IsGasNetworkRelaxedLowerOptimal G ε`. -/
theorem isRelaxedLowerOptimal_toMINLPData_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (ε : ℝ) (x : Fin (gasNumContVars V A_pipe A_sp A_va A_cs A_cv) ⊕ Fin A_va → ℝ) :
    IsRelaxedLowerOptimal G.toMINLPData ε x ↔
      IsGasNetworkRelaxedLowerOptimal G ε (extractGasState G x) ∧
        x = embedGasState G (extractGasState G x) := by
  rw [isRelaxedLowerOptimal_iff, isEpsFeasible_toMINLPData_iff, isGasNetworkRelaxedLowerOptimal_iff]
  constructor
  · rintro ⟨⟨hEps, hEmb⟩, hOpt⟩
    refine ⟨⟨hEps, fun st' hst' ↦ ?_⟩, hEmb⟩
    have hLe := hOpt (embedGasState G st') ((isFeasible_embedGasState_iff G st').mpr hst')
    rwa [dotProduct_c_toMINLPData, dotProduct_c_embedGasState] at hLe
  · rintro ⟨⟨hEps, hOpt⟩, hEmb⟩
    refine ⟨⟨hEps, hEmb⟩, fun y hy ↦ ?_⟩
    rw [dotProduct_c_toMINLPData, dotProduct_c_toMINLPData]
    exact hOpt (extractGasState G y) ((isFeasible_toMINLPData_iff G y).mp hy).1

theorem isRelaxedLowerOptimal_embedGasState_iff (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv)
    (ε : ℝ) (st : GasNetworkState G) :
    IsRelaxedLowerOptimal G.toMINLPData ε (embedGasState G st) ↔
      IsGasNetworkRelaxedLowerOptimal G ε st := by
  rw [isRelaxedLowerOptimal_toMINLPData_iff, extractGasState_embedGasState, and_iff_left rfl]

/-- Outcome of running the Successive Linear Relaxation (SLR) algorithm on a stationary gas
transport network `G`. -/
inductive GasAlgOutcome (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) where
  | infeasible : GasAlgOutcome G
  | solution (st : GasNetworkState G) : GasAlgOutcome G

/-- Total execution of the Successive Linear Relaxation (SLR) algorithm on a well-formed stationary
gas transport network `G`. -/
noncomputable def gasNetworkAlgRun (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (lam ε : ℝ)
    (hWF : IsWellFormedGasNetwork G) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    ℕ × GasAlgOutcome G :=
  let res := algRun G.toMINLPData G.seminorms lam ε hWF.isWellFormedMINLP
    (hasDisjointNonlinearIndices_toMINLPData G) hlam hε
  (res.1, match res.2 with
    | .infeasible => .infeasible
    | .solution xStar => .solution (extractGasState G xStar))

/-- End-to-end convergence, worst-case iteration complexity, exact infeasibility certification, and
relaxed-lower-optimality theorem (`ε`-feasibility plus lower bound on the compressor-activity
objective of every exact feasible gas network state) for the SLR algorithm on any well-formed gas
transport network. -/
theorem gasNetworkAlgRun_spec (G : GasNetworkData V A_pipe A_sp A_va A_cs A_cv) (lam ε : ℝ)
    (hWF : IsWellFormedGasNetwork G) (hlam : lam ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hε : 0 < ε) :
    let res := gasNetworkAlgRun G lam ε hWF hlam hε
    res.1 ≤ worstCaseIterBound G.toMINLPData G.seminorms lam ε ∧
      (0 < A_pipe → res.1 + 1 ≤ worstCaseIterBound G.toMINLPData G.seminorms lam ε) ∧
      (res.2 = .infeasible → ¬ ∃ st : GasNetworkState G, IsGasNetworkFeasible G st) ∧
      (∀ stStar : GasNetworkState G,
        res.2 = .solution stStar → IsGasNetworkRelaxedLowerOptimal G ε stStar) := by
  have hSpec := algRun_spec G.toMINLPData G.seminorms lam ε hWF.isWellFormedMINLP
    (hasDisjointNonlinearIndices_toMINLPData G) hlam hε
  dsimp only [gasNetworkAlgRun]
  refine ⟨hSpec.1, hSpec.2.1, ?_, ?_⟩
  · rcases hOut : (algRun G.toMINLPData G.seminorms lam ε hWF.isWellFormedMINLP
      (hasDisjointNonlinearIndices_toMINLPData G) hlam hε).2 with _ | xStar
    · intro _ ⟨st, hst⟩
      exact hSpec.2.2.1 hOut ⟨embedGasState G st, (isFeasible_embedGasState_iff G st).mpr hst⟩
    · intro hImpossible; cases hImpossible
  · rcases hOut : (algRun G.toMINLPData G.seminorms lam ε hWF.isWellFormedMINLP
      (hasDisjointNonlinearIndices_toMINLPData G) hlam hε).2 with _ | xStar
    · intro _ hImpossible; cases hImpossible
    · intro stStar hEq
      cases GasAlgOutcome.solution.inj hEq
      exact ((isRelaxedLowerOptimal_toMINLPData_iff G ε xStar).mp (hSpec.2.2.2 xStar hOut)).1

end MINLPEncoding

/-! ### Concrete weakly connected cyclic mixed-integer gas network benchmark witness -/

section CyclicBenchmarkWitness

/-- Concrete weakly connected 6-node cyclic mixed-integer gas transport network inhabiting all five
arc component types (`A_pipe = 3`, `A_sp = 1`, `A_va = 1`, `A_cs = 1`, `A_cv = 1`) and all three
node classes:
- a directed 3-cycle of bidirectional real-gas pipes (`0 → 1`, `1 → 2`, `2 → 0`),
- a short pipe (`2 → 4`),
- a switchable binary valve (`0 → 3`) with maximum closed differential $\Delta \overline{p} = 2$,
- a compressor station (`1 → 3`) with maximum boost $\Delta \overline{p} = 1$,
- a control valve (`3 → 5`) with maximum drop $\Delta \overline{p} = 1$, and
- entry node `0`, inner nodes `1, 2, 3`, and exit nodes `4, 5`. -/
noncomputable def cyclicGasNetwork : GasNetworkData 6 3 1 1 1 1 where
  src
    | .inl 0 => 0 | .inl 1 => 1 | .inl 2 => 2
    | .inr (.inl _) => 2 | .inr (.inr (.inl _)) => 0
    | .inr (.inr (.inr (.inl _))) => 1 | .inr (.inr (.inr (.inr _))) => 3
  dst
    | .inl 0 => 1 | .inl 1 => 2 | .inl 2 => 0
    | .inr (.inl _) => 4 | .inr (.inr (.inl _)) => 3
    | .inr (.inr (.inr (.inl _))) => 3 | .inr (.inr (.inr (.inr _))) => 5
  supply
    | 0 => examplePhysicalPipe.crossArea / 4
    | 4 => -examplePhysicalPipe.crossArea / 8
    | 5 => -examplePhysicalPipe.crossArea / 8
    | _ => 0
  pLb := fun _ ↦ 4
  pUb := fun _ ↦ 6
  qLb
    | .inr (.inr (.inr (.inl _))) => 0
    | .inr (.inr (.inr (.inr _))) => 0
    | _ => -examplePhysicalPipe.crossArea / 4
  qUb := fun _ ↦ examplePhysicalPipe.crossArea / 4
  pipeParams := fun _ ↦ examplePhysicalPipe
  valveDpUb := fun _ ↦ 2
  csDpUb := fun _ ↦ 1
  cvDpUb := fun _ ↦ 1

/-- Node classification of `cyclicGasNetwork`: node `0` is an entry node, nodes `1, 2, 3` are inner
nodes, and nodes `4, 5` are exit nodes. -/
theorem cyclicGasNetwork_node_classes :
    IsEntryNode cyclicGasNetwork 0 ∧ IsInnerNode cyclicGasNetwork 1 ∧
      IsInnerNode cyclicGasNetwork 2 ∧ IsInnerNode cyclicGasNetwork 3 ∧
      IsExitNode cyclicGasNetwork 4 ∧ IsExitNode cyclicGasNetwork 5 := by
  have hA := isPhysicalPipe_examplePhysicalPipe.crossArea_pos
  refine ⟨?_, rfl, rfl, rfl, ?_, ?_⟩ <;> simp only [IsEntryNode, IsExitNode, cyclicGasNetwork] <;>
    linarith

/-- `cyclicGasNetwork` is weakly connected: every pair of nodes in `Fin 6` is joined by an
undirected walk of network arcs. -/
theorem isWeaklyConnectedGasNetwork_cyclicGasNetwork :
    IsWeaklyConnectedGasNetwork cyclicGasNetwork := by
  let R : Fin 6 → Fin 6 → Prop := fun x y ↦
    ∃ a, (cyclicGasNetwork.src a = x ∧ cyclicGasNetwork.dst a = y) ∨
      (cyclicGasNetwork.src a = y ∧ cyclicGasNetwork.dst a = x)
  have hRev : ∀ {x y : Fin 6}, Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hStep ih =>
      rcases hStep with ⟨a, ha⟩
      exact (Relation.ReflTransGen.single ⟨a, ha.symm⟩).trans ih
  have hFrom0 : ∀ w : Fin 6, Relation.ReflTransGen R 0 w := by
    intro w; fin_cases w
    · exact .refl
    · exact .single ⟨.pipe 0, Or.inl ⟨rfl, rfl⟩⟩
    · exact .single ⟨.pipe 2, Or.inr ⟨rfl, rfl⟩⟩
    · exact .single ⟨.va 0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail (.single ⟨.pipe 2, Or.inr ⟨rfl, rfl⟩⟩)
        ⟨.sp 0, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.tail (.single ⟨.va 0, Or.inl ⟨rfl, rfl⟩⟩)
        ⟨.cv 0, Or.inl ⟨rfl, rfl⟩⟩
  exact fun u v ↦ (hRev (hFrom0 u)).trans (hFrom0 v)

/-- `cyclicGasNetwork` satisfies all graph-theoretic, physical, and subsonic well-formedness
hypotheses. -/
theorem isWellFormedGasNetwork_cyclicGasNetwork : IsWellFormedGasNetwork cyclicGasNetwork := by
  refine ⟨isWeaklyConnectedGasNetwork_cyclicGasNetwork, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a; rcases a with a | a | a | a | a <;> fin_cases a <;> decide
  · intro _; norm_num [cyclicGasNetwork]
  · intro a
    have hA := isPhysicalPipe_examplePhysicalPipe.crossArea_pos
    rcases a with a | a | a | a | a <;> simp only [cyclicGasNetwork] <;> linarith
  · intro _; norm_num [cyclicGasNetwork]
  · intro _; exact ⟨by norm_num [cyclicGasNetwork, GasArc.cs], by norm_num [cyclicGasNetwork]⟩
  · intro _; exact ⟨by norm_num [cyclicGasNetwork, GasArc.cv], by norm_num [cyclicGasNetwork]⟩
  · intro _; exact isPhysicalPipe_examplePhysicalPipe
  · intro a
    have hApos := isPhysicalPipe_examplePhysicalPipe.crossArea_pos
    have hAne := hApos.ne'
    refine ⟨by norm_num [cyclicGasNetwork, GasNetworkData.pipeVarBounds], ?_,
      by norm_num [cyclicGasNetwork, GasNetworkData.pipeVarBounds], fun p_u hpu χ hχ ↦ ?_⟩
    · simp only [cyclicGasNetwork, GasNetworkData.pipeVarBounds, GasArc.pipe]; linarith
    · dsimp only [cyclicGasNetwork, GasNetworkData.pipeVarBounds, GasArc.pipe] at hpu hχ ⊢
      rw [PipeVarBounds.fluxLb_def, PipeVarBounds.fluxUb_def] at hχ
      have hLb : -examplePhysicalPipe.crossArea / 4 / examplePhysicalPipe.crossArea = -1 / 4 := by
        field_simp [hAne]
      have hUb : examplePhysicalPipe.crossArea / 4 / examplePhysicalPipe.crossArea = 1 / 4 := by
        field_simp [hAne]
      rw [hLb, hUb] at hχ
      exact hasSubsonicOutlet_examplePhysicalPipe_Icc hpu hχ

/-- Explicit exact analytic state on `cyclicGasNetwork`: positive flow on pipe `0 → 1`, zero
cross-flow on pipe `1 → 2`, negative reverse flow on pipe `2 → 0`, open short pipe `2 → 4`, closed
binary valve `0 → 3` (`z = 0`) decoupling unequal pressures `5` and `pStar + 1 / 2`, active
compressor station `1 → 3` (`dpCs = 1 / 2`), and active control valve `3 → 5` (`dpCv = 1 / 4`). -/
noncomputable def cyclicExactState : GasNetworkState cyclicGasNetwork :=
  let pStar := pipeOutletPressure examplePhysicalPipe 5 (1 / 8)
  let A := examplePhysicalPipe.crossArea
  { press := fun u ↦ match u with
      | 0 => 5 | 1 => pStar | 2 => pStar | 3 => pStar + 1 / 2 | 4 => pStar | 5 => pStar + 1 / 4
    flow := fun a ↦ match a with
      | .inl 0 => A / 8 | .inl 1 => 0 | .inl 2 => -A / 8
      | .inr (.inl _) => A / 8
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr (.inl _))) => A / 8
      | .inr (.inr (.inr (.inr _))) => A / 8
    dpCs := fun _ ↦ 1 / 2
    dpCv := fun _ ↦ 1 / 4
    valveOpen := fun _ ↦ 0 }

@[simp] theorem gasNetworkObj_cyclicExactState :
    gasNetworkObj cyclicGasNetwork cyclicExactState = 1 / 2 := by
  simp [gasNetworkObj_def, cyclicExactState]

/-- `cyclicExactState` is an exact feasible solution of `cyclicGasNetwork`. -/
theorem isGasNetworkFeasible_cyclicExactState :
    IsGasNetworkFeasible cyclicGasNetwork cyclicExactState := by
  have hP : IsPhysicalPipe examplePhysicalPipe := isPhysicalPipe_examplePhysicalPipe
  have hAne := hP.crossArea_pos.ne'
  obtain ⟨hpLo, hpHi⟩ := pipeOutletPressure_five_oneEighth_mem_Icc
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ Or.inl rfl⟩, ?_⟩
  · intro u
    rw [mass_balance_iff_nodalNetOutflow]
    simp only [nodalNetOutflow_def, Finset.sum_filter]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one]
    fin_cases u <;> simp [cyclicGasNetwork, cyclicExactState] <;> ring
  · intro a; fin_cases a; simp [cyclicGasNetwork, cyclicExactState, GasArc.sp]
  · intro a; fin_cases a
    simp only [cyclicGasNetwork, cyclicExactState, GasArc.va]
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro a; fin_cases a; simp only [cyclicGasNetwork, cyclicExactState, GasArc.cs]
  · intro a; fin_cases a; simp only [cyclicGasNetwork, cyclicExactState, GasArc.cv]; ring
  · intro u
    fin_cases u <;> simp only [cyclicGasNetwork, cyclicExactState, Set.mem_Icc] <;>
      constructor <;> linarith
  · intro a
    rcases a with a | a | a | a | a <;> fin_cases a <;>
      simp only [cyclicGasNetwork, cyclicExactState, Set.mem_Icc] <;>
      constructor <;> linarith [hP.crossArea_pos]
  · intro a; fin_cases a; norm_num [cyclicGasNetwork, cyclicExactState]
  · intro a; fin_cases a; norm_num [cyclicGasNetwork, cyclicExactState]
  · intro a
    fin_cases a
    · simp only [cyclicGasNetwork, cyclicExactState, GasArc.pipe]
      have hDiv : examplePhysicalPipe.crossArea / 8 / examplePhysicalPipe.crossArea = 1 / 8 := by
        field_simp [hAne]
      rw [hDiv]
    · simp only [cyclicGasNetwork, cyclicExactState, GasArc.pipe, zero_div, pipeOutletPressure_def]
      have hpSub : pipeOutletPressure examplePhysicalPipe 5 (1 / 8) ∈
          subsonicInterval examplePhysicalPipe 0 :=
        ⟨by simp; linarith, by rw [one_div_abs_agaAlpha_examplePhysicalPipe]; linarith⟩
      exact (pipePressure_zero_flux hP examplePhysicalPipe.length hpSub).symm
    · simp only [cyclicGasNetwork, cyclicExactState, GasArc.pipe, pipeOutletPressure_def]
      have hDiv : -examplePhysicalPipe.crossArea / 8 / examplePhysicalPipe.crossArea = -1 / 8 := by
        field_simp [hAne]
      rw [hDiv]
      have hOut := hasSubsonicOutlet_examplePhysicalPipe_Icc (p_u := 5) (χ := 1 / 8)
        ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      simpa only [neg_div] using (pipePressure_reverse hP hOut).symm

/-- End-to-end non-vacuity witness: running `gasNetworkAlgRun` on the weakly connected 6-node cyclic
mixed-integer gas network `cyclicGasNetwork` with $\lambda = 1 / 4$ and tolerance
$\varepsilon = 1 / 100$ terminates within the explicit worst-case iteration bound, never reports
`.infeasible`, and returns a relaxed-lower-optimal mixed-integer gas transport state `stStar` (with
total compressor activity `gasNetworkObj cyclicGasNetwork stStar ≤ 1 / 2`). -/
theorem cyclicGasNetwork_algRun_nonvacuous :
    let hWF := isWellFormedGasNetwork_cyclicGasNetwork
    let hlam : (1 / 4 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    let hε : (0 : ℝ) < 1 / 100 := by norm_num
    let res := gasNetworkAlgRun cyclicGasNetwork (1 / 4) (1 / 100) hWF hlam hε
    res.1 + 1 ≤ worstCaseIterBound cyclicGasNetwork.toMINLPData cyclicGasNetwork.seminorms
        (1 / 4) (1 / 100) ∧
      res.2 ≠ .infeasible ∧
      ∃ stStar : GasNetworkState cyclicGasNetwork,
        res.2 = .solution stStar ∧
          IsGasNetworkRelaxedLowerOptimal cyclicGasNetwork (1 / 100) stStar ∧
          gasNetworkObj cyclicGasNetwork stStar ≤ 1 / 2 := by
  intro hWF hlam hε res
  have hSpec := gasNetworkAlgRun_spec cyclicGasNetwork (1 / 4) (1 / 100) hWF hlam hε
  have hNotInf : res.2 ≠ .infeasible := fun hInf ↦
    hSpec.2.2.1 hInf ⟨cyclicExactState, isGasNetworkFeasible_cyclicExactState⟩
  refine ⟨hSpec.2.1 (by norm_num), hNotInf, ?_⟩
  rcases hOut : res.2 with _ | stStar
  · exact False.elim (hNotInf hOut)
  · have hRel := hSpec.2.2.2 stStar hOut
    have hObjLe : gasNetworkObj cyclicGasNetwork stStar ≤ 1 / 2 := by
      simpa only [gasNetworkObj_cyclicExactState] using
        hRel.2 cyclicExactState isGasNetworkFeasible_cyclicExactState
    exact ⟨stStar, rfl, hRel, hObjLe⟩

end CyclicBenchmarkWitness

end Papers.arxiv_2208_06444
