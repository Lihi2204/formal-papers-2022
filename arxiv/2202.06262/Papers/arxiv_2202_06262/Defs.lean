module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Neelima Gupta, "Locating
   Charging Stations: Connected, Capacitated and Prize- Collecting", arXiv:2202.06262,
   https://arxiv.org/abs/2202.06262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import CslibFrontier.GameTheory.Cooperative.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2202_06262.Steiner

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.MetricSpace.Pseudo.Constructions

/-!
# Problem Instances, Solutions, and Objectives for Charging Station Location

Core data structures, feasibility predicates (exact and bicriteria with real capacity/cardinality
violation factors), cost objectives, optimal values, and bridges to `CslibFrontier` carriers for
the connected, capacitated, and prize-collecting facility location, `k`-median, `k`-facility
location, and `k`-center problems studied in Dabas and Gupta (`arXiv:2202.06262`).

## Main definitions

- `Papers.arxiv_2202_06262.FLInstance`, `CFLInstance`, `CkFLInstance`, `CkMInstance`,
  `KCenterInstance`, `PFLInstance`, `CPFLInstance`, `CPkFLInstance`, `CPkMInstance`:
  problem instances on a finite pseudometric location space `(V, dist)`.
- `Papers.arxiv_2202_06262.FLSolution`, `ConFLSolution`, `PFLSolution`, `ConPFLSolution`:
  facility opening, client assignment, penalty-client, and Steiner-tree solution carriers.
- `Papers.arxiv_2202_06262.clientLoad`, `facilityCost`, `serviceCost`, `penaltyCost`,
  `serviceRadius`: load and objective components.
- `Papers.arxiv_2202_06262.optCostOf`: infimal feasible cost (`sInf`), paired with universal
  approximation comparisons avoiding division by zero or empty-set totalization.

## Main results

- `Papers.arxiv_2202_06262.le_mul_optCostOf`: converts universal `∀ opt, val ≤ r * cost opt`
  bounds into `val ≤ r * optCostOf` bounds whenever the instance is feasible.
- `Papers.arxiv_2202_06262.centerDist_le_serviceRadius` and
  `Papers.arxiv_2202_06262.cslibRadius_le_serviceRadius`: bridge connecting our assignment
  service radius to `Cslib.Algorithms.Lean.KCenter`.
- `Papers.arxiv_2202_06262.FLInstance.toCslibFacilityLocation` and
  `Papers.arxiv_2202_06262.FLSolution.cslibPlanCost_le_cost`: bridge to
  `Cslib.GameTheory.FacilityLocationInstance`.
-/

public section

namespace Papers.arxiv_2202_06262

open SimpleGraph

/-! ### Problem instances -/

section Instances

/-- Uncapacitated (or connected) Facility Location instance (`FL` / `ConFL`): finite sets of
facilities `F ⊆ V` and clients `C ⊆ V` in a location space `V`, with nonnegative opening costs
`openCost : V → ℝ`. -/
@[ext]
structure FLInstance (V : Type*) where
  /-- Available facility locations `ℱ ⊆ V`. -/
  facilities : Finset V
  /-- Client locations `𝒞 ⊆ V`. -/
  clients : Finset V
  /-- Facility opening cost `f_i`. -/
  openCost : V → ℝ
  /-- Facility opening costs are nonnegative on `ℱ`. -/
  openCost_nonneg : ∀ i ∈ facilities, 0 ≤ openCost i

/-- Capacitated Facility Location instance (`CFL` / `ConCFL`): extends `FLInstance` with
integer facility capacities `u_i`. -/
@[ext]
structure CFLInstance (V : Type*) extends FLInstance V where
  /-- Capacity `u_i` on the number of clients facility `i` can serve. -/
  capacity : V → ℕ

/-- Capacitated `k`-Facility Location instance (`CkFL` / `ConCkFL`): extends `CFLInstance` with
an upper bound `k` on the number of opened facilities. -/
@[ext]
structure CkFLInstance (V : Type*) extends CFLInstance V where
  /-- Cardinality bound `k` on opened facilities. -/
  cardBound : ℕ

/-- Capacitated `k`-Median instance (`CkM` / `ConCkM`): capacities `u_i`, cardinality bound `k`,
and zero facility opening costs. -/
@[ext]
structure CkMInstance (V : Type*) where
  /-- Available facility locations `ℱ ⊆ V`. -/
  facilities : Finset V
  /-- Client locations `𝒞 ⊆ V`. -/
  clients : Finset V
  /-- Capacity `u_i` on the number of clients facility `i` can serve. -/
  capacity : V → ℕ
  /-- Cardinality bound `k` on opened facilities. -/
  cardBound : ℕ

/-- Convert a `CkMInstance` into an `FLInstance` with zero opening costs. -/
@[expose] def CkMInstance.toFLInstance {V : Type*} (I : CkMInstance V) : FLInstance V where
  facilities := I.facilities
  clients := I.clients
  openCost := fun _ => 0
  openCost_nonneg := fun _ _ => le_rfl

/-- Convert a `CkMInstance` into a `CkFLInstance` with zero opening costs. -/
@[expose] def CkMInstance.toCkFLInstance {V : Type*} (I : CkMInstance V) : CkFLInstance V where
  toCFLInstance :=
    { toFLInstance := I.toFLInstance
      capacity := I.capacity }
  cardBound := I.cardBound

/-- Connected / Capacitated `k`-Center instance (`CkC` / `ConkC` / `ConCkC`). -/
@[ext]
structure KCenterInstance (V : Type*) where
  /-- Available facility locations `ℱ ⊆ V`. -/
  facilities : Finset V
  /-- Client locations `𝒞 ⊆ V`. -/
  clients : Finset V
  /-- Capacity `u_i` on the number of clients facility `i` can serve. -/
  capacity : V → ℕ
  /-- Cardinality bound `k` on opened facilities. -/
  cardBound : ℕ

/-- Prize-Collecting Facility Location instance (`PFL` / `ConPFL`): extends `FLInstance` with
nonnegative client penalty costs `p_j`. -/
@[ext]
structure PFLInstance (V : Type*) extends FLInstance V where
  /-- Penalty `p_j` incurred if client `j` is left unserved. -/
  penalty : V → ℝ
  /-- Penalties are nonnegative on `𝒞`. -/
  penalty_nonneg : ∀ j ∈ clients, 0 ≤ penalty j

/-- Capacitated Prize-Collecting Facility Location instance (`CPFL` / `ConCPFL`). -/
@[ext]
structure CPFLInstance (V : Type*) extends PFLInstance V where
  /-- Capacity `u_i` on the number of clients facility `i` can serve. -/
  capacity : V → ℕ

/-- Capacitated Prize-Collecting `k`-Facility Location instance (`CPkFL` / `ConCPkFL`). -/
@[ext]
structure CPkFLInstance (V : Type*) extends CPFLInstance V where
  /-- Cardinality bound `k` on opened facilities. -/
  cardBound : ℕ

/-- Capacitated Prize-Collecting `k`-Median instance (`CPkM` / `ConCPkM`): zero opening costs. -/
@[ext]
structure CPkMInstance (V : Type*) where
  /-- Available facility locations `ℱ ⊆ V`. -/
  facilities : Finset V
  /-- Client locations `𝒞 ⊆ V`. -/
  clients : Finset V
  /-- Capacity `u_i` on the number of clients facility `i` can serve. -/
  capacity : V → ℕ
  /-- Cardinality bound `k` on opened facilities. -/
  cardBound : ℕ
  /-- Penalty `p_j` incurred if client `j` is left unserved. -/
  penalty : V → ℝ
  /-- Penalties are nonnegative on `𝒞`. -/
  penalty_nonneg : ∀ j ∈ clients, 0 ≤ penalty j

/-- Convert a `CPkMInstance` into a `PFLInstance` with zero opening costs. -/
@[expose] def CPkMInstance.toPFLInstance {V : Type*} (I : CPkMInstance V) : PFLInstance V where
  facilities := I.facilities
  clients := I.clients
  openCost := fun _ => 0
  openCost_nonneg := fun _ _ => le_rfl
  penalty := I.penalty
  penalty_nonneg := I.penalty_nonneg

/-- Convert a `CPkMInstance` into a `CPkFLInstance` with zero opening costs. -/
@[expose] def CPkMInstance.toCPkFLInstance {V : Type*} (I : CPkMInstance V) : CPkFLInstance V where
  toCPFLInstance :=
    { toPFLInstance := I.toPFLInstance
      capacity := I.capacity }
  cardBound := I.cardBound

end Instances

/-! ### Solution carriers -/

section Solutions

/-- Non-connected solution to a facility location / `k`-median / `k`-center problem:
opened facilities `ℱ' ⊆ ℱ` and client assignment `φ : V → V`. -/
@[ext]
structure FLSolution (V : Type*) where
  /-- Set of opened facilities `ℱ'`. -/
  opened : Finset V
  /-- Client-to-facility assignment function `φ`. -/
  assign : V → V

/-- Connected solution: extends `FLSolution` with a Steiner tree `T` in `⊤ : SimpleGraph V`. -/
@[ext]
structure ConFLSolution (V : Type*) extends FLSolution V where
  /-- Steiner tree connecting the opened facilities. -/
  tree : (⊤ : SimpleGraph V).Subgraph

/-- Non-connected prize-collecting solution: opened facilities `ℱ'`, penalty-paying clients
`𝒞_p ⊆ 𝒞`, and assignment `φ` for the served clients `𝒞 \ 𝒞_p`. -/
@[ext]
structure PFLSolution (V : Type*) where
  /-- Set of opened facilities `ℱ'`. -/
  opened : Finset V
  /-- Set of clients `𝒞_p` paying penalty instead of being served. -/
  penaltyClients : Finset V
  /-- Assignment function `φ` for served clients `𝒞 \ 𝒞_p`. -/
  assign : V → V

/-- Connected prize-collecting solution: extends `PFLSolution` with a Steiner tree `T`. -/
@[ext]
structure ConPFLSolution (V : Type*) extends PFLSolution V where
  /-- Steiner tree connecting the opened facilities. -/
  tree : (⊤ : SimpleGraph V).Subgraph

end Solutions

/-! ### Load, cost, and radius primitives -/

section Costs

variable {V : Type*}

/-- Number of clients in `served` assigned to facility `i` by `assign`. -/
noncomputable def clientLoad (served : Finset V) (assign : V → V) (i : V) : ℕ := by
  classical
  exact (served.filter fun j => assign j = i).card

theorem clientLoad_eq [DecidableEq V] (served : Finset V) (assign : V → V) (i : V) :
    clientLoad served assign i = (served.filter fun j => assign j = i).card := by
  classical
  unfold clientLoad
  congr 1
  ext j
  simp

theorem clientLoad_mono_served {s₁ s₂ : Finset V} (hs : s₁ ⊆ s₂) (assign : V → V) (i : V) :
    clientLoad s₁ assign i ≤ clientLoad s₂ assign i := by
  classical
  unfold clientLoad
  exact Finset.card_le_card (Finset.filter_subset_filter _ hs)

/-- Total facility opening cost `∑_{i ∈ opened} f_i`. -/
def facilityCost (openCost : V → ℝ) (opened : Finset V) : ℝ :=
  ∑ i ∈ opened, openCost i

theorem facilityCost_eq (openCost : V → ℝ) (opened : Finset V) :
    facilityCost openCost opened = ∑ i ∈ opened, openCost i := by
  rfl

theorem facilityCost_nonneg {openCost : V → ℝ} {opened : Finset V}
    (h : ∀ i ∈ opened, 0 ≤ openCost i) : 0 ≤ facilityCost openCost opened :=
  Finset.sum_nonneg h

theorem facilityCost_mono {openCost : V → ℝ} {F₁ F₂ : Finset V}
    (hsub : F₁ ⊆ F₂) (hnonneg : ∀ i ∈ F₂, 0 ≤ openCost i) :
    facilityCost openCost F₁ ≤ facilityCost openCost F₂ :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun i hi _ => hnonneg i hi

/-- Total service cost `∑_{j ∈ served} c(φ(j), j)`. -/
def serviceCost [PseudoMetricSpace V] (served : Finset V) (assign : V → V) : ℝ :=
  ∑ j ∈ served, dist (assign j) j

theorem serviceCost_eq [PseudoMetricSpace V] (served : Finset V) (assign : V → V) :
    serviceCost served assign = ∑ j ∈ served, dist (assign j) j := by
  rfl

theorem serviceCost_nonneg [PseudoMetricSpace V] (served : Finset V) (assign : V → V) :
    0 ≤ serviceCost served assign :=
  Finset.sum_nonneg fun _ _ => dist_nonneg

theorem serviceCost_mono [PseudoMetricSpace V] {s₁ s₂ : Finset V} (hs : s₁ ⊆ s₂)
    (assign : V → V) : serviceCost s₁ assign ≤ serviceCost s₂ assign :=
  Finset.sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => dist_nonneg

/-- Total penalty cost `∑_{j ∈ penClients} p_j`. -/
def penaltyCost (penalty : V → ℝ) (penClients : Finset V) : ℝ :=
  ∑ j ∈ penClients, penalty j

theorem penaltyCost_eq (penalty : V → ℝ) (penClients : Finset V) :
    penaltyCost penalty penClients = ∑ j ∈ penClients, penalty j := by
  rfl

theorem penaltyCost_nonneg {penalty : V → ℝ} {penClients : Finset V}
    (h : ∀ j ∈ penClients, 0 ≤ penalty j) : 0 ≤ penaltyCost penalty penClients :=
  Finset.sum_nonneg h

theorem penaltyCost_union_le [DecidableEq V] {penalty : V → ℝ} {s₁ s₂ : Finset V}
    (h₁ : ∀ j ∈ s₁, 0 ≤ penalty j) :
    penaltyCost penalty (s₁ ∪ s₂) ≤ penaltyCost penalty s₁ + penaltyCost penalty s₂ := by
  unfold penaltyCost
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := penalty)
  have hinter : 0 ≤ ∑ j ∈ s₁ ∩ s₂, penalty j :=
    Finset.sum_nonneg fun j hj => h₁ j (Finset.mem_inter.1 hj).1
  linarith

/-- Maximum service distance `max_{j ∈ clients} c(φ(j), j)` (`0` if `clients = ∅`). -/
def serviceRadius [PseudoMetricSpace V] (clients : Finset V) (assign : V → V) : ℝ :=
  clients.fold max 0 fun j => dist (assign j) j

theorem serviceRadius_nonneg [PseudoMetricSpace V] (clients : Finset V) (assign : V → V) :
    0 ≤ serviceRadius clients assign := by
  classical
  unfold serviceRadius
  induction clients using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact le_max_of_le_right ih

theorem dist_le_serviceRadius [PseudoMetricSpace V] {clients : Finset V} {assign : V → V}
    {j : V} (hj : j ∈ clients) : dist (assign j) j ≤ serviceRadius clients assign := by
  classical
  unfold serviceRadius
  revert hj
  induction clients using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    intro hmem
    rw [Finset.fold_insert ha]
    rcases Finset.mem_insert.1 hmem with rfl | hs
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih hs)

theorem serviceRadius_le_iff [PseudoMetricSpace V] {clients : Finset V} {assign : V → V}
    {r : ℝ} (hr : 0 ≤ r) :
    serviceRadius clients assign ≤ r ↔ ∀ j ∈ clients, dist (assign j) j ≤ r := by
  classical
  constructor
  · intro h j hj
    exact (dist_le_serviceRadius hj).trans h
  · intro h
    unfold serviceRadius
    revert h
    induction clients using Finset.induction_on with
    | empty => intro _; simpa using hr
    | insert a s ha ih =>
      intro h
      rw [Finset.fold_insert ha]
      exact max_le (h a (Finset.mem_insert_self a s))
        (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Total cost of a non-connected facility location solution (`F + S`). -/
def FLSolution.cost [PseudoMetricSpace V] (I : FLInstance V) (S : FLSolution V) : ℝ :=
  facilityCost I.openCost S.opened + serviceCost I.clients S.assign

theorem FLSolution.cost_eq [PseudoMetricSpace V] (I : FLInstance V) (S : FLSolution V) :
    S.cost I = facilityCost I.openCost S.opened + serviceCost I.clients S.assign := by
  rfl

/-- Total cost of a connected facility location solution (`F + S + D`). -/
noncomputable def ConFLSolution.cost [PseudoMetricSpace V] [Fintype V]
    (I : FLInstance V) (S : ConFLSolution V) : ℝ :=
  S.toFLSolution.cost I + steinerSumCost S.tree

theorem ConFLSolution.cost_eq [PseudoMetricSpace V] [Fintype V]
    (I : FLInstance V) (S : ConFLSolution V) :
    S.cost I = S.toFLSolution.cost I + steinerSumCost S.tree := by
  rfl

/-- Total cost of a `k`-median solution (service cost only; opening cost is zero). -/
def FLSolution.medianCost [PseudoMetricSpace V] (I : CkMInstance V) (S : FLSolution V) : ℝ :=
  serviceCost I.clients S.assign

/-- Total cost of a connected `k`-median solution (`S + D`). -/
noncomputable def ConFLSolution.medianCost [PseudoMetricSpace V] [Fintype V]
    (I : CkMInstance V) (S : ConFLSolution V) : ℝ :=
  serviceCost I.clients S.assign + steinerSumCost S.tree

theorem FLSolution.medianCost_eq_cost [PseudoMetricSpace V] (I : CkMInstance V)
    (S : FLSolution V) : S.medianCost I = S.cost I.toFLInstance := by
  simp [FLSolution.medianCost, FLSolution.cost, facilityCost, CkMInstance.toFLInstance]

theorem ConFLSolution.medianCost_eq_cost [PseudoMetricSpace V] [Fintype V] (I : CkMInstance V)
    (S : ConFLSolution V) : S.medianCost I = S.cost I.toFLInstance := by
  simp [ConFLSolution.medianCost, ConFLSolution.cost, FLSolution.cost, facilityCost,
    CkMInstance.toFLInstance]

/-- Objective of a capacitated `k`-center solution: maximum client service distance. -/
def FLSolution.kCenterCost [PseudoMetricSpace V] (I : KCenterInstance V) (S : FLSolution V) : ℝ :=
  serviceRadius I.clients S.assign

theorem FLSolution.kCenterCost_eq [PseudoMetricSpace V] (I : KCenterInstance V)
    (S : FLSolution V) : S.kCenterCost I = serviceRadius I.clients S.assign := by
  rfl

/-- Bottleneck objective of a connected `k`-center solution: maximum client service distance plus
maximum Steiner-tree edge length `max_{j} c(φ(j), j) + max_{e ∈ E(T)} c(e)`. -/
noncomputable def ConFLSolution.kCenterBottleneckCost [PseudoMetricSpace V] [Fintype V]
    (I : KCenterInstance V) (S : ConFLSolution V) : ℝ :=
  serviceRadius I.clients S.assign + steinerMaxCost S.tree

theorem ConFLSolution.kCenterBottleneckCost_eq [PseudoMetricSpace V] [Fintype V]
    (I : KCenterInstance V) (S : ConFLSolution V) :
    S.kCenterBottleneckCost I = serviceRadius I.clients S.assign + steinerMaxCost S.tree := by
  rfl

/-- Pure min-max objective of a connected `k`-center solution:
`max (max_{j} c(φ(j), j)) (max_{e ∈ E(T)} c(e))`. -/
noncomputable def ConFLSolution.kCenterMaxCost [PseudoMetricSpace V] [Fintype V]
    (I : KCenterInstance V) (S : ConFLSolution V) : ℝ :=
  max (serviceRadius I.clients S.assign) (steinerMaxCost S.tree)

theorem ConFLSolution.kCenterMaxCost_eq [PseudoMetricSpace V] [Fintype V]
    (I : KCenterInstance V) (S : ConFLSolution V) :
    S.kCenterMaxCost I = max (serviceRadius I.clients S.assign) (steinerMaxCost S.tree) := by
  rfl

/-- Sum-of-edges tree objective for connected `k`-center:
`max_{j} c(φ(j), j) + ∑_{e ∈ E(T)} c(e)`. Included to document why a `k`-independent
`(2α + β)` guarantee does not hold under summed tree edge weights. -/
noncomputable def ConFLSolution.kCenterSumCost [PseudoMetricSpace V] [Fintype V]
    (I : KCenterInstance V) (S : ConFLSolution V) : ℝ :=
  serviceRadius I.clients S.assign + steinerSumCost S.tree

theorem ConFLSolution.kCenterSumCost_eq [PseudoMetricSpace V] [Fintype V]
    (I : KCenterInstance V) (S : ConFLSolution V) :
    S.kCenterSumCost I = serviceRadius I.clients S.assign + steinerSumCost S.tree := by
  rfl

/-- Set of clients served (not paying penalty): `clients \ penaltyClients`. -/
noncomputable def servedClients (clients penaltyClients : Finset V) : Finset V := by
  classical
  exact clients \ penaltyClients

@[simp]
theorem mem_servedClients_iff {clients penaltyClients : Finset V} {j : V} :
    j ∈ servedClients clients penaltyClients ↔ j ∈ clients ∧ j ∉ penaltyClients := by
  classical
  simp [servedClients]

theorem servedClients_subset (clients penaltyClients : Finset V) :
    servedClients clients penaltyClients ⊆ clients := by
  intro j hj
  exact (mem_servedClients_iff.1 hj).1

theorem servedClients_eq_sdiff [DecidableEq V] (clients penaltyClients : Finset V) :
    servedClients clients penaltyClients = clients \ penaltyClients := by
  ext j
  simp [mem_servedClients_iff]

/-- Total cost of a non-connected prize-collecting solution (`F + S + P`). -/
noncomputable def PFLSolution.cost [PseudoMetricSpace V] (I : PFLInstance V)
    (S : PFLSolution V) : ℝ :=
  facilityCost I.openCost S.opened +
    serviceCost (servedClients I.clients S.penaltyClients) S.assign +
    penaltyCost I.penalty S.penaltyClients

theorem PFLSolution.cost_eq [PseudoMetricSpace V] (I : PFLInstance V)
    (S : PFLSolution V) :
    S.cost I = facilityCost I.openCost S.opened +
      serviceCost (servedClients I.clients S.penaltyClients) S.assign +
      penaltyCost I.penalty S.penaltyClients := by
  rfl

/-- Total cost of a connected prize-collecting solution (`F + S + P + D`). -/
noncomputable def ConPFLSolution.cost [PseudoMetricSpace V] [Fintype V]
    (I : PFLInstance V) (S : ConPFLSolution V) : ℝ :=
  S.toPFLSolution.cost I + steinerSumCost S.tree

theorem ConPFLSolution.cost_eq [PseudoMetricSpace V] [Fintype V]
    (I : PFLInstance V) (S : ConPFLSolution V) :
    S.cost I = S.toPFLSolution.cost I + steinerSumCost S.tree := by
  rfl

/-- Total cost of a prize-collecting `k`-median solution (`S + P`). -/
noncomputable def PFLSolution.medianCost [PseudoMetricSpace V] (I : CPkMInstance V)
    (S : PFLSolution V) : ℝ :=
  serviceCost (servedClients I.clients S.penaltyClients) S.assign +
    penaltyCost I.penalty S.penaltyClients

/-- Total cost of a connected prize-collecting `k`-median solution (`S + P + D`). -/
noncomputable def ConPFLSolution.medianCost [PseudoMetricSpace V] [Fintype V]
    (I : CPkMInstance V) (S : ConPFLSolution V) : ℝ :=
  S.toPFLSolution.medianCost I + steinerSumCost S.tree

theorem PFLSolution.medianCost_eq_cost [PseudoMetricSpace V] (I : CPkMInstance V)
    (S : PFLSolution V) : S.medianCost I = S.cost I.toPFLInstance := by
  classical
  simp [PFLSolution.medianCost, PFLSolution.cost, facilityCost, CPkMInstance.toPFLInstance]

theorem ConPFLSolution.medianCost_eq_cost [PseudoMetricSpace V] [Fintype V] (I : CPkMInstance V)
    (S : ConPFLSolution V) : S.medianCost I = S.cost I.toPFLInstance := by
  simp [ConPFLSolution.medianCost, ConPFLSolution.cost, PFLSolution.medianCost_eq_cost]

end Costs

/-! ### Feasibility predicates (exact and bicriteria) -/

section Feasibility

variable {V : Type*}

/-- Basic facility location feasibility: opened facilities lie in `ℱ` and every client in `𝒞` is
assigned to an opened facility. -/
structure FLSolution.IsFLFeasible (I : FLInstance V) (S : FLSolution V) : Prop where
  /-- Opened facilities are chosen from `ℱ`. -/
  opened_subset : S.opened ⊆ I.facilities
  /-- Every client is assigned to an opened facility. -/
  assign_mem : ∀ j ∈ I.clients, S.assign j ∈ S.opened

/-- Connected Facility Location (`ConFL`) feasibility: `FL` feasibility plus a Steiner tree
connecting `S.opened`. -/
structure ConFLSolution.IsConFLFeasible (I : FLInstance V) (S : ConFLSolution V) : Prop where
  /-- Underlying facility location solution is feasible. -/
  toFL : S.toFLSolution.IsFLFeasible I
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Capacitated Facility Location (`CFL`) feasibility with capacity violation factor `γ_u`. -/
structure FLSolution.IsCFLFeasibleWith (I : CFLInstance V) (γ_u : ℝ) (S : FLSolution V) :
    Prop where
  /-- Underlying facility location solution is feasible. -/
  toFL : S.IsFLFeasible I.toFLInstance
  /-- Every opened facility serves at most `γ_u · u_i` clients. -/
  cap_le : ∀ i ∈ S.opened, (clientLoad I.clients S.assign i : ℝ) ≤ γ_u * (I.capacity i : ℝ)

/-- Exact Capacitated Facility Location (`CFL`) feasibility (`γ_u = 1`). -/
abbrev FLSolution.IsCFLFeasible (I : CFLInstance V) (S : FLSolution V) : Prop :=
  S.IsCFLFeasibleWith I 1

/-- Connected Capacitated Facility Location (`ConCFL`) feasibility with capacity violation `γ_u`. -/
structure ConFLSolution.IsConCFLFeasibleWith (I : CFLInstance V) (γ_u : ℝ)
    (S : ConFLSolution V) : Prop where
  /-- Underlying capacitated solution is feasible with capacity violation `γ_u`. -/
  toCFL : S.toFLSolution.IsCFLFeasibleWith I γ_u
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Exact Connected Capacitated Facility Location (`ConCFL`) feasibility. -/
abbrev ConFLSolution.IsConCFLFeasible (I : CFLInstance V) (S : ConFLSolution V) : Prop :=
  S.IsConCFLFeasibleWith I 1

/-- Capacitated `k`-Facility Location (`CkFL`) feasibility with capacity violation `γ_u` and
cardinality violation `γ_k`. -/
structure FLSolution.IsCkFLFeasibleWith (I : CkFLInstance V) (γ_u γ_k : ℝ) (S : FLSolution V) :
    Prop where
  /-- Underlying capacitated solution is feasible with violation `γ_u`. -/
  toCFL : S.IsCFLFeasibleWith I.toCFLInstance γ_u
  /-- Number of opened facilities is at most `γ_k · k`. -/
  card_le : (S.opened.card : ℝ) ≤ γ_k * (I.cardBound : ℝ)

/-- Exact Capacitated `k`-Facility Location (`CkFL`) feasibility. -/
abbrev FLSolution.IsCkFLFeasible (I : CkFLInstance V) (S : FLSolution V) : Prop :=
  S.IsCkFLFeasibleWith I 1 1

/-- Connected `k`-Facility Location (`ConkFL`) feasibility (exact cardinality `k`, no capacity). -/
structure ConFLSolution.IsConkFLFeasible (I : CkFLInstance V) (S : ConFLSolution V) : Prop where
  /-- Underlying connected facility location solution is feasible. -/
  toConFL : S.IsConFLFeasible I.toFLInstance
  /-- At most `k` facilities are opened. -/
  card_le : S.opened.card ≤ I.cardBound

/-- Connected Capacitated `k`-Facility Location (`ConCkFL`) feasibility with violations
`γ_u, γ_k`. -/
structure ConFLSolution.IsConCkFLFeasibleWith (I : CkFLInstance V) (γ_u γ_k : ℝ)
    (S : ConFLSolution V) : Prop where
  /-- Underlying `CkFL` solution is feasible with violations `γ_u, γ_k`. -/
  toCkFL : S.toFLSolution.IsCkFLFeasibleWith I γ_u γ_k
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Exact Connected Capacitated `k`-Facility Location (`ConCkFL`) feasibility. -/
abbrev ConFLSolution.IsConCkFLFeasible (I : CkFLInstance V) (S : ConFLSolution V) : Prop :=
  S.IsConCkFLFeasibleWith I 1 1

/-- Capacitated `k`-Median (`CkM`) feasibility with violations `γ_u, γ_k`. -/
abbrev FLSolution.IsCkMFeasibleWith (I : CkMInstance V) (γ_u γ_k : ℝ) (S : FLSolution V) : Prop :=
  S.IsCkFLFeasibleWith I.toCkFLInstance γ_u γ_k

/-- Exact Capacitated `k`-Median (`CkM`) feasibility. -/
abbrev FLSolution.IsCkMFeasible (I : CkMInstance V) (S : FLSolution V) : Prop :=
  S.IsCkMFeasibleWith I 1 1

/-- Connected `k`-Median (`ConkM`) feasibility (exact cardinality `k`, no capacity). -/
abbrev ConFLSolution.IsConkMFeasible (I : CkMInstance V) (S : ConFLSolution V) : Prop :=
  S.IsConkFLFeasible I.toCkFLInstance

/-- Connected Capacitated `k`-Median (`ConCkM`) feasibility with violations `γ_u, γ_k`. -/
abbrev ConFLSolution.IsConCkMFeasibleWith (I : CkMInstance V) (γ_u γ_k : ℝ)
    (S : ConFLSolution V) : Prop :=
  S.IsConCkFLFeasibleWith I.toCkFLInstance γ_u γ_k

/-- Exact Connected Capacitated `k`-Median (`ConCkM`) feasibility. -/
abbrev ConFLSolution.IsConCkMFeasible (I : CkMInstance V) (S : ConFLSolution V) : Prop :=
  S.IsConCkMFeasibleWith I 1 1

/-- Capacitated `k`-Center (`CkC`) feasibility with violations `γ_u, γ_k`. -/
structure FLSolution.IsCkCFeasibleWith (I : KCenterInstance V) (γ_u γ_k : ℝ) (S : FLSolution V) :
    Prop where
  /-- Opened facilities are chosen from `ℱ`. -/
  opened_subset : S.opened ⊆ I.facilities
  /-- Every client is assigned to an opened facility. -/
  assign_mem : ∀ j ∈ I.clients, S.assign j ∈ S.opened
  /-- Every opened facility serves at most `γ_u · u_i` clients. -/
  cap_le : ∀ i ∈ S.opened, (clientLoad I.clients S.assign i : ℝ) ≤ γ_u * (I.capacity i : ℝ)
  /-- Number of opened facilities is at most `γ_k · k`. -/
  card_le : (S.opened.card : ℝ) ≤ γ_k * (I.cardBound : ℝ)

/-- Exact Capacitated `k`-Center (`CkC`) feasibility. -/
abbrev FLSolution.IsCkCFeasible (I : KCenterInstance V) (S : FLSolution V) : Prop :=
  S.IsCkCFeasibleWith I 1 1

/-- Connected `k`-Center (`ConkC`) feasibility (cardinality `k` and Steiner tree, no capacity). -/
structure ConFLSolution.IsConkCFeasible (I : KCenterInstance V) (S : ConFLSolution V) : Prop where
  /-- Opened facilities are chosen from `ℱ`. -/
  opened_subset : S.opened ⊆ I.facilities
  /-- Every client is assigned to an opened facility. -/
  assign_mem : ∀ j ∈ I.clients, S.assign j ∈ S.opened
  /-- At most `k` facilities are opened. -/
  card_le : S.opened.card ≤ I.cardBound
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Connected Capacitated `k`-Center (`ConCkC`) feasibility with violations `γ_u, γ_k`. -/
structure ConFLSolution.IsConCkCFeasibleWith (I : KCenterInstance V) (γ_u γ_k : ℝ)
    (S : ConFLSolution V) : Prop where
  /-- Underlying `CkC` solution is feasible with violations `γ_u, γ_k`. -/
  toCkC : S.toFLSolution.IsCkCFeasibleWith I γ_u γ_k
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Exact Connected Capacitated `k`-Center (`ConCkC`) feasibility. -/
abbrev ConFLSolution.IsConCkCFeasible (I : KCenterInstance V) (S : ConFLSolution V) : Prop :=
  S.IsConCkCFeasibleWith I 1 1

/-- Prize-Collecting Facility Location (`PFL`) feasibility: `opened ⊆ ℱ`, `penaltyClients ⊆ 𝒞`,
and every non-penalty client in `𝒞 \ 𝒞_p` is assigned to an opened facility. -/
structure PFLSolution.IsPFLFeasible (I : PFLInstance V) (S : PFLSolution V) : Prop where
  /-- Opened facilities are chosen from `ℱ`. -/
  opened_subset : S.opened ⊆ I.facilities
  /-- Penalty-paying clients are a subset of `𝒞`. -/
  penalty_subset : S.penaltyClients ⊆ I.clients
  /-- Every non-penalty client is assigned to an opened facility. -/
  assign_mem : ∀ j ∈ I.clients, j ∉ S.penaltyClients → S.assign j ∈ S.opened

/-- Connected Prize-Collecting Facility Location (`ConPFL`) feasibility. -/
structure ConPFLSolution.IsConPFLFeasible (I : PFLInstance V) (S : ConPFLSolution V) : Prop where
  /-- Underlying `PFL` solution is feasible. -/
  toPFL : S.toPFLSolution.IsPFLFeasible I
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Capacitated Prize-Collecting Facility Location (`CPFL`) feasibility with violation `γ_u`. -/
structure PFLSolution.IsCPFLFeasibleWith (I : CPFLInstance V) (γ_u : ℝ) (S : PFLSolution V) :
    Prop where
  /-- Underlying `PFL` solution is feasible. -/
  toPFL : S.IsPFLFeasible I.toPFLInstance
  /-- Every opened facility serves at most `γ_u · u_i` non-penalty clients. -/
  cap_le : ∀ i ∈ S.opened,
    (clientLoad (servedClients I.clients S.penaltyClients) S.assign i : ℝ) ≤
      γ_u * (I.capacity i : ℝ)

/-- Exact Capacitated Prize-Collecting Facility Location (`CPFL`) feasibility. -/
abbrev PFLSolution.IsCPFLFeasible (I : CPFLInstance V) (S : PFLSolution V) : Prop :=
  S.IsCPFLFeasibleWith I 1

/-- Connected Capacitated Prize-Collecting Facility Location (`ConCPFL`) feasibility with
capacity violation `γ_u`. -/
structure ConPFLSolution.IsConCPFLFeasibleWith (I : CPFLInstance V) (γ_u : ℝ)
    (S : ConPFLSolution V) : Prop where
  /-- Underlying `CPFL` solution is feasible with capacity violation `γ_u`. -/
  toCPFL : S.toPFLSolution.IsCPFLFeasibleWith I γ_u
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Exact Connected Capacitated Prize-Collecting Facility Location (`ConCPFL`) feasibility. -/
abbrev ConPFLSolution.IsConCPFLFeasible (I : CPFLInstance V) (S : ConPFLSolution V) : Prop :=
  S.IsConCPFLFeasibleWith I 1

/-- Capacitated Prize-Collecting `k`-Facility Location (`CPkFL`) feasibility with violations
`γ_u, γ_k`. -/
structure PFLSolution.IsCPkFLFeasibleWith (I : CPkFLInstance V) (γ_u γ_k : ℝ)
    (S : PFLSolution V) : Prop where
  /-- Underlying `CPFL` solution is feasible with violation `γ_u`. -/
  toCPFL : S.IsCPFLFeasibleWith I.toCPFLInstance γ_u
  /-- Number of opened facilities is at most `γ_k · k`. -/
  card_le : (S.opened.card : ℝ) ≤ γ_k * (I.cardBound : ℝ)

/-- Exact Capacitated Prize-Collecting `k`-Facility Location (`CPkFL`) feasibility. -/
abbrev PFLSolution.IsCPkFLFeasible (I : CPkFLInstance V) (S : PFLSolution V) : Prop :=
  S.IsCPkFLFeasibleWith I 1 1

/-- Connected Capacitated Prize-Collecting `k`-Facility Location (`ConCPkFL`) feasibility with
violations `γ_u, γ_k`. -/
structure ConPFLSolution.IsConCPkFLFeasibleWith (I : CPkFLInstance V) (γ_u γ_k : ℝ)
    (S : ConPFLSolution V) : Prop where
  /-- Underlying `CPkFL` solution is feasible with violations `γ_u, γ_k`. -/
  toCPkFL : S.toPFLSolution.IsCPkFLFeasibleWith I γ_u γ_k
  /-- `S.tree` is a Steiner tree spanning `S.opened`. -/
  isSteinerTree : IsSteinerTree S.opened S.tree

/-- Exact Connected Capacitated Prize-Collecting `k`-Facility Location (`ConCPkFL`) feasibility. -/
abbrev ConPFLSolution.IsConCPkFLFeasible (I : CPkFLInstance V) (S : ConPFLSolution V) : Prop :=
  S.IsConCPkFLFeasibleWith I 1 1

/-- Capacitated Prize-Collecting `k`-Median (`CPkM`) feasibility with violations `γ_u, γ_k`. -/
abbrev PFLSolution.IsCPkMFeasibleWith (I : CPkMInstance V) (γ_u γ_k : ℝ)
    (S : PFLSolution V) : Prop :=
  S.IsCPkFLFeasibleWith I.toCPkFLInstance γ_u γ_k

/-- Exact Capacitated Prize-Collecting `k`-Median (`CPkM`) feasibility. -/
abbrev PFLSolution.IsCPkMFeasible (I : CPkMInstance V) (S : PFLSolution V) : Prop :=
  S.IsCPkMFeasibleWith I 1 1

/-- Connected Capacitated Prize-Collecting `k`-Median (`ConCPkM`) feasibility with violations
`γ_u, γ_k`. -/
abbrev ConPFLSolution.IsConCPkMFeasibleWith (I : CPkMInstance V) (γ_u γ_k : ℝ)
    (S : ConPFLSolution V) : Prop :=
  S.IsConCPkFLFeasibleWith I.toCPkFLInstance γ_u γ_k

/-- Exact Connected Capacitated Prize-Collecting `k`-Median (`ConCPkM`) feasibility. -/
abbrev ConPFLSolution.IsConCPkMFeasible (I : CPkMInstance V) (S : ConPFLSolution V) : Prop :=
  S.IsConCPkMFeasibleWith I 1 1

/-! ### Nonnegativity of solution costs -/

theorem FLSolution.cost_nonneg [PseudoMetricSpace V] {I : FLInstance V} {S : FLSolution V}
    (h : S.IsFLFeasible I) : 0 ≤ S.cost I :=
  add_nonneg (facilityCost_nonneg fun i hi => I.openCost_nonneg i (h.opened_subset hi))
    (serviceCost_nonneg _ _)

theorem ConFLSolution.cost_nonneg [PseudoMetricSpace V] [Fintype V] {I : FLInstance V}
    {S : ConFLSolution V} (h : S.IsConFLFeasible I) : 0 ≤ S.cost I :=
  add_nonneg (S.toFLSolution.cost_nonneg h.toFL) (steinerSumCost_nonneg S.tree)

theorem PFLSolution.cost_nonneg [PseudoMetricSpace V] {I : PFLInstance V} {S : PFLSolution V}
    (h : S.IsPFLFeasible I) : 0 ≤ S.cost I := by
  classical
  unfold PFLSolution.cost
  exact add_nonneg
    (add_nonneg (facilityCost_nonneg fun i hi => I.openCost_nonneg i (h.opened_subset hi))
      (serviceCost_nonneg _ _))
    (penaltyCost_nonneg fun j hj => I.penalty_nonneg j (h.penalty_subset hj))

theorem ConPFLSolution.cost_nonneg [PseudoMetricSpace V] [Fintype V] {I : PFLInstance V}
    {S : ConPFLSolution V} (h : S.IsConPFLFeasible I) : 0 ≤ S.cost I :=
  add_nonneg (S.toPFLSolution.cost_nonneg h.toPFL) (steinerSumCost_nonneg S.tree)

end Feasibility

/-! ### Infimal optimal cost helper -/

section OptCost

/-- Infimal cost among all feasible solutions (`0` if no feasible solution exists). -/
noncomputable def optCostOf {Sol : Type*} (Feasible : Sol → Prop) (cost : Sol → ℝ) : ℝ :=
  sInf { x : ℝ | ∃ S, Feasible S ∧ cost S = x }

/-- Every universal approximation bound `∀ opt, Feasible opt → val ≤ r * cost opt` implies
`val ≤ r * optCostOf Feasible cost` whenever at least one feasible solution exists. -/
theorem le_mul_optCostOf {Sol : Type*} {Feasible : Sol → Prop} {cost : Sol → ℝ}
    {val r : ℝ} (hr : 0 ≤ r)
    (hfeas : ∃ opt, Feasible opt) (hbound : ∀ opt, Feasible opt → val ≤ r * cost opt) :
    val ≤ r * optCostOf Feasible cost := by
  rcases hr.eq_or_lt with rfl | hrpos
  · obtain ⟨opt, hopt⟩ := hfeas
    have h0 : val ≤ 0 := by simpa using hbound opt hopt
    simpa using h0
  · have hne : { x : ℝ | ∃ S, Feasible S ∧ cost S = x }.Nonempty := by
      obtain ⟨opt, hopt⟩ := hfeas
      exact ⟨cost opt, opt, hopt, rfl⟩
    have hdiv : val / r ≤ optCostOf Feasible cost := by
      apply le_csInf hne
      rintro x ⟨opt, hopt, rfl⟩
      exact (div_le_iff₀ hrpos).2 (by simpa [mul_comm] using hbound opt hopt)
    have hmul := (div_le_iff₀ hrpos).1 hdiv
    simpa [mul_comm] using hmul

theorem optCostOf_le {Sol : Type*} {Feasible : Sol → Prop} {cost : Sol → ℝ}
    (hnonneg : ∀ S, Feasible S → 0 ≤ cost S) {S : Sol} (hS : Feasible S) :
    optCostOf Feasible cost ≤ cost S := by
  apply csInf_le
  · exact ⟨0, by rintro _ ⟨T, hT, rfl⟩; exact hnonneg T hT⟩
  · exact ⟨S, hS, rfl⟩

end OptCost

/-! ### Bridges to `CslibFrontier` carriers -/

section CslibBridges

variable {V : Type*} [PseudoMetricSpace V]

/-- Every feasible assignment's `serviceRadius` upper-bounds
`Cslib.Algorithms.Lean.KCenter.centerDist` for every client `j ∈ I.clients`. -/
theorem centerDist_le_serviceRadius {I : KCenterInstance V} {S : FLSolution V}
    (hassign : ∀ j ∈ I.clients, S.assign j ∈ S.opened) {j : V} (hj : j ∈ I.clients) :
    Cslib.Algorithms.Lean.KCenter.centerDist dist S.opened j ≤ (S.kCenterCost I : WithTop ℝ) := by
  rw [Cslib.Algorithms.Lean.KCenter.centerDist_le_coe_iff]
  refine ⟨S.assign j, hassign j hj, ?_⟩
  rw [_root_.dist_comm]
  exact dist_le_serviceRadius hj

/-- When all points of a finite nonempty space are clients (`I.clients = Finset.univ`),
`Cslib.Algorithms.Lean.KCenter.radius` is bounded above by the assignment radius
`S.kCenterCost I`. -/
theorem cslibRadius_le_serviceRadius [Fintype V] [Nonempty V] {I : KCenterInstance V}
    {S : FLSolution V} (hclients : I.clients = Finset.univ)
    (hassign : ∀ j ∈ I.clients, S.assign j ∈ S.opened) :
    Cslib.Algorithms.Lean.KCenter.radius dist S.opened ≤ (S.kCenterCost I : WithTop ℝ) := by
  rw [Cslib.Algorithms.Lean.KCenter.radius_le_iff]
  intro j
  exact centerDist_le_serviceRadius hassign (hclients ▸ Finset.mem_univ j)

/-- Convert an `FLInstance V` into a metric `Cslib.GameTheory.FacilityLocationInstance` on the
subtypes of clients and facilities. -/
def FLInstance.toCslibFacilityLocation (I : FLInstance V) :
    Cslib.GameTheory.FacilityLocationInstance { j // j ∈ I.clients } { i // i ∈ I.facilities } where
  openCost i := I.openCost i.1
  connCost i j := dist i.1 j.1
  openCost_nonneg i := I.openCost_nonneg i.1 i.2
  connCost_nonneg _ _ := dist_nonneg

theorem FLInstance.toCslibFacilityLocation_isMetric (I : FLInstance V) :
    I.toCslibFacilityLocation.IsMetric :=
  ⟨PseudoMetricSpace.induced (Sum.elim Subtype.val Subtype.val) inferInstance,
    fun _ _ => rfl⟩

end CslibBridges

end Papers.arxiv_2202_06262
