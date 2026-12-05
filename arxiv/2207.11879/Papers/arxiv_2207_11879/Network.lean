module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tasnim Ibn Faiz, Chrysafis Vogiatzis, Md.
   Noor-E-Alam, "A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for
   Post-Disaster Humanitarian Logistics Operations", arXiv:2207.11879,
   https://arxiv.org/abs/2207.11879. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card

import Mathlib.Tactic.Linarith

/-!
# Two-Echelon Vehicle Routing Problem (2EVRP) and Network Structure

Formalization of the graph-theoretic and parameter foundations of Section 2.1 (`Definition 1`,
2EVRP) and Section 3.1 (Notation) of Faiz, Vogiatzis, and Noor-E-Alam,
*A Robust Optimization Framework for Two-Echelon Vehicle and UAV Routing for Post-Disaster
Humanitarian Logistics Operations* (`arXiv:2207.11879v1`).

## Main declarations

- **Classical 2EVRP (`Section 2.1, Definition 1`)**:
  - `Papers.arxiv_2207_11879.Classical2EVRP`: two-echelon vehicle routing instance on a finite
    vertex set `V = Unit ⊕ S ⊕ C` with depot `0`, candidate satellites `S`, customers `C`,
    directed edge sets, edge traversal costs `τ`, and node usage costs `f`.
  - `Papers.arxiv_2207_11879.IsSimpleDirectedCircuit`: simple closed directed circuit visiting a
    given vertex subset and starting/ending at a designated base vertex.
  - `Papers.arxiv_2207_11879.Classical2EVRPSolution`,
    `Papers.arxiv_2207_11879.IsFeasibleClassical2EVRP`,
    `Papers.arxiv_2207_11879.classical2EVRPCost`: feasible 2EVRP solutions (selected satellites
    $\mathcal{S} \subseteq S$, first-echelon circuit from depot $0$ through $\mathcal{S}$,
    customer assignment $C \to \mathcal{S}$, and second-echelon circuits from each $s \in
    \mathcal{S}$ through its assigned customers) and total cost.
  - `Papers.arxiv_2207_11879.singleSatelliteVRPToClassical2EVRP`,
    `Papers.arxiv_2207_11879.singleSatelliteVRP_embedding_feasible_and_cost`: exact
    single-satellite reduction from the classical Vehicle Routing Problem (VRP) to 2EVRP
    (Section 2.1 remark).
- **R-2EVRP-UAV Network and Parameter Specification (`Section 3.1`)**:
  - `Papers.arxiv_2207_11879.NetworkNode`: canonical disjoint union `Unit ⊕ S ⊕ C` representing
    `V = {0} ∪ S ∪ C`.
  - `Papers.arxiv_2207_11879.Instance`: full two-echelon truck-and-UAV humanitarian logistics
    network with truck arcs $E^t$, per-satellite reachable communities $C_s$ covering $C$,
    per-satellite drone arcs $E^d_s$, constant traversal times $\tau^t_{ij}, \tau^d_{ij}$, fleet
    sizes $m^t, m^d$, drone range $W^d$, drone load capacity $L_{\max}$, delay/unreached/shortage
    penalties $F^T_c, F^R_c, F^D_c$, and geographical partition $\{C^a\}_{a \in A}$ with global
    and regional uncertainty budgets $\Gamma, \Gamma_a$.
  - `Papers.arxiv_2207_11879.DroneRoute`: pre-generated drone route $p \in V_s$ from satellite $s$
    with incidence indicator $b^p_c \in \{0, 1\}$, route duration $\Pi^d_{sp}$, community visit
    times $\overline{t}^{sp}_c$, and scenario delivery quantities $d^{\omega p}_{sc}$.
  - `Papers.arxiv_2207_11879.Instance.allDroneArcs`,
    `Papers.arxiv_2207_11879.Instance.isCoveringSatellites`,
    `Papers.arxiv_2207_11879.Instance.isRegionPartition`: structural graph and region-partition
    predicates and basic cardinality/covering lemmas.

## Source correspondence

Corresponds to `Paper.tex`:
- Section 2.1 (`\label{sec:literature}`, Definition 1 [2EVRP], lines 329--331):
  `Classical2EVRP`, `IsSimpleDirectedCircuit`, `Classical2EVRPSolution`,
  `IsFeasibleClassical2EVRP`, `classical2EVRPCost`, `singleSatelliteVRPToClassical2EVRP`.
- Section 3.1 (`\label{sec:formulation}`, Notation, lines 592--606) and Section 3.4 geographical
  partition (line 851): `NetworkNode`, `Instance`, `DroneRoute`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_11879

/-! ### Disjoint vertex partition `V = {0} ∪ S ∪ C` -/

/-- Canonical vertex set `V = {0} ∪ S ∪ C` consisting of the depot `0`, candidate satellite
locations `S`, and affected communities `C`. -/
abbrev NetworkNode (S C : Type*) := Unit ⊕ S ⊕ C

/-- The depot vertex `0 ∈ V`. -/
def depotNode {S C : Type*} : NetworkNode S C := Sum.inl ()

/-- Injection of a satellite station `s ∈ S` into `V = {0} ∪ S ∪ C`. -/
def satNode {S C : Type*} (s : S) : NetworkNode S C := Sum.inr (Sum.inl s)

/-- Injection of an affected community `c ∈ C` into `V = {0} ∪ S ∪ C`. -/
def commNode {S C : Type*} (c : C) : NetworkNode S C := Sum.inr (Sum.inr c)

lemma depotNode_def {S C : Type*} : (depotNode : NetworkNode S C) = Sum.inl () := rfl
lemma satNode_def {S C : Type*} (s : S) : (satNode s : NetworkNode S C) = Sum.inr (Sum.inl s) := rfl
lemma commNode_def {S C : Type*} (c : C) :
    (commNode c : NetworkNode S C) = Sum.inr (Sum.inr c) := rfl

@[simp]
lemma depotNode_ne_satNode {S C : Type*} (s : S) : (depotNode : NetworkNode S C) ≠ satNode s :=
  Sum.inl_ne_inr

@[simp]
lemma satNode_ne_depotNode {S C : Type*} (s : S) : (satNode s : NetworkNode S C) ≠ depotNode :=
  Sum.inr_ne_inl

@[simp]
lemma depotNode_ne_commNode {S C : Type*} (c : C) : (depotNode : NetworkNode S C) ≠ commNode c :=
  Sum.inl_ne_inr

@[simp]
lemma commNode_ne_depotNode {S C : Type*} (c : C) : (commNode c : NetworkNode S C) ≠ depotNode :=
  Sum.inr_ne_inl

@[simp]
lemma satNode_ne_commNode {S C : Type*} (s : S) (c : C) :
    (satNode s : NetworkNode S C) ≠ commNode c := by
  intro h
  cases h

@[simp]
lemma commNode_ne_satNode {S C : Type*} (c : C) (s : S) :
    (commNode c : NetworkNode S C) ≠ satNode s :=
  (satNode_ne_commNode s c).symm

lemma satNode_injective {S C : Type*} : Function.Injective (satNode (S := S) (C := C)) := by
  intro s₁ s₂ h
  cases h
  rfl

lemma commNode_injective {S C : Type*} : Function.Injective (commNode (S := S) (C := C)) := by
  intro c₁ c₂ h
  cases h
  rfl

@[simp]
lemma satNode_inj {S C : Type*} {s₁ s₂ : S} :
    (satNode s₁ : NetworkNode S C) = satNode s₂ ↔ s₁ = s₂ :=
  satNode_injective.eq_iff

@[simp]
lemma commNode_inj {S C : Type*} {c₁ c₂ : C} :
    (commNode c₁ : NetworkNode S C) = commNode c₂ ↔ c₁ = c₂ :=
  commNode_injective.eq_iff

/-! ### Section 2.1: Classical Two-Echelon Vehicle Routing Problem (Definition 1) -/

section Classical2EVRP

/-- A directed circuit in a finite vertex set `α` encoded as a nonempty list of vertices
`base :: v₁ :: ... :: v_k` traversing arcs `(base, v₁), (v₁, v₂), ..., (v_k, base)`. -/
def circuitArcs {α : Type*} : List α → List (α × α)
  | [] => []
  | [a] => [(a, a)]
  | a :: b :: rest => (a, b) :: circuitArcsAux a (b :: rest)
where
  /-- Auxiliary builder closing the path back to `start`. -/
  circuitArcsAux (start : α) : List α → List (α × α)
    | [] => []
    | [x] => [(x, start)]
    | x :: y :: rest => (x, y) :: circuitArcsAux start (y :: rest)

lemma circuitArcs_nil {α : Type*} : circuitArcs ([] : List α) = [] := rfl

lemma circuitArcs_singleton {α : Type*} (a : α) : circuitArcs [a] = [(a, a)] := rfl

/-- Total edge cost of a circuit `cyc` under arc cost function `τ`. -/
def circuitCost {α : Type*} (τ : α → α → ℝ) (cyc : List α) : ℝ :=
  ((circuitArcs cyc).map fun e ↦ τ e.1 e.2).sum

lemma circuitCost_def {α : Type*} (τ : α → α → ℝ) (cyc : List α) :
    circuitCost τ cyc = ((circuitArcs cyc).map fun e ↦ τ e.1 e.2).sum := rfl

@[simp, grind =]
lemma circuitCost_nil {α : Type*} (τ : α → α → ℝ) : circuitCost τ [] = 0 := rfl

/-- Predicate that a vertex list `cyc` is a simple directed circuit based at `base` visiting
every vertex in `targets` (and no other vertices) using only arcs in `edgeSet`.
When `targets` is empty, the trivial empty circuit `[]` is required. -/
def IsSimpleDirectedCircuit {α : Type*} (edgeSet : Set (α × α)) (base : α)
    (targets : Finset α) (cyc : List α) : Prop :=
  (targets = ∅ → cyc = []) ∧
  (targets ≠ ∅ →
    cyc.Nodup ∧
    cyc.head? = some base ∧
    (∀ e ∈ circuitArcs cyc, e ∈ edgeSet) ∧
    (∀ v, v ∈ cyc ↔ v = base ∨ v ∈ targets))

lemma isSimpleDirectedCircuit_def {α : Type*} (edgeSet : Set (α × α)) (base : α)
    (targets : Finset α) (cyc : List α) :
    IsSimpleDirectedCircuit edgeSet base targets cyc =
      ((targets = ∅ → cyc = []) ∧
      (targets ≠ ∅ →
        cyc.Nodup ∧
        cyc.head? = some base ∧
        (∀ e ∈ circuitArcs cyc, e ∈ edgeSet) ∧
        (∀ v, v ∈ cyc ↔ v = base ∨ v ∈ targets))) := rfl

/-- Classical Two-Echelon Vehicle Routing Problem (2EVRP) instance (Section 2.1, Definition 1):
a graph `G(V, E)` with `V = {0} ∪ S ∪ C`, edge costs `τ`, and node usage costs `f`. -/
@[ext]
structure Classical2EVRP (S C : Type*) [Fintype S] [Fintype C] where
  /-- Directed edge set `E ⊆ V × V`. -/
  edgeSet : Set (NetworkNode S C × NetworkNode S C)
  /-- Real traversal cost `τ_{ij}` for every edge `(i, j)`. -/
  edgeCost : NetworkNode S C → NetworkNode S C → ℝ
  /-- Real facility/node usage cost `f_i` for every node `i ∈ V`. -/
  nodeCost : NetworkNode S C → ℝ

/-- Candidate solution to a classical 2EVRP instance (Section 2.1, Definition 1):
(a) open satellite set `openSats ⊆ S`, (b) first-echelon circuit from `0` through `openSats`,
(c) customer assignment `assign : C → S`, and (d) second-echelon circuits from each `s ∈ S`. -/
@[ext]
structure Classical2EVRPSolution (S C : Type*) where
  /-- Set of opened satellite facilities `𝒮 ⊆ S`. -/
  openSats : Finset S
  /-- First-echelon circuit from depot `0` visiting all `s ∈ openSats`. -/
  firstEchelonCircuit : List (NetworkNode S C)
  /-- Assignment of every customer `c ∈ C` to a satellite `s ∈ S`. -/
  assign : C → S
  /-- Second-echelon circuit originating at each satellite `s ∈ S`. -/
  secondEchelonCircuit : S → List (NetworkNode S C)

/-- Customers assigned to satellite `s` by a 2EVRP solution. -/
def Classical2EVRPSolution.assignedCustomers {S C : Type*} [Fintype C] [DecidableEq S]
    (sol : Classical2EVRPSolution S C) (s : S) : Finset C :=
  Finset.univ.filter fun c ↦ sol.assign c = s

lemma Classical2EVRPSolution.mem_assignedCustomers_iff {S C : Type*} [Fintype C] [DecidableEq S]
    {sol : Classical2EVRPSolution S C} {s : S} {c : C} :
    c ∈ sol.assignedCustomers s ↔ sol.assign c = s := by
  simp [assignedCustomers]

/-- Feasibility of a classical 2EVRP solution (Section 2.1, Definition 1):
(a) `openSats ⊆ S`, (b) `firstEchelonCircuit` visits `openSats` from depot `0`,
(c) every customer is assigned to an open satellite in `openSats`, and
(d) for each `s ∈ openSats`, `secondEchelonCircuit s` visits the customers assigned to `s`
(and is empty for closed satellites). -/
def IsFeasibleClassical2EVRP {S C : Type*} [Fintype S] [Fintype C] [DecidableEq S] [DecidableEq C]
    (P : Classical2EVRP S C) (sol : Classical2EVRPSolution S C) : Prop :=
  IsSimpleDirectedCircuit P.edgeSet depotNode (sol.openSats.image satNode)
      sol.firstEchelonCircuit ∧
    (∀ c : C, sol.assign c ∈ sol.openSats) ∧
    (∀ s : S,
      if s ∈ sol.openSats then
        IsSimpleDirectedCircuit P.edgeSet (satNode s)
          ((sol.assignedCustomers s).image commNode) (sol.secondEchelonCircuit s)
      else
        sol.secondEchelonCircuit s = [])

lemma isFeasibleClassical2EVRP_def {S C : Type*} [Fintype S] [Fintype C]
    [DecidableEq S] [DecidableEq C]
    (P : Classical2EVRP S C) (sol : Classical2EVRPSolution S C) :
    IsFeasibleClassical2EVRP P sol =
      (IsSimpleDirectedCircuit P.edgeSet depotNode (sol.openSats.image satNode)
          sol.firstEchelonCircuit ∧
        (∀ c : C, sol.assign c ∈ sol.openSats) ∧
        (∀ s : S,
          if s ∈ sol.openSats then
            IsSimpleDirectedCircuit P.edgeSet (satNode s)
              ((sol.assignedCustomers s).image commNode) (sol.secondEchelonCircuit s)
          else
            sol.secondEchelonCircuit s = [])) := rfl

/-- Total cost of a classical 2EVRP solution: facility usage costs for opened satellites plus
first-echelon and second-echelon circuit traversal costs. -/
def classical2EVRPCost {S C : Type*} [Fintype S] [Fintype C]
    (P : Classical2EVRP S C) (sol : Classical2EVRPSolution S C) : ℝ :=
  (∑ s ∈ sol.openSats, P.nodeCost (satNode s)) +
    circuitCost P.edgeCost sol.firstEchelonCircuit +
    ∑ s ∈ sol.openSats, circuitCost P.edgeCost (sol.secondEchelonCircuit s)

lemma classical2EVRPCost_def {S C : Type*} [Fintype S] [Fintype C]
    (P : Classical2EVRP S C) (sol : Classical2EVRPSolution S C) :
    classical2EVRPCost P sol =
      (∑ s ∈ sol.openSats, P.nodeCost (satNode s)) +
        circuitCost P.edgeCost sol.firstEchelonCircuit +
        ∑ s ∈ sol.openSats, circuitCost P.edgeCost (sol.secondEchelonCircuit s) := rfl

/-- Single-satellite reduction from a single-depot Vehicle Routing Problem (TSP/VRP circuit
instance on customers `C` based at a single depot `Unit`) to a classical 2EVRP instance with
`S = Unit` (Section 2.1 remark establishing NP-hardness via reduction from VRP). -/
def singleSatelliteVRPToClassical2EVRP {C : Type*} [Fintype C]
    (vrpEdges : Set (Option C × Option C)) (vrpCost : Option C → Option C → ℝ) :
    Classical2EVRP Unit C where
  edgeSet :=
    {(depotNode, satNode ()), (satNode (), depotNode)} ∪
      {e | (e.1 = satNode () ∧ ∃ c, e.2 = commNode c ∧ (none, some c) ∈ vrpEdges) ∨
        (∃ c, e.1 = commNode c ∧ e.2 = satNode () ∧ (some c, none) ∈ vrpEdges) ∨
        (∃ c₁ c₂, e.1 = commNode c₁ ∧ e.2 = commNode c₂ ∧ (some c₁, some c₂) ∈ vrpEdges)}
  edgeCost u v :=
    match u, v with
    | Sum.inl (), Sum.inr (Sum.inl ()) => 0
    | Sum.inr (Sum.inl ()), Sum.inl () => 0
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr c) => vrpCost none (some c)
    | Sum.inr (Sum.inr c), Sum.inr (Sum.inl ()) => vrpCost (some c) none
    | Sum.inr (Sum.inr c₁), Sum.inr (Sum.inr c₂) => vrpCost (some c₁) (some c₂)
    | _, _ => 0
  nodeCost _ := 0

/-- Embed an `Option C` vertex (`none` = depot, `some c` = customer `c`) into the second-echelon
nodes of a single-satellite 2EVRP (`satNode ()` and `commNode c`). -/
def embedOptionToSingleSat {C : Type*} : Option C → NetworkNode Unit C
  | none => satNode ()
  | some c => commNode c

lemma embedOptionToSingleSat_injective {C : Type*} :
    Function.Injective (embedOptionToSingleSat (C := C)) := by
  intro x y h
  cases x <;> cases y <;> simp only [embedOptionToSingleSat, satNode, commNode,
    Sum.inr.injEq, reduceCtorEq] at h
  · rfl
  · exact congrArg some h

private lemma circuitArcsAux_map {α β : Type*} (f : α → β) (s : α) :
    ∀ l : List α,
      circuitArcs.circuitArcsAux (f s) (l.map f) =
        (circuitArcs.circuitArcsAux s l).map fun e ↦ (f e.1, f e.2)
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      change (f x, f y) :: circuitArcs.circuitArcsAux (f s) ((y :: rest).map f) =
        (f x, f y) :: (circuitArcs.circuitArcsAux s (y :: rest)).map fun e ↦ (f e.1, f e.2)
      rw [circuitArcsAux_map f s (y :: rest)]

/-- Mapping a function over a circuit commutes with `circuitArcs`. -/
theorem circuitArcs_map {α β : Type*} (f : α → β) :
    ∀ l : List α, circuitArcs (l.map f) = (circuitArcs l).map fun e ↦ (f e.1, f e.2)
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest => by
      change (f a, f b) :: circuitArcs.circuitArcsAux (f a) ((b :: rest).map f) =
        (f a, f b) :: (circuitArcs.circuitArcsAux a (b :: rest)).map fun e ↦ (f e.1, f e.2)
      rw [circuitArcsAux_map f a (b :: rest)]

private lemma circuitArcsAux_ne_of_nodup {α : Type*} (s : α) :
    ∀ l : List α, (s :: l).Nodup → ∀ p ∈ circuitArcs.circuitArcsAux s l, p.1 ≠ p.2
  | [], _, _, hp => by simp [circuitArcs.circuitArcsAux] at hp
  | [x], hnd, p, hp => by
      simp only [circuitArcs.circuitArcsAux, List.mem_singleton] at hp
      subst hp
      have hne : s ≠ x := by simpa using hnd
      exact hne.symm
  | x :: y :: ys, hnd, p, hp => by
      simp only [circuitArcs.circuitArcsAux, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · have hnd' : (x :: y :: ys).Nodup := (List.nodup_cons.mp hnd).2
        exact fun hxy : x = y ↦ (List.nodup_cons.mp hnd').1 (by simp [hxy])
      · have hndSub : (s :: y :: ys).Nodup := by
          rw [List.nodup_cons] at hnd ⊢
          exact ⟨fun hs ↦ hnd.1 (List.mem_cons_of_mem x hs), (List.nodup_cons.mp hnd.2).2⟩
        exact circuitArcsAux_ne_of_nodup s (y :: ys) hndSub p hp'

private lemma circuitArcs_ne_of_nodup_of_length_ge_two {α : Type*} {l : List α}
    (hnd : l.Nodup) (hlen : 2 ≤ l.length) {p : α × α} (hp : p ∈ circuitArcs l) :
    p.1 ≠ p.2 := by
  match l with
  | [] => simp at hlen
  | [_] => simp at hlen
  | a :: b :: rest =>
      simp only [circuitArcs, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact fun hab : a = b ↦ (List.nodup_cons.mp hnd).1 (by simp [hab])
      · exact circuitArcsAux_ne_of_nodup a (b :: rest) hnd p hp'

/-- Embedding a feasible single-depot VRP tour on a nonempty customer set `C` into the
single-satellite 2EVRP yields a feasible 2EVRP solution with identical total cost. -/
theorem singleSatelliteVRP_embedding_feasible_and_cost {C : Type*} [Fintype C] [DecidableEq C]
    [Nonempty C]
    (vrpEdges : Set (Option C × Option C)) (vrpCost : Option C → Option C → ℝ)
    (tour : List (Option C))
    (hTour : IsSimpleDirectedCircuit vrpEdges none (Finset.univ.image some) tour) :
    let P := singleSatelliteVRPToClassical2EVRP vrpEdges vrpCost
    let sol : Classical2EVRPSolution Unit C :=
      { openSats := {()}
        firstEchelonCircuit := [depotNode, satNode ()]
        assign := fun _ ↦ ()
        secondEchelonCircuit := fun _ ↦ tour.map embedOptionToSingleSat }
    IsFeasibleClassical2EVRP P sol ∧ classical2EVRPCost P sol = circuitCost vrpCost tour := by
  intro P sol
  obtain ⟨c₀⟩ := ‹Nonempty C›
  have hCne : (Finset.univ.image (some : C → Option C)) ≠ ∅ :=
    Finset.Nonempty.ne_empty ⟨some c₀, Finset.mem_image_of_mem _ (Finset.mem_univ c₀)⟩
  obtain ⟨hNodup, hHead, hEdges, hMem⟩ := hTour.2 hCne
  have hTourLen : 2 ≤ tour.length := by
    have hNone : none ∈ tour := (hMem none).mpr (Or.inl rfl)
    have hSome : some c₀ ∈ tour := (hMem (some c₀)).mpr
      (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ c₀)))
    match tour with
    | [] => simp at hNone
    | [x] =>
      simp only [List.mem_singleton] at hNone hSome
      have : (none : Option C) = some c₀ := hNone.trans hSome.symm
      cases this
    | _ :: _ :: _ => simp
  have hNoSelf : ∀ p ∈ circuitArcs tour, p.1 ≠ p.2 := fun p hp ↦
    circuitArcs_ne_of_nodup_of_length_ge_two hNodup hTourLen hp
  have hFirst : IsSimpleDirectedCircuit P.edgeSet depotNode (sol.openSats.image satNode)
      sol.firstEchelonCircuit := by
    have hNe : (sol.openSats.image (satNode (C := C))) ≠ ∅ := by simp [sol]
    refine ⟨fun h ↦ absurd h hNe, fun _ ↦ ⟨?_, rfl, ?_, ?_⟩⟩
    · simp [sol, depotNode, satNode]
    · intro e he
      simp only [sol, circuitArcs, circuitArcs.circuitArcsAux, List.mem_cons,
        List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr rfl)
    · intro v
      simp only [sol, Finset.image_singleton, Finset.mem_singleton, List.mem_cons,
        List.not_mem_nil, or_false]
  have hSecond : IsSimpleDirectedCircuit P.edgeSet (satNode ())
      ((sol.assignedCustomers ()).image commNode) (sol.secondEchelonCircuit ()) := by
    have hAssigned : sol.assignedCustomers () = Finset.univ := by
      ext c; simp [Classical2EVRPSolution.assignedCustomers, sol]
    have hImgNe : ((sol.assignedCustomers ()).image (commNode (S := Unit))) ≠ ∅ := by
      rw [hAssigned]
      exact Finset.Nonempty.ne_empty ⟨commNode c₀, Finset.mem_image_of_mem _ (Finset.mem_univ c₀)⟩
    refine ⟨fun h ↦ absurd h hImgNe, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩⟩
    · exact hNodup.map embedOptionToSingleSat_injective
    · cases tour with
      | nil => simp at hHead
      | cons a rest =>
        simp only [List.head?_cons, Option.some.injEq] at hHead
        subst hHead
        simp [sol, embedOptionToSingleSat]
    · intro e he
      rw [show sol.secondEchelonCircuit () = tour.map embedOptionToSingleSat from rfl,
        circuitArcs_map] at he
      rcases List.mem_map.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      have huvE := hEdges (u, v) huv
      cases u with
      | none =>
        cases v with
        | none => exact absurd rfl (hNoSelf (none, none) huv)
        | some c => exact Or.inr (Or.inl ⟨rfl, c, rfl, huvE⟩)
      | some c₁ =>
        cases v with
        | none => exact Or.inr (Or.inr (Or.inl ⟨c₁, rfl, rfl, huvE⟩))
        | some c₂ => exact Or.inr (Or.inr (Or.inr ⟨c₁, c₂, rfl, rfl, huvE⟩))
    · intro v
      rw [hAssigned]
      simp only [sol, List.mem_map, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩
        cases x with
        | none => exact Or.inl rfl
        | some c => exact Or.inr ⟨c, rfl⟩
      · rintro (rfl | ⟨c, rfl⟩)
        · exact ⟨none, (hMem none).mpr (Or.inl rfl), rfl⟩
        · exact ⟨some c, (hMem (some c)).mpr
            (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ c))), rfl⟩
  have hFeas : IsFeasibleClassical2EVRP P sol := by
    refine ⟨hFirst, fun _ ↦ Finset.mem_singleton_self (), fun s ↦ ?_⟩
    cases s
    simp only [sol, Finset.mem_singleton, ↓reduceIte]
    exact hSecond
  refine ⟨hFeas, ?_⟩
  have hFirstCost : circuitCost P.edgeCost sol.firstEchelonCircuit = 0 := by
    simp [circuitCost, sol, circuitArcs, circuitArcs.circuitArcsAux, P,
      singleSatelliteVRPToClassical2EVRP, depotNode, satNode]
  have hSecondCost :
      circuitCost P.edgeCost (sol.secondEchelonCircuit ()) = circuitCost vrpCost tour := by
    rw [circuitCost_def, circuitCost_def]
    rw [show sol.secondEchelonCircuit () = tour.map embedOptionToSingleSat from rfl,
      circuitArcs_map, List.map_map]
    congr 1
    refine List.map_congr_left fun e he ↦ ?_
    rcases e with ⟨u, v⟩
    cases u with
    | none =>
      cases v with
      | none => exact absurd rfl (hNoSelf (none, none) he)
      | some c =>
        simp [P, singleSatelliteVRPToClassical2EVRP, embedOptionToSingleSat, satNode, commNode]
    | some c₁ =>
      cases v with
      | none =>
        simp [P, singleSatelliteVRPToClassical2EVRP, embedOptionToSingleSat, satNode, commNode]
      | some c₂ =>
        simp [P, singleSatelliteVRPToClassical2EVRP, embedOptionToSingleSat, commNode]
  rw [classical2EVRPCost_def, show sol.openSats = {()} from rfl, Finset.sum_singleton,
    Finset.sum_singleton, hFirstCost, hSecondCost]
  simp [P, singleSatelliteVRPToClassical2EVRP]

end Classical2EVRP

/-! ### Section 3.1: R-2EVRP-UAV Network, Parameters, and Route Representation -/

section R2EVRPUAVInstance

/-- A pre-generated delivery drone route `p ∈ V_s` originating from satellite `s ∈ S`
(Section 3.1, Notation). For each community `c ∈ C` and scenario `ω ∈ Ω`, records:
- `visits c`: binary incidence indicator `b_c^p ∈ {0, 1}` (encoded as `Bool` and lifted via `b`),
- `duration`: total route duration `Π_{sp}^d ≥ 0`,
- `visitTime c`: drone arrival time `\overline{t}_c^{sp}` at community `c`,
- `delivery ω c`: quantity `d_{sc}^{ωp}` delivered to community `c` under scenario `ω`.

Note: In Section 3.1 (line 602) and Eq. (1j), the paper writes
`\overline{t}_c^{s\ell}` while stating it is a known attribute of the generated route `p ∈ V_s`;
indexing by `p` (and permitting drone-specific routes via `V_s` or `routeSet s ℓ`) captures both
notations faithfully. -/
@[ext]
structure DroneRoute (C Ω : Type*) where
  /-- Whether community `c ∈ C` is visited by route `p` (`b_c^p = 1` iff `visits c = true`). -/
  visits : C → Bool
  /-- Total duration `Π_{sp}^d` of route `p`. -/
  duration : ℝ
  /-- Time `\overline{t}_c` from satellite departure until the drone reaches community `c`. -/
  visitTime : C → ℝ
  /-- Quantity `d_{sc}^{ωp}` delivered to community `c` under scenario `ω`. -/
  delivery : Ω → C → ℝ

/-- Binary incidence indicator `b_c^p ∈ {0, 1}` of route `p` at community `c`. -/
def DroneRoute.visitInd {C Ω : Type*} (r : DroneRoute C Ω) (c : C) : ℝ :=
  if r.visits c then 1 else 0

lemma DroneRoute.visitInd_def {C Ω : Type*} (r : DroneRoute C Ω) (c : C) :
    r.visitInd c = if r.visits c then 1 else 0 := rfl

@[simp, grind =]
lemma DroneRoute.visitInd_eq_one_iff {C Ω : Type*} {r : DroneRoute C Ω} {c : C} :
    r.visitInd c = 1 ↔ r.visits c = true := by
  unfold visitInd
  split_ifs with h <;> simp [h]

@[simp, grind =]
lemma DroneRoute.visitInd_eq_zero_iff {C Ω : Type*} {r : DroneRoute C Ω} {c : C} :
    r.visitInd c = 0 ↔ r.visits c = false := by
  unfold visitInd
  split_ifs with h <;> simp [h]

@[simp]
lemma DroneRoute.visitInd_of_true {C Ω : Type*} {r : DroneRoute C Ω} {c : C}
    (h : r.visits c = true) : r.visitInd c = 1 :=
  DroneRoute.visitInd_eq_one_iff.mpr h

@[simp]
lemma DroneRoute.visitInd_of_false {C Ω : Type*} {r : DroneRoute C Ω} {c : C}
    (h : r.visits c = false) : r.visitInd c = 0 :=
  DroneRoute.visitInd_eq_zero_iff.mpr h

/-- `visitInd` takes values in `{0, 1}`. -/
theorem DroneRoute.visitInd_zero_or_one {C Ω : Type*} (r : DroneRoute C Ω) (c : C) :
    r.visitInd c = 0 ∨ r.visitInd c = 1 := by
  unfold visitInd
  split_ifs <;> simp

/-- `visitInd` is always nonnegative. -/
theorem DroneRoute.visitInd_nonneg {C Ω : Type*} (r : DroneRoute C Ω) (c : C) :
    0 ≤ r.visitInd c := by
  rcases r.visitInd_zero_or_one c with h | h <;> linarith

/-- Full R-2EVRP-UAV network and parameter instance (Sections 3.1 and 3.4).
Vertex set is `V = {0} ∪ S ∪ C` (`NetworkNode S C`).
- Truck arcs `truckArcs` (`E^t ⊆ V × V`) have constant traversal times `truckTime` (`τ_{ij}^t`).
- Each satellite `s ∈ S` has reachable communities `reachComm s` (`C_s ⊆ C`), drone arcs
  `droneArcs s` (`E^d_s`), and available drones `dronesAt s` (`D_s`).
- Drone arcs have constant traversal times `droneTime` (`τ_{ij}^d`).
- Fleet & capacity parameters: `maxTrucks` (`m^t`), `maxDronesPerTruck` (`m^d`),
  drone flying range `droneRange` (`W^d`), drone carry capacity `maxLoad` (`L_{max}`),
  and big-M constant `bigM` (`M`).
- Cost penalties per community `c ∈ C`: delay cost `delayCost c` (`F_c^T`),
  unreached penalty `unreachedCost c` (`F_c^R`), and shortage unit cost `shortageCost c` (`F_c^D`).
- Demand uncertainty parameters (Section 3.4): nominal demand `nominalDemand c` (`\overline{Q}_c`),
  maximum deviation `devDemand c` (`\hat{Q}_c`), geographical regions `regionComm a` (`C^a`),
  global budget `globalBudget` (`Γ`), and regional budgets `regionBudget a` (`Γ_a`). -/
@[ext]
structure Instance (S C A : Type*) [Fintype S] [Fintype C] [Fintype A] where
  /-- First-echelon (truck) directed arc set `E^t`. -/
  truckArcs : Finset (NetworkNode S C × NetworkNode S C)
  /-- Truck traversal time `τ_{ij}^t` along arc `(i, j)`. -/
  truckTime : NetworkNode S C → NetworkNode S C → ℝ
  /-- Communities `C_s ⊆ C` reachable by a UAV from satellite `s ∈ S`. -/
  reachComm : S → Finset C
  /-- Second-echelon (drone) directed arc set `E^d_s` available from satellite `s ∈ S`. -/
  droneArcs : S → Finset (NetworkNode S C × NetworkNode S C)
  /-- Drone traversal time `τ_{ij}^d` along arc `(i, j)`. -/
  droneTime : NetworkNode S C → NetworkNode S C → ℝ
  /-- Maximum number of trucks `m^t`. -/
  maxTrucks : ℝ
  /-- Maximum number of drones per truck `m^d`. -/
  maxDronesPerTruck : ℝ
  /-- Drone flying range budget `W^d` (in units of time). -/
  droneRange : ℝ
  /-- Maximum carry load `L_{max}` of each drone. -/
  maxLoad : ℝ
  /-- Big-$M$ timing constant `M`. -/
  bigM : ℝ
  /-- Delay penalty cost `F_c^T` per unit of time for community `c`. -/
  delayCost : C → ℝ
  /-- Penalty cost `F_c^R` for failing to reach community `c`. -/
  unreachedCost : C → ℝ
  /-- Shortage cost `F_c^D` per unit of unmet demand at community `c`. -/
  shortageCost : C → ℝ
  /-- Nominal (average) demand `\overline{Q}_c` at community `c`. -/
  nominalDemand : C → ℝ
  /-- Maximum demand deviation `\hat{Q}_c` at community `c`. -/
  devDemand : C → ℝ
  /-- Geographical region partition sets `C^a ⊆ C` for `a ∈ A`. -/
  regionComm : A → Finset C
  /-- Global uncertainty budget `Γ`. -/
  globalBudget : ℝ
  /-- Regional uncertainty budget `Γ_a` for region `a ∈ A`. -/
  regionBudget : A → ℝ

namespace Instance

variable {S C A : Type*} [Fintype S] [Fintype C] [Fintype A]

/-- Union `E^d = ⋃_{s ∈ S} E^d_s` of all drone arcs across satellites (Section 3.1, line 596). -/
def allDroneArcs [DecidableEq S] [DecidableEq C] (inst : Instance S C A) :
    Finset (NetworkNode S C × NetworkNode S C) :=
  Finset.univ.biUnion inst.droneArcs

lemma allDroneArcs_def [DecidableEq S] [DecidableEq C] (inst : Instance S C A) :
    inst.allDroneArcs = Finset.univ.biUnion inst.droneArcs := rfl

@[simp, grind =]
lemma mem_allDroneArcs_iff [DecidableEq S] [DecidableEq C] {inst : Instance S C A}
    {e : NetworkNode S C × NetworkNode S C} :
    e ∈ inst.allDroneArcs ↔ ∃ s : S, e ∈ inst.droneArcs s := by
  simp [allDroneArcs]

/-- Total edge set `E = E^t ∪ E^d` of the two-echelon network (Section 3.1, line 596). -/
def allArcs [DecidableEq S] [DecidableEq C] (inst : Instance S C A) :
    Finset (NetworkNode S C × NetworkNode S C) :=
  inst.truckArcs ∪ inst.allDroneArcs

lemma allArcs_def [DecidableEq S] [DecidableEq C] (inst : Instance S C A) :
    inst.allArcs = inst.truckArcs ∪ inst.allDroneArcs := rfl

@[simp, grind =]
lemma mem_allArcs_iff [DecidableEq S] [DecidableEq C] {inst : Instance S C A}
    {e : NetworkNode S C × NetworkNode S C} :
    e ∈ inst.allArcs ↔ e ∈ inst.truckArcs ∨ ∃ s : S, e ∈ inst.droneArcs s := by
  simp [allArcs]

/-- Reachability covering condition `C = ⋃_{s ∈ S} C_s` (Section 3.1, line 594). -/
def IsCoveringSatellites (inst : Instance S C A) : Prop :=
  ∀ c : C, ∃ s : S, c ∈ inst.reachComm s

lemma isCoveringSatellites_def (inst : Instance S C A) :
    inst.IsCoveringSatellites = (∀ c : C, ∃ s : S, c ∈ inst.reachComm s) := rfl

@[simp, grind =]
lemma isCoveringSatellites_iff {inst : Instance S C A} :
    inst.IsCoveringSatellites ↔ ∀ c : C, ∃ s : S, c ∈ inst.reachComm s := Iff.rfl

/-- Equivalent `Finset.biUnion` characterization of `C = ⋃_{s ∈ S} C_s`. -/
theorem isCoveringSatellites_iff_biUnion_eq_univ [DecidableEq C] {inst : Instance S C A} :
    inst.IsCoveringSatellites ↔ Finset.univ.biUnion inst.reachComm = Finset.univ := by
  rw [isCoveringSatellites_iff, Finset.eq_univ_iff_forall]
  simp

/-- Geographical partition condition `C = ⋃_{a ∈ A} C^a` with pairwise disjoint regions
`C^a ∩ C^{a'} = ∅` for `a ≠ a'` (Section 3.4, line 851). -/
def IsRegionPartition (inst : Instance S C A) : Prop :=
  (∀ c : C, ∃ a : A, c ∈ inst.regionComm a) ∧
    ∀ a₁ a₂ : A, a₁ ≠ a₂ → Disjoint (inst.regionComm a₁) (inst.regionComm a₂)

lemma isRegionPartition_def (inst : Instance S C A) :
    inst.IsRegionPartition =
      ((∀ c : C, ∃ a : A, c ∈ inst.regionComm a) ∧
        ∀ a₁ a₂ : A, a₁ ≠ a₂ → Disjoint (inst.regionComm a₁) (inst.regionComm a₂)) := rfl

@[simp, grind =]
lemma isRegionPartition_iff {inst : Instance S C A} :
    inst.IsRegionPartition ↔
      (∀ c : C, ∃ a : A, c ∈ inst.regionComm a) ∧
        ∀ a₁ a₂ : A, a₁ ≠ a₂ → Disjoint (inst.regionComm a₁) (inst.regionComm a₂) := Iff.rfl

/-- Under a valid geographical partition, every sum over `C` decomposes as a double sum over
regions `a ∈ A` and communities `c ∈ C^a`. -/
theorem sum_eq_sum_regionComm {M : Type*} [AddCommMonoid M]
    {inst : Instance S C A} (hPart : inst.IsRegionPartition) (f : C → M) :
    ∑ c : C, f c = ∑ a : A, ∑ c ∈ inst.regionComm a, f c := by
  classical
  have hUnion : Finset.univ.biUnion inst.regionComm = (Finset.univ : Finset C) := by
    rw [Finset.eq_univ_iff_forall]
    intro c
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    exact hPart.1 c
  rw [← hUnion, Finset.sum_biUnion]
  intro a₁ _ a₂ _ hne
  exact hPart.2 a₁ a₂ hne

/-- Under a valid geographical partition, the total community count equals the sum of region
cardinalities: `|C| = ∑_{a ∈ A} |C^a|`. -/
theorem card_eq_sum_card_regionComm {inst : Instance S C A} (hPart : inst.IsRegionPartition) :
    Fintype.card C = ∑ a : A, (inst.regionComm a).card := by
  simpa using sum_eq_sum_regionComm hPart (fun _ : C ↦ (1 : ℕ))

/-- Standard nonnegativity assumptions on the physical and cost parameters of an R-2EVRP-UAV
instance. -/
def HasNonnegParams (inst : Instance S C A) : Prop :=
  (∀ u v, 0 ≤ inst.truckTime u v) ∧
    (∀ u v, 0 ≤ inst.droneTime u v) ∧
    0 ≤ inst.maxTrucks ∧
    0 ≤ inst.maxDronesPerTruck ∧
    0 ≤ inst.droneRange ∧
    0 ≤ inst.maxLoad ∧
    0 ≤ inst.bigM ∧
    (∀ c, 0 ≤ inst.delayCost c) ∧
    (∀ c, 0 ≤ inst.unreachedCost c) ∧
    (∀ c, 0 ≤ inst.shortageCost c) ∧
    (∀ c, 0 ≤ inst.nominalDemand c) ∧
    (∀ c, 0 ≤ inst.devDemand c) ∧
    0 ≤ inst.globalBudget ∧
    (∀ a, 0 ≤ inst.regionBudget a)

lemma hasNonnegParams_def (inst : Instance S C A) :
    inst.HasNonnegParams =
      ((∀ u v, 0 ≤ inst.truckTime u v) ∧
        (∀ u v, 0 ≤ inst.droneTime u v) ∧
        0 ≤ inst.maxTrucks ∧
        0 ≤ inst.maxDronesPerTruck ∧
        0 ≤ inst.droneRange ∧
        0 ≤ inst.maxLoad ∧
        0 ≤ inst.bigM ∧
        (∀ c, 0 ≤ inst.delayCost c) ∧
        (∀ c, 0 ≤ inst.unreachedCost c) ∧
        (∀ c, 0 ≤ inst.shortageCost c) ∧
        (∀ c, 0 ≤ inst.nominalDemand c) ∧
        (∀ c, 0 ≤ inst.devDemand c) ∧
        0 ≤ inst.globalBudget ∧
        (∀ a, 0 ≤ inst.regionBudget a)) := rfl

end Instance

end R2EVRPUAVInstance

end Papers.arxiv_2207_11879
