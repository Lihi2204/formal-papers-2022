module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Austrin, Petteri Kaski, and Kaie Kubjas,
   "Tensor Network Complexity of Multilinear Maps", toc-v018a016, DOI:
   https://doi.org/10.4086/toc.2022.v018a016. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
public import Papers.toc_v018a016.Defs

import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.Ring

/-!
# Hypergraph Tensor Networks, Executions, and Execution Trees (§4.1–§4.4, §5.1)

This module formalizes Sections 4.1–4.4 and the amortized cost definitions of Section 5.1 of
Per Austrin, Petteri Kaski, and Kaie Kubjas, *Tensor Network Complexity of Multilinear Maps*
(Theory of Computing, 2022, doi:10.4086/toc.2022.v018a016):

* **Hypergraph tensor networks** (`HyperTensorNetwork`), induced subnetworks `induced`, contractions
  `contract`, and contraction costs (`subVolume`, `contractCost`).
* **Sequential executions** (`Execution`), cost `Execution.cost`, total operation count `opCount`,
  minimum network cost `netCost`, and existence of executions (`nonempty_execution`).
* **Binary execution trees** (`IsExecTree`, `nodeCost`, `execTreeCost`, `execTreeOpCount`,
  `IsIdentityVertex`, `execTreeArithOpCount`) and **amortized cost** (`subtreeHasSocket`,
  `nodeAmortizedCost`, `execTreeAmortizedCost`).

All declarations live under `namespace Papers.toc_v018a016` under standard Lean axioms.
-/

public section

universe u v

namespace Papers.toc_v018a016

open scoped BigOperators
open Cslib.Circuits.Frontier.Carving

/-! ### Section 4.1–4.3: Hypergraph tensor networks, induced subnetworks, and contraction -/

/-- A nondegenerate hypergraph tensor network over `F` (§4.1–§4.2). -/
structure HyperTensorNetwork (F : Type*) where
  /-- Finite set of vertices (tensors). -/
  V : Type u
  /-- Finite set of hyperedges (modes). -/
  E : Type u
  /-- Finiteness of `V`. -/
  fintypeV : Fintype V
  /-- Decidable equality on `V`. -/
  decEqV : DecidableEq V
  /-- Finiteness of `E`. -/
  fintypeE : Fintype E
  /-- Decidable equality on `E`. -/
  decEqE : DecidableEq E
  /-- Incidence relation `I ⊆ V × E`. -/
  inc : V → E → Prop
  /-- Decidability of incidence. -/
  decInc : DecidableRel inc
  /-- Boundary modes `B ⊆ E`. -/
  boundary : E → Prop
  /-- Decidability of boundary membership. -/
  decBoundary : DecidablePred boundary
  /-- Nondegeneracy: every hyperedge is incident to at least one vertex. -/
  nondeg : ∀ e : E, ∃ v : V, inc v e
  /-- Finite nonempty index set `J(e)` for each mode `e`. -/
  idx : E → Type u
  /-- Finiteness of each index set. -/
  fintypeIdx : ∀ e, Fintype (idx e)
  /-- Decidable equality on each index set. -/
  decEqIdx : ∀ e, DecidableEq (idx e)
  /-- Nonemptiness of each index set. -/
  nonemptyIdx : ∀ e, Nonempty (idx e)
  /-- Local tensor `T(v) ∈ F^{J(I(v))}` associated with each vertex `v`. -/
  tensor : (v : V) → ((e : {e : E // inc v e}) → idx e.1) → F

namespace HyperTensorNetwork

variable {F : Type*}

/-- Finiteness of the vertex set `D.V`. -/
scoped instance instFintypeV (D : HyperTensorNetwork.{u} F) : Fintype D.V := D.fintypeV
/-- Decidable equality on the vertex set `D.V`. -/
scoped instance instDecEqV (D : HyperTensorNetwork.{u} F) : DecidableEq D.V := D.decEqV
/-- Finiteness of the mode set `D.E`. -/
scoped instance instFintypeE (D : HyperTensorNetwork.{u} F) : Fintype D.E := D.fintypeE
/-- Decidable equality on the mode set `D.E`. -/
scoped instance instDecEqE (D : HyperTensorNetwork.{u} F) : DecidableEq D.E := D.decEqE
/-- Decidability of the incidence relation `D.inc`. -/
scoped instance instDecInc (D : HyperTensorNetwork.{u} F) : DecidableRel D.inc := D.decInc
/-- Decidability of the boundary predicate `D.boundary`. -/
scoped instance instDecBoundary (D : HyperTensorNetwork.{u} F) : DecidablePred D.boundary :=
  D.decBoundary
/-- Finiteness of the index set `D.idx e` of mode `e`. -/
scoped instance instFintypeIdx (D : HyperTensorNetwork.{u} F) (e : D.E) : Fintype (D.idx e) :=
  D.fintypeIdx e
/-- Decidable equality on the index set `D.idx e` of mode `e`. -/
scoped instance instDecEqIdx (D : HyperTensorNetwork.{u} F) (e : D.E) : DecidableEq (D.idx e) :=
  D.decEqIdx e
/-- Nonemptiness of the index set `D.idx e` of mode `e`. -/
scoped instance instNonemptyIdx (D : HyperTensorNetwork.{u} F) (e : D.E) : Nonempty (D.idx e) :=
  D.nonemptyIdx e

/-- Boundary modes of `D`. -/
abbrev BoundaryMode (D : HyperTensorNetwork.{u} F) : Type u :=
  {e : D.E // D.boundary e}

/-- Internal (non-boundary) modes of `D`. -/
abbrev InternalMode (D : HyperTensorNetwork.{u} F) : Type u :=
  {e : D.E // ¬ D.boundary e}

/-- Combine a boundary position and an internal position into a full position on `D.E`. -/
def combinePos (D : HyperTensorNetwork.{u} F)
    (i : Position D.BoundaryMode (fun e => D.idx e.1))
    (j : Position D.InternalMode (fun e => D.idx e.1)) : Position D.E D.idx :=
  fun e => if h : D.boundary e then i ⟨e, h⟩ else j ⟨e, h⟩

/-- Evaluation of `HyperTensorNetwork.combinePos` on a boundary mode. -/
@[simp]
theorem combinePos_of_boundary (D : HyperTensorNetwork.{u} F)
    (i : Position D.BoundaryMode (fun e => D.idx e.1))
    (j : Position D.InternalMode (fun e => D.idx e.1)) {e : D.E} (he : D.boundary e) :
    D.combinePos i j e = i ⟨e, he⟩ := by
  simp [combinePos, he]

/-- Evaluation of `HyperTensorNetwork.combinePos` on an internal mode. -/
@[simp]
theorem combinePos_of_not_boundary (D : HyperTensorNetwork.{u} F)
    (i : Position D.BoundaryMode (fun e => D.idx e.1))
    (j : Position D.InternalMode (fun e => D.idx e.1)) {e : D.E} (he : ¬ D.boundary e) :
    D.combinePos i j e = j ⟨e, he⟩ := by
  simp [combinePos, he]

/-- The value `T(D) ∈ F^{J(B)}` of a tensor network `D` (equation (4.2)). -/
def value [CommSemiring F] (D : HyperTensorNetwork.{u} F) :
    ModeTensor F D.BoundaryMode (fun e => D.idx e.1) :=
  fun i =>
    ∑ j : Position D.InternalMode (fun e => D.idx e.1),
      ∏ v : D.V, D.tensor v (fun e => D.combinePos i j e.1)

/-- Sum-product expansion (equation (4.2)) of `HyperTensorNetwork.value`. -/
theorem value_eq_sum_prod [CommSemiring F] (D : HyperTensorNetwork.{u} F)
    (i : Position D.BoundaryMode (fun e => D.idx e.1)) :
    D.value i =
      ∑ j : Position D.InternalMode (fun e => D.idx e.1),
        ∏ v : D.V, D.tensor v (fun e => D.combinePos i j e.1) := by
  rw [value]

/-- The set of modes incident to at least one vertex in `W` (`E(D[W])`). -/
def incidentModes (D : HyperTensorNetwork.{u} F) (W : Finset D.V) : Finset D.E :=
  Finset.univ.filter fun e => ∃ v ∈ W, D.inc v e

/-- Membership characterization for `incidentModes`. -/
theorem mem_incidentModes_iff (D : HyperTensorNetwork.{u} F) (W : Finset D.V) (e : D.E) :
    e ∈ D.incidentModes W ↔ ∃ v ∈ W, D.inc v e := by
  simp [incidentModes]

/-- The boundary modes of the induced subnetwork `D[W]` (`B(D[W])`). -/
def subBoundary (D : HyperTensorNetwork.{u} F) (W : Finset D.V) : Finset D.E :=
  Finset.univ.filter fun e =>
    (∃ v ∈ W, D.inc v e) ∧ (D.boundary e ∨ ∃ v : D.V, v ∉ W ∧ D.inc v e)

/-- Membership characterization for `subBoundary`. -/
theorem mem_subBoundary_iff (D : HyperTensorNetwork.{u} F) (W : Finset D.V) (e : D.E) :
    e ∈ D.subBoundary W ↔
      (∃ v ∈ W, D.inc v e) ∧ (D.boundary e ∨ ∃ v : D.V, v ∉ W ∧ D.inc v e) := by
  simp [subBoundary]

/-- The volume `|J(B(D[W]))|` of the contracted tensor `T(D[W])`. -/
def subVolume (D : HyperTensorNetwork.{u} F) (W : Finset D.V) : ℕ :=
  ∏ e ∈ D.subBoundary W, Fintype.card (D.idx e)

/-- Product expansion of `subVolume`. -/
theorem subVolume_eq_prod (D : HyperTensorNetwork.{u} F) (W : Finset D.V) :
    D.subVolume W = ∏ e ∈ D.subBoundary W, Fintype.card (D.idx e) := by
  rw [subVolume]

/-- The cost `c(D, W) = ∏_{e ∈ E(D[W])} |J(e)|` of contracting `W` in `D` (§4.3). -/
def contractCost (D : HyperTensorNetwork.{u} F) (W : Finset D.V) : ℕ :=
  ∏ e ∈ D.incidentModes W, Fintype.card (D.idx e)

/-- Product expansion of `contractCost`. -/
theorem contractCost_eq_prod (D : HyperTensorNetwork.{u} F) (W : Finset D.V) :
    D.contractCost W = ∏ e ∈ D.incidentModes W, Fintype.card (D.idx e) := by
  rw [contractCost]

/-- Every contraction cost is positive. -/
theorem contractCost_pos (D : HyperTensorNetwork.{u} F) (W : Finset D.V) :
    0 < D.contractCost W :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ =>
    @Fintype.card_ne_zero _ (D.fintypeIdx e) (D.nonemptyIdx e))

/-- Every subnetwork volume is positive. -/
theorem subVolume_pos (D : HyperTensorNetwork.{u} F) (W : Finset D.V) :
    0 < D.subVolume W :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun e _ =>
    @Fintype.card_ne_zero _ (D.fintypeIdx e) (D.nonemptyIdx e))

/-- `subBoundary W ⊆ incidentModes W`. -/
theorem subBoundary_subset_incidentModes (D : HyperTensorNetwork.{u} F) (W : Finset D.V) :
    D.subBoundary W ⊆ D.incidentModes W := by
  intro e he
  simp only [subBoundary, incidentModes, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  exact he.1

/-- Monotonicity of `incidentModes`. -/
theorem incidentModes_mono (D : HyperTensorNetwork.{u} F) {W₁ W₂ : Finset D.V}
    (h : W₁ ⊆ W₂) : D.incidentModes W₁ ⊆ D.incidentModes W₂ := by
  intro e he
  simp only [incidentModes, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases he with ⟨v, hv, hinc⟩
  exact ⟨v, h hv, hinc⟩

/-- Monotonicity of `contractCost`. -/
theorem contractCost_mono (D : HyperTensorNetwork.{u} F) {W₁ W₂ : Finset D.V}
    (h : W₁ ⊆ W₂) : D.contractCost W₁ ≤ D.contractCost W₂ := by
  unfold contractCost
  exact Finset.prod_le_prod_of_subset_of_one_le (D.incidentModes_mono h)
    fun e _ _ => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))

/-- `subVolume W ≤ contractCost W`. -/
theorem subVolume_le_contractCost (D : HyperTensorNetwork.{u} F) (W : Finset D.V) :
    D.subVolume W ≤ D.contractCost W := by
  unfold subVolume contractCost
  exact Finset.prod_le_prod_of_subset_of_one_le (D.subBoundary_subset_incidentModes W)
    fun e _ _ => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))

/-- A mode `e` is a loop in `D` iff `e ∉ B(D)` and `e` is incident to exactly one vertex. -/
@[expose] def IsLoop (D : HyperTensorNetwork.{u} F) (e : D.E) : Prop :=
  ¬ D.boundary e ∧ (Finset.univ.filter fun v : D.V => D.inc v e).card = 1

/-- `D` is loopless iff no mode is a loop. -/
@[expose] def IsLoopless (D : HyperTensorNetwork.{u} F) : Prop :=
  ∀ e : D.E, ¬ D.IsLoop e

/-- Characterization of `IsLoopless`. -/
theorem isLoopless_iff (D : HyperTensorNetwork.{u} F) :
    D.IsLoopless ↔ ∀ e : D.E, ¬ D.IsLoop e := Iff.rfl

/-- Two vertices `u, v` are adjacent in `D` if they share a common incident mode (and `u ≠ v`). -/
@[expose] def Adjacent (D : HyperTensorNetwork.{u} F) (u v : D.V) : Prop :=
  u ≠ v ∧ ∃ e : D.E, D.inc u e ∧ D.inc v e

/-- The adjacency simple graph of `D` (used for hypergraph connectivity in Lemma A.3). -/
@[expose] def adjGraph (D : HyperTensorNetwork.{u} F) : SimpleGraph D.V where
  Adj := D.Adjacent
  symm := ⟨fun _ _ ⟨hne, e, hu, hv⟩ => ⟨hne.symm, e, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- `D` is connected as a hypergraph iff its vertex-adjacency graph is connected. -/
@[expose] def IsConnected (D : HyperTensorNetwork.{u} F) : Prop :=
  D.adjGraph.Connected

/-- The induced tensor network `D[W]` for a nonempty vertex subset `W ⊆ V(D)` (equation (4.1)). -/
@[expose] def induced (D : HyperTensorNetwork.{u} F) (W : Finset D.V) (_hW : W.Nonempty) :
    HyperTensorNetwork.{u} F where
  V := {v : D.V // v ∈ W}
  E := {e : D.E // ∃ v ∈ W, D.inc v e}
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc v e := D.inc v.1 e.1
  decInc _ _ := D.decInc _ _
  boundary e := D.boundary e.1 ∨ ∃ v : D.V, v ∉ W ∧ D.inc v e.1
  decBoundary _ := inferInstance
  nondeg e := let ⟨v, hv, hinc⟩ := e.2; ⟨⟨v, hv⟩, hinc⟩
  idx e := D.idx e.1
  fintypeIdx e := D.fintypeIdx e.1
  decEqIdx e := D.decEqIdx e.1
  nonemptyIdx e := D.nonemptyIdx e.1
  tensor v x := D.tensor v.1 fun e => x ⟨⟨e.1, v.1, v.2, e.2⟩, e.2⟩

/-- Contraction `D / W` of a nonempty vertex subset `W ⊆ V(D)` (equation (4.3)).
The newly introduced vertex is `none : Option {v : D.V // v ∉ W}`. -/
@[expose] def contract [CommSemiring F] (D : HyperTensorNetwork.{u} F) (W : Finset D.V)
    (hW : W.Nonempty) : HyperTensorNetwork.{u} F where
  V := Option {v : D.V // v ∉ W}
  E := {e : D.E // D.boundary e ∨ ∃ v : D.V, v ∉ W ∧ D.inc v e}
  fintypeV := inferInstance
  decEqV := inferInstance
  fintypeE := inferInstance
  decEqE := inferInstance
  inc v e :=
    match v with
    | some u => D.inc u.1 e.1
    | none => ∃ u ∈ W, D.inc u e.1
  decInc v e :=
    match v with
    | some u => D.decInc u.1 e.1
    | none => inferInstance
  boundary e := D.boundary e.1
  decBoundary e := D.decBoundary e.1
  nondeg e := by
    by_cases h : ∃ v : D.V, v ∉ W ∧ D.inc v e.1
    · rcases h with ⟨v, hv, hinc⟩
      exact ⟨some ⟨v, hv⟩, hinc⟩
    · rcases D.nondeg e.1 with ⟨u, hinc⟩
      have hu : u ∈ W := by
        by_contra hu
        exact h ⟨u, hu, hinc⟩
      exact ⟨none, u, hu, hinc⟩
  idx e := D.idx e.1
  fintypeIdx e := D.fintypeIdx e.1
  decEqIdx e := D.decEqIdx e.1
  nonemptyIdx e := D.nonemptyIdx e.1
  tensor v x :=
    match v with
    | some u => D.tensor u.1 fun e => x ⟨⟨e.1, Or.inr ⟨u.1, u.2, e.2⟩⟩, e.2⟩
    | none => (D.induced W hW).value fun e => x ⟨⟨e.1.1, e.2⟩, e.1.2⟩

/-- Boundary modes of `D / W` are canonically equivalent to boundary modes of `D`. -/
@[expose] def contractBoundaryEquiv [CommSemiring F] (D : HyperTensorNetwork.{u} F) (W : Finset D.V)
    (hW : W.Nonempty) :
    (D.contract W hW).BoundaryMode ≃ D.BoundaryMode where
  toFun e := ⟨e.1.1, e.2⟩
  invFun e := ⟨⟨e.1, Or.inl e.2⟩, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Section 4.4: Executions, cost, binary execution trees, and amortized cost -/

/-- A subset `W ⊆ V(D)` is a valid contraction step in `D` if either `|W| ≥ 2` or `W` is a
singleton vertex incident to a loop (§4.4). -/
@[expose] def ValidStep (D : HyperTensorNetwork.{u} F) (W : Finset D.V) : Prop :=
  2 ≤ W.card ∨ (W.card = 1 ∧ ∃ e : D.E, D.IsLoop e ∧ ∀ v ∈ W, D.inc v e)

/-- A sequential execution of a tensor network `D` (§4.4). -/
inductive Execution {F : Type v} [CommSemiring F] :
    HyperTensorNetwork.{u} F → Type (max (u + 1) v)
  | done {D : HyperTensorNetwork.{u} F} (hcard : Fintype.card D.V = 1)
      (hloop : D.IsLoopless) : Execution D
  | step {D : HyperTensorNetwork.{u} F} (W : Finset D.V) (hW : W.Nonempty)
      (hvalid : D.ValidStep W) (rest : Execution (D.contract W hW)) : Execution D

namespace Execution

variable {F : Type v} [CommSemiring F]

/-- Number of contraction steps in an execution. -/
def length : {D : HyperTensorNetwork.{u} F} → Execution D → ℕ
  | _, .done _ _ => 0
  | _, .step _ _ _ rest => rest.length + 1

/-- Cost of an execution: maximum step contraction cost (`0` for a 0-step execution). -/
def cost : {D : HyperTensorNetwork.{u} F} → Execution D → ℕ
  | _, .done _ _ => 0
  | D, .step W _ _ rest => max (D.contractCost W) rest.cost

/-- Total sum of contraction costs across all steps of an execution. -/
def opCount : {D : HyperTensorNetwork.{u} F} → Execution D → ℕ
  | _, .done _ _ => 0
  | D, .step W _ _ rest => D.contractCost W + rest.opCount

/-- Cost of a completed execution is `0`. -/
@[simp]
theorem cost_done {D : HyperTensorNetwork.{u} F} (hcard : Fintype.card D.V = 1)
    (hloop : D.IsLoopless) : (Execution.done hcard hloop).cost = 0 := by
  rw [cost]

/-- Cost of a step execution is `max (D.contractCost W) rest.cost`. -/
@[simp]
theorem cost_step {D : HyperTensorNetwork.{u} F} (W : Finset D.V) (hW : W.Nonempty)
    (hvalid : D.ValidStep W) (rest : Execution (D.contract W hW)) :
    (Execution.step W hW hvalid rest).cost = max (D.contractCost W) rest.cost := by
  rw [cost]

/-- Operation count of a completed execution is `0`. -/
@[simp]
theorem opCount_done {D : HyperTensorNetwork.{u} F} (hcard : Fintype.card D.V = 1)
    (hloop : D.IsLoopless) : (Execution.done hcard hloop).opCount = 0 := by
  rw [opCount]

/-- Operation count of a step execution is `D.contractCost W + rest.opCount`. -/
@[simp]
theorem opCount_step {D : HyperTensorNetwork.{u} F} (W : Finset D.V) (hW : W.Nonempty)
    (hvalid : D.ValidStep W) (rest : Execution (D.contract W hW)) :
    (Execution.step W hW hvalid rest).opCount = D.contractCost W + rest.opCount := by
  rw [opCount]

/-- Every contracted set in the execution has size at most `2`. -/
@[expose] def AllCardLeTwo : {D : HyperTensorNetwork.{u} F} → Execution D → Prop
  | _, .done _ _ => True
  | _, .step W _ _ rest => W.card ≤ 2 ∧ rest.AllCardLeTwo

/-- Every contracted set in the execution has size exactly `2`. -/
@[expose] def AllCardEqTwo : {D : HyperTensorNetwork.{u} F} → Execution D → Prop
  | _, .done _ _ => True
  | _, .step W _ _ rest => W.card = 2 ∧ rest.AllCardEqTwo

/-- Every contracted set has size `2` and consists of adjacent vertices. -/
@[expose] def AllAdjacent : {D : HyperTensorNetwork.{u} F} → Execution D → Prop
  | _, .done _ _ => True
  | D, .step W _ _ rest =>
      (∃ u v : D.V, W = {u, v} ∧ D.Adjacent u v) ∧ rest.AllAdjacent

/-- An execution's sum of step costs is at most `length * cost`. -/
theorem opCount_le_length_mul_cost :
    ∀ {D : HyperTensorNetwork.{u} F} (E : Execution D), E.opCount ≤ E.length * E.cost
  | _, .done _ _ => by simp [opCount, length, cost]
  | D, .step W _ _ rest => by
    have ih := opCount_le_length_mul_cost rest
    have h1 : D.contractCost W ≤ max (D.contractCost W) rest.cost := le_max_left _ _
    have h2 : rest.cost ≤ max (D.contractCost W) rest.cost := le_max_right _ _
    simp only [opCount, length, cost]
    calc D.contractCost W + rest.opCount
        ≤ max (D.contractCost W) rest.cost + rest.length * rest.cost :=
          Nat.add_le_add h1 ih
      _ ≤ max (D.contractCost W) rest.cost + rest.length * max (D.contractCost W) rest.cost :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
      _ = (rest.length + 1) * max (D.contractCost W) rest.cost := by ring

end Execution

/-- Minimum execution cost `c(D)` of a tensor network `D` (§4.4). -/
noncomputable def netCost [CommSemiring F] (D : HyperTensorNetwork.{u} F) : ℕ :=
  sInf {c : ℕ | ∃ E : Execution D, E.cost = c}

/-- Infimum characterization of `netCost`. -/
theorem netCost_eq_sInf [CommSemiring F] (D : HyperTensorNetwork.{u} F) :
    D.netCost = sInf {c : ℕ | ∃ E : Execution D, E.cost = c} := by
  rw [netCost]

/-- Every nonempty tensor network admits an execution (in at most 2 steps). -/
theorem nonempty_execution [CommSemiring F] (D : HyperTensorNetwork.{u} F) [Nonempty D.V] :
    Nonempty (Execution D) := by
  by_cases h1 : Fintype.card D.V = 1
  · by_cases hl : D.IsLoopless
    · exact ⟨Execution.done h1 hl⟩
    · unfold IsLoopless at hl
      push Not at hl
      rcases hl with ⟨e, he⟩
      rcases D.nondeg e with ⟨v, hv⟩
      have hW : ({v} : Finset D.V).Nonempty := Finset.singleton_nonempty v
      have hvalid : D.ValidStep {v} := Or.inr ⟨Finset.card_singleton v, e, he, by simpa using hv⟩
      have hcard' : Fintype.card (D.contract {v} hW).V = 1 := by
        change Fintype.card (Option {u : D.V // u ∉ ({v} : Finset D.V)}) = 1
        simp [Fintype.card_option, h1]
      have hloop' : (D.contract {v} hW).IsLoopless := by
        intro e' ⟨hnb, _⟩
        rcases e'.2 with hb | ⟨u, hu, _⟩
        · exact hnb hb
        · have : Subsingleton D.V := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq h1)
          exact hu (Finset.mem_singleton.mpr (Subsingleton.elim u v))
      exact ⟨Execution.step {v} hW hvalid (Execution.done hcard' hloop')⟩
  · have hge2 : 2 ≤ Fintype.card D.V := by
      have hpos : 0 < Fintype.card D.V := Fintype.card_pos
      omega
    have hW : (Finset.univ : Finset D.V).Nonempty := Finset.univ_nonempty
    have hvalid : D.ValidStep Finset.univ := Or.inl (by simpa using hge2)
    have hcard' : Fintype.card (D.contract Finset.univ hW).V = 1 := by
      change Fintype.card (Option {u : D.V // u ∉ (Finset.univ : Finset D.V)}) = 1
      simp
    have hloop' : (D.contract Finset.univ hW).IsLoopless := by
      intro e' ⟨hnb, _⟩
      rcases e'.2 with hb | ⟨u, hu, _⟩
      · exact hnb hb
      · exact hu (Finset.mem_univ u)
    exact ⟨Execution.step Finset.univ hW hvalid (Execution.done hcard' hloop')⟩

/-- The minimum execution cost `netCost D` is attained by some execution when `D.V` is nonempty. -/
theorem exists_minCost_execution [CommSemiring F] (D : HyperTensorNetwork.{u} F) [Nonempty D.V] :
    ∃ E : Execution D, E.cost = D.netCost := by
  obtain ⟨E₀⟩ := D.nonempty_execution
  exact Nat.sInf_mem (s := {c : ℕ | ∃ E : Execution D, E.cost = c}) ⟨E₀.cost, E₀, rfl⟩

/-- Upper bound on `netCost D` from any execution. -/
theorem netCost_le_of_execution [CommSemiring F] {D : HyperTensorNetwork.{u} F}
    (E : Execution D) : D.netCost ≤ E.cost :=
  Nat.sInf_le ⟨E, rfl⟩

/-- Lower bound on `netCost D` when every execution has cost at least `k`. -/
theorem le_netCost [CommSemiring F] (D : HyperTensorNetwork.{u} F) [Nonempty D.V] {k : ℕ}
    (h : ∀ E : Execution D, k ≤ E.cost) : k ≤ D.netCost := by
  obtain ⟨E, hE⟩ := D.exists_minCost_execution
  rw [← hE]
  exact h E

end HyperTensorNetwork

/-! ### Binary execution trees and amortized cost (§4.4, §5.1) -/

/-- Ordered list of leaf labels of a `BinTree`, exposed locally for structural induction. -/
@[expose] def treeLeaves {α : Type*} : BinTree α → List α
  | .leaf a => [a]
  | .node l r => treeLeaves l ++ treeLeaves r

/-- Leaf list of a leaf node. -/
@[simp]
theorem treeLeaves_leaf {α : Type*} (a : α) : treeLeaves (BinTree.leaf a) = [a] := rfl

/-- Leaf list of an internal node. -/
@[simp]
theorem treeLeaves_node {α : Type*} (l r : BinTree α) :
    treeLeaves (BinTree.node l r) = treeLeaves l ++ treeLeaves r := rfl

/-- Membership in `treeLeaves` matches membership in `BinTree.leafSet`. -/
theorem mem_treeLeaves_iff_mem_leafSet {α : Type*} (t : BinTree α) (a : α) :
    a ∈ treeLeaves t ↔ a ∈ t.leafSet := by
  induction t with
  | leaf b => simp [BinTree.leafSet_leaf]
  | node l r ihl ihr => simp [BinTree.leafSet_node, ihl, ihr]

/-- The finset of vertices occurring as leaves of a `BinTree`. -/
def treeFinset {α : Type*} [DecidableEq α] (t : BinTree α) : Finset α :=
  (treeLeaves t).toFinset

/-- Leaf finset of a leaf node. -/
@[simp]
theorem treeFinset_leaf {α : Type*} [DecidableEq α] (a : α) :
    treeFinset (BinTree.leaf a) = {a} := by
  simp [treeFinset]

/-- Leaf finset of an internal node. -/
@[simp]
theorem treeFinset_node {α : Type*} [DecidableEq α] (l r : BinTree α) :
    treeFinset (BinTree.node l r) = treeFinset l ∪ treeFinset r := by
  simp [treeFinset]

/-- Membership in `treeFinset` matches membership in `treeLeaves`. -/
@[simp]
theorem mem_treeFinset_iff_mem_treeLeaves {α : Type*} [DecidableEq α] (t : BinTree α) (a : α) :
    a ∈ treeFinset t ↔ a ∈ treeLeaves t := by
  simp [treeFinset]

/-- Membership in `treeFinset` matches membership in `BinTree.leafSet`. -/
theorem mem_treeFinset_iff_mem_leafSet {α : Type*} [DecidableEq α] (t : BinTree α) (a : α) :
    a ∈ treeFinset t ↔ a ∈ t.leafSet :=
  (mem_treeFinset_iff_mem_treeLeaves t a).trans (mem_treeLeaves_iff_mem_leafSet t a)

/-- Every `BinTree` has nonempty leaf finset. -/
theorem treeFinset_nonempty {α : Type*} [DecidableEq α] (t : BinTree α) :
    (treeFinset t).Nonempty := by
  induction t with
  | leaf a => simp
  | node l _ ih => exact ih.mono (by simp)

/-- Locally exposed partition predicate on `BinTree`, equivalent to `BinTree.IsPartition`. -/
@[expose] def IsTreePartition {α : Type*} (t : BinTree α) (X : Set α) : Prop :=
  (treeLeaves t).Nodup ∧ t.leafSet = X

/-- A single leaf partitions its singleton set. -/
theorem isTreePartition_leaf {α : Type*} (a : α) : IsTreePartition (BinTree.leaf a) {a} :=
  ⟨List.nodup_singleton a, BinTree.leafSet_leaf a⟩

/-- Combining disjoint tree partitions yields a tree partition of the union. -/
theorem isTreePartition_node {α : Type*} {l r : BinTree α} {X Y : Set α}
    (hl : IsTreePartition l X) (hr : IsTreePartition r Y) (hd : Disjoint X Y) :
    IsTreePartition (BinTree.node l r) (X ∪ Y) := by
  refine ⟨List.nodup_append.mpr ⟨hl.1, hr.1, ?_⟩, ?_⟩
  · rintro x hx _ hy rfl
    have hxX : x ∈ X := hl.2 ▸ (mem_treeLeaves_iff_mem_leafSet l x).mp hx
    have hyY : x ∈ Y := hr.2 ▸ (mem_treeLeaves_iff_mem_leafSet r x).mp hy
    exact Set.disjoint_left.mp hd hxX hyY
  · rw [BinTree.leafSet_node, hl.2, hr.2]

/-- Every `IsTreePartition` is a `BinTree.IsPartition`. -/
theorem IsTreePartition.to_isPartition {α : Type*} {t : BinTree α} {X : Set α}
    (h : IsTreePartition t X) : t.IsPartition X := by
  induction t generalizing X with
  | leaf a =>
    have hX : X = {a} := h.2.symm.trans (BinTree.leafSet_leaf a)
    exact hX ▸ BinTree.isPartition_leaf a
  | node l r ihl ihr =>
    obtain ⟨hnd, hset⟩ := h
    rw [treeLeaves_node, List.nodup_append] at hnd
    have hdisj : Disjoint l.leafSet r.leafSet := by
      rw [Set.disjoint_left]
      intro x hxl hxr
      exact hnd.2.2 x ((mem_treeLeaves_iff_mem_leafSet l x).mpr hxl) x
        ((mem_treeLeaves_iff_mem_leafSet r x).mpr hxr) rfl
    have hpart := BinTree.isPartition_node (ihl ⟨hnd.1, rfl⟩) (ihr ⟨hnd.2.1, rfl⟩) hdisj
    rw [← BinTree.leafSet_node, hset] at hpart
    exact hpart

/-- Combine two optional binary trees, skipping `none` branches. -/
@[expose] def treeJoinOpt {α : Type*} :
    Option (BinTree α) → Option (BinTree α) → Option (BinTree α)
  | none, o₂ => o₂
  | some t₁, none => some t₁
  | some t₁, some t₂ => some (.node t₁ t₂)

/-- `treeJoinOpt` with `none` on the left returns the right operand. -/
@[simp]
theorem treeJoinOpt_none_left {α : Type*} (o₂ : Option (BinTree α)) :
    treeJoinOpt none o₂ = o₂ := rfl

/-- `treeJoinOpt` with `none` on the right returns the left operand. -/
@[simp]
theorem treeJoinOpt_some_none {α : Type*} (t₁ : BinTree α) :
    treeJoinOpt (some t₁) none = some t₁ := rfl

/-- `treeJoinOpt` of two present trees joins them into a node. -/
@[simp]
theorem treeJoinOpt_some_some {α : Type*} (t₁ t₂ : BinTree α) :
    treeJoinOpt (some t₁) (some t₂) = some (.node t₁ t₂) := rfl

namespace HyperTensorNetwork

variable {F : Type*}

/-- A `BinTree D.V` is an execution tree of `D` if its leaves partition `D.V`. -/
@[expose] def IsExecTree (D : HyperTensorNetwork.{u} F) (t : BinTree D.V) : Prop :=
  IsTreePartition t Set.univ

/-- Contraction cost at an internal node combining left subtree `l` and right subtree `r`. -/
def nodeCost (D : HyperTensorNetwork.{u} F) (l r : BinTree D.V) : ℕ :=
  ∏ e ∈ D.subBoundary (treeFinset l) ∪ D.subBoundary (treeFinset r), Fintype.card (D.idx e)

/-- Product expansion of `nodeCost`. -/
theorem nodeCost_eq_prod (D : HyperTensorNetwork.{u} F) (l r : BinTree D.V) :
    D.nodeCost l r =
      ∏ e ∈ D.subBoundary (treeFinset l) ∪ D.subBoundary (treeFinset r),
        Fintype.card (D.idx e) := by
  rw [nodeCost]

/-- Maximum contraction cost `c(𝒯_D)` of a binary execution tree `t`. -/
def execTreeCost (D : HyperTensorNetwork.{u} F) : BinTree D.V → ℕ
  | .leaf _ => 0
  | .node l r => max (D.nodeCost l r) (max (D.execTreeCost l) (D.execTreeCost r))

/-- `execTreeCost` of a leaf is `0`. -/
@[simp]
theorem execTreeCost_leaf (D : HyperTensorNetwork.{u} F) (v : D.V) :
    D.execTreeCost (.leaf v) = 0 := by
  rw [execTreeCost]

/-- `execTreeCost` of an internal node. -/
@[simp]
theorem execTreeCost_node (D : HyperTensorNetwork.{u} F) (l r : BinTree D.V) :
    D.execTreeCost (.node l r) =
      max (D.nodeCost l r) (max (D.execTreeCost l) (D.execTreeCost r)) := by
  rw [execTreeCost]

/-- Total sum of contraction costs across all internal nodes of a binary execution tree `t`. -/
def execTreeOpCount (D : HyperTensorNetwork.{u} F) : BinTree D.V → ℕ
  | .leaf _ => 0
  | .node l r => D.nodeCost l r + D.execTreeOpCount l + D.execTreeOpCount r

/-- `execTreeOpCount` of a leaf is `0`. -/
@[simp]
theorem execTreeOpCount_leaf (D : HyperTensorNetwork.{u} F) (v : D.V) :
    D.execTreeOpCount (.leaf v) = 0 := by
  rw [execTreeOpCount]

/-- `execTreeOpCount` of an internal node. -/
@[simp]
theorem execTreeOpCount_node (D : HyperTensorNetwork.{u} F) (l r : BinTree D.V) :
    D.execTreeOpCount (.node l r) =
      D.nodeCost l r + D.execTreeOpCount l + D.execTreeOpCount r := by
  rw [execTreeOpCount]

/-- A vertex `v` is an identity-matrix (mode-renaming) vertex in `D` if it has exactly two distinct
incident modes `e₁ ≠ e₂` with an index bijection `φ : D.idx e₁ ≃ D.idx e₂` such that `D.tensor v`
is the Kronecker delta `δ_{φ(x e₁), x e₂}` (so contracting `v` performs zero arithmetic operations,
as used in §5.2 and §5.7). -/
@[expose] def IsIdentityVertex [Zero F] [One F] (D : HyperTensorNetwork.{u} F) (v : D.V) : Prop :=
  ∃ (e₁ e₂ : D.E) (he₁ : D.inc v e₁) (he₂ : D.inc v e₂) (φ : D.idx e₁ ≃ D.idx e₂),
    e₁ ≠ e₂ ∧
    (∀ e, D.inc v e ↔ e = e₁ ∨ e = e₂) ∧
    ∀ x : (e : {e : D.E // D.inc v e}) → D.idx e.1,
      D.tensor v x = if φ (x ⟨e₁, he₁⟩) = x ⟨e₂, he₂⟩ then 1 else 0

/-- Arithmetic operation count of a binary execution tree `t`, charging `0` arithmetic operations
when contracting a single identity-matrix leaf vertex (mode relabelling, §5.2/§5.7) and
`D.nodeCost l r` otherwise. -/
noncomputable def execTreeArithOpCount [Zero F] [One F] (D : HyperTensorNetwork.{u} F) :
    BinTree D.V → ℕ
  | .leaf _ => 0
  | .node l r => by
    classical
    let stepCost :=
      match l, r with
      | .leaf u, .leaf v =>
          if D.IsIdentityVertex u ∨ D.IsIdentityVertex v then 0 else D.nodeCost l r
      | .leaf v, _ => if D.IsIdentityVertex v then 0 else D.nodeCost l r
      | _, .leaf v => if D.IsIdentityVertex v then 0 else D.nodeCost l r
      | _, _ => D.nodeCost l r
    exact stepCost + D.execTreeArithOpCount l + D.execTreeArithOpCount r

/-- `execTreeArithOpCount` of a leaf is `0`. -/
@[simp]
theorem execTreeArithOpCount_leaf [Zero F] [One F] (D : HyperTensorNetwork.{u} F) (v : D.V) :
    D.execTreeArithOpCount (.leaf v) = 0 := by rfl

/-- Contracting an identity-matrix leaf on the left adds `0` arithmetic operations. -/
theorem execTreeArithOpCount_node_leaf_id_left [Zero F] [One F] (D : HyperTensorNetwork.{u} F)
    {v : D.V} (hv : D.IsIdentityVertex v) (r : BinTree D.V) :
    D.execTreeArithOpCount (.node (.leaf v) r) = D.execTreeArithOpCount r := by
  classical
  conv_lhs => unfold execTreeArithOpCount
  cases r <;> simp [hv]

/-- Contracting an identity-matrix leaf on the right adds `0` arithmetic operations. -/
theorem execTreeArithOpCount_node_leaf_id_right [Zero F] [One F] (D : HyperTensorNetwork.{u} F)
    (l : BinTree D.V) {v : D.V} (hv : D.IsIdentityVertex v) :
    D.execTreeArithOpCount (.node l (.leaf v)) = D.execTreeArithOpCount l := by
  classical
  conv_lhs => unfold execTreeArithOpCount
  cases l <;> simp [hv]

/-- At a binary node whose children are not identity-matrix leaves, `execTreeArithOpCount` equals
`D.nodeCost l r + D.execTreeArithOpCount l + D.execTreeArithOpCount r`. -/
theorem execTreeArithOpCount_node_of_not_id [Zero F] [One F] (D : HyperTensorNetwork.{u} F)
    {l r : BinTree D.V}
    (hL : ∀ v, l = .leaf v → ¬ D.IsIdentityVertex v)
    (hR : ∀ v, r = .leaf v → ¬ D.IsIdentityVertex v) :
    D.execTreeArithOpCount (.node l r) =
      D.nodeCost l r + D.execTreeArithOpCount l + D.execTreeArithOpCount r := by
  classical
  conv_lhs => unfold execTreeArithOpCount
  cases l with
  | leaf u =>
    cases r with
    | leaf v => simp [hL u rfl, hR v rfl]
    | node _ _ => simp [hL u rfl]
  | node _ _ =>
    cases r with
    | leaf v => simp [hR v rfl]
    | node _ _ => rfl

/-- General upper bound for `execTreeArithOpCount` at a binary node. -/
theorem execTreeArithOpCount_node_le [Zero F] [One F] (D : HyperTensorNetwork.{u} F)
    (l r : BinTree D.V) :
    D.execTreeArithOpCount (.node l r) ≤
      D.nodeCost l r + D.execTreeArithOpCount l + D.execTreeArithOpCount r := by
  classical
  conv_lhs => unfold execTreeArithOpCount
  cases l <;> cases r <;> dsimp only <;> (try split_ifs) <;> omega

/-- `execTreeArithOpCount ≤ execTreeOpCount`. -/
theorem execTreeArithOpCount_le_execTreeOpCount [Zero F] [One F]
    (D : HyperTensorNetwork.{u} F) (t : BinTree D.V) :
    D.execTreeArithOpCount t ≤ D.execTreeOpCount t := by
  classical
  induction t with
  | leaf _ => simp [execTreeArithOpCount, execTreeOpCount]
  | node l r ihl ihr =>
    rw [execTreeOpCount_node]
    exact (execTreeArithOpCount_node_le D l r).trans (by omega)

/-- Predicate indicating whether a subtree contains at least one socket vertex. -/
@[expose] def subtreeHasSocket {V : Type*} (isSocket : V → Prop) (t : BinTree V) : Prop :=
  ∃ v ∈ treeLeaves t, isSocket v

/-- Amortized cost of an internal node combining `l` and `r` (§5.1). -/
noncomputable def nodeAmortizedCost (D : HyperTensorNetwork.{u} F) (isSocket : D.V → Prop)
    (l r : BinTree D.V) : ℕ := by
  classical
  exact
    if subtreeHasSocket isSocket l then
      if subtreeHasSocket isSocket r then
        D.nodeCost l r
      else
        max (D.subVolume (treeFinset (.node l r))) (D.subVolume (treeFinset l))
    else
      if subtreeHasSocket isSocket r then
        max (D.subVolume (treeFinset (.node l r))) (D.subVolume (treeFinset r))
      else
        1

/-- Evaluation of `nodeAmortizedCost` when both children contain a socket. -/
theorem nodeAmortizedCost_both (D : HyperTensorNetwork.{u} F) {isSocket : D.V → Prop}
    {l r : BinTree D.V} (hl : subtreeHasSocket isSocket l) (hr : subtreeHasSocket isSocket r) :
    D.nodeAmortizedCost isSocket l r = D.nodeCost l r := by
  classical
  simp [nodeAmortizedCost, hl, hr]

/-- Evaluation of `nodeAmortizedCost` when only the left child contains a socket. -/
theorem nodeAmortizedCost_left (D : HyperTensorNetwork.{u} F) {isSocket : D.V → Prop}
    {l r : BinTree D.V} (hl : subtreeHasSocket isSocket l) (hr : ¬ subtreeHasSocket isSocket r) :
    D.nodeAmortizedCost isSocket l r =
      max (D.subVolume (treeFinset (.node l r))) (D.subVolume (treeFinset l)) := by
  classical
  simp [nodeAmortizedCost, hl, hr]

/-- Evaluation of `nodeAmortizedCost` when only the right child contains a socket. -/
theorem nodeAmortizedCost_right (D : HyperTensorNetwork.{u} F) {isSocket : D.V → Prop}
    {l r : BinTree D.V} (hl : ¬ subtreeHasSocket isSocket l) (hr : subtreeHasSocket isSocket r) :
    D.nodeAmortizedCost isSocket l r =
      max (D.subVolume (treeFinset (.node l r))) (D.subVolume (treeFinset r)) := by
  classical
  simp [nodeAmortizedCost, hl, hr]

/-- Evaluation of `nodeAmortizedCost` when neither child contains a socket. -/
theorem nodeAmortizedCost_none (D : HyperTensorNetwork.{u} F) {isSocket : D.V → Prop}
    {l r : BinTree D.V} (hl : ¬ subtreeHasSocket isSocket l) (hr : ¬ subtreeHasSocket isSocket r) :
    D.nodeAmortizedCost isSocket l r = 1 := by
  classical
  simp [nodeAmortizedCost, hl, hr]

/-- Amortized cost `a(𝒯_D)` of a binary execution tree (§5.1). -/
noncomputable def execTreeAmortizedCost (D : HyperTensorNetwork.{u} F) (isSocket : D.V → Prop) :
    BinTree D.V → ℕ
  | .leaf _ => 0
  | .node l r =>
      max (D.nodeAmortizedCost isSocket l r)
        (max (D.execTreeAmortizedCost isSocket l) (D.execTreeAmortizedCost isSocket r))

/-- `execTreeAmortizedCost` of a leaf is `0`. -/
@[simp]
theorem execTreeAmortizedCost_leaf (D : HyperTensorNetwork.{u} F) (isSocket : D.V → Prop)
    (v : D.V) :
    D.execTreeAmortizedCost isSocket (.leaf v) = 0 := by
  rw [execTreeAmortizedCost]

/-- `execTreeAmortizedCost` of an internal node. -/
@[simp]
theorem execTreeAmortizedCost_node (D : HyperTensorNetwork.{u} F) (isSocket : D.V → Prop)
    (l r : BinTree D.V) :
    D.execTreeAmortizedCost isSocket (.node l r) =
      max (D.nodeAmortizedCost isSocket l r)
        (max (D.execTreeAmortizedCost isSocket l) (D.execTreeAmortizedCost isSocket r)) := by
  rw [execTreeAmortizedCost]

/-- `subBoundary (W₁ ∪ W₂) ⊆ subBoundary W₁ ∪ subBoundary W₂`. -/
theorem subBoundary_union_subset (D : HyperTensorNetwork.{u} F) (W₁ W₂ : Finset D.V) :
    D.subBoundary (W₁ ∪ W₂) ⊆ D.subBoundary W₁ ∪ D.subBoundary W₂ := by
  intro e he
  simp only [subBoundary, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  rcases he with ⟨⟨v, hv, hinc⟩, hbd⟩
  rcases hv with hv1 | hv2
  · left
    refine ⟨⟨v, hv1, hinc⟩, ?_⟩
    rcases hbd with hb | ⟨u, hu, huinc⟩
    · exact Or.inl hb
    · exact Or.inr ⟨u, fun h => hu (Or.inl h), huinc⟩
  · right
    refine ⟨⟨v, hv2, hinc⟩, ?_⟩
    rcases hbd with hb | ⟨u, hu, huinc⟩
    · exact Or.inl hb
    · exact Or.inr ⟨u, fun h => hu (Or.inr h), huinc⟩

/-- Every node's amortized cost is at most its contraction cost. -/
theorem nodeAmortizedCost_le_nodeCost (D : HyperTensorNetwork.{u} F) (isSocket : D.V → Prop)
    (l r : BinTree D.V) :
    D.nodeAmortizedCost isSocket l r ≤ D.nodeCost l r := by
  classical
  unfold nodeAmortizedCost nodeCost
  have hpos : ∀ e : D.E, 1 ≤ Fintype.card (D.idx e) :=
    fun e => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
  have h1 : 1 ≤ ∏ e ∈ D.subBoundary (treeFinset l) ∪ D.subBoundary (treeFinset r),
      Fintype.card (D.idx e) :=
    Finset.one_le_prod fun e _ => hpos e
  have hL : D.subVolume (treeFinset l) ≤
      ∏ e ∈ D.subBoundary (treeFinset l) ∪ D.subBoundary (treeFinset r),
        Fintype.card (D.idx e) :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left fun e _ _ => hpos e
  have hR : D.subVolume (treeFinset r) ≤
      ∏ e ∈ D.subBoundary (treeFinset l) ∪ D.subBoundary (treeFinset r),
        Fintype.card (D.idx e) :=
    Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_right fun e _ _ => hpos e
  have hLR : D.subVolume (treeFinset (.node l r)) ≤
      ∏ e ∈ D.subBoundary (treeFinset l) ∪ D.subBoundary (treeFinset r),
        Fintype.card (D.idx e) := by
    rw [treeFinset_node]
    exact Finset.prod_le_prod_of_subset_of_one_le (D.subBoundary_union_subset _ _)
      fun e _ _ => hpos e
  split_ifs
  · exact le_rfl
  · exact max_le hLR hL
  · exact max_le hLR hR
  · exact h1

/-- Amortized cost of an execution tree is at most its cost: `a(𝒯_D) ≤ c(𝒯_D)` (§5.1). -/
theorem execTreeAmortizedCost_le_execTreeCost (D : HyperTensorNetwork.{u} F)
    (isSocket : D.V → Prop) (t : BinTree D.V) :
    D.execTreeAmortizedCost isSocket t ≤ D.execTreeCost t := by
  induction t with
  | leaf _ => simp
  | node l r ihl ihr =>
    simp only [execTreeAmortizedCost_node, execTreeCost_node]
    exact max_le_max (D.nodeAmortizedCost_le_nodeCost isSocket l r) (max_le_max ihl ihr)

/-- Every internal node has positive amortized cost (`1 ≤ nodeAmortizedCost`). -/
theorem one_le_nodeAmortizedCost (D : HyperTensorNetwork.{u} F) (isSocket : D.V → Prop)
    (l r : BinTree D.V) :
    1 ≤ D.nodeAmortizedCost isSocket l r := by
  classical
  unfold nodeAmortizedCost nodeCost
  have hpos : ∀ e : D.E, 1 ≤ Fintype.card (D.idx e) :=
    fun e => Nat.succ_le_of_lt (Fintype.card_pos_iff.mpr (D.nonemptyIdx e))
  split_ifs
  · exact Finset.one_le_prod fun e _ => hpos e
  · exact le_trans (Nat.succ_le_of_lt (D.subVolume_pos _)) (le_max_left _ _)
  · exact le_trans (Nat.succ_le_of_lt (D.subVolume_pos _)) (le_max_left _ _)
  · exact le_rfl

/-- Every non-leaf execution tree has `1 ≤ execTreeAmortizedCost`. -/
theorem one_le_execTreeAmortizedCost_of_node (D : HyperTensorNetwork.{u} F)
    (isSocket : D.V → Prop) (l r : BinTree D.V) :
    1 ≤ D.execTreeAmortizedCost isSocket (.node l r) :=
  le_trans (D.one_le_nodeAmortizedCost isSocket l r) (le_max_left _ _)

end HyperTensorNetwork

end Papers.toc_v018a016
