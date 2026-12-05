module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Břetislav Šopík, Tomáš Strenáčik, "Tree
   edit distance for hierarchical data compatible with HMIL paradigm", arXiv:2208.00782,
   https://arxiv.org/abs/2208.00782. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Rooted Labeled Trees, Cost Functions, and HMIL Tree Equivalence

Core definitions for the formalization of Šopík and Strenáčik, *"Tree edit distance for
hierarchical data compatible with HMIL paradigm"* (`arXiv:2208.00782`, Sections 2–3).

## Main definitions

- `DataType`, `NodeType`, `JsonValue`, `NodeLabel`, `Compatible`: JSON elementary data types,
  RLT node types (`Bag`, `Object`, `Value`), node labels, and type compatibility (including the
  empty node `none` representing `λ`).
- `CostFunction`, `CostFunction.IsStrict`, `unitCost`, `IntCostFunction`: node-level metric cost
  functions `γ` (Section 3.3, equations (1)–(4)).
- `RawRLT`, `RawRLT.IsValid`, `RLT`: concrete Rooted Labeled Trees with unique Object edge labels,
  node position sets `positions`, and node/edge accessors (`ν`, `l`, `τ`, `χ`, `κ`, `π`).
- `RawRLT.Equiv`, `RLTEquiv`, `OptRLTEquiv`, `HMILTree`: equivalence of concrete RLTs up to
  reordering of Bag children and Object key-value entries, and its quotient `HMILTree`.

## Main results

- `CostFunction.cost_nonneg`: non-negativity of `γ` derived from equations (1)–(3) (Section 3.3).
- `RLT.card_childrenAt_eq_card_childEdgeLabelsAt`, `RLT.childEdgeLabelsAt_eq_empty_of_bag`,
  `RLT.jsonLabelAt_eq_null_of_inner`, `RLT.childrenAt_eq_empty_of_value`: the four structural
  invariants of HMIL-mapped RLTs (Section 3.1).
- `rltEquiv_equivalence`: `RLTEquiv` is an equivalence relation.
-/

public section

namespace Papers.arxiv_2208_00782

universe u

section CoreTypes

/-- Elementary JSON data types: `null`, `Boolean`, `String`, and `Number` (Section 2.1.1). -/
inductive DataType : Type
  | null
  | boolean
  | string
  | number
  deriving DecidableEq, Repr

/-- Node types in a Rooted Labeled Tree: `Bag`, `Object`, and `Value` (Section 3.1). -/
inductive NodeType : Type
  | bag
  | object
  | value
  deriving DecidableEq, Repr

/-- Elementary JSON values, parameterized by the numeric carrier `Num` (Section 2.1.1). -/
inductive JsonValue (Num : Type u) : Type u
  | null : JsonValue Num
  | boolean (b : Bool) : JsonValue Num
  | string (s : String) : JsonValue Num
  | number (x : Num) : JsonValue Num
  deriving DecidableEq

/-- The elementary data type `τ` of a JSON value (Section 3.1). -/
@[expose] def JsonValue.dataType {Num : Type u} : JsonValue Num → DataType
  | .null => .null
  | .boolean _ => .boolean
  | .string _ => .string
  | .number _ => .number

/-- `dataType` of `JsonValue.null`. -/
@[simp] theorem JsonValue.dataType_null {Num : Type u} :
    (JsonValue.null : JsonValue Num).dataType = .null := rfl

/-- `dataType` of `JsonValue.boolean`. -/
@[simp] theorem JsonValue.dataType_boolean {Num : Type u} (b : Bool) :
    (JsonValue.boolean b : JsonValue Num).dataType = .boolean := rfl

/-- `dataType` of `JsonValue.string`. -/
@[simp] theorem JsonValue.dataType_string {Num : Type u} (s : String) :
    (JsonValue.string s : JsonValue Num).dataType = .string := rfl

/-- `dataType` of `JsonValue.number`. -/
@[simp] theorem JsonValue.dataType_number {Num : Type u} (x : Num) :
    (JsonValue.number x).dataType = .number := rfl

/-- Node label pairing node type `ν` with its value (inner nodes carry implicit `null`). -/
inductive NodeLabel (Num : Type u) : Type u
  | bag : NodeLabel Num
  | object : NodeLabel Num
  | value (val : JsonValue Num) : NodeLabel Num
  deriving DecidableEq

/-- Node type `ν` of a node label (Section 3.1). -/
@[expose] def NodeLabel.nodeType {Num : Type u} : NodeLabel Num → NodeType
  | .bag => .bag
  | .object => .object
  | .value _ => .value

/-- `nodeType` of `NodeLabel.bag`. -/
@[simp] theorem NodeLabel.nodeType_bag {Num : Type u} :
    (NodeLabel.bag : NodeLabel Num).nodeType = .bag := rfl

/-- `nodeType` of `NodeLabel.object`. -/
@[simp] theorem NodeLabel.nodeType_object {Num : Type u} :
    (NodeLabel.object : NodeLabel Num).nodeType = .object := rfl

/-- `nodeType` of `NodeLabel.value`. -/
@[simp] theorem NodeLabel.nodeType_value {Num : Type u} (v : JsonValue Num) :
    (NodeLabel.value v).nodeType = .value := rfl

/-- Underlying JSON label `l` of a node (`null` for inner nodes `Bag` and `Object`). -/
@[expose] def NodeLabel.jsonLabel {Num : Type u} : NodeLabel Num → JsonValue Num
  | .bag => .null
  | .object => .null
  | .value v => v

/-- `jsonLabel` of `NodeLabel.bag`. -/
@[simp] theorem NodeLabel.jsonLabel_bag {Num : Type u} :
    (NodeLabel.bag : NodeLabel Num).jsonLabel = .null := rfl

/-- `jsonLabel` of `NodeLabel.object`. -/
@[simp] theorem NodeLabel.jsonLabel_object {Num : Type u} :
    (NodeLabel.object : NodeLabel Num).jsonLabel = .null := rfl

/-- `jsonLabel` of `NodeLabel.value`. -/
@[simp] theorem NodeLabel.jsonLabel_value {Num : Type u} (v : JsonValue Num) :
    (NodeLabel.value v).jsonLabel = v := rfl

/-- Data type `τ` of the label of a node (Section 3.1). -/
@[expose] def NodeLabel.dataType {Num : Type u} (u : NodeLabel Num) : DataType :=
  u.jsonLabel.dataType

/-- `dataType` of `NodeLabel.bag`. -/
@[simp] theorem NodeLabel.dataType_bag {Num : Type u} :
    (NodeLabel.bag : NodeLabel Num).dataType = .null := rfl

/-- `dataType` of `NodeLabel.object`. -/
@[simp] theorem NodeLabel.dataType_object {Num : Type u} :
    (NodeLabel.object : NodeLabel Num).dataType = .null := rfl

/-- `dataType` of `NodeLabel.value`. -/
@[simp] theorem NodeLabel.dataType_value {Num : Type u} (v : JsonValue Num) :
    (NodeLabel.value v).dataType = v.dataType := rfl

/-- Two extended node labels (where `none` represents the non-existing node `λ`) are compatible
when either is `λ` or both share the same node type `ν` and data type `τ` (Section 3.3). -/
@[expose] def Compatible {Num : Type u} :
    Option (NodeLabel Num) → Option (NodeLabel Num) → Prop
  | none, _ => True
  | _, none => True
  | some u, some v => u.nodeType = v.nodeType ∧ u.dataType = v.dataType

/-- Compatibility is reflexive. -/
@[simp] theorem compatible_refl {Num : Type u} (x : Option (NodeLabel Num)) : Compatible x x := by
  cases x with
  | none => trivial
  | some u => exact ⟨rfl, rfl⟩

/-- Compatibility is symmetric. -/
theorem compatible_symm {Num : Type u} {x y : Option (NodeLabel Num)}
    (h : Compatible x y) : Compatible y x := by
  cases x <;> cases y <;> simp_all [Compatible]

/-- Compatibility with `none` on the left always holds. -/
@[simp] theorem compatible_none_left {Num : Type u} (x : Option (NodeLabel Num)) :
    Compatible none x := by
  cases x <;> trivial

/-- Compatibility with `none` on the right always holds. -/
@[simp] theorem compatible_none_right {Num : Type u} (x : Option (NodeLabel Num)) :
    Compatible x none := by
  cases x <;> trivial

/-- Characterization of compatibility on two existing node labels. -/
theorem compatible_some_iff {Num : Type u} (u v : NodeLabel Num) :
    Compatible (some u) (some v) ↔ u.nodeType = v.nodeType ∧ u.dataType = v.dataType :=
  Iff.rfl

/-- Two Value node labels are compatible iff they have the same elementary data type `τ`. -/
theorem compatible_value_value_iff {Num : Type u} (v₁ v₂ : JsonValue Num) :
    Compatible (some (.value v₁)) (some (.value v₂)) ↔ v₁.dataType = v₂.dataType := by
  simp [compatible_some_iff]

/-- Two Bag node labels are equal. -/
theorem NodeLabel.eq_of_nodeType_eq_bag {Num : Type u} {u v : NodeLabel Num}
    (hu : u.nodeType = .bag) (hv : v.nodeType = .bag) : u = v := by
  cases u <;> cases v <;> simp_all [NodeLabel.nodeType]

/-- Two Object node labels are equal. -/
theorem NodeLabel.eq_of_nodeType_eq_object {Num : Type u} {u v : NodeLabel Num}
    (hu : u.nodeType = .object) (hv : v.nodeType = .object) : u = v := by
  cases u <;> cases v <;> simp_all [NodeLabel.nodeType]

end CoreTypes

section CostFunctions

/-- Node-level edit cost function `γ` on compatible nodes including the non-existing node `λ`
(`none`), satisfying identity of indiscernibles on identical nodes, symmetry, and the triangle
inequality (Section 3.3, equations (1)–(3)). -/
@[ext]
structure CostFunction (Num : Type u) where
  /-- Cost `γ(x, y)` of transforming extended node label `x` to `y`. -/
  cost : Option (NodeLabel Num) → Option (NodeLabel Num) → ℝ
  /-- Equation (1): `γ(v, v) = 0`. -/
  cost_self : ∀ x, cost x x = 0
  /-- Equation (2): `γ(v₁, v₂) = γ(v₂, v₁)` for compatible nodes. -/
  cost_symm : ∀ x y, Compatible x y → cost x y = cost y x
  /-- Equation (3): `γ(v₁, v₂) ≤ γ(v₁, v₃) + γ(v₃, v₂)` for pairwise compatible nodes. -/
  cost_triangle : ∀ x y z, Compatible x y → Compatible x z → Compatible z y →
    cost x y ≤ cost x z + cost z y

/-- Equation (4) of Section 3.3: non-negativity `γ(v₁, v₂) ≥ 0` follows from equations (1)–(3). -/
theorem CostFunction.cost_nonneg {Num : Type u} (γ : CostFunction Num)
    {x y : Option (NodeLabel Num)} (h : Compatible x y) : 0 ≤ γ.cost x y := by
  have htri := γ.cost_triangle x x y (compatible_refl x) h (compatible_symm h)
  rw [γ.cost_self x, γ.cost_symm y x (compatible_symm h)] at htri
  linarith

/-- Deletion cost `γ(v, λ)` of a node label `u`. -/
@[expose] def CostFunction.delCost {Num : Type u} (γ : CostFunction Num) (u : NodeLabel Num) : ℝ :=
  γ.cost (some u) none

/-- Insertion cost `γ(λ, v)` of a node label `u`. -/
@[expose] def CostFunction.insCost {Num : Type u} (γ : CostFunction Num) (u : NodeLabel Num) : ℝ :=
  γ.cost none (some u)

/-- Deletion cost expressed via the underlying extended cost function `γ.cost`. -/
theorem CostFunction.delCost_eq_cost {Num : Type u} (γ : CostFunction Num) (u : NodeLabel Num) :
    γ.delCost u = γ.cost (some u) none := rfl

/-- Insertion cost expressed via the underlying extended cost function `γ.cost`. -/
theorem CostFunction.insCost_eq_cost {Num : Type u} (γ : CostFunction Num) (u : NodeLabel Num) :
    γ.insCost u = γ.cost none (some u) := rfl

/-- Deletion cost equals insertion cost by symmetry of `γ`. -/
theorem CostFunction.delCost_eq_insCost {Num : Type u} (γ : CostFunction Num)
    (u : NodeLabel Num) : γ.delCost u = γ.insCost u :=
  γ.cost_symm (some u) none (compatible_none_right _)

/-- Deletion cost is non-negative. -/
theorem CostFunction.delCost_nonneg {Num : Type u} (γ : CostFunction Num)
    (u : NodeLabel Num) : 0 ≤ γ.delCost u :=
  γ.cost_nonneg (compatible_none_right _)

/-- Insertion cost is non-negative. -/
theorem CostFunction.insCost_nonneg {Num : Type u} (γ : CostFunction Num)
    (u : NodeLabel Num) : 0 ≤ γ.insCost u :=
  γ.cost_nonneg (compatible_none_left _)

/-- Relabeling two compatible nodes never costs more than deleting one and inserting the other. -/
theorem CostFunction.cost_le_delCost_add_insCost {Num : Type u} (γ : CostFunction Num)
    {u v : NodeLabel Num} (h : Compatible (some u) (some v)) :
    γ.cost (some u) (some v) ≤ γ.delCost u + γ.insCost v :=
  γ.cost_triangle (some u) (some v) none h (compatible_none_right _) (compatible_none_left _)

/-- Strict metric condition on `γ`: zero cost on compatible extended labels forces equality. -/
@[expose] def CostFunction.IsStrict {Num : Type u} (γ : CostFunction Num) : Prop :=
  ∀ x y, Compatible x y → γ.cost x y = 0 → x = y

/-- Under a strict cost function, deleting any existing node has strictly positive cost. -/
theorem CostFunction.IsStrict.delCost_pos {Num : Type u} {γ : CostFunction Num}
    (hγ : γ.IsStrict) (u : NodeLabel Num) : 0 < γ.delCost u := by
  refine lt_of_le_of_ne (γ.delCost_nonneg u) fun h ↦ ?_
  have heq := hγ (some u) none (compatible_none_right _) h.symm
  cases heq

/-- Under a strict cost function, inserting any existing node has strictly positive cost. -/
theorem CostFunction.IsStrict.insCost_pos {Num : Type u} {γ : CostFunction Num}
    (hγ : γ.IsStrict) (u : NodeLabel Num) : 0 < γ.insCost u := by
  rw [← γ.delCost_eq_insCost]
  exact hγ.delCost_pos u

/-- Unit metric cost function (`γ(u, v) = 1` for `u ≠ v`, `0` for `u = v`), as used in Appendix A
of `arXiv:2208.00782`. -/
noncomputable def unitCost (Num : Type u) : CostFunction Num where
  cost x y := by
    classical
    exact if x = y then 0 else 1
  cost_self x := by
    classical
    simp
  cost_symm x y _ := by
    classical
    by_cases h : x = y
    · subst h; simp
    · have h' : y ≠ x := Ne.symm h
      simp [h, h']
  cost_triangle x y z _ _ _ := by
    classical
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp
      · have hzx : z ≠ x := Ne.symm hxz
        simp [hxz, hzx]
    · by_cases hxz : x = z
      · subst hxz
        simp [hxy]
      · by_cases hzy : z = y
        · subst hzy
          simp [hxy]
        · simp [hxy, hxz, hzy]

/-- The unit cost function is `0` on equal labels. -/
@[simp] theorem unitCost_self {Num : Type u} (x : Option (NodeLabel Num)) :
    (unitCost Num).cost x x = 0 :=
  (unitCost Num).cost_self x

/-- The unit cost function is `1` on distinct labels. -/
theorem unitCost_ne {Num : Type u} {x y : Option (NodeLabel Num)} (h : x ≠ y) :
    (unitCost Num).cost x y = 1 := by
  classical
  simp [unitCost, h]

/-- The unit cost function satisfies strict identity of indiscernibles. -/
theorem unitCost_isStrict (Num : Type u) : (unitCost Num).IsStrict := by
  intro x y _ h
  by_contra hne
  have h1 := unitCost_ne hne
  linarith

/-- Integer-valued edit cost function, enabling exact polynomial-time evaluation of the Bag
assignment subproblem via the Hungarian algorithm (Section 4). -/
@[ext]
structure IntCostFunction (Num : Type u) where
  /-- Integer cost `γ(x, y)` of transforming extended node label `x` to `y`. -/
  cost : Option (NodeLabel Num) → Option (NodeLabel Num) → ℤ
  /-- Identity of indiscernibles on identical nodes. -/
  cost_self : ∀ x, cost x x = 0
  /-- Symmetry on compatible nodes. -/
  cost_symm : ∀ x y, Compatible x y → cost x y = cost y x
  /-- Triangle inequality on pairwise compatible nodes. -/
  cost_triangle : ∀ x y z, Compatible x y → Compatible x z → Compatible z y →
    cost x y ≤ cost x z + cost z y

/-- Cast an integer-valued cost function to a real-valued `CostFunction`. -/
def IntCostFunction.toReal {Num : Type u} (γ : IntCostFunction Num) : CostFunction Num where
  cost x y := (γ.cost x y : ℝ)
  cost_self x := by exact_mod_cast γ.cost_self x
  cost_symm x y h := by exact_mod_cast γ.cost_symm x y h
  cost_triangle x y z hxy hxz hzy := by exact_mod_cast γ.cost_triangle x y z hxy hxz hzy

/-- Coercion of `IntCostFunction.toReal` evaluates as integer-to-real cast. -/
@[simp] theorem IntCostFunction.toReal_cost {Num : Type u} (γ : IntCostFunction Num)
    (x y : Option (NodeLabel Num)) : γ.toReal.cost x y = (γ.cost x y : ℝ) := by
  simp [IntCostFunction.toReal]

/-- Computable integer unit cost function (`1` for distinct labels, `0` for equal labels). -/
def intUnitCost (Num : Type u) [DecidableEq Num] : IntCostFunction Num where
  cost x y := if x = y then 0 else 1
  cost_self x := by simp
  cost_symm x y _ := by
    by_cases h : x = y
    · subst h; simp
    · simp [h, Ne.symm h]
  cost_triangle x y z _ _ _ := by
    by_cases hxy : x = y
    · subst hxy
      by_cases hxz : x = z
      · subst hxz; simp
      · have hzx : z ≠ x := Ne.symm hxz
        simp [hxz, hzx]
    · by_cases hxz : x = z
      · subst hxz; simp [hxy]
      · by_cases hzy : z = y
        · subst hzy; simp [hxy]
        · simp [hxy, hxz, hzy]

/-- Casting `intUnitCost` to `ℝ` agrees with `unitCost`. -/
theorem intUnitCost_toReal {Num : Type u} [DecidableEq Num] :
    (intUnitCost Num).toReal = unitCost Num := by
  ext x y
  by_cases h : x = y
  · subst h; simp [intUnitCost]
  · simp [intUnitCost, h, unitCost_ne h]

end CostFunctions

section RawRLTDefs

/-- Unvalidated concrete Rooted Labeled Tree (RLT) whose Object nodes store key-child pairs and
whose Bag nodes store child lists (Section 3.1). -/
inductive RawRLT (Num : Type u) : Type u
  | value (val : JsonValue Num) : RawRLT Num
  | object (children : List (String × RawRLT Num)) : RawRLT Num
  | bag (children : List (RawRLT Num)) : RawRLT Num

/-- Structural validity of a `RawRLT`: every Object node has mutually unique edge labels
(Section 3.1). -/
inductive RawRLT.IsValid {Num : Type u} : RawRLT Num → Prop
  | value (val : JsonValue Num) : RawRLT.IsValid (.value val)
  | object (cs : List (String × RawRLT Num))
      (hnd : (cs.map Prod.fst).Nodup)
      (hcs : ∀ p ∈ cs, p.2.IsValid) : RawRLT.IsValid (.object cs)
  | bag (cs : List (RawRLT Num))
      (hcs : ∀ c ∈ cs, c.IsValid) : RawRLT.IsValid (.bag cs)

/-- Root node label of a `RawRLT`. -/
@[expose] def RawRLT.rootLabel {Num : Type u} : RawRLT Num → NodeLabel Num
  | .value val => .value val
  | .object _ => .object
  | .bag _ => .bag

/-- Root node type `ν(ρ(T))` of a `RawRLT`. -/
@[expose] def RawRLT.rootType {Num : Type u} (T : RawRLT Num) : NodeType :=
  T.rootLabel.nodeType

/-- Root data type `τ(ρ(T))` of a `RawRLT`. -/
@[expose] def RawRLT.rootDataType {Num : Type u} (T : RawRLT Num) : DataType :=
  T.rootLabel.dataType

/-- `rootLabel` of a Value `RawRLT`. -/
@[simp] theorem RawRLT.rootLabel_value {Num : Type u} (v : JsonValue Num) :
    (RawRLT.value v).rootLabel = .value v := rfl

/-- `rootLabel` of an Object `RawRLT`. -/
@[simp] theorem RawRLT.rootLabel_object {Num : Type u} (cs : List (String × RawRLT Num)) :
    (RawRLT.object cs).rootLabel = .object := rfl

/-- `rootLabel` of a Bag `RawRLT`. -/
@[simp] theorem RawRLT.rootLabel_bag {Num : Type u} (cs : List (RawRLT Num)) :
    (RawRLT.bag cs).rootLabel = .bag := rfl

/-- `rootType` of a Value `RawRLT`. -/
@[simp] theorem RawRLT.rootType_value {Num : Type u} (v : JsonValue Num) :
    (RawRLT.value v).rootType = .value := rfl

/-- `rootType` of an Object `RawRLT`. -/
@[simp] theorem RawRLT.rootType_object {Num : Type u} (cs : List (String × RawRLT Num)) :
    (RawRLT.object cs).rootType = .object := rfl

/-- `rootType` of a Bag `RawRLT`. -/
@[simp] theorem RawRLT.rootType_bag {Num : Type u} (cs : List (RawRLT Num)) :
    (RawRLT.bag cs).rootType = .bag := rfl

/-- `rootDataType` of a Value `RawRLT`. -/
@[simp] theorem RawRLT.rootDataType_value {Num : Type u} (v : JsonValue Num) :
    (RawRLT.value v).rootDataType = v.dataType := rfl

/-- `rootDataType` of an Object `RawRLT`. -/
@[simp] theorem RawRLT.rootDataType_object {Num : Type u} (cs : List (String × RawRLT Num)) :
    (RawRLT.object cs).rootDataType = .null := rfl

/-- `rootDataType` of a Bag `RawRLT`. -/
@[simp] theorem RawRLT.rootDataType_bag {Num : Type u} (cs : List (RawRLT Num)) :
    (RawRLT.bag cs).rootDataType = .null := rfl

/-- Predicate indicating that a `RawRLT` is a single leaf node (`χ(ρ(T)) = ∅`). -/
@[expose] def RawRLT.isLeaf {Num : Type u} : RawRLT Num → Prop
  | .value _ => True
  | .object cs => cs = []
  | .bag cs => cs = []

mutual

/-- Total number of nodes in a `RawRLT`. -/
@[expose] def RawRLT.size {Num : Type u} : RawRLT Num → ℕ
  | .value _ => 1
  | .object cs => 1 + objListSize cs
  | .bag cs => 1 + bagListSize cs

/-- Sum of node counts of Object key-child entries. -/
@[expose] def objListSize {Num : Type u} : List (String × RawRLT Num) → ℕ
  | [] => 0
  | (_, c) :: cs => c.size + objListSize cs

/-- Sum of node counts of Bag child trees. -/
@[expose] def bagListSize {Num : Type u} : List (RawRLT Num) → ℕ
  | [] => 0
  | c :: cs => c.size + bagListSize cs

end

/-- Every `RawRLT` has size at least `1`. -/
theorem RawRLT.size_pos {Num : Type u} (T : RawRLT Num) : 0 < T.size := by
  cases T <;> simp [RawRLT.size]

private theorem le_objListSize_of_mem {Num : Type u} {cs : List (String × RawRLT Num)}
    {p : String × RawRLT Num} (hp : p ∈ cs) : p.2.size ≤ objListSize cs := by
  induction cs with
  | nil => cases hp
  | cons hd tl ih =>
    rcases List.mem_cons.mp hp with rfl | htl
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)

private theorem le_bagListSize_of_mem {Num : Type u} {cs : List (RawRLT Num)}
    {c : RawRLT Num} (hc : c ∈ cs) : c.size ≤ bagListSize cs := by
  induction cs with
  | nil => cases hc
  | cons hd tl ih =>
    rcases List.mem_cons.mp hc with rfl | htl
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih htl) (Nat.le_add_left _ _)

/-- Every child of an Object node has strictly smaller size. -/
theorem RawRLT.size_lt_object {Num : Type u} {cs : List (String × RawRLT Num)}
    {p : String × RawRLT Num} (hp : p ∈ cs) : p.2.size < (RawRLT.object cs).size := by
  have hle := le_objListSize_of_mem hp
  simp only [RawRLT.size]
  omega

/-- Every child of a Bag node has strictly smaller size. -/
theorem RawRLT.size_lt_bag {Num : Type u} {cs : List (RawRLT Num)}
    {c : RawRLT Num} (hc : c ∈ cs) : c.size < (RawRLT.bag cs).size := by
  have hle := le_bagListSize_of_mem hc
  simp only [RawRLT.size]
  omega

mutual

/-- Set of valid root-to-node index paths (node identities) in a `RawRLT`. -/
@[expose] def RawRLT.positions {Num : Type u} : RawRLT Num → Finset (List ℕ)
  | .value _ => {[]}
  | .object cs => insert [] (objChildPositions 0 cs)
  | .bag cs => insert [] (bagChildPositions 0 cs)

/-- Indexed child positions for Object key-child entries. -/
@[expose] def objChildPositions {Num : Type u} :
    ℕ → List (String × RawRLT Num) → Finset (List ℕ)
  | _, [] => ∅
  | idx, (_, c) :: cs => (c.positions.image (idx :: ·)) ∪ objChildPositions (idx + 1) cs

/-- Indexed child positions for Bag child trees. -/
@[expose] def bagChildPositions {Num : Type u} : ℕ → List (RawRLT Num) → Finset (List ℕ)
  | _, [] => ∅
  | idx, c :: cs => (c.positions.image (idx :: ·)) ∪ bagChildPositions (idx + 1) cs

end

/-- Characterization of membership in `objChildPositions`. -/
theorem mem_objChildPositions_iff {Num : Type u} :
    ∀ (base : ℕ) (cs : List (String × RawRLT Num)) (p : List ℕ),
      p ∈ objChildPositions base cs ↔
        ∃ (i : ℕ) (hi : i < cs.length) (q : List ℕ),
          p = (base + i) :: q ∧ q ∈ (cs[i]).2.positions
  | _, [], _ => by simp [objChildPositions]
  | base, (_, c) :: cs, p => by
    rw [objChildPositions, Finset.mem_union, Finset.mem_image, mem_objChildPositions_iff]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨i, hi, q, rfl, hq⟩)
      · exact ⟨0, Nat.zero_lt_succ _, q, by simp, hq⟩
      · refine ⟨i + 1, Nat.succ_lt_succ hi, q, ?_, hq⟩
        simp [Nat.add_assoc, Nat.add_comm 1 i]
    · rintro ⟨i, hi, q, rfl, hq⟩
      cases i with
      | zero => exact Or.inl ⟨q, hq, by simp⟩
      | succ j =>
        refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, q, ?_, hq⟩
        simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- Characterization of membership in `bagChildPositions`. -/
theorem mem_bagChildPositions_iff {Num : Type u} :
    ∀ (base : ℕ) (cs : List (RawRLT Num)) (p : List ℕ),
      p ∈ bagChildPositions base cs ↔
        ∃ (i : ℕ) (hi : i < cs.length) (q : List ℕ),
          p = (base + i) :: q ∧ q ∈ cs[i].positions
  | _, [], _ => by simp [bagChildPositions]
  | base, c :: cs, p => by
    rw [bagChildPositions, Finset.mem_union, Finset.mem_image, mem_bagChildPositions_iff]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨i, hi, q, rfl, hq⟩)
      · exact ⟨0, Nat.zero_lt_succ _, q, by simp, hq⟩
      · refine ⟨i + 1, Nat.succ_lt_succ hi, q, ?_, hq⟩
        simp [Nat.add_assoc, Nat.add_comm 1 i]
    · rintro ⟨i, hi, q, rfl, hq⟩
      cases i with
      | zero => exact Or.inl ⟨q, hq, by simp⟩
      | succ j =>
        refine Or.inr ⟨j, Nat.lt_of_succ_lt_succ hi, q, ?_, hq⟩
        simp [Nat.add_assoc, Nat.add_comm 1 j]

/-- The root path `[]` belongs to `T.positions` for every `RawRLT`. -/
@[simp] theorem RawRLT.nil_mem_positions {Num : Type u} (T : RawRLT Num) :
    [] ∈ T.positions := by
  cases T <;> simp [RawRLT.positions]

/-- Membership in `(RawRLT.value val).positions`. -/
@[simp] theorem RawRLT.mem_positions_value {Num : Type u} (val : JsonValue Num) (p : List ℕ) :
    p ∈ (RawRLT.value val).positions ↔ p = [] := by
  simp [RawRLT.positions]

/-- Membership of a non-empty path in `(RawRLT.object cs).positions`. -/
theorem RawRLT.cons_mem_positions_object {Num : Type u} (cs : List (String × RawRLT Num))
    (i : ℕ) (q : List ℕ) :
    (i :: q) ∈ (RawRLT.object cs).positions ↔ ∃ hi : i < cs.length, q ∈ (cs[i]).2.positions := by
  simp only [RawRLT.positions, Finset.mem_insert, List.cons_ne_nil, false_or,
    mem_objChildPositions_iff, Nat.zero_add]
  constructor
  · rintro ⟨j, hj, r, heq, hr⟩
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨hj, hr⟩
  · rintro ⟨hi, hq⟩
    exact ⟨i, hi, q, rfl, hq⟩

/-- Membership of a non-empty path in `(RawRLT.bag cs).positions`. -/
theorem RawRLT.cons_mem_positions_bag {Num : Type u} (cs : List (RawRLT Num))
    (i : ℕ) (q : List ℕ) :
    (i :: q) ∈ (RawRLT.bag cs).positions ↔ ∃ hi : i < cs.length, q ∈ cs[i].positions := by
  simp only [RawRLT.positions, Finset.mem_insert, List.cons_ne_nil, false_or,
    mem_bagChildPositions_iff, Nat.zero_add]
  constructor
  · rintro ⟨j, hj, r, heq, hr⟩
    injection heq with h1 h2
    subst h1; subst h2
    exact ⟨hj, hr⟩
  · rintro ⟨hi, hq⟩
    exact ⟨i, hi, q, rfl, hq⟩

/-- Subtree rooted at path `p` in `T`, or `none` if `p` is not a valid position. -/
@[expose] def RawRLT.subtreeAt {Num : Type u} : RawRLT Num → List ℕ → Option (RawRLT Num)
  | T, [] => some T
  | .value _, _ :: _ => none
  | .object cs, i :: q =>
    match cs[i]? with
    | some (_, c) => c.subtreeAt q
    | none => none
  | .bag cs, i :: q =>
    match cs[i]? with
    | some c => c.subtreeAt q
    | none => none

/-- `subtreeAt` at the root `[]` returns `some T`. -/
@[simp] theorem RawRLT.subtreeAt_nil {Num : Type u} (T : RawRLT Num) :
    T.subtreeAt [] = some T := by
  cases T <;> rfl

/-- `subtreeAt` at a non-empty path in an Object node. -/
theorem RawRLT.subtreeAt_object_cons {Num : Type u} (cs : List (String × RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.object cs).subtreeAt (i :: q) = (cs[i]).2.subtreeAt q := by
  simp [RawRLT.subtreeAt, hi]

/-- `subtreeAt` at a non-empty path in a Bag node. -/
theorem RawRLT.subtreeAt_bag_cons {Num : Type u} (cs : List (RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.bag cs).subtreeAt (i :: q) = cs[i].subtreeAt q := by
  simp [RawRLT.subtreeAt, hi]

/-- A path belongs to `T.positions` iff `T.subtreeAt p` is `some`. -/
theorem RawRLT.subtreeAt_isSome_iff {Num : Type u} (T : RawRLT Num) (p : List ℕ) :
    (T.subtreeAt p).isSome ↔ p ∈ T.positions := by
  induction p generalizing T with
  | nil => simp
  | cons i q ih =>
    cases T with
    | value v => simp [RawRLT.subtreeAt]
    | object cs =>
      rw [RawRLT.cons_mem_positions_object]
      by_cases hi : i < cs.length
      · simp [RawRLT.subtreeAt, hi, ih]
      · simp [RawRLT.subtreeAt, hi]
    | bag cs =>
      rw [RawRLT.cons_mem_positions_bag]
      by_cases hi : i < cs.length
      · simp [RawRLT.subtreeAt, hi, ih]
      · simp [RawRLT.subtreeAt, hi]

/-- Valid positions are closed under taking the parent `p.dropLast`. -/
theorem RawRLT.dropLast_mem_positions {Num : Type u} {T : RawRLT Num} {p : List ℕ}
    (hp : p ∈ T.positions) : p.dropLast ∈ T.positions := by
  induction p generalizing T with
  | nil => simp
  | cons i q ih =>
    cases q with
    | nil => simp
    | cons j r =>
      cases T with
      | value v => simp at hp
      | object cs =>
        rw [RawRLT.cons_mem_positions_object] at hp
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j r), RawRLT.cons_mem_positions_object]
        obtain ⟨hi, hq⟩ := hp
        exact ⟨hi, ih hq⟩
      | bag cs =>
        rw [RawRLT.cons_mem_positions_bag] at hp
        rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil j r), RawRLT.cons_mem_positions_bag]
        obtain ⟨hi, hq⟩ := hp
        exact ⟨hi, ih hq⟩

/-- Every valid subtree of a valid `RawRLT` is itself valid. -/
theorem RawRLT.isValid_of_subtreeAt {Num : Type u} {T S : RawRLT Num} {p : List ℕ}
    (hT : T.IsValid) (hS : T.subtreeAt p = some S) : S.IsValid := by
  induction p generalizing T with
  | nil =>
    rw [RawRLT.subtreeAt_nil] at hS
    injection hS with h
    exact h ▸ hT
  | cons i q ih =>
    cases hT with
    | value v => simp [RawRLT.subtreeAt] at hS
    | object cs hnd hcs =>
      by_cases hi : i < cs.length
      · rw [RawRLT.subtreeAt_object_cons cs hi] at hS
        exact ih (hcs _ (List.getElem_mem hi)) hS
      · simp [RawRLT.subtreeAt, hi] at hS
    | bag cs hcs =>
      by_cases hi : i < cs.length
      · rw [RawRLT.subtreeAt_bag_cons cs hi] at hS
        exact ih (hcs _ (List.getElem_mem hi)) hS
      · simp [RawRLT.subtreeAt, hi] at hS

/-- Node label at position `p` in `T`, returning `none` if `p` is invalid. -/
@[expose] def RawRLT.nodeLabelAt {Num : Type u} (T : RawRLT Num) (p : List ℕ) :
    Option (NodeLabel Num) :=
  (T.subtreeAt p).map RawRLT.rootLabel

/-- Node type `ν(v)` at position `p` in `T`. -/
@[expose] def RawRLT.nodeTypeAt {Num : Type u} (T : RawRLT Num) (p : List ℕ) : Option NodeType :=
  (T.nodeLabelAt p).map NodeLabel.nodeType

/-- JSON label `l(v)` at position `p` in `T`. -/
@[expose] def RawRLT.jsonLabelAt {Num : Type u} (T : RawRLT Num) (p : List ℕ) :
    Option (JsonValue Num) :=
  (T.nodeLabelAt p).map NodeLabel.jsonLabel

/-- Data type `τ(v)` at position `p` in `T`. -/
@[expose] def RawRLT.dataTypeAt {Num : Type u} (T : RawRLT Num) (p : List ℕ) : Option DataType :=
  (T.nodeLabelAt p).map NodeLabel.dataType

/-- `positions` of a Value `RawRLT` is the singleton `{[]}`. -/
theorem RawRLT.positions_value {Num : Type u} (v : JsonValue Num) :
    (RawRLT.value v).positions = {[]} := rfl

/-- `positions` of an Object `RawRLT` splits into the root `[]` and child positions. -/
theorem RawRLT.positions_object {Num : Type u} (cs : List (String × RawRLT Num)) :
    (RawRLT.object cs).positions = insert [] (objChildPositions 0 cs) := rfl

/-- `positions` of a Bag `RawRLT` splits into the root `[]` and child positions. -/
theorem RawRLT.positions_bag {Num : Type u} (cs : List (RawRLT Num)) :
    (RawRLT.bag cs).positions = insert [] (bagChildPositions 0 cs) := rfl

/-- Node label at the root position `[]`. -/
@[simp] theorem RawRLT.nodeLabelAt_nil {Num : Type u} (T : RawRLT Num) :
    T.nodeLabelAt [] = some T.rootLabel := rfl

/-- Node label at child path `i :: q` of an Object node. -/
theorem RawRLT.nodeLabelAt_object_cons {Num : Type u} (cs : List (String × RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.object cs).nodeLabelAt (i :: q) = (cs[i]).2.nodeLabelAt q := by
  simp [RawRLT.nodeLabelAt, RawRLT.subtreeAt_object_cons cs hi]

/-- Node label at child path `i :: q` of a Bag node. -/
theorem RawRLT.nodeLabelAt_bag_cons {Num : Type u} (cs : List (RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.bag cs).nodeLabelAt (i :: q) = cs[i].nodeLabelAt q := by
  simp [RawRLT.nodeLabelAt, RawRLT.subtreeAt_bag_cons cs hi]

/-- Node type at the root position `[]`. -/
@[simp] theorem RawRLT.nodeTypeAt_nil {Num : Type u} (T : RawRLT Num) :
    T.nodeTypeAt [] = some T.rootType := rfl

/-- Node type at child path `i :: q` of an Object node. -/
theorem RawRLT.nodeTypeAt_object_cons {Num : Type u} (cs : List (String × RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.object cs).nodeTypeAt (i :: q) = (cs[i]).2.nodeTypeAt q := by
  simp [RawRLT.nodeTypeAt, RawRLT.nodeLabelAt_object_cons cs hi]

/-- Node type at child path `i :: q` of a Bag node. -/
theorem RawRLT.nodeTypeAt_bag_cons {Num : Type u} (cs : List (RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.bag cs).nodeTypeAt (i :: q) = cs[i].nodeTypeAt q := by
  simp [RawRLT.nodeTypeAt, RawRLT.nodeLabelAt_bag_cons cs hi]

/-- Data type at the root position `[]`. -/
@[simp] theorem RawRLT.dataTypeAt_nil {Num : Type u} (T : RawRLT Num) :
    T.dataTypeAt [] = some T.rootDataType := rfl

/-- Data type at child path `i :: q` of an Object node. -/
theorem RawRLT.dataTypeAt_object_cons {Num : Type u} (cs : List (String × RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.object cs).dataTypeAt (i :: q) = (cs[i]).2.dataTypeAt q := by
  simp [RawRLT.dataTypeAt, RawRLT.nodeLabelAt_object_cons cs hi]

/-- Data type at child path `i :: q` of a Bag node. -/
theorem RawRLT.dataTypeAt_bag_cons {Num : Type u} (cs : List (RawRLT Num))
    {i : ℕ} (hi : i < cs.length) (q : List ℕ) :
    (RawRLT.bag cs).dataTypeAt (i :: q) = cs[i].dataTypeAt q := by
  simp [RawRLT.dataTypeAt, RawRLT.nodeLabelAt_bag_cons cs hi]

/-- Label `l(π(v) ⇢ v)` of the incoming edge to position `p` in `T` (`none` for root or children
of Bag nodes). -/
@[expose] def RawRLT.edgeLabelAt {Num : Type u} : RawRLT Num → List ℕ → Option String
  | _, [] => none
  | .value _, _ :: _ => none
  | .object cs, [i] => (cs[i]?).map Prod.fst
  | .object cs, i :: j :: q =>
    match cs[i]? with
    | some (_, c) => c.edgeLabelAt (j :: q)
    | none => none
  | .bag _, [_] => none
  | .bag cs, i :: j :: q =>
    match cs[i]? with
    | some c => c.edgeLabelAt (j :: q)
    | none => none

/-- Incoming edge label of child `[i]` of an Object node. -/
theorem RawRLT.edgeLabelAt_object_singleton {Num : Type u} (cs : List (String × RawRLT Num))
    {i : ℕ} (hi : i < cs.length) :
    (RawRLT.object cs).edgeLabelAt [i] = some (cs[i]).1 := by
  simp [RawRLT.edgeLabelAt, hi]

/-- Incoming edge label of a deeper path `i :: q` (`q ≠ []`) in an Object node. -/
theorem RawRLT.edgeLabelAt_object_cons_of_ne_nil {Num : Type u} (cs : List (String × RawRLT Num))
    {i : ℕ} (hi : i < cs.length) {q : List ℕ} (hq : q ≠ []) :
    (RawRLT.object cs).edgeLabelAt (i :: q) = (cs[i]).2.edgeLabelAt q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons j r => simp [RawRLT.edgeLabelAt, hi]

/-- Incoming edge label of child `[i]` of a Bag node is `none`. -/
@[simp] theorem RawRLT.edgeLabelAt_bag_singleton {Num : Type u} (cs : List (RawRLT Num))
    (i : ℕ) : (RawRLT.bag cs).edgeLabelAt [i] = none :=
  rfl

/-- Incoming edge label of a deeper path `i :: q` (`q ≠ []`) in a Bag node. -/
theorem RawRLT.edgeLabelAt_bag_cons_of_ne_nil {Num : Type u} (cs : List (RawRLT Num))
    {i : ℕ} (hi : i < cs.length) {q : List ℕ} (hq : q ≠ []) :
    (RawRLT.bag cs).edgeLabelAt (i :: q) = cs[i].edgeLabelAt q := by
  cases q with
  | nil => exact absurd rfl hq
  | cons j r => simp [RawRLT.edgeLabelAt, hi]

/-- Parent position `π(v)` of a node path `v` (`none` for the root `[]`). -/
@[expose] def parentOf : List ℕ → Option (List ℕ)
  | [] => none
  | a :: q => some (a :: q).dropLast

/-- `parentOf` returns `none` on the root. -/
@[simp] theorem parentOf_nil : parentOf [] = none := rfl

/-- `parentOf` returns `some p.dropLast` on any non-empty path. -/
theorem parentOf_eq_some_dropLast {p : List ℕ} (hp : p ≠ []) :
    parentOf p = some p.dropLast := by
  cases p with
  | nil => exact absurd rfl hp
  | cons a q => rfl

/-- Direct children `χ(v)` of node `p` in `T`. -/
@[expose] def RawRLT.childrenAt {Num : Type u} (T : RawRLT Num) (p : List ℕ) : Finset (List ℕ) :=
  T.positions.filter fun q ↦ parentOf q = some p

/-- Labels `κ(v)` of all edges from node `p` to its children in `T`. -/
@[expose] def RawRLT.childEdgeLabelsAt {Num : Type u} (T : RawRLT Num) (p : List ℕ) :
    Finset String :=
  (T.childrenAt p).biUnion fun q ↦
    match T.edgeLabelAt q with
    | some k => {k}
    | none => ∅

/-- `T.isLeaf` holds iff `T.positions = {[]}`. -/
theorem RawRLT.isLeaf_iff_positions_eq_singleton {Num : Type u} (T : RawRLT Num) :
    T.isLeaf ↔ T.positions = {[]} := by
  cases T with
  | value v => simp [RawRLT.isLeaf, RawRLT.positions]
  | object cs =>
    cases cs with
    | nil => simp [RawRLT.isLeaf, RawRLT.positions, objChildPositions]
    | cons hd tl =>
      simp only [RawRLT.isLeaf, List.cons_ne_nil, false_iff]
      intro h
      have h0 : [0] ∈ (RawRLT.object (hd :: tl)).positions :=
        (RawRLT.cons_mem_positions_object (hd :: tl) 0 []).mpr ⟨Nat.zero_lt_succ _, by simp⟩
      rw [h, Finset.mem_singleton] at h0
      cases h0
  | bag cs =>
    cases cs with
    | nil => simp [RawRLT.isLeaf, RawRLT.positions, bagChildPositions]
    | cons hd tl =>
      simp only [RawRLT.isLeaf, List.cons_ne_nil, false_iff]
      intro h
      have h0 : [0] ∈ (RawRLT.bag (hd :: tl)).positions :=
        (RawRLT.cons_mem_positions_bag (hd :: tl) 0 []).mpr ⟨Nat.zero_lt_succ _, by simp⟩
      rw [h, Finset.mem_singleton] at h0
      cases h0

/-- Children of a path `p` have the form `p ++ [i]` where `i` indexes the children of
`T.subtreeAt p`. -/
private theorem RawRLT.mem_positions_append_iff {Num : Type u} (T : RawRLT Num) (p r : List ℕ) :
    (p ++ r) ∈ T.positions ↔ ∃ S, T.subtreeAt p = some S ∧ r ∈ S.positions := by
  induction p generalizing T with
  | nil => simp
  | cons i q ih =>
    cases T with
    | value v => simp [RawRLT.subtreeAt]
    | object cs =>
      simp only [List.cons_append, RawRLT.cons_mem_positions_object]
      by_cases hi : i < cs.length
      · simp [RawRLT.subtreeAt, hi, ih]
      · simp [RawRLT.subtreeAt, hi]
    | bag cs =>
      simp only [List.cons_append, RawRLT.cons_mem_positions_bag]
      by_cases hi : i < cs.length
      · simp [RawRLT.subtreeAt, hi, ih]
      · simp [RawRLT.subtreeAt, hi]

/-- Edge label of `p ++ [i]` equals the child `[i]` edge label of `T.subtreeAt p`. -/
private theorem RawRLT.edgeLabelAt_append_singleton {Num : Type u} (T : RawRLT Num) (p : List ℕ)
    (i : ℕ) :
    T.edgeLabelAt (p ++ [i]) = (T.subtreeAt p).bind (fun S ↦ S.edgeLabelAt [i]) := by
  induction p generalizing T with
  | nil => simp
  | cons j q ih =>
    have hne : q ++ [i] ≠ [] := List.append_ne_nil_of_right_ne_nil q (List.cons_ne_nil i [])
    cases T with
    | value v => simp [RawRLT.edgeLabelAt, RawRLT.subtreeAt]
    | object cs =>
      by_cases hj : j < cs.length
      · simp only [List.cons_append]
        rw [RawRLT.edgeLabelAt_object_cons_of_ne_nil cs hj hne,
          RawRLT.subtreeAt_object_cons cs hj, ih]
      · cases q <;> simp [RawRLT.edgeLabelAt, RawRLT.subtreeAt, hj]
    | bag cs =>
      by_cases hj : j < cs.length
      · simp only [List.cons_append]
        rw [RawRLT.edgeLabelAt_bag_cons_of_ne_nil cs hj hne,
          RawRLT.subtreeAt_bag_cons cs hj, ih]
      · cases q <;> simp [RawRLT.edgeLabelAt, RawRLT.subtreeAt, hj]

/-- Exact characterization of `childrenAt`: `q ∈ T.childrenAt p` iff `q = p ++ [i]` for a valid
child index `i` of `T.subtreeAt p`. -/
theorem RawRLT.mem_childrenAt_iff {Num : Type u} (T : RawRLT Num) (p q : List ℕ) :
    q ∈ T.childrenAt p ↔
      ∃ (S : RawRLT Num) (i : ℕ), T.subtreeAt p = some S ∧ q = p ++ [i] ∧ [i] ∈ S.positions := by
  simp only [RawRLT.childrenAt, Finset.mem_filter]
  constructor
  · rintro ⟨hq, hpar⟩
    have hqne : q ≠ [] := by
      intro h; subst h; simp at hpar
    rw [parentOf_eq_some_dropLast hqne, Option.some.injEq] at hpar
    have hdecomp : q = q.dropLast ++ [q.getLast hqne] := (List.dropLast_append_getLast hqne).symm
    rw [hpar] at hdecomp
    rw [hdecomp, RawRLT.mem_positions_append_iff] at hq
    obtain ⟨S, hS, hi⟩ := hq
    exact ⟨S, q.getLast hqne, hS, hdecomp, hi⟩
  · rintro ⟨S, i, hS, rfl, hi⟩
    refine ⟨(RawRLT.mem_positions_append_iff T p [i]).mpr ⟨S, hS, hi⟩, ?_⟩
    have hne : p ++ [i] ≠ [] := List.append_ne_nil_of_right_ne_nil p (List.cons_ne_nil i [])
    rw [parentOf_eq_some_dropLast hne]
    simp

end RawRLTDefs

section ValidRLT

/-- A valid Rooted Labeled Tree (RLT) satisfying the unique-edge-label invariant on all Object
nodes (Section 3.1). -/
@[ext]
structure RLT (Num : Type u) where
  /-- Underlying concrete tree. -/
  raw : RawRLT Num
  /-- Proof that every Object node has mutually unique edge labels. -/
  valid : raw.IsValid

/-- Smart constructor for a `Value` RLT leaf. -/
@[expose] def RLT.value {Num : Type u} (val : JsonValue Num) : RLT Num :=
  ⟨.value val, .value val⟩

/-- Smart constructor for an `Object` RLT node with unique keys. -/
@[expose] def RLT.object {Num : Type u} (children : List (String × RLT Num))
    (hnd : (children.map Prod.fst).Nodup) : RLT Num :=
  ⟨.object (children.map fun p ↦ (p.1, p.2.raw)),
    .object _ (by
      have hmap : ((children.map fun p ↦ (p.1, p.2.raw)).map Prod.fst) = children.map Prod.fst := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnd) (by
      intro p hp
      rw [List.mem_map] at hp
      obtain ⟨⟨k, c⟩, _, rfl⟩ := hp
      exact c.valid)⟩

/-- Smart constructor for a `Bag` RLT node. -/
@[expose] def RLT.bag {Num : Type u} (children : List (RLT Num)) : RLT Num :=
  ⟨.bag (children.map RLT.raw),
    .bag _ (by
      intro c hc
      rw [List.mem_map] at hc
      obtain ⟨t, _, rfl⟩ := hc
      exact t.valid)⟩

/-- Root label of a valid RLT. -/
@[expose] def RLT.rootLabel {Num : Type u} (T : RLT Num) : NodeLabel Num := T.raw.rootLabel

/-- Root node type `ν(ρ(T))` of a valid RLT. -/
@[expose] def RLT.rootType {Num : Type u} (T : RLT Num) : NodeType := T.raw.rootType

/-- Root data type `τ(ρ(T))` of a valid RLT. -/
@[expose] def RLT.rootDataType {Num : Type u} (T : RLT Num) : DataType := T.raw.rootDataType

/-- Leaf predicate on a valid RLT (`χ(ρ(T)) = ∅`). -/
@[expose] def RLT.isLeaf {Num : Type u} (T : RLT Num) : Prop := T.raw.isLeaf

/-- Underlying raw tree of `RLT.value`. -/
@[simp] theorem RLT.raw_value {Num : Type u} (v : JsonValue Num) :
    (RLT.value v).raw = .value v := rfl

/-- Root label of a constructed `RLT`. -/
@[simp] theorem RLT.rootLabel_mk {Num : Type u} (raw : RawRLT Num) (h : raw.IsValid) :
    (⟨raw, h⟩ : RLT Num).rootLabel = raw.rootLabel := rfl

/-- Root label of `RLT.value`. -/
@[simp] theorem RLT.rootLabel_value {Num : Type u} (v : JsonValue Num) :
    (RLT.value v).rootLabel = .value v := rfl

/-- Root label of a valid RLT equals the root label of its underlying `RawRLT`. -/
theorem RLT.rootLabel_eq_raw {Num : Type u} (T : RLT Num) :
    T.rootLabel = T.raw.rootLabel := rfl

/-- Root type of a constructed `RLT`. -/
@[simp] theorem RLT.rootType_mk {Num : Type u} (raw : RawRLT Num) (h : raw.IsValid) :
    (⟨raw, h⟩ : RLT Num).rootType = raw.rootType := rfl

/-- Root type of `RLT.value`. -/
@[simp] theorem RLT.rootType_value {Num : Type u} (v : JsonValue Num) :
    (RLT.value v).rootType = .value := rfl

/-- Root type of a valid RLT equals the root type of its underlying `RawRLT`. -/
theorem RLT.rootType_eq_raw {Num : Type u} (T : RLT Num) :
    T.rootType = T.raw.rootType := rfl

/-- Root data type of a constructed `RLT`. -/
@[simp] theorem RLT.rootDataType_mk {Num : Type u} (raw : RawRLT Num) (h : raw.IsValid) :
    (⟨raw, h⟩ : RLT Num).rootDataType = raw.rootDataType := rfl

/-- Root data type of `RLT.value`. -/
@[simp] theorem RLT.rootDataType_value {Num : Type u} (v : JsonValue Num) :
    (RLT.value v).rootDataType = v.dataType := rfl

/-- Structural invariant 1 of Section 3.1: for an Object node `v`, `|χ(v)| = |κ(v)|`. -/
theorem RLT.card_childrenAt_eq_card_childEdgeLabelsAt {Num : Type u} (T : RLT Num) (p : List ℕ)
    (hobj : T.raw.nodeTypeAt p = some .object) :
    (T.raw.childrenAt p).card = (T.raw.childEdgeLabelsAt p).card := by
  simp only [RawRLT.nodeTypeAt, RawRLT.nodeLabelAt, Option.map_eq_some_iff] at hobj
  obtain ⟨lbl, ⟨S, hS, rfl⟩, hlbl⟩ := hobj
  cases S with
  | value _ => simp [RawRLT.rootLabel, NodeLabel.nodeType] at hlbl
  | bag _ => simp [RawRLT.rootLabel, NodeLabel.nodeType] at hlbl
  | object cs =>
    have hval := RawRLT.isValid_of_subtreeAt T.valid hS
    cases hval with
    | object _ hnd _ =>
      have hch : T.raw.childrenAt p =
          (Finset.univ : Finset (Fin cs.length)).image (fun i : Fin cs.length ↦ p ++ [i.val]) := by
        ext q
        rw [RawRLT.mem_childrenAt_iff, Finset.mem_image]
        constructor
        · rintro ⟨S', i, hS', rfl, hi⟩
          rw [hS, Option.some.injEq] at hS'
          subst hS'
          rw [RawRLT.cons_mem_positions_object] at hi
          exact ⟨⟨i, hi.1⟩, Finset.mem_univ _, rfl⟩
        · rintro ⟨i, _, rfl⟩
          exact ⟨.object cs, i.val, hS, rfl,
            (RawRLT.cons_mem_positions_object cs i.val []).mpr ⟨i.isLt, by simp⟩⟩
      have hkeys : T.raw.childEdgeLabelsAt p =
          (Finset.univ : Finset (Fin cs.length)).image (fun i : Fin cs.length ↦ (cs[i.val]).1) := by
        ext k
        simp only [RawRLT.childEdgeLabelsAt, Finset.mem_biUnion, hch, Finset.mem_image,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨q, ⟨i, rfl⟩, hk⟩
          rw [RawRLT.edgeLabelAt_append_singleton, hS, Option.bind_some,
            RawRLT.edgeLabelAt_object_singleton cs i.isLt, Finset.mem_singleton] at hk
          exact ⟨i, hk.symm⟩
        · rintro ⟨i, rfl⟩
          refine ⟨p ++ [i.val], ⟨i, rfl⟩, ?_⟩
          rw [RawRLT.edgeLabelAt_append_singleton, hS, Option.bind_some,
            RawRLT.edgeLabelAt_object_singleton cs i.isLt]
          exact Finset.mem_singleton_self _
      rw [hch, hkeys, Finset.card_image_of_injective, Finset.card_image_of_injective]
      · intro i j hij
        have hidx : (cs.map Prod.fst)[i.val]'(by simp) =
            (cs.map Prod.fst)[j.val]'(by simp) := by
          simpa using hij
        exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hidx)
      · intro i j hij
        have h1 := List.append_cancel_left hij
        injection h1 with h2
        exact Fin.ext h2

/-- Structural invariant 2 of Section 3.1: for a Bag node `v`, `κ(v) = ∅`. -/
theorem RLT.childEdgeLabelsAt_eq_empty_of_bag {Num : Type u} (T : RLT Num) (p : List ℕ)
    (hbag : T.raw.nodeTypeAt p = some .bag) :
    T.raw.childEdgeLabelsAt p = ∅ := by
  simp only [RawRLT.nodeTypeAt, RawRLT.nodeLabelAt, Option.map_eq_some_iff] at hbag
  obtain ⟨lbl, ⟨S, hS, rfl⟩, hlbl⟩ := hbag
  cases S with
  | value _ => simp [RawRLT.rootLabel, NodeLabel.nodeType] at hlbl
  | object _ => simp [RawRLT.rootLabel, NodeLabel.nodeType] at hlbl
  | bag cs =>
    ext k
    simp only [RawRLT.childEdgeLabelsAt, Finset.mem_biUnion, Finset.notMem_empty, iff_false,
      not_exists, not_and]
    intro q hq
    rw [RawRLT.mem_childrenAt_iff] at hq
    obtain ⟨S', i, hS', rfl, _⟩ := hq
    rw [hS, Option.some.injEq] at hS'
    subst hS'
    rw [RawRLT.edgeLabelAt_append_singleton, hS, Option.bind_some,
      RawRLT.edgeLabelAt_bag_singleton]
    exact Finset.notMem_empty k

/-- Structural invariant 3 of Section 3.1: for inner nodes (`Bag` or `Object`), `l(v) = null`. -/
theorem RLT.jsonLabelAt_eq_null_of_inner {Num : Type u} (T : RLT Num) (p : List ℕ)
    (hinner : T.raw.nodeTypeAt p = some .bag ∨ T.raw.nodeTypeAt p = some .object) :
    T.raw.jsonLabelAt p = some .null := by
  rcases hinner with h | h <;>
  · simp only [RawRLT.nodeTypeAt, RawRLT.nodeLabelAt, Option.map_eq_some_iff] at h
    obtain ⟨lbl, ⟨S, hS, rfl⟩, hlbl⟩ := h
    cases S <;> simp_all [RawRLT.jsonLabelAt, RawRLT.nodeLabelAt, RawRLT.rootLabel,
      NodeLabel.nodeType, NodeLabel.jsonLabel]

/-- Structural invariant 4 of Section 3.1: for a Value node `v`, `χ(v) = ∅`. -/
theorem RLT.childrenAt_eq_empty_of_value {Num : Type u} (T : RLT Num) (p : List ℕ)
    (hval : T.raw.nodeTypeAt p = some .value) :
    T.raw.childrenAt p = ∅ := by
  simp only [RawRLT.nodeTypeAt, RawRLT.nodeLabelAt, Option.map_eq_some_iff] at hval
  obtain ⟨lbl, ⟨S, hS, rfl⟩, hlbl⟩ := hval
  cases S with
  | bag _ => simp [RawRLT.rootLabel, NodeLabel.nodeType] at hlbl
  | object _ => simp [RawRLT.rootLabel, NodeLabel.nodeType] at hlbl
  | value v =>
    ext q
    simp only [Finset.notMem_empty, iff_false]
    intro hq
    rw [RawRLT.mem_childrenAt_iff] at hq
    obtain ⟨S', i, hS', _, hi⟩ := hq
    rw [hS, Option.some.injEq] at hS'
    subst hS'
    simp at hi

/-- Valid node positions of an optional RLT (`none` represents the empty tree `Λ`). -/
@[expose] def optPositions {Num : Type u} : Option (RLT Num) → Finset (List ℕ)
  | none => ∅
  | some T => T.raw.positions

/-- Extended node label at position `p` in an optional RLT. -/
@[expose] def optNodeLabelAt {Num : Type u} : Option (RLT Num) → List ℕ → Option (NodeLabel Num)
  | none, _ => none
  | some T, p => T.raw.nodeLabelAt p

/-- Node type at position `p` in an optional RLT. -/
@[expose] def optNodeTypeAt {Num : Type u} : Option (RLT Num) → List ℕ → Option NodeType
  | none, _ => none
  | some T, p => T.raw.nodeTypeAt p

/-- Data type at position `p` in an optional RLT. -/
@[expose] def optDataTypeAt {Num : Type u} : Option (RLT Num) → List ℕ → Option DataType
  | none, _ => none
  | some T, p => T.raw.dataTypeAt p

/-- Incoming edge label at position `p` in an optional RLT. -/
@[expose] def optEdgeLabelAt {Num : Type u} : Option (RLT Num) → List ℕ → Option String
  | none, _ => none
  | some T, p => T.raw.edgeLabelAt p

/-- `optPositions` of the empty tree `Λ` is empty. -/
@[simp] theorem optPositions_none {Num : Type u} :
    optPositions (none : Option (RLT Num)) = ∅ := rfl

/-- `optPositions` of a non-empty tree `some T` is `T.raw.positions`. -/
@[simp] theorem optPositions_some {Num : Type u} (T : RLT Num) :
    optPositions (some T) = T.raw.positions := rfl

/-- `optNodeLabelAt` on `Λ` is `none`. -/
@[simp] theorem optNodeLabelAt_none {Num : Type u} (p : List ℕ) :
    optNodeLabelAt (none : Option (RLT Num)) p = none := rfl

/-- `optNodeLabelAt` on `some T` is `T.raw.nodeLabelAt p`. -/
@[simp] theorem optNodeLabelAt_some {Num : Type u} (T : RLT Num) (p : List ℕ) :
    optNodeLabelAt (some T) p = T.raw.nodeLabelAt p := rfl

/-- `optNodeTypeAt` on `Λ` is `none`. -/
@[simp] theorem optNodeTypeAt_none {Num : Type u} (p : List ℕ) :
    optNodeTypeAt (none : Option (RLT Num)) p = none := rfl

/-- `optNodeTypeAt` on `some T` is `T.raw.nodeTypeAt p`. -/
@[simp] theorem optNodeTypeAt_some {Num : Type u} (T : RLT Num) (p : List ℕ) :
    optNodeTypeAt (some T) p = T.raw.nodeTypeAt p := rfl

/-- `optDataTypeAt` on `Λ` is `none`. -/
@[simp] theorem optDataTypeAt_none {Num : Type u} (p : List ℕ) :
    optDataTypeAt (none : Option (RLT Num)) p = none := rfl

/-- `optDataTypeAt` on `some T` is `T.raw.dataTypeAt p`. -/
@[simp] theorem optDataTypeAt_some {Num : Type u} (T : RLT Num) (p : List ℕ) :
    optDataTypeAt (some T) p = T.raw.dataTypeAt p := rfl

/-- `optEdgeLabelAt` on `Λ` is `none`. -/
@[simp] theorem optEdgeLabelAt_none {Num : Type u} (p : List ℕ) :
    optEdgeLabelAt (none : Option (RLT Num)) p = none := rfl

/-- `optEdgeLabelAt` on `some T` is `T.raw.edgeLabelAt p`. -/
@[simp] theorem optEdgeLabelAt_some {Num : Type u} (T : RLT Num) (p : List ℕ) :
    optEdgeLabelAt (some T) p = T.raw.edgeLabelAt p := rfl

/-- For any valid position `p ∈ optPositions T`, `optNodeLabelAt T p` is `some`. -/
theorem optNodeLabelAt_isSome_of_mem {Num : Type u} {T : Option (RLT Num)} {p : List ℕ}
    (hp : p ∈ optPositions T) : (optNodeLabelAt T p).isSome := by
  cases T with
  | none => simp [optPositions] at hp
  | some T =>
    simp only [optNodeLabelAt, RawRLT.nodeLabelAt, Option.isSome_map]
    exact (RawRLT.subtreeAt_isSome_iff T.raw p).mpr hp

/-- Two valid positions with equal `optNodeTypeAt` and `optDataTypeAt` have compatible labels. -/
theorem compatible_optNodeLabelAt {Num : Type u} {T₁ T₂ : Option (RLT Num)} {p₁ p₂ : List ℕ}
    (hp₁ : p₁ ∈ optPositions T₁) (hp₂ : p₂ ∈ optPositions T₂)
    (htype : optNodeTypeAt T₁ p₁ = optNodeTypeAt T₂ p₂)
    (hdtype : optDataTypeAt T₁ p₁ = optDataTypeAt T₂ p₂) :
    Compatible (optNodeLabelAt T₁ p₁) (optNodeLabelAt T₂ p₂) := by
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (optNodeLabelAt_isSome_of_mem hp₁)
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (optNodeLabelAt_isSome_of_mem hp₂)
  rw [hu, hv, compatible_some_iff]
  cases T₁ <;> cases T₂
  · simp [optPositions] at hp₁
  · simp [optPositions] at hp₁
  · simp [optPositions] at hp₂
  · simp only [optNodeTypeAt, RawRLT.nodeTypeAt, optDataTypeAt, RawRLT.dataTypeAt] at htype hdtype
    simp only [optNodeLabelAt] at hu hv
    rw [hu, hv, Option.map_some, Option.map_some, Option.some.injEq] at htype hdtype
    exact ⟨htype, hdtype⟩

end ValidRLT

section RLTEquivalence

/-- HMIL tree isomorphism on concrete `RawRLT`s: identical Value labels, key-matching bijections
on Object children, and arbitrary bijections on unordered Bag children (Sections 2.1.3 & 3.1). -/
inductive RawRLT.Equiv {Num : Type u} : RawRLT Num → RawRLT Num → Prop
  | value (val : JsonValue Num) : RawRLT.Equiv (.value val) (.value val)
  | object {cs₁ cs₂ : List (String × RawRLT Num)}
      (σ : Fin cs₁.length ≃ Fin cs₂.length)
      (hkey : ∀ i : Fin cs₁.length, (cs₁[i.val]).1 = (cs₂[(σ i).val]).1)
      (hchild : ∀ i : Fin cs₁.length, RawRLT.Equiv (cs₁[i.val]).2 (cs₂[(σ i).val]).2) :
      RawRLT.Equiv (.object cs₁) (.object cs₂)
  | bag {cs₁ cs₂ : List (RawRLT Num)}
      (σ : Fin cs₁.length ≃ Fin cs₂.length)
      (hchild : ∀ i : Fin cs₁.length, RawRLT.Equiv cs₁[i.val] cs₂[(σ i).val]) :
      RawRLT.Equiv (.bag cs₁) (.bag cs₂)

/-- Reflexivity of `RawRLT.Equiv`. -/
theorem RawRLT.Equiv.refl {Num : Type u} : ∀ T : RawRLT Num, RawRLT.Equiv T T
  | .value val => .value val
  | .object cs =>
    .object (_root_.Equiv.refl _) (fun _ ↦ rfl) (fun i ↦ RawRLT.Equiv.refl (cs[i.val]).2)
  | .bag cs =>
    .bag (_root_.Equiv.refl _) (fun i ↦ RawRLT.Equiv.refl cs[i.val])
termination_by T => T.size
decreasing_by
  · exact RawRLT.size_lt_object (List.getElem_mem i.isLt)
  · exact RawRLT.size_lt_bag (List.getElem_mem i.isLt)

/-- Symmetry of `RawRLT.Equiv`. -/
theorem RawRLT.Equiv.symm {Num : Type u} {T₁ T₂ : RawRLT Num} (h : RawRLT.Equiv T₁ T₂) :
    RawRLT.Equiv T₂ T₁ := by
  induction h with
  | value val => exact .value val
  | object σ hkey _ ih =>
    refine .object σ.symm (fun j ↦ ?_) (fun j ↦ ?_)
    · simpa using (hkey (σ.symm j)).symm
    · simpa using ih (σ.symm j)
  | bag σ _ ih =>
    refine .bag σ.symm (fun j ↦ ?_)
    simpa using ih (σ.symm j)

/-- Transitivity of `RawRLT.Equiv`. -/
theorem RawRLT.Equiv.trans {Num : Type u} {T₁ T₂ T₃ : RawRLT Num}
    (h₁ : RawRLT.Equiv T₁ T₂) (h₂ : RawRLT.Equiv T₂ T₃) : RawRLT.Equiv T₁ T₃ := by
  induction h₁ generalizing T₃ with
  | value val => exact h₂
  | object σ₁ hkey₁ _ ih =>
    cases h₂ with
    | object σ₂ hkey₂ hchild₂ =>
      exact .object (σ₁.trans σ₂)
        (fun i ↦ (hkey₁ i).trans (hkey₂ (σ₁ i)))
        (fun i ↦ ih i (hchild₂ (σ₁ i)))
  | bag σ₁ _ ih =>
    cases h₂ with
    | bag σ₂ hchild₂ =>
      exact .bag (σ₁.trans σ₂) (fun i ↦ ih i (hchild₂ (σ₁ i)))

/-- Equivalence of valid RLTs modulo Bag child ordering and Object key-entry ordering. -/
@[expose] def RLTEquiv {Num : Type u} (T₁ T₂ : RLT Num) : Prop :=
  RawRLT.Equiv T₁.raw T₂.raw

/-- `RLTEquiv` is an equivalence relation on `RLT Num`. -/
theorem rltEquiv_equivalence (Num : Type u) : Equivalence (@RLTEquiv Num) where
  refl T := RawRLT.Equiv.refl T.raw
  symm h := RawRLT.Equiv.symm h
  trans h₁ h₂ := RawRLT.Equiv.trans h₁ h₂

/-- `Setoid` instance on `RLT Num` induced by `RLTEquiv`. -/
@[expose] def rltSetoid (Num : Type u) : Setoid (RLT Num) where
  r := RLTEquiv
  iseqv := rltEquiv_equivalence Num

/-- The space `𝒯` of HMIL-compatible Rooted Labeled Trees: valid RLTs modulo ordering of unordered
Bag children and Object key-value entries (Section 3.1). -/
abbrev HMILTree (Num : Type u) : Type u := Quotient (rltSetoid Num)

/-- Extension of `RLTEquiv` to optional RLTs (including the empty tree `Λ = none`). -/
@[expose] def OptRLTEquiv {Num : Type u} : Option (RLT Num) → Option (RLT Num) → Prop
  | none, none => True
  | some T₁, some T₂ => RLTEquiv T₁ T₂
  | _, _ => False

/-- `OptRLTEquiv` is an equivalence relation on `Option (RLT Num)`. -/
theorem optRLTEquiv_equivalence (Num : Type u) : Equivalence (@OptRLTEquiv Num) where
  refl x := by
    cases x with
    | none => trivial
    | some T => exact RawRLT.Equiv.refl T.raw
  symm {x y} h := by
    cases x with
    | none =>
      cases y with
      | none => trivial
      | some _ => cases h
    | some T₁ =>
      cases y with
      | none => cases h
      | some T₂ => exact RawRLT.Equiv.symm h
  trans {x y z} h₁ h₂ := by
    cases x with
    | none =>
      cases y with
      | none =>
        cases z with
        | none => trivial
        | some _ => cases h₂
      | some _ => cases h₁
    | some T₁ =>
      cases y with
      | none => cases h₁
      | some T₂ =>
        cases z with
        | none => cases h₂
        | some T₃ => exact RawRLT.Equiv.trans h₁ h₂

/-- `Setoid` on `Option (RLT Num)` induced by `OptRLTEquiv`. -/
@[expose] def optRLTSetoid (Num : Type u) : Setoid (Option (RLT Num)) where
  r := OptRLTEquiv
  iseqv := optRLTEquiv_equivalence Num

/-- Quotient of optional RLTs (including `Λ`) modulo HMIL tree isomorphism. -/
abbrev OptHMILTree (Num : Type u) : Type u := Quotient (optRLTSetoid Num)

end RLTEquivalence

end Papers.arxiv_2208_00782
