module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Castanho, Mário Pereira,
   "Auto-active Verification of Graph Algorithms, Written in OCaml", arXiv:2207.09854,
   https://arxiv.org/abs/2207.09854. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.List.IsChainFromTo
public import Cslib.Foundations.Relation.Defs
public import Mathlib.Algebra.Group.Defs
public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Logic.Relation

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for Verified OCamlgraph Structures and Algorithms

This module formalizes the foundational definitions, comparator signatures, abstract graph
models, and path/cycle/reachability predicates from Daniel Castanho and Mário Pereira,
*Auto-active Verification of Graph Algorithms, Written in OCaml* (`arXiv:2207.09854`).

## Main definitions

* `fastExp`, `fastExpInt`: recursive exponentiation by squaring (§2, `main.tex:353-360`).
* `IsPreOrder`, `Comparable`, `OrderedTypeDft`, `veCompare`: GOSPEL preorder comparators,
  OCamlgraph vertex/edge signatures, and lexicographic vertex-edge comparator (§3–§4.1,
  `main.tex:396-402, 459-488`).
* `GraphModel`, `GraphOps`: abstract finite graph model `(dom, suc)` with closure invariant
  and functor-argument interface `T` (§4.2, `main.tex:563-579`).
* `GraphModel.Edge`, `GraphModel.IsPath`, `GraphModel.IsCycle`, `GraphModel.HasPath`: logical
  predicates for edges, vertex-sequence paths, cycles, and reachability (§4.2–§4.3,
  `main.tex:626-635, 662-664, 683-684`), together with bridges to Mathlib `Digraph`,
  `Relation.ReflTransGen`, `Relation.Acyclic`, and Cslib `List.IsChainFromTo`.

## Main results

* `fastExp_eq_pow`, `fastExpInt_eq_pow`: correctness of `fast_exp` (§2, `main.tex:357-360`).
* `isPreOrder_veCompare`: lexicographic product of preorder comparators is a preorder
  comparator (§4.1, `main.tex:484-487`).
* `eq_seq_list`: membership in a list implies membership in its indexed sequence
  (§4.1, `main.tex:522-523`).
* `GraphModel.isPath_iff_isChainFromTo`, `GraphModel.hasPath_iff_reflTransGen`,
  `GraphModel.exists_isCycle_iff_not_acyclic`: equivalences between the paper's sequence-based
  predicates and canonical `Cslib` / `Mathlib` reachability and acyclicity notions.
-/

public section

namespace Papers.arxiv_2207_09854

/-! ### Section 2: Fast Exponentiation (`main.tex:353-360`) -/

/-- Recursive exponentiation by squaring over any monoid (`main.tex:353-360`). -/
def fastExp {M : Type*} [Monoid M] (x : M) : ℕ → M
  | 0 => 1
  | n + 1 =>
    let r := fastExp x ((n + 1) / 2)
    if (n + 1) % 2 = 0 then r * r else r * r * x
termination_by n => n

/-- `fastExp x 0 = 1`. -/
@[simp]
theorem fastExp_zero {M : Type*} [Monoid M] (x : M) : fastExp x 0 = 1 := by
  simp [fastExp]

/-- Unfolding equation for `fastExp` at positive exponents. -/
theorem fastExp_succ {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    fastExp x (n + 1) =
      let r := fastExp x ((n + 1) / 2)
      if (n + 1) % 2 = 0 then r * r else r * r * x := by
  rw [fastExp]

/-- Correctness of `fastExp` over an arbitrary monoid (generalizes `main.tex:353-360`). -/
theorem fastExp_eq_pow {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    fastExp x n = x ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => simp
    | k + 1 =>
      rw [fastExp_succ]
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hr : fastExp x ((k + 1) / 2) = x ^ ((k + 1) / 2) := ih _ hlt
      dsimp only
      rw [hr]
      by_cases hev : (k + 1) % 2 = 0
      · simp only [hev, ↓reduceIte]
        rw [← pow_add]
        congr 1
        omega
      · simp only [hev, ↓reduceIte]
        rw [← pow_add, ← pow_succ]
        congr 1
        omega

/-- Integer-exponent version of `fast_exp` (`main.tex:353-360`), matching the OCaml recursion on
integer exponents `n` and returning `1` when `n ≤ 0`. -/
def fastExpInt {M : Type*} [Monoid M] (x : M) (n : ℤ) : M :=
  if n ≤ 0 then 1
  else
    let r := fastExpInt x (n / 2)
    if n % 2 = 0 then r * r else r * r * x
termination_by n.toNat
decreasing_by omega

/-- `fastExpInt` returns `1` on nonpositive integer exponents. -/
theorem fastExpInt_of_nonpos {M : Type*} [Monoid M] (x : M) {n : ℤ} (hn : n ≤ 0) :
    fastExpInt x n = 1 := by
  rw [fastExpInt]
  simp [hn]

/-- `fastExpInt` agrees with `fastExp` on nonnegative integers. -/
theorem fastExpInt_eq_fastExp {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    fastExpInt x (n : ℤ) = fastExp x n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 =>
      rw [fastExpInt]
      simp
    | k + 1 =>
      rw [fastExpInt, fastExp_succ]
      have hpos : ¬ ((k + 1 : ℕ) : ℤ) ≤ 0 := by omega
      simp only [hpos, ↓reduceIte]
      have hdiv : ((k + 1 : ℕ) : ℤ) / 2 = (((k + 1) / 2 : ℕ) : ℤ) := by omega
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hmod : (((k + 1 : ℕ) : ℤ) % 2 = 0) ↔ ((k + 1) % 2 = 0) := by omega
      rw [hdiv, ih _ hlt]
      by_cases hev : (k + 1) % 2 = 0
      · have hev' : ((k + 1 : ℕ) : ℤ) % 2 = 0 := hmod.mpr hev
        simp only [hev, hev', ↓reduceIte]
      · have hev' : ¬ ((k + 1 : ℕ) : ℤ) % 2 = 0 := fun h => hev (hmod.mp h)
        simp only [hev, hev', ↓reduceIte]

/-- Correctness of `fast_exp` on nonnegative integer exponents (`main.tex:357-360`). -/
theorem fastExpInt_eq_pow {M : Type*} [Monoid M] (x : M) (n : ℕ) :
    fastExpInt x (n : ℤ) = x ^ n := by
  rw [fastExpInt_eq_fastExp, fastExp_eq_pow]

/-- Correctness of `fast_exp` with explicit `0 ≤ n` precondition (`main.tex:357-360`) for `zpow`
in any group with zero (e.g. `ℚ`, `ℝ`). -/
theorem fastExpInt_eq_zpow {G : Type*} [GroupWithZero G] (x : G) {n : ℤ} (hn : 0 ≤ n) :
    fastExpInt x n = x ^ n := by
  lift n to ℕ using hn
  rw [fastExpInt_eq_pow, zpow_natCast]

/-! ### Section 3 & 4.1: Comparators (`COMPARABLE`, `ORDERED_TYPE_DFT`, `VE`) -/

/-- GOSPEL/Why3 `Order.is_pre_order` specification for a three-way integer comparator
(`main.tex:462, 470, 487`): `cmp x y ≤ 0` defines a total preorder whose equivalence and strict
parts correspond to `cmp x y = 0` and `cmp x y < 0`. -/
structure IsPreOrder {α : Type*} (cmp : α → α → ℤ) : Prop where
  /-- Reflexivity: comparing an element to itself yields `0`. -/
  refl : ∀ x, cmp x x = 0
  /-- Antisymmetry of the strict part: `cmp x y < 0 ↔ 0 < cmp y x`. -/
  lt_iff_gt : ∀ x y, cmp x y < 0 ↔ 0 < cmp y x
  /-- Symmetry of equivalence: `cmp x y = 0 ↔ cmp y x = 0`. -/
  eq_zero_symm : ∀ x y, cmp x y = 0 ↔ cmp y x = 0
  /-- Transitivity of `≤ 0`. -/
  le_trans : ∀ x y z, cmp x y ≤ 0 → cmp y z ≤ 0 → cmp x z ≤ 0

namespace IsPreOrder

variable {α : Type*} {cmp : α → α → ℤ}

/-- Totality of the nonpositive comparison relation. -/
theorem total (h : IsPreOrder cmp) (x y : α) : cmp x y ≤ 0 ∨ cmp y x ≤ 0 := by
  by_cases hlt : cmp x y ≤ 0
  · exact Or.inl hlt
  · right
    have hgt : 0 < cmp x y := lt_of_not_ge hlt
    exact le_of_lt ((h.lt_iff_gt y x).mpr hgt)

/-- Transitivity of the equivalence part `cmp x y = 0`. -/
theorem eq_zero_trans (h : IsPreOrder cmp) {x y z : α}
    (hxy : cmp x y = 0) (hyz : cmp y z = 0) : cmp x z = 0 := by
  have h1 : cmp x z ≤ 0 := h.le_trans x y z (le_of_eq hxy) (le_of_eq hyz)
  have h2 : cmp z x ≤ 0 :=
    h.le_trans z y x (le_of_eq ((h.eq_zero_symm y z).mp hyz))
      (le_of_eq ((h.eq_zero_symm x y).mp hxy))
  by_contra hne
  have hlt : cmp x z < 0 := lt_of_le_of_ne h1 hne
  have hgt : 0 < cmp z x := (h.lt_iff_gt x z).mp hlt
  omega

/-- Strict transitivity `cmp x y < 0 → cmp y z < 0 → cmp x z < 0`. -/
theorem lt_trans (h : IsPreOrder cmp) {x y z : α}
    (hxy : cmp x y < 0) (hyz : cmp y z < 0) : cmp x z < 0 := by
  have h1 : cmp x z ≤ 0 := h.le_trans x y z (le_of_lt hxy) (le_of_lt hyz)
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hzx : cmp z x = 0 := (h.eq_zero_symm x z).mp heq
  have hzy : cmp z y ≤ 0 := h.le_trans z x y (le_of_eq hzx) (le_of_lt hxy)
  have hgt : 0 < cmp z y := (h.lt_iff_gt y z).mp hyz
  omega

/-- Compatibility of `= 0` on the left with `< 0`. -/
theorem lt_of_eq_zero_of_lt (h : IsPreOrder cmp) {x y z : α}
    (hxy : cmp x y = 0) (hyz : cmp y z < 0) : cmp x z < 0 := by
  have h1 : cmp x z ≤ 0 := h.le_trans x y z (le_of_eq hxy) (le_of_lt hyz)
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hyx : cmp y x = 0 := (h.eq_zero_symm x y).mp hxy
  have hyz0 : cmp y z = 0 := h.eq_zero_trans hyx heq
  omega

/-- Compatibility of `< 0` on the left with `= 0`. -/
theorem lt_of_lt_of_eq_zero (h : IsPreOrder cmp) {x y z : α}
    (hxy : cmp x y < 0) (hyz : cmp y z = 0) : cmp x z < 0 := by
  have h1 : cmp x z ≤ 0 := h.le_trans x y z (le_of_lt hxy) (le_of_eq hyz)
  refine lt_of_le_of_ne h1 fun heq => ?_
  have hzy : cmp z y = 0 := (h.eq_zero_symm y z).mp hyz
  have hxy0 : cmp x y = 0 := h.eq_zero_trans heq hzy
  omega

/-- Every `IsPreOrder` comparator induces a Mathlib `Preorder` with `x ≤ y ↔ cmp x y ≤ 0`. -/
@[instance_reducible]
def toPreorder (h : IsPreOrder cmp) : Preorder α where
  le x y := cmp x y ≤ 0
  lt x y := cmp x y < 0
  le_refl x := le_of_eq (h.refl x)
  le_trans x y z := h.le_trans x y z
  lt_iff_le_not_ge x y := by
    constructor
    · intro hlt
      exact ⟨le_of_lt hlt, not_le.mpr ((h.lt_iff_gt x y).mp hlt)⟩
    · rintro ⟨_, hnot⟩
      have hgt : 0 < cmp y x := lt_of_not_ge hnot
      exact (h.lt_iff_gt x y).mpr hgt

end IsPreOrder

/-- Three-way comparator derived from any Mathlib `LinearOrder`. -/
def linearOrderCompare {α : Type*} [LinearOrder α] (x y : α) : ℤ :=
  if x = y then 0 else if x < y then -1 else 1

/-- `linearOrderCompare` satisfies `IsPreOrder`. -/
theorem isPreOrder_linearOrderCompare {α : Type*} [LinearOrder α] :
    IsPreOrder (linearOrderCompare (α := α)) where
  refl x := by simp [linearOrderCompare]
  lt_iff_gt x y := by
    unfold linearOrderCompare
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hlt : x < y
      · have hne : y ≠ x := Ne.symm hxy
        have hnot : ¬ y < x := not_lt.mpr (le_of_lt hlt)
        simp [hxy, hlt, hne, hnot]
      · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
        have hne : y ≠ x := Ne.symm hxy
        simp [hxy, hlt, hne, hgt]
  eq_zero_symm x y := by
    unfold linearOrderCompare
    by_cases hxy : x = y
    · subst hxy; simp
    · have hne : y ≠ x := Ne.symm hxy
      by_cases hlt : x < y
      · have hnot : ¬ y < x := not_lt.mpr (le_of_lt hlt)
        simp [hxy, hlt, hne, hnot]
      · have hgt : y < x := lt_of_le_of_ne (not_lt.mp hlt) hne
        simp [hxy, hlt, hne, hgt]
  le_trans x y z hxy hyz := by
    unfold linearOrderCompare at hxy hyz ⊢
    have hle1 : x ≤ y := by
      split_ifs at hxy with h1 h2
      · exact le_of_eq h1
      · exact le_of_lt h2
      · omega
    have hle2 : y ≤ z := by
      split_ifs at hyz with h1 h2
      · exact le_of_eq h1
      · exact le_of_lt h2
      · omega
    have hle3 : x ≤ z := le_trans hle1 hle2
    by_cases hxz : x = z
    · simp [hxz]
    · have hlt3 : x < z := lt_of_le_of_ne hle3 hxz
      simp [hxz, hlt3]

/-- OCamlgraph `COMPARABLE` module signature (`main.tex:459-465`). -/
structure Comparable (V : Type*) where
  /-- Preorder comparison function. -/
  compare : V → V → ℤ
  /-- GOSPEL axiom `pre_order : is_pre_order compare`. -/
  compare_is_pre_order : IsPreOrder compare
  /-- Hash function on vertices. -/
  hash : V → ℤ
  /-- Decidable Boolean equality test. -/
  equal : V → V → Bool
  /-- Boolean equality reflects propositional equality. -/
  equal_iff : ∀ x y, equal x y = true ↔ x = y

namespace Comparable

/-- Every `Comparable V` supplies a computable `DecidableEq V` instance. -/
def toDecidableEq {V : Type*} (C : Comparable V) : DecidableEq V :=
  fun x y => decidable_of_iff (C.equal x y = true) (C.equal_iff x y)

/-- `C.equal x y = false ↔ x ≠ y`. -/
theorem equal_eq_false_iff {V : Type*} (C : Comparable V) (x y : V) :
    C.equal x y = false ↔ x ≠ y := by
  rw [← Bool.not_eq_true, C.equal_iff]

/-- Reflexivity of `C.equal`. -/
@[simp]
theorem equal_refl {V : Type*} (C : Comparable V) (x : V) : C.equal x x = true :=
  (C.equal_iff x x).mpr rfl

/-- Standard `Comparable` instance for any linearly ordered type with a hash function. -/
def ofLinearOrder {V : Type*} [LinearOrder V] (hash : V → ℤ) : Comparable V where
  compare := linearOrderCompare
  compare_is_pre_order := isPreOrder_linearOrderCompare
  hash := hash
  equal x y := decide (x = y)
  equal_iff x y := by simp

end Comparable

/-- OCamlgraph `ORDERED_TYPE_DFT` module signature (`main.tex:467-472`). -/
structure OrderedTypeDft (E : Type*) where
  /-- Preorder comparison function on edge labels. -/
  compare : E → E → ℤ
  /-- GOSPEL axiom `pre_order_compare : is_pre_order compare`. -/
  compare_is_pre_order : IsPreOrder compare
  /-- Default edge label. -/
  default : E

namespace OrderedTypeDft

/-- Standard `OrderedTypeDft` instance for any linearly ordered type with a default value. -/
def ofLinearOrder {E : Type*} [LinearOrder E] (default : E) : OrderedTypeDft E where
  compare := linearOrderCompare
  compare_is_pre_order := isPreOrder_linearOrderCompare
  default := default

end OrderedTypeDft

/-- `IntComparable` from Section 3 (`main.tex:396-402`). -/
def intComparable : Comparable ℤ :=
  Comparable.ofLinearOrder id

/-- `IntComparable` viewed as `ORDERED_TYPE_DFT` (`main.tex:396-402`). -/
def intOrderedTypeDft : OrderedTypeDft ℤ :=
  OrderedTypeDft.ofLinearOrder 0

/-- Lexicographic comparator `VE.compare` on vertex-label pairs (`main.tex:482-488`). -/
def veCompare {V E : Type*} (cV : Comparable V) (cE : OrderedTypeDft E)
    (p₁ p₂ : V × E) : ℤ :=
  let cv := cV.compare p₁.1 p₂.1
  if cv ≠ 0 then cv else cE.compare p₁.2 p₂.2

/-- Proof of `VE.pre_order_compare` (`main.tex:487`): lexicographic comparison of
vertex-edge pairs preserves `IsPreOrder`. -/
theorem isPreOrder_veCompare {V E : Type*} (cV : Comparable V) (cE : OrderedTypeDft E) :
    IsPreOrder (veCompare cV cE) := by
  have hV := cV.compare_is_pre_order
  have hE := cE.compare_is_pre_order
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ⟨x, y⟩
    simp [veCompare, hV.refl x, hE.refl y]
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    dsimp only [veCompare]
    by_cases hv : cV.compare x₁ x₂ = 0
    · have hv' : cV.compare x₂ x₁ = 0 := (hV.eq_zero_symm x₁ x₂).mp hv
      simp [hv, hv', hE.lt_iff_gt]
    · have hv' : cV.compare x₂ x₁ ≠ 0 := fun h0 => hv ((hV.eq_zero_symm x₁ x₂).mpr h0)
      simp [hv, hv', hV.lt_iff_gt]
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    dsimp only [veCompare]
    by_cases hv : cV.compare x₁ x₂ = 0
    · have hv' : cV.compare x₂ x₁ = 0 := (hV.eq_zero_symm x₁ x₂).mp hv
      simp [hv, hv', hE.eq_zero_symm]
    · have hv' : cV.compare x₂ x₁ ≠ 0 := fun h0 => hv ((hV.eq_zero_symm x₁ x₂).mpr h0)
      simp [hv, hv']
  · intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨x₃, y₃⟩ h12 h23
    dsimp only [veCompare] at h12 h23 ⊢
    by_cases hv12 : cV.compare x₁ x₂ = 0
    · simp only [hv12, ne_eq, not_true_eq_false, ↓reduceIte] at h12
      by_cases hv23 : cV.compare x₂ x₃ = 0
      · simp only [hv23, ne_eq, not_true_eq_false, ↓reduceIte] at h23
        have hv13 : cV.compare x₁ x₃ = 0 := hV.eq_zero_trans hv12 hv23
        simp only [hv13, ne_eq, not_true_eq_false, ↓reduceIte]
        exact hE.le_trans y₁ y₂ y₃ h12 h23
      · simp only [hv23, ne_eq, not_false_eq_true, ↓reduceIte] at h23
        have hlt23 : cV.compare x₂ x₃ < 0 := lt_of_le_of_ne h23 hv23
        have hlt13 : cV.compare x₁ x₃ < 0 := hV.lt_of_eq_zero_of_lt hv12 hlt23
        have hv13 : cV.compare x₁ x₃ ≠ 0 := ne_of_lt hlt13
        simp only [hv13, ne_eq, not_false_eq_true, ↓reduceIte]
        exact le_of_lt hlt13
    · simp only [hv12, ne_eq, not_false_eq_true, ↓reduceIte] at h12
      have hlt12 : cV.compare x₁ x₂ < 0 := lt_of_le_of_ne h12 hv12
      by_cases hv23 : cV.compare x₂ x₃ = 0
      · have hlt13 : cV.compare x₁ x₃ < 0 := hV.lt_of_lt_of_eq_zero hlt12 hv23
        have hv13 : cV.compare x₁ x₃ ≠ 0 := ne_of_lt hlt13
        simp only [hv13, ne_eq, not_false_eq_true, ↓reduceIte]
        exact le_of_lt hlt13
      · simp only [hv23, ne_eq, not_false_eq_true, ↓reduceIte] at h23
        have hlt23 : cV.compare x₂ x₃ < 0 := lt_of_le_of_ne h23 hv23
        have hlt13 : cV.compare x₁ x₃ < 0 := hV.lt_trans hlt12 hlt23
        have hv13 : cV.compare x₁ x₃ ≠ 0 := ne_of_lt hlt13
        simp only [hv13, ne_eq, not_false_eq_true, ↓reduceIte]
        exact le_of_lt hlt13

/-! ### Section 4.1: Sequence-List Membership Lemma (`main.tex:522-523`) -/

/-- Sequence membership corresponding to GOSPEL `Seq.mem e (of_list l)` (`main.tex:522-523`):
an element belongs to the indexed sequence `l.toArray` iff it occurs at some valid index. -/
theorem eq_seq_list {α : Type*} (l : List α) (e : α) (h : e ∈ l) :
    ∃ (i : ℕ) (hi : i < l.toArray.size), l.toArray[i]'hi = e := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  exact ⟨i, by simpa using hi, by simp⟩

/-! ### Section 4.2: Abstract Graph Model and Signature `T` (`main.tex:563-579`) -/

/-- Abstract GOSPEL model of a graph (`main.tex:567-570`): finite vertex domain `dom`,
finite successor sets `suc`, and domain-closure invariant. -/
@[ext]
structure GraphModel (V : Type*) where
  /-- Whether the graph is directed (`T.is_directed`). -/
  isDirected : Bool
  /-- Finite set of vertices belonging to the graph (`g.dom`). -/
  dom : Finset V
  /-- Finite set of successors of each vertex (`g.suc`). -/
  suc : V → Finset V
  /-- Closure invariant: every successor of a vertex in `dom` also lies in `dom`. -/
  mem_dom_of_mem_suc : ∀ {v₁ v₂}, v₁ ∈ dom → v₂ ∈ suc v₁ → v₂ ∈ dom

/-- Functor-argument interface `T` separating graph algorithms from underlying graph
data structures (`main.tex:563-579`). -/
structure GraphOps (V : Type*) (G : Type*) where
  /-- Whether graphs of type `G` are directed. -/
  isDirected : Bool
  /-- Vertex comparison, hashing, and equality operations (`module V : COMPARABLE`). -/
  vertex : Comparable V
  /-- GOSPEL logical model `(dom, suc)` of a concrete graph value. -/
  model : G → GraphModel V
  /-- Directionality agrees with the model. -/
  is_directed_eq : ∀ g, (model g).isDirected = isDirected
  /-- Executable successor list (`G.succ g v`). -/
  succ : G → V → List V
  /-- Specification of `succ` (`main.tex:573-575`). -/
  mem_succ_iff : ∀ g v, v ∈ (model g).dom → ∀ v', v' ∈ succ g v ↔ v' ∈ (model g).suc v
  /-- Executable list of all vertices (`G.all g`). -/
  all : G → List V
  /-- Specification of `all` (`main.tex:577-578`). -/
  mem_all_iff : ∀ g v, v ∈ all g ↔ v ∈ (model g).dom

namespace GraphOps

/-- First postcondition of `T.succ` (`main.tex:574`): every returned successor is in `g.dom`. -/
theorem mem_dom_of_mem_succ {V G : Type*} (ops : GraphOps V G) (g : G) {v v' : V}
    (hv : v ∈ (ops.model g).dom) (hv' : v' ∈ ops.succ g v) : v' ∈ (ops.model g).dom :=
  (ops.model g).mem_dom_of_mem_suc hv ((ops.mem_succ_iff g v hv v').mp hv')

end GraphOps

/-! ### Section 4.2–4.3: Edges, Paths, Cycles, and Reachability (`main.tex:626-685`) -/

namespace GraphModel

variable {V : Type*}

/-- Edge predicate (`main.tex:626-627`): `g.Edge v₁ v₂ ↔ v₂ ∈ g.suc v₁`. -/
def Edge (g : GraphModel V) (v₁ v₂ : V) : Prop :=
  v₂ ∈ g.suc v₁

/-- Characterization of `GraphModel.Edge`. -/
theorem edge_iff (g : GraphModel V) (v₁ v₂ : V) : g.Edge v₁ v₂ ↔ v₂ ∈ g.suc v₁ := by
  rfl

/-- Domain closure stated in terms of `GraphModel.Edge`. -/
theorem mem_dom_of_edge (g : GraphModel V) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ g.dom) (he : g.Edge v₁ v₂) : v₂ ∈ g.dom :=
  g.mem_dom_of_mem_suc hv₁ he

/-- Domain-restricted edge relation on vertices in `g.dom`. -/
def DomEdge (g : GraphModel V) (v₁ v₂ : V) : Prop :=
  v₁ ∈ g.dom ∧ g.Edge v₁ v₂

/-- Characterization of `GraphModel.DomEdge`. -/
theorem domEdge_iff (g : GraphModel V) (v₁ v₂ : V) :
    g.DomEdge v₁ v₂ ↔ v₁ ∈ g.dom ∧ g.Edge v₁ v₂ := by
  rfl

/-- Underlying Mathlib `Digraph V` of a `GraphModel V`. -/
def toDigraph (g : GraphModel V) : Digraph V where
  Adj := g.Edge

/-- Induced Mathlib `Digraph` on the subtype of vertices `{v // v ∈ g.dom}`. -/
def toDomDigraph (g : GraphModel V) : Digraph {v // v ∈ g.dom} where
  Adj v₁ v₂ := g.Edge v₁.1 v₂.1

/-- Adjacency in `toDigraph` is `g.Edge`. -/
@[simp]
theorem toDigraph_adj (g : GraphModel V) (v₁ v₂ : V) : g.toDigraph.Adj v₁ v₂ ↔ g.Edge v₁ v₂ :=
  Iff.rfl

/-- Adjacency in `toDomDigraph` is `g.Edge` on underlying vertices. -/
@[simp]
theorem toDomDigraph_adj (g : GraphModel V) (v₁ v₂ : {v // v ∈ g.dom}) :
    g.toDomDigraph.Adj v₁ v₂ ↔ g.Edge v₁.1 v₂.1 :=
  Iff.rfl

/-- Path predicate (`main.tex:629-635`): `l` represents a path from `v₁` to `v₂` in `g`
(not containing the initial vertex `v₁`, ending at `v₂` when nonempty). -/
def IsPath (g : GraphModel V) (v₁ : V) (l : List V) (v₂ : V) : Prop :=
  if h : l.length = 0 then v₁ = v₂
  else
    g.Edge v₁ (l[0]'(Nat.pos_of_ne_zero h)) ∧
    l[l.length - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero h) Nat.one_pos) = v₂ ∧
    v₁ ∈ g.dom ∧
    ∀ (i : ℕ) (hi : i + 1 < l.length), g.Edge l[i] l[i + 1]

/-- An empty list is a path from `v₁` to `v₂` iff `v₁ = v₂`. -/
@[simp]
theorem isPath_nil_iff (g : GraphModel V) (v₁ v₂ : V) :
    g.IsPath v₁ [] v₂ ↔ v₁ = v₂ := by
  simp [IsPath]

/-- Explicit characterization of `IsPath` for a nonempty list (`main.tex:631-635`). -/
theorem isPath_of_ne_nil_iff (g : GraphModel V) (v₁ : V) {l : List V} (hl : l ≠ []) (v₂ : V) :
    g.IsPath v₁ l v₂ ↔
      g.Edge v₁ (l[0]'(List.length_pos_iff.mpr hl)) ∧
      l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hl) Nat.one_pos) = v₂ ∧
      v₁ ∈ g.dom ∧
      ∀ (i : ℕ) (hi : i + 1 < l.length), g.Edge l[i] l[i + 1] := by
  have hlen : l.length ≠ 0 := by simpa using hl
  simp [IsPath, hlen]

/-- Recursive characterization of `IsPath` on a cons list. -/
theorem isPath_cons_iff (g : GraphModel V) (v₁ x : V) (xs : List V) (v₂ : V) :
    g.IsPath v₁ (x :: xs) v₂ ↔ g.Edge v₁ x ∧ v₁ ∈ g.dom ∧ g.IsPath x xs v₂ := by
  rw [isPath_of_ne_nil_iff g v₁ (List.cons_ne_nil x xs) v₂]
  cases xs with
  | nil =>
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.getElem_cons_zero,
      Nat.sub_self, isPath_nil_iff]
    constructor
    · rintro ⟨he, rfl, hdom, _⟩
      exact ⟨he, hdom, rfl⟩
    · rintro ⟨he, hdom, rfl⟩
      refine ⟨he, rfl, hdom, ?_⟩
      intro i hi
      omega
  | cons y ys =>
    rw [isPath_of_ne_nil_iff g x (List.cons_ne_nil y ys) v₂]
    constructor
    · rintro ⟨he, hlast, hdom, hstep⟩
      have hxdom : x ∈ g.dom := g.mem_dom_of_mem_suc hdom he
      have hxy : g.Edge x y := hstep 0 (by simp)
      refine ⟨he, hdom, hxy, ?_, hxdom, ?_⟩
      · simpa using hlast
      · intro i hi
        exact hstep (i + 1) (by simpa using Nat.succ_lt_succ hi)
    · rintro ⟨he, hdom, hxy, hlast, _, hstep⟩
      refine ⟨he, ?_, hdom, ?_⟩
      · simpa using hlast
      · intro i hi
        cases i with
        | zero => simpa using hxy
        | succ k =>
          exact hstep k (by simpa using Nat.lt_of_succ_lt_succ hi)

/-- A single-step edge from a domain vertex forms a one-element path. -/
theorem isPath_singleton_iff (g : GraphModel V) (v₁ v₂ : V) :
    g.IsPath v₁ [v₂] v₂ ↔ g.Edge v₁ v₂ ∧ v₁ ∈ g.dom := by
  simp [isPath_cons_iff]

/-- Every vertex appearing in a path from a vertex in `g.dom` belongs to `g.dom`. -/
theorem mem_dom_of_mem_isPath (g : GraphModel V) {v₁ v₂ : V} {l : List V}
    (hp : g.IsPath v₁ l v₂) {u : V} (hu : u ∈ l) : u ∈ g.dom := by
  induction l generalizing v₁ with
  | nil => cases hu
  | cons x xs ih =>
    rw [isPath_cons_iff] at hp
    rcases hp with ⟨he, hdom, hxs⟩
    have hxdom : x ∈ g.dom := g.mem_dom_of_mem_suc hdom he
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact hxdom
    · exact ih hxs hmem

/-- The endpoint of a path starting in `g.dom` belongs to `g.dom`. -/
theorem target_mem_dom_of_isPath (g : GraphModel V) {v₁ v₂ : V} {l : List V}
    (hv₁ : v₁ ∈ g.dom) (hp : g.IsPath v₁ l v₂) : v₂ ∈ g.dom := by
  induction l generalizing v₁ with
  | nil =>
    rw [isPath_nil_iff] at hp
    exact hp ▸ hv₁
  | cons x xs ih =>
    rw [isPath_cons_iff] at hp
    exact ih (g.mem_dom_of_mem_suc hp.2.1 hp.1) hp.2.2

/-- Concatenation of paths. -/
theorem isPath_append (g : GraphModel V) {v₁ v₂ v₃ : V} {l₁ l₂ : List V}
    (h₁ : g.IsPath v₁ l₁ v₂) (h₂ : g.IsPath v₂ l₂ v₃) :
    g.IsPath v₁ (l₁ ++ l₂) v₃ := by
  induction l₁ generalizing v₁ with
  | nil =>
    rw [isPath_nil_iff] at h₁
    simpa [h₁] using h₂
  | cons x xs ih =>
    rw [isPath_cons_iff] at h₁
    rw [List.cons_append, isPath_cons_iff]
    exact ⟨h₁.1, h₁.2.1, ih h₁.2.2⟩

/-- Bridge to `Cslib.Foundations.Data.List.IsChainFromTo`: when `v₁ ∈ g.dom`, `g.IsPath v₁ l v₂`
is equivalent to `(v₁ :: l).IsChainFromTo g.Edge v₁ v₂`. -/
theorem isPath_iff_isChainFromTo (g : GraphModel V) {v₁ v₂ : V} {l : List V}
    (hv₁ : v₁ ∈ g.dom) :
    g.IsPath v₁ l v₂ ↔ (v₁ :: l).IsChainFromTo g.Edge v₁ v₂ := by
  induction l generalizing v₁ with
  | nil =>
    simp only [isPath_nil_iff]
    constructor
    · rintro rfl
      exact List.isChainFromTo_singleton
    · intro hc
      have hlast := hc.getLast_eq
      simpa using hlast
  | cons x xs ih =>
    rw [isPath_cons_iff]
    constructor
    · rintro ⟨he, _, hxs⟩
      have hxdom : x ∈ g.dom := g.mem_dom_of_mem_suc hv₁ he
      exact ((ih hxdom).mp hxs).cons he
    · intro hc
      have hstep : g.Edge v₁ x := (List.isChain_cons_cons.mp hc.isChain).1
      have hsub : (x :: xs).IsChainFromTo g.Edge x v₂ := hc.of_cons_cons
      have hxdom : x ∈ g.dom := g.mem_dom_of_mem_suc hv₁ hstep
      exact ⟨hstep, hv₁, (ih hxdom).mpr hsub⟩

/-- Cycle predicate (`main.tex:662-664`): `l` is a nonempty path from its last vertex to itself. -/
def IsCycle (g : GraphModel V) (l : List V) : Prop :=
  ∃ (h : l ≠ []),
    g.IsPath (l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos)) l
      (l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos))

/-- The empty list is never a cycle. -/
@[simp]
theorem not_isCycle_nil (g : GraphModel V) : ¬ g.IsCycle [] := by
  rintro ⟨h, _⟩
  exact h rfl

/-- Characterization of `GraphModel.IsCycle` for a nonempty list (`main.tex:662-664`). -/
theorem isCycle_of_ne_nil_iff (g : GraphModel V) {l : List V} (hne : l ≠ []) :
    g.IsCycle l ↔
      g.IsPath (l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)) l
        (l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)) := by
  constructor
  · rintro ⟨_, hp⟩
    exact hp
  · intro hp
    exact ⟨hne, hp⟩

/-- Every vertex in a cycle belongs to `g.dom`. -/
theorem mem_dom_of_mem_isCycle (g : GraphModel V) {l : List V} (hc : g.IsCycle l)
    {u : V} (hu : u ∈ l) : u ∈ g.dom := by
  obtain ⟨_, hp⟩ := hc
  exact g.mem_dom_of_mem_isPath hp hu

/-- Reachability predicate (`main.tex:683-684`): there exists a path from `v₁` to `v₂`. -/
def HasPath (g : GraphModel V) (v₁ v₂ : V) : Prop :=
  ∃ p, g.IsPath v₁ p v₂

/-- Characterization of `GraphModel.HasPath`. -/
theorem hasPath_iff (g : GraphModel V) (v₁ v₂ : V) :
    g.HasPath v₁ v₂ ↔ ∃ p, g.IsPath v₁ p v₂ := by
  rfl

/-- Reflexivity of `HasPath`. -/
theorem hasPath_refl (g : GraphModel V) (v : V) : g.HasPath v v :=
  ⟨[], by simp⟩

/-- Transitivity of `HasPath`. -/
theorem hasPath_trans (g : GraphModel V) {v₁ v₂ v₃ : V}
    (h₁ : g.HasPath v₁ v₂) (h₂ : g.HasPath v₂ v₃) : g.HasPath v₁ v₃ := by
  obtain ⟨p₁, hp₁⟩ := h₁
  obtain ⟨p₂, hp₂⟩ := h₂
  exact ⟨p₁ ++ p₂, g.isPath_append hp₁ hp₂⟩

/-- Extending a path by one outgoing edge from a domain vertex. -/
theorem hasPath_of_edge (g : GraphModel V) {v₁ v₂ : V}
    (hv₁ : v₁ ∈ g.dom) (he : g.Edge v₁ v₂) : g.HasPath v₁ v₂ :=
  ⟨[v₂], (g.isPath_singleton_iff v₁ v₂).mpr ⟨he, hv₁⟩⟩

/-- Extending reachability along an outgoing edge. -/
theorem hasPath_step (g : GraphModel V) {v₁ v₂ v₃ : V}
    (hv₁ : v₁ ∈ g.dom) (h : g.HasPath v₁ v₂) (he : g.Edge v₂ v₃) : g.HasPath v₁ v₃ := by
  obtain ⟨p, hp⟩ := h
  have hv₂ : v₂ ∈ g.dom := g.target_mem_dom_of_isPath hv₁ hp
  exact g.hasPath_trans ⟨p, hp⟩ (g.hasPath_of_edge hv₂ he)

/-- Bridge to Mathlib `Relation.ReflTransGen`: for `v₁ ∈ g.dom`, `HasPath` coincides with
the reflexive-transitive closure of `Edge`. -/
theorem hasPath_iff_reflTransGen (g : GraphModel V) {v₁ v₂ : V} (hv₁ : v₁ ∈ g.dom) :
    g.HasPath v₁ v₂ ↔ Relation.ReflTransGen g.Edge v₁ v₂ := by
  constructor
  · rintro ⟨p, hp⟩
    exact ((g.isPath_iff_isChainFromTo hv₁).mp hp).reflTransGen
  · intro hrt
    induction hrt with
    | refl => exact g.hasPath_refl v₁
    | tail _ hbc ih => exact g.hasPath_step hv₁ ih hbc

/-- Nonempty paths correspond to `Relation.TransGen` of `DomEdge`. -/
theorem exists_ne_nil_isPath_iff_transGen (g : GraphModel V) (v₁ v₂ : V) :
    (∃ l, l ≠ [] ∧ g.IsPath v₁ l v₂) ↔ Relation.TransGen g.DomEdge v₁ v₂ := by
  constructor
  · rintro ⟨l, hne, hp⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons x xs =>
      rw [isPath_cons_iff] at hp
      rcases hp with ⟨he, hv₁, hxs⟩
      have htail : ∀ {u w : V} {p : List V}, g.IsPath u p w →
          Relation.ReflTransGen g.DomEdge u w := by
        intro u w p hp'
        induction p generalizing u with
        | nil =>
          rw [isPath_nil_iff] at hp'
          rw [hp']
        | cons y ys ih =>
          rw [isPath_cons_iff] at hp'
          exact Relation.ReflTransGen.head ⟨hp'.2.1, hp'.1⟩ (ih hp'.2.2)
      exact Relation.TransGen.head' ⟨hv₁, he⟩ (htail hxs)
  · intro htg
    induction htg with
    | @single b h =>
      exact ⟨[b], List.cons_ne_nil _ _, (g.isPath_singleton_iff _ _).mpr ⟨h.2, h.1⟩⟩
    | @tail b c _ hbc ih =>
      obtain ⟨l, hne, hp⟩ := ih
      refine ⟨l ++ [c], List.append_ne_nil_of_left_ne_nil hne _, ?_⟩
      exact g.isPath_append hp ((g.isPath_singleton_iff b c).mpr ⟨hbc.2, hbc.1⟩)

/-- A `GraphModel` contains a cycle iff its domain edge relation is not acyclic. -/
theorem exists_isCycle_iff_not_acyclic (g : GraphModel V) :
    (∃ l, g.IsCycle l) ↔ ¬ Relation.Acyclic g.DomEdge := by
  constructor
  · rintro ⟨l, hne, hp⟩ hacyc
    have htg : Relation.TransGen g.DomEdge
        (l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos))
        (l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos)) :=
      (g.exists_ne_nil_isPath_iff_transGen _ _).mp ⟨l, hne, hp⟩
    exact hacyc.irrefl _ htg
  · intro hnot
    by_contra hno
    apply hnot
    refine ⟨fun v hv => ?_⟩
    obtain ⟨l, hne, hp⟩ := (g.exists_ne_nil_isPath_iff_transGen v v).mpr hv
    have hlast : l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) = v := by
      have hp' := (g.isPath_of_ne_nil_iff v hne v).mp hp
      exact hp'.2.1
    apply hno
    refine ⟨l, hne, ?_⟩
    simpa [hlast] using hp

end GraphModel

end Papers.arxiv_2207_09854
