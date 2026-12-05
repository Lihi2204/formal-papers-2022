module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Sedlár, Johann J. Wannenburg,
   "One-sorted Program Algebras", arXiv:2205.03311, https://arxiv.org/abs/2205.03311. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Kleene
public import Mathlib.Algebra.Order.Quantale
public import Mathlib.Basic.Rel
public import Mathlib.Logic.Relation
public import Mathlib.Order.BooleanAlgebra.Defs

import Mathlib.Data.Set.Lattice.Bounded
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Core Definitions for One-sorted Program Algebras

This file defines the algebraic structures studied in Igor Sedlár and Johann J. Wannenburg,
*One-sorted Program Algebras* (`arXiv:2205.03311`), building directly on Mathlib's
`KleeneAlgebra`, `BooleanAlgebra`, `SetRel`, `Relation.ReflTransGen`, and `IsQuantale`.

## Main definitions

- `KAT`: Kleene algebra with tests (Section 2, `sec:KAT`).
- `JoinCompleteKA`: join-complete Kleene algebra (Section 7, `sec:residual`).
- `RelKA`, `SubRelKA`, `RelKAT`: full and general relational Kleene algebras and relational
  Kleene algebras with tests (Section 2, `sec:KAT`).
- `Predomain`, `DomainOp`, `KAD`: predomain operations, domain operations, and Kleene algebras
  with domain (Section 3, `sec:KAD`).
- `KAt`: one-sorted Kleene algebras with tests (Section 4, `sec:KAt`).
- `SKAt`: strong one-sorted Kleene algebras with tests (Section 5, `sec:ext`).
- `ExpandsTo`: expansion of a `KAT` to a `KAt` (Section 6, `sec:embedding`).
- `ResKA`, `ResKAt`: residuated Kleene algebras and residuated one-sorted KATs
  (Section 7, `sec:residual`).
- `zero_eq_bot`, `le_zero_iff_eq_zero`, `add_eq_zero_iff`, `zero_le_idem`: idempotent semiring
  zero helpers used across the formalization.
-/

public section

namespace Papers.arxiv_2205_03311

open scoped Computability

universe u

/-! ### Basic Kleene algebra helpers -/

/-- In an idempotent semiring, `0` coincides with the bottom element `⊥`. -/
theorem zero_eq_bot {K : Type u} [IdemSemiring K] : (0 : K) = ⊥ :=
  le_antisymm (by rw [← add_eq_right_iff_le, zero_add]) bot_le

/-- In an idempotent semiring, `x ≤ 0` holds if and only if `x = 0`. -/
theorem le_zero_iff_eq_zero {K : Type u} [IdemSemiring K] {x : K} : x ≤ 0 ↔ x = 0 := by
  rw [zero_eq_bot, le_bot_iff]

/-- In an idempotent semiring, `x + y = 0` holds if and only if `x = 0` and `y = 0`. -/
theorem add_eq_zero_iff {K : Type u} [IdemSemiring K] {x y : K} :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← le_zero_iff_eq_zero, add_le_iff, le_zero_iff_eq_zero, le_zero_iff_eq_zero]

/-- In an idempotent semiring, `0 ≤ x` for every element `x`. -/
theorem zero_le_idem {K : Type u} [IdemSemiring K] (x : K) : (0 : K) ≤ x := by
  rw [zero_eq_bot]
  exact bot_le

/-- Equivalence between Mathlib's `KleeneAlgebra` star induction laws and Kozen's form
`y + x * z ≤ z → x∗ * y ≤ z` (Section 2, Definition 1). -/
theorem kstar_mul_le_of_add_le {K : Type u} [KleeneAlgebra K] {x y z : K}
    (h : y + x * z ≤ z) : x∗ * y ≤ z := by
  rw [add_le_iff] at h
  exact kstar_mul_le h.1 h.2

/-- Right-hand form of Kozen's Kleene star induction law `y + z * x ≤ z → y * x∗ ≤ z`
(Section 2, Definition 1). -/
theorem mul_kstar_le_of_add_le {K : Type u} [KleeneAlgebra K] {x y z : K}
    (h : y + z * x ≤ z) : y * x∗ ≤ z := by
  rw [add_le_iff] at h
  exact mul_kstar_le h.1 h.2

/-- Left unfolding inequality `1 + x * x∗ ≤ x∗` (Section 2, Definition 1). -/
theorem one_add_mul_kstar_le {K : Type u} [KleeneAlgebra K] (x : K) : 1 + x * x∗ ≤ x∗ :=
  add_le one_le_kstar mul_kstar_le_kstar

/-- Right unfolding inequality `1 + x∗ * x ≤ x∗` (Section 2, Definition 1). -/
theorem one_add_kstar_mul_le {K : Type u} [KleeneAlgebra K] (x : K) : 1 + x∗ * x ≤ x∗ :=
  add_le one_le_kstar kstar_mul_le_kstar

/-! ### Section 2: Kleene algebras with tests (KAT) -/

/-- A *Kleene algebra with tests* (KAT) on a Kleene algebra `K` consists of a test subset
`tests ⊆ K` closed under `0`, `1`, `+`, `*`, and complement `neg`, such that
`(tests, *, +, neg, 1, 0)` forms a Boolean algebra (Section 2, `sec:KAT`, Definition 1). -/
@[ext]
structure KAT (K : Type u) [KleeneAlgebra K] where
  /-- The carrier set `B ⊆ K` of tests. -/
  tests : Set K
  /-- Boolean complementation on tests (totalized on `K`). -/
  neg : K → K
  /-- `0` is a test. -/
  zero_mem : (0 : K) ∈ tests
  /-- `1` is a test. -/
  one_mem : (1 : K) ∈ tests
  /-- Tests are closed under `+`. -/
  add_mem : ∀ {x y : K}, x ∈ tests → y ∈ tests → x + y ∈ tests
  /-- Tests are closed under `*`. -/
  mul_mem : ∀ {x y : K}, x ∈ tests → y ∈ tests → x * y ∈ tests
  /-- Tests are closed under `neg`. -/
  neg_mem : ∀ {x : K}, x ∈ tests → neg x ∈ tests
  /-- Every test lies in the negative cone (`x ≤ 1`). -/
  le_one : ∀ {x : K}, x ∈ tests → x ≤ 1
  /-- Every test is multiplicatively idempotent (`x * x = x`). -/
  mul_self : ∀ {x : K}, x ∈ tests → x * x = x
  /-- Excluded middle on tests (`neg x + x = 1`). -/
  neg_add : ∀ {x : K}, x ∈ tests → neg x + x = 1
  /-- Non-contradiction on tests (`neg x * x = 0`). -/
  neg_mul : ∀ {x : K}, x ∈ tests → neg x * x = 0

namespace KAT

section

variable {K : Type u} [KleeneAlgebra K]

/-- Bundled element of the test algebra `B` of a `KAT`. -/
@[ext]
structure Test (ℬ : KAT K) where
  /-- Underlying Kleene algebra element. -/
  val : K
  /-- Membership in the test set `ℬ.tests`. -/
  mem : val ∈ ℬ.tests

/-- Multiplying on the right by a test decreases an element. -/
theorem mul_le_left (ℬ : KAT K) {x y : K} (hy : y ∈ ℬ.tests) : x * y ≤ x := by
  calc x * y ≤ x * 1 := mul_right_mono (ℬ.le_one hy)
    _ = x := mul_one x

/-- Multiplying on the left by a test decreases an element. -/
theorem mul_le_right (ℬ : KAT K) {x y : K} (hx : x ∈ ℬ.tests) : x * y ≤ y := by
  calc x * y ≤ 1 * y := mul_left_mono (ℬ.le_one hx)
    _ = y := one_mul y

/-- A test below both `x` and `y` lies below `x * y`. -/
theorem le_mul_of_le (ℬ : KAT K) {x y z : K} (hz : z ∈ ℬ.tests) (hxz : z ≤ x) (hyz : z ≤ y) :
    z ≤ x * y := by
  calc z = z * z := (ℬ.mul_self hz).symm
    _ ≤ x * y := mul_le_mul' hxz hyz

/-- Multiplication is commutative on tests. -/
theorem mul_comm (ℬ : KAT K) {x y : K} (hx : x ∈ ℬ.tests) (hy : y ∈ ℬ.tests) :
    x * y = y * x := by
  apply le_antisymm
  · exact ℬ.le_mul_of_le (ℬ.mul_mem hx hy) (ℬ.mul_le_right hx) (ℬ.mul_le_left hy)
  · exact ℬ.le_mul_of_le (ℬ.mul_mem hy hx) (ℬ.mul_le_right hy) (ℬ.mul_le_left hx)

/-- Right-handed excluded middle `x + neg x = 1` on tests. -/
theorem add_neg (ℬ : KAT K) {x : K} (hx : x ∈ ℬ.tests) : x + ℬ.neg x = 1 := by
  rw [add_comm, ℬ.neg_add hx]

/-- Right-handed non-contradiction `x * neg x = 0` on tests. -/
theorem mul_neg (ℬ : KAT K) {x : K} (hx : x ∈ ℬ.tests) : x * ℬ.neg x = 0 := by
  rw [ℬ.mul_comm hx (ℬ.neg_mem hx), ℬ.neg_mul hx]

/-- Uniqueness of Boolean complements in the test subalgebra of a `KAT`. -/
theorem neg_eq_of_isCompl (ℬ : KAT K) {x y : K} (hx : x ∈ ℬ.tests) (hy : y ∈ ℬ.tests)
    (hadd : y + x = 1) (hmul : y * x = 0) : y = ℬ.neg x := by
  have h1 : y ≤ ℬ.neg x := by
    calc y = y * 1 := (mul_one y).symm
      _ = y * (ℬ.neg x + x) := by rw [ℬ.neg_add hx]
      _ = y * ℬ.neg x + y * x := mul_add _ _ _
      _ = y * ℬ.neg x := by rw [hmul, add_zero]
      _ ≤ ℬ.neg x := ℬ.mul_le_right hy
  have h2 : ℬ.neg x ≤ y := by
    calc ℬ.neg x = ℬ.neg x * 1 := (mul_one _).symm
      _ = ℬ.neg x * (y + x) := by rw [hadd]
      _ = ℬ.neg x * y + ℬ.neg x * x := mul_add _ _ _
      _ = ℬ.neg x * y := by rw [ℬ.neg_mul hx, add_zero]
      _ ≤ y := ℬ.mul_le_right (ℬ.neg_mem hx)
  exact le_antisymm h1 h2

/-- The test elements of a `KAT` form a genuine `BooleanAlgebra` with `⊔ = +`, `⊓ = *`,
`⊤ = 1`, `⊥ = 0`, and `ᶜ = neg`. -/
instance instBooleanAlgebraTest (ℬ : KAT K) : BooleanAlgebra ℬ.Test where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Test.ext (le_antisymm h1 h2)
  sup a b := ⟨a.val + b.val, ℬ.add_mem a.mem b.mem⟩
  le_sup_left a b := by
    change a.val ≤ a.val + b.val
    rw [add_eq_sup]
    exact le_sup_left
  le_sup_right a b := by
    change b.val ≤ a.val + b.val
    rw [add_eq_sup]
    exact le_sup_right
  sup_le _ _ _ ha hb := add_le ha hb
  inf a b := ⟨a.val * b.val, ℬ.mul_mem a.mem b.mem⟩
  inf_le_left _ b := ℬ.mul_le_left b.mem
  inf_le_right a _ := ℬ.mul_le_right a.mem
  le_inf a _ _ ha hb := ℬ.le_mul_of_le a.mem ha hb
  le_sup_inf a b c := by
    change (a.val + b.val) * (a.val + c.val) ≤ a.val + b.val * c.val
    have h1 : (a.val + b.val) * (a.val + c.val) =
        a.val * a.val + a.val * c.val + b.val * a.val + b.val * c.val := by
      rw [add_mul, mul_add, mul_add, ← add_assoc]
    rw [h1, ℬ.mul_self a.mem]
    refine add_le (add_le (add_le ?_ ?_) ?_) ?_
    · rw [add_eq_sup]; exact le_sup_left
    · exact (ℬ.mul_le_left c.mem).trans (by rw [add_eq_sup]; exact le_sup_left)
    · exact (ℬ.mul_le_right b.mem).trans (by rw [add_eq_sup]; exact le_sup_left)
    · rw [add_eq_sup]; exact le_sup_right
  top := ⟨1, ℬ.one_mem⟩
  bot := ⟨0, ℬ.zero_mem⟩
  le_top a := ℬ.le_one a.mem
  bot_le a := zero_le_idem a.val
  compl a := ⟨ℬ.neg a.val, ℬ.neg_mem a.mem⟩
  sdiff a b := ⟨a.val * ℬ.neg b.val, ℬ.mul_mem a.mem (ℬ.neg_mem b.mem)⟩
  himp a b := ⟨ℬ.neg a.val + b.val, ℬ.add_mem (ℬ.neg_mem a.mem) b.mem⟩
  inf_compl_le_bot a := by
    change a.val * ℬ.neg a.val ≤ 0
    rw [ℬ.mul_neg a.mem]
  top_le_sup_compl a := by
    change 1 ≤ a.val + ℬ.neg a.val
    rw [ℬ.add_neg a.mem]
  sdiff_eq _ _ := rfl
  himp_eq a b := Test.ext (add_comm _ _)

/-- Constructing a `KAT` from any subset `B ⊆ K` equipped with a `BooleanAlgebra` structure
whose `⊔, ⊓, ⊤, ⊥` coincide with `+, *, 1, 0` in `K` (faithfulness to Definition 1). -/
noncomputable def ofBooleanSubalgebra (B : Set K) [ba : BooleanAlgebra B]
    (h0 : (⊥ : B).val = 0) (h1 : (⊤ : B).val = 1)
    (hsup : ∀ a b : B, (a ⊔ b).val = a.val + b.val)
    (hinf : ∀ a b : B, (a ⊓ b).val = a.val * b.val) : KAT K := by
  classical
  exact
    { tests := B
      neg := fun x ↦ if hx : x ∈ B then (⟨x, hx⟩ᶜ : B).val else x
      zero_mem := h0 ▸ (⊥ : B).property
      one_mem := h1 ▸ (⊤ : B).property
      add_mem := fun {x y} hx hy ↦ hsup ⟨x, hx⟩ ⟨y, hy⟩ ▸ (⟨x, hx⟩ ⊔ ⟨y, hy⟩ : B).property
      mul_mem := fun {x y} hx hy ↦ hinf ⟨x, hx⟩ ⟨y, hy⟩ ▸ (⟨x, hx⟩ ⊓ ⟨y, hy⟩ : B).property
      neg_mem := fun {x} hx ↦ by simp only [hx, ↓reduceDIte]; exact (⟨x, hx⟩ᶜ : B).property
      le_one := fun {x} hx ↦ by
        rw [← add_eq_right_iff_le, ← h1]
        have h := congrArg Subtype.val (sup_top_eq (a := (⟨x, hx⟩ : B)))
        rwa [hsup] at h
      mul_self := fun {x} hx ↦ by
        have h := congrArg Subtype.val (inf_idem (a := (⟨x, hx⟩ : B)))
        rwa [hinf] at h
      neg_add := fun {x} hx ↦ by
        simp only [hx, ↓reduceDIte]
        have h := congrArg Subtype.val (compl_sup_eq_top (x := (⟨x, hx⟩ : B)))
        rwa [hsup, h1] at h
      neg_mul := fun {x} hx ↦ by
        simp only [hx, ↓reduceDIte]
        have h := congrArg Subtype.val (compl_inf_eq_bot (a := (⟨x, hx⟩ : B)))
        rwa [hinf, h0] at h }

end

/-- Every Kleene algebra expands to a `KAT` with `B = {0, 1}` (Section 2, `sec:KAT`). -/
noncomputable def ofKleeneAlgebra (K : Type u) [KleeneAlgebra K] : KAT K := by
  classical
  exact
    { tests := {0, 1}
      neg := fun x ↦ if x = 0 then 1 else if x = 1 then 0 else x
      zero_mem := Set.mem_insert 0 {1}
      one_mem := Set.mem_insert_of_mem 0 rfl
      add_mem := by
        intro x y hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
      mul_mem := by
        intro x y hx hy
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
      neg_mem := by
        intro x hx
        rcases hx with rfl | rfl
        · simp
        · by_cases h : (1 : K) = 0 <;> simp [h]
      le_one := by
        intro x hx
        rcases hx with rfl | rfl
        · exact zero_le_idem 1
        · exact le_rfl
      mul_self := by
        intro x hx
        rcases hx with rfl | rfl <;> simp
      neg_add := by
        intro x hx
        rcases hx with rfl | rfl
        · simp
        · by_cases h : (1 : K) = 0 <;> simp [h]
      neg_mul := by
        intro x hx
        rcases hx with rfl | rfl
        · simp
        · by_cases h : (1 : K) = 0 <;> simp [h] }

end KAT

/-! ### Section 7: Join-complete Kleene algebra class -/

/-- A *join-complete Kleene algebra* (Section 7, `sec:residual`, `thm:KAexpands_toResKAt`):
a Kleene algebra that is a complete lattice in which right multiplication distributes over
arbitrary joins (`(sSup s) * y = ⨆ x ∈ s, x * y`). -/
class JoinCompleteKA (K : Type u) extends KleeneAlgebra K, CompleteLattice K where
  /-- Right multiplication distributes over arbitrary suprema (left-continuity of `*`). -/
  sSup_mul_distrib : ∀ (s : Set K) (y : K), sSup s * y = ⨆ x ∈ s, x * y

/-! ### Relational Kleene algebras and relational KATs (Section 2) -/

/-- The full Kleene algebra of binary relations over a state set `S`, backed by Mathlib's
`SetRel S S` (Section 2, `sec:KAT`). -/
@[ext]
structure RelKA (S : Type u) where
  /-- The underlying binary relation on `S`. -/
  rel : SetRel S S

namespace RelKA

variable {S : Type u}

/-- The full relational Kleene algebra `RelKA S` is a join-complete Kleene algebra
(and in particular a `KleeneAlgebra` and `CompleteLattice`). -/
instance instJoinCompleteKA : JoinCompleteKA (RelKA S) where
  zero := ⟨∅⟩
  one := ⟨SetRel.id⟩
  add R T := ⟨R.rel ∪ T.rel⟩
  mul R T := ⟨SetRel.comp R.rel T.rel⟩
  kstar R := ⟨{(a, b) | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R.rel) a b}⟩
  le R T := R.rel ⊆ T.rel
  lt R T := R.rel ⊂ T.rel
  sup R T := ⟨R.rel ∪ T.rel⟩
  inf R T := ⟨R.rel ∩ T.rel⟩
  top := ⟨Set.univ⟩
  bot := ⟨∅⟩
  sSup s := ⟨⋃ R ∈ s, R.rel⟩
  sInf s := ⟨⋂ R ∈ s, R.rel⟩
  nsmul n R := if n = 0 then ⟨∅⟩ else R
  nsmul_zero _ := rfl
  nsmul_succ n R := by
    cases n with
    | zero => exact RelKA.ext (Set.empty_union R.rel).symm
    | succ k => exact RelKA.ext (Set.union_self R.rel).symm
  add_assoc a b c := RelKA.ext (Set.union_assoc _ _ _)
  zero_add a := RelKA.ext (Set.empty_union _)
  add_zero a := RelKA.ext (Set.union_empty _)
  add_comm a b := RelKA.ext (Set.union_comm _ _)
  mul_assoc a b c := RelKA.ext (SetRel.comp_assoc _ _ _)
  zero_mul a := RelKA.ext (SetRel.empty_comp _)
  mul_zero a := RelKA.ext (SetRel.comp_empty _)
  one_mul a := RelKA.ext (SetRel.id_comp _)
  mul_one a := RelKA.ext (SetRel.comp_id _)
  left_distrib a b c := RelKA.ext <| by
    ext ⟨x, z⟩
    change (x, z) ∈ SetRel.comp a.rel (b.rel ∪ c.rel) ↔
      (x, z) ∈ SetRel.comp a.rel b.rel ∪ SetRel.comp a.rel c.rel
    simp only [SetRel.mem_comp, Set.mem_union]
    exact ⟨fun ⟨y, h1, h2⟩ ↦ h2.elim (fun h ↦ Or.inl ⟨y, h1, h⟩) (fun h ↦ Or.inr ⟨y, h1, h⟩),
      fun h ↦ h.elim (fun ⟨y, h1, h2⟩ ↦ ⟨y, h1, Or.inl h2⟩)
        (fun ⟨y, h1, h2⟩ ↦ ⟨y, h1, Or.inr h2⟩)⟩
  right_distrib a b c := RelKA.ext <| by
    ext ⟨x, z⟩
    change (x, z) ∈ SetRel.comp (a.rel ∪ b.rel) c.rel ↔
      (x, z) ∈ SetRel.comp a.rel c.rel ∪ SetRel.comp b.rel c.rel
    simp only [SetRel.mem_comp, Set.mem_union]
    exact ⟨fun ⟨y, h1, h2⟩ ↦ h1.elim (fun h ↦ Or.inl ⟨y, h, h2⟩) (fun h ↦ Or.inr ⟨y, h, h2⟩),
      fun h ↦ h.elim (fun ⟨y, h1, h2⟩ ↦ ⟨y, Or.inl h1, h2⟩)
        (fun ⟨y, h1, h2⟩ ↦ ⟨y, Or.inr h1, h2⟩)⟩
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  lt_iff_le_not_ge _ _ := Set.ssubset_iff_subset_ne.trans
    ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (Set.Subset.antisymm h1 h3)⟩,
     fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 (h3 ▸ Set.Subset.rfl)⟩⟩
  le_antisymm _ _ h1 h2 := RelKA.ext (Set.Subset.antisymm h1 h2)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  le_top _ := Set.subset_univ _
  bot_le _ := Set.empty_subset _
  add_eq_sup _ _ := rfl
  isLUB_sSup s := by
    exact ⟨fun _ hR ↦ Set.subset_biUnion_of_mem hR,
      fun _ hT ↦ Set.iUnion₂_subset fun _ hR ↦ hT hR⟩
  isGLB_sInf s := by
    exact ⟨fun _ hR ↦ Set.biInter_subset_of_mem hR,
      fun _ hT ↦ Set.subset_iInter₂ fun _ hR ↦ hT hR⟩
  one_le_kstar R := by
    rintro ⟨a, b⟩ hab
    change (a, b) ∈ SetRel.id at hab
    rw [SetRel.mem_id] at hab
    subst hab
    exact Relation.ReflTransGen.refl
  mul_kstar_le_kstar R := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.head hab hbc
  kstar_mul_le_kstar R := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    exact Relation.ReflTransGen.tail hab hbc
  mul_kstar_le_self R T hTR := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    induction hbc with
    | refl => exact hab
    | @tail y z _ hyz ih => exact hTR ⟨y, ih, hyz⟩
  kstar_mul_le_self R T hRT := by
    rintro ⟨a, c⟩ ⟨b, hab, hbc⟩
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact hbc
    | @head x y hxy _ ih => exact hRT ⟨y, hxy, ih⟩
  sSup_mul_distrib s T := RelKA.ext <| by
    ext ⟨a, c⟩
    change (a, c) ∈ SetRel.comp (⋃ R ∈ s, R.rel) T.rel ↔
      (a, c) ∈ ⋃ R ∈ Set.range (fun x : RelKA S ↦
        (⟨⋃ y ∈ Set.range (fun _ : x ∈ s ↦ (⟨SetRel.comp x.rel T.rel⟩ : RelKA S)), y.rel⟩ :
          RelKA S)), R.rel
    simp only [SetRel.mem_comp, Set.mem_iUnion, exists_prop, Set.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨b, ⟨R, hRs, hab⟩, hbc⟩
      exact ⟨R, ⟨SetRel.comp R.rel T.rel⟩, ⟨hRs, rfl⟩, b, hab, hbc⟩
    · rintro ⟨R, _, ⟨hRs, rfl⟩, b, hab, hbc⟩
      exact ⟨b, ⟨R, hRs, hab⟩, hbc⟩

/-- `RelKA S` satisfies Mathlib's `IsQuantale` typeclass. -/
instance instIsQuantale : IsQuantale (RelKA S) where
  mul_sSup_distrib R s := RelKA.ext <| by
    ext ⟨a, c⟩
    change (a, c) ∈ SetRel.comp R.rel (⋃ T ∈ s, T.rel) ↔
      (a, c) ∈ ⋃ x ∈ Set.range (fun T : RelKA S ↦
        (⟨⋃ y ∈ Set.range (fun _ : T ∈ s ↦ (⟨SetRel.comp R.rel T.rel⟩ : RelKA S)), y.rel⟩ :
          RelKA S)), x.rel
    simp only [SetRel.mem_comp, Set.mem_iUnion, exists_prop, Set.mem_range,
      exists_exists_eq_and]
    constructor
    · rintro ⟨b, hab, T, hTs, hbc⟩
      exact ⟨T, ⟨SetRel.comp R.rel T.rel⟩, ⟨hTs, rfl⟩, b, hab, hbc⟩
    · rintro ⟨T, _, ⟨hTs, rfl⟩, b, hab, hbc⟩
      exact ⟨b, hab, T, hTs, hbc⟩
  sSup_mul_distrib := JoinCompleteKA.sSup_mul_distrib

@[simp]
theorem zero_rel : (0 : RelKA S).rel = ∅ := rfl

@[simp]
theorem one_rel : (1 : RelKA S).rel = SetRel.id := rfl

@[simp]
theorem add_rel (R T : RelKA S) : (R + T).rel = R.rel ∪ T.rel := rfl

@[simp]
theorem mul_rel (R T : RelKA S) : (R * T).rel = SetRel.comp R.rel T.rel := rfl

@[simp]
theorem kstar_rel (R : RelKA S) :
    (R∗).rel = {(a, b) | Relation.ReflTransGen (fun x y ↦ (x, y) ∈ R.rel) a b} := rfl

/-- Order on `RelKA S` is inclusion of underlying relations. -/
theorem le_iff_rel {R T : RelKA S} : R ≤ T ↔ R.rel ⊆ T.rel := Iff.rfl

/-- Relational domain `d(R) = {(s, s) | ∃ u, (s, u) ∈ R}` (Section 3, `sec:KAD`). -/
def domRel (R : RelKA S) : RelKA S :=
  ⟨{(s, u) | s = u ∧ ∃ v, (s, v) ∈ R.rel}⟩

/-- Relational antidomain `a(R) = {(s, s) | ¬ ∃ u, (s, u) ∈ R}` (Section 4, Example 1). -/
def antidomRel (R : RelKA S) : RelKA S :=
  ⟨{(s, u) | s = u ∧ ¬ ∃ v, (s, v) ∈ R.rel}⟩

@[simp]
theorem mem_domRel {R : RelKA S} {a b : S} :
    (a, b) ∈ (domRel R).rel ↔ a = b ∧ ∃ v, (a, v) ∈ R.rel := Iff.rfl

@[simp]
theorem mem_antidomRel {R : RelKA S} {a b : S} :
    (a, b) ∈ (antidomRel R).rel ↔ a = b ∧ ¬ ∃ v, (a, v) ∈ R.rel := Iff.rfl

/-- Complement of a sub-identity relation within `SetRel.id`. -/
def negRel (R : RelKA S) : RelKA S :=
  ⟨{(s, u) | s = u ∧ (s, s) ∉ R.rel}⟩

@[simp]
theorem mem_negRel {R : RelKA S} {a b : S} :
    (a, b) ∈ (negRel R).rel ↔ a = b ∧ (a, a) ∉ R.rel := Iff.rfl

/-- The full relational KAT on `S`, whose test algebra is the full negative cone
`{R : RelKA S | R ≤ 1}` (Section 2, `sec:KAT`). -/
def fullKAT (S : Type u) : KAT (RelKA S) where
  tests := {R : RelKA S | R ≤ 1}
  neg := negRel
  zero_mem := zero_le_idem (1 : RelKA S)
  one_mem := show (1 : RelKA S) ≤ 1 from le_rfl
  add_mem {R T} hR hT := show R + T ≤ 1 from add_le hR hT
  mul_mem {R T} hR hT := show R * T ≤ 1 from (mul_le_mul' hR hT).trans (by rw [mul_one])
  neg_mem _ := by
    rintro ⟨a, b⟩ ⟨hab, _⟩
    exact hab
  le_one hR := hR
  mul_self hR := RelKA.ext <| by
    ext ⟨a, b⟩
    simp only [mul_rel, SetRel.mem_comp]
    constructor
    · rintro ⟨c, hac, hcb⟩
      have h1 : a = c := hR hac
      subst h1
      exact hcb
    · intro hab
      have h1 : a = b := hR hab
      subst h1
      exact ⟨a, hab, hab⟩
  neg_add {R} hR := RelKA.ext <| by
    ext ⟨a, b⟩
    simp only [add_rel, Set.mem_union, mem_negRel, one_rel, SetRel.mem_id]
    constructor
    · rintro (⟨hab, _⟩ | hab)
      · exact hab
      · exact hR hab
    · rintro rfl
      by_cases h : (a, a) ∈ R.rel
      · exact Or.inr h
      · exact Or.inl ⟨rfl, h⟩
  neg_mul hR := RelKA.ext <| by
    ext ⟨a, b⟩
    simp only [mul_rel, SetRel.mem_comp, mem_negRel, zero_rel, Set.mem_empty_iff_false, iff_false]
    rintro ⟨c, ⟨rfl, hna⟩, hcb⟩
    have h1 : a = b := hR hcb
    subst h1
    exact hna hcb

/-- Membership in `(RelKA.fullKAT S).tests` is equivalent to `R ≤ 1`. -/
theorem mem_fullKAT_tests {R : RelKA S} : R ∈ (fullKAT S).tests ↔ R ≤ 1 := by rfl

/-- Complement operation of `RelKA.fullKAT S` is `negRel`. -/
theorem fullKAT_neg (S : Type u) (R : RelKA S) : (fullKAT S).neg R = negRel R := by rfl

end RelKA

/-- A sub-Kleene algebra of the full relational Kleene algebra `RelKA S` (Section 2, `sec:KAT`). -/
@[ext]
structure SubRelKA (S : Type u) where
  /-- The subset of binary relations forming the relational Kleene algebra. -/
  carrier : Set (RelKA S)
  /-- Closure under `0`. -/
  zero_mem : (0 : RelKA S) ∈ carrier
  /-- Closure under `1`. -/
  one_mem : (1 : RelKA S) ∈ carrier
  /-- Closure under `+`. -/
  add_mem : ∀ {R T : RelKA S}, R ∈ carrier → T ∈ carrier → R + T ∈ carrier
  /-- Closure under `*`. -/
  mul_mem : ∀ {R T : RelKA S}, R ∈ carrier → T ∈ carrier → R * T ∈ carrier
  /-- Closure under `∗`. -/
  kstar_mem : ∀ {R : RelKA S}, R ∈ carrier → R∗ ∈ carrier

namespace SubRelKA

variable {S : Type u}

/-- Bundled element of a relational Kleene algebra `A : SubRelKA S`. -/
@[ext]
structure Elem (A : SubRelKA S) where
  /-- Underlying binary relation. -/
  val : RelKA S
  /-- Membership in `A.carrier`. -/
  mem : val ∈ A.carrier

/-- The full relational Kleene algebra `RelKA S` viewed as a `SubRelKA S`. -/
def top (S : Type u) : SubRelKA S where
  carrier := Set.univ
  zero_mem := trivial
  one_mem := trivial
  add_mem _ _ := trivial
  mul_mem _ _ := trivial
  kstar_mem _ := trivial

/-- Every relation belongs to `(SubRelKA.top S).carrier`. -/
theorem mem_top (S : Type u) (R : RelKA S) : R ∈ (top S).carrier := by trivial

/-- Every `SubRelKA S` inherits a `KleeneAlgebra` structure from `RelKA S`. -/
instance instKleeneAlgebra (A : SubRelKA S) : KleeneAlgebra A.Elem where
  zero := ⟨0, A.zero_mem⟩
  one := ⟨1, A.one_mem⟩
  add x y := ⟨x.val + y.val, A.add_mem x.mem y.mem⟩
  mul x y := ⟨x.val * y.val, A.mul_mem x.mem y.mem⟩
  kstar x := ⟨x.val∗, A.kstar_mem x.mem⟩
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  sup x y := ⟨x.val + y.val, A.add_mem x.mem y.mem⟩
  bot := ⟨0, A.zero_mem⟩
  nsmul n x := if n = 0 then ⟨0, A.zero_mem⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero => exact Elem.ext (zero_add x.val).symm
    | succ k => exact Elem.ext (add_idem x.val).symm
  add_assoc a b c := Elem.ext (add_assoc a.val b.val c.val)
  zero_add a := Elem.ext (zero_add a.val)
  add_zero a := Elem.ext (add_zero a.val)
  add_comm a b := Elem.ext (add_comm a.val b.val)
  mul_assoc a b c := Elem.ext (mul_assoc a.val b.val c.val)
  zero_mul a := Elem.ext (zero_mul a.val)
  mul_zero a := Elem.ext (mul_zero a.val)
  one_mul a := Elem.ext (one_mul a.val)
  mul_one a := Elem.ext (mul_one a.val)
  left_distrib a b c := Elem.ext (left_distrib a.val b.val c.val)
  right_distrib a b c := Elem.ext (right_distrib a.val b.val c.val)
  le_refl a := le_refl a.val
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h1 h2 := Elem.ext (le_antisymm h1 h2)
  le_sup_left a b := by
    change a.val ≤ a.val + b.val
    rw [add_eq_sup]
    exact le_sup_left
  le_sup_right a b := by
    change b.val ≤ a.val + b.val
    rw [add_eq_sup]
    exact le_sup_right
  sup_le _ _ _ ha hb := add_le ha hb
  bot_le a := zero_le_idem a.val
  add_eq_sup _ _ := rfl
  one_le_kstar a := one_le_kstar (a := a.val)
  mul_kstar_le_kstar a := mul_kstar_le_kstar (a := a.val)
  kstar_mul_le_kstar a := kstar_mul_le_kstar (a := a.val)
  mul_kstar_le_self a b h := mul_kstar_le_self (a := a.val) (b := b.val) h
  kstar_mul_le_self a b h := kstar_mul_le_self (a := a.val) (b := b.val) h

@[simp]
theorem val_zero (A : SubRelKA S) : (0 : A.Elem).val = 0 := rfl

@[simp]
theorem val_one (A : SubRelKA S) : (1 : A.Elem).val = 1 := rfl

@[simp]
theorem val_add {A : SubRelKA S} (x y : A.Elem) : (x + y).val = x.val + y.val := rfl

@[simp]
theorem val_mul {A : SubRelKA S} (x y : A.Elem) : (x * y).val = x.val * y.val := rfl

@[simp]
theorem val_kstar {A : SubRelKA S} (x : A.Elem) : (x∗).val = x.val∗ := rfl

theorem le_iff_val {A : SubRelKA S} {x y : A.Elem} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

end SubRelKA

/-- A *relational Kleene algebra with tests* (Section 2, `sec:KAT`): a relational Kleene algebra
over a state set `S` expanded with a Boolean subalgebra of its negative cone. -/
structure RelKAT (S : Type u) where
  /-- The underlying relational Kleene algebra over `S`. -/
  ka : SubRelKA S
  /-- The Boolean subalgebra of tests inside the negative cone of `ka`. -/
  kat : KAT ka.Elem

/-! ### Section 3: Predomain, domain, and Kleene algebra with domain (KAD) -/

/-- A *predomain* operation on a Kleene algebra `K` (Section 3, `sec:KAD`, Definition 2). -/
@[ext]
structure Predomain (K : Type u) [KleeneAlgebra K] where
  /-- The predomain operator `d : K → K`. -/
  d : K → K
  /-- Left preserver axiom `x ≤ d(x) * x` (`left_preserver`). -/
  le_d_mul : ∀ x : K, x ≤ d x * x
  /-- Sublocality axiom `d(x * y) ≤ d(x * d(y))` (`sublocality`). -/
  d_mul_le : ∀ x y : K, d (x * y) ≤ d (x * d y)
  /-- Negative cone axiom `d(x) ≤ 1`. -/
  d_le_one : ∀ x : K, d x ≤ 1
  /-- Zero preservation `d(0) = 0`. -/
  d_zero : d 0 = 0
  /-- Additivity `d(x + y) = d(x) + d(y)`. -/
  d_add : ∀ x y : K, d (x + y) = d x + d y

/-- A *domain* operation on a Kleene algebra `K`: a predomain operation satisfying locality
`d(x * y) = d(x * d(y))` (Section 3, `sec:KAD`, Definition 2). -/
@[ext]
structure DomainOp (K : Type u) [KleeneAlgebra K] extends Predomain K where
  /-- Locality axiom `d(x * y) = d(x * d(y))` (`locality`). -/
  d_mul_eq : ∀ x y : K, d (x * y) = d (x * d y)

/-- A *Kleene algebra with domain* (KAD): a Kleene algebra expanded with an antidomain
operation `a : K → K` (Section 3, `sec:KAD`, Definition 3). -/
@[ext]
structure KAD (K : Type u) [KleeneAlgebra K] where
  /-- The antidomain operator `a : K → K`. -/
  a : K → K
  /-- Left annihilation `a(x) * x = 0`. -/
  a_mul_self : ∀ x : K, a x * x = 0
  /-- Antidomain sublocality `a(x * y) ≤ a(x * a(a(y)))` (`antidomain:DNI`). -/
  a_mul_le : ∀ x y : K, a (x * y) ≤ a (x * a (a y))
  /-- Excluded middle `a(x) + a(a(x)) = 1`. -/
  a_add_aa : ∀ x : K, a x + a (a x) = 1

/-- The domain operator `d(x) := a(a(x))` induced by a `KAD` (Section 3, `sec:KAD`). -/
def KAD.d {K : Type u} [KleeneAlgebra K] (D : KAD K) (x : K) : K := D.a (D.a x)

/-- Characterization of the `KAD` domain operator `D.d x = D.a (D.a x)`. -/
theorem KAD.d_eq {K : Type u} [KleeneAlgebra K] (D : KAD K) (x : K) :
    D.d x = D.a (D.a x) := by rfl

/-! ### Section 4 & Section 5: One-sorted KAT (KAt) and strong KAt (sKAt) -/

/-- A *one-sorted Kleene algebra with tests* (KAt): a Kleene algebra expanded by unary operations
`t` and `t'` satisfying equations (t:0)–(t:cc) (Section 4, `sec:KAt`, Definition 4). -/
@[ext]
structure KAt (K : Type u) [KleeneAlgebra K] where
  /-- The test-extraction operation `t : K → K`. -/
  t : K → K
  /-- The test-complement operation `t' : K → K`. -/
  t' : K → K
  /-- `t(0) = 0` (`t:0`). -/
  t_zero : t 0 = 0
  /-- `t(1) = 1` (`t:1`). -/
  t_one : t 1 = 1
  /-- Weak additivity `t(t(x) + t(y)) = t(x) + t(y)` (`t:weakly_additive`). -/
  t_add_t : ∀ x y : K, t (t x + t y) = t x + t y
  /-- Multiplicative closure `t(t(x) * t(y)) = t(x) * t(y)` (`t:multi`). -/
  t_mul_t : ∀ x y : K, t (t x * t y) = t x * t y
  /-- Multiplicative idempotence `t(x) * t(x) = t(x)` (`t:idem`). -/
  t_mul_self : ∀ x : K, t x * t x = t x
  /-- Negative cone axiom `t(x) ≤ 1` (`t:negcone`). -/
  t_le_one : ∀ x : K, t x ≤ 1
  /-- Law of excluded middle on tests `1 ≤ t'(t(x)) + t(x)` (`t:lem`). -/
  one_le_t'_add_t : ∀ x : K, 1 ≤ t' (t x) + t x
  /-- Principle of explosion on tests `t'(t(x)) * t(x) ≤ 0` (`t:ecq`). -/
  t'_mul_t_le_zero : ∀ x : K, t' (t x) * t x ≤ 0
  /-- Closure of tests under `t'` `t'(t(x)) = t(t'(t(x)))` (`t:cc`). -/
  t'_eq_t_t' : ∀ x : K, t' (t x) = t (t' (t x))

/-- A *strong KAt* (sKAt): a `KAt` additionally satisfying additivity, left preserver,
least left preserver, and sublocality (Section 5, `sec:ext`, Definition 5). -/
@[ext]
structure SKAt (K : Type u) [KleeneAlgebra K] extends KAt K where
  /-- Additivity `t(x + y) = t(x) + t(y)` (`t:additivity`). -/
  t_add : ∀ x y : K, t (x + y) = t x + t y
  /-- Left preserver `x ≤ t(x) * x` (`t:left_preserver`). -/
  le_t_mul : ∀ x : K, x ≤ t x * x
  /-- Least left preserver `t(t(x) * y) ≤ t(x)` (`t:least_left_preserver`). -/
  t_t_mul_le : ∀ x y : K, t (t x * y) ≤ t x
  /-- Sublocality `t(x * y) ≤ t(x * t(y))` (`t:sublocality`). -/
  t_mul_le_t_mul_t : ∀ x y : K, t (x * y) ≤ t (x * t y)

/-- A `KAT` `ℬ` *expands* into a `KAt` `𝒜` on the same underlying Kleene algebra iff
`ℬ.tests = Set.range 𝒜.t` (Section 6, `sec:embedding`). -/
def ExpandsTo {K : Type u} [KleeneAlgebra K] (ℬ : KAT K) (𝒜 : KAt K) : Prop :=
  ℬ.tests = Set.range 𝒜.t

/-- Characterization of `ExpandsTo`. -/
theorem expandsTo_iff {K : Type u} [KleeneAlgebra K] {ℬ : KAT K} {𝒜 : KAt K} :
    ExpandsTo ℬ 𝒜 ↔ ℬ.tests = Set.range 𝒜.t := by rfl

/-! ### Section 7: Residuated Kleene algebras and residuated KAt -/

/-- A *residuated Kleene algebra*: a Kleene algebra expanded with a binary left-residual
operation `res` satisfying `x * y ≤ z ↔ x ≤ res y z` (Section 7, `sec:residual`). -/
@[ext]
structure ResKA (K : Type u) [KleeneAlgebra K] where
  /-- The left-residual operation `y → z`. -/
  res : K → K → K
  /-- Residuation law `x * y ≤ z ↔ x ≤ res y z`. -/
  mul_le_iff_le_res : ∀ x y z : K, x * y ≤ z ↔ x ≤ res y z

/-- A *residuated one-sorted Kleene algebra with tests* (`rKAt`): a residuated Kleene algebra
expanded with `t` satisfying (t:0)–(t:negcone), (r:lem), and (r:ecq) (Section 7,
`sec:residual`). -/
@[ext]
structure ResKAt (K : Type u) [KleeneAlgebra K] extends ResKA K where
  /-- The test-extraction operation `t : K → K`. -/
  t : K → K
  /-- `t(0) = 0` (`t:0`). -/
  t_zero : t 0 = 0
  /-- `t(1) = 1` (`t:1`). -/
  t_one : t 1 = 1
  /-- Weak additivity `t(t(x) + t(y)) = t(x) + t(y)` (`t:weakly_additive`). -/
  t_add_t : ∀ x y : K, t (t x + t y) = t x + t y
  /-- Multiplicative closure `t(t(x) * t(y)) = t(x) * t(y)` (`t:multi`). -/
  t_mul_t : ∀ x y : K, t (t x * t y) = t x * t y
  /-- Multiplicative idempotence `t(x) * t(x) = t(x)` (`t:idem`). -/
  t_mul_self : ∀ x : K, t x * t x = t x
  /-- Negative cone axiom `t(x) ≤ 1` (`t:negcone`). -/
  t_le_one : ∀ x : K, t x ≤ 1
  /-- Residuated excluded middle `1 ≤ t(t(x) → 0) + t(x)` (`r:lem`). -/
  one_le_t_res_add_t : ∀ x : K, 1 ≤ t (res (t x) 0) + t x
  /-- Residuated explosion `t(t(x) → 0) * t(x) ≤ 0` (`r:ecq`). -/
  t_res_mul_t_le_zero : ∀ x : K, t (res (t x) 0) * t x ≤ 0

/-- The derived test-complement operation `t'(x) := t(t(x) → 0)` in a residuated KAt
(Section 7, `sec:residual`). -/
def ResKAt.t' {K : Type u} [KleeneAlgebra K] (R : ResKAt K) (x : K) : K :=
  R.t (R.res (R.t x) 0)

/-- Characterization of the derived complement `R.t' x = R.t (R.res (R.t x) 0)`. -/
theorem ResKAt.t'_eq {K : Type u} [KleeneAlgebra K] (R : ResKAt K) (x : K) :
    R.t' x = R.t (R.res (R.t x) 0) := by rfl

end Papers.arxiv_2205_03311
