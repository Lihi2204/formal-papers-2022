module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Plantholt, Hamidreza Habibi,
   Benjamin Mussell, "On f-Derangements and Decomposing Bipartite Graphs into Paths",
   arXiv:2201.02332v1, https://arxiv.org/abs/2201.02332. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02332.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.GroupTheory.Perm.Option
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 2: `2`-Max `f`-Derangements, Recurrences, Tables, and Properties

This module formalizes Section 2 (`main.tex:64-164`) of Plantholt, Habibi, and Mussell,
*On f-Derangements and Decomposing Bipartite Graphs into Paths* (`arXiv:2201.02332v1`) under
standard Lean axioms:

1. **Partial `2`-max functions and parameters `(A, B, C)`** (`main.tex:66, 122`):
   `partialFiberFinset`, `IsTwoMaxPartial`, `partialFDerangements`, `numPartialFDerangements`,
   equivalence with total `f`-derangements and `IsKMax 2`, parameter counts `collisionItems`,
   `uniqueItems`, `unmappedItems`, `HasTwoMaxParams`, the partition identity `A + B + C = |α|`,
   and parity `Even A`.
2. **Parameter invariance and `D[A, B, C]`** (`main.tex:66, 122, 157`):
   `canonicalTwoMaxPartial`, `twoMaxDerangements`, invariance
   `numPartialFDerangements f = twoMaxDerangements A B C`, `D[0, n, 0] = numDerangements n`, and
   `D[0, 0, C] = C!`.
3. **Recursion Formulas 1 and 2** (`main.tex:124-142`):
   combinatorial partition proofs of both recurrences (`twoMaxDerangements_rec1`,
   `twoMaxDerangements_rec2`, and `twoMaxDerangements_rec2_sub`).

Tables 1–3, concrete worked examples, and Properties 1–3 (including the Property 2 boundary
analysis and repair) are formalized in `Papers.«arxiv-2201.02332».TwoMaxProperties`.

## Source correspondence

* `main.tex` (`arXiv:2201.02332v1`), Section 2 (`L64-143`).

## Formalization notes

None in this module (see `Papers.«arxiv-2201.02332».TwoMaxProperties` for Property 2).
-/

public section

open Filter Topology
open scoped Nat

namespace Papers.arxiv_2201_02332

/-! ### 1. Partial `2`-Max Functions and Parameters `(A, B, C)` -/

section PartialTwoMax

variable {α : Type*}

/-- The fiber `{x : α | f x = some y}` of a partial function `f : α → Option α` at `y : α`. -/
def partialFiberFinset [Fintype α] [DecidableEq α] (f : α → Option α) (y : α) : Finset α :=
  Finset.univ.filter (fun x : α ↦ f x = some y)

/-- Definitional expansion of `partialFiberFinset`. -/
theorem partialFiberFinset_def [Fintype α] [DecidableEq α] (f : α → Option α) (y : α) :
    partialFiberFinset f y = Finset.univ.filter (fun x : α ↦ f x = some y) := by
  rfl

/-- Membership in `partialFiberFinset f y`. -/
@[simp, grind =]
theorem mem_partialFiberFinset_iff [Fintype α] [DecidableEq α] {f : α → Option α} {y x : α} :
    x ∈ partialFiberFinset f y ↔ f x = some y := by
  simp [partialFiberFinset]

/-- A partial function `f : α → Option α` is **`2`-max** if every target value `y : α` has at
most two preimages (`main.tex:66, 122`). -/
def IsTwoMaxPartial [Fintype α] [DecidableEq α] (f : α → Option α) : Prop :=
  ∀ y : α, (partialFiberFinset f y).card ≤ 2

/-- Definitional expansion of `IsTwoMaxPartial`. -/
theorem isTwoMaxPartial_def [Fintype α] [DecidableEq α] (f : α → Option α) :
    IsTwoMaxPartial f = ∀ y : α, (partialFiberFinset f y).card ≤ 2 := by
  rfl

/-- Characterization of `IsTwoMaxPartial`. -/
@[simp, grind =]
theorem isTwoMaxPartial_iff [Fintype α] [DecidableEq α] {f : α → Option α} :
    IsTwoMaxPartial f ↔ ∀ y : α, (partialFiberFinset f y).card ≤ 2 := by
  rfl

/-- The set of `f`-derangements of a partial function `f : α → Option α`: permutations `g` such
that `f x ≠ some (g x)` for all `x : α` (`main.tex:66, 122`). -/
def partialFDerangements (f : α → Option α) : Set (Equiv.Perm α) :=
  {g : Equiv.Perm α | ∀ x : α, f x ≠ some (g x)}

/-- Definitional expansion of `partialFDerangements`. -/
theorem partialFDerangements_def (f : α → Option α) :
    partialFDerangements f = {g : Equiv.Perm α | ∀ x : α, f x ≠ some (g x)} := by
  rfl

/-- Membership characterization of `partialFDerangements`. -/
@[simp, grind =]
theorem mem_partialFDerangements_iff {f : α → Option α} {g : Equiv.Perm α} :
    g ∈ partialFDerangements f ↔ ∀ x : α, f x ≠ some (g x) := by
  rfl

/-- Decidability of membership in `partialFDerangements f`. -/
instance instDecidablePredMemPartialFDerangements [Fintype α] [DecidableEq α]
    (f : α → Option α) : DecidablePred (· ∈ partialFDerangements f) :=
  fun _ ↦ decidable_of_iff' _ mem_partialFDerangements_iff

/-- The number of `f`-derangements of a partial function `f : α → Option α` (`main.tex:66, 122`). -/
def numPartialFDerangements [Fintype α] [DecidableEq α] (f : α → Option α) : ℕ :=
  Fintype.card (partialFDerangements f)

/-- Definitional expansion of `numPartialFDerangements`. -/
theorem numPartialFDerangements_def [Fintype α] [DecidableEq α] (f : α → Option α) :
    numPartialFDerangements f = Fintype.card (partialFDerangements f) := by
  rfl

/-- Every partial `f`-derangement is a permutation, so `numPartialFDerangements f ≤ |α|!`. -/
theorem numPartialFDerangements_le_factorial [Fintype α] [DecidableEq α] (f : α → Option α) :
    numPartialFDerangements f ≤ (Fintype.card α).factorial := by
  rw [numPartialFDerangements_def, ← Fintype.card_perm]
  exact Fintype.card_subtype_le _

/-- For a total function `f : α → α`, `partialFDerangements (some ∘ f)` coincides with
`permFDerangements f`. -/
@[simp]
theorem partialFDerangements_some (f : α → α) :
    partialFDerangements (fun x ↦ some (f x)) = permFDerangements f := by
  ext g
  simp [ne_comm]

/-- For a total function `f : α → α`, `numPartialFDerangements (some ∘ f) = numFDerangements f`. -/
@[simp]
theorem numPartialFDerangements_some [Fintype α] [DecidableEq α] (f : α → α) :
    numPartialFDerangements (fun x ↦ some (f x)) = numFDerangements f := by
  rw [numPartialFDerangements_def, numFDerangements_def]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by rw [partialFDerangements_some])

/-- For a total function `f : α → α`, `partialFiberFinset (some ∘ f) y = fiberFinset f y`. -/
@[simp]
theorem partialFiberFinset_some [Fintype α] [DecidableEq α] (f : α → α) (y : α) :
    partialFiberFinset (fun x ↦ some (f x)) y = fiberFinset f y := by
  ext x
  simp

/-- A total function `f : α → α` is `2`-max as a partial function iff `IsKMax 2 f`. -/
theorem isTwoMaxPartial_some_iff [Fintype α] [DecidableEq α] (f : α → α) :
    IsTwoMaxPartial (fun x ↦ some (f x)) ↔ IsKMax 2 f := by
  simp [isTwoMaxPartial_iff, isKMax_iff]

/-- Domain elements on which `f` is undefined (parameter `C`, `main.tex:66, 122`). -/
def unmappedItems [Fintype α] (f : α → Option α) : Finset α :=
  Finset.univ.filter (fun x ↦ f x = none)

/-- Definitional expansion of `unmappedItems`. -/
theorem unmappedItems_def [Fintype α] (f : α → Option α) :
    unmappedItems f = Finset.univ.filter (fun x ↦ f x = none) := by
  rfl

/-- Membership in `unmappedItems f`. -/
@[simp, grind =]
theorem mem_unmappedItems_iff [Fintype α] {f : α → Option α} {x : α} :
    x ∈ unmappedItems f ↔ f x = none := by
  simp [unmappedItems]

section Params

variable [Fintype α] [DecidableEq α]

/-- Domain elements of `f` sharing their image with exactly one other element (parameter `A`,
`main.tex:66, 122`). -/
def collisionItems (f : α → Option α) : Finset α :=
  Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = 2)

/-- Definitional expansion of `collisionItems`. -/
theorem collisionItems_def (f : α → Option α) :
    collisionItems f =
      Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = 2) := by
  rfl

/-- Membership in `collisionItems f`. -/
@[simp, grind =]
theorem mem_collisionItems_iff {f : α → Option α} {x : α} :
    x ∈ collisionItems f ↔ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = 2 := by
  simp [collisionItems]

/-- Domain elements of `f` having a unique image (parameter `B`, `main.tex:66, 122`). -/
def uniqueItems (f : α → Option α) : Finset α :=
  Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = 1)

/-- Definitional expansion of `uniqueItems`. -/
theorem uniqueItems_def (f : α → Option α) :
    uniqueItems f =
      Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = 1) := by
  rfl

/-- Membership in `uniqueItems f`. -/
@[simp, grind =]
theorem mem_uniqueItems_iff {f : α → Option α} {x : α} :
    x ∈ uniqueItems f ↔ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = 1 := by
  simp [uniqueItems]

/-- A partial `2`-max function `f` has parameters `(A, B, C)` if it has `A` collision items,
`B` unique-image items, and `C` unmapped items (`main.tex:66, 122`). -/
def HasTwoMaxParams (A B C : ℕ) (f : α → Option α) : Prop :=
  IsTwoMaxPartial f ∧
    (collisionItems f).card = A ∧
    (uniqueItems f).card = B ∧
    (unmappedItems f).card = C

/-- Definitional expansion of `HasTwoMaxParams`. -/
theorem hasTwoMaxParams_def (A B C : ℕ) (f : α → Option α) :
    HasTwoMaxParams A B C f =
      (IsTwoMaxPartial f ∧
        (collisionItems f).card = A ∧
        (uniqueItems f).card = B ∧
        (unmappedItems f).card = C) := by
  rfl

/-- Characterization of `HasTwoMaxParams`. -/
@[simp, grind =]
theorem hasTwoMaxParams_iff {A B C : ℕ} {f : α → Option α} :
    HasTwoMaxParams A B C f ↔
      IsTwoMaxPartial f ∧
        (collisionItems f).card = A ∧
        (uniqueItems f).card = B ∧
        (unmappedItems f).card = C := by
  rfl

/-- `collisionItems f` and `uniqueItems f` are disjoint. -/
theorem disjoint_collisionItems_uniqueItems (f : α → Option α) :
    Disjoint (collisionItems f) (uniqueItems f) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_collisionItems_iff.mp hx₁ with ⟨y₁, hy₁, hc₁⟩
  rcases mem_uniqueItems_iff.mp hx₂ with ⟨y₂, hy₂, hc₂⟩
  have hy : y₁ = y₂ := Option.some.inj (hy₁.symm.trans hy₂)
  subst hy
  omega

/-- `collisionItems f` and `unmappedItems f` are disjoint. -/
theorem disjoint_collisionItems_unmappedItems (f : α → Option α) :
    Disjoint (collisionItems f) (unmappedItems f) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_collisionItems_iff.mp hx₁ with ⟨y, hy, _⟩
  rw [mem_unmappedItems_iff.mp hx₂] at hy
  cases hy

/-- `uniqueItems f` and `unmappedItems f` are disjoint. -/
theorem disjoint_uniqueItems_unmappedItems (f : α → Option α) :
    Disjoint (uniqueItems f) (unmappedItems f) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_uniqueItems_iff.mp hx₁ with ⟨y, hy, _⟩
  rw [mem_unmappedItems_iff.mp hx₂] at hy
  cases hy

/-- For any `2`-max partial function `f`, the sets `collisionItems f`, `uniqueItems f`, and
`unmappedItems f` cover `Finset.univ`. -/
theorem collisionItems_union_uniqueItems_union_unmappedItems {f : α → Option α}
    (hf : IsTwoMaxPartial f) :
    collisionItems f ∪ uniqueItems f ∪ unmappedItems f = Finset.univ := by
  ext x
  simp only [Finset.mem_union, mem_collisionItems_iff, mem_uniqueItems_iff, mem_unmappedItems_iff,
    Finset.mem_univ, iff_true]
  cases hfx : f x with
  | none => exact Or.inr rfl
  | some y =>
    have hpos : 0 < (partialFiberFinset f y).card :=
      Finset.card_pos.mpr ⟨x, mem_partialFiberFinset_iff.mpr hfx⟩
    have hle : (partialFiberFinset f y).card ≤ 2 := hf y
    have hcases : (partialFiberFinset f y).card = 2 ∨ (partialFiberFinset f y).card = 1 := by
      omega
    rcases hcases with h2 | h1
    · exact Or.inl (Or.inl ⟨y, rfl, h2⟩)
    · exact Or.inl (Or.inr ⟨y, rfl, h1⟩)

/-- For any `2`-max partial function `f` with parameters `(A, B, C)`, `A + B + C = |α|`
(`main.tex:122`). -/
theorem HasTwoMaxParams.sum_eq_card {A B C : ℕ} {f : α → Option α}
    (h : HasTwoMaxParams A B C f) :
    A + B + C = Fintype.card α := by
  rcases h with ⟨hf, rfl, rfl, rfl⟩
  have hdisj₁ : Disjoint (collisionItems f) (uniqueItems f) :=
    disjoint_collisionItems_uniqueItems f
  have hdisj₂ : Disjoint (collisionItems f ∪ uniqueItems f) (unmappedItems f) :=
    Finset.disjoint_union_left.mpr
      ⟨disjoint_collisionItems_unmappedItems f, disjoint_uniqueItems_unmappedItems f⟩
  rw [← Finset.card_union_of_disjoint hdisj₁, ← Finset.card_union_of_disjoint hdisj₂,
    collisionItems_union_uniqueItems_union_unmappedItems hf, Finset.card_univ]

private def collTargetFinset (f : α → Option α) : Finset α :=
  Finset.univ.filter (fun y ↦ (partialFiberFinset f y).card = 2)

private def uniqTargetFinset (f : α → Option α) : Finset α :=
  Finset.univ.filter (fun y ↦ (partialFiberFinset f y).card = 1)

private def emptyTargetFinset (f : α → Option α) : Finset α :=
  Finset.univ.filter (fun y ↦ (partialFiberFinset f y).card = 0)

private lemma collisionItems_eq_biUnion (f : α → Option α) :
    collisionItems f = (collTargetFinset f).biUnion (partialFiberFinset f) := by
  ext x
  simp only [mem_collisionItems_iff, Finset.mem_biUnion, collTargetFinset, Finset.mem_filter,
    Finset.mem_univ, true_and, mem_partialFiberFinset_iff]
  constructor
  · rintro ⟨y, hfx, hc⟩; exact ⟨y, hc, hfx⟩
  · rintro ⟨y, hc, hfx⟩; exact ⟨y, hfx, hc⟩

private lemma pairwiseDisjoint_partialFiberFinset (f : α → Option α) :
    Set.PairwiseDisjoint (Finset.univ : Finset α) (partialFiberFinset f) := by
  intro y₁ _ y₂ _ hne
  change Disjoint (partialFiberFinset f y₁) (partialFiberFinset f y₂)
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_partialFiberFinset_iff] at hx₁ hx₂
  exact hne (Option.some.inj (hx₁.symm.trans hx₂))

private lemma card_collisionItems_eq_two_mul (f : α → Option α) :
    (collisionItems f).card = 2 * (collTargetFinset f).card := by
  rw [collisionItems_eq_biUnion,
    Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦
      pairwiseDisjoint_partialFiberFinset f (Finset.mem_univ y₁) (Finset.mem_univ y₂) hne)]
  have hsum : ∑ y ∈ collTargetFinset f, (partialFiberFinset f y).card =
      ∑ _y ∈ collTargetFinset f, 2 :=
    Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_uniqueItems_eq_card_uniqTarget (f : α → Option α) :
    (uniqueItems f).card = (uniqTargetFinset f).card := by
  have hEq : uniqueItems f = (uniqTargetFinset f).biUnion (partialFiberFinset f) := by
    ext x
    simp only [mem_uniqueItems_iff, Finset.mem_biUnion, uniqTargetFinset, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_partialFiberFinset_iff]
    constructor
    · rintro ⟨y, hfx, hc⟩; exact ⟨y, hc, hfx⟩
    · rintro ⟨y, hc, hfx⟩; exact ⟨y, hfx, hc⟩
  rw [hEq,
    Finset.card_biUnion (fun y₁ _ y₂ _ hne ↦
      pairwiseDisjoint_partialFiberFinset f (Finset.mem_univ y₁) (Finset.mem_univ y₂) hne)]
  have hsum : ∑ y ∈ uniqTargetFinset f, (partialFiberFinset f y).card =
      ∑ _y ∈ uniqTargetFinset f, 1 :=
    Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]

/-- The number `A` of collision items in any `2`-max partial function is always even
(`main.tex:66`). -/
theorem even_card_collisionItems (f : α → Option α) : Even (collisionItems f).card := by
  rw [card_collisionItems_eq_two_mul]
  exact ⟨(collTargetFinset f).card, by ring⟩

/-- If `HasTwoMaxParams A B C f`, then `A` is even (`main.tex:66`). -/
theorem HasTwoMaxParams.even_left {A B C : ℕ} {f : α → Option α}
    (h : HasTwoMaxParams A B C f) : Even A := by
  rw [← h.2.1]
  exact even_card_collisionItems f

end Params

end PartialTwoMax

/-! ### 2. Relabeling Invariance and Canonical `2`-Max Function `D[A, B, C]` -/

section CanonicalTwoMax

/-- Relabeling the domain by `e₁ : α ≃ β` and codomain by `e₂ : α ≃ β` induces a bijection on
partial `f`-derangements (`main.tex:66, 122`). -/
def partialFDerangementsCongr {α β : Type*} {f : α → Option α} {g : β → Option β}
    (e₁ e₂ : α ≃ β) (hcompat : ∀ x : α, g (e₁ x) = (f x).map e₂) :
    partialFDerangements f ≃ partialFDerangements g where
  toFun p := ⟨e₁.symm.trans (p.1.trans e₂), mem_partialFDerangements_iff.mpr fun y hy ↦ by
    have hx := mem_partialFDerangements_iff.mp p.2 (e₁.symm y)
    have hcomp := hcompat (e₁.symm y)
    rw [Equiv.apply_symm_apply] at hcomp
    rw [hcomp] at hy
    cases hfx : f (e₁.symm y) with
    | none => rw [hfx] at hy; cases hy
    | some z =>
      rw [hfx] at hy
      simp only [Option.map_some, Equiv.trans_apply, Option.some.injEq] at hy
      exact hx (by rw [hfx, e₂.injective hy])⟩
  invFun q := ⟨e₁.trans (q.1.trans e₂.symm), mem_partialFDerangements_iff.mpr fun x hx ↦ by
    have hy := mem_partialFDerangements_iff.mp q.2 (e₁ x)
    rw [hcompat x] at hy
    cases hfx : f x with
    | none => rw [hfx] at hx; cases hx
    | some z =>
      rw [hfx] at hx hy
      simp only [Option.map_some, Option.some.injEq] at hx hy
      have hq : q.1 (e₁ x) = e₂ z := by
        have := congrArg e₂ hx
        simpa [Equiv.trans_apply] using this.symm
      exact hy (congrArg some hq.symm)⟩
  left_inv p := by ext x; simp [Equiv.trans_apply]
  right_inv q := by ext y; simp [Equiv.trans_apply]

/-- Relabeling the domain and codomain preserves `numPartialFDerangements`. -/
theorem numPartialFDerangements_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {f : α → Option α} {g : β → Option β}
    (e₁ e₂ : α ≃ β) (hcompat : ∀ x : α, g (e₁ x) = (f x).map e₂) :
    numPartialFDerangements f = numPartialFDerangements g := by
  rw [numPartialFDerangements_def, numPartialFDerangements_def]
  exact Fintype.card_congr (partialFDerangementsCongr e₁ e₂ hcompat)

/-- The canonical partial `2`-max function on `Fin (A + B + C)`: pairs `2k, 2k + 1` map to `k`
for `k < A / 2`, the next `B` items map injectively to `A / 2 + j`, and the remaining items map
to `none` (`main.tex:122`). -/
def canonicalTwoMaxPartial (A B C : ℕ) (i : Fin (A + B + C)) : Option (Fin (A + B + C)) :=
  if _ : i.1 < 2 * (A / 2) then
    some ⟨i.1 / 2, by omega⟩
  else if _ : i.1 < 2 * (A / 2) + B then
    some ⟨A / 2 + (i.1 - 2 * (A / 2)), by omega⟩
  else
    none

/-- Evaluation formula for `canonicalTwoMaxPartial`. -/
theorem canonicalTwoMaxPartial_apply (A B C : ℕ) (i : Fin (A + B + C)) :
    canonicalTwoMaxPartial A B C i =
      if _ : i.1 < 2 * (A / 2) then
        some ⟨i.1 / 2, by omega⟩
      else if _ : i.1 < 2 * (A / 2) + B then
        some ⟨A / 2 + (i.1 - 2 * (A / 2)), by omega⟩
      else
        none := by
  rfl

/-- The number `D[A, B, C]` of `f`-derangements for a partial `2`-max function with parameters
`(A, B, C)` (`main.tex:122`). -/
def twoMaxDerangements (A B C : ℕ) : ℕ :=
  numPartialFDerangements (canonicalTwoMaxPartial A B C)

/-- Definitional expansion of `twoMaxDerangements`. -/
theorem twoMaxDerangements_def (A B C : ℕ) :
    twoMaxDerangements A B C = numPartialFDerangements (canonicalTwoMaxPartial A B C) := by
  rfl

/-- Every `twoMaxDerangements A B C` is at most `(A + B + C)!`. -/
theorem twoMaxDerangements_le_factorial (A B C : ℕ) :
    twoMaxDerangements A B C ≤ (A + B + C).factorial := by
  simpa [twoMaxDerangements_def] using
    numPartialFDerangements_le_factorial (canonicalTwoMaxPartial A B C)

private lemma partialFiberFinset_canonicalTwoMaxPartial {A B C : ℕ} (hA : Even A)
    (y : Fin (A + B + C)) :
    (partialFiberFinset (canonicalTwoMaxPartial A B C) y).card =
      if y.1 < A / 2 then 2
      else if y.1 < A / 2 + B then 1
      else 0 := by
  have h2A : 2 * (A / 2) = A := by rcases hA with ⟨k, rfl⟩; omega
  split_ifs with hy₁ hy₂
  · have hEq : partialFiberFinset (canonicalTwoMaxPartial A B C) y =
        {⟨2 * y.1, by omega⟩, ⟨2 * y.1 + 1, by omega⟩} := by
      ext x
      simp only [mem_partialFiberFinset_iff, canonicalTwoMaxPartial, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff, false_iff, not_or] <;> omega
    rw [hEq, Finset.card_pair]
    intro h; have := congrArg Fin.val h; dsimp at this; omega
  · have hEq : partialFiberFinset (canonicalTwoMaxPartial A B C) y =
        {⟨A + (y.1 - A / 2), by omega⟩} := by
      ext x
      simp only [mem_partialFiberFinset_iff, canonicalTwoMaxPartial, Finset.mem_singleton,
        Fin.ext_iff]
      split_ifs <;> simp only [Option.some.injEq, Fin.ext_iff, false_iff] <;> omega
    rw [hEq, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_partialFiberFinset_iff] at hx
    dsimp [canonicalTwoMaxPartial] at hx
    split_ifs at hx
    · simp only [Option.some.injEq, Fin.ext_iff] at hx; omega
    · simp only [Option.some.injEq, Fin.ext_iff] at hx; omega

/-- For even `A`, `canonicalTwoMaxPartial A B C` has parameters `(A, B, C)`. -/
theorem hasTwoMaxParams_canonicalTwoMaxPartial {A B C : ℕ} (hA : Even A) :
    HasTwoMaxParams A B C (canonicalTwoMaxPartial A B C) := by
  have h2A : 2 * (A / 2) = A := by rcases hA with ⟨k, rfl⟩; omega
  refine ⟨fun y ↦ ?_, ?_, ?_, ?_⟩
  · rw [partialFiberFinset_canonicalTwoMaxPartial hA y]; split_ifs <;> omega
  · let embA : Fin A ↪ Fin (A + B + C) :=
      ⟨Fin.castLE (show A ≤ A + B + C by omega), Fin.castLE_injective _⟩
    have hEq : collisionItems (canonicalTwoMaxPartial A B C) = Finset.univ.map embA := by
      ext x
      simp only [mem_collisionItems_iff, Finset.mem_map, Finset.mem_univ, true_and, embA,
        Function.Embedding.coeFn_mk, Fin.ext_iff, Fin.val_castLE]
      constructor
      · rintro ⟨y, hfx, hc⟩
        rw [partialFiberFinset_canonicalTwoMaxPartial hA y] at hc
        dsimp [canonicalTwoMaxPartial] at hfx
        split_ifs at hfx with hx₁ hx₂
        · exact ⟨⟨x.1, by omega⟩, rfl⟩
        · simp only [Option.some.injEq] at hfx; subst hfx
          dsimp at hc; split_ifs at hc <;> omega
      · rintro ⟨⟨k, hk⟩, hkx⟩
        dsimp at hkx
        refine ⟨⟨x.1 / 2, by omega⟩, ?_, ?_⟩
        · simp [canonicalTwoMaxPartial, show x.1 < 2 * (A / 2) by omega]
        · rw [partialFiberFinset_canonicalTwoMaxPartial hA]
          simp [show x.1 / 2 < A / 2 by omega]
    rw [hEq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  · let fB : Fin B → Fin (A + B + C) := fun j ↦ ⟨A + j.1, by omega⟩
    have hfB : Function.Injective fB := fun j₁ j₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp [fB] at this; omega
    have hEq : uniqueItems (canonicalTwoMaxPartial A B C) = Finset.univ.image fB := by
      ext x
      simp only [mem_uniqueItems_iff, Finset.mem_image, Finset.mem_univ, true_and, fB, Fin.ext_iff]
      constructor
      · rintro ⟨y, hfx, hc⟩
        rw [partialFiberFinset_canonicalTwoMaxPartial hA y] at hc
        dsimp [canonicalTwoMaxPartial] at hfx
        split_ifs at hfx with hx₁ hx₂
        · simp only [Option.some.injEq] at hfx; subst hfx
          dsimp at hc; split_ifs at hc <;> omega
        · exact ⟨⟨x.1 - A, by omega⟩, by dsimp; omega⟩
      · rintro ⟨⟨k, hk⟩, hkx⟩
        dsimp at hkx
        refine ⟨⟨A / 2 + k, by omega⟩, ?_, ?_⟩
        · simp [canonicalTwoMaxPartial, show ¬ x.1 < 2 * (A / 2) by omega,
            show x.1 < 2 * (A / 2) + B by omega]
          omega
        · rw [partialFiberFinset_canonicalTwoMaxPartial hA]
          simp [show ¬ A / 2 + k < A / 2 by omega, show A / 2 + k < A / 2 + B by omega]
    rw [hEq, Finset.card_image_of_injective _ hfB, Finset.card_univ, Fintype.card_fin]
  · let fC : Fin C → Fin (A + B + C) := fun j ↦ ⟨A + B + j.1, by omega⟩
    have hfC : Function.Injective fC := fun j₁ j₂ h ↦ by
      ext; have := congrArg Fin.val h; dsimp [fC] at this; omega
    have hEq : unmappedItems (canonicalTwoMaxPartial A B C) = Finset.univ.image fC := by
      ext x
      simp only [mem_unmappedItems_iff, canonicalTwoMaxPartial, Finset.mem_image, Finset.mem_univ,
        true_and, fC, Fin.ext_iff]
      split_ifs with hx₁ hx₂
      · simp only [false_iff, not_exists]; intro j hj; omega
      · simp only [false_iff, not_exists]; intro j hj; omega
      · constructor
        · intro _; exact ⟨⟨x.1 - (A + B), by omega⟩, by dsimp; omega⟩
        · intro _; rfl
    rw [hEq, Finset.card_image_of_injective _ hfC, Finset.card_univ, Fintype.card_fin]

/-- Any `2`-max partial function `f : α → Option α` with parameters `(A, B, C)` is equivalent
under domain and codomain bijections to `canonicalTwoMaxPartial A B C` (`main.tex:66, 122`). -/
theorem exists_equiv_canonicalTwoMaxPartial {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : ℕ} {f : α → Option α} (h : HasTwoMaxParams A B C f) :
    ∃ (e₁ e₂ : α ≃ Fin (A + B + C)),
      ∀ x : α, canonicalTwoMaxPartial A B C (e₁ x) = (f x).map e₂ := by
  classical
  have hA : Even A := h.even_left
  have h2A : 2 * (A / 2) = A := by rcases hA with ⟨k, rfl⟩; omega
  have hcardα : Fintype.card α = A + B + C := h.sum_eq_card.symm
  have hcollT : (collTargetFinset f).card = A / 2 := by
    have := card_collisionItems_eq_two_mul f; rw [h.2.1] at this; omega
  have huniqT : (uniqTargetFinset f).card = B := by
    rw [← card_uniqueItems_eq_card_uniqTarget f, h.2.2.1]
  have hTargetCover : collTargetFinset f ∪ uniqTargetFinset f ∪ emptyTargetFinset f =
      Finset.univ := by
    ext y
    simp only [Finset.mem_union, collTargetFinset, uniqTargetFinset, emptyTargetFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle : (partialFiberFinset f y).card ≤ 2 := h.1 y; omega
  have hdCU : Disjoint (collTargetFinset f) (uniqTargetFinset f) :=
    Finset.disjoint_left.mpr fun y h₁ h₂ ↦ by
      simp only [collTargetFinset, uniqTargetFinset, Finset.mem_filter] at h₁ h₂; omega
  have hdCE : Disjoint (collTargetFinset f) (emptyTargetFinset f) :=
    Finset.disjoint_left.mpr fun y h₁ h₂ ↦ by
      simp only [collTargetFinset, emptyTargetFinset, Finset.mem_filter] at h₁ h₂; omega
  have hdUE : Disjoint (uniqTargetFinset f) (emptyTargetFinset f) :=
    Finset.disjoint_left.mpr fun y h₁ h₂ ↦ by
      simp only [uniqTargetFinset, emptyTargetFinset, Finset.mem_filter] at h₁ h₂; omega
  have hemptyT : (emptyTargetFinset f).card = C + A / 2 := by
    have hsum : (collTargetFinset f).card + (uniqTargetFinset f).card +
        (emptyTargetFinset f).card = Fintype.card α := by
      rw [← Finset.card_union_of_disjoint hdCU,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdCE, hdUE⟩),
        hTargetCover, Finset.card_univ]
    omega
  let eC : {y : α // y ∈ collTargetFinset f} ≃ Fin (A / 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcollT])
  let eU : {y : α // y ∈ uniqTargetFinset f} ≃ Fin B :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, huniqT])
  let eE : {y : α // y ∈ emptyTargetFinset f} ≃ Fin (C + A / 2) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hemptyT])
  have hmemE : ∀ y : α, y ∉ collTargetFinset f → y ∉ uniqTargetFinset f →
      y ∈ emptyTargetFinset f := fun y h₁ h₂ ↦ by
    have hmem : y ∈ collTargetFinset f ∪ uniqTargetFinset f ∪ emptyTargetFinset f := by
      rw [hTargetCover]; exact Finset.mem_univ y
    simp only [Finset.mem_union] at hmem; tauto
  let e₂Fun : α → Fin (A + B + C) := fun y ↦
    if hy₁ : y ∈ collTargetFinset f then ⟨(eC ⟨y, hy₁⟩).1, by omega⟩
    else if hy₂ : y ∈ uniqTargetFinset f then ⟨A / 2 + (eU ⟨y, hy₂⟩).1, by omega⟩
    else ⟨A / 2 + B + (eE ⟨y, hmemE y hy₁ hy₂⟩).1, by omega⟩
  have he₂Inj : Function.Injective e₂Fun := by
    intro y₁ y₂ heq
    have hval : (e₂Fun y₁).1 = (e₂Fun y₂).1 := congrArg Fin.val heq
    by_cases h₁ : y₁ ∈ collTargetFinset f <;> by_cases h₂ : y₂ ∈ collTargetFinset f
    · simp only [e₂Fun, h₁, h₂, ↓reduceDIte] at hval
      exact congrArg Subtype.val (eC.injective (Fin.ext hval))
    · by_cases h₂' : y₂ ∈ uniqTargetFinset f
      · simp only [e₂Fun, h₁, h₂, h₂', ↓reduceDIte] at hval; omega
      · simp only [e₂Fun, h₁, h₂, h₂', ↓reduceDIte] at hval; omega
    · by_cases h₁' : y₁ ∈ uniqTargetFinset f
      · simp only [e₂Fun, h₁, h₁', h₂, ↓reduceDIte] at hval; omega
      · simp only [e₂Fun, h₁, h₁', h₂, ↓reduceDIte] at hval; omega
    · by_cases h₁' : y₁ ∈ uniqTargetFinset f <;> by_cases h₂' : y₂ ∈ uniqTargetFinset f
      · simp only [e₂Fun, h₁, h₁', h₂, h₂', ↓reduceDIte] at hval
        have hu : (eU ⟨y₁, h₁'⟩).1 = (eU ⟨y₂, h₂'⟩).1 := by omega
        exact congrArg Subtype.val (eU.injective (Fin.ext hu))
      · simp only [e₂Fun, h₁, h₁', h₂, h₂', ↓reduceDIte] at hval; omega
      · simp only [e₂Fun, h₁, h₁', h₂, h₂', ↓reduceDIte] at hval; omega
      · simp only [e₂Fun, h₁, h₁', h₂, h₂', ↓reduceDIte] at hval
        have he : (eE ⟨y₁, hmemE y₁ h₁ h₁'⟩).1 = (eE ⟨y₂, hmemE y₂ h₂ h₂'⟩).1 := by omega
        exact congrArg Subtype.val (eE.injective (Fin.ext he))
  let e₂ : α ≃ Fin (A + B + C) :=
    Equiv.ofBijective e₂Fun
      ⟨he₂Inj, ((Fintype.bijective_iff_injective_and_card e₂Fun).mpr
        ⟨he₂Inj, by rw [hcardα, Fintype.card_fin]⟩).2⟩
  let eFib : ∀ y : {y : α // y ∈ collTargetFinset f},
      {x : α // x ∈ partialFiberFinset f y.1} ≃ Fin 2 := fun y ↦
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact (Finset.mem_filter.mp y.2).2)
  let eN : {x : α // x ∈ unmappedItems f} ≃ Fin C :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h.2.2.2])
  have hmemU : ∀ {x y : α}, f x = some y → y ∉ collTargetFinset f →
      y ∈ uniqTargetFinset f := fun {x y} hfx hy₁ ↦ by
    have hpos : 0 < (partialFiberFinset f y).card :=
      Finset.card_pos.mpr ⟨x, mem_partialFiberFinset_iff.mpr hfx⟩
    have hle : (partialFiberFinset f y).card ≤ 2 := h.1 y
    have hne2 : (partialFiberFinset f y).card ≠ 2 := fun hc ↦
      hy₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hc⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, by omega⟩
  let e₁Fun : α → Fin (A + B + C) := fun x ↦
    match hfx : f x with
    | none => ⟨A + B + (eN ⟨x, mem_unmappedItems_iff.mpr hfx⟩).1, by omega⟩
    | some y =>
      if hy₁ : y ∈ collTargetFinset f then
        ⟨2 * (eC ⟨y, hy₁⟩).1 + (eFib ⟨y, hy₁⟩ ⟨x, mem_partialFiberFinset_iff.mpr hfx⟩).1,
          by omega⟩
      else ⟨A + (eU ⟨y, hmemU hfx hy₁⟩).1, by omega⟩
  have he₁_none : ∀ {x : α} (hx : f x = none),
      (e₁Fun x).1 = A + B + (eN ⟨x, mem_unmappedItems_iff.mpr hx⟩).1 := fun {x} hx ↦ by
    dsimp [e₁Fun]; split <;> rename_i h'
    · rfl
    · rw [hx] at h'; cases h'
  have he₁_coll : ∀ {x y : α} (hx : f x = some y) (hy : y ∈ collTargetFinset f),
      (e₁Fun x).1 = 2 * (eC ⟨y, hy⟩).1 +
        (eFib ⟨y, hy⟩ ⟨x, mem_partialFiberFinset_iff.mpr hx⟩).1 := fun {x y} hx hy ↦ by
    dsimp [e₁Fun]; split <;> rename_i h'
    · rw [hx] at h'; cases h'
    · rw [hx] at h'; cases Option.some.inj h'; simp [hy]
  have he₁_uniq : ∀ {x y : α} (hx : f x = some y) (hy : y ∉ collTargetFinset f),
      (e₁Fun x).1 = A + (eU ⟨y, hmemU hx hy⟩).1 := fun {x y} hx hy ↦ by
    dsimp [e₁Fun]; split <;> rename_i h'
    · rw [hx] at h'; cases h'
    · rw [hx] at h'; cases Option.some.inj h'; simp [hy]
  have he₁Inj : Function.Injective e₁Fun := by
    intro x₁ x₂ heq
    have hval : (e₁Fun x₁).1 = (e₁Fun x₂).1 := congrArg Fin.val heq
    cases hx₁ : f x₁ with
    | none =>
      rw [he₁_none hx₁] at hval
      cases hx₂ : f x₂ with
      | none =>
        rw [he₁_none hx₂] at hval
        have hn : (eN ⟨x₁, mem_unmappedItems_iff.mpr hx₁⟩).1 =
            (eN ⟨x₂, mem_unmappedItems_iff.mpr hx₂⟩).1 := by omega
        exact congrArg Subtype.val (eN.injective (Fin.ext hn))
      | some y₂ =>
        by_cases hy₂ : y₂ ∈ collTargetFinset f
        · rw [he₁_coll hx₂ hy₂] at hval; omega
        · rw [he₁_uniq hx₂ hy₂] at hval; omega
    | some y₁ =>
      cases hx₂ : f x₂ with
      | none =>
        rw [he₁_none hx₂] at hval
        by_cases hy₁ : y₁ ∈ collTargetFinset f
        · rw [he₁_coll hx₁ hy₁] at hval; omega
        · rw [he₁_uniq hx₁ hy₁] at hval; omega
      | some y₂ =>
        by_cases hy₁ : y₁ ∈ collTargetFinset f <;> by_cases hy₂ : y₂ ∈ collTargetFinset f
        · rw [he₁_coll hx₁ hy₁, he₁_coll hx₂ hy₂] at hval
          have hc : (eC ⟨y₁, hy₁⟩).1 = (eC ⟨y₂, hy₂⟩).1 := by omega
          have hyEq : y₁ = y₂ := congrArg Subtype.val (eC.injective (Fin.ext hc))
          subst hyEq
          have hf : (eFib ⟨y₁, hy₁⟩ ⟨x₁, mem_partialFiberFinset_iff.mpr hx₁⟩).1 =
              (eFib ⟨y₁, hy₁⟩ ⟨x₂, mem_partialFiberFinset_iff.mpr hx₂⟩).1 := by omega
          exact congrArg Subtype.val ((eFib ⟨y₁, hy₁⟩).injective (Fin.ext hf))
        · rw [he₁_coll hx₁ hy₁, he₁_uniq hx₂ hy₂] at hval; omega
        · rw [he₁_uniq hx₁ hy₁, he₁_coll hx₂ hy₂] at hval; omega
        · rw [he₁_uniq hx₁ hy₁, he₁_uniq hx₂ hy₂] at hval
          have hu : (eU ⟨y₁, hmemU hx₁ hy₁⟩).1 = (eU ⟨y₂, hmemU hx₂ hy₂⟩).1 := by omega
          have hyEq : y₁ = y₂ := congrArg Subtype.val (eU.injective (Fin.ext hu))
          subst hyEq
          have hc1 : (partialFiberFinset f y₁).card = 1 :=
            (Finset.mem_filter.mp (hmemU hx₁ hy₁)).2
          exact Finset.card_le_one.mp (le_of_eq hc1)
            x₁ (mem_partialFiberFinset_iff.mpr hx₁)
            x₂ (mem_partialFiberFinset_iff.mpr hx₂)
  let e₁ : α ≃ Fin (A + B + C) :=
    Equiv.ofBijective e₁Fun
      ⟨he₁Inj, ((Fintype.bijective_iff_injective_and_card e₁Fun).mpr
        ⟨he₁Inj, by rw [hcardα, Fintype.card_fin]⟩).2⟩
  refine ⟨e₁, e₂, fun x ↦ ?_⟩
  change canonicalTwoMaxPartial A B C (e₁Fun x) = (f x).map e₂Fun
  cases hfx : f x with
  | none =>
    have hv := he₁_none hfx
    have h1 : ¬ (e₁Fun x).1 < 2 * (A / 2) := by omega
    have h2 : ¬ (e₁Fun x).1 < 2 * (A / 2) + B := by omega
    simp only [Option.map_none, canonicalTwoMaxPartial, h1, h2, ↓reduceDIte]
  | some y =>
    simp only [Option.map_some, canonicalTwoMaxPartial]
    by_cases hy₁ : y ∈ collTargetFinset f
    · have hv := he₁_coll hfx hy₁
      have hlt : (e₁Fun x).1 < 2 * (A / 2) := by omega
      simp only [hlt, ↓reduceDIte, e₂Fun, hy₁, Option.some.injEq, Fin.ext_iff]
      omega
    · have hv := he₁_uniq hfx hy₁
      have hy₂ := hmemU hfx hy₁
      have h1 : ¬ (e₁Fun x).1 < 2 * (A / 2) := by omega
      have h2 : (e₁Fun x).1 < 2 * (A / 2) + B := by omega
      simp only [h1, h2, ↓reduceDIte, e₂Fun, hy₁, hy₂, Option.some.injEq, Fin.ext_iff]
      omega

/-- The number of `f`-derangements of any partial `2`-max function depends only on its
parameters `(A, B, C)` (`main.tex:66, 122`). -/
theorem numPartialFDerangements_eq_twoMaxDerangements {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : ℕ} {f : α → Option α} (h : HasTwoMaxParams A B C f) :
    numPartialFDerangements f = twoMaxDerangements A B C := by
  rcases exists_equiv_canonicalTwoMaxPartial h with ⟨e₁, e₂, hcompat⟩
  rw [twoMaxDerangements_def]
  exact numPartialFDerangements_congr e₁ e₂ hcompat

/-- `D[0, n, 0]` equals the standard derangement count `numDerangements n` (`main.tex:157`). -/
theorem twoMaxDerangements_zero_left_zero_right (n : ℕ) :
    twoMaxDerangements 0 n 0 = numDerangements n := by
  have hparams : HasTwoMaxParams 0 n 0 (fun x : Fin n ↦ some x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y
      have hEq : partialFiberFinset (fun x : Fin n ↦ some x) y = {y} := by ext x; simp
      rw [hEq, Finset.card_singleton]; omega
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rcases mem_collisionItems_iff.mp hx with ⟨y, _, hc⟩
      have hEq : partialFiberFinset (fun z : Fin n ↦ some z) y = {y} := by ext z; simp
      rw [hEq, Finset.card_singleton] at hc; omega
    · have hEq : uniqueItems (fun x : Fin n ↦ some x) = Finset.univ := by
        ext x
        simp only [mem_uniqueItems_iff, Finset.mem_univ, iff_true]
        refine ⟨x, rfl, ?_⟩
        have hf : partialFiberFinset (fun z : Fin n ↦ some z) x = {x} := by ext z; simp
        rw [hf, Finset.card_singleton]
      rw [hEq, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      have h' := mem_unmappedItems_iff.mp hx
      cases h'
  rw [← numPartialFDerangements_eq_twoMaxDerangements hparams,
    show (fun x : Fin n ↦ some x) = fun x : Fin n ↦ some (id x) from rfl,
    numPartialFDerangements_some, numFDerangements_id, Fintype.card_fin]

/-- `D[0, 0, C] = C!` (every permutation is an `f`-derangement when `f` is everywhere undefined). -/
theorem twoMaxDerangements_zero_zero (C : ℕ) :
    twoMaxDerangements 0 0 C = C.factorial := by
  have hparams : HasTwoMaxParams 0 0 C (fun _ : Fin C ↦ (none : Option (Fin C))) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro y
      have hEq : partialFiberFinset (fun _ : Fin C ↦ (none : Option (Fin C))) y = ∅ := by
        ext x; simp
      rw [hEq, Finset.card_empty]; omega
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; rcases mem_collisionItems_iff.mp hx with ⟨_, hy, _⟩; cases hy
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx; rcases mem_uniqueItems_iff.mp hx with ⟨_, hy, _⟩; cases hy
    · have hEq : unmappedItems (fun _ : Fin C ↦ (none : Option (Fin C))) = Finset.univ := by
        ext x; simp
      rw [hEq, Finset.card_univ, Fintype.card_fin]
  rw [← numPartialFDerangements_eq_twoMaxDerangements hparams, numPartialFDerangements_def]
  have hset : partialFDerangements (fun _ : Fin C ↦ (none : Option (Fin C))) = Set.univ := by
    ext g; simp
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun g ↦ by rw [hset]),
    Fintype.card_congr (Equiv.Set.univ (Equiv.Perm (Fin C))), Fintype.card_perm, Fintype.card_fin]

end CanonicalTwoMax

/-! ### 3. Recursion Formulas 2 and 1 (`main.tex:124-142`) -/

section RecursionFormulas

private lemma partialFiberFinset_liftSum {m : ℕ} (f₀ : Fin m → Option (Fin m))
    (g : Fin 2 → Option (Fin 2)) (y : Fin m ⊕ Fin 2) :
    let f : Fin m ⊕ Fin 2 → Option (Fin m ⊕ Fin 2) :=
      Sum.elim (fun i ↦ (f₀ i).map Sum.inl) (fun j ↦ (g j).map Sum.inr)
    partialFiberFinset f y =
      match y with
      | Sum.inl i => (partialFiberFinset f₀ i).map ⟨Sum.inl, Sum.inl_injective⟩
      | Sum.inr j => (partialFiberFinset g j).map ⟨Sum.inr, Sum.inr_injective⟩ := by
  intro f
  cases y with
  | inl i =>
    ext x; cases x with
    | inl a =>
      simp only [mem_partialFiberFinset_iff, f, Sum.elim_inl, Finset.mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right]
      cases f₀ a <;> simp
    | inr b =>
      simp only [mem_partialFiberFinset_iff, f, Sum.elim_inr, Finset.mem_map,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
      cases g b <;> simp
  | inr j =>
    ext x; cases x with
    | inl a =>
      simp only [mem_partialFiberFinset_iff, f, Sum.elim_inl, Finset.mem_map,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, iff_false]
      cases f₀ a <;> simp
    | inr b =>
      simp only [mem_partialFiberFinset_iff, f, Sum.elim_inr, Finset.mem_map,
        Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]
      cases g b <;> simp

private lemma card_filter_fiber_liftSum {m : ℕ} (f₀ : Fin m → Option (Fin m))
    (g : Fin 2 → Option (Fin 2)) (k : ℕ) :
    let f : Fin m ⊕ Fin 2 → Option (Fin m ⊕ Fin 2) :=
      Sum.elim (fun i ↦ (f₀ i).map Sum.inl) (fun j ↦ (g j).map Sum.inr)
    (Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = k)).card =
      (Finset.univ.filter (fun x ↦ ∃ y, f₀ x = some y ∧ (partialFiberFinset f₀ y).card = k)).card +
      (Finset.univ.filter (fun x ↦
        ∃ y, g x = some y ∧ (partialFiberFinset g y).card = k)).card := by
  intro f
  have hfib := partialFiberFinset_liftSum f₀ g
  have hEq :
      Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = k) =
      (Finset.univ.filter (fun x ↦ ∃ y, f₀ x = some y ∧ (partialFiberFinset f₀ y).card = k)).map
        ⟨Sum.inl, Sum.inl_injective⟩ ∪
      (Finset.univ.filter (fun x ↦ ∃ y, g x = some y ∧ (partialFiberFinset g y).card = k)).map
        ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x; cases x with
    | inl a =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
        exists_false, or_false, f, Sum.elim_inl]
      constructor
      · rintro ⟨y, hy, hc⟩
        cases hfa : f₀ a with
        | none => rw [hfa] at hy; cases hy
        | some z =>
          rw [hfa, Option.map_some, Option.some.injEq] at hy; subst hy
          rw [hfib (Sum.inl z), Finset.card_map] at hc; exact ⟨z, rfl, hc⟩
      · rintro ⟨z, hz, hc⟩
        exact ⟨Sum.inl z, by rw [hz]; rfl, by rw [hfib (Sum.inl z), Finset.card_map]; exact hc⟩
    | inr b =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
        Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
        exists_eq_right, f, Sum.elim_inr]
      constructor
      · rintro ⟨y, hy, hc⟩
        cases hgb : g b with
        | none => rw [hgb] at hy; cases hy
        | some z =>
          rw [hgb, Option.map_some, Option.some.injEq] at hy; subst hy
          rw [hfib (Sum.inr z), Finset.card_map] at hc; exact ⟨z, rfl, hc⟩
      · rintro ⟨z, hz, hc⟩
        exact ⟨Sum.inr z, by rw [hz]; rfl, by rw [hfib (Sum.inr z), Finset.card_map]; exact hc⟩
  rw [hEq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
  rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, h⟩; cases h

private lemma hasTwoMaxParams_liftSum {m A B C A' B' C' : ℕ}
    {f₀ : Fin m → Option (Fin m)} {g : Fin 2 → Option (Fin 2)}
    (hf₀ : HasTwoMaxParams A B C f₀) (hg : HasTwoMaxParams A' B' C' g) :
    HasTwoMaxParams (A + A') (B + B') (C + C')
      (Sum.elim (fun i ↦ (f₀ i).map Sum.inl) (fun j ↦ (g j).map Sum.inr)) := by
  set f : Fin m ⊕ Fin 2 → Option (Fin m ⊕ Fin 2) :=
    Sum.elim (fun i ↦ (f₀ i).map Sum.inl) (fun j ↦ (g j).map Sum.inr)
  have hfib := partialFiberFinset_liftSum f₀ g
  refine ⟨fun y ↦ ?_, ?_, ?_, ?_⟩
  · rw [hfib y]; cases y with
    | inl i => simpa using hf₀.1 i
    | inr j => simpa using hg.1 j
  · rw [collisionItems_def, ← hf₀.2.1, ← hg.2.1, collisionItems_def, collisionItems_def]
    convert card_filter_fiber_liftSum f₀ g 2
  · rw [uniqueItems_def, ← hf₀.2.2.1, ← hg.2.2.1, uniqueItems_def, uniqueItems_def]
    convert card_filter_fiber_liftSum f₀ g 1
  · have hEq : unmappedItems f =
        (unmappedItems f₀).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (unmappedItems g).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext x; cases x with
      | inl a =>
        simp only [mem_unmappedItems_iff, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, reduceCtorEq,
          and_false, exists_false, or_false, f, Sum.elim_inl]
        cases f₀ a <;> simp
      | inr b =>
        simp only [mem_unmappedItems_iff, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, reduceCtorEq, and_false, exists_false, false_or,
          Sum.inr.injEq, exists_eq_right, f, Sum.elim_inr]
        cases g b <;> simp
    rw [hEq, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, hf₀.2.2.2, hg.2.2.2]
    rw [Finset.disjoint_left]; intro x hx₁ hx₂
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hx₁ hx₂
    rcases hx₁ with ⟨_, _, rfl⟩; rcases hx₂ with ⟨_, _, h⟩; cases h

/-- **Recursion Formula 2** (additive form, `main.tex:137-139`): for even `A`,
`D[A, B + 2, C] = D[A + 2, B, C] + D[A, B, C]`. -/
theorem twoMaxDerangements_rec2 {A : ℕ} (hA : Even A) (B C : ℕ) :
    twoMaxDerangements A (B + 2) C =
      twoMaxDerangements (A + 2) B C + twoMaxDerangements A B C := by
  classical
  set m := A + B + C
  set f₀ := canonicalTwoMaxPartial A B C
  set gId : Fin 2 → Option (Fin 2) := fun j ↦ some j
  set gConst : Fin 2 → Option (Fin 2) := fun _ ↦ some 1
  set f : Fin m ⊕ Fin 2 → Option (Fin m ⊕ Fin 2) :=
    Sum.elim (fun i ↦ (f₀ i).map Sum.inl) (fun j ↦ (gId j).map Sum.inr)
  set fStar : Fin m ⊕ Fin 2 → Option (Fin m ⊕ Fin 2) :=
    Sum.elim (fun i ↦ (f₀ i).map Sum.inl) (fun j ↦ (gConst j).map Sum.inr)
  have hf₀ : HasTwoMaxParams A B C f₀ := hasTwoMaxParams_canonicalTwoMaxPartial hA
  have hgId : HasTwoMaxParams 0 2 0 gId :=
    ⟨fun y ↦ by fin_cases y <;> decide, by decide, by decide, by decide⟩
  have hgConst : HasTwoMaxParams 2 0 0 gConst :=
    ⟨fun y ↦ by fin_cases y <;> decide, by decide, by decide, by decide⟩
  have hf : HasTwoMaxParams A (B + 2) C f := by
    simpa [Nat.add_zero] using hasTwoMaxParams_liftSum hf₀ hgId
  have hfStar : HasTwoMaxParams (A + 2) B C fStar := by
    simpa [Nat.add_zero] using hasTwoMaxParams_liftSum hf₀ hgConst
  rw [← numPartialFDerangements_eq_twoMaxDerangements hf,
    ← numPartialFDerangements_eq_twoMaxDerangements hfStar,
    twoMaxDerangements_def, numPartialFDerangements_def, numPartialFDerangements_def,
    numPartialFDerangements_def]
  set x₀ : Fin m ⊕ Fin 2 := Sum.inr 0
  set x₁ : Fin m ⊕ Fin 2 := Sum.inr 1
  have hx₀₁ : x₀ ≠ x₁ := by simp [x₀, x₁]
  let P : partialFDerangements f → Prop := fun p ↦ p.1 x₀ = x₁ ∧ p.1 x₁ = x₀
  rw [show Fintype.card (partialFDerangements f) =
      Fintype.card {p : partialFDerangements f // ¬ P p} +
      Fintype.card {p : partialFDerangements f // P p} by
    have h1 := Fintype.card_subtype_compl P
    have h2 := Fintype.card_subtype_le P
    omega]
  congr 1
  · let sw : Equiv.Perm (Fin m ⊕ Fin 2) := Equiv.swap x₀ x₁
    have hsw_inl : ∀ i : Fin m, sw (Sum.inl i) = Sum.inl i := fun i ↦
      Equiv.swap_apply_of_ne_of_ne (by simp [x₀]) (by simp [x₁])
    have hsw_sq : sw * sw = 1 := Equiv.swap_mul_self x₀ x₁
    have hto : ∀ p : {p : partialFDerangements f // ¬ P p},
        (if p.1.1 x₀ = x₁ then sw * p.1.1 else p.1.1) ∈ partialFDerangements fStar := by
      intro ⟨⟨p, hp⟩, hnp⟩
      have hp' := mem_partialFDerangements_iff.mp hp
      have hp₁ : p x₁ ≠ x₁ := fun h ↦ hp' x₁ (by simp [f, gId, x₁, h])
      rw [mem_partialFDerangements_iff]
      by_cases h01 : p x₀ = x₁
      · simp only [h01, ↓reduceIte]
        have hp₁0 : p x₁ ≠ x₀ := fun h ↦ hnp ⟨h01, h⟩
        intro x; cases x with
        | inl i =>
          cases hfi : f₀ i with
          | none => simp [fStar, hfi]
          | some z =>
            intro hEq
            simp only [fStar, Sum.elim_inl, hfi, Option.map_some, Option.some.injEq,
              Equiv.Perm.mul_apply] at hEq
            have hswz : p (Sum.inl i) = Sum.inl z := by
              have := congrArg sw hEq
              rw [hsw_inl z, ← Equiv.Perm.mul_apply, hsw_sq, Equiv.Perm.one_apply] at this
              exact this.symm
            exact hp' (Sum.inl i) (by simp [f, hfi, hswz])
        | inr j =>
          fin_cases j
          · simp [fStar, gConst, x₀, x₁, sw, h01, Equiv.Perm.mul_apply]
          · have hsw1 : sw (p x₁) = p x₁ := Equiv.swap_apply_of_ne_of_ne hp₁0 hp₁
            simp [fStar, gConst, x₁, Equiv.Perm.mul_apply, hsw1, hp₁.symm]
      · simp only [h01, ↓reduceIte]
        intro x; cases x with
        | inl i => exact hp' (Sum.inl i)
        | inr j =>
          fin_cases j
          · simp [fStar, gConst, x₀, x₁, Ne.symm h01]
          · simp [fStar, gConst, x₁, hp₁.symm]
    have hinv : ∀ q : partialFDerangements fStar,
        ∃ hq : (if q.1 x₀ = x₀ then sw * q.1 else q.1) ∈ partialFDerangements f,
          ¬ P ⟨if q.1 x₀ = x₀ then sw * q.1 else q.1, hq⟩ := by
      intro ⟨q, hq⟩
      have hq' := mem_partialFDerangements_iff.mp hq
      have hq₀ : q x₀ ≠ x₁ := fun h ↦ hq' x₀ (by simp [fStar, gConst, x₀, x₁, h])
      have hq₁ : q x₁ ≠ x₁ := fun h ↦ hq' x₁ (by simp [fStar, gConst, x₁, h])
      by_cases h00 : q x₀ = x₀
      · have hq₁0 : q x₁ ≠ x₀ := fun h ↦ hx₀₁ (q.injective (h00.trans h.symm))
        have hsw1 : sw (q x₁) = q x₁ := Equiv.swap_apply_of_ne_of_ne hq₁0 hq₁
        have hmem : (if q x₀ = x₀ then sw * q else q) ∈ partialFDerangements f := by
          simp only [h00, ↓reduceIte, mem_partialFDerangements_iff]
          intro x; cases x with
          | inl i =>
            cases hfi : f₀ i with
            | none => simp [f, hfi]
            | some z =>
              intro hEq
              simp only [f, Sum.elim_inl, hfi, Option.map_some, Option.some.injEq,
                Equiv.Perm.mul_apply] at hEq
              have hswz : q (Sum.inl i) = Sum.inl z := by
                have := congrArg sw hEq
                rw [hsw_inl z, ← Equiv.Perm.mul_apply, hsw_sq, Equiv.Perm.one_apply] at this
                exact this.symm
              exact hq' (Sum.inl i) (by simp [fStar, hfi, hswz])
          | inr j =>
            fin_cases j
            · simp [f, gId, x₀, x₁, sw, h00, Equiv.Perm.mul_apply]
            · simp [f, gId, x₁, Equiv.Perm.mul_apply, hsw1, hq₁.symm]
        refine ⟨hmem, ?_⟩
        simp only [P, h00, ↓reduceIte, Equiv.Perm.mul_apply, not_and]
        intro _; rw [hsw1]; exact hq₁0
      · have hmem : (if q x₀ = x₀ then sw * q else q) ∈ partialFDerangements f := by
          simp only [h00, ↓reduceIte, mem_partialFDerangements_iff]
          intro x; cases x with
          | inl i => exact hq' (Sum.inl i)
          | inr j =>
            fin_cases j
            · simp [f, gId, x₀, Ne.symm h00]
            · simp [f, gId, x₁, hq₁.symm]
        exact ⟨hmem, by simp only [P, h00, ↓reduceIte, not_and]; intro h; exact absurd h hq₀⟩
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨if p.1.1 x₀ = x₁ then sw * p.1.1 else p.1.1, hto p⟩
        invFun := fun q ↦ ⟨⟨_, (hinv q).1⟩, (hinv q).2⟩
        left_inv := fun ⟨⟨p, hp⟩, _⟩ ↦ by
          apply Subtype.ext; apply Subtype.ext
          by_cases h01 : p x₀ = x₁
          · have hsw0 : (sw * p) x₀ = x₀ := by simp [sw, Equiv.Perm.mul_apply, h01]
            simp only [h01, ↓reduceIte, hsw0, ← mul_assoc, hsw_sq, one_mul]
          · have hp₀ : p x₀ ≠ x₀ := fun h ↦
              mem_partialFDerangements_iff.mp hp x₀ (by simp [f, gId, x₀, h])
            simp only [h01, ↓reduceIte, hp₀]
        right_inv := fun ⟨q, hq⟩ ↦ by
          apply Subtype.ext
          by_cases h00 : q x₀ = x₀
          · have hsw0 : (sw * q) x₀ = x₁ := by simp [sw, Equiv.Perm.mul_apply, h00]
            simp only [h00, ↓reduceIte, hsw0, ← mul_assoc, hsw_sq, one_mul]
          · have hq₀ : q x₀ ≠ x₁ := fun h ↦
              mem_partialFDerangements_iff.mp hq x₀ (by simp [fStar, gConst, x₀, x₁, h])
            simp only [h00, ↓reduceIte, hq₀] }
  · have hinl : ∀ (p : {p : partialFDerangements f // P p}) (i : Fin m),
        ∃ a : Fin m, p.1.1 (Sum.inl i) = Sum.inl a := fun p i ↦ by
      cases hpi : p.1.1 (Sum.inl i) with
      | inl a => exact ⟨a, rfl⟩
      | inr j =>
        fin_cases j
        · exact absurd (p.1.1.injective (hpi.trans p.2.2.symm)) (by simp [x₁])
        · exact absurd (p.1.1.injective (hpi.trans p.2.1.symm)) (by simp [x₀])
    have hinlSymm : ∀ (p : {p : partialFDerangements f // P p}) (i : Fin m),
        ∃ a : Fin m, p.1.1.symm (Sum.inl i) = Sum.inl a := fun p i ↦ by
      cases hpi : p.1.1.symm (Sum.inl i) with
      | inl a => exact ⟨a, rfl⟩
      | inr j =>
        have hEq := congrArg p.1.1 hpi; rw [Equiv.apply_symm_apply] at hEq
        fin_cases j
        · dsimp at hEq; change Sum.inl i = p.1.1 x₀ at hEq; rw [p.2.1] at hEq; simp [x₁] at hEq
        · dsimp at hEq; change Sum.inl i = p.1.1 x₁ at hEq; rw [p.2.2] at hEq; simp [x₀] at hEq
    let toPerm : {p : partialFDerangements f // P p} → Equiv.Perm (Fin m) := fun p ↦
      { toFun := fun i ↦ (hinl p i).choose
        invFun := fun i ↦ (hinlSymm p i).choose
        left_inv := fun i ↦ by
          have h1 := (hinl p i).choose_spec
          have h2 := (hinlSymm p (hinl p i).choose).choose_spec
          exact Sum.inl_injective (calc
            Sum.inl (hinlSymm p (hinl p i).choose).choose
                = p.1.1.symm (Sum.inl (hinl p i).choose) := h2.symm
            _ = p.1.1.symm (p.1.1 (Sum.inl i)) := congrArg p.1.1.symm h1.symm
            _ = Sum.inl i := Equiv.symm_apply_apply _ _)
        right_inv := fun i ↦ by
          have h1 := (hinlSymm p i).choose_spec
          have h2 := (hinl p (hinlSymm p i).choose).choose_spec
          exact Sum.inl_injective (calc
            Sum.inl (hinl p (hinlSymm p i).choose).choose
                = p.1.1 (Sum.inl (hinlSymm p i).choose) := h2.symm
            _ = p.1.1 (p.1.1.symm (Sum.inl i)) := congrArg p.1.1 h1.symm
            _ = Sum.inl i := Equiv.apply_symm_apply _ _) }
    refine Fintype.card_congr
      { toFun := fun p ↦ ⟨toPerm p, mem_partialFDerangements_iff.mpr fun i hi ↦ by
          have h1 : p.1.1 (Sum.inl i) = Sum.inl (toPerm p i) := (hinl p i).choose_spec
          exact mem_partialFDerangements_iff.mp p.1.2 (Sum.inl i)
            (by change (canonicalTwoMaxPartial A B C i).map Sum.inl = some (p.1.1 (Sum.inl i))
                rw [hi, h1]; rfl)⟩
        invFun := fun q ↦
          ⟨⟨Equiv.sumCongr q.1 (Equiv.swap (0 : Fin 2) 1),
            mem_partialFDerangements_iff.mpr fun x ↦ by
              cases x with
              | inl i =>
                cases hfi : f₀ i with
                | none => simp [f, hfi]
                | some z =>
                  intro hEq
                  simp only [f, Sum.elim_inl, hfi, Option.map_some, Equiv.sumCongr_apply,
                    Sum.map_inl, Option.some.injEq, Sum.inl.injEq] at hEq
                  exact mem_partialFDerangements_iff.mp q.2 i
                    (show f₀ i = some (q.1 i) by rw [hfi, hEq])
              | inr j => fin_cases j <;> simp [f, gId, Equiv.sumCongr_apply]⟩,
            ⟨by simp [x₀, x₁, Equiv.sumCongr_apply], by simp [x₀, x₁, Equiv.sumCongr_apply]⟩⟩
        left_inv := fun p ↦ by
          apply Subtype.ext; apply Subtype.ext; ext x
          cases x with
          | inl i => exact (hinl p i).choose_spec.symm
          | inr j => fin_cases j <;> [exact p.2.1.symm; exact p.2.2.symm]
        right_inv := fun q ↦ by
          apply Subtype.ext; apply Equiv.ext; intro i
          apply Sum.inl_injective
          exact ((hinl _ i).choose_spec.symm).trans (by simp [Equiv.sumCongr_apply]) }

/-- **Recursion Formula 2** (subtraction form, `main.tex:137`): for even `A` and `B ≥ 2`,
`D[A, B, C] = D[A + 2, B - 2, C] + D[A, B - 2, C]`. -/
theorem twoMaxDerangements_rec2_sub {A B : ℕ} (hA : Even A) (hB : 2 ≤ B) (C : ℕ) :
    twoMaxDerangements A B C =
      twoMaxDerangements (A + 2) (B - 2) C + twoMaxDerangements A (B - 2) C := by
  have h := twoMaxDerangements_rec2 hA (B - 2) C
  rwa [Nat.sub_add_cancel hB] at h

private def eraseTarget {α : Type*} [DecidableEq α] (f : α → Option α) (j : α) (x : α) :
    Option α :=
  if f x = some j then none else f x

private lemma partialFiberFinset_eraseTarget {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option α) (j y : α) :
    partialFiberFinset (eraseTarget f j) y = if y = j then ∅ else partialFiberFinset f y := by
  split_ifs with hy
  · subst hy; ext x
    simp only [mem_partialFiberFinset_iff, eraseTarget, Finset.notMem_empty, iff_false]
    split_ifs with hfx <;> [simp; exact hfx]
  · ext x; simp only [mem_partialFiberFinset_iff, eraseTarget]
    split_ifs with hfx
    · simp only [false_iff]; intro h'; exact hy (Option.some.inj (h'.symm.trans hfx))
    · rfl

private lemma filter_fiber_eraseTarget {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option α) (j : α) (k : ℕ) :
    Finset.univ.filter
      (fun x ↦ ∃ y, eraseTarget f j x = some y ∧ (partialFiberFinset (eraseTarget f j) y).card = k)
      =
      Finset.univ.filter (fun x ↦ ∃ y, f x = some y ∧ (partialFiberFinset f y).card = k) \
        partialFiberFinset f j := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    mem_partialFiberFinset_iff]
  by_cases hfx : f x = some j
  · simp [eraseTarget, hfx]
  · simp only [eraseTarget, hfx, ↓reduceIte, not_false_eq_true, and_true]
    constructor <;> rintro ⟨y, hy, hc⟩
    · have hyj : y ≠ j := fun h ↦ hfx (h ▸ hy)
      simp only [partialFiberFinset_eraseTarget, hyj, ↓reduceIte] at hc
      exact ⟨y, hy, hc⟩
    · have hyj : y ≠ j := fun h ↦ hfx (h ▸ hy)
      exact ⟨y, hy, by simp only [partialFiberFinset_eraseTarget, hyj, ↓reduceIte]; exact hc⟩

private lemma hasTwoMaxParams_eraseTarget_empty {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : ℕ} {f : α → Option α} (hf : HasTwoMaxParams A B C f) {j : α}
    (hj : (partialFiberFinset f j).card = 0) :
    HasTwoMaxParams A B C (eraseTarget f j) := by
  have hEq : eraseTarget f j = f := by
    funext x; dsimp [eraseTarget]; split_ifs with hfx
    · exfalso
      have hmem : x ∈ partialFiberFinset f j := mem_partialFiberFinset_iff.mpr hfx
      rw [Finset.card_eq_zero.mp hj] at hmem; exact Finset.notMem_empty x hmem
    · rfl
  rwa [hEq]

private lemma card_unmappedItems_eraseTarget {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → Option α) (j : α) :
    (unmappedItems (eraseTarget f j)).card =
      (unmappedItems f).card + (partialFiberFinset f j).card := by
  have hdisj : Disjoint (unmappedItems f) (partialFiberFinset f j) :=
    Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      have h1 := mem_unmappedItems_iff.mp hx₁
      have h2 := mem_partialFiberFinset_iff.mp hx₂
      rw [h1] at h2; cases h2
  have hEq : unmappedItems (eraseTarget f j) = unmappedItems f ∪ partialFiberFinset f j := by
    ext x
    simp only [mem_unmappedItems_iff, Finset.mem_union, mem_partialFiberFinset_iff, eraseTarget]
    split_ifs with hfx <;> simp [hfx]
  rw [hEq, Finset.card_union_of_disjoint hdisj]

private lemma hasTwoMaxParams_eraseTarget_uniq {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : ℕ} {f : α → Option α} (hf : HasTwoMaxParams A B C f) {j : α}
    (hj : (partialFiberFinset f j).card = 1) :
    HasTwoMaxParams A (B - 1) (C + 1) (eraseTarget f j) := by
  refine ⟨fun y ↦ by rw [partialFiberFinset_eraseTarget]; split_ifs <;> [simp; exact hf.1 y],
    ?_, ?_, ?_⟩
  · have hdisj : Disjoint (collisionItems f) (partialFiberFinset f j) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rcases mem_collisionItems_iff.mp hx₁ with ⟨y, hy, hc⟩
        have := Option.some.inj (hy.symm.trans (mem_partialFiberFinset_iff.mp hx₂))
        subst this; omega
    rw [collisionItems_def, filter_fiber_eraseTarget, ← collisionItems_def, hdisj.sdiff_eq_left,
      hf.2.1]
  · have hsub : partialFiberFinset f j ⊆ uniqueItems f := fun x hx ↦
      mem_uniqueItems_iff.mpr ⟨j, mem_partialFiberFinset_iff.mp hx, hj⟩
    rw [uniqueItems_def, filter_fiber_eraseTarget, ← uniqueItems_def,
      Finset.card_sdiff_of_subset hsub, hf.2.2.1, hj]
  · rw [card_unmappedItems_eraseTarget, hf.2.2.2, hj]

private lemma hasTwoMaxParams_eraseTarget_coll {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : ℕ} {f : α → Option α} (hf : HasTwoMaxParams A B C f) {j : α}
    (hj : (partialFiberFinset f j).card = 2) :
    HasTwoMaxParams (A - 2) B (C + 2) (eraseTarget f j) := by
  refine ⟨fun y ↦ by rw [partialFiberFinset_eraseTarget]; split_ifs <;> [simp; exact hf.1 y],
    ?_, ?_, ?_⟩
  · have hsub : partialFiberFinset f j ⊆ collisionItems f := fun x hx ↦
      mem_collisionItems_iff.mpr ⟨j, mem_partialFiberFinset_iff.mp hx, hj⟩
    rw [collisionItems_def, filter_fiber_eraseTarget, ← collisionItems_def,
      Finset.card_sdiff_of_subset hsub, hf.2.1, hj]
  · have hdisj : Disjoint (uniqueItems f) (partialFiberFinset f j) :=
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
        rcases mem_uniqueItems_iff.mp hx₁ with ⟨y, hy, hc⟩
        have := Option.some.inj (hy.symm.trans (mem_partialFiberFinset_iff.mp hx₂))
        subst this; omega
    rw [uniqueItems_def, filter_fiber_eraseTarget, ← uniqueItems_def, hdisj.sdiff_eq_left,
      hf.2.2.1]
  · rw [card_unmappedItems_eraseTarget, hf.2.2.2, hj]

/-- **Recursion Formula 1** (successor form, `main.tex:124-128`): for even `A` and any `B', C : ℕ`,
`D[A, B' + 1, C] = (C + A / 2) * D[A, B', C] + B' * D[A, B' - 1, C + 1]`
`+ (A / 2) * D[A - 2, B', C + 2]`. -/
theorem twoMaxDerangements_rec1_succ {A : ℕ} (hA : Even A) (B' C : ℕ) :
    twoMaxDerangements A (B' + 1) C =
      (C + A / 2) * twoMaxDerangements A B' C +
        B' * twoMaxDerangements A (B' - 1) (C + 1) +
        (A / 2) * twoMaxDerangements (A - 2) B' (C + 2) := by
  classical
  set m := A + B' + C
  set f₀ := canonicalTwoMaxPartial A B' C
  have hf₀ : HasTwoMaxParams A B' C f₀ := hasTwoMaxParams_canonicalTwoMaxPartial hA
  set f : Option (Fin m) → Option (Option (Fin m)) :=
    fun x ↦ match x with | none => some none | some i => (f₀ i).map some
  have hfib_none : partialFiberFinset f none = {none} := by
    ext x; cases x with
    | none => simp [f]
    | some i => simp only [mem_partialFiberFinset_iff, f, Finset.mem_singleton, reduceCtorEq,
        iff_false]; cases f₀ i <;> simp
  have hfib_some : ∀ y : Fin m,
      partialFiberFinset f (some y) =
        (partialFiberFinset f₀ y).map ⟨some, Option.some_injective _⟩ := by
    intro y; ext x; cases x with
    | none => simp [f]
    | some i =>
      simp only [mem_partialFiberFinset_iff, f, Finset.mem_map, Function.Embedding.coeFn_mk,
        Option.some.injEq, exists_eq_right]
      cases f₀ i <;> simp
  have hf : HasTwoMaxParams A (B' + 1) C f := by
    refine ⟨fun y ↦ ?_, ?_, ?_, ?_⟩
    · cases y with
      | none => rw [hfib_none, Finset.card_singleton]; omega
      | some y => rw [hfib_some, Finset.card_map]; exact hf₀.1 y
    · have hEq : collisionItems f = (collisionItems f₀).map ⟨some, Option.some_injective _⟩ := by
        ext x; cases x with
        | none =>
          simp only [mem_collisionItems_iff, f, Finset.mem_map, Function.Embedding.coeFn_mk,
            reduceCtorEq, and_false, exists_false, iff_false, not_exists, not_and]
          intro y hy; cases Option.some.inj hy; rw [hfib_none, Finset.card_singleton]; omega
        | some i =>
          simp only [mem_collisionItems_iff, f, Finset.mem_map, Function.Embedding.coeFn_mk,
            Option.some.injEq, exists_eq_right]
          constructor
          · rintro ⟨y, hy, hc⟩
            cases hfi : f₀ i with
            | none => rw [hfi] at hy; cases hy
            | some z =>
              rw [hfi, Option.map_some, Option.some.injEq] at hy; subst hy
              rw [hfib_some, Finset.card_map] at hc; exact ⟨z, rfl, hc⟩
          · rintro ⟨z, hz, hc⟩
            exact ⟨some z, by rw [hz]; rfl, by rw [hfib_some, Finset.card_map]; exact hc⟩
      rw [hEq, Finset.card_map, hf₀.2.1]
    · have hEq : uniqueItems f =
          insert none ((uniqueItems f₀).map ⟨some, Option.some_injective _⟩) := by
        ext x; cases x with
        | none =>
          simp only [mem_uniqueItems_iff, f, Finset.mem_insert, true_or, iff_true]
          exact ⟨none, rfl, by rw [hfib_none, Finset.card_singleton]⟩
        | some i =>
          simp only [mem_uniqueItems_iff, f, Finset.mem_insert, reduceCtorEq, false_or,
            Finset.mem_map, Function.Embedding.coeFn_mk, Option.some.injEq, exists_eq_right]
          constructor
          · rintro ⟨y, hy, hc⟩
            cases hfi : f₀ i with
            | none => rw [hfi] at hy; cases hy
            | some z =>
              rw [hfi, Option.map_some, Option.some.injEq] at hy; subst hy
              rw [hfib_some, Finset.card_map] at hc; exact ⟨z, rfl, hc⟩
          · rintro ⟨z, hz, hc⟩
            exact ⟨some z, by rw [hz]; rfl, by rw [hfib_some, Finset.card_map]; exact hc⟩
      rw [hEq, Finset.card_insert_of_notMem, Finset.card_map, hf₀.2.2.1, add_comm]
      simp
    · have hEq : unmappedItems f = (unmappedItems f₀).map ⟨some, Option.some_injective _⟩ := by
        ext x; cases x with
        | none => simp [f]
        | some i =>
          simp only [mem_unmappedItems_iff, f, Finset.mem_map, Function.Embedding.coeFn_mk,
            Option.some.injEq, exists_eq_right]
          cases f₀ i <;> simp
      rw [hEq, Finset.card_map, hf₀.2.2.2]
  rw [← numPartialFDerangements_eq_twoMaxDerangements hf, numPartialFDerangements_def]
  have hneNone : ∀ g : partialFDerangements f, (g.1 none).isSome := fun g ↦ by
    have h0 := mem_partialFDerangements_iff.mp g.2 none
    cases hg0 : g.1 none with
    | none => exfalso; exact h0 (by simp [f, hg0])
    | some _ => rfl
  let decompEquiv : partialFDerangements f ≃
      Σ j : Fin m, partialFDerangements (eraseTarget f₀ j) :=
    { toFun := fun g ↦
        let j : Fin m := (g.1 none).get (hneNone g)
        have hgj : g.1 none = some j := (Option.some_get (hneNone g)).symm
        let h : Equiv.Perm (Option (Fin m)) := Equiv.swap none (some j) * g.1
        have hh0 : h none = none := by simp [h, Equiv.Perm.mul_apply, hgj]
        have hhsome : ∀ i : Fin m, (h (some i)).isSome := fun i ↦ by
          cases hhi : h (some i) with
          | none => have := h.injective (hhi.trans hh0.symm); cases this
          | some _ => rfl
        have hhsymmsome : ∀ i : Fin m, (h.symm (some i)).isSome := fun i ↦ by
          cases hhi : h.symm (some i) with
          | none =>
            have := congrArg h hhi; rw [Equiv.apply_symm_apply, hh0] at this; cases this
          | some _ => rfl
        let g' : Equiv.Perm (Fin m) :=
          { toFun := fun i ↦ (h (some i)).get (hhsome i)
            invFun := fun i ↦ (h.symm (some i)).get (hhsymmsome i)
            left_inv := fun i ↦ Option.some_injective _ (by
              rw [Option.some_get, Option.some_get, Equiv.symm_apply_apply])
            right_inv := fun i ↦ Option.some_injective _ (by
              rw [Option.some_get, Option.some_get, Equiv.apply_symm_apply]) }
        ⟨j, ⟨g', mem_partialFDerangements_iff.mpr fun i hi ↦ by
          dsimp only [eraseTarget] at hi
          by_cases hfi : f₀ i = some j
          · simp only [hfi, ↓reduceIte] at hi; cases hi
          · simp only [hfi, ↓reduceIte] at hi
            have hhi : h (some i) = some (g' i) := (Option.some_get (hhsome i)).symm
            have hgi : g.1 (some i) = Equiv.swap none (some j) (some (g' i)) := by
              rw [← hhi]; simp [h, Equiv.Perm.mul_apply]
            by_cases hgj' : g' i = j
            · rw [hgj'] at hi; exact hfi hi
            · have hsw : Equiv.swap (none : Option (Fin m)) (some j) (some (g' i)) =
                  some (g' i) :=
                Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hgj'])
              rw [hsw] at hgi
              exact mem_partialFDerangements_iff.mp g.2 (some i) (by simp [f, hi, hgi])⟩⟩
      invFun := fun ⟨j, g'⟩ ↦
        ⟨Equiv.swap none (some j) * Equiv.optionCongr g'.1,
          mem_partialFDerangements_iff.mpr fun x ↦ by
            cases x with
            | none => simp [f, Equiv.Perm.mul_apply]
            | some i =>
              cases hfi : f₀ i with
              | none => simp [f, hfi]
              | some y =>
                simp only [f, hfi, Option.map_some, Equiv.Perm.mul_apply, Equiv.optionCongr_apply,
                  ne_eq, Option.some.injEq]
                by_cases hyj : y = j
                · subst hyj; intro hEq
                  have h1 := congrArg (Equiv.swap (none : Option (Fin m)) (some y)) hEq
                  simp at h1
                · by_cases hgi : g'.1 i = j
                  · rw [hgi, Equiv.swap_apply_right]; simp
                  · rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp [hgi])]
                    intro hEq
                    have hEq' : y = g'.1 i := Option.some.inj hEq
                    have hg' := mem_partialFDerangements_iff.mp g'.2 i
                    have hne : f₀ i ≠ some j := by simp [hfi, hyj]
                    simp only [eraseTarget, hne, ↓reduceIte] at hg'
                    exact hg' (by rw [hfi, hEq'])⟩
      left_inv := fun g ↦ by
        apply Subtype.ext; apply Equiv.ext; intro x
        set j := (g.1 none).get (hneNone g)
        have hgj : g.1 none = some j := (Option.some_get (hneNone g)).symm
        cases x with
        | none => simp [Equiv.Perm.mul_apply, hgj]
        | some i =>
          simp only [Equiv.Perm.mul_apply, Equiv.optionCongr_apply, Option.map_some]
          change Equiv.swap none (some j)
            (some (((Equiv.swap none (some j) * g.1) (some i)).get _)) = g.1 (some i)
          rw [Option.some_get (x := (Equiv.swap none (some j) * g.1) (some i))]
          simp [Equiv.Perm.mul_apply]
      right_inv := fun ⟨j, g'⟩ ↦ by
        have h0 : (Equiv.swap (none : Option (Fin m)) (some j) * Equiv.optionCongr g'.1) none =
            some j := by simp [Equiv.Perm.mul_apply]
        have hheq : ∀ (j' : Fin m) (hj : j' = j)
            (p : partialFDerangements (eraseTarget f₀ j')), p.1 = g'.1 → HEq p g' := by
          rintro _ rfl p hp; exact heq_of_eq (Subtype.ext hp)
        refine Sigma.ext (by simp [h0]) (hheq _ (by simp [h0]) _ ?_)
        apply Equiv.ext; intro i
        change ((Equiv.swap none (some j) *
          (Equiv.swap none (some j) * Equiv.optionCongr g'.1)) (some i)).get _ = g'.1 i
        simp [← mul_assoc] }
  rw [Fintype.card_congr decompEquiv, Fintype.card_sigma]
  change ∑ j : Fin m, numPartialFDerangements (eraseTarget f₀ j) = _
  have hTargetCover : collTargetFinset f₀ ∪ uniqTargetFinset f₀ ∪ emptyTargetFinset f₀ =
      Finset.univ := by
    ext y
    simp only [Finset.mem_union, collTargetFinset, uniqTargetFinset, emptyTargetFinset,
      Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hle : (partialFiberFinset f₀ y).card ≤ 2 := hf₀.1 y; omega
  have hdCU : Disjoint (collTargetFinset f₀) (uniqTargetFinset f₀) :=
    Finset.disjoint_left.mpr fun y h₁ h₂ ↦ by
      simp only [collTargetFinset, uniqTargetFinset, Finset.mem_filter] at h₁ h₂; omega
  have hdCE : Disjoint (collTargetFinset f₀) (emptyTargetFinset f₀) :=
    Finset.disjoint_left.mpr fun y h₁ h₂ ↦ by
      simp only [collTargetFinset, emptyTargetFinset, Finset.mem_filter] at h₁ h₂; omega
  have hdUE : Disjoint (uniqTargetFinset f₀) (emptyTargetFinset f₀) :=
    Finset.disjoint_left.mpr fun y h₁ h₂ ↦ by
      simp only [uniqTargetFinset, emptyTargetFinset, Finset.mem_filter] at h₁ h₂; omega
  have hcollT : (collTargetFinset f₀).card = A / 2 := by
    have := card_collisionItems_eq_two_mul f₀; rw [hf₀.2.1] at this; omega
  have huniqT : (uniqTargetFinset f₀).card = B' := by
    rw [← card_uniqueItems_eq_card_uniqTarget f₀, hf₀.2.2.1]
  have hemptyT : (emptyTargetFinset f₀).card = C + A / 2 := by
    have hsum : (collTargetFinset f₀).card + (uniqTargetFinset f₀).card +
        (emptyTargetFinset f₀).card = Fintype.card (Fin m) := by
      rw [← Finset.card_union_of_disjoint hdCU,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdCE, hdUE⟩),
        hTargetCover, Finset.card_univ]
    rw [Fintype.card_fin] at hsum; rcases hA with ⟨k, rfl⟩; omega
  rw [← hTargetCover, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdCE, hdUE⟩),
    Finset.sum_union hdCU]
  have hS1 : ∑ j ∈ collTargetFinset f₀, numPartialFDerangements (eraseTarget f₀ j) =
      (A / 2) * twoMaxDerangements (A - 2) B' (C + 2) := by
    have h1 : ∀ j ∈ collTargetFinset f₀,
        numPartialFDerangements (eraseTarget f₀ j) = twoMaxDerangements (A - 2) B' (C + 2) :=
      fun j hj ↦ numPartialFDerangements_eq_twoMaxDerangements
        (hasTwoMaxParams_eraseTarget_coll hf₀ (Finset.mem_filter.mp hj).2)
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hcollT]
  have hS2 : ∑ j ∈ uniqTargetFinset f₀, numPartialFDerangements (eraseTarget f₀ j) =
      B' * twoMaxDerangements A (B' - 1) (C + 1) := by
    have h2 : ∀ j ∈ uniqTargetFinset f₀,
        numPartialFDerangements (eraseTarget f₀ j) = twoMaxDerangements A (B' - 1) (C + 1) :=
      fun j hj ↦ numPartialFDerangements_eq_twoMaxDerangements
        (hasTwoMaxParams_eraseTarget_uniq hf₀ (Finset.mem_filter.mp hj).2)
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, huniqT]
  have hS3 : ∑ j ∈ emptyTargetFinset f₀, numPartialFDerangements (eraseTarget f₀ j) =
      (C + A / 2) * twoMaxDerangements A B' C := by
    have h3 : ∀ j ∈ emptyTargetFinset f₀,
        numPartialFDerangements (eraseTarget f₀ j) = twoMaxDerangements A B' C :=
      fun j hj ↦ numPartialFDerangements_eq_twoMaxDerangements
        (hasTwoMaxParams_eraseTarget_empty hf₀ (Finset.mem_filter.mp hj).2)
    rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, hemptyT]
  rw [hS1, hS2, hS3]; ring

/-- **Recursion Formula 1** (`main.tex:124-128`): for even `A` and `B ≥ 1`,
`D[A, B, C] = (C + A / 2) * D[A, B - 1, C] + (B - 1) * D[A, B - 2, C + 1]`
`+ (A / 2) * D[A - 2, B - 1, C + 2]`. -/
theorem twoMaxDerangements_rec1 {A B : ℕ} (hA : Even A) (hB : 1 ≤ B) (C : ℕ) :
    twoMaxDerangements A B C =
      (C + A / 2) * twoMaxDerangements A (B - 1) C +
        (B - 1) * twoMaxDerangements A (B - 2) (C + 1) +
        (A / 2) * twoMaxDerangements (A - 2) (B - 1) (C + 2) := by
  have h := twoMaxDerangements_rec1_succ hA (B - 1) C
  rw [Nat.sub_add_cancel hB, show B - 1 - 1 = B - 2 by omega] at h
  exact h

end RecursionFormulas

end Papers.arxiv_2201_02332
