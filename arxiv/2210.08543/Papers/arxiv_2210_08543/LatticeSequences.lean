module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
A. M. Vershik, "One-dimensional central measures on numberings of ordered sets",
arXiv:2210.08543 (v1), https://arxiv.org/abs/2210.08543. Original paper copyright (c) 2022
A. M. Vershik, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Multiset.Count
public import TauCeti.Probability.Process.PathLaw.Shift

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Lattice Sequences, Offset Generalization, and Weyl-Chamber Equivalences (`arXiv:2210.08543`)

Lean 4 formalization of the first part of Section 2 (together with the offset generalization
needed for Section 1.3 one-dimensional ideal tails and the Weyl-chamber remarks of Section 3.2)
of A. M. Vershik, *One-dimensional central measures on numberings of ordered sets*
(`arXiv:2210.08543v1`).

## Main declarations

- **Prefix counts**: `prefixCount`, `prefixCount_def`, `prefixCount_zero`, `prefixCount_succ`,
  `prefixCount_le`, `sum_prefixCount`, `prefixCount_mono`.
- **Offset and standard lattice sequences**: `IsOffsetLatticeSeq`, `isOffsetLatticeSeq_iff`,
  `offsetLatticeSequences`, `mem_offsetLatticeSequences`, `IsLatticeSeq`,
  `isLatticeSeq_eq_isOffsetLatticeSeq_zero`, `isLatticeSeq_iff`, `latticeSequences`,
  `latticeSequences_eq_offset_zero`, `mem_latticeSequences`, `isLatticeSeq_const_iff`,
  `IsOffsetLatticePrefix`, `isOffsetLatticePrefix_iff`, `IsLatticePrefix`,
  `isLatticePrefix_iff`.
- **Prefix cylinders, multisets, shifts, and prepending**: `prefixCyl`, `prefixMultiset`,
  `prefixMultiset_comp_perm`, `count_prefixMultiset`, `prefixMultiset_eq_iff_exists_perm`,
  `shiftTail`, `shiftTail_eq_shift_iterate`, `prependPrefix`, `prependPrefix_shiftTail_eq`,
  `measurableSet_prefixCyl`, `measurable_shiftTail`, `measurable_prependPrefix`,
  `measurableSet_offsetLatticeSequences`, `measurableSet_latticeSequences`,
  `isOffsetLatticePrefix_of_prependPrefix_mem`,
  `isLatticePrefix_of_prependPrefix_mem_latticeSequences`,
  `prependPrefix_mem_offsetLatticeSequences_iff`, `prependPrefix_mem_latticeSequences_iff`.
- **Section 3.2 Weyl-chamber equivalences**: `isLatticeSeq_fin2_iff_walk_nonneg`,
  `isLatticeSeq_fin_iff_weylChamber`.

## Source correspondence

`arXiv:2210.08543v1` (`main.tex`, compiled text before
`\end{document}`):

- Section 1.3 (`main.tex`, lines 126–128) & Section 2 (`main.tex`, lines 134–138): lattice
  sequences `R^P` and offset generalization `IsOffsetLatticeSeq` supporting finite-ideal tails.
- Section 3.2 (`main.tex`, lines 202–204): two-element random walk characterization on `Fin 2`
  and multidimensional Weyl-chamber monotonicity characterization on `Fin d`.

## Formalization notes

In `main.tex` (`arXiv:2210.08543v1`), Section 2 (line 137) writes
the lattice sequence condition as a strict inequality
`# {k : k < n, x_k = a} > # {k : k < n, x_k = b}` for `a > b` and all `n ∈ ℕ`. At `n = 0` both
counts are `0`, and at `n = 1` any 3-element chain `c < b < a` makes
`# {k < 1 : x_k = b} > # {k < 1 : x_k = c}` impossible when `x_0 = a`, so the strict condition
leaves `R^P` empty whenever `P` has a comparable pair (and even for `n ≥ 1` on any chain of
length at least `3`). We formalize the intended non-strict condition
`prefixCount x n b ≤ prefixCount x n a` for all `b < a` and `n : ℕ`.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_08543

open Filter MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability

/-! ### Prefix counts -/

section PrefixCounts

/-- Number of indices `k < n` where the sequence `x` takes value `a`. -/
def prefixCount {α : Type*} (x : ℕ → α) (n : ℕ) (a : α) : ℕ :=
  let _ := Classical.decEq α
  ((Finset.range n).filter fun k ↦ x k = a).card

/-- Definitional unfolding of `prefixCount` with respect to an explicit `DecidableEq` instance. -/
theorem prefixCount_def {α : Type*} [DecidableEq α] (x : ℕ → α) (n : ℕ) (a : α) :
    prefixCount x n a = ((Finset.range n).filter fun k ↦ x k = a).card := by
  simp only [prefixCount]
  congr!

/-- The prefix count over an empty prefix is zero. -/
@[simp, grind =]
theorem prefixCount_zero {α : Type*} (x : ℕ → α) (a : α) : prefixCount x 0 a = 0 := by
  simp [prefixCount]

/-- Extending a prefix by one coordinate increments `prefixCount` when the new value matches `a`. -/
@[simp, grind =]
theorem prefixCount_succ {α : Type*} (x : ℕ → α) (n : ℕ) (a : α) [Decidable (x n = a)] :
    prefixCount x (n + 1) a = prefixCount x n a + if x n = a then 1 else 0 := by
  classical
  by_cases h : x n = a
  · simp [prefixCount_def, Finset.range_add_one, Finset.filter_insert, h]
  · simp [prefixCount_def, Finset.range_add_one, Finset.filter_insert, h]

/-- The prefix count up to `n` is bounded above by `n`. -/
@[simp]
theorem prefixCount_le {α : Type*} (x : ℕ → α) (n : ℕ) (a : α) : prefixCount x n a ≤ n := by
  classical
  simpa [prefixCount] using
    (Finset.card_filter_le (Finset.range n) fun k ↦ x k = a).trans_eq (Finset.card_range n)

/-- For a finite state space `α`, the prefix counts of all elements up to `n` sum to `n`. -/
@[simp]
theorem sum_prefixCount {α : Type*} [Fintype α] (x : ℕ → α) (n : ℕ) :
    ∑ a : α, prefixCount x n a = n := by
  classical
  simp only [prefixCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Prefix counts are monotone in the prefix length. -/
theorem prefixCount_mono {α : Type*} (x : ℕ → α) {m n : ℕ} (hmn : m ≤ n) (a : α) :
    prefixCount x m a ≤ prefixCount x n a := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hmn))

end PrefixCounts

/-! ### Offset and standard lattice sequences -/

section LatticeSequences

/-- A sequence `x : ℕ → P` is a `k₀`-offset lattice sequence if for every `b < a` in `P` and
every `n : ℕ`, `prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a`. -/
def IsOffsetLatticeSeq {P : Type*} [PartialOrder P] (k₀ : P → ℕ) (x : ℕ → P) : Prop :=
  ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a

/-- Unfolding characterization of `IsOffsetLatticeSeq`. -/
@[simp, grind =]
theorem isOffsetLatticeSeq_iff {P : Type*} [PartialOrder P] (k₀ : P → ℕ) (x : ℕ → P) :
    IsOffsetLatticeSeq k₀ x ↔
      ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a :=
  Iff.rfl

/-- The set of all `k₀`-offset lattice sequences valued in a partially ordered set `P`. -/
def offsetLatticeSequences (P : Type*) [PartialOrder P] (k₀ : P → ℕ) : Set (ℕ → P) :=
  { x | IsOffsetLatticeSeq k₀ x }

/-- Definitional unfolding of `offsetLatticeSequences`. -/
theorem offsetLatticeSequences_def (P : Type*) [PartialOrder P] (k₀ : P → ℕ) :
    offsetLatticeSequences P k₀ = { x | IsOffsetLatticeSeq k₀ x } := by
  rfl

/-- Membership in `offsetLatticeSequences P k₀`. -/
@[simp, grind =]
theorem mem_offsetLatticeSequences {P : Type*} [PartialOrder P] {k₀ : P → ℕ} {x : ℕ → P} :
    x ∈ offsetLatticeSequences P k₀ ↔ IsOffsetLatticeSeq k₀ x :=
  Iff.rfl

/-- A sequence `x : ℕ → P` is a lattice sequence (repaired non-strict condition) if it is an
offset lattice sequence with zero offset, i.e., `prefixCount x n b ≤ prefixCount x n a` for
all `b < a` and `n : ℕ`. -/
def IsLatticeSeq {P : Type*} [PartialOrder P] (x : ℕ → P) : Prop :=
  IsOffsetLatticeSeq (fun _ ↦ 0) x

/-- Characterization of `IsLatticeSeq` as the zero-offset specialization of
`IsOffsetLatticeSeq`. -/
@[simp]
theorem isLatticeSeq_eq_isOffsetLatticeSeq_zero {P : Type*} [PartialOrder P] (x : ℕ → P) :
    IsLatticeSeq x = IsOffsetLatticeSeq (fun _ ↦ 0) x := by
  rfl

-- Annotated `@[grind =]` rather than `@[simp]`: `isLatticeSeq_eq_isOffsetLatticeSeq_zero`,
-- `isOffsetLatticeSeq_iff`, and `add_zero` already simp-normalize `IsLatticeSeq x`.
/-- Unfolding characterization of `IsLatticeSeq`. -/
@[grind =]
theorem isLatticeSeq_iff {P : Type*} [PartialOrder P] (x : ℕ → P) :
    IsLatticeSeq x ↔ ∀ ⦃a b : P⦄, b < a → ∀ n : ℕ, prefixCount x n b ≤ prefixCount x n a := by
  simp [IsLatticeSeq]

/-- The set `R^P` of all lattice sequences valued in a partially ordered set `P`. -/
def latticeSequences (P : Type*) [PartialOrder P] : Set (ℕ → P) :=
  offsetLatticeSequences P (fun _ ↦ 0)

/-- Definitional unfolding of `latticeSequences` as the zero-offset specialization of
`offsetLatticeSequences`. -/
@[simp]
theorem latticeSequences_eq_offset_zero (P : Type*) [PartialOrder P] :
    latticeSequences P = offsetLatticeSequences P (fun _ ↦ 0) := by
  rfl

-- Annotated `@[grind =]` rather than `@[simp]`: `latticeSequences_eq_offset_zero` and
-- `mem_offsetLatticeSequences` already simp-normalize membership in `latticeSequences P`.
/-- Membership in `latticeSequences P`. -/
@[grind =]
theorem mem_latticeSequences {P : Type*} [PartialOrder P] {x : ℕ → P} :
    x ∈ latticeSequences P ↔ IsLatticeSeq x := by
  rfl

/-- A constant sequence `fun _ ↦ a` is a lattice sequence iff `a` is maximal in `P`. -/
theorem isLatticeSeq_const_iff {P : Type*} [PartialOrder P] (a : P) :
    IsLatticeSeq (fun _ : ℕ ↦ a) ↔ IsMax a := by
  classical
  constructor
  · intro h c hac
    by_contra hca
    have hlt : a < c := lt_of_le_not_ge hac hca
    have h1 := (isLatticeSeq_iff _).mp h hlt 1
    simp [prefixCount_def, hlt.ne] at h1
  · intro hmax
    rw [isLatticeSeq_iff]
    intro c b hbc n
    have hab : a ≠ b := fun h ↦ not_le_of_gt (h ▸ hbc) (hmax (h ▸ hbc).le)
    simp [prefixCount_def, hab]

/-- A finite prefix `w : Fin n → P` is a `k₀`-offset lattice prefix if for every `b < a` and
every `k ≤ n`, the count of `b` plus `k₀ b` among indices `< k` does not exceed the count of `a`
plus `k₀ a`. -/
def IsOffsetLatticePrefix {P : Type*} [PartialOrder P] (k₀ : P → ℕ) {n : ℕ}
    (w : Fin n → P) : Prop :=
  let _ := Classical.decEq P
  ∀ ⦃a b : P⦄, b < a → ∀ k ≤ n,
    (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = b).card + k₀ b ≤
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = a).card + k₀ a

/-- Unfolding characterization of `IsOffsetLatticePrefix` with an explicit `DecidableEq`
instance. -/
theorem isOffsetLatticePrefix_iff {P : Type*} [PartialOrder P] [DecidableEq P]
    (k₀ : P → ℕ) {n : ℕ} (w : Fin n → P) :
    IsOffsetLatticePrefix k₀ w ↔ ∀ ⦃a b : P⦄, b < a → ∀ k ≤ n,
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = b).card + k₀ b ≤
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = a).card + k₀ a := by
  simp only [IsOffsetLatticePrefix]
  congr!

/-- A finite prefix `w : Fin n → P` is a lattice prefix if it is an offset lattice prefix with
zero offset. -/
def IsLatticePrefix {P : Type*} [PartialOrder P] {n : ℕ} (w : Fin n → P) : Prop :=
  IsOffsetLatticePrefix (fun _ ↦ 0) w

/-- Definitional characterization of `IsLatticePrefix` as the zero-offset specialization of
`IsOffsetLatticePrefix`. -/
theorem isLatticePrefix_eq_isOffsetLatticePrefix_zero {P : Type*} [PartialOrder P] {n : ℕ}
    (w : Fin n → P) :
    IsLatticePrefix w = IsOffsetLatticePrefix (fun _ ↦ 0) w := by
  rfl

/-- Unfolding characterization of `IsLatticePrefix` with an explicit `DecidableEq` instance. -/
theorem isLatticePrefix_iff {P : Type*} [PartialOrder P] [DecidableEq P] {n : ℕ}
    (w : Fin n → P) :
    IsLatticePrefix w ↔ ∀ ⦃a b : P⦄, b < a → ∀ k ≤ n,
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = b).card ≤
        (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = a).card := by
  simp only [IsLatticePrefix, isOffsetLatticePrefix_iff, add_zero]

end LatticeSequences

/-! ### Prefix cylinders, multisets, shifts, and prepending -/

section PrefixOps

/-- The cylinder set of sequences extending a finite prefix `w : Fin n → α`. -/
def prefixCyl {α : Type*} {n : ℕ} (w : Fin n → α) : Set (ℕ → α) :=
  { x | ∀ i : Fin n, x i = w i }

/-- Definitional unfolding of `prefixCyl`. -/
theorem prefixCyl_def {α : Type*} {n : ℕ} (w : Fin n → α) :
    prefixCyl w = { x | ∀ i : Fin n, x i = w i } := by
  rfl

/-- Membership characterization of `prefixCyl`. -/
@[simp, grind =]
theorem mem_prefixCyl {α : Type*} {n : ℕ} {w : Fin n → α} {x : ℕ → α} :
    x ∈ prefixCyl w ↔ ∀ i : Fin n, x i = w i := by
  rfl

/-- The multiset of values occurring in a finite prefix `w : Fin n → α`. -/
def prefixMultiset {α : Type*} {n : ℕ} (w : Fin n → α) : Multiset α :=
  Finset.univ.val.map w

/-- Definitional unfolding of `prefixMultiset`. -/
theorem prefixMultiset_def {α : Type*} {n : ℕ} (w : Fin n → α) :
    prefixMultiset w = Finset.univ.val.map w := by
  rfl

/-- Permuting the coordinates of a prefix preserves its multiset of values. -/
@[simp]
theorem prefixMultiset_comp_perm {α : Type*} {n : ℕ} (w : Fin n → α) (σ : Equiv.Perm (Fin n)) :
    prefixMultiset (w ∘ σ) = prefixMultiset w := by
  simp only [prefixMultiset_def, ← Multiset.map_map]
  congr 1
  exact congrArg Finset.val (Finset.map_univ_equiv σ)

/-- The multiplicity of `a` in `prefixMultiset w` equals the number of indices `i` with
`w i = a`. -/
theorem count_prefixMultiset {α : Type*} [DecidableEq α] {n : ℕ} (w : Fin n → α) (a : α) :
    Multiset.count a (prefixMultiset w) = (Finset.univ.filter fun i : Fin n ↦ w i = a).card := by
  rw [prefixMultiset_def, Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun _ _ ↦ eq_comm

/-- Two finite prefixes have the same multiset of values iff one is a permutation of the other. -/
theorem prefixMultiset_eq_iff_exists_perm {α : Type*} {n : ℕ} (w₁ w₂ : Fin n → α) :
    prefixMultiset w₁ = prefixMultiset w₂ ↔ ∃ σ : Equiv.Perm (Fin n), w₁ = w₂ ∘ σ := by
  classical
  constructor
  · intro h
    have hcard : ∀ a : α, Fintype.card { i : Fin n // w₁ i = a } =
        Fintype.card { j : Fin n // w₂ j = a } := by
      intro a
      have hc := congrArg (Multiset.count a) h
      rw [count_prefixMultiset, count_prefixMultiset] at hc
      simpa [Fintype.card_subtype] using hc
    have hex : ∀ a : α, Nonempty ({ i : Fin n // w₁ i = a } ≃ { j : Fin n // w₂ j = a }) :=
      fun a ↦ ⟨Fintype.equivOfCardEq (hcard a)⟩
    let φ : Fin n ≃ Fin n :=
      (Equiv.sigmaFiberEquiv w₁).symm.trans
        ((Equiv.sigmaCongrRight fun a ↦ Classical.choice (hex a)).trans
          (Equiv.sigmaFiberEquiv w₂))
    refine ⟨φ, funext fun i ↦ ?_⟩
    simp only [Function.comp_apply, φ, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      Equiv.sigmaFiberEquiv_apply]
    exact ((Classical.choice (hex (w₁ i)) ⟨i, rfl⟩).2).symm
  · rintro ⟨σ, rfl⟩
    exact prefixMultiset_comp_perm w₂ σ

/-- The tail of a sequence `x` starting from coordinate `n`. -/
def shiftTail {α : Type*} (n : ℕ) (x : ℕ → α) (m : ℕ) : α :=
  x (n + m)

/-- Evaluation of `shiftTail`. -/
@[simp, grind =]
theorem shiftTail_apply {α : Type*} (n : ℕ) (x : ℕ → α) (m : ℕ) :
    shiftTail n x m = x (n + m) := by
  rfl

/-- `shiftTail n` agrees with the `n`-fold iterate of `TauCeti.Probability.shift`. -/
theorem shiftTail_eq_shift_iterate {α : Type*} (n : ℕ) :
    (shiftTail n : (ℕ → α) → (ℕ → α)) = (TauCeti.Probability.shift α)^[n] := by
  funext x m
  rw [shiftTail_apply, shift_iterate_apply, Nat.add_comm]

/-- Concatenate a finite prefix `w : Fin n → α` with a tail sequence `t : ℕ → α`. -/
def prependPrefix {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) : ℕ → α :=
  fun k ↦ if hk : k < n then w ⟨k, hk⟩ else t (k - n)

/-- Definitional unfolding of `prependPrefix`. -/
theorem prependPrefix_def {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) (k : ℕ) :
    prependPrefix w t k = if hk : k < n then w ⟨k, hk⟩ else t (k - n) := by
  rfl

/-- Evaluation of `prependPrefix` on an index strictly below the prefix length. -/
@[simp]
theorem prependPrefix_of_lt {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) {k : ℕ}
    (hk : k < n) : prependPrefix w t k = w ⟨k, hk⟩ := by
  rw [prependPrefix_def]
  exact dite_eq_left hk

/-- Evaluation of `prependPrefix` at a `Fin n` index. -/
theorem prependPrefix_fin {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) (i : Fin n) :
    prependPrefix w t i = w i :=
  prependPrefix_of_lt w t i.isLt

/-- Evaluation of `prependPrefix` at a shifted index `n + m`. -/
@[simp]
theorem prependPrefix_add {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) (m : ℕ) :
    prependPrefix w t (n + m) = t m := by
  rw [prependPrefix_def, dite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Evaluation of `prependPrefix` at an index `k ≥ n`. -/
theorem prependPrefix_of_le {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) {k : ℕ}
    (hk : n ≤ k) : prependPrefix w t k = t (k - n) := by
  rw [prependPrefix_def]
  exact dite_eq_right (Nat.not_lt.mpr hk)

/-- Prepending `w` to any tail produces a sequence in the cylinder `prefixCyl w`. -/
theorem prependPrefix_mem_prefixCyl {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) :
    prependPrefix w t ∈ prefixCyl w :=
  fun i ↦ prependPrefix_fin w t i

/-- Taking the `n`-tail of `prependPrefix w t` recovers `t`. -/
@[simp]
theorem shiftTail_prependPrefix {α : Type*} {n : ℕ} (w : Fin n → α) (t : ℕ → α) :
    shiftTail n (prependPrefix w t) = t := by
  funext m
  simp

/-- A sequence in `prefixCyl w` is reconstructed by prepending `w` to its `n`-tail. -/
theorem prependPrefix_shiftTail_eq {α : Type*} {n : ℕ} {w : Fin n → α} {x : ℕ → α}
    (hx : x ∈ prefixCyl w) : prependPrefix w (shiftTail n x) = x := by
  funext k
  rcases lt_or_ge k n with hk | hk
  · rw [prependPrefix_of_lt w _ hk, ← mem_prefixCyl.mp hx ⟨k, hk⟩]
  · rw [prependPrefix_of_le w _ hk, shiftTail_apply, Nat.add_sub_of_le hk]

/-- Characterization of `prefixCyl w` via `prependPrefix` and `shiftTail`. -/
theorem mem_prefixCyl_iff_eq_prependPrefix {α : Type*} {n : ℕ} {w : Fin n → α} {x : ℕ → α} :
    x ∈ prefixCyl w ↔ x = prependPrefix w (shiftTail n x) :=
  ⟨fun hx ↦ (prependPrefix_shiftTail_eq hx).symm, fun hx ↦ hx ▸ prependPrefix_mem_prefixCyl w _⟩

end PrefixOps

/-! ### Measurability and prefix-replacement invariance -/

section MeasurabilityAndPrefix

/-- Prefix cylinder sets are measurable when singletons are measurable. -/
theorem measurableSet_prefixCyl {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {n : ℕ} (w : Fin n → α) : MeasurableSet (prefixCyl w) := by
  have h : prefixCyl w = ⋂ i : Fin n, (fun x : ℕ → α ↦ x i) ⁻¹' {w i} := by
    ext x
    simp [prefixCyl]
  rw [h]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply (i : ℕ)) (measurableSet_singleton (w i))

/-- Shifting the tail by `n` coordinates is measurable. -/
theorem measurable_shiftTail {α : Type*} [MeasurableSpace α] (n : ℕ) :
    Measurable (shiftTail n : (ℕ → α) → (ℕ → α)) :=
  Measurable.of_eval fun m ↦ measurable_pi_apply (n + m)

/-- Prepending a fixed finite prefix `w` is measurable as a function of the tail `t`. -/
theorem measurable_prependPrefix {α : Type*} [MeasurableSpace α] {n : ℕ} (w : Fin n → α) :
    Measurable (prependPrefix w) := by
  refine Measurable.of_eval fun k ↦ ?_
  by_cases hk : k < n
  · simp_rw [prependPrefix_of_lt w _ hk]
    exact measurable_const
  · simp_rw [prependPrefix_of_le w _ (Nat.le_of_not_lt hk)]
    exact measurable_pi_apply (k - n)

/-- On a countable state space with measurable singletons, `offsetLatticeSequences P k₀` is
measurable. -/
theorem measurableSet_offsetLatticeSequences {P : Type*} [PartialOrder P] [MeasurableSpace P]
    [Countable P] [MeasurableSingletonClass P] (k₀ : P → ℕ) :
    MeasurableSet (offsetLatticeSequences P k₀) := by
  have hcount : ∀ (n : ℕ) (a : P), Measurable fun x : ℕ → P ↦ prefixCount x n a := by
    intro n a
    classical
    have hfun : (fun x : ℕ → P ↦ prefixCount x n a) =
        fun x ↦ ∑ k ∈ Finset.range n, if x k = a then (1 : ℕ) else 0 := by
      funext x
      rw [prefixCount_def, Finset.card_filter]
    rw [hfun]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hpred : MeasurableSet { x : ℕ → P | x k = a } :=
      measurableSet_eq_fun (measurable_pi_apply k) measurable_const
    exact Measurable.ite hpred measurable_const measurable_const
  have hset : offsetLatticeSequences P k₀ =
      ⋂ (a : P) (b : P) (_ : b < a) (n : ℕ),
        { x : ℕ → P | prefixCount x n b + k₀ b ≤ prefixCount x n a + k₀ a } := by
    ext x
    simp
  rw [hset]
  refine MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun b ↦
    MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun n ↦ ?_
  exact measurableSet_le ((hcount n b).add measurable_const) ((hcount n a).add measurable_const)

/-- On a countable state space with measurable singletons, `latticeSequences P` is measurable. -/
theorem measurableSet_latticeSequences {P : Type*} [PartialOrder P] [MeasurableSpace P]
    [Countable P] [MeasurableSingletonClass P] : MeasurableSet (latticeSequences P) :=
  measurableSet_offsetLatticeSequences (fun _ ↦ 0)

private theorem prefixCount_prependPrefix_of_le {P : Type*} [DecidableEq P] {n : ℕ}
    (w : Fin n → P) (t : ℕ → P) {k : ℕ} (hk : k ≤ n) (a : P) :
    prefixCount (prependPrefix w t) k a =
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) < k ∧ w i = a).card := by
  rw [prefixCount_def]
  refine Finset.card_bij (fun m hm ↦ ⟨m,
      lt_of_lt_of_le (Finset.mem_range.mp (Finset.mem_filter.mp hm).1) hk⟩) ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_filter] at hm ⊢
    have hmk : m < k := Finset.mem_range.mp hm.1
    refine ⟨Finset.mem_univ _, hmk, ?_⟩
    simpa [prependPrefix_of_lt w t (lt_of_lt_of_le hmk hk)] using hm.2
  · intro m₁ _ m₂ _ h
    exact congrArg Fin.val h
  · intro i hi
    rw [Finset.mem_filter] at hi
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi.2.1, ?_⟩, Fin.eta _ _⟩
    simpa [prependPrefix_fin] using hi.2.2

private theorem prefixCount_prependPrefix_of_ge {P : Type*} [DecidableEq P] {n : ℕ}
    (w : Fin n → P) (t : ℕ → P) {k : ℕ} (hk : n ≤ k) (a : P) :
    prefixCount (prependPrefix w t) k a =
      Multiset.count a (prefixMultiset w) + prefixCount t (k - n) a := by
  have hstep : ∀ m : ℕ, prefixCount (prependPrefix w t) (n + m) a =
      prefixCount (prependPrefix w t) n a + prefixCount t m a := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, prefixCount_succ, ih, prefixCount_succ, prependPrefix_add,
        Nat.add_assoc]
  have h0 : prefixCount (prependPrefix w t) n a = Multiset.count a (prefixMultiset w) := by
    rw [prefixCount_prependPrefix_of_le w t le_rfl a, count_prefixMultiset]
    congr 1
    ext i
    simp
  conv_lhs => rw [← Nat.add_sub_of_le hk]
  rw [hstep (k - n), h0]

/-- If `prependPrefix w t` is a `k₀`-offset lattice sequence, then `w` is a `k₀`-offset lattice
prefix. -/
theorem isOffsetLatticePrefix_of_prependPrefix_mem {P : Type*} [PartialOrder P]
    {k₀ : P → ℕ} {n : ℕ} {w : Fin n → P} {t : ℕ → P}
    (h : prependPrefix w t ∈ offsetLatticeSequences P k₀) :
    IsOffsetLatticePrefix k₀ w := by
  classical
  rw [isOffsetLatticePrefix_iff]
  intro a b hba k hk
  rw [← prefixCount_prependPrefix_of_le w t hk b, ← prefixCount_prependPrefix_of_le w t hk a]
  exact h hba k

/-- If `prependPrefix w t` is a lattice sequence, then `w` is a lattice prefix. -/
theorem isLatticePrefix_of_prependPrefix_mem_latticeSequences {P : Type*} [PartialOrder P]
    {n : ℕ} {w : Fin n → P} {t : ℕ → P} (h : prependPrefix w t ∈ latticeSequences P) :
    IsLatticePrefix w :=
  isOffsetLatticePrefix_of_prependPrefix_mem (k₀ := fun _ ↦ 0) h

/-- Replacing a `k₀`-offset lattice prefix `w₁` by another `k₀`-offset lattice prefix `w₂` with
the same multiset of values preserves membership in `offsetLatticeSequences P k₀`. -/
theorem prependPrefix_mem_offsetLatticeSequences_iff {P : Type*} [PartialOrder P]
    {k₀ : P → ℕ} {n : ℕ} {w₁ w₂ : Fin n → P}
    (hw₁ : IsOffsetLatticePrefix k₀ w₁) (hw₂ : IsOffsetLatticePrefix k₀ w₂)
    (hm : prefixMultiset w₁ = prefixMultiset w₂) (t : ℕ → P) :
    prependPrefix w₁ t ∈ offsetLatticeSequences P k₀ ↔
      prependPrefix w₂ t ∈ offsetLatticeSequences P k₀ := by
  classical
  have haux : ∀ {u₁ u₂ : Fin n → P}, IsOffsetLatticePrefix k₀ u₁ → IsOffsetLatticePrefix k₀ u₂ →
      prefixMultiset u₁ = prefixMultiset u₂ →
      prependPrefix u₁ t ∈ offsetLatticeSequences P k₀ →
      prependPrefix u₂ t ∈ offsetLatticeSequences P k₀ := by
    intro u₁ u₂ _ hu₂ hum h1 a b hba k
    rcases le_or_gt k n with hk | hk
    · rw [prefixCount_prependPrefix_of_le u₂ t hk b, prefixCount_prependPrefix_of_le u₂ t hk a]
      exact (isOffsetLatticePrefix_iff k₀ u₂).mp hu₂ hba k hk
    · have hk' : n ≤ k := hk.le
      rw [prefixCount_prependPrefix_of_ge u₂ t hk' b, prefixCount_prependPrefix_of_ge u₂ t hk' a,
        ← hum, ← prefixCount_prependPrefix_of_ge u₁ t hk' b,
        ← prefixCount_prependPrefix_of_ge u₁ t hk' a]
      exact h1 hba k
  exact ⟨haux hw₁ hw₂ hm, haux hw₂ hw₁ hm.symm⟩

/-- Replacing a lattice prefix `w₁` by another lattice prefix `w₂` with the same multiset of
values preserves membership in `latticeSequences P`. -/
theorem prependPrefix_mem_latticeSequences_iff {P : Type*} [PartialOrder P] {n : ℕ}
    {w₁ w₂ : Fin n → P} (hw₁ : IsLatticePrefix w₁) (hw₂ : IsLatticePrefix w₂)
    (hm : prefixMultiset w₁ = prefixMultiset w₂) (t : ℕ → P) :
    prependPrefix w₁ t ∈ latticeSequences P ↔ prependPrefix w₂ t ∈ latticeSequences P :=
  prependPrefix_mem_offsetLatticeSequences_iff hw₁ hw₂ hm t

end MeasurabilityAndPrefix

/-! ### Section 3.2 Weyl-chamber characterizations -/

section WeylChamber

/-- On a two-element chain `Fin 2` (`0 < 1`), a sequence is a lattice sequence iff the `+1 / -1`
random walk increments stay nonnegative at every step. -/
theorem isLatticeSeq_fin2_iff_walk_nonneg (x : ℕ → Fin 2) :
    IsLatticeSeq x ↔
      ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range n, (if x k = 1 then (1 : ℤ) else -1) := by
  classical
  have hcast : ∀ n (a : Fin 2),
      (prefixCount x n a : ℤ) = ∑ k ∈ Finset.range n, if x k = a then (1 : ℤ) else 0 := by
    intro n a
    rw [prefixCount_def, Finset.card_filter]
    simp
  have hsum : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, (if x k = 1 then (1 : ℤ) else -1) =
        (prefixCount x n 1 : ℤ) - (prefixCount x n 0 : ℤ) := by
    intro n
    have hpt : ∀ k : ℕ, (if x k = 1 then (1 : ℤ) else -1) =
        (if x k = 1 then (1 : ℤ) else 0) - (if x k = 0 then (1 : ℤ) else 0) := by
      intro k
      by_cases h1 : x k = 1
      · simp [h1]
      · have hlt := (x k).isLt
        have h0 : x k = 0 := Fin.ext (by omega)
        simp [h0]
    simp_rw [hpt, Finset.sum_sub_distrib, ← hcast n 1, ← hcast n 0]
  simp_rw [isLatticeSeq_iff, hsum, sub_nonneg, Nat.cast_le]
  constructor
  · intro h n
    exact h (by decide : (0 : Fin 2) < 1) n
  · intro h a b hba n
    have ha := a.isLt
    have hb := b.isLt
    have hlt : (b : ℕ) < a := hba
    have hb0 : b = 0 := Fin.ext (by omega)
    have ha1 : a = 1 := Fin.ext (by omega)
    subst hb0 ha1
    exact h n

/-- On a finite chain `Fin d`, a sequence is a lattice sequence iff its prefix-count vector
lies in the Weyl chamber `prefixCount x n 0 ≤ prefixCount x n 1 ≤ ⋯ ≤ prefixCount x n (d - 1)`
at every time `n`. -/
theorem isLatticeSeq_fin_iff_weylChamber {d : ℕ} (x : ℕ → Fin d) :
    IsLatticeSeq x ↔ ∀ n : ℕ, Monotone (prefixCount x n) := by
  rw [isLatticeSeq_iff]
  constructor
  · intro h n b a hba
    rcases hba.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact h hlt n
  · intro h a b hba n
    exact h n hba.le

end WeylChamber

end Papers.arxiv_2210_08543
