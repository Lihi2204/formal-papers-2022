module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Ikenmeyer, Igor Pak, and Greta Panova, "Positivity of the Symmetric Group Characters
Is as Hard as the Polynomial Time Hierarchy", arXiv:2207.05423 (IMRN 2023,
https://doi.org/10.1093/imrn/rnad273), https://arxiv.org/abs/2207.05423. Original paper copyright
(c) 2022-2023 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import TauCeti.GroupTheory.Perm.Partition
public import TauCeti.RepresentationTheory.Symmetric.YoungSubgroup
import TauCeti.RepresentationTheory.Symmetric.FrobeniusCharacteristic

/-!
# Ordered Set Partitions and Young Subgroup Characters

This module formalizes ordered set partitions `OrderedSetPartition`, their counts
`orderedSetPartitionCount`, bridges between positive integer lists and `Nat.Partition`
(`partitionOfPosList`, `partitionPartsList`), and the combinatorial interpretation of Young
subgroup permutation characters as ordered set partition counts.

## Main declarations

* `OrderedSetPartition`: ordered set partitions of items with sizes `a` into bins with sizes `b`,
  with equivalence `OrderedSetPartition.equivAssignment`.
* `orderedSetPartitionCount`: cardinality of `OrderedSetPartition a b`, with invariance under
  permutations, removal of zero bins, scaling by a positive factor, and recursive peeling of the
  first item.
* `partitionOfPosList` and `partitionPartsList`: bridges between positive integer lists and
  `Nat.Partition`.
* `card_fixedPoints_youngSubgroup_eq_orderedSetPartitionCount`: permutation characters of Young
  subgroups count ordered set partitions of cycle lengths into row sizes.

## Source correspondence

Formalizes Section 3.3 (`\eqref{eq:setpartitionconditions}`) and Lemma `\label{l:phi_part}` of
`arXiv:2207.05423` (`main.tex`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_05423

open Equiv Finset


/-- An ordered set partition of items with sizes `a : List ℕ` into bins with sizes `b : List ℤ`:
a tuple of pairwise disjoint subsets of `Fin a.length` whose union is all of `Fin a.length` and
whose item-size sums match the entries of `b`. -/
@[ext]
structure OrderedSetPartition (a : List ℕ) (b : List ℤ) where
  /-- The subset of item indices assigned to each bin. -/
  parts : Fin b.length → Finset (Fin a.length)
  /-- Distinct bins receive disjoint sets of items. -/
  pairwiseDisjoint : Pairwise fun i₁ i₂ ↦ Disjoint (parts i₁) (parts i₂)
  /-- Every item is placed in some bin. -/
  iUnion_eq : Finset.univ.biUnion parts = Finset.univ
  /-- The sum of item sizes in each bin equals the prescribed bin size. -/
  sum_eq : ∀ i : Fin b.length, (∑ j ∈ parts i, (a[j] : ℤ)) = b[i]

/-- Decidable equality on `OrderedSetPartition a b`, inherited from the `parts` function. -/
instance instDecidableEqOrderedSetPartition (a : List ℕ) (b : List ℤ) :
    DecidableEq (OrderedSetPartition a b) := fun P Q ↦
  decidable_of_iff (P.parts = Q.parts) ⟨fun h ↦ OrderedSetPartition.ext h, congrArg _⟩

namespace OrderedSetPartition

theorem exists_mem_parts {a : List ℕ} {b : List ℤ} (P : OrderedSetPartition a b)
    (j : Fin a.length) : ∃ i : Fin b.length, j ∈ P.parts i := by
  have hj : j ∈ Finset.univ.biUnion P.parts := P.iUnion_eq.symm ▸ Finset.mem_univ j
  simpa [Finset.mem_biUnion] using hj

/-- The unique bin index containing item `j` in `P : OrderedSetPartition a b`. -/
def findBin {a : List ℕ} {b : List ℤ} (P : OrderedSetPartition a b)
    (j : Fin a.length) : Fin b.length :=
  Fin.find (fun i : Fin b.length ↦ j ∈ P.parts i) (P.exists_mem_parts j)

private theorem mem_parts_findBin {a : List ℕ} {b : List ℤ} (P : OrderedSetPartition a b)
    (j : Fin a.length) : j ∈ P.parts (P.findBin j) :=
  Fin.find_spec (P.exists_mem_parts j)

private theorem findBin_eq_iff {a : List ℕ} {b : List ℤ} (P : OrderedSetPartition a b)
    (j : Fin a.length) (i : Fin b.length) : P.findBin j = i ↔ j ∈ P.parts i := by
  refine ⟨fun h ↦ h ▸ P.mem_parts_findBin j, fun hij ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (P.pairwiseDisjoint hne) (P.mem_parts_findBin j) hij

/-- Construct an `OrderedSetPartition` from a bin-assignment function whose fibers sum to `b`. -/
def ofAssignment {a : List ℕ} {b : List ℤ}
    (f : {f : Fin a.length → Fin b.length //
      ∀ i : Fin b.length, (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (a[j] : ℤ)) = b[i]}) :
    OrderedSetPartition a b where
  parts i := Finset.univ.filter (fun j ↦ f.1 j = i)
  pairwiseDisjoint i₁ i₂ hne := Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
    hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
  iUnion_eq := by
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, iff_true]
    exact ⟨f.1 j, rfl⟩
  sum_eq := f.2

/-- Equivalence between ordered set partitions of `(a, b)` and bin-assignment functions
`f : Fin a.length → Fin b.length` whose fibers sum to the prescribed bin sizes `b`. -/
def equivAssignment (a : List ℕ) (b : List ℤ) :
    OrderedSetPartition a b ≃
      {f : Fin a.length → Fin b.length //
        ∀ i : Fin b.length,
          (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (a[j] : ℤ)) = b[i]} where
  toFun P :=
    ⟨P.findBin, fun i ↦ by
      have hfilt : Finset.univ.filter (fun j ↦ P.findBin j = i) = P.parts i := by
        ext j; simp [findBin_eq_iff]
      rw [hfilt]; exact P.sum_eq i⟩
  invFun := ofAssignment
  left_inv P := by ext i j; simp [ofAssignment, findBin_eq_iff]
  right_inv f := by
    ext j
    have hinv := (findBin_eq_iff (ofAssignment f) j (f.1 j)).mpr
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩)
    exact congrArg Fin.val hinv

@[simp]
theorem equivAssignment_apply_eq_iff {a : List ℕ} {b : List ℤ}
    (P : OrderedSetPartition a b) (j : Fin a.length) (i : Fin b.length) :
    (equivAssignment a b P).1 j = i ↔ j ∈ P.parts i :=
  findBin_eq_iff P j i

@[simp]
theorem equivAssignment_symm_apply_parts {a : List ℕ} {b : List ℤ}
    (f : {f : Fin a.length → Fin b.length //
      ∀ i : Fin b.length,
        (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (a[j] : ℤ)) = b[i]})
    (i : Fin b.length) :
    ((equivAssignment a b).symm f).parts i = Finset.univ.filter (fun j ↦ f.1 j = i) := by
  rfl

end OrderedSetPartition

/-- Finite type instance on `OrderedSetPartition a b`, transported along `equivAssignment`. -/
instance instFintypeOrderedSetPartition (a : List ℕ) (b : List ℤ) :
    Fintype (OrderedSetPartition a b) :=
  Fintype.ofEquiv _ (OrderedSetPartition.equivAssignment a b).symm

/-- The number of ordered set partitions of items with sizes `a` into bins with sizes `b`. -/
def orderedSetPartitionCount (a : List ℕ) (b : List ℤ) : ℕ :=
  Fintype.card (OrderedSetPartition a b)

theorem orderedSetPartitionCount_def (a : List ℕ) (b : List ℤ) :
    orderedSetPartitionCount a b = Fintype.card (OrderedSetPartition a b) := by
  rfl

/-- `orderedSetPartitionCount a b` equals the number of valid bin-assignment functions
`Fin a.length → Fin b.length`. -/
theorem orderedSetPartitionCount_eq_card_assignments (a : List ℕ) (b : List ℤ) :
    orderedSetPartitionCount a b =
      Fintype.card {f : Fin a.length → Fin b.length //
        ∀ i : Fin b.length,
          (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (a[j] : ℤ)) = b[i]} :=
  Fintype.card_congr (OrderedSetPartition.equivAssignment a b)

/-- Decidable computation of `orderedSetPartitionCount a b`: since `instFintypeOrderedSetPartition`
is computable via `equivAssignment`, this holds by `rfl`, while staying opaque to callers. -/
theorem orderedSetPartitionCount_eq_card_filter (a : List ℕ) (b : List ℤ) :
    orderedSetPartitionCount a b =
      (Finset.univ.filter fun f : Fin a.length → Fin b.length ↦
        ∀ i : Fin b.length,
          (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (a[j] : ℤ)) = b[i]).card := by
  rw [orderedSetPartitionCount_eq_card_assignments, Fintype.card_subtype]

/-- If any bin size in `b` is negative, there are no ordered set partitions of `(a, b)`. -/
theorem orderedSetPartitionCount_eq_zero_of_neg {a : List ℕ} {b : List ℤ}
    (h : ∃ x ∈ b, x < 0) : orderedSetPartitionCount a b = 0 := by
  rw [orderedSetPartitionCount_def, Fintype.card_eq_zero_iff]
  refine ⟨fun P ↦ ?_⟩
  obtain ⟨x, hx, hxneg⟩ := h
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hsum : (∑ j ∈ P.parts ⟨k, hk⟩, (a[j] : ℤ)) = b[k] := P.sum_eq ⟨k, hk⟩
  have hnonneg : 0 ≤ ∑ j ∈ P.parts ⟨k, hk⟩, (a[j] : ℤ) :=
    Finset.sum_nonneg fun j _ ↦ Int.natCast_nonneg _
  omega

/-- If the sum of item sizes `a` differs from the sum of bin sizes `b`, there are no ordered set
partitions of `(a, b)`. -/
theorem orderedSetPartitionCount_eq_zero_of_sum_ne {a : List ℕ} {b : List ℤ}
    (h : (a.sum : ℤ) ≠ b.sum) : orderedSetPartitionCount a b = 0 := by
  rw [orderedSetPartitionCount_eq_card_assignments, Fintype.card_eq_zero_iff]
  refine ⟨fun f ↦ h ?_⟩
  have hsum_b : b.sum = ∑ i : Fin b.length, b[i] := (Fin.sum_univ_getElem b).symm
  have hsum_a : (a.sum : ℤ) = ∑ j : Fin a.length, (a[j] : ℤ) := by
    rw [← Fin.sum_univ_getElem a, Nat.cast_sum]; rfl
  rw [hsum_b, hsum_a]
  calc ∑ j : Fin a.length, (a[j] : ℤ)
      = ∑ i : Fin b.length, ∑ j ∈ Finset.univ.filter (fun j ↦ f.1 j = i), (a[j] : ℤ) :=
        (Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _).symm
    _ = ∑ i : Fin b.length, b[i] := Finset.sum_congr rfl fun i _ ↦ f.2 i

private theorem exists_fin_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[e i] = l₁[i] := by
  classical
  have hc : ∀ (l : List α) (x : α),
      Fintype.card {i : Fin l.length // l[i] = x} = l.count x := fun l x ↦ by
    rw [Fintype.card_subtype]
    induction l with
    | nil => simp
    | cons y ys ih =>
      change (Finset.univ.filter (fun i : Fin (ys.length + 1) ↦ (y :: ys)[i] = x)).card = _
      rw [Fin.card_filter_univ_succ, List.count_cons, ← ih]
      simp only [beq_iff_eq]
      by_cases h : y = x
      · simp [h, add_comm]
      · simp [h]
  have hcard : ∀ x : α,
      Fintype.card {i : Fin l₁.length // l₁[i] = x} =
        Fintype.card {i : Fin l₂.length // l₂[i] = x} := fun x ↦ by
    rw [hc l₁ x, hc l₂ x, h.count_eq x]
  exact ⟨Equiv.ofFiberEquiv fun x ↦ Fintype.equivOfCardEq (hcard x),
    fun i ↦ Equiv.ofFiberEquiv_map (fun x ↦ Fintype.equivOfCardEq (hcard x)) i⟩

/-- `orderedSetPartitionCount a b` is invariant under permutations of the item list `a`. -/
theorem orderedSetPartitionCount_perm_left {a₁ a₂ : List ℕ} {b : List ℤ} (h : a₁.Perm a₂) :
    orderedSetPartitionCount a₁ b = orderedSetPartitionCount a₂ b := by
  obtain ⟨e, he⟩ := exists_fin_equiv_of_perm h
  rw [orderedSetPartitionCount_eq_card_assignments, orderedSetPartitionCount_eq_card_assignments]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨f.1 ∘ e.symm, fun i ↦ ?_⟩
      invFun := fun g ↦ ⟨g.1 ∘ e, fun i ↦ ?_⟩
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  · rw [← f.2 i, Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv e.symm _ _ fun j ↦ by simp [← he (e.symm j)]
  · rw [← g.2 i, Finset.sum_filter, Finset.sum_filter]
    exact Fintype.sum_equiv e _ _ fun j ↦ by simp [he j]

/-- `orderedSetPartitionCount a b` is invariant under permutations of the bin list `b`. -/
theorem orderedSetPartitionCount_perm_right {a : List ℕ} {b₁ b₂ : List ℤ} (h : b₁.Perm b₂) :
    orderedSetPartitionCount a b₁ = orderedSetPartitionCount a b₂ := by
  obtain ⟨e, he⟩ := exists_fin_equiv_of_perm h
  rw [orderedSetPartitionCount_eq_card_assignments, orderedSetPartitionCount_eq_card_assignments]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨e ∘ f.1, fun i ↦ ?_⟩
      invFun := fun g ↦ ⟨e.symm ∘ g.1, fun i ↦ ?_⟩
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  · have hfilt : Finset.univ.filter (fun j ↦ (e ∘ f.1) j = i) =
        Finset.univ.filter (fun j ↦ f.1 j = e.symm i) := by ext j; simp [Equiv.eq_symm_apply]
    rw [hfilt, f.2 (e.symm i), ← he (e.symm i)]; simp
  · have hfilt : Finset.univ.filter (fun j ↦ (e.symm ∘ g.1) j = i) =
        Finset.univ.filter (fun j ↦ g.1 j = e i) := by ext j; simp [Equiv.symm_apply_eq]
    rw [hfilt, g.2 (e i), he i]

/-- Prepending a zero bin does not change `orderedSetPartitionCount` when all items are positive. -/
theorem orderedSetPartitionCount_cons_zero_right {a : List ℕ} {b : List ℤ}
    (ha : ∀ x ∈ a, 0 < x) :
    orderedSetPartitionCount a (0 :: b) = orderedSetPartitionCount a b := by
  rw [orderedSetPartitionCount_eq_card_assignments, orderedSetPartitionCount_eq_card_assignments]
  have hne0 : ∀ (f : {f : Fin a.length → Fin (0 :: b).length //
      ∀ i : Fin (0 :: b).length,
        (∑ j ∈ Finset.univ.filter (fun j ↦ f j = i), (a[j] : ℤ)) = (0 :: b)[i]})
      (j : Fin a.length), f.1 j ≠ 0 := by
    intro f j hj
    have h0 : (∑ k ∈ Finset.univ.filter (fun k ↦ f.1 k = 0), (a[k] : ℤ)) = 0 := f.2 0
    have hpos : (0 : ℤ) < ∑ k ∈ Finset.univ.filter (fun k ↦ f.1 k = 0), (a[k] : ℤ) :=
      Finset.sum_pos (fun k _ ↦ Int.natCast_pos.mpr (ha _ (List.getElem_mem k.isLt)))
        ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    omega
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨fun j ↦ (f.1 j).pred (hne0 f j), fun i ↦ ?_⟩
      invFun := fun g ↦ ⟨fun j ↦ (g.1 j).succ, fun i ↦ ?_⟩
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  · have hfilt : Finset.univ.filter (fun j ↦ (f.1 j).pred (hne0 f j) = i) =
        Finset.univ.filter (fun j ↦ f.1 j = i.succ) := by ext j; simp [Fin.pred_eq_iff_eq_succ]
    rw [hfilt]; exact f.2 i.succ
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · have hfilt : Finset.univ.filter (fun j ↦ (g.1 j).succ = 0) = ∅ := by ext j; simp
      rw [hfilt, Finset.sum_empty]; rfl
    · have hfilt : Finset.univ.filter (fun j ↦ (g.1 j).succ = k.succ) =
          Finset.univ.filter (fun j ↦ g.1 j = k) := by ext j; simp
      rw [hfilt]; exact g.2 k

/-- Removing zero bins preserves `orderedSetPartitionCount` when items are positive and bins are
nonnegative. -/
theorem orderedSetPartitionCount_filter_pos_right {a : List ℕ} {b : List ℤ}
    (ha : ∀ x ∈ a, 0 < x) (hb : ∀ y ∈ b, 0 ≤ y) :
    orderedSetPartitionCount a (b.filter (fun y ↦ decide (0 < y))) =
      orderedSetPartitionCount a b := by
  have hsplit : ∀ l : List ℤ,
      l.Perm (l.filter (fun y ↦ decide (0 < y)) ++ l.filter (fun y ↦ !decide (0 < y))) := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      by_cases hy : 0 < y
      · simp only [List.filter_cons, hy, decide_true, Bool.not_true, Bool.false_eq_true,
          ↓reduceIte, List.cons_append]
        exact ih.cons y
      · simp only [List.filter_cons, hy, decide_false, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false]
        exact (ih.cons y).trans List.perm_middle.symm
  have hzeros : b.filter (fun y ↦ !decide (0 < y)) =
      List.replicate (b.filter (fun y ↦ !decide (0 < y))).length 0 := by
    refine List.eq_replicate_iff.mpr ⟨rfl, fun y hy ↦ ?_⟩
    rw [List.mem_filter] at hy
    have hle : 0 ≤ y := hb y hy.1
    have hnot : ¬(0 < y) := by simpa using hy.2
    omega
  rw [orderedSetPartitionCount_perm_right (hsplit b), hzeros]
  generalize (b.filter (fun y ↦ !decide (0 < y))).length = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ]
    have hperm : (b.filter (fun y ↦ decide (0 < y)) ++ 0 :: List.replicate k 0).Perm
        (0 :: (b.filter (fun y ↦ decide (0 < y)) ++ List.replicate k 0)) := List.perm_middle
    rw [orderedSetPartitionCount_perm_right hperm,
      orderedSetPartitionCount_cons_zero_right ha, ih]

/-- Scaling all item and bin sizes by a positive integer `p` preserves
`orderedSetPartitionCount`. -/
theorem orderedSetPartitionCount_map_mul {a : List ℕ} {b : List ℤ} {p : ℕ} (hp : 0 < p) :
    orderedSetPartitionCount (a.map (p * ·)) (b.map (fun y ↦ (p : ℤ) * y)) =
      orderedSetPartitionCount a b := by
  rw [orderedSetPartitionCount_eq_card_assignments, orderedSetPartitionCount_eq_card_assignments]
  let ea : Fin (a.map (p * ·)).length ≃ Fin a.length := finCongr (List.length_map _)
  let eb : Fin (b.map (fun y ↦ (p : ℤ) * y)).length ≃ Fin b.length := finCongr (List.length_map _)
  have hpz : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨eb ∘ f.1 ∘ ea.symm, fun i ↦ ?_⟩
      invFun := fun g ↦ ⟨eb.symm ∘ g.1 ∘ ea, fun i ↦ ?_⟩
      left_inv := fun f ↦ by ext j; simp
      right_inv := fun g ↦ by ext j; simp }
  · have hf := f.2 (eb.symm i)
    have hsum : (∑ j ∈ Finset.univ.filter (fun j ↦ f.1 j = eb.symm i),
        ((a.map (p * ·))[j] : ℤ)) =
        (p : ℤ) * ∑ j ∈ Finset.univ.filter (fun j ↦ (eb ∘ f.1 ∘ ea.symm) j = i), (a[j] : ℤ) := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv ea _ _ fun j ↦ ?_
      have hiff : f.1 j = eb.symm i ↔ eb (f.1 j) = i := Equiv.eq_symm_apply eb
      simp [ea, hiff]
    have hbi : (b.map (fun y ↦ (p : ℤ) * y))[eb.symm i] = (p : ℤ) * b[i] := by simp [eb]
    rw [hsum, hbi] at hf
    exact mul_left_cancel₀ hpz hf
  · have hg := g.2 (eb i)
    have hsum : (∑ j ∈ Finset.univ.filter (fun j ↦ (eb.symm ∘ g.1 ∘ ea) j = i),
        ((a.map (p * ·))[j] : ℤ)) =
        (p : ℤ) * ∑ j ∈ Finset.univ.filter (fun j ↦ g.1 j = eb i), (a[j] : ℤ) := by
      rw [Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
      refine Fintype.sum_equiv ea _ _ fun j ↦ ?_
      have hiff : eb.symm (g.1 (ea j)) = i ↔ g.1 (ea j) = eb i := Equiv.symm_apply_eq eb
      refine ite_congr (propext hiff) (fun _ ↦ ?_) (fun _ ↦ rfl)
      simp [ea]
    have hbi : (b.map (fun y ↦ (p : ℤ) * y))[i] = (p : ℤ) * b[eb i] := by simp [eb]
    rw [hsum, hg, hbi]

/-- Peeling off the first item `a₀` splits `orderedSetPartitionCount (a₀ :: a) b` as the sum over
all choices of the bin `i` receiving `a₀`. -/
theorem orderedSetPartitionCount_cons_left (a₀ : ℕ) (a : List ℕ) (b : List ℤ) :
    orderedSetPartitionCount (a₀ :: a) b =
      ∑ i : Fin b.length, orderedSetPartitionCount a (b.set i.1 (b[i] - a₀)) := by
  rw [orderedSetPartitionCount_eq_card_assignments]
  simp_rw [orderedSetPartitionCount_eq_card_assignments]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun f ↦
        ⟨f.1 0, ⟨fun j ↦ (f.1 j.succ).cast (List.length_set ..).symm, fun k ↦ ?_⟩⟩
      invFun := fun ⟨i, g⟩ ↦
        ⟨Fin.cases i (fun j ↦ (g.1 j).cast (List.length_set ..)), fun k ↦ ?_⟩
      left_inv := fun f ↦ by ext j; refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp
      right_inv := fun ⟨i, g⟩ ↦ by
        refine Sigma.ext (by simp) (heq_of_eq ?_)
        ext j; simp only [Fin.cases_succ, Fin.val_cast] }
  · have hf := f.2 (k.cast (List.length_set ..))
    rw [Finset.sum_filter] at hf
    change (∑ j : Fin (a.length + 1),
        if f.1 j = k.cast (List.length_set ..) then ((a₀ :: a)[j] : ℤ) else 0) = _ at hf
    rw [Fin.sum_univ_succ] at hf
    rw [Finset.sum_filter]
    have htail : (∑ j : Fin a.length,
        if (f.1 j.succ).cast (List.length_set ..).symm = k then (a[j] : ℤ) else 0) =
        ∑ j : Fin a.length,
          if f.1 j.succ = k.cast (List.length_set ..) then ((a₀ :: a)[j.succ] : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Fin.ext_iff]
    rw [htail]
    by_cases hki : f.1 0 = k.cast (List.length_set ..)
    · have hk_eq : k.1 = (f.1 0).1 := by simpa [Fin.ext_iff] using hki.symm
      rw [ite_eq_left hki] at hf
      have ha0 : (a₀ :: a)[(0 : Fin (a.length + 1))] = a₀ := rfl
      rw [ha0] at hf
      have hset : (b.set (f.1 0).1 (b[f.1 0] - a₀))[k] = b[f.1 0] - a₀ := by simp [hk_eq]
      have hbk : b[k.cast (List.length_set ..)] = b[f.1 0] := by simp [hk_eq]
      rw [hset]; rw [hbk] at hf; omega
    · have hk_ne : (f.1 0).1 ≠ k.1 := by simpa [Fin.ext_iff] using hki
      rw [ite_eq_right hki, zero_add] at hf
      have hset : (b.set (f.1 0).1 (b[f.1 0] - a₀))[k] = b[k.cast (List.length_set ..)] := by
        simp [List.getElem_set_of_ne hk_ne]
      rw [hset]; exact hf
  · have hg := g.2 (k.cast (List.length_set ..).symm)
    rw [Finset.sum_filter]
    change (∑ j : Fin (a.length + 1),
        if Fin.cases i (fun j ↦ (g.1 j).cast (List.length_set ..)) j = k
          then ((a₀ :: a)[j] : ℤ) else 0) = _
    rw [Fin.sum_univ_succ]
    rw [Finset.sum_filter] at hg
    have htail : (∑ j : Fin a.length,
        if (Fin.cases i (fun j ↦ (g.1 j).cast (List.length_set ..)) j.succ) = k
          then ((a₀ :: a)[j.succ] : ℤ) else 0) =
        ∑ j : Fin a.length,
          if g.1 j = k.cast (List.length_set ..).symm then (a[j] : ℤ) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by simp [Fin.ext_iff]
    rw [htail, hg]
    have h0 : (if Fin.cases i (fun j ↦ (g.1 j).cast (List.length_set ..)) 0 = k
        then ((a₀ :: a)[(0 : Fin (a.length + 1))] : ℤ) else 0) =
        if i = k then (a₀ : ℤ) else 0 := by congr 1
    rw [h0]
    by_cases hik : i = k
    · subst hik
      rw [ite_eq_left rfl]
      have hset : (b.set i.1 (b[i] - a₀))[i.cast (List.length_set ..).symm] = b[i] - a₀ := by simp
      rw [hset]; omega
    · rw [ite_eq_right hik, zero_add]
      have hne : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
      have hset : (b.set i.1 (b[i] - a₀))[k.cast (List.length_set ..).symm] = b[k] := by
        simp [List.getElem_set_of_ne hne]
      rw [hset]

/-- For an empty item list, there is `1` ordered set partition if all bins are `0`, and `0`
otherwise. -/
@[simp, grind =]
theorem orderedSetPartitionCount_nil_left (b : List ℤ) :
    orderedSetPartitionCount [] b = if ∀ y ∈ b, y = 0 then 1 else 0 := by
  rw [orderedSetPartitionCount_eq_card_assignments]
  split_ifs with h
  · rw [Fintype.card_eq_one_iff]
    refine ⟨⟨Fin.elim0, fun i ↦ ?_⟩, fun f ↦ by ext j; exact Fin.elim0 j⟩
    have hb0 : b[i] = 0 := h _ (List.getElem_mem i.isLt)
    rw [hb0]
    exact Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun f ↦ h fun y hy ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    exact (f.2 ⟨k, hk⟩).symm.trans (Finset.sum_eq_zero fun j _ ↦ Fin.elim0 j)

/-! ### Positive lists and `Nat.Partition` -/

/-- Build a `Nat.Partition` of `a.sum` from a list `a` of positive natural numbers. -/
def partitionOfPosList (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) : a.sum.Partition where
  parts := Multiset.ofList a
  parts_pos := fun hx ↦ ha _ (Multiset.mem_coe.mp hx)
  parts_sum := by simp

@[simp, grind =]
theorem partitionOfPosList_parts (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) :
    (partitionOfPosList a ha).parts = Multiset.ofList a := by rfl

/-- The parts of a partition `lam` listed in weakly decreasing order. -/
def partitionPartsList {n : ℕ} (lam : n.Partition) : List ℕ :=
  lam.parts.sort (· ≥ ·)

theorem partitionPartsList_def {n : ℕ} (lam : n.Partition) :
    partitionPartsList lam = lam.parts.sort (· ≥ ·) := by rfl

@[simp, grind =]
theorem partitionPartsList_length {n : ℕ} (lam : n.Partition) :
    (partitionPartsList lam).length = lam.parts.card := by
  rw [partitionPartsList_def, Multiset.length_sort]

@[simp]
theorem ofList_partitionPartsList {n : ℕ} (lam : n.Partition) :
    Multiset.ofList (partitionPartsList lam) = lam.parts := by
  rw [partitionPartsList_def]; exact Multiset.sort_eq lam.parts (· ≥ ·)

@[simp, grind =]
theorem partitionPartsList_sum {n : ℕ} (lam : n.Partition) :
    (partitionPartsList lam).sum = n := by
  rw [← Multiset.sum_coe, ofList_partitionPartsList, lam.parts_sum]

/-- `partitionPartsList lam` is weakly decreasing. -/
theorem partitionPartsList_pairwise {n : ℕ} (lam : n.Partition) :
    (partitionPartsList lam).Pairwise (· ≥ ·) := by
  rw [partitionPartsList_def]; exact Multiset.pairwise_sort lam.parts (· ≥ ·)

/-- Every entry of `partitionPartsList lam` is positive. -/
theorem partitionPartsList_pos {n : ℕ} (lam : n.Partition) :
    ∀ x ∈ partitionPartsList lam, 0 < x := fun x hx ↦
  lam.parts_pos (by rwa [← ofList_partitionPartsList, Multiset.mem_coe])

/-- `partitionPartsList (partitionOfPosList a ha)` is a permutation of `a`. -/
theorem partitionPartsList_partitionOfPosList_perm (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) :
    (partitionPartsList (partitionOfPosList a ha)).Perm a :=
  Multiset.coe_eq_coe.mp (ofList_partitionPartsList (partitionOfPosList a ha))

/-- `b.mergeSort (· ≥ ·)` is weakly decreasing. -/
theorem mergeSort_ge_pairwise (b : List ℕ) :
    (b.mergeSort (· ≥ ·)).Pairwise (· ≥ ·) := by
  have hp := List.pairwise_mergeSort (le := fun x y : ℕ ↦ decide (x ≥ y))
    (fun x y z hxy hyz ↦ decide_eq_true (le_trans (of_decide_eq_true hyz) (of_decide_eq_true hxy)))
    (fun x y ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total y x) b
  exact hp.imp fun h ↦ of_decide_eq_true h

/-- `partitionPartsList (partitionOfPosList a ha)` equals `a.mergeSort (· ≥ ·)`. -/
theorem partitionPartsList_partitionOfPosList_eq_mergeSort (a : List ℕ) (ha : ∀ x ∈ a, 0 < x) :
    partitionPartsList (partitionOfPosList a ha) = a.mergeSort (· ≥ ·) :=
  ((partitionPartsList_partitionOfPosList_perm a ha).trans (List.mergeSort_perm a _).symm
    ).eq_of_pairwise' (partitionPartsList_pairwise _) (mergeSort_ge_pairwise a)

/-- If `a` is already weakly decreasing, `partitionPartsList (partitionOfPosList a ha) = a`. -/
theorem partitionPartsList_partitionOfPosList_of_pairwise (a : List ℕ) (ha : ∀ x ∈ a, 0 < x)
    (hsort : a.Pairwise (· ≥ ·)) :
    partitionPartsList (partitionOfPosList a ha) = a :=
  (partitionPartsList_partitionOfPosList_perm a ha).eq_of_pairwise'
    (partitionPartsList_pairwise _) hsort

/-! ### Permutation characters and ordered set partitions -/

/-- Filtering positive entries from a list of natural numbers preserves its sum. -/
theorem sum_filter_pos_nat (b : List ℕ) :
    (b.filter (fun x ↦ decide (0 < x))).sum = b.sum := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : 0 < x
    · simp [hx, ih]
    · have hx0 : x = 0 := by omega
      simp [hx0, ih]

/-- Filtering positive entries commutes with mapping `Int.ofNat`. -/
theorem filter_pos_map_ofNat (b : List ℕ) :
    (b.map Int.ofNat).filter (fun y ↦ decide (0 < y)) =
      (b.filter (fun x ↦ decide (0 < x))).map Int.ofNat := by
  induction b with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : 0 < x
    · simp [hx, ih]
    · have hx0 : x = 0 := by omega
      simp [hx0, ih]

/-- The number of `π`-invariant colourings of `Fin n` with prescribed colour counts `b` equals
`orderedSetPartitionCount α (b.map Int.ofNat)`, where `α` lists the cycle lengths of `π`. -/
theorem card_invariantColourings_eq_orderedSetPartitionCount {n : ℕ}
    (π : Equiv.Perm (Fin n)) {α : List ℕ} (hα : Multiset.ofList α = π.partition.parts)
    (b : List ℕ) :
    (Finset.univ.filter fun f : Fin n → Fin b.length ↦
      f ∘ π = f ∧ ∀ i : Fin b.length, (Finset.univ.filter fun x ↦ f x = i).card = b[i]).card =
      orderedSetPartitionCount α (b.map Int.ofNat) := by
  classical
  let Q := Quotient (Equiv.Perm.SameCycle.setoid π)
  let m : Fin n → Q := Quotient.mk _
  let _ : DecidableEq Q := Classical.decEq Q
  let _ : Fintype Q := Fintype.ofFinite Q
  have hparts : π.partition.parts =
      (Finset.univ : Finset Q).val.map (fun c ↦ (Finset.univ.filter fun x ↦ m x = c).card) := by
    rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_map_card_filter π m
      (fun x y ↦ (@Quotient.eq _ (Equiv.Perm.SameCycle.setoid π) x y).symm),
      Finset.image_univ_of_surjective Quotient.mk_surjective]
  let eQ : Fin (Fintype.card Q) ≃ Q := (Fintype.equivFin Q).symm
  let lQ : List ℕ := List.ofFn fun j : Fin (Fintype.card Q) ↦
    (Finset.univ.filter fun x ↦ m x = eQ j).card
  have hlQ : Multiset.ofList lQ = π.partition.parts := by
    rw [hparts]
    have h1 : Multiset.ofList lQ =
        (Finset.univ : Finset (Fin (Fintype.card Q))).val.map
          (fun j ↦ (Finset.univ.filter fun x ↦ m x = eQ j).card) := by simp [lQ, Fin.univ_val_map]
    have h2 : (Finset.univ : Finset Q).val =
        (Finset.univ : Finset (Fin (Fintype.card Q))).val.map eQ := by
      rw [Multiset.map_univ_val_equiv]
    rw [h1, h2, Multiset.map_map]; rfl
  obtain ⟨e₁, he₁⟩ := exists_fin_equiv_of_perm (Multiset.coe_eq_coe.mp (hα.trans hlQ.symm))
  let e : Fin α.length ≃ Q := e₁.trans ((finCongr (List.length_ofFn ..)).trans eQ)
  have he : ∀ j : Fin α.length, (Finset.univ.filter fun x ↦ m x = e j).card = α[j] := fun j ↦ by
    have hj := he₁ j
    change lQ[e₁ j] = α[j] at hj
    rw [← hj]
    have hlen : lQ.length = Fintype.card Q := List.length_ofFn ..
    have hcast : e j = eQ ⟨(e₁ j).1, hlen ▸ (e₁ j).isLt⟩ := rfl
    rw [hcast]; simp [lQ]
  rw [orderedSetPartitionCount_eq_card_assignments, ← Fintype.card_subtype]
  let eb : Fin (b.map Int.ofNat).length ≃ Fin b.length := finCongr (List.length_map _)
  refine Fintype.card_congr
    { toFun := fun f ↦
        ⟨fun j ↦ eb.symm ((TauCeti.invariantColouringEquiv π).symm ⟨f.1, f.2.1⟩ (e j)), fun i ↦ ?_⟩
      invFun := fun g ↦
        ⟨(TauCeti.invariantColouringEquiv π (fun c ↦ eb (g.1 (e.symm c)))).1,
          (TauCeti.invariantColouringEquiv π (fun c ↦ eb (g.1 (e.symm c)))).2, fun i ↦ ?_⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by
        ext j
        have hstep : (TauCeti.invariantColouringEquiv π).symm
            (TauCeti.invariantColouringEquiv π (fun c ↦ eb (g.1 (e.symm c)))) (e j) =
            eb (g.1 j) := by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        simp [hstep] }
  · have hfib : (Finset.univ.filter fun x : Fin n ↦ f.1 x = eb i).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin α.length ↦
          eb.symm ((TauCeti.invariantColouringEquiv π).symm ⟨f.1, f.2.1⟩ (e j)) = i), α[j] := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ e.symm (m x))
        (t := Finset.univ.filter fun j : Fin α.length ↦
          eb.symm ((TauCeti.invariantColouringEquiv π).symm ⟨f.1, f.2.1⟩ (e j)) = i)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← he j]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨fun ⟨_, hxj⟩ ↦ e.symm_apply_eq.mp hxj, fun hxm ↦ ⟨?_, e.symm_apply_eq.mpr hxm⟩⟩
        have hval := TauCeti.invariantColouringEquiv_symm_apply π ⟨f.1, f.2.1⟩ x
        change (TauCeti.invariantColouringEquiv π).symm ⟨f.1, f.2.1⟩ (m x) = f.1 x at hval
        rw [hxm] at hval; rw [← hval]; exact (Equiv.symm_apply_eq eb).mp hj'
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        have hval := TauCeti.invariantColouringEquiv_symm_apply π ⟨f.1, f.2.1⟩ x
        change (TauCeti.invariantColouringEquiv π).symm ⟨f.1, f.2.1⟩ (m x) = f.1 x at hval
        rw [Equiv.apply_symm_apply, hval, hx, Equiv.symm_apply_apply]
    have hbi : (b.map Int.ofNat)[i] = (b[eb i] : ℤ) := by simp [eb]
    rw [hbi, ← f.2.2 (eb i), hfib, Nat.cast_sum]
  · have hfib : (Finset.univ.filter fun x : Fin n ↦
        (TauCeti.invariantColouringEquiv π (fun c ↦ eb (g.1 (e.symm c)))).1 x = i).card =
        ∑ j ∈ Finset.univ.filter (fun j : Fin α.length ↦ g.1 j = eb.symm i), α[j] := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fun x ↦ e.symm (m x))
        (t := Finset.univ.filter fun j : Fin α.length ↦ g.1 j = eb.symm i)]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [← he j]; congr 1; ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj' := (Finset.mem_filter.mp hj).2
        refine ⟨fun ⟨_, hxj⟩ ↦ e.symm_apply_eq.mp hxj, fun hxm ↦ ⟨?_, e.symm_apply_eq.mpr hxm⟩⟩
        rw [TauCeti.invariantColouringEquiv_apply_coe]
        change eb (g.1 (e.symm (m x))) = i
        rw [hxm, Equiv.symm_apply_apply, hj', Equiv.apply_symm_apply]
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [TauCeti.invariantColouringEquiv_apply_coe] at hx
        exact (Equiv.eq_symm_apply eb).mpr hx
    have hg := g.2 (eb.symm i)
    have hbi : (b.map Int.ofNat)[eb.symm i] = (b[i] : ℤ) := by simp [eb]
    rw [hbi] at hg; rw [hfib]; exact_mod_cast hg

/-- **Lemma `l:phi_part`**: the permutation character of the Young subgroup of `ν` evaluated at `π`
equals `orderedSetPartitionCount α ((partitionPartsList ν).map Int.ofNat)`, where `α` lists the
cycle lengths of `π`. -/
theorem card_fixedPoints_youngSubgroup_eq_orderedSetPartitionCount {n : ℕ}
    (ν : n.Partition) (π : Equiv.Perm (Fin n)) {α : List ℕ}
    (hα : Multiset.ofList α = π.partition.parts) :
    Nat.card {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν // π • q = q} =
      orderedSetPartitionCount α ((partitionPartsList ν).map Int.ofNat) := by
  classical
  let m := (partitionPartsList ν).length
  have hν : ν.parts.card ≤ Fintype.card (Fin m) := by simp [m]
  have hcoeff := TauCeti.coeff_partWeight_psumPart_partition (σ := Fin m) ℕ π ν hν
  rw [TauCeti.coeff_psumPart_partition] at hcoeff
  have hcoeff_nat : (Finset.univ.filter fun f : Fin n → Fin m ↦
      f ∘ π = f ∧ ∀ i : Fin m, (Finset.univ.filter fun a ↦ f a = i).card =
        TauCeti.partWeight (Fin m) ν i).card =
      Nat.card {q : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup ν // π • q = q} := by
    simp only [Nat.cast_id] at hcoeff
    rw [← hcoeff]; congr 1; ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    refine iff_of_eq (congrArg (· = TauCeti.partWeight (Fin m) ν i) (congrArg Finset.card ?_))
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← hcoeff_nat,
    ← card_invariantColourings_eq_orderedSetPartitionCount π hα (partitionPartsList ν)]
  let e : Fin m ≃ Fin m := (Fintype.equivFin (Fin m)).trans (finCongr (Fintype.card_fin m))
  have hpw : ∀ x : Fin m, TauCeti.partWeight (Fin m) ν x = (partitionPartsList ν)[e x] := fun x ↦ by
    rw [TauCeti.partWeight_apply, YoungDiagram.rowLen_ofPartition, ← partitionPartsList_def]
    exact List.getD_eq_getElem (partitionPartsList ν) 0 (e x).isLt
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  refine Fintype.card_congr
    { toFun := fun f ↦ ⟨e ∘ f.1, ⟨funext fun x ↦ congrArg e (congrFun f.2.1 x), fun i ↦ ?_⟩⟩
      invFun := fun g ↦ ⟨e.symm ∘ g.1,
        ⟨funext fun a ↦ congrArg e.symm (congrFun g.2.1 a), fun x ↦ ?_⟩⟩
      left_inv := fun f ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }
  · have hfilt : Finset.univ.filter (fun x ↦ (e ∘ f.1) x = i) =
        Finset.univ.filter (fun x ↦ f.1 x = e.symm i) := by ext x; simp [Equiv.eq_symm_apply]
    rw [hfilt, f.2.2 (e.symm i), hpw (e.symm i)]; simp
  · have hfilt : Finset.univ.filter (fun a ↦ (e.symm ∘ g.1) a = x) =
        Finset.univ.filter (fun a ↦ g.1 a = e x) := by ext a; simp [Equiv.symm_apply_eq]
    rw [hfilt, g.2.2 (e x), hpw x]

/-- Weak-composition version of `card_fixedPoints_youngSubgroup_eq_orderedSetPartitionCount`:
for any nonnegative composition `b` of `n`, dropping its zero entries yields a partition whose
Young-subgroup permutation character at `π` equals
`orderedSetPartitionCount α (b.map Int.ofNat)`. -/
theorem card_fixedPoints_youngSubgroup_of_weakComp {n : ℕ} (π : Equiv.Perm (Fin n))
    {α : List ℕ} (hα : Multiset.ofList α = π.partition.parts)
    (b : List ℕ) (hb : b.sum = n) :
    let bPos := b.filter (fun x ↦ decide (0 < x))
    have hbPos_pos : ∀ x ∈ bPos, 0 < x := fun x hx ↦ by
      simpa [bPos] using (List.mem_filter.mp hx).2
    have hbPos_sum : bPos.sum = n := (sum_filter_pos_nat b).trans hb
    Nat.card {q : Equiv.Perm (Fin n) ⧸
        TauCeti.youngSubgroup (hbPos_sum ▸ partitionOfPosList bPos hbPos_pos) // π • q = q} =
      orderedSetPartitionCount α (b.map Int.ofNat) := by
  intro bPos hbPos_pos hbPos_sum
  rw [card_fixedPoints_youngSubgroup_eq_orderedSetPartitionCount _ π hα]
  have hparts_perm : (partitionPartsList (hbPos_sum ▸ partitionOfPosList bPos hbPos_pos)).Perm
      bPos := by
    have heq : (hbPos_sum ▸ partitionOfPosList bPos hbPos_pos).parts = Multiset.ofList bPos := by
      cases hbPos_sum; rfl
    exact Multiset.coe_eq_coe.mp ((ofList_partitionPartsList _).trans heq)
  have hα_pos : ∀ x ∈ α, 0 < x := fun x hx ↦
    π.partition.parts_pos (by rwa [← hα, Multiset.mem_coe])
  rw [orderedSetPartitionCount_perm_right (hparts_perm.map Int.ofNat), ← filter_pos_map_ofNat b]
  exact orderedSetPartitionCount_filter_pos_right hα_pos (fun y hy ↦ by
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hy; exact Int.natCast_nonneg x)

end Papers.arxiv_2207_05423
