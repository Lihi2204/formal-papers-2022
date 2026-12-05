module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Karpiński, Marek Piotrów, "Reusing
   Comparator Networks in Pseudo-Boolean Encodings", arXiv:2205.04129,
   https://arxiv.org/abs/2205.04129, DOI: https://doi.org/10.1109/ICTAI56018.2022.00117.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists

/-!
# Core Definitions for Reusing Comparator Networks in Pseudo-Boolean Encodings

This module defines the fundamental mathematical objects from Section 2 (`\ref{sec:prel}`) and
Section 3 (`\ref{sec:alg}`) of Karpiński and Piotrów (`arXiv:2205.04129`):

## Main definitions

* `Papers.arxiv_2205_04129.BoolSeq`: Boolean sequences of literals arranged according to a global
  linear ordering (Definition 1, , `main.tex:202-217`), with length, literal
  multiplicity `count`, subsequence relation `IsSubseq`, sequence difference `sub`,
  `MutuallyDisjointIn`, `seqSetLen`, and `IsOptimalCover`.
* `Papers.arxiv_2205_04129.BinSeq`, `IsSorted`, `IsTopKSorted`: binary sequences in `{0, 1}^n`,
  non-increasing sortedness, and top-`k` sortedness (Definition 2, ,
  `main.tex:219-226`).
* `Papers.arxiv_2205_04129.Comparator`, `ComparatorNetwork`, `IsMMerger`, `FourWayMergerFamily`:
  comparator networks with non-increasing `(max, min)` comparators and `m`-mergers of order `(n, k)`
  (Section 2.1 and Definition 3, , `main.tex:251-281`).

## Main results

* `BoolSeq.isSubseq_iff_count_le`: for globally ordered Boolean sequences, list subsequence
  coincides with pointwise literal multiplicity dominance.
* `seqSetLen_le_of_mutuallyDisjointIn`: any family mutually disjoint in `d` has total length at
  most `d.length`.
* `isTopKSorted_iff_paper` and `isTopKSorted_iff_take`: exact characterizations of top-`k` sorted
  binary sequences.
* `ComparatorNetwork.evalList_perm`: every comparator network outputs a permutation of its input.
-/

public section

namespace Papers.arxiv_2205_04129

/-! ### Definition 1: Boolean sequences of literals -/

/-- A Boolean sequence of literals over a globally linearly ordered literal type `X`, arranged in
non-decreasing order (Definition 1, , `main.tex:202-217`). -/
@[ext]
structure BoolSeq (X : Type*) [LinearOrder X] where
  /-- The underlying list of literals in global non-decreasing order. -/
  elems : List X
  /-- Literals in the sequence are arranged according to the global ordering on `X`. -/
  sorted : elems.Pairwise (· ≤ ·)

namespace BoolSeq

variable {X : Type*} [LinearOrder X]

/-- Decidable equality on `BoolSeq X` induced by the underlying list of literals. -/
instance : DecidableEq (BoolSeq X) := fun a b =>
  if h : a.elems = b.elems then
    isTrue (BoolSeq.ext h)
  else
    isFalse (fun hab => h (congrArg elems hab))

/-- The empty Boolean sequence. -/
def empty : BoolSeq X := ⟨[], List.Pairwise.nil⟩

/-- Construct a `BoolSeq X` from an arbitrary list by arranging its literals in the global order. -/
def ofList (l : List X) : BoolSeq X :=
  ⟨l.insertionSort (· ≤ ·), List.pairwise_insertionSort (· ≤ ·) l⟩

/-- The length `|x̄|` of a Boolean sequence `x̄`. -/
def length (s : BoolSeq X) : ℕ := s.elems.length

/-- The number of occurrences `|x̄|_l` of a literal `l` in a Boolean sequence `x̄`. -/
def count (s : BoolSeq X) (l : X) : ℕ := s.elems.count l

/-- `s` is a subsequence of `d` (matching Algorithm 2, `main.tex:593`). -/
def IsSubseq (s d : BoolSeq X) : Prop := s.elems.Sublist d.elems

/-- Removing one occurrence of each literal of `s` from `d`, written `d̄ - s̄` in Algorithm 2
(`main.tex:596`). Preserves the global literal ordering. -/
def sub (d s : BoolSeq X) : BoolSeq X :=
  ⟨d.elems.diff s.elems, d.sorted.sublist (List.diff_sublist d.elems s.elems)⟩

@[simp]
theorem elems_empty : (empty : BoolSeq X).elems = [] := by rfl

theorem length_eq (s : BoolSeq X) : s.length = s.elems.length := by rfl

theorem count_eq (s : BoolSeq X) (l : X) : s.count l = s.elems.count l := by rfl

@[simp]
theorem length_empty : (empty : BoolSeq X).length = 0 := by rfl

@[simp]
theorem count_empty (l : X) : (empty : BoolSeq X).count l = 0 := by rfl

@[simp]
theorem length_ofList (l : List X) : (ofList l).length = l.length := by
  exact (List.perm_insertionSort (· ≤ ·) l).length_eq

@[simp]
theorem count_ofList (l : List X) (x : X) : (ofList l).count x = l.count x := by
  exact (List.perm_insertionSort (· ≤ ·) l).count_eq x

theorem mem_elems_ofList_iff (l : List X) (x : X) : x ∈ (ofList l).elems ↔ x ∈ l := by
  exact (List.perm_insertionSort (· ≤ ·) l).mem_iff

theorem length_eq_zero_iff (s : BoolSeq X) : s.length = 0 ↔ s = empty := by
  constructor
  · intro h
    exact BoolSeq.ext (List.eq_nil_of_length_eq_zero h)
  · rintro rfl
    rfl

theorem count_pos_iff_mem (s : BoolSeq X) (l : X) : 0 < s.count l ↔ l ∈ s.elems := by
  exact List.count_pos_iff

theorem count_eq_zero_iff_notMem (s : BoolSeq X) (l : X) : s.count l = 0 ↔ l ∉ s.elems := by
  exact List.count_eq_zero

private theorem sublist_of_sorted_of_count_le :
    ∀ {xs ys : List X}, xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      (∀ l, xs.count l ≤ ys.count l) → xs.Sublist ys
  | [], _, _, _, _ => List.nil_sublist _
  | b :: bs, [], _, _, hcnt => by
    have h := hcnt b
    simp at h
  | b :: bs, a :: ds, hxs, hys, hcnt => by
    rw [List.pairwise_cons] at hxs hys
    have hb_mem : b ∈ a :: ds := by
      have h := hcnt b
      have hb_pos : 0 < (b :: bs).count b := by simp
      have : 0 < (a :: ds).count b := lt_of_lt_of_le hb_pos h
      exact List.count_pos_iff.mp this
    have hab : a ≤ b := by
      rcases List.mem_cons.mp hb_mem with rfl | hbd
      · exact le_rfl
      · exact hys.1 b hbd
    rcases eq_or_lt_of_le hab with rfl | hlt
    · refine List.Sublist.cons_cons a (sublist_of_sorted_of_count_le hxs.2 hys.2 fun l => ?_)
      have h := hcnt l
      by_cases hla : l = a
      · subst l
        simp only [List.count_cons_self] at h
        omega
      · simp only [List.count_cons_of_ne (Ne.symm hla)] at h
        exact h
    · refine List.Sublist.cons a (sublist_of_sorted_of_count_le
        (List.pairwise_cons.mpr hxs) hys.2 fun l => ?_)
      have h := hcnt l
      by_cases hla : l = a
      · subst l
        have ha_notMem : a ∉ b :: bs := by
          intro hmem
          rcases List.mem_cons.mp hmem with hba | habs
          · exact absurd hba (ne_of_lt hlt)
          · exact not_le_of_gt hlt (hxs.1 a habs)
        rw [List.count_eq_zero.mpr ha_notMem]
        exact Nat.zero_le _
      · simp only [List.count_cons_of_ne (Ne.symm hla)] at h
        exact h

/-- For globally ordered Boolean sequences, `s` is a subsequence of `d` if and only if every
literal occurs at most as many times in `s` as in `d`. -/
theorem isSubseq_iff_count_le (s d : BoolSeq X) :
    s.IsSubseq d ↔ ∀ l : X, s.count l ≤ d.count l := by
  constructor
  · intro h l
    exact h.count_le l
  · intro h
    exact sublist_of_sorted_of_count_le s.sorted d.sorted h

/-- Two globally ordered Boolean sequences with identical literal counts are equal. -/
theorem ext_count {a b : BoolSeq X} (h : ∀ l, a.count l = b.count l) : a = b := by
  have hab : a.elems.Sublist b.elems :=
    (isSubseq_iff_count_le a b).mpr (fun l => le_of_eq (h l))
  have hba : b.elems.Sublist a.elems :=
    (isSubseq_iff_count_le b a).mpr (fun l => le_of_eq (h l).symm)
  exact BoolSeq.ext (hab.antisymm hba)

/-- Decidability of `BoolSeq.IsSubseq`. -/
instance decidableIsSubseq (s d : BoolSeq X) : Decidable (s.IsSubseq d) :=
  decidable_of_iff (∀ l ∈ s.elems, s.count l ≤ d.count l) <| by
    rw [isSubseq_iff_count_le]
    constructor
    · intro h l
      by_cases hl : l ∈ s.elems
      · exact h l hl
      · rw [(count_eq_zero_iff_notMem s l).mpr hl]
        exact Nat.zero_le _
    · intro h l _
      exact h l

@[simp]
theorem empty_isSubseq (d : BoolSeq X) : empty.IsSubseq d := by
  exact List.nil_sublist d.elems

theorem isSubseq_refl (s : BoolSeq X) : s.IsSubseq s := by
  exact List.Sublist.refl s.elems

theorem IsSubseq.trans {a b c : BoolSeq X} (hab : a.IsSubseq b) (hbc : b.IsSubseq c) :
    a.IsSubseq c := by
  exact List.Sublist.trans hab hbc

theorem IsSubseq.length_le {s d : BoolSeq X} (h : s.IsSubseq d) : s.length ≤ d.length := by
  exact List.Sublist.length_le h

theorem IsSubseq.subset_elems {s d : BoolSeq X} (h : s.IsSubseq d) :
    ∀ x ∈ s.elems, x ∈ d.elems := by
  exact fun _ hx => List.Sublist.subset h hx

@[simp]
theorem count_sub (d s : BoolSeq X) (l : X) : (d.sub s).count l = d.count l - s.count l := by
  simp only [sub, count, List.count_diff]

theorem sub_isSubseq (d s : BoolSeq X) : (d.sub s).IsSubseq d := by
  exact List.diff_sublist d.elems s.elems

@[simp]
theorem sub_empty (d : BoolSeq X) : d.sub empty = d := by
  apply ext_count
  intro l
  simp

theorem sub_sub_comm (d s₁ s₂ : BoolSeq X) : (d.sub s₁).sub s₂ = (d.sub s₂).sub s₁ := by
  apply ext_count
  intro l
  simp only [count_sub]
  omega

/-- The length of a Boolean sequence equals the sum of its literal multiplicities over its
support. -/
theorem length_eq_sum_count (s : BoolSeq X) :
    s.length = ∑ l ∈ s.elems.toFinset, s.count l := by
  classical
  have h : s.elems.length = ∑ l ∈ s.elems.toFinset, s.elems.count l := by
    induction s.elems with
    | nil => simp
    | cons a t ih =>
      by_cases ha : a ∈ t
      · have hset : (a :: t).toFinset = t.toFinset := by
          ext x
          simp [ha]
        have hmem : a ∈ t.toFinset := List.mem_toFinset.mpr ha
        have h1 : t.count a + ∑ x ∈ t.toFinset.erase a, t.count x =
            ∑ l ∈ t.toFinset, t.count l :=
          Finset.add_sum_erase t.toFinset (fun l => t.count l) hmem
        have h2 : (a :: t).count a + ∑ x ∈ t.toFinset.erase a, (a :: t).count x =
            ∑ l ∈ t.toFinset, (a :: t).count l :=
          Finset.add_sum_erase t.toFinset (fun l => (a :: t).count l) hmem
        have hsum :
            ∑ x ∈ t.toFinset.erase a, (a :: t).count x = ∑ x ∈ t.toFinset.erase a, t.count x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          exact List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hx))
        rw [List.length_cons, ih, hset, ← h1, ← h2, hsum, List.count_cons_self]
        omega
      · have ha' : a ∉ t.toFinset := by simpa using ha
        rw [List.length_cons, ih, List.toFinset_cons, Finset.sum_insert ha',
          List.count_cons_self, List.count_eq_zero.mpr ha]
        have hsum : ∑ x ∈ t.toFinset, (a :: t).count x = ∑ x ∈ t.toFinset, t.count x := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := fun h => ha (h ▸ List.mem_toFinset.mp hx)
          exact List.count_cons_of_ne (Ne.symm hxa)
        rw [hsum]
        omega
  exact h

/-- A Boolean sequence's length equals the sum of its literal counts over any superset of its
literals. -/
theorem length_eq_sum_count_of_subset (s : BoolSeq X) {U : Finset X}
    (hU : s.elems.toFinset ⊆ U) :
    s.length = ∑ l ∈ U, s.count l := by
  rw [s.length_eq_sum_count]
  refine Finset.sum_subset hU fun l _ hl => ?_
  exact (count_eq_zero_iff_notMem s l).mpr (by simpa using hl)

theorem length_sub_of_isSubseq {d s : BoolSeq X} (h : s.IsSubseq d) :
    (d.sub s).length = d.length - s.length := by
  have hs_sub : s.elems.toFinset ⊆ d.elems.toFinset := fun x hx =>
    List.mem_toFinset.mpr (h.subset_elems x (List.mem_toFinset.mp hx))
  have hd_sub : (d.sub s).elems.toFinset ⊆ d.elems.toFinset := fun x hx =>
    List.mem_toFinset.mpr ((d.sub_isSubseq s).subset_elems x (List.mem_toFinset.mp hx))
  have hsum : (d.sub s).length + s.length = d.length := by
    rw [(d.sub s).length_eq_sum_count_of_subset hd_sub,
      s.length_eq_sum_count_of_subset hs_sub, d.length_eq_sum_count, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hle := (isSubseq_iff_count_le s d).mp h l
    rw [count_sub]
    omega
  omega

end BoolSeq

section BooleanSequenceCoverDefs

variable {X : Type*} [LinearOrder X]

/-- Sequences in `S` are *mutually disjoint in `d`* iff for every literal `l`,
`∑ s ∈ S, |s|_l ≤ |d|_l` (Definition 1, , `main.tex:210-212`). -/
def MutuallyDisjointIn (S : Finset (BoolSeq X)) (d : BoolSeq X) : Prop :=
  ∀ l : X, (∑ s ∈ S, s.count l) ≤ d.count l

/-- The total length `len(S) = ∑ s ∈ S, |s|` of a set of Boolean sequences
(Definition 1, , `main.tex:213`). -/
def seqSetLen (S : Finset (BoolSeq X)) : ℕ :=
  ∑ s ∈ S, s.length

/-- `O` is an optimal solution to `\textsc{BooleanSequenceCover}` on inputs `S` and `d`
(`main.tex:537-545`): `O ⊆ S`, sequences in `O` are mutually disjoint in `d`, and `O` maximizes
`seqSetLen` among all such subsets. -/
def IsOptimalCover (S : Finset (BoolSeq X)) (d : BoolSeq X) (O : Finset (BoolSeq X)) : Prop :=
  O ⊆ S ∧ MutuallyDisjointIn O d ∧ ∀ S' ⊆ S, MutuallyDisjointIn S' d → seqSetLen S' ≤ seqSetLen O

theorem mutuallyDisjointIn_iff (S : Finset (BoolSeq X)) (d : BoolSeq X) :
    MutuallyDisjointIn S d ↔ ∀ l : X, (∑ s ∈ S, s.count l) ≤ d.count l :=
  Iff.rfl

theorem seqSetLen_eq (S : Finset (BoolSeq X)) : seqSetLen S = ∑ s ∈ S, s.length := by rfl

theorem isOptimalCover_iff (S : Finset (BoolSeq X)) (d : BoolSeq X) (O : Finset (BoolSeq X)) :
    IsOptimalCover S d O ↔
      O ⊆ S ∧ MutuallyDisjointIn O d ∧
        ∀ S' ⊆ S, MutuallyDisjointIn S' d → seqSetLen S' ≤ seqSetLen O :=
  Iff.rfl

@[simp]
theorem mutuallyDisjointIn_empty (d : BoolSeq X) : MutuallyDisjointIn ∅ d := by
  intro l
  simp

theorem mutuallyDisjointIn_singleton_iff (s d : BoolSeq X) :
    MutuallyDisjointIn {s} d ↔ s.IsSubseq d := by
  rw [MutuallyDisjointIn, BoolSeq.isSubseq_iff_count_le]
  simp

theorem MutuallyDisjointIn.subset {S₁ S₂ : Finset (BoolSeq X)} {d : BoolSeq X}
    (hsub : S₁ ⊆ S₂) (h : MutuallyDisjointIn S₂ d) : MutuallyDisjointIn S₁ d := fun l =>
  le_trans (Finset.sum_le_sum_of_subset hsub) (h l)

theorem MutuallyDisjointIn.isSubseq_of_mem {S : Finset (BoolSeq X)} {d s : BoolSeq X}
    (h : MutuallyDisjointIn S d) (hs : s ∈ S) : s.IsSubseq d :=
  (mutuallyDisjointIn_singleton_iff s d).mp (h.subset (Finset.singleton_subset_iff.mpr hs))

theorem mutuallyDisjointIn_insert_iff {S : Finset (BoolSeq X)} {s d : BoolSeq X} (hs : s ∉ S) :
    MutuallyDisjointIn (insert s S) d ↔ s.IsSubseq d ∧ MutuallyDisjointIn S (d.sub s) := by
  rw [MutuallyDisjointIn, MutuallyDisjointIn, BoolSeq.isSubseq_iff_count_le]
  constructor
  · intro h
    refine ⟨fun l => ?_, fun l => ?_⟩
    · have hl := h l
      rw [Finset.sum_insert hs] at hl
      omega
    · have hl := h l
      rw [Finset.sum_insert hs] at hl
      rw [BoolSeq.count_sub]
      omega
  · rintro ⟨hsub, hrest⟩ l
    rw [Finset.sum_insert hs]
    have h1 := hsub l
    have h2 := hrest l
    rw [BoolSeq.count_sub] at h2
    omega

@[simp]
theorem seqSetLen_empty : seqSetLen (∅ : Finset (BoolSeq X)) = 0 := by rfl

@[simp]
theorem seqSetLen_singleton (s : BoolSeq X) : seqSetLen ({s} : Finset (BoolSeq X)) = s.length := by
  simp [seqSetLen]

theorem seqSetLen_insert {S : Finset (BoolSeq X)} {s : BoolSeq X} (hs : s ∉ S) :
    seqSetLen (insert s S) = s.length + seqSetLen S := by
  simp [seqSetLen, Finset.sum_insert hs]

theorem seqSetLen_le_of_mutuallyDisjointIn {S : Finset (BoolSeq X)} {d : BoolSeq X}
    (h : MutuallyDisjointIn S d) : seqSetLen S ≤ d.length := by
  have hsub : ∀ s ∈ S, s.elems.toFinset ⊆ d.elems.toFinset := by
    intro s hs l hl
    exact List.mem_toFinset.mpr ((h.isSubseq_of_mem hs).subset_elems l (List.mem_toFinset.mp hl))
  calc
    seqSetLen S = ∑ s ∈ S, ∑ l ∈ d.elems.toFinset, s.count l := by
      refine Finset.sum_congr rfl fun s hs => s.length_eq_sum_count_of_subset (hsub s hs)
    _ = ∑ l ∈ d.elems.toFinset, ∑ s ∈ S, s.count l := Finset.sum_comm
    _ ≤ ∑ l ∈ d.elems.toFinset, d.count l := Finset.sum_le_sum fun l _ => h l
    _ = d.length := d.length_eq_sum_count.symm

end BooleanSequenceCoverDefs

/-! ### Definition 2: Binary sequences -/

/-- A binary sequence over `{0, 1}` represented as `List Bool`, with `true` corresponding to `1`
and `false` to `0` (`false < true`) (Definition 2, , `main.tex:219-226`). -/
abbrev BinSeq := List Bool

/-- A binary sequence `x` is *sorted* if `x_i ≥ x_{i+1}` for all adjacent positions
(non-increasing order; Definition 2, `main.tex:221`). -/
def IsSorted (x : BinSeq) : Prop := x.Pairwise (· ≥ ·)

/-- A binary sequence `x` is *top-`k` sorted* if its prefix of length `k` is sorted (non-increasing)
and every element in the prefix is at least every element after index `k` (Definition 2,
`main.tex:222-223`, extended uniformly to all `k : ℕ`). -/
def IsTopKSorted (k : ℕ) (x : BinSeq) : Prop :=
  IsSorted (x.take k) ∧ ∀ (i j : Fin x.length), i.1 < k → k ≤ j.1 → x[j] ≤ x[i]

@[simp]
theorem isSorted_nil : IsSorted [] := by exact List.Pairwise.nil

@[simp]
theorem isSorted_singleton (b : Bool) : IsSorted [b] := by exact List.pairwise_singleton _ _

theorem isSorted_iff_forall (x : BinSeq) :
    IsSorted x ↔ ∀ (i j : Fin x.length), i.1 < j.1 → x[j] ≤ x[i] := by
  simp only [IsSorted, List.pairwise_iff_getElem, ge_iff_le]
  constructor
  · intro h i j hij
    exact h i.1 j.1 i.2 j.2 hij
  · intro h i j hi hj hij
    exact h ⟨i, hi⟩ ⟨j, hj⟩ hij

theorem isSorted_iff_adj (x : BinSeq) :
    IsSorted x ↔ ∀ (i : ℕ) (hi : i + 1 < x.length), x[i + 1] ≤ x[i] := by
  rw [isSorted_iff_forall]
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ ⟨i + 1, hi⟩ (Nat.lt_succ_self i)
  · intro h i j hij
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    change i < j at hij
    have hstep : ∀ d : ℕ, ∀ (hd : i + d < x.length), x[i + d] ≤ x[i] := by
      intro d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        exact le_trans (h (i + d) hd) (ih (by omega))
    have hEq : i + (j - i) = j := by omega
    simpa [hEq] using hstep (j - i) (by omega)

private theorem getElem_replicate_true_append_false (a b i : ℕ)
    (hi : i < (List.replicate a true ++ List.replicate b false).length) :
    (List.replicate a true ++ List.replicate b false)[i] = decide (i < a) := by
  by_cases hlt : i < a
  · rw [List.getElem_append_left (by simp [hlt])]
    simp [hlt]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [hlt]

/-- A binary sequence is sorted (non-increasing) if and only if all `true`s precede all
`false`s. -/
theorem isSorted_iff_eq_replicate (x : BinSeq) :
    IsSorted x ↔
      x = List.replicate (x.count true) true ++ List.replicate (x.length - x.count true) false := by
  constructor
  · intro h
    induction x with
    | nil => simp
    | cons a t ih =>
      rw [IsSorted, List.pairwise_cons] at h
      cases a
      · have hall : ∀ b ∈ t, b = false := fun b hb => by
          have hle : b ≤ false := h.1 b hb
          cases b
          · rfl
          · exact absurd hle (by decide)
        have hcnt : t.count true = 0 := by
          rw [List.count_eq_zero]
          intro hmem
          exact absurd (hall true hmem) (by decide)
        have ht : t = List.replicate t.length false :=
          List.eq_replicate_iff.mpr ⟨rfl, hall⟩
        have hcnt' : (false :: t).count true = 0 := by
          simp [hcnt]
        rw [hcnt', List.length_cons, Nat.sub_zero, List.replicate_zero, List.nil_append,
          List.replicate_succ]
        exact congrArg (false :: ·) ht
      · have ih' := ih h.2
        have hlen : t.count true ≤ t.length := List.count_le_length
        simp only [List.count_cons_self, List.length_cons]
        have hsub : t.length + 1 - (t.count true + 1) = t.length - t.count true := by omega
        rw [hsub, List.replicate_succ, List.cons_append]
        exact congrArg (true :: ·) ih'
  · intro hx
    rw [isSorted_iff_forall]
    intro i j hij
    have hi' : i.1 < (List.replicate (x.count true) true ++
        List.replicate (x.length - x.count true) false).length := by
      simp [← hx]
    have hj' : j.1 < (List.replicate (x.count true) true ++
        List.replicate (x.length - x.count true) false).length := by
      simp [← hx]
    have h1 : x[i.1] = decide (i.1 < x.count true) := by
      calc
        x[i.1] = (List.replicate (x.count true) true ++
            List.replicate (x.length - x.count true) false)[i.1]'hi' := by
          congr 1
        _ = decide (i.1 < x.count true) := getElem_replicate_true_append_false _ _ _ hi'
    have h2 : x[j.1] = decide (j.1 < x.count true) := by
      calc
        x[j.1] = (List.replicate (x.count true) true ++
            List.replicate (x.length - x.count true) false)[j.1]'hj' := by
          congr 1
        _ = decide (j.1 < x.count true) := getElem_replicate_true_append_false _ _ _ hj'
    simp only [Fin.getElem_fin, h1, h2]
    rcases lt_or_ge i.1 (x.count true) with hlt | hge
    · simp [hlt]
    · have hj : ¬ (j.1 < x.count true) := by omega
      simp [hj]

theorem isSorted_replicate_append (a b : ℕ) :
    IsSorted (List.replicate a true ++ List.replicate b false) := by
  rw [isSorted_iff_eq_replicate]
  have hcnt : (List.replicate a true ++ List.replicate b false).count true = a := by
    rw [List.count_append, List.count_replicate_self, List.count_replicate]
    simp
  have hlen : (List.replicate a true ++ List.replicate b false).length = a + b := by
    simp
  rw [hcnt, hlen]
  simp

theorem IsSorted.take {x : BinSeq} (h : IsSorted x) (k : ℕ) : IsSorted (x.take k) :=
  h.sublist (List.take_sublist k x)

theorem IsSorted.getElem_eq_true_iff {x : BinSeq} (h : IsSorted x) {i : ℕ} (hi : i < x.length) :
    x[i] = true ↔ i < x.count true := by
  have hx := (isSorted_iff_eq_replicate x).mp h
  have hi' : i < (List.replicate (x.count true) true ++
      List.replicate (x.length - x.count true) false).length := by
    simpa [← hx] using hi
  have hget : x[i] = (List.replicate (x.count true) true ++
      List.replicate (x.length - x.count true) false)[i]'hi' := by
    congr 1
  rw [hget, getElem_replicate_true_append_false]
  simp

@[simp]
theorem isTopKSorted_zero (x : BinSeq) : IsTopKSorted 0 x := by
  refine ⟨by simp, fun i _ hi _ => by omega⟩

@[simp]
theorem isTopKSorted_nil (k : ℕ) : IsTopKSorted k [] := by
  refine ⟨by simp, fun i => Fin.elim0 i⟩

theorem IsSorted.isTopKSorted {x : BinSeq} (h : IsSorted x) (k : ℕ) : IsTopKSorted k x := by
  refine ⟨h.take k, fun i j hik hkj => ?_⟩
  exact (isSorted_iff_forall x).mp h i j (lt_of_lt_of_le hik hkj)

theorem isTopKSorted_iff_forall (k : ℕ) (x : BinSeq) :
    IsTopKSorted k x ↔ ∀ (i j : Fin x.length), i.1 < k → i.1 < j.1 → x[j] ≤ x[i] := by
  constructor
  · rintro ⟨hsort, htail⟩ i j hik hij
    by_cases hjk : j.1 < k
    · have h1 := (isSorted_iff_forall (x.take k)).mp hsort
        ⟨i.1, by simp [hik, i.2]⟩ ⟨j.1, by simp [hjk, j.2]⟩ hij
      simpa [List.getElem_take] using h1
    · exact htail i j hik (le_of_not_gt hjk)
  · intro h
    refine ⟨?_, fun i j hik hkj => h i j hik (lt_of_lt_of_le hik hkj)⟩
    rw [isSorted_iff_forall]
    intro i j hij
    have hi : i.1 < k ∧ i.1 < x.length := by simpa using i.2
    have hj : j.1 < k ∧ j.1 < x.length := by simpa using j.2
    have h1 := h ⟨i.1, hi.2⟩ ⟨j.1, hj.2⟩ hi.1 hij
    simpa [List.getElem_take] using h1

/-- Exact equivalence with Definition 2 (`main.tex:222-223`) for `1 ≤ k ≤ |x|`:
`x` is top-`k` sorted iff `x.take k` is sorted and `x[k - 1] ≥ x[j]` for every `j ≥ k`. -/
theorem isTopKSorted_iff_paper {k : ℕ} {x : BinSeq} (hk1 : 1 ≤ k) (hkn : k ≤ x.length) :
    IsTopKSorted k x ↔
      IsSorted (x.take k) ∧ ∀ (j : Fin x.length), k ≤ j.1 → x[j] ≤ x[k - 1] := by
  constructor
  · rintro ⟨hsort, htail⟩
    refine ⟨hsort, fun j hkj => ?_⟩
    exact htail ⟨k - 1, by omega⟩ j (by change k - 1 < k; omega) hkj
  · rintro ⟨hsort, hlast⟩
    refine ⟨hsort, fun i j hik hkj => ?_⟩
    have hj := hlast j hkj
    by_cases hik1 : i.1 = k - 1
    · simpa [hik1] using hj
    · have hilt : i.1 < k - 1 := by omega
      have h1 := (isSorted_iff_forall (x.take k)).mp hsort
        ⟨i.1, by simp [hik, i.2]⟩ ⟨k - 1, by simp; omega⟩ hilt
      have h1' : x[k - 1] ≤ x[i] := by simpa [List.getElem_take] using h1
      exact le_trans hj h1'

theorem isTopKSorted_of_length_le {k : ℕ} {x : BinSeq} (hx : x.length ≤ k) :
    IsTopKSorted k x ↔ IsSorted x := by
  simp only [IsTopKSorted, List.take_of_length_le hx, and_iff_left_iff_imp]
  intro _ _ j _ hkj
  omega

/-- Count characterization of top-`k` sortedness: `x` is top-`k` sorted if and only if `x.take k`
is sorted and contains `min (x.count true) k` occurrences of `true`. -/
theorem isTopKSorted_iff_take (k : ℕ) (x : BinSeq) :
    IsTopKSorted k x ↔ IsSorted (x.take k) ∧ (x.take k).count true = min (x.count true) k := by
  have hsplit : x.count true = (x.take k).count true + (x.drop k).count true := by
    conv_lhs => rw [← List.take_append_drop k x, List.count_append]
  have htake_le_k : (x.take k).count true ≤ k :=
    le_trans List.count_le_length (List.length_take_le k x)
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    by_cases hdrop : (x.drop k).count true = 0
    · have hEq : (x.take k).count true = x.count true := by omega
      omega
    · have hpos : 0 < (x.drop k).count true := Nat.pos_of_ne_zero hdrop
      have hmem : true ∈ x.drop k := List.count_pos_iff.mp hpos
      obtain ⟨j, hj, hjval⟩ := List.getElem_of_mem hmem
      have hkj : k + j < x.length := by
        have := List.length_drop (l := x) (i := k)
        omega
      have hxkj : x[k + j] = true := by simpa [List.getElem_drop] using hjval
      have hk_le : k ≤ x.length := by omega
      have hall : ∀ (i : ℕ) (hi : i < (x.take k).length), (x.take k)[i] = true := by
        intro i hi
        have hik : i < k := by
          have := List.length_take_le k x
          omega
        have hi' : i < x.length := by omega
        have hle := h.2 ⟨i, hi'⟩ ⟨k + j, hkj⟩ hik (by change k ≤ k + j; omega)
        simp only [Fin.getElem_fin, hxkj] at hle
        rw [List.getElem_take]
        cases hxi : x[i]
        · rw [hxi] at hle
          exact absurd hle (by decide)
        · rfl
      have hrep : x.take k = List.replicate (x.take k).length true :=
        List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
          exact hall i hi⟩
      have hcnt : (x.take k).count true = k := by
        rw [hrep, List.count_replicate_self, List.length_take, Nat.min_eq_left hk_le]
      omega
  · rintro ⟨hsort, hcnt⟩
    refine ⟨hsort, fun i j hik hkj => ?_⟩
    by_cases hxj : x[j] = true
    · have hj_drop : j.1 - k < (x.drop k).length := by
        rw [List.length_drop]
        omega
      have hmem_drop : true ∈ x.drop k := by
        have hget : (x.drop k)[j.1 - k] = true := by
          rw [List.getElem_drop]
          have hadd : k + (j.1 - k) = j.1 := by omega
          simpa [hadd] using hxj
        exact hget ▸ List.getElem_mem hj_drop
      have hdrop_pos : 0 < (x.drop k).count true := List.count_pos_iff.mpr hmem_drop
      have htake_k : (x.take k).count true = k := by omega
      have htake_len : (x.take k).length = k := by
        have h1 : (x.take k).count true ≤ (x.take k).length := List.count_le_length
        have h2 : (x.take k).length ≤ k := List.length_take_le k x
        omega
      have hi_take : i.1 < (x.take k).length := by omega
      have hi_true : (x.take k)[i.1] = true :=
        (hsort.getElem_eq_true_iff hi_take).mpr (by omega)
      have hxi : x[i] = true := by simpa [List.getElem_take] using hi_true
      simp [hxj, hxi]
    · have hfalse : x[j] = false := Bool.eq_false_iff.mpr hxj
      simp [hfalse]

theorem IsTopKSorted.isSorted_take {k : ℕ} {x : BinSeq} (hx : IsTopKSorted k x) :
    IsSorted (x.take k) :=
  hx.1

theorem IsTopKSorted.take_isTopKSorted {k : ℕ} {x : BinSeq} (hx : IsTopKSorted k x) :
    IsTopKSorted k (x.take k) :=
  hx.1.isTopKSorted k

theorem IsTopKSorted.drop_true_imp_take_count {k : ℕ} {x : BinSeq}
    (hx : IsTopKSorted k x) (hmem : true ∈ x.drop k) :
    (x.take k).count true = k ∧ k ≤ x.length := by
  have hcnt := ((isTopKSorted_iff_take k x).mp hx).2
  have hsplit : x.count true = (x.take k).count true + (x.drop k).count true := by
    conv_lhs => rw [← List.take_append_drop k x, List.count_append]
  have hpos : 0 < (x.drop k).count true := List.count_pos_iff.mpr hmem
  have htk : (x.take k).count true = k := by omega
  have hlen : k ≤ x.length := by
    have h1 : (x.take k).count true ≤ (x.take k).length := List.count_le_length
    have h2 : (x.take k).length ≤ x.length := List.length_take_le' k x
    omega
  exact ⟨htk, hlen⟩

/-! ### Comparator networks and Definition 3 (`m`-merger, ) -/

/-- A comparator on `n` wires connecting `upper < lower`, placing the maximum on `upper` and the
minimum on `lower` so outputs are in non-increasing order (`main.tex:251-256`). -/
@[ext]
structure Comparator (n : ℕ) where
  /-- Upper wire index (receives `max`). -/
  upper : Fin n
  /-- Lower wire index (receives `min`). -/
  lower : Fin n
  /-- Upper wire precedes lower wire. -/
  lt : upper < lower

/-- A comparator network on `n` wires is a sequence (composition) of comparators
(`main.tex:273-274`). -/
abbrev ComparatorNetwork (n : ℕ) := List (Comparator n)

namespace Comparator

/-- Evaluate a single non-increasing comparator on a binary wire assignment `Fin n → Bool`. -/
def apply {n : ℕ} (c : Comparator n) (v : Fin n → Bool) : Fin n → Bool :=
  fun i =>
    if i = c.upper then max (v c.upper) (v c.lower)
    else if i = c.lower then min (v c.upper) (v c.lower)
    else v i

theorem apply_upper {n : ℕ} (c : Comparator n) (v : Fin n → Bool) :
    c.apply v c.upper = max (v c.upper) (v c.lower) := by
  simp [apply]

theorem apply_lower {n : ℕ} (c : Comparator n) (v : Fin n → Bool) :
    c.apply v c.lower = min (v c.upper) (v c.lower) := by
  have hne : c.lower ≠ c.upper := ne_of_gt c.lt
  simp [apply, hne]

theorem apply_other {n : ℕ} (c : Comparator n) (v : Fin n → Bool) {i : Fin n}
    (hu : i ≠ c.upper) (hl : i ≠ c.lower) :
    c.apply v i = v i := by
  simp [apply, hu, hl]

/-- A single comparator permutes its input wires (it is either the identity or swaps `upper` and
`lower`). -/
theorem apply_perm {n : ℕ} (c : Comparator n) (v : Fin n → Bool) :
    (List.ofFn (c.apply v)).Perm (List.ofFn v) := by
  by_cases hle : v c.lower ≤ v c.upper
  · have heq : c.apply v = v := by
      funext i
      by_cases hu : i = c.upper
      · subst hu
        rw [apply_upper, max_eq_left hle]
      · by_cases hl : i = c.lower
        · subst hl
          rw [apply_lower, min_eq_right hle]
        · exact apply_other c v hu hl
    rw [heq]
  · have hlt : v c.upper < v c.lower := lt_of_not_ge hle
    have hcomp : c.apply v = v ∘ Equiv.swap c.upper c.lower := by
      funext i
      by_cases hu : i = c.upper
      · subst hu
        rw [apply_upper, max_eq_right (le_of_lt hlt)]
        simp [Equiv.swap_apply_left]
      · by_cases hl : i = c.lower
        · subst hl
          rw [apply_lower, min_eq_left (le_of_lt hlt)]
          simp [Equiv.swap_apply_right]
        · rw [apply_other c v hu hl]
          simp [Equiv.swap_apply_of_ne_of_ne hu hl]
    rw [hcomp]
    exact (Equiv.swap c.upper c.lower).ofFn_comp_perm v

end Comparator

namespace ComparatorNetwork

/-- Evaluate a comparator network on `Fin n → Bool` by composing its comparators in order. -/
def eval {n : ℕ} (net : ComparatorNetwork n) (v : Fin n → Bool) : Fin n → Bool :=
  net.foldl (fun w c => c.apply w) v

@[simp]
theorem eval_nil {n : ℕ} (v : Fin n → Bool) : eval ([] : ComparatorNetwork n) v = v := by rfl

@[simp]
theorem eval_cons {n : ℕ} (c : Comparator n) (net : ComparatorNetwork n) (v : Fin n → Bool) :
    eval (c :: net) v = eval net (c.apply v) := by rfl

theorem eval_append {n : ℕ} (net₁ net₂ : ComparatorNetwork n) (v : Fin n → Bool) :
    eval (net₁ ++ net₂) v = eval net₂ (eval net₁ v) := by
  simp [eval, List.foldl_append]

/-- Every comparator network produces a permutation of its input wires. -/
theorem eval_perm {n : ℕ} (net : ComparatorNetwork n) (v : Fin n → Bool) :
    (List.ofFn (net.eval v)).Perm (List.ofFn v) := by
  induction net generalizing v with
  | nil => exact List.Perm.refl _
  | cons c net ih => exact (ih (c.apply v)).trans (c.apply_perm v)

/-- Evaluate a comparator network on a `BinSeq` of length `n`. -/
def evalList {n : ℕ} (net : ComparatorNetwork n) (x : BinSeq) (hx : x.length = n) : BinSeq :=
  List.ofFn (net.eval fun i => x[i.1]'(hx ▸ i.2))

@[simp]
theorem evalList_length {n : ℕ} (net : ComparatorNetwork n) (x : BinSeq) (hx : x.length = n) :
    (net.evalList x hx).length = n := by
  simp [evalList]

theorem evalList_getElem {n : ℕ} (net : ComparatorNetwork n) (x : BinSeq) (hx : x.length = n)
    {i : ℕ} (hi : i < (net.evalList x hx).length) :
    (net.evalList x hx)[i] =
      net.eval (fun t : Fin n => x[t.1]'(hx ▸ t.2)) ⟨i, by simpa [evalList_length] using hi⟩ := by
  simp [evalList]

theorem evalList_perm {n : ℕ} (net : ComparatorNetwork n) (x : BinSeq) (hx : x.length = n) :
    (net.evalList x hx).Perm x := by
  have h1 : (net.evalList x hx).Perm (List.ofFn fun i : Fin n => x[i.1]'(hx ▸ i.2)) :=
    net.eval_perm _
  have h2 : (List.ofFn fun i : Fin n => x[i.1]'(hx ▸ i.2)) = x := by
    refine List.ext_getElem (by simp [hx]) fun i hi1 hi2 => ?_
    simp
  rwa [h2] at h1

end ComparatorNetwork

/-- Definition 3 (, `main.tex:276-281`): a comparator network `net` on `n` wires
is an *`m`-merger of order `(n, k)`* if for every tuple `T` of `m` top-`k` sorted binary sequences
with total length `n`, `net` maps the concatenation `T.flatten` to a top-`k` sorted permutation of
`T.flatten`. -/
def IsMMerger (m n k : ℕ) (net : ComparatorNetwork n) : Prop :=
  ∀ (T : List BinSeq), T.length = m → (∀ x ∈ T, IsTopKSorted k x) →
    ∀ (hsum : T.flatten.length = n),
      IsTopKSorted k (net.evalList T.flatten hsum) ∧
        (net.evalList T.flatten hsum).Perm T.flatten

theorem isMMerger_iff {m n k : ℕ} {net : ComparatorNetwork n} :
    IsMMerger m n k net ↔
      ∀ (T : List BinSeq), T.length = m → (∀ x ∈ T, IsTopKSorted k x) →
        ∀ (hsum : T.flatten.length = n),
          IsTopKSorted k (net.evalList T.flatten hsum) ∧
            (net.evalList T.flatten hsum).Perm T.flatten :=
  Iff.rfl

theorem IsMMerger.evalList_spec {m n k : ℕ} {net : ComparatorNetwork n}
    (h : IsMMerger m n k net) {T : List BinSeq} (hlen : T.length = m)
    (htop : ∀ x ∈ T, IsTopKSorted k x) (hsum : T.flatten.length = n) :
    IsTopKSorted k (net.evalList T.flatten hsum) ∧
      (net.evalList T.flatten hsum).Perm T.flatten :=
  h T hlen htop hsum

/-- A family of comparator-network `r`-mergers for `1 ≤ r ≤ 4` (abstracting the `oe_4merge`
sub-procedure used in Algorithm 1, `main.tex:379-382` and `400-402`). -/
structure FourWayMergerFamily where
  /-- Comparator network merging `r` (`1 ≤ r ≤ 4`) top-`k` sorted sequences of total length `n`. -/
  net : (r n k : ℕ) → ComparatorNetwork n
  /-- Correctness specification: each `net r n k` with `1 ≤ r ≤ 4` is an `r`-merger of order
  `(n, k)`. -/
  isMMerger : ∀ r n k, 1 ≤ r → r ≤ 4 → IsMMerger r n k (net r n k)

end Papers.arxiv_2205_04129
