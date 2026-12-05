module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cenzato, Veronica Guerrini,
   Zsuzsanna Lipták, Giovanna Rosone, "Computing the optimal BWT of very large string
   collections", arXiv:2212.01156, https://arxiv.org/abs/2212.01156. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01156.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Data.Fintype.Perm
import Mathlib.Data.List.Sort

/-!
# Collection Permutations, SAP Invariance, Colex Grouping, and Tuple Realizability

This module formalizes the structural relationship between input-collection reorderings
`π : Equiv.Perm (Fin k)` and SAP-interval permutations from Sections 1, 3, and 4 of
Cenzato, Guerrini, Lipták, and Rosone (`arXiv:2212.01156`):

- Characterization of `sapPosGroups M` and `sapIntervals M` as filtered groups indexed by the
  distinct sorted dollar-stripped suffixes `distinctSuffixes M`.
- Exact invariance of `totalLen`, `sapArray`, `reducedSapArray`, and the per-interval Parikh
  vectors under any collection permutation `π : Equiv.Perm (Fin k)` (`Section 3.1`,
  `main.tex:388`), including pointwise invariance outside interesting intervals.
- Colexicographic (`colexBWT`, `rlo-heuristic`) and lexicographic (`dolEBWT`) orderings, proving
  that colex sorting groups identical characters within every SAP-interval (`Section 4`,
  `main.tex:516-517`).
- Exact realizability: every assignment of per-interval character orderings is simultaneously
  realized by a concrete permutation `π : Equiv.Perm (Fin k)` via the longest-common-suffix
  trie order (`Section 1`, `Section 3.1`, `main.tex:235, 388-392`).
- Reduction of minimum-runs input reordering to grouped tuple orderings (`Section 3.1`,
  `main.tex:391-392`).
-/

public section

namespace Papers.arxiv_2212_01156

section KeyGrouping

private theorem destutter'_ne_of_all_eq_append {κ : Type*} [DecidableEq κ]
    {w x : κ} {u v : List κ} (hu : ∀ c ∈ u, c = w) (hneq : w ≠ x) :
    List.destutter' (· ≠ ·) w (u ++ x :: v) = w :: List.destutter' (· ≠ ·) x v := by
  induction u with
  | nil =>
    simp [hneq]
  | cons a u' ih =>
    have haw : a = w := hu a List.mem_cons_self
    subst haw
    simp [ih (fun c hc ↦ hu c (List.mem_cons_of_mem a hc))]

private theorem destutter'_ne_of_all_eq {κ : Type*} [DecidableEq κ]
    (a : κ) (t : List κ) (ht : ∀ c ∈ t, c = a) :
    List.destutter' (· ≠ ·) a t = [a] := by
  induction t with
  | nil => rfl
  | cons b r ih =>
    have hba : b = a := ht b List.mem_cons_self
    subst hba
    simp [ih (fun c hc ↦ ht c (List.mem_cons_of_mem b hc))]

private theorem destutter_ne_of_all_eq {κ : Type*} [DecidableEq κ]
    {w : κ} {u : List κ} (hne : u ≠ []) (hu : ∀ c ∈ u, c = w) :
    u.destutter (· ≠ ·) = [w] := by
  cases u with
  | nil => exact absurd rfl hne
  | cons a t =>
    have haw : a = w := hu a List.mem_cons_self
    subst haw
    exact destutter'_ne_of_all_eq a t (fun c hc ↦ hu c (List.mem_cons_of_mem a hc))

private theorem destutter_ne_append_of_all_eq_lt {κ : Type*} [DecidableEq κ]
    {w x : κ} {u v : List κ} (hne : u ≠ []) (hu : ∀ c ∈ u, c = w) (hneq : w ≠ x) :
    (u ++ x :: v).destutter (· ≠ ·) = w :: (x :: v).destutter (· ≠ ·) := by
  cases u with
  | nil => exact absurd rfl hne
  | cons a t =>
    have haw : a = w := hu a List.mem_cons_self
    subst haw
    exact destutter'_ne_of_all_eq_append
      (fun c hc ↦ hu c (List.mem_cons_of_mem a hc)) hneq

private theorem splitBySapAux_key_eq_map_filter {γ κ : Type*} [LinearOrder κ]
    (key : γ → κ) (w : κ) (xs cur : List γ)
    (hcur_ne : cur ≠ []) (hcur_key : ∀ c ∈ cur, key c = w)
    (hxs_sort : xs.Pairwise (fun a b ↦ key a ≤ key b))
    (hxs_ge : ∀ x ∈ xs, w ≤ key x) :
    splitBySapAux xs (sapArrayOfKeysAux w (xs.map key)) cur =
      (((cur.reverse ++ xs).map key).destutter (· ≠ ·)).map
        (fun k ↦ (cur.reverse ++ xs).filter (fun z ↦ decide (key z = k))) := by
  induction xs generalizing w cur with
  | nil =>
    have hrev_ne : cur.reverse ≠ [] := by simpa using hcur_ne
    have hmap_ne : (cur.reverse.map key) ≠ [] := by simpa using hrev_ne
    have hmap_eq : ∀ c ∈ cur.reverse.map key, c = w := by
      intro c hc
      rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
      exact hcur_key z (List.mem_reverse.mp hz)
    simp only [splitBySapAux_nil, List.append_nil, destutter_ne_of_all_eq hmap_ne hmap_eq,
      List.map_singleton, List.cons.injEq, and_true]
    symm
    exact List.filter_eq_self.mpr fun z hz ↦
      decide_eq_true (hcur_key z (List.mem_reverse.mp hz))
  | cons x xs' ih =>
    have hx_ge : w ≤ key x := hxs_ge x List.mem_cons_self
    have hxs'_sort : xs'.Pairwise (fun a b ↦ key a ≤ key b) := (List.pairwise_cons.mp hxs_sort).2
    have hxs'_ge_x : ∀ y ∈ xs', key x ≤ key y := (List.pairwise_cons.mp hxs_sort).1
    simp only [List.map_cons, sapArrayOfKeysAux_cons, splitBySapAux_cons_cons]
    by_cases hxw : key x = w
    · simp only [hxw, decide_true, ↓reduceIte]
      have hcur'_ne : x :: cur ≠ [] := List.cons_ne_nil x cur
      have hcur'_key : ∀ c ∈ x :: cur, key c = w := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hxw
        · exact hcur_key c hmem
      have hxs'_ge : ∀ y ∈ xs', w ≤ key y := fun y hy ↦ le_trans hx_ge (hxs'_ge_x y hy)
      have hrec := ih w (x :: cur) hcur'_ne hcur'_key hxs'_sort hxs'_ge
      simpa [List.reverse_cons, List.append_assoc] using hrec
    · have hw_lt_x : w < key x := lt_of_le_of_ne hx_ge (Ne.symm hxw)
      have hall_ne_w : ∀ y ∈ x :: xs', key y ≠ w := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact hxw
        · exact ne_of_gt (lt_of_lt_of_le hw_lt_x (hxs'_ge_x y hmem))
      simp only [decide_eq_false hxw, Bool.false_eq_true, ↓reduceIte]
      have hrec := ih (key x) [x] (List.cons_ne_nil x [])
        (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; rfl)
        hxs'_sort hxs'_ge_x
      rw [hrec]
      have hrev_ne : cur.reverse ≠ [] := by simpa using hcur_ne
      have hmap_ne : (cur.reverse.map key) ≠ [] := by simpa using hrev_ne
      have hmap_eq : ∀ c ∈ cur.reverse.map key, c = w := by
        intro c hc
        rcases List.mem_map.mp hc with ⟨z, hz, rfl⟩
        exact hcur_key z (List.mem_reverse.mp hz)
      have hdest : ((cur.reverse ++ x :: xs').map key).destutter (· ≠ ·) =
          w :: ((x :: xs').map key).destutter (· ≠ ·) := by
        rw [List.map_append, List.map_cons]
        exact destutter_ne_append_of_all_eq_lt hmap_ne hmap_eq (Ne.symm hxw)
      rw [hdest, List.map_cons, List.cons.injEq]
      constructor
      · rw [List.filter_append]
        have hf1 : cur.reverse.filter (fun z ↦ decide (key z = w)) = cur.reverse :=
          List.filter_eq_self.mpr fun z hz ↦ decide_eq_true (hcur_key z (List.mem_reverse.mp hz))
        have hf2 : (x :: xs').filter (fun z ↦ decide (key z = w)) = [] :=
          List.filter_eq_nil_iff.mpr fun z hz ↦ by simp [hall_ne_w z hz]
        rw [hf1, hf2, List.append_nil]
      · simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
        apply List.map_congr_left
        intro k hk
        have hk_mem : k ∈ (x :: xs').map key :=
          (List.destutter_sublist (· ≠ ·) _).subset hk
        rcases List.mem_map.mp hk_mem with ⟨y, hy, rfl⟩
        have hky_ne : key y ≠ w := hall_ne_w y hy
        rw [List.filter_append]
        have hf1 : cur.reverse.filter (fun z ↦ decide (key z = key y)) = [] :=
          List.filter_eq_nil_iff.mpr fun z hz ↦ by
            simp [hcur_key z (List.mem_reverse.mp hz), Ne.symm hky_ne]
        rw [hf1, List.nil_append]

/-- For any list `xs` monotone in `key`, splitting `xs` by `sapArrayOfKeys (xs.map key)` yields
precisely the filtered groups indexed by the distinct sorted keys `(xs.map key).destutter (· ≠ ·)`.
-/
theorem splitBySap_sapArrayOfKeys_eq_map_filter {γ κ : Type*} [LinearOrder κ]
    (key : γ → κ) (xs : List γ) (hsort : xs.Pairwise (fun a b ↦ key a ≤ key b)) :
    splitBySap xs (sapArrayOfKeys (xs.map key)) =
      ((xs.map key).destutter (· ≠ ·)).map
        (fun k ↦ xs.filter (fun z ↦ decide (key z = k))) := by
  cases xs with
  | nil => rfl
  | cons a tl =>
    simp only [List.map_cons, sapArrayOfKeys_cons, splitBySap_cons_cons]
    have htl := List.pairwise_cons.mp hsort
    have hrec := splitBySapAux_key_eq_map_filter key (key a) tl [a]
      (List.cons_ne_nil a [])
      (fun c hc ↦ by simp only [List.mem_singleton] at hc; subst hc; rfl)
      htl.2 htl.1
    simpa using hrec

end KeyGrouping

section CollectionPermInvariance

variable {α : Type*}

/-- Canonical bijection between suffix positions of `M ∘ π` and suffix positions of `M`. -/
@[expose] def permSuffixPos {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    SuffixPos (M ∘ π) ≃ SuffixPos M where
  toFun p := ⟨π p.1, p.2⟩
  invFun q := ⟨π.symm q.1, Fin.cast (by simp) q.2⟩
  left_inv p := by
    rcases p with ⟨j, t⟩
    refine Sigma.ext (by simp) ?_
    rw [Fin.heq_ext_iff (by simp)]
    simp
  right_inv q := by
    rcases q with ⟨j, t⟩
    refine Sigma.ext (by simp) ?_
    rw [Fin.heq_ext_iff (by simp)]
    simp

@[simp]
theorem rawSuffix_permSuffixPos {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k))
    (p : SuffixPos (M ∘ π)) :
    rawSuffix M (permSuffixPos M π p) = rawSuffix (M ∘ π) p := by
  rfl

@[simp]
theorem mdolChar_permSuffixPos {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k))
    (p : SuffixPos (M ∘ π)) :
    mdolChar M (permSuffixPos M π p) = mdolChar (M ∘ π) p := by
  rfl

theorem totalLen_comp_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    totalLen (M ∘ π) = totalLen M := by
  rw [totalLen_eq_sum, totalLen_eq_sum]
  exact Equiv.sum_comp π (fun i ↦ (M i).length + 1)

theorem allSuffixPos_map_permSuffixPos_perm {k : ℕ} (M : Fin k → List α)
    (π : Equiv.Perm (Fin k)) :
    ((allSuffixPos (M ∘ π)).map (permSuffixPos M π)).Perm (allSuffixPos M) := by
  apply (List.perm_ext_iff_of_nodup ?_ (allSuffixPos_nodup M)).mpr
  · intro q
    simp only [List.mem_map]
    constructor
    · intro _
      exact mem_allSuffixPos M q
    · intro _
      exact ⟨(permSuffixPos M π).symm q, mem_allSuffixPos (M ∘ π) _,
        (permSuffixPos M π).apply_symm_apply q⟩
  · exact (allSuffixPos_nodup (M ∘ π)).map (permSuffixPos M π).injective

variable [LinearOrder α]

/-- The strictly sorted list of distinct dollar-stripped suffixes occurring in `M`. -/
@[expose] def distinctSuffixes {k : ℕ} (M : Fin k → List α) : List (List α) :=
  ((sortedSuffixList M).map (rawSuffix M)).destutter (· ≠ ·)

theorem distinctSuffixes_eq_destutter {k : ℕ} (M : Fin k → List α) :
    distinctSuffixes M = ((sortedSuffixList M).map (rawSuffix M)).destutter (· ≠ ·) :=
  rfl

/-- The SAP-interval of suffix positions in `M` having dollar-stripped suffix `w`. -/
@[expose] def suffixGroup {k : ℕ} (M : Fin k → List α) (w : List α) : List (SuffixPos M) :=
  (sortedSuffixList M).filter (fun p ↦ decide (rawSuffix M p = w))

theorem suffixGroup_eq_filter {k : ℕ} (M : Fin k → List α) (w : List α) :
    suffixGroup M w = (sortedSuffixList M).filter (fun p ↦ decide (rawSuffix M p = w)) :=
  rfl

theorem mem_suffixGroup_iff {k : ℕ} (M : Fin k → List α) (w : List α) (p : SuffixPos M) :
    p ∈ suffixGroup M w ↔ rawSuffix M p = w := by
  simp [suffixGroup, mem_sortedSuffixList]

/-- The SAP-interval of multidollar BWT characters in `M` associated with suffix `w`. -/
@[expose] def sapIntervalOf {k : ℕ} (M : Fin k → List α) (w : List α) : List (WithBot α) :=
  (suffixGroup M w).map (mdolChar M)

theorem sapIntervalOf_eq_map {k : ℕ} (M : Fin k → List α) (w : List α) :
    sapIntervalOf M w = (suffixGroup M w).map (mdolChar M) :=
  rfl

theorem sortedSuffixList_pairwise_rawSuffix_le {k : ℕ} (M : Fin k → List α) :
    (sortedSuffixList M).Pairwise (fun p q ↦ rawSuffix M p ≤ rawSuffix M q) := by
  refine (sortedSuffixList_pairwise_lt M).imp fun {p q} hlt ↦ ?_
  rw [termSuffix_lt_iff] at hlt
  rcases hlt with h | ⟨heq, _⟩
  · exact le_of_lt h
  · exact le_of_eq heq

theorem sapPosGroups_eq_map_suffixGroup {k : ℕ} (M : Fin k → List α) :
    sapPosGroups M = (distinctSuffixes M).map (suffixGroup M) := by
  rw [sapPosGroups_eq_splitBySap, sapArray_eq_keys]
  unfold distinctSuffixes suffixGroup
  convert splitBySap_sapArrayOfKeys_eq_map_filter (rawSuffix M) (sortedSuffixList M)
    (sortedSuffixList_pairwise_rawSuffix_le M)

theorem sapIntervals_eq_map_sapIntervalOf {k : ℕ} (M : Fin k → List α) :
    sapIntervals M = (distinctSuffixes M).map (sapIntervalOf M) := by
  rw [sapIntervals_eq_map_sapPosGroups, sapPosGroups_eq_map_suffixGroup, List.map_map]
  rfl

private theorem list_filter_map_comm {β γ : Type*} (f : β → γ) (p : γ → Bool) (l : List β) :
    (l.map f).filter p = (l.filter (p ∘ f)).map f := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.map_cons, List.filter_cons, Function.comp_apply]
    by_cases h : p (f a) = true <;> simp [h, ih]

/-- Sorting the dollar-stripped suffixes of `M ∘ π` gives the exact same list as for `M`. -/
theorem sortedRawSuffixes_comp_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    (sortedSuffixList (M ∘ π)).map (rawSuffix (M ∘ π)) =
      (sortedSuffixList M).map (rawSuffix M) := by
  have hperm : ((sortedSuffixList (M ∘ π)).map (rawSuffix (M ∘ π))).Perm
      ((sortedSuffixList M).map (rawSuffix M)) := by
    have h1 : (sortedSuffixList (M ∘ π)).Perm (allSuffixPos (M ∘ π)) := sortedSuffixList_perm _
    have h2 : ((allSuffixPos (M ∘ π)).map (permSuffixPos M π)).Perm (allSuffixPos M) :=
      allSuffixPos_map_permSuffixPos_perm M π
    have h3 : (allSuffixPos M).Perm (sortedSuffixList M) := (sortedSuffixList_perm M).symm
    have hcomp := (((h1.map (permSuffixPos M π)).trans h2).trans h3).map (rawSuffix M)
    have hfun : (rawSuffix M ∘ permSuffixPos M π) = rawSuffix (M ∘ π) :=
      funext (rawSuffix_permSuffixPos M π)
    rwa [List.map_map, hfun] at hcomp
  have hsort1 : ((sortedSuffixList (M ∘ π)).map (rawSuffix (M ∘ π))).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortedSuffixList_pairwise_rawSuffix_le (M ∘ π))
  have hsort2 : ((sortedSuffixList M).map (rawSuffix M)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (sortedSuffixList_pairwise_rawSuffix_le M)
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2) hsort1 hsort2

theorem distinctSuffixes_comp_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    distinctSuffixes (M ∘ π) = distinctSuffixes M := by
  unfold distinctSuffixes
  rw [sortedRawSuffixes_comp_perm]

/-- The SAP-array is invariant under every permutation of the input string collection
(`Section 3`, `main.tex:388`). -/
theorem sapArray_comp_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    sapArray (M ∘ π) = sapArray M := by
  rw [sapArray_eq_keys, sapArray_eq_keys, sortedRawSuffixes_comp_perm]

/-- For every suffix `w`, the `w`-SAP-interval of `M ∘ π` is a permutation of the `w`-SAP-interval
of `M` (same Parikh vector). -/
theorem sapIntervalOf_perm_comp_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k))
    (w : List α) :
    (sapIntervalOf (M ∘ π) w).Perm (sapIntervalOf M w) := by
  have hpos : ((suffixGroup (M ∘ π) w).map (permSuffixPos M π)).Perm (suffixGroup M w) := by
    have h1 := ((sortedSuffixList_perm (M ∘ π)).map (permSuffixPos M π)).trans
      (allSuffixPos_map_permSuffixPos_perm M π) |>.trans (sortedSuffixList_perm M).symm
    have hflt := h1.filter (fun p ↦ decide (rawSuffix M p = w))
    rw [list_filter_map_comm] at hflt
    exact hflt
  have hmap := hpos.map (mdolChar M)
  have hfun : (mdolChar M ∘ permSuffixPos M π) = mdolChar (M ∘ π) :=
    funext (mdolChar_permSuffixPos M π)
  unfold sapIntervalOf
  rwa [List.map_map, hfun] at hmap

/-- Permuting the input collection preserves the number of SAP-intervals and the Parikh vector
(character multiset) of every SAP-interval (`Section 3.1`, `main.tex:388`). -/
theorem sapIntervals_comp_perm_length {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    (sapIntervals (M ∘ π)).length = (sapIntervals M).length := by
  simp [sapIntervals_eq_map_sapIntervalOf, distinctSuffixes_comp_perm]

theorem sapIntervals_comp_perm_parikhVec {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    (sapIntervals (M ∘ π)).map parikhVec = (sapIntervals M).map parikhVec := by
  simp only [sapIntervals_eq_map_sapIntervalOf, distinctSuffixes_comp_perm, List.map_map]
  apply List.map_congr_left
  intro w _
  exact parikhVec_eq_iff_perm.mpr (sapIntervalOf_perm_comp_perm M π w)

theorem sapIntervals_comp_perm_getElem_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k))
    (r : ℕ) (hr : r < (sapIntervals M).length) :
    ((sapIntervals (M ∘ π))[r]'(by rw [sapIntervals_comp_perm_length]; exact hr)).Perm
      ((sapIntervals M)[r]'hr) := by
  have hr' : r < (distinctSuffixes M).length := by
    simpa [sapIntervals_eq_map_sapIntervalOf] using hr
  simp only [sapIntervals_eq_map_sapIntervalOf, distinctSuffixes_comp_perm, List.getElem_map]
  exact sapIntervalOf_perm_comp_perm M π ((distinctSuffixes M)[r]'hr')

/-- Every non-interesting SAP-interval (monochromatic or length `1`) is completely fixed under
all permutations of the input collection (`Section 3.1`, `main.tex:388`). -/
theorem sapIntervalOf_comp_perm_eq_of_not_interesting {k : ℕ} (M : Fin k → List α)
    (π : Equiv.Perm (Fin k)) (w : List α) (hnot : ¬ IsInterestingInterval (sapIntervalOf M w)) :
    sapIntervalOf (M ∘ π) w = sapIntervalOf M w := by
  have hcard : (sapIntervalOf M w).toFinset.card ≤ 1 := by
    rw [isInterestingInterval_iff] at hnot
    omega
  have hperm := sapIntervalOf_perm_comp_perm M π w
  cases hI : sapIntervalOf M w with
  | nil =>
    rw [hI] at hperm
    exact hperm.symm.nil_eq.symm
  | cons a tl =>
    rw [hI] at hcard hperm
    have hall : ∀ x ∈ a :: tl, x = a := by
      intro x hx
      exact Finset.card_le_one.mp hcard x (List.mem_toFinset.mpr hx)
        a (List.mem_toFinset.mpr List.mem_cons_self)
    apply List.ext_getElem
    · exact hperm.length_eq
    · intro i hi₁ hi₂
      have hx₁ : (sapIntervalOf (M ∘ π) w)[i]'hi₁ ∈ a :: tl :=
        hperm.subset (List.getElem_mem hi₁)
      have hx₂ : (a :: tl)[i]'hi₂ ∈ a :: tl := List.getElem_mem hi₂
      rw [hall _ hx₁, hall _ hx₂]

/-- The reduced SAP-array is also invariant under every permutation of the input collection. -/
theorem reducedSapArray_comp_perm {k : ℕ} (M : Fin k → List α) (π : Equiv.Perm (Fin k)) :
    reducedSapArray (M ∘ π) = reducedSapArray M := by
  rw [reducedSapArray_eq_flatMap, reducedSapArray_eq_flatMap]
  simp only [sapIntervals_eq_map_sapIntervalOf, distinctSuffixes_comp_perm, List.flatMap_map]
  congr 1
  funext w
  exact reducedSapBitsOfInterval_eq_of_perm (sapIntervalOf_perm_comp_perm M π w)

end CollectionPermInvariance

section OrderPermutations

variable {α : Type*} [LinearOrder α]

/-- Convert a permutation list `l` of `List.finRange k` into an `Equiv.Perm (Fin k)` mapping
index `i` to `l[i]`. -/
@[expose] def permOfOrderList {k : ℕ} (l : List (Fin k)) (hperm : l.Perm (List.finRange k)) :
    Equiv.Perm (Fin k) where
  toFun i := l[i.1]'(by rw [hperm.length_eq, List.length_finRange]; exact i.2)
  invFun j := ⟨l.idxOf j, by
    have hlen : l.length = k := by rw [hperm.length_eq, List.length_finRange]
    have hlt : l.idxOf j < l.length :=
      List.idxOf_lt_length_of_mem (hperm.mem_iff.mpr (List.mem_finRange j))
    omega⟩
  left_inv i := by
    apply Fin.ext
    have hnd : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange k)
    exact List.Nodup.idxOf_getElem hnd i.1 _
  right_inv j := by
    exact List.getElem_idxOf (List.idxOf_lt_length_of_mem
      (hperm.mem_iff.mpr (List.mem_finRange j)))

@[simp]
theorem permOfOrderList_apply {k : ℕ} (l : List (Fin k)) (hperm : l.Perm (List.finRange k))
    (i : Fin k) :
    permOfOrderList l hperm i =
      l[i.1]'(by rw [hperm.length_eq, List.length_finRange]; exact i.2) := by
  rfl

/-- Lexicographic sorting permutation of `M` (used for `dolEBWT`, `Figure 1`, `main.tex:516`). -/
@[expose] def lexOrderList {k : ℕ} (M : Fin k → List α) : List (Fin k) :=
  (List.finRange k).mergeSort fun i j ↦ listLexLe (M i) (M j)

/-- Permutation sorting the strings of `M` lexicographically (`dolEBWT`, `main.tex:516`). -/
@[expose] def lexPerm {k : ℕ} (M : Fin k → List α) : Equiv.Perm (Fin k) :=
  permOfOrderList (lexOrderList M) (List.mergeSort_perm _ _)

/-- The `dolEBWT` (lexicographically ordered multidollar BWT, `Figure 1`, `main.tex:516`). -/
@[expose] def dolEBWT {k : ℕ} (M : Fin k → List α) : List (WithBot α) :=
  mdolBWT (M ∘ lexPerm M)

theorem dolEBWT_eq_mdolBWT {k : ℕ} (M : Fin k → List α) :
    dolEBWT M = mdolBWT (M ∘ lexPerm M) :=
  rfl

/-- Colexicographic sorting list of `M` (`rlo-heuristic` / `colexBWT`, `main.tex:227, 517`). -/
@[expose] def colexOrderList {k : ℕ} (M : Fin k → List α) : List (Fin k) :=
  (List.finRange k).mergeSort fun i j ↦ colexLeBool (M i) (M j)

/-- Permutation sorting the strings of `M` in colexicographic order (`rlo-heuristic`). -/
@[expose] def colexPerm {k : ℕ} (M : Fin k → List α) : Equiv.Perm (Fin k) :=
  permOfOrderList (colexOrderList M) (List.mergeSort_perm _ _)

/-- The `colexBWT` (`rlo-heuristic`, `Section 1`, `Figure 1`, `Section 4`, `main.tex:227, 517`). -/
@[expose] def colexBWT {k : ℕ} (M : Fin k → List α) : List (WithBot α) :=
  mdolBWT (M ∘ colexPerm M)

theorem colexBWT_eq_mdolBWT {k : ℕ} (M : Fin k → List α) :
    colexBWT M = mdolBWT (M ∘ colexPerm M) :=
  rfl

private theorem lex_cancel_prefix {β : Type*} [LinearOrder β] (w u v : List β) :
    w ++ u ≤ w ++ v ↔ u ≤ v := by
  induction w with
  | nil => simp
  | cons a w' ih =>
    simp only [List.cons_append, le_iff_lt_or_eq, List.cons.injEq, true_and]
    have hlt : (a :: (w' ++ u)) < (a :: (w' ++ v)) ↔ (w' ++ u) < (w' ++ v) :=
      List.lex_cons_iff
    rw [hlt, ← le_iff_lt_or_eq, ih, le_iff_lt_or_eq]

private theorem list_head_le_of_le {β : Type*} [LinearOrder β] {u v : List β}
    (hu : u ≠ []) (hv : v ≠ []) (h : u ≤ v) : u.head hu ≤ v.head hv := by
  cases u with
  | nil => exact absurd rfl hu
  | cons a tl₁ =>
    cases v with
    | nil => exact absurd rfl hv
    | cons b tl₂ =>
      simp only [List.head_cons]
      rcases le_iff_lt_or_eq.mp h with hlt | heq
      · exact List.head_le_of_lt hlt
      · exact le_of_eq (List.cons.inj heq).1

/-- If two suffix positions share the same dollar-stripped suffix `w` and their strings satisfy
`colexLe (M p.1) (M q.1)`, then their multidollar BWT symbols satisfy `mdolChar M p ≤ mdolChar M q`.
-/
theorem mdolChar_le_of_colexLe_of_rawSuffix_eq {k : ℕ} (M : Fin k → List α) {p q : SuffixPos M}
    (hraw : rawSuffix M p = rawSuffix M q) (hcolex : colexLe (M p.1) (M q.1)) :
    mdolChar M p ≤ mdolChar M q := by
  have hp_eq : (M p.1).take p.2.1 ++ rawSuffix M p = M p.1 := List.take_append_drop p.2.1 (M p.1)
  have hq_eq : (M q.1).take q.2.1 ++ rawSuffix M q = M q.1 := List.take_append_drop q.2.1 (M q.1)
  have hrev_le : (rawSuffix M p).reverse ++ ((M p.1).take p.2.1).reverse ≤
      (rawSuffix M p).reverse ++ ((M q.1).take q.2.1).reverse := by
    rw [← List.reverse_append, hp_eq, hraw, ← List.reverse_append, hq_eq]
    exact (colexLe_iff _ _).mp hcolex
  have hpre_le : ((M p.1).take p.2.1).reverse ≤ ((M q.1).take q.2.1).reverse :=
    (lex_cancel_prefix _ _ _).mp hrev_le
  by_cases hp0 : p.2.1 = 0
  · rw [mdolChar_zero M hp0]
    exact bot_le
  · have hp_ne : ((M p.1).take p.2.1).reverse ≠ [] := by
      simp only [ne_eq, List.reverse_eq_nil_iff, List.take_eq_nil_iff]
      intro h0
      rcases h0 with hzero | hnil
      · exact hp0 hzero
      · have hlen0 : (M p.1).length = 0 := congrArg List.length hnil
        have hp2 := p.2.2
        omega
    by_cases hq0 : q.2.1 = 0
    · have hq_nil : ((M q.1).take q.2.1).reverse = [] := by simp [hq0]
      rw [hq_nil] at hpre_le
      cases hpr : ((M p.1).take p.2.1).reverse with
      | nil => exact absurd hpr hp_ne
      | cons a tl =>
        rw [hpr] at hpre_le
        rcases le_iff_lt_or_eq.mp hpre_le with hlt | heq
        · cases hlt
        · exact absurd heq (List.cons_ne_nil a tl)
    · have hq_ne : ((M q.1).take q.2.1).reverse ≠ [] := by
        simp only [ne_eq, List.reverse_eq_nil_iff, List.take_eq_nil_iff]
        intro h0
        rcases h0 with hzero | hnil
        · exact hq0 hzero
        · have hlen0 : (M q.1).length = 0 := congrArg List.length hnil
          have hq2 := q.2.2
          omega
      have hhead_p : (((M p.1).take p.2.1).reverse).head hp_ne = (M p.1)[p.2.1 - 1]'(by omega) := by
        rw [List.head_reverse, List.getLast_eq_getElem]
        have hlen : ((M p.1).take p.2.1).length = p.2.1 := List.length_take_of_le (by omega)
        simp [hlen]
      have hhead_q : (((M q.1).take q.2.1).reverse).head hq_ne = (M q.1)[q.2.1 - 1]'(by omega) := by
        rw [List.head_reverse, List.getLast_eq_getElem]
        have hlen : ((M q.1).take q.2.1).length = q.2.1 := List.length_take_of_le (by omega)
        simp [hlen]
      have hchar_le : (M p.1)[p.2.1 - 1]'(by omega) ≤ (M q.1)[q.2.1 - 1]'(by omega) := by
        rw [← hhead_p, ← hhead_q]
        exact list_head_le_of_le hp_ne hq_ne hpre_le
      rw [mdolChar_pos M (Nat.pos_of_ne_zero hp0), mdolChar_pos M (Nat.pos_of_ne_zero hq0)]
      exact WithBot.coe_le_coe.mpr hchar_le

private theorem numRuns_eq_card_toFinset_of_pairwise_le {β : Type*} [LinearOrder β]
    {s : List β} (hs : s.Pairwise (· ≤ ·)) :
    numRuns s = s.toFinset.card := by
  induction s with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b r =>
      have hab : a ≤ b := (List.pairwise_cons.mp hs).1 b List.mem_cons_self
      have hbr : (b :: r).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hs).2
      rw [numRuns_cons_cons, ih hbr]
      by_cases heq : a = b
      · subst heq
        have hfin : (a :: a :: r).toFinset = (a :: r).toFinset := by ext x; simp
        simp [hfin]
      · have halt : a < b := lt_of_le_of_ne hab heq
        have ha_not_mem : a ∉ b :: r := by
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact heq rfl
          · exact not_lt_of_ge ((List.pairwise_cons.mp hbr).1 a hr) halt
        have hfin : (a :: b :: r).toFinset = insert a (b :: r).toFinset := by ext x; simp
        rw [hfin, Finset.card_insert_of_notMem (by simpa using ha_not_mem)]
        simp [heq, Nat.add_comm]

/-- Sorting the input collection in colexicographic order (`rlo-heuristic` / `colexBWT`) groups
all identical characters together within every SAP-interval (`Section 4`, `main.tex:517`). -/
theorem colexBWT_sapIntervals_sorted {k : ℕ} (M : Fin k → List α) :
    ∀ I ∈ sapIntervals (M ∘ colexPerm M),
      I.Pairwise (· ≤ ·) ∧ numRuns I = I.toFinset.card := by
  have hcolex_sort : (colexOrderList M).Pairwise (fun i j ↦ colexLe (M i) (M j)) := by
    have hp := List.pairwise_mergeSort (l := List.finRange k)
      (le := fun i j ↦ colexLeBool (M i) (M j))
      (by
        intro a b c hab hbc
        rw [colexLeBool_eq_true_iff, colexLe_iff] at hab hbc ⊢
        exact le_trans hab hbc)
      (by
        intro a b
        rw [Bool.or_eq_true, colexLeBool_eq_true_iff, colexLeBool_eq_true_iff,
          colexLe_iff, colexLe_iff]
        exact le_total _ _)
    exact hp.imp fun h ↦ (colexLeBool_eq_true_iff _ _).mp h
  have hM_mono : ∀ i j : Fin k, i < j → colexLe ((M ∘ colexPerm M) i) ((M ∘ colexPerm M) j) := by
    intro i j hij
    have hlen : (colexOrderList M).length = k := by
      unfold colexOrderList
      rw [(List.mergeSort_perm _ _).length_eq, List.length_finRange]
    have hi : i.1 < (colexOrderList M).length := by omega
    have hj : j.1 < (colexOrderList M).length := by omega
    have hget := List.pairwise_iff_getElem.mp hcolex_sort i.1 j.1 hi hj hij
    have hci : (M ∘ colexPerm M) i = M ((colexOrderList M)[i.1]'hi) := rfl
    have hcj : (M ∘ colexPerm M) j = M ((colexOrderList M)[j.1]'hj) := rfl
    rw [hci, hcj]
    exact hget
  intro I hI
  rw [sapIntervals_eq_map_sapIntervalOf] at hI
  rcases List.mem_map.mp hI with ⟨w, _, rfl⟩
  have hsorted : (sapIntervalOf (M ∘ colexPerm M) w).Pairwise (· ≤ ·) := by
    unfold sapIntervalOf suffixGroup
    rw [List.pairwise_map]
    have hpw := (sortedSuffixList_pairwise_lt (M ∘ colexPerm M)).filter
      (fun p ↦ decide (rawSuffix (M ∘ colexPerm M) p = w))
    have hmem_eq : ∀ p ∈ (sortedSuffixList (M ∘ colexPerm M)).filter
        (fun p ↦ decide (rawSuffix (M ∘ colexPerm M) p = w)),
        rawSuffix (M ∘ colexPerm M) p = w := by
      intro p hp
      exact of_decide_eq_true (List.mem_filter.mp hp).2
    refine List.Pairwise.imp_of_mem ?_ hpw
    intro p q hp hq hlt
    have hrawp := hmem_eq p hp
    have hrawq := hmem_eq q hq
    rw [termSuffix_lt_iff] at hlt
    have hij : p.1 < q.1 := by
      rcases hlt with hlt_raw | ⟨_, hij⟩
      · exact absurd (hrawp.trans hrawq.symm) (ne_of_lt hlt_raw)
      · exact hij
    exact mdolChar_le_of_colexLe_of_rawSuffix_eq (M ∘ colexPerm M)
      (hrawp.trans hrawq.symm) (hM_mono p.1 q.1 hij)
  exact ⟨hsorted, numRuns_eq_card_toFinset_of_pairwise_le hsorted⟩

end OrderPermutations

section TupleRealizability

variable {α : Type*} [LinearOrder α]

/-- Expand a Parikh vector `P : β →₀ ℕ` according to a character ordering `ord : List β`
by emitting `P c` copies of each character `c ∈ ord` in order. -/
@[expose] def expandParikh {β : Type*} (P : β →₀ ℕ) (ord : List β) : List β :=
  ord.flatMap fun c ↦ List.replicate (P c) c

theorem expandParikh_eq_flatMap {β : Type*} (P : β →₀ ℕ) (ord : List β) :
    expandParikh P ord = ord.flatMap (fun c ↦ List.replicate (P c) c) :=
  rfl

theorem expandParikh_singleton {β : Type*} (P : β →₀ ℕ) (a : β) :
    expandParikh P [a] = List.replicate (P a) a := by
  simp [expandParikh]

theorem expandParikh_parikhVec {β : Type*} [DecidableEq β] (P : β →₀ ℕ) (ord : List β)
    (hnd : ord.Nodup) (hsupp : ord.toFinset = P.support) :
    parikhVec (expandParikh P ord) = P := by
  ext c
  rw [parikhVec_apply]
  unfold expandParikh
  have hcount : ∀ (l : List β), l.Nodup →
      (l.flatMap (fun a ↦ List.replicate (P a) a)).count c = if c ∈ l then P c else 0 := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l' ih =>
      rcases List.nodup_cons.mp hl with ⟨ha_not, hl'⟩
      rw [List.flatMap_cons, List.count_append, ih hl']
      by_cases hac : a = c
      · subst hac
        simp [ha_not]
      · simp [List.count_replicate, Ne.symm hac, hac]
  rw [hcount ord hnd]
  by_cases hc : c ∈ ord
  · simp [hc]
  · have hc_supp : c ∉ P.support := by
      rw [← hsupp, List.mem_toFinset]
      exact hc
    simp only [hc, ↓reduceIte]
    exact (Finsupp.notMem_support_iff.mp hc_supp).symm

theorem expandParikh_ne_nil {β : Type*} (P : β →₀ ℕ) {ord : List β}
    (hne : ord ≠ []) (hpos : ∀ c ∈ ord, 0 < P c) :
    expandParikh P ord ≠ [] := by
  cases ord with
  | nil => exact absurd rfl hne
  | cons a tl =>
    unfold expandParikh
    rw [List.flatMap_cons]
    have ha : 0 < P a := hpos a List.mem_cons_self
    cases hPa : P a with
    | zero => omega
    | succ m => simp [List.replicate_succ]

theorem expandParikh_head {β : Type*} (P : β →₀ ℕ) {ord : List β}
    (hne : ord ≠ []) (hpos : ∀ c ∈ ord, 0 < P c) :
    (expandParikh P ord).head (expandParikh_ne_nil P hne hpos) = ord.head hne := by
  cases ord with
  | nil => exact absurd rfl hne
  | cons a tl =>
    have ha : 0 < P a := hpos a List.mem_cons_self
    cases hPa : P a with
    | zero => omega
    | succ m => simp [expandParikh, hPa, List.replicate_succ]

theorem expandParikh_getLast {β : Type*} (P : β →₀ ℕ) {ord : List β}
    (hne : ord ≠ []) (hpos : ∀ c ∈ ord, 0 < P c) :
    (expandParikh P ord).getLast (expandParikh_ne_nil P hne hpos) = ord.getLast hne := by
  induction ord with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil =>
      have ha : 0 < P a := hpos a List.mem_cons_self
      cases hPa : P a with
      | zero => omega
      | succ m =>
        simp [expandParikh, hPa, List.getLast_replicate]
    | cons b r =>
      have htl_ne : b :: r ≠ [] := List.cons_ne_nil b r
      have htl_pos : ∀ c ∈ b :: r, 0 < P c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      have hexp_ne : expandParikh P (b :: r) ≠ [] := expandParikh_ne_nil P htl_ne htl_pos
      have heq : expandParikh P (a :: b :: r) =
          List.replicate (P a) a ++ expandParikh P (b :: r) := rfl
      simp only [heq, List.getLast_append_of_ne_nil _ hexp_ne]
      exact ih htl_ne htl_pos

theorem expandParikh_numRuns {β : Type*} [DecidableEq β] (P : β →₀ ℕ) {ord : List β}
    (hnd : ord.Nodup) (hpos : ∀ c ∈ ord, 0 < P c) :
    numRuns (expandParikh P ord) = ord.length := by
  induction ord with
  | nil => rfl
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not, htl_nd⟩
    have ha : 0 < P a := hpos a List.mem_cons_self
    cases tl with
    | nil =>
      cases hPa : P a with
      | zero => omega
      | succ m => simp [expandParikh, hPa]
    | cons b r =>
      have htl_ne : b :: r ≠ [] := List.cons_ne_nil b r
      have htl_pos : ∀ c ∈ b :: r, 0 < P c := fun c hc ↦ hpos c (List.mem_cons_of_mem a hc)
      have hrep_ne : List.replicate (P a) a ≠ [] := by
        cases hPa : P a with
        | zero => omega
        | succ m => simp [List.replicate_succ]
      have hexp_ne : expandParikh P (b :: r) ≠ [] := expandParikh_ne_nil P htl_ne htl_pos
      have hadd := numRuns_append_add_match hrep_ne hexp_ne
      have hlast : (List.replicate (P a) a).getLast hrep_ne = a := List.getLast_replicate hrep_ne
      have hhead : (expandParikh P (b :: r)).head hexp_ne = b := expandParikh_head P htl_ne htl_pos
      have hab : a ≠ b := fun h ↦ ha_not (h ▸ List.mem_cons_self)
      have hruns_a : numRuns (List.replicate (P a) a) = 1 := by
        cases hPa : P a with
        | zero => omega
        | succ m => exact numRuns_replicate_succ m a
      have hrec := ih htl_nd htl_pos
      change numRuns (List.replicate (P a) a ++ expandParikh P (b :: r)) = (b :: r).length + 1
      rw [hlast, hhead, ite_eq_right_iff.mpr (fun h ↦ absurd h hab), add_zero, hruns_a,
        hrec] at hadd
      omega

/-- Longest common prefix of two lists. -/
@[expose] def lcp [DecidableEq α] : List α → List α → List α
  | a :: u, b :: v => if a = b then a :: lcp u v else []
  | _, _ => []

/-- Character of `u` at position `n`, lifted into `WithBot α` (`⊥` if `u.length ≤ n`). -/
@[expose] def charAtBot (u : List α) (n : ℕ) : WithBot α :=
  match u[n]? with
  | none => ⊥
  | some c => ↑c

private theorem lcp_comm (u v : List α) : lcp u v = lcp v u := by
  induction u generalizing v with
  | nil => cases v <;> rfl
  | cons a u ih =>
    cases v with
    | nil => rfl
    | cons b v =>
      simp only [lcp]
      by_cases h : a = b
      · subst h; simp [ih]
      · simp [h, Ne.symm h]

private theorem lcp_isPrefix_left (u v : List α) : (lcp u v) <+: u := by
  induction u generalizing v with
  | nil => exact ⟨[], rfl⟩
  | cons a u ih =>
    cases v with
    | nil => exact ⟨a :: u, rfl⟩
    | cons b v =>
      simp only [lcp]
      split_ifs with h
      · rcases ih v with ⟨t, ht⟩
        exact ⟨t, by simp [ht]⟩
      · exact ⟨a :: u, rfl⟩

private theorem lcp_isPrefix_right (u v : List α) : (lcp u v) <+: v := by
  rw [lcp_comm]
  exact lcp_isPrefix_left v u

private theorem charAtBot_lcp_ne {u v : List α} (hne : u ≠ v) :
    charAtBot u (lcp u v).length ≠ charAtBot v (lcp u v).length := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl hne
    | cons b v => simp [lcp, charAtBot]
  | cons a u ih =>
    cases v with
    | nil => simp [lcp, charAtBot]
    | cons b v =>
      by_cases hab : a = b
      · subst hab
        have huv : u ≠ v := fun h ↦ hne (congrArg (a :: ·) h)
        simpa [lcp, charAtBot] using ih huv
      · simp [lcp, hab, charAtBot]

private theorem lcp_eq_of_prefix_of_charAtBot_ne {u v p : List α}
    (hu : p <+: u) (hv : p <+: v) (hne : charAtBot u p.length ≠ charAtBot v p.length) :
    lcp u v = p := by
  induction p generalizing u v with
  | nil =>
    cases u with
    | nil => cases v <;> rfl
    | cons a u =>
      cases v with
      | nil => rfl
      | cons b v =>
        simp only [charAtBot, List.length_nil, List.getElem?_cons_zero, ne_eq,
          WithBot.coe_inj] at hne
        simp [lcp, hne]
  | cons c p ih =>
    rcases hu with ⟨tu, htu⟩
    rcases hv with ⟨tv, htv⟩
    subst htu; subst htv
    simp only [List.cons_append, lcp, ↓reduceIte, List.cons.injEq, true_and]
    apply ih ⟨tu, rfl⟩ ⟨tv, rfl⟩
    simpa [charAtBot] using hne

private theorem charAtBot_eq_of_prefix_lt {u v : List α} {n : ℕ}
    (h : n < (lcp u v).length) : charAtBot u n = charAtBot v n := by
  rcases lcp_isPrefix_left u v with ⟨tu, htu⟩
  rcases lcp_isPrefix_right u v with ⟨tv, htv⟩
  have hl : u[n]? = (lcp u v)[n]? := by
    conv_lhs => rw [← htu]
    exact List.getElem?_append_left h
  have hr : v[n]? = (lcp u v)[n]? := by
    conv_lhs => rw [← htv]
    exact List.getElem?_append_left h
  simp only [charAtBot, hl, hr]

/-- Total order on `WithBot α` extending a character list `ord : List (WithBot α)` via
`(ord.idxOf a, a) : ℕ ×ₗ WithBot α`. -/
@[expose] def listKey (ord : List (WithBot α)) (a : WithBot α) : ℕ ×ₗ WithBot α :=
  toLex (ord.idxOf a, a)

/-- Strict trie order on `Fin k` induced by per-suffix character orderings `ord`, comparing
distinct strings at their longest common suffix and breaking equal-string ties by index. -/
def trieTotalLt {k : ℕ} (M : Fin k → List α) (ord : List α → List (WithBot α)) (i j : Fin k) :
    Prop :=
  if M i = M j then i < j
  else
    let p := lcp (M i).reverse (M j).reverse
    listKey (ord p.reverse) (charAtBot (M i).reverse p.length) <
      listKey (ord p.reverse) (charAtBot (M j).reverse p.length)

/-- Computable boolean test for weak `trieTotalLt` ordering on `Fin k`. -/
@[expose] def trieTotalLeBool {k : ℕ} (M : Fin k → List α) (ord : List α → List (WithBot α))
    (i j : Fin k) : Bool :=
  if M i = M j then decide (i ≤ j)
  else
    let p := lcp (M i).reverse (M j).reverse
    decide (listKey (ord p.reverse) (charAtBot (M i).reverse p.length) ≤
      listKey (ord p.reverse) (charAtBot (M j).reverse p.length))

private theorem listKey_injective (ord : List (WithBot α)) :
    Function.Injective (listKey ord) := by
  intro a b h
  exact (Prod.mk.inj (toLex.injective h)).2

private theorem trieTotalLt_irrefl {k : ℕ} (M : Fin k → List α)
    (ord : List α → List (WithBot α)) (i : Fin k) : ¬ trieTotalLt M ord i i := by
  simp [trieTotalLt]

private theorem trieTotalLt_trichotomous {k : ℕ} (M : Fin k → List α)
    (ord : List α → List (WithBot α)) (i j : Fin k) :
    trieTotalLt M ord i j ∨ i = j ∨ trieTotalLt M ord j i := by
  unfold trieTotalLt
  by_cases heq : M i = M j
  · simp only [heq, ↓reduceIte]
    exact lt_trichotomy i j
  · have hne' : M j ≠ M i := Ne.symm heq
    have hlcp_comm : lcp (M j).reverse (M i).reverse = lcp (M i).reverse (M j).reverse :=
      lcp_comm _ _
    simp only [heq, ↓reduceIte, hne']
    rw [hlcp_comm]
    have hrev_ne : (M i).reverse ≠ (M j).reverse := fun h ↦ heq (List.reverse_injective h)
    have hch_ne := charAtBot_lcp_ne hrev_ne
    have hkey_ne : listKey (ord (lcp (M i).reverse (M j).reverse).reverse)
        (charAtBot (M i).reverse (lcp (M i).reverse (M j).reverse).length) ≠
        listKey (ord (lcp (M i).reverse (M j).reverse).reverse)
        (charAtBot (M j).reverse (lcp (M i).reverse (M j).reverse).length) :=
      fun h ↦ hch_ne (listKey_injective _ h)
    rcases lt_or_gt_of_ne hkey_ne with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (Or.inr hgt)

private theorem trieTotalLt_trans {k : ℕ} (M : Fin k → List α)
    (ord : List α → List (WithBot α)) {i j r : Fin k}
    (hij : trieTotalLt M ord i j) (hjr : trieTotalLt M ord j r) :
    trieTotalLt M ord i r := by
  unfold trieTotalLt at hij hjr ⊢
  by_cases h1 : M i = M j
  · simp only [h1, ↓reduceIte] at hij
    by_cases h2 : M j = M r
    · simp only [h2, ↓reduceIte] at hjr
      simp only [h1.trans h2, ↓reduceIte]
      exact lt_trans hij hjr
    · have h3 : M i ≠ M r := by rw [h1]; exact h2
      simp only [h2, ↓reduceIte] at hjr
      simp only [h3, ↓reduceIte]
      rw [h1]
      exact hjr
  · by_cases h2 : M j = M r
    · simp only [h2, ↓reduceIte] at hjr
      have h3 : M i ≠ M r := by rw [← h2]; exact h1
      simp only [h1, ↓reduceIte] at hij
      simp only [h3, ↓reduceIte]
      rw [← h2]
      exact hij
    · simp only [h1, ↓reduceIte] at hij
      simp only [h2, ↓reduceIte] at hjr
      set p12 := lcp (M i).reverse (M j).reverse
      set p23 := lcp (M j).reverse (M r).reverse
      have hp12_l : p12 <+: (M i).reverse := lcp_isPrefix_left _ _
      have hp12_r : p12 <+: (M j).reverse := lcp_isPrefix_right _ _
      have hp23_l : p23 <+: (M j).reverse := lcp_isPrefix_left _ _
      have hp23_r : p23 <+: (M r).reverse := lcp_isPrefix_right _ _
      rcases lt_trichotomy p12.length p23.length with hlt | heq_len | hgt
      · have hp12_pref_r : p12 <+: (M r).reverse := by
          rcases hp12_r with ⟨t1, ht1⟩
          rcases hp23_l with ⟨t2, ht2⟩
          have hp_pref : p12 <+: p23 := by
            have h12 : p12 = (M j).reverse.take p12.length := by
              rw [← ht1, List.take_left]
            have h23 : p12 = p23.take p12.length := by
              conv_lhs => rw [h12, ← ht2]
              exact List.take_append_of_le_length (le_of_lt hlt)
            refine ⟨p23.drop p12.length, ?_⟩
            conv_lhs => arg 1; rw [h23]
            exact List.take_append_drop p12.length p23
          exact hp_pref.trans hp23_r
        have hch_jr : charAtBot (M j).reverse p12.length = charAtBot (M r).reverse p12.length :=
          charAtBot_eq_of_prefix_lt hlt
        have hch_ne : charAtBot (M i).reverse p12.length ≠ charAtBot (M r).reverse p12.length := by
          rw [← hch_jr]
          exact charAtBot_lcp_ne (fun h ↦ h1 (List.reverse_injective h))
        have hir_ne : M i ≠ M r := by
          intro hir
          exact hch_ne (by rw [hir])
        have hlcp : lcp (M i).reverse (M r).reverse = p12 :=
          lcp_eq_of_prefix_of_charAtBot_ne hp12_l hp12_pref_r hch_ne
        simp only [hir_ne, ↓reduceIte, hlcp, ← hch_jr]
        exact hij
      · have hp_eq : p12 = p23 := by
          rcases hp12_r with ⟨t1, ht1⟩
          rcases hp23_l with ⟨t2, ht2⟩
          have h12 : p12 = (M j).reverse.take p12.length := by rw [← ht1, List.take_left]
          have h23 : p23 = (M j).reverse.take p23.length := by rw [← ht2, List.take_left]
          rw [h12, h23, heq_len]
        have hkey_lt : listKey (ord p12.reverse) (charAtBot (M i).reverse p12.length) <
            listKey (ord p12.reverse) (charAtBot (M r).reverse p12.length) := by
          rw [hp_eq] at hij ⊢
          exact lt_trans hij hjr
        have hch_ne : charAtBot (M i).reverse p12.length ≠ charAtBot (M r).reverse p12.length := by
          intro hch
          exact ne_of_lt hkey_lt (congrArg (listKey (ord p12.reverse)) hch)
        have hir_ne : M i ≠ M r := fun hir ↦ hch_ne (by rw [hir])
        have hlcp : lcp (M i).reverse (M r).reverse = p12 :=
          lcp_eq_of_prefix_of_charAtBot_ne hp12_l (hp_eq ▸ hp23_r) hch_ne
        simp only [hir_ne, ↓reduceIte, hlcp]
        exact hkey_lt
      · have hp23_pref_i : p23 <+: (M i).reverse := by
          rcases hp12_r with ⟨t1, ht1⟩
          rcases hp23_l with ⟨t2, ht2⟩
          have hp_pref : p23 <+: p12 := by
            have h23 : p23 = (M j).reverse.take p23.length := by rw [← ht2, List.take_left]
            have h12 : p23 = p12.take p23.length := by
              conv_lhs => rw [h23, ← ht1]
              exact List.take_append_of_le_length (le_of_lt hgt)
            refine ⟨p12.drop p23.length, ?_⟩
            conv_lhs => arg 1; rw [h12]
            exact List.take_append_drop p23.length p12
          exact hp_pref.trans hp12_l
        have hch_ij : charAtBot (M i).reverse p23.length = charAtBot (M j).reverse p23.length :=
          charAtBot_eq_of_prefix_lt hgt
        have hch_ne : charAtBot (M i).reverse p23.length ≠ charAtBot (M r).reverse p23.length := by
          rw [hch_ij]
          exact charAtBot_lcp_ne (fun h ↦ h2 (List.reverse_injective h))
        have hir_ne : M i ≠ M r := fun hir ↦ hch_ne (by rw [hir])
        have hlcp : lcp (M i).reverse (M r).reverse = p23 :=
          lcp_eq_of_prefix_of_charAtBot_ne hp23_pref_i hp23_r hch_ne
        simp only [hir_ne, ↓reduceIte, hlcp, hch_ij]
        exact hjr

private theorem trieTotalLeBool_eq_true_iff {k : ℕ} (M : Fin k → List α)
    (ord : List α → List (WithBot α)) (i j : Fin k) :
    trieTotalLeBool M ord i j = true ↔ trieTotalLt M ord i j ∨ i = j := by
  unfold trieTotalLeBool trieTotalLt
  by_cases heq : M i = M j
  · simp [heq, le_iff_lt_or_eq]
  · simp only [heq, ↓reduceIte, decide_eq_true_eq, le_iff_lt_or_eq]
    constructor
    · rintro (hlt | hkey)
      · exact Or.inl hlt
      · have hch := listKey_injective _ hkey
        exact absurd hch (charAtBot_lcp_ne (fun h ↦ heq (List.reverse_injective h)))
    · rintro (hlt | rfl)
      · exact Or.inl hlt
      · exact absurd rfl heq

/-- Computable permutation of `Fin k` realizing the per-suffix character orderings `ord`. -/
@[expose] def realizePerm {k : ℕ} (M : Fin k → List α) (ord : List α → List (WithBot α)) :
    Equiv.Perm (Fin k) :=
  permOfOrderList
    ((List.finRange k).mergeSort fun i j ↦ trieTotalLeBool M ord i j)
    (List.mergeSort_perm _ _)

omit [LinearOrder α] in
private theorem charAtBot_reverse_eq_mdolChar {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    charAtBot (M p.1).reverse (rawSuffix M p).length = mdolChar M p := by
  have hlen : (rawSuffix M p).length = (M p.1).length - p.2.1 := rawSuffix_length M p
  unfold charAtBot
  by_cases hp0 : p.2.1 = 0
  · rw [mdolChar_zero M hp0]
    have hge : (M p.1).reverse.length ≤ (rawSuffix M p).length := by simp [hlen, hp0]
    rw [List.getElem?_eq_none hge]
  · rw [mdolChar_pos M (Nat.pos_of_ne_zero hp0)]
    have hlt : (rawSuffix M p).length < (M p.1).reverse.length := by
      have := p.2.2; simp [hlen]; omega
    rw [List.getElem?_eq_getElem hlt, List.getElem_reverse]
    have hidx : (M p.1).length - 1 - (rawSuffix M p).length = p.2.1 - 1 := by
      have := p.2.2; omega
    simp [hidx]

omit [LinearOrder α] in
private theorem reverse_rawSuffix_isPrefix {k : ℕ} (M : Fin k → List α) (p : SuffixPos M) :
    (rawSuffix M p).reverse <+: (M p.1).reverse := by
  refine ⟨((M p.1).take p.2.1).reverse, ?_⟩
  rw [rawSuffix_eq_drop, ← List.reverse_append, List.take_append_drop]

private theorem pairwise_idxOf_eq_expandParikh {β : Type*} [DecidableEq β]
    {I ord : List β} (hnd : ord.Nodup) (hsupp : ord.toFinset = I.toFinset)
    (hsort : I.Pairwise (fun a b ↦ ord.idxOf a ≤ ord.idxOf b)) :
    I = expandParikh (parikhVec I) ord := by
  have hperm : I.Perm (expandParikh (parikhVec I) ord) :=
    parikhVec_eq_iff_perm.mp (expandParikh_parikhVec (parikhVec I) ord hnd hsupp).symm
  have hsort_exp : (expandParikh (parikhVec I) ord).Pairwise
      (fun a b ↦ ord.idxOf a ≤ ord.idxOf b) := by
    have hgen : ∀ (l : List β), l.Pairwise (fun a b ↦ ord.idxOf a ≤ ord.idxOf b) →
        (l.flatMap fun c ↦ List.replicate (I.count c) c).Pairwise
          (fun a b ↦ ord.idxOf a ≤ ord.idxOf b) := by
      intro l hl
      induction l with
      | nil => simp
      | cons a l' ih =>
        rcases List.pairwise_cons.mp hl with ⟨ha_le, hl'⟩
        rw [List.flatMap_cons, List.pairwise_append]
        refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl), ih hl', ?_⟩
        intro x hx y hy
        have hxa : x = a := List.eq_of_mem_replicate hx
        subst hxa
        rcases List.mem_flatMap.mp hy with ⟨b, hb, hyb⟩
        rcases List.mem_replicate.mp hyb with ⟨_, hyb'⟩
        rw [hyb']
        exact ha_le b hb
    apply hgen ord
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.Nodup.idxOf_getElem hnd i hi, List.Nodup.idxOf_getElem hnd j hj]
    exact le_of_lt hij
  have hanti : ∀ x ∈ I, ∀ y ∈ I, ord.idxOf x ≤ ord.idxOf y → ord.idxOf y ≤ ord.idxOf x → x = y := by
    intro x hx y hy hxy hyx
    have hidx : ord.idxOf x = ord.idxOf y := le_antisymm hxy hyx
    have hx_ord : x ∈ ord := by
      rw [← List.mem_toFinset, hsupp, List.mem_toFinset]; exact hx
    have hy_ord : y ∈ ord := by
      rw [← List.mem_toFinset, hsupp, List.mem_toFinset]; exact hy
    have h1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hx_ord)
    have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem hy_ord)
    rw [← h1, ← h2]
    congr 1
  exact hperm.eq_of_pairwise (le := fun a b ↦ ord.idxOf a ≤ ord.idxOf b)
    (fun x y hx hy h1 h2 ↦ hanti x hx y (hperm.mem_iff.mpr hy) h1 h2) hsort hsort_exp

/-- **Exact Realizability Theorem**: Given any family `ord : List α → List (WithBot α)` specifying
a duplicate-free ordering of the distinct characters in each SAP-interval of `M`, the permutation
`π = realizePerm M ord` produces a multidollar BWT whose every SAP-interval equals the exact
grouped expansion `expandParikh (parikhVec (sapIntervalOf M w)) (ord w)`
(`Section 1`, `Section 3.1`, `main.tex:235, 388-392`). -/
theorem realizePerm_sapIntervalOf {k : ℕ} (M : Fin k → List α)
    (ord : List α → List (WithBot α)) (w : List α)
    (hnd : (ord w).Nodup) (hsupp : (ord w).toFinset = (sapIntervalOf M w).toFinset) :
    sapIntervalOf (M ∘ realizePerm M ord) w =
      expandParikh (parikhVec (sapIntervalOf M w)) (ord w) := by
  let π := realizePerm M ord
  have hperm := sapIntervalOf_perm_comp_perm M π w
  have hparikh : parikhVec (sapIntervalOf (M ∘ π) w) = parikhVec (sapIntervalOf M w) :=
    parikhVec_eq_iff_perm.mpr hperm
  have hfin : (sapIntervalOf (M ∘ π) w).toFinset = (sapIntervalOf M w).toFinset := by
    ext x; simp [hperm.mem_iff]
  rw [← hparikh]
  apply pairwise_idxOf_eq_expandParikh hnd (hsupp.trans hfin.symm)
  -- Show `sapIntervalOf (M ∘ π) w` is sorted by `(ord w).idxOf`.
  have hlist_sort : ((List.finRange k).mergeSort fun i j ↦ trieTotalLeBool M ord i j).Pairwise
      (fun i j ↦ trieTotalLt M ord i j ∨ i = j) := by
    have hp := List.pairwise_mergeSort (l := List.finRange k)
      (le := fun i j ↦ trieTotalLeBool M ord i j)
      (by
        intro a b c hab hbc
        rw [trieTotalLeBool_eq_true_iff] at hab hbc ⊢
        rcases hab with hab | rfl
        · rcases hbc with hbc | rfl
          · exact Or.inl (trieTotalLt_trans M ord hab hbc)
          · exact Or.inl hab
        · exact hbc)
      (by
        intro a b
        rw [Bool.or_eq_true, trieTotalLeBool_eq_true_iff, trieTotalLeBool_eq_true_iff]
        rcases trieTotalLt_trichotomous M ord a b with hlt | rfl | hgt
        · exact Or.inl (Or.inl hlt)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr (Or.inl hgt))
    exact hp.imp fun h ↦ (trieTotalLeBool_eq_true_iff M ord _ _).mp h
  have hπ_lt : ∀ i j : Fin k, i < j → trieTotalLt M ord (π i) (π j) := by
    intro i j hij
    have hi : i.1 < ((List.finRange k).mergeSort fun a b ↦ trieTotalLeBool M ord a b).length := by
      rw [(List.mergeSort_perm _ _).length_eq, List.length_finRange]; exact i.2
    have hj : j.1 < ((List.finRange k).mergeSort fun a b ↦ trieTotalLeBool M ord a b).length := by
      rw [(List.mergeSort_perm _ _).length_eq, List.length_finRange]; exact j.2
    have hdisj := List.pairwise_iff_getElem.mp hlist_sort i.1 j.1 hi hj hij
    have hpi : π i = ((List.finRange k).mergeSort fun a b ↦ trieTotalLeBool M ord a b)[i.1] := rfl
    have hpj : π j = ((List.finRange k).mergeSort fun a b ↦ trieTotalLeBool M ord a b)[j.1] := rfl
    rw [← hpi, ← hpj] at hdisj
    rcases hdisj with hlt | heq
    · exact hlt
    · exact absurd (π.injective heq) (ne_of_lt hij)
  unfold sapIntervalOf suffixGroup
  rw [List.pairwise_map]
  have hpw := (sortedSuffixList_pairwise_lt (M ∘ π)).filter
    (fun p ↦ decide (rawSuffix (M ∘ π) p = w))
  refine List.Pairwise.imp_of_mem ?_ hpw
  intro p q hp hq hlt
  have hrawp : rawSuffix (M ∘ π) p = w := of_decide_eq_true (List.mem_filter.mp hp).2
  have hrawq : rawSuffix (M ∘ π) q = w := of_decide_eq_true (List.mem_filter.mp hq).2
  rw [termSuffix_lt_iff] at hlt
  have hij : p.1 < q.1 := by
    rcases hlt with hlt_raw | ⟨_, hij⟩
    · exact absurd (hrawp.trans hrawq.symm) (ne_of_lt hlt_raw)
    · exact hij
  by_cases hch_eq : mdolChar (M ∘ π) p = mdolChar (M ∘ π) q
  · exact le_of_eq (congrArg (ord w).idxOf hch_eq)
  · have htrie := hπ_lt p.1 q.1 hij
    have hrawp' : rawSuffix M ⟨π p.1, p.2⟩ = w := hrawp
    have hrawq' : rawSuffix M ⟨π q.1, q.2⟩ = w := hrawq
    have hcp : charAtBot (M (π p.1)).reverse w.length = mdolChar (M ∘ π) p := by
      have h := charAtBot_reverse_eq_mdolChar M ⟨π p.1, p.2⟩
      rw [hrawp'] at h
      exact h
    have hcq : charAtBot (M (π q.1)).reverse w.length = mdolChar (M ∘ π) q := by
      have h := charAtBot_reverse_eq_mdolChar M ⟨π q.1, q.2⟩
      rw [hrawq'] at h
      exact h
    have hMne : M (π p.1) ≠ M (π q.1) := by
      intro hMeq
      apply hch_eq
      rw [← hcp, ← hcq, hMeq]
    have hlcp : lcp (M (π p.1)).reverse (M (π q.1)).reverse = w.reverse := by
      apply lcp_eq_of_prefix_of_charAtBot_ne
      · have h := reverse_rawSuffix_isPrefix M ⟨π p.1, p.2⟩
        rw [hrawp'] at h
        exact h
      · have h := reverse_rawSuffix_isPrefix M ⟨π q.1, q.2⟩
        rw [hrawq'] at h
        exact h
      · simpa [hcp, hcq] using hch_eq
    unfold trieTotalLt at htrie
    simp only [hMne, ↓reduceIte, hlcp, List.reverse_reverse, List.length_reverse, hcp, hcq] at htrie
    unfold listKey at htrie
    rcases Prod.Lex.lt_iff.mp htrie with hlt_idx | ⟨heq_idx, _⟩
    · exact le_of_lt hlt_idx
    · exact le_of_eq heq_idx

/-- Convenience corollary: realizing any tuple ordering on the full `mdolBWT`. -/
theorem realizePerm_mdolBWT {k : ℕ} (M : Fin k → List α)
    (ord : List α → List (WithBot α))
    (hnd : ∀ w ∈ distinctSuffixes M, (ord w).Nodup)
    (hsupp : ∀ w ∈ distinctSuffixes M, (ord w).toFinset = (sapIntervalOf M w).toFinset) :
    mdolBWT (M ∘ realizePerm M ord) =
      ((distinctSuffixes M).map fun w ↦
        expandParikh (parikhVec (sapIntervalOf M w)) (ord w)).flatten := by
  rw [← sapIntervals_flatten, sapIntervals_eq_map_sapIntervalOf, distinctSuffixes_comp_perm]
  congr 1
  apply List.map_congr_left
  intro w hw
  exact realizePerm_sapIntervalOf M ord w (hnd w hw) (hsupp w hw)

end TupleRealizability

end Papers.arxiv_2212_01156
