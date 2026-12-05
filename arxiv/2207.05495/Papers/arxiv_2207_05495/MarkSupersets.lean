module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Szykuła, Adam Zyzik, "An Improved
   Algorithm for Finding the Shortest Synchronizing Words", arXiv:2207.05495,
   https://arxiv.org/abs/2207.05495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Nodup

/-! # Subset and Superset Checking (`MarkSupersets`, Algorithm 2)

Formalizes the recursive superset-marking procedure `MarkSupersets` (Algorithm 2,
`main.tex:370-387`), its strict variant `MarkProperSupersets`, the complementation-based
implementations of `MarkSubsets` and `MarkProperSubsets` (`main.tex:389-391`), lexicographic
characteristic-vector sorting and prefix splitting (`main.tex:362-366`), and the extremal-set
self-reduction operations used in BFS and IBFS (`main.tex:294-296, 321-332`).
-/

public section

namespace Papers.arxiv_2207_05495

section LexOrder

variable {n : ℕ}

/-- Lexicographic strict order on characteristic vectors of subsets of `Fin n`
(`main.tex:362, 365`). `s` precedes `t` iff at the first coordinate `i` where they differ,
`i ∉ s` and `i ∈ t`. -/
def lexLt (s t : Finset (Fin n)) : Prop :=
  ∃ i : Fin n, (∀ j : Fin n, j < i → (j ∈ s ↔ j ∈ t)) ∧ i ∉ s ∧ i ∈ t

/-- Auxiliary recursive boolean lexicographic comparison starting at coordinate `d`. -/
@[expose] def lexLtFrom (d : ℕ) (s t : Finset (Fin n)) : Bool :=
  if hd : d < n then
    if decide ((⟨d, hd⟩ : Fin n) ∈ s) == decide ((⟨d, hd⟩ : Fin n) ∈ t) then
      lexLtFrom (d + 1) s t
    else
      decide ((⟨d, hd⟩ : Fin n) ∉ s) && decide ((⟨d, hd⟩ : Fin n) ∈ t)
  else
    false
termination_by n - d

/-- Computable boolean decision procedure for `lexLt`. -/
@[expose] def lexLtBool (s t : Finset (Fin n)) : Bool :=
  lexLtFrom 0 s t

private theorem lexLtFrom_eq_true_iff (d : ℕ) (s t : Finset (Fin n)) :
    lexLtFrom d s t = true ↔
      ∃ i : Fin n, d ≤ i.val ∧ (∀ j : Fin n, d ≤ j.val → j < i → (j ∈ s ↔ j ∈ t)) ∧
        i ∉ s ∧ i ∈ t := by
  unfold lexLtFrom
  by_cases hd : d < n
  · simp only [hd, ↓reduceDIte]
    cases hEq : (decide ((⟨d, hd⟩ : Fin n) ∈ s) == decide ((⟨d, hd⟩ : Fin n) ∈ t)) with
    | true =>
      simp only [↓reduceIte]
      have hiff : (⟨d, hd⟩ : Fin n) ∈ s ↔ (⟨d, hd⟩ : Fin n) ∈ t := by
        simpa using hEq
      rw [lexLtFrom_eq_true_iff (d + 1) s t]
      constructor
      · rintro ⟨i, hi, hagree, hns, ht⟩
        refine ⟨i, by omega, ?_, hns, ht⟩
        intro j hjd hji
        by_cases hjeq : j.val = d
        · have hj : j = ⟨d, hd⟩ := Fin.ext hjeq
          simpa [hj] using hiff
        · exact hagree j (by omega) hji
      · rintro ⟨i, hi, hagree, hns, ht⟩
        have hine : i.val ≠ d := by
          intro hEqVal
          have hi' : i = ⟨d, hd⟩ := Fin.ext hEqVal
          rw [hi'] at hns ht
          exact hns (hiff.mpr ht)
        exact ⟨i, by omega, fun j hjd hji ↦ hagree j (by omega) hji, hns, ht⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        have hns : (⟨d, hd⟩ : Fin n) ∉ s := by simpa using (Bool.and_eq_true_iff.mp h).1
        have ht : (⟨d, hd⟩ : Fin n) ∈ t := by simpa using (Bool.and_eq_true_iff.mp h).2
        exact ⟨⟨d, hd⟩, le_rfl,
          fun j hjd hji ↦ False.elim (not_lt_of_ge hjd hji), hns, ht⟩
      · rintro ⟨i, hi, hagree, hns, ht⟩
        have hne : ¬ ((⟨d, hd⟩ : Fin n) ∈ s ↔ (⟨d, hd⟩ : Fin n) ∈ t) := by
          simpa using hEq
        have hieq : i.val = d := by
          by_contra hneVal
          have hlt : (⟨d, hd⟩ : Fin n) < i := Fin.mk_lt_mk.mpr (by omega)
          exact hne (hagree ⟨d, hd⟩ le_rfl hlt)
        have hi' : i = ⟨d, hd⟩ := Fin.ext hieq
        rw [hi'] at hns ht
        simp [hns, ht]
  · simp only [hd, ↓reduceDIte, Bool.false_eq_true, false_iff]
    rintro ⟨i, hi, _⟩
    exact hd (lt_of_le_of_lt hi i.isLt)
termination_by n - d

/-- `lexLtBool s t = true` iff `lexLt s t`. -/
theorem lexLtBool_eq_true_iff (s t : Finset (Fin n)) : lexLtBool s t = true ↔ lexLt s t := by
  rw [lexLtBool, lexLtFrom_eq_true_iff]
  simp [lexLt]

/-- `lexLt` is irreflexive. -/
theorem lexLt_irrefl (s : Finset (Fin n)) : ¬ lexLt s s := by
  rintro ⟨i, _, hns, hs⟩
  exact hns hs

/-- `lexLt` is asymmetric. -/
theorem lexLt_asymm {s t : Finset (Fin n)} (h : lexLt s t) : ¬ lexLt t s := by
  rintro ⟨j, htj, hnt, hs⟩
  rcases h with ⟨i, hsi, hns, ht⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hns ((htj i hij).mp ht)
  · exact hns hs
  · exact hnt ((hsi j hji).mp hs)

/-- `lexLt` is transitive. -/
theorem lexLt_trans {s t u : Finset (Fin n)} (hst : lexLt s t) (htu : lexLt t u) :
    lexLt s u := by
  rcases hst with ⟨i, hsi, hns, ht⟩
  rcases htu with ⟨j, htj, hnt, hu⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · refine ⟨i, ?_, hns, (htj i hij).mp ht⟩
    intro k hki
    exact (hsi k hki).trans (htj k (lt_trans hki hij))
  · exact False.elim (hnt ht)
  · refine ⟨j, ?_, ?_, hu⟩
    · intro k hkj
      exact (hsi k (lt_trans hkj hji)).trans (htj k hkj)
    · intro hjs
      exact hnt ((hsi j hji).mp hjs)

/-- `lexLt` is trichotomous on `Finset (Fin n)`. -/
theorem lexLt_trichotomous (s t : Finset (Fin n)) : lexLt s t ∨ s = t ∨ lexLt t s := by
  by_cases hEq : s = t
  · exact Or.inr (Or.inl hEq)
  · have hdiff : (Finset.univ.filter fun i : Fin n ↦ ¬ (i ∈ s ↔ i ∈ t)).Nonempty := by
      by_contra hEmpty
      rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
      apply hEq
      ext i
      have hni : i ∉ Finset.univ.filter (fun j : Fin n ↦ ¬ (j ∈ s ↔ j ∈ t)) := by
        simp [hEmpty]
      simpa using hni
    let i := (Finset.univ.filter fun j : Fin n ↦ ¬ (j ∈ s ↔ j ∈ t)).min' hdiff
    have hiMem : i ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j ∈ s ↔ j ∈ t)) :=
      Finset.min'_mem _ hdiff
    have hiDiff : ¬ (i ∈ s ↔ i ∈ t) := (Finset.mem_filter.mp hiMem).2
    have hbelow : ∀ j : Fin n, j < i → (j ∈ s ↔ j ∈ t) := by
      intro j hji
      by_contra hjDiff
      have hjMem : j ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ (k ∈ s ↔ k ∈ t)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjDiff⟩
      exact not_le_of_gt hji (Finset.min'_le _ j hjMem)
    by_cases his : i ∈ s
    · have hit : i ∉ t := fun hit ↦ hiDiff ⟨fun _ ↦ hit, fun _ ↦ his⟩
      exact Or.inr (Or.inr ⟨i, fun j hji ↦ (hbelow j hji).symm, hit, his⟩)
    · have hit : i ∈ t := by
        by_contra hnit
        exact hiDiff ⟨fun h ↦ False.elim (his h), fun h ↦ False.elim (hnit h)⟩
      exact Or.inl ⟨i, hbelow, his, hit⟩

/-- Ordered insertion with deduplication into a lexicographically sorted list. -/
@[expose] def lexInsert (s : Finset (Fin n)) : List (Finset (Fin n)) → List (Finset (Fin n))
  | [] => [s]
  | t :: ts =>
    if lexLtBool s t then
      s :: t :: ts
    else if s = t then
      t :: ts
    else
      t :: lexInsert s ts

/-- Lexicographic sort with duplicate removal (`main.tex:324, 331, 365`). -/
@[expose] def lexSortDedup (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  L.foldr lexInsert []

private theorem mem_lexInsert (s x : Finset (Fin n)) (L : List (Finset (Fin n))) :
    x ∈ lexInsert s L ↔ x = s ∨ x ∈ L := by
  induction L with
  | nil => simp [lexInsert]
  | cons t ts ih =>
    unfold lexInsert
    split_ifs with hlt hEq
    · simp
    · subst hEq
      simp
    · simp [ih, or_left_comm]

private theorem lexInsert_pairwise (s : Finset (Fin n)) {L : List (Finset (Fin n))}
    (hL : L.Pairwise lexLt) : (lexInsert s L).Pairwise lexLt := by
  induction L with
  | nil => simp [lexInsert]
  | cons t ts ih =>
    rw [List.pairwise_cons] at hL
    unfold lexInsert
    split_ifs with hlt hEq
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hL⟩
      intro x hx
      have hst : lexLt s t := (lexLtBool_eq_true_iff s t).mp hlt
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hst
      · exact lexLt_trans hst (hL.1 x hx')
    · exact List.pairwise_cons.mpr hL
    · rw [List.pairwise_cons]
      refine ⟨?_, ih hL.2⟩
      intro x hx
      rcases (mem_lexInsert s x ts).mp hx with hxEq | hx'
      · rw [hxEq]
        rcases lexLt_trichotomous s t with hst | hstEq | hts
        · exact False.elim (hlt ((lexLtBool_eq_true_iff s t).mpr hst))
        · exact False.elim (hEq hstEq)
        · exact hts
      · exact hL.1 x hx'

/-- `lexSortDedup L` is strictly lexicographically sorted. -/
theorem lexSortDedup_pairwise (L : List (Finset (Fin n))) : (lexSortDedup L).Pairwise lexLt := by
  induction L with
  | nil => simp [lexSortDedup]
  | cons s ss ih =>
    exact lexInsert_pairwise s ih

/-- `lexSortDedup L` contains exactly the same elements as `L`. -/
@[simp] theorem mem_lexSortDedup {L : List (Finset (Fin n))} {s : Finset (Fin n)} :
    s ∈ lexSortDedup L ↔ s ∈ L := by
  induction L with
  | nil => simp [lexSortDedup]
  | cons x xs ih =>
    simp only [lexSortDedup, List.foldr_cons, mem_lexInsert, List.mem_cons]
    exact or_congr_right ih

/-- `lexSortDedup L` has no duplicate elements. -/
theorem lexSortDedup_nodup (L : List (Finset (Fin n))) : (lexSortDedup L).Nodup :=
  (lexSortDedup_pairwise L).imp fun {a b} h (hEq : a = b) ↦ lexLt_irrefl b (hEq ▸ h)

end LexOrder

section PrefixSplit

variable {n : ℕ}

/-- All subsets in `A` agree on every coordinate strictly below `d` (`main.tex:363-366`). -/
def AgreeBelow (d : ℕ) (A : List (Finset (Fin n))) : Prop :=
  ∀ s ∈ A, ∀ t ∈ A, ∀ i : Fin n, i.val < d → (i ∈ s ↔ i ∈ t)

/-- Prefix agreement at depth `0` holds vacuously for every list. -/
theorem agreeBelow_zero (A : List (Finset (Fin n))) : AgreeBelow 0 A := by
  intro _ _ _ _ i hi
  exact False.elim (Nat.not_lt_zero i.val hi)

/-- A strictly sorted list of subsets agreeing on all `n` coordinates has length at most `1`. -/
theorem length_le_one_of_agreeBelow_top {A : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) (hAgree : AgreeBelow n A) : A.length ≤ 1 := by
  cases A with
  | nil => simp
  | cons s rest =>
    cases rest with
    | nil => simp
    | cons t ts =>
      have hst : lexLt s t := (List.pairwise_cons.mp hPair).1 t (List.mem_cons_self ..)
      have hEq : s = t := by
        ext i
        exact hAgree s (List.mem_cons_self ..) t (List.mem_cons_of_mem _ (List.mem_cons_self ..))
          i i.isLt
      exact False.elim (lexLt_irrefl t (hEq ▸ hst))

private theorem mem_takeWhile_true {α : Type*} {p : α → Bool} {L : List α} {x : α}
    (hx : x ∈ L.takeWhile p) : p x = true := by
  induction L with
  | nil => simp at hx
  | cons y ys ih =>
    cases hy : p y
    · simp [List.takeWhile, hy] at hx
    · simp only [List.takeWhile, hy, List.mem_cons] at hx
      rcases hx with rfl | hxs
      · exact hy
      · exact ih hxs

/-- **Contiguous bit-splitting property (`main.tex:366, 379`)**: for a strictly lexicographically
sorted list `A` whose elements agree on bits `< d`, taking the prefix `A₀` of elements without
bit `d` via `List.span` partitions `A = A₀ ++ A₁` into all `0`-bit elements followed by all
`1`-bit elements, preserving strict sorting and advancing prefix agreement to `d + 1`. -/
theorem span_bit_spec {d : ℕ} (hd : d < n) {A : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) (hAgree : AgreeBelow d A) :
    let split := A.span fun s ↦ decide (⟨d, hd⟩ ∉ s)
    A = split.1 ++ split.2 ∧
      (∀ s ∈ split.1, (⟨d, hd⟩ : Fin n) ∉ s) ∧
      (∀ s ∈ split.2, (⟨d, hd⟩ : Fin n) ∈ s) ∧
      split.1.Pairwise lexLt ∧
      split.2.Pairwise lexLt ∧
      AgreeBelow (d + 1) split.1 ∧
      AgreeBelow (d + 1) split.2 := by
  dsimp only
  let p : Finset (Fin n) → Bool := fun s ↦ decide (⟨d, hd⟩ ∉ s)
  have hApp : (A.span p).1 ++ (A.span p).2 = A := by
    rw [List.span_eq_takeWhile_dropWhile]
    exact List.takeWhile_append_dropWhile
  have hZero : ∀ s ∈ (A.span p).1, (⟨d, hd⟩ : Fin n) ∉ s := by
    intro s hs
    rw [List.span_eq_takeWhile_dropWhile] at hs
    have hpred : p s = true := mem_takeWhile_true hs
    simpa [p] using hpred
  have hOne : ∀ s ∈ (A.span p).2, (⟨d, hd⟩ : Fin n) ∈ s := by
    intro s hs
    cases hdrop : (A.span p).2 with
    | nil =>
      rw [hdrop] at hs
      simp at hs
    | cons head tail =>
      have hDropEq : A.dropWhile p = head :: tail := by
        simpa [List.span_eq_takeWhile_dropWhile] using hdrop
      have hHeadOne : (⟨d, hd⟩ : Fin n) ∈ head := by
        have hfalse : p head = false := by
          have h := List.head_dropWhile_not (p := p) (l := A) (by simp [hDropEq])
          simpa [hDropEq] using h
        simpa [p] using hfalse
      rw [hdrop] at hs
      rcases List.mem_cons.mp hs with rfl | htail
      · exact hHeadOne
      · have hPair2 : (head :: tail).Pairwise lexLt := by
          rw [← hdrop]
          exact (List.pairwise_append.mp (hApp.symm ▸ hPair)).2.1
        have hlt : lexLt head s := (List.pairwise_cons.mp hPair2).1 s htail
        by_contra hns
        have hHeadMem : head ∈ A := by
          rw [← hApp, hdrop]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        have hsMem : s ∈ A := by
          rw [← hApp, hdrop]
          exact List.mem_append_right _ (List.mem_cons_of_mem _ htail)
        have hltRev : lexLt s head :=
          ⟨⟨d, hd⟩, fun j hj ↦ hAgree s hsMem head hHeadMem j hj, hns, hHeadOne⟩
        exact lexLt_asymm hlt hltRev
  have hPairBoth := List.pairwise_append.mp (hApp.symm ▸ hPair)
  refine ⟨hApp.symm, hZero, hOne, hPairBoth.1, hPairBoth.2.1, ?_, ?_⟩
  · intro s hs t ht i hi
    by_cases hid : i.val = d
    · have hi' : i = ⟨d, hd⟩ := Fin.ext hid
      rw [hi']
      exact ⟨fun h ↦ False.elim (hZero s hs h), fun h ↦ False.elim (hZero t ht h)⟩
    · exact hAgree s (hApp ▸ List.mem_append_left _ hs)
        t (hApp ▸ List.mem_append_left _ ht) i (by omega)
  · intro s hs t ht i hi
    by_cases hid : i.val = d
    · have hi' : i = ⟨d, hd⟩ := Fin.ext hid
      rw [hi']
      exact ⟨fun _ ↦ hOne t ht, fun _ ↦ hOne s hs⟩
    · exact hAgree s (hApp ▸ List.mem_append_right _ hs)
        t (hApp ▸ List.mem_append_right _ ht) i (by omega)

end PrefixSplit

section MarkSupersetsAlg

variable {n : ℕ}

/-- Decidable containment relation parameterizing `MarkSupersets` (`strict = false`, `a ⊆ b`) and
`MarkProperSupersets` (`strict = true`, `a ⊂ b`) (`main.tex:302, 391`). -/
@[expose] def containmentRel (strict : Bool) (a b : Finset (Fin n)) : Prop :=
  if strict then a ⊂ b else a ⊆ b

/-- Boolean check for `containmentRel`. -/
@[expose] def containmentCheck (strict : Bool) (a b : Finset (Fin n)) : Bool :=
  if strict then decide (a ⊂ b) else decide (a ⊆ b)

private theorem containmentCheck_eq_true_iff (strict : Bool) (a b : Finset (Fin n)) :
    containmentCheck strict a b = true ↔ containmentRel strict a b := by
  cases strict <;> simp [containmentCheck, containmentRel]

private theorem not_containmentRel_of_mem_not_mem (strict : Bool) {a b : Finset (Fin n)}
    {i : Fin n} (ha : i ∈ a) (hb : i ∉ b) : ¬ containmentRel strict a b := by
  cases strict with
  | false =>
    intro hsub
    exact hb (hsub ha)
  | true =>
    intro hssub
    exact hb (hssub.1 ha)

/-- Recursive core of **Algorithm 2** (`MarkSupersets` / `MarkProperSupersets`,
`main.tex:370-387, 391`). Returns `(kept, marked)` where `marked` collects all elements of `B`
that are (proper) supersets of some element of `A`, and `kept ++ marked` is a permutation of `B`.
-/
@[expose] def markRelAux (strict : Bool) (minSize : ℕ)
    (A B : List (Finset (Fin n))) (d : ℕ) :
    List (Finset (Fin n)) × List (Finset (Fin n)) :=
  if hbase : A.length < minSize ∨ ¬ d < n then
    let kept := B.filter fun b ↦ !(A.any fun a ↦ containmentCheck strict a b)
    let marked := B.filter fun b ↦ A.any fun a ↦ containmentCheck strict a b
    (kept, marked)
  else
    have hd : d < n := Nat.lt_of_not_le (by omega)
    let split := A.span fun a ↦ decide (⟨d, hd⟩ ∉ a)
    let res0 := markRelAux strict minSize split.1 B (d + 1)
    let partB := res0.1.partition fun b ↦ decide (⟨d, hd⟩ ∉ b)
    let res1 := markRelAux strict minSize split.2 partB.2 (d + 1)
    (partB.1 ++ res1.1, res0.2 ++ res1.2)
termination_by n - d

/-- **Algorithm 2 (`MarkSupersets`, `main.tex:370-387`)**: splits `B` into `(kept, marked)` where
`marked` consists of all sets in `B` that are supersets of some set in `A`. -/
@[expose] def markSupersets (minSize : ℕ) (A B : List (Finset (Fin n))) :
    List (Finset (Fin n)) × List (Finset (Fin n)) :=
  markRelAux false minSize A B 0

/-- **Strict variant `MarkProperSupersets` (`main.tex:302, 391`)**: splits `B` into
`(kept, marked)` where `marked` consists of all sets in `B` that are proper supersets of some
set in `A`. -/
@[expose] def markProperSupersets (minSize : ℕ) (A B : List (Finset (Fin n))) :
    List (Finset (Fin n)) × List (Finset (Fin n)) :=
  markRelAux true minSize A B 0

private theorem perm_filter_not_append_filter {α : Type*} (p : α → Bool) (L : List α) :
    (L.filter (fun x ↦ !p x) ++ L.filter p).Perm L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x
    · simp only [List.filter_cons, hx, Bool.not_false, ↓reduceIte, Bool.false_eq_true,
        List.cons_append]
      exact ih.cons x
    · simp only [List.filter_cons, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact List.perm_middle.trans (ih.cons x)

private theorem perm_partition {α : Type*} (p : α → Bool) (L : List α) :
    ((L.partition p).1 ++ (L.partition p).2).Perm L := by
  rw [List.partition_eq_filter_filter]
  exact List.perm_append_comm.trans (perm_filter_not_append_filter p L)

/-- **In-place swap / permutation invariant of Algorithm 2 (`main.tex:361, 377`)**: `kept ++ marked`
is a permutation of `B`. -/
theorem markRelAux_perm (strict : Bool) (minSize : ℕ)
    (A B : List (Finset (Fin n))) (d : ℕ) :
    ((markRelAux strict minSize A B d).1 ++ (markRelAux strict minSize A B d).2).Perm B := by
  unfold markRelAux
  split_ifs with hbase
  · exact perm_filter_not_append_filter _ B
  · have hd : d < n := Nat.lt_of_not_le (by omega)
    let split := A.span fun a ↦ decide (⟨d, hd⟩ ∉ a)
    let res0 := markRelAux strict minSize split.1 B (d + 1)
    let partB := res0.1.partition fun b ↦ decide (⟨d, hd⟩ ∉ b)
    let res1 := markRelAux strict minSize split.2 partB.2 (d + 1)
    have h0 : (res0.1 ++ res0.2).Perm B := markRelAux_perm strict minSize split.1 B (d + 1)
    have h1 : (res1.1 ++ res1.2).Perm partB.2 :=
      markRelAux_perm strict minSize split.2 partB.2 (d + 1)
    have hp : (partB.1 ++ partB.2).Perm res0.1 := perm_partition _ res0.1
    change ((partB.1 ++ res1.1) ++ (res0.2 ++ res1.2)).Perm B
    have hstep1 : ((partB.1 ++ res1.1) ++ (res0.2 ++ res1.2)).Perm
        (partB.1 ++ ((res1.1 ++ res1.2) ++ res0.2)) := by
      have ha : (partB.1 ++ res1.1) ++ (res0.2 ++ res1.2) =
          partB.1 ++ (res1.1 ++ (res0.2 ++ res1.2)) := by
        simp [List.append_assoc]
      have hb : partB.1 ++ ((res1.1 ++ res1.2) ++ res0.2) =
          partB.1 ++ (res1.1 ++ (res1.2 ++ res0.2)) := by
        simp [List.append_assoc]
      rw [ha, hb]
      exact List.Perm.append_left partB.1 (List.Perm.append_left res1.1 List.perm_append_comm)
    have hstep2 : (partB.1 ++ ((res1.1 ++ res1.2) ++ res0.2)).Perm
        ((partB.1 ++ partB.2) ++ res0.2) := by
      have hc : (partB.1 ++ partB.2) ++ res0.2 = partB.1 ++ (partB.2 ++ res0.2) :=
        List.append_assoc ..
      rw [hc]
      exact List.Perm.append_left partB.1 (List.Perm.append_right res0.2 h1)
    exact hstep1.trans (hstep2.trans ((List.Perm.append_right res0.2 hp).trans h0))
termination_by n - d

/-- Exact recursive correctness specification for `markRelAux` under sortedness and prefix
agreement. -/
theorem markRelAux_spec (strict : Bool) (minSize : ℕ)
    {A B : List (Finset (Fin n))} {d : ℕ}
    (hPair : A.Pairwise lexLt) (hAgree : AgreeBelow d A) :
    (∀ b, b ∈ (markRelAux strict minSize A B d).1 ↔
      b ∈ B ∧ ¬ ∃ a ∈ A, containmentRel strict a b) ∧
    (∀ b, b ∈ (markRelAux strict minSize A B d).2 ↔
      b ∈ B ∧ ∃ a ∈ A, containmentRel strict a b) := by
  unfold markRelAux
  split_ifs with hbase
  · constructor
    · intro b
      simp [List.mem_filter, containmentCheck_eq_true_iff]
    · intro b
      simp [List.mem_filter, containmentCheck_eq_true_iff]
  · have hd : d < n := Nat.lt_of_not_le (by omega)
    have hsp := span_bit_spec hd hPair hAgree
    rcases hsp with ⟨hApp, _hZero, hOne, hPair0, hPair1, hAgree0, hAgree1⟩
    let split := A.span fun a ↦ decide (⟨d, hd⟩ ∉ a)
    let res0 := markRelAux strict minSize split.1 B (d + 1)
    let partB := res0.1.partition fun b ↦ decide (⟨d, hd⟩ ∉ b)
    let res1 := markRelAux strict minSize split.2 partB.2 (d + 1)
    have ih0 := markRelAux_spec strict minSize (B := B) hPair0 hAgree0
    have ih1 := markRelAux_spec strict minSize (B := partB.2) hPair1 hAgree1
    have hPart1 : ∀ b, b ∈ partB.1 ↔ b ∈ res0.1 ∧ (⟨d, hd⟩ : Fin n) ∉ b := by
      intro b
      simp [partB, List.partition_eq_filter_filter]
    have hPart2 : ∀ b, b ∈ partB.2 ↔ b ∈ res0.1 ∧ (⟨d, hd⟩ : Fin n) ∈ b := by
      intro b
      simp [partB, List.partition_eq_filter_filter]
    have hMemA : ∀ a, a ∈ A ↔ a ∈ split.1 ∨ a ∈ split.2 := by
      intro a
      conv_lhs => rw [hApp]
      exact List.mem_append
    change (∀ b, b ∈ partB.1 ++ res1.1 ↔ b ∈ B ∧ ¬ ∃ a ∈ A, containmentRel strict a b) ∧
      (∀ b, b ∈ res0.2 ++ res1.2 ↔ b ∈ B ∧ ∃ a ∈ A, containmentRel strict a b)
    constructor
    · intro b
      rw [List.mem_append, hPart1, ih1.1, hPart2, ih0.1]
      constructor
      · rintro (⟨⟨hbB, hno0⟩, hnb⟩ | ⟨⟨⟨hbB, hno0⟩, _hb1⟩, hno1⟩)
        · refine ⟨hbB, ?_⟩
          rintro ⟨a, haA, hrel⟩
          rcases (hMemA a).mp haA with ha0 | ha1
          · exact hno0 ⟨a, ha0, hrel⟩
          · exact not_containmentRel_of_mem_not_mem strict (hOne a ha1) hnb hrel
        · refine ⟨hbB, ?_⟩
          rintro ⟨a, haA, hrel⟩
          rcases (hMemA a).mp haA with ha0 | ha1
          · exact hno0 ⟨a, ha0, hrel⟩
          · exact hno1 ⟨a, ha1, hrel⟩
      · rintro ⟨hbB, hnoA⟩
        have hno0 : ¬ ∃ a ∈ split.1, containmentRel strict a b := fun ⟨a, ha, hr⟩ ↦
          hnoA ⟨a, (hMemA a).mpr (Or.inl ha), hr⟩
        have hno1 : ¬ ∃ a ∈ split.2, containmentRel strict a b := fun ⟨a, ha, hr⟩ ↦
          hnoA ⟨a, (hMemA a).mpr (Or.inr ha), hr⟩
        by_cases hbd : (⟨d, hd⟩ : Fin n) ∈ b
        · exact Or.inr ⟨⟨⟨hbB, hno0⟩, hbd⟩, hno1⟩
        · exact Or.inl ⟨⟨hbB, hno0⟩, hbd⟩
    · intro b
      rw [List.mem_append, ih0.2, ih1.2, hPart2, ih0.1]
      constructor
      · rintro (⟨hbB, ⟨a, ha0, hrel⟩⟩ | ⟨⟨⟨hbB, _⟩, _⟩, ⟨a, ha1, hrel⟩⟩)
        · exact ⟨hbB, a, (hMemA a).mpr (Or.inl ha0), hrel⟩
        · exact ⟨hbB, a, (hMemA a).mpr (Or.inr ha1), hrel⟩
      · rintro ⟨hbB, a, haA, hrel⟩
        by_cases hex0 : ∃ a₀ ∈ split.1, containmentRel strict a₀ b
        · exact Or.inl ⟨hbB, hex0⟩
        · rcases (hMemA a).mp haA with ha0 | ha1
          · exact False.elim (hex0 ⟨a, ha0, hrel⟩)
          · have hbd : (⟨d, hd⟩ : Fin n) ∈ b := by
              by_contra hnb
              exact not_containmentRel_of_mem_not_mem strict (hOne a ha1) hnb hrel
            exact Or.inr ⟨⟨⟨hbB, hex0⟩, hbd⟩, a, ha1, hrel⟩
termination_by n - d

/-- For `minSize ≥ 2` and sorted `A` agreeing below `d`, the recursive branch always satisfies
`d < n` (the `d ≥ n` guard is never hit). -/
theorem depth_lt_of_ge_minSize {minSize d : ℕ} {A : List (Finset (Fin n))}
    (hmin : 2 ≤ minSize) (hPair : A.Pairwise lexLt) (hAgree : AgreeBelow d A)
    (hlen : minSize ≤ A.length) : d < n := by
  by_contra hge
  have hAgreeTop : AgreeBelow n A := fun s hs t ht i hi ↦
    hAgree s hs t ht i (lt_of_lt_of_le hi (Nat.le_of_not_lt hge))
  have hle1 := length_le_one_of_agreeBelow_top hPair hAgreeTop
  omega

/-- **Algorithm 2 permutation invariant (`main.tex:361, 377`)**: `markSupersets` preserves the
multiset of elements of `B`. -/
theorem markSupersets_perm (minSize : ℕ) (A B : List (Finset (Fin n))) :
    ((markSupersets minSize A B).1 ++ (markSupersets minSize A B).2).Perm B :=
  markRelAux_perm false minSize A B 0

/-- **Algorithm 2 correctness (kept elements, `main.tex:370-387`)**: when `A` is strictly
lexicographically sorted, `kept` contains precisely the sets in `B` that are not supersets of
any set in `A`. -/
theorem mem_markSupersets_kept_iff (minSize : ℕ) {A B : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) (b : Finset (Fin n)) :
    b ∈ (markSupersets minSize A B).1 ↔ b ∈ B ∧ ¬ ∃ a ∈ A, a ⊆ b := by
  simpa [markSupersets, containmentRel] using
    (markRelAux_spec false minSize (B := B) hPair (agreeBelow_zero A)).1 b

/-- **Algorithm 2 correctness (marked elements, `main.tex:370-387`)**: when `A` is strictly
lexicographically sorted, `marked` contains precisely the sets in `B` that are supersets of some
set in `A`. -/
theorem mem_markSupersets_marked_iff (minSize : ℕ) {A B : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) (b : Finset (Fin n)) :
    b ∈ (markSupersets minSize A B).2 ↔ b ∈ B ∧ ∃ a ∈ A, a ⊆ b := by
  simpa [markSupersets, containmentRel] using
    (markRelAux_spec false minSize (B := B) hPair (agreeBelow_zero A)).2 b

/-- **Meet condition via Algorithm 2 (`main.tex:346, 389`)**: `markSupersets` marks at least one
element of `B` iff there exist `a ∈ A` and `b ∈ B` with `a ⊆ b`. -/
theorem markSupersets_hasMarked_iff (minSize : ℕ) {A B : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) :
    (markSupersets minSize A B).2 ≠ [] ↔ ∃ a ∈ A, ∃ b ∈ B, a ⊆ b := by
  constructor
  · intro hne
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hne
    rcases (mem_markSupersets_marked_iff minSize hPair b).mp hb with ⟨hbB, a, haA, hsub⟩
    exact ⟨a, haA, b, hbB, hsub⟩
  · rintro ⟨a, haA, b, hbB, hsub⟩ hEmpty
    have hb : b ∈ (markSupersets minSize A B).2 :=
      (mem_markSupersets_marked_iff minSize hPair b).mpr ⟨hbB, a, haA, hsub⟩
    simp [hEmpty] at hb

/-- Permutation invariant of `markProperSupersets`. -/
theorem markProperSupersets_perm (minSize : ℕ) (A B : List (Finset (Fin n))) :
    ((markProperSupersets minSize A B).1 ++ (markProperSupersets minSize A B).2).Perm B :=
  markRelAux_perm true minSize A B 0

/-- **Correctness of `MarkProperSupersets` (kept elements, `main.tex:302, 391`)**. -/
theorem mem_markProperSupersets_kept_iff (minSize : ℕ) {A B : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) (b : Finset (Fin n)) :
    b ∈ (markProperSupersets minSize A B).1 ↔ b ∈ B ∧ ¬ ∃ a ∈ A, a ⊂ b := by
  simpa [markProperSupersets, containmentRel] using
    (markRelAux_spec true minSize (B := B) hPair (agreeBelow_zero A)).1 b

/-- **Correctness of `MarkProperSupersets` (marked elements, `main.tex:302, 391`)**. -/
theorem mem_markProperSupersets_marked_iff (minSize : ℕ) {A B : List (Finset (Fin n))}
    (hPair : A.Pairwise lexLt) (b : Finset (Fin n)) :
    b ∈ (markProperSupersets minSize A B).2 ↔ b ∈ B ∧ ∃ a ∈ A, a ⊂ b := by
  simpa [markProperSupersets, containmentRel] using
    (markRelAux_spec true minSize (B := B) hPair (agreeBelow_zero A)).2 b

/-- **`MarkSubsets` via complementation (`main.tex:390`)**: converts sets to their complements,
runs `markSupersets`, and complements the resulting lists back. -/
@[expose] def markSubsets (minSize : ℕ) (A B : List (Finset (Fin n))) :
    List (Finset (Fin n)) × List (Finset (Fin n)) :=
  let Ac := lexSortDedup (A.map compl)
  let Bc := B.map compl
  let res := markSupersets minSize Ac Bc
  (res.1.map compl, res.2.map compl)

/-- **`MarkProperSubsets` via complementation (`main.tex:390-391`)**. -/
@[expose] def markProperSubsets (minSize : ℕ) (A B : List (Finset (Fin n))) :
    List (Finset (Fin n)) × List (Finset (Fin n)) :=
  let Ac := lexSortDedup (A.map compl)
  let Bc := B.map compl
  let res := markProperSupersets minSize Ac Bc
  (res.1.map compl, res.2.map compl)

/-- Permutation invariant of `markSubsets`. -/
theorem markSubsets_perm (minSize : ℕ) (A B : List (Finset (Fin n))) :
    ((markSubsets minSize A B).1 ++ (markSubsets minSize A B).2).Perm B := by
  unfold markSubsets
  dsimp only
  rw [← List.map_append]
  have h := (markSupersets_perm minSize (lexSortDedup (A.map compl)) (B.map compl)).map compl
  simpa [List.map_map, Function.comp_def] using h

/-- **Correctness of `MarkSubsets` via complementation (kept elements, `main.tex:390`)**:
`kept` contains precisely the sets `b ∈ B` that are not subsets of any `a ∈ A`. -/
theorem mem_markSubsets_kept_iff (minSize : ℕ) (A B : List (Finset (Fin n)))
    (b : Finset (Fin n)) :
    b ∈ (markSubsets minSize A B).1 ↔ b ∈ B ∧ ¬ ∃ a ∈ A, b ⊆ a := by
  unfold markSubsets
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨bc, hbc, rfl⟩
    rw [mem_markSupersets_kept_iff minSize (lexSortDedup_pairwise _)] at hbc
    rcases hbc with ⟨hbcB, hno⟩
    rcases List.mem_map.mp hbcB with ⟨b', hb'B, hEq⟩
    have hbEq : bcᶜ = b' := by rw [← hEq, compl_compl]
    refine ⟨hbEq ▸ hb'B, ?_⟩
    rintro ⟨a, haA, hsub⟩
    apply hno
    refine ⟨aᶜ, mem_lexSortDedup.mpr (List.mem_map.mpr ⟨a, haA, rfl⟩), ?_⟩
    exact (Finset.compl_subset_compl.mpr hsub).trans (by rw [compl_compl])
  · rintro ⟨hbB, hno⟩
    refine ⟨bᶜ, ?_, compl_compl b⟩
    rw [mem_markSupersets_kept_iff minSize (lexSortDedup_pairwise _)]
    refine ⟨List.mem_map.mpr ⟨b, hbB, rfl⟩, ?_⟩
    rintro ⟨ac, hac, hsub⟩
    rcases List.mem_map.mp (mem_lexSortDedup.mp hac) with ⟨a, haA, rfl⟩
    exact hno ⟨a, haA, Finset.compl_subset_compl.mp hsub⟩

/-- **Correctness of `MarkSubsets` via complementation (marked elements, `main.tex:390`)**. -/
theorem mem_markSubsets_marked_iff (minSize : ℕ) (A B : List (Finset (Fin n)))
    (b : Finset (Fin n)) :
    b ∈ (markSubsets minSize A B).2 ↔ b ∈ B ∧ ∃ a ∈ A, b ⊆ a := by
  unfold markSubsets
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨bc, hbc, rfl⟩
    rw [mem_markSupersets_marked_iff minSize (lexSortDedup_pairwise _)] at hbc
    rcases hbc with ⟨hbcB, ac, hac, hsub⟩
    rcases List.mem_map.mp hbcB with ⟨b', hb'B, hEq⟩
    rcases List.mem_map.mp (mem_lexSortDedup.mp hac) with ⟨a, haA, rfl⟩
    have hbEq : bcᶜ = b' := by rw [← hEq, compl_compl]
    refine ⟨hbEq ▸ hb'B, a, haA, ?_⟩
    rw [← compl_compl bc] at hsub
    exact Finset.compl_subset_compl.mp hsub
  · rintro ⟨hbB, a, haA, hsub⟩
    refine ⟨bᶜ, ?_, compl_compl b⟩
    rw [mem_markSupersets_marked_iff minSize (lexSortDedup_pairwise _)]
    exact ⟨List.mem_map.mpr ⟨b, hbB, rfl⟩, aᶜ,
      mem_lexSortDedup.mpr (List.mem_map.mpr ⟨a, haA, rfl⟩), Finset.compl_subset_compl.mpr hsub⟩

/-- Permutation invariant of `markProperSubsets`. -/
theorem markProperSubsets_perm (minSize : ℕ) (A B : List (Finset (Fin n))) :
    ((markProperSubsets minSize A B).1 ++ (markProperSubsets minSize A B).2).Perm B := by
  unfold markProperSubsets
  dsimp only
  rw [← List.map_append]
  have h := (markProperSupersets_perm minSize (lexSortDedup (A.map compl)) (B.map compl)).map compl
  simpa [List.map_map, Function.comp_def] using h

/-- **Correctness of `MarkProperSubsets` via complementation (kept elements,
`main.tex:390-391`)**. -/
theorem mem_markProperSubsets_kept_iff (minSize : ℕ) (A B : List (Finset (Fin n)))
    (b : Finset (Fin n)) :
    b ∈ (markProperSubsets minSize A B).1 ↔ b ∈ B ∧ ¬ ∃ a ∈ A, b ⊂ a := by
  unfold markProperSubsets
  dsimp only
  rw [List.mem_map]
  constructor
  · rintro ⟨bc, hbc, rfl⟩
    rw [mem_markProperSupersets_kept_iff minSize (lexSortDedup_pairwise _)] at hbc
    rcases hbc with ⟨hbcB, hno⟩
    rcases List.mem_map.mp hbcB with ⟨b', hb'B, hEq⟩
    have hbEq : bcᶜ = b' := by rw [← hEq, compl_compl]
    refine ⟨hbEq ▸ hb'B, ?_⟩
    rintro ⟨a, haA, hssub⟩
    apply hno
    refine ⟨aᶜ, mem_lexSortDedup.mpr (List.mem_map.mpr ⟨a, haA, rfl⟩), ?_⟩
    have hcomp : aᶜ ⊂ bcᶜᶜ := Finset.compl_ssubset_compl.mpr hssub
    simpa using hcomp
  · rintro ⟨hbB, hno⟩
    refine ⟨bᶜ, ?_, compl_compl b⟩
    rw [mem_markProperSupersets_kept_iff minSize (lexSortDedup_pairwise _)]
    refine ⟨List.mem_map.mpr ⟨b, hbB, rfl⟩, ?_⟩
    rintro ⟨ac, hac, hssub⟩
    rcases List.mem_map.mp (mem_lexSortDedup.mp hac) with ⟨a, haA, rfl⟩
    exact hno ⟨a, haA, Finset.compl_ssubset_compl.mp hssub⟩

end MarkSupersetsAlg

section ExtremalReduction

variable {n : ℕ}

/-- BFS self-reduction (`main.tex:324-325, 331-332`): lexicographically sort, deduplicate, and
delete non-minimal subsets using `markProperSupersets`. -/
@[expose] def selfReduceMinimal (minSize : ℕ) (L : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  let s := lexSortDedup L
  (markProperSupersets minSize s s).1

/-- IBFS self-reduction (`main.tex:295, 334-338`): lexicographically sort, deduplicate, and
delete non-maximal subsets using `markProperSubsets`. -/
@[expose] def selfReduceMaximal (minSize : ℕ) (L : List (Finset (Fin n))) :
    List (Finset (Fin n)) :=
  let s := lexSortDedup L
  (markProperSubsets minSize s s).1

/-- Membership characterization for `selfReduceMinimal`. -/
theorem mem_selfReduceMinimal_iff (minSize : ℕ) (L : List (Finset (Fin n)))
    (s : Finset (Fin n)) :
    s ∈ selfReduceMinimal minSize L ↔ s ∈ L ∧ ¬ ∃ t ∈ L, t ⊂ s := by
  unfold selfReduceMinimal
  dsimp only
  rw [mem_markProperSupersets_kept_iff minSize (lexSortDedup_pairwise L)]
  simp only [mem_lexSortDedup]

/-- Every element of `L` contains a minimal element surviving `selfReduceMinimal`. -/
theorem exists_subset_in_selfReduceMinimal (minSize : ℕ) (L : List (Finset (Fin n)))
    {s : Finset (Fin n)} (hs : s ∈ L) :
    ∃ s' ∈ selfReduceMinimal minSize L, s' ⊆ s := by
  suffices h : ∀ k : ℕ, ∀ t ∈ L, t.card ≤ k → ∃ s' ∈ selfReduceMinimal minSize L, s' ⊆ t from
    h s.card s hs le_rfl
  intro k
  induction k with
  | zero =>
    intro t ht hcard
    refine ⟨t, (mem_selfReduceMinimal_iff minSize L t).mpr ⟨ht, ?_⟩, Finset.Subset.refl _⟩
    rintro ⟨u, _, hu⟩
    have hlt := Finset.card_lt_card hu
    omega
  | succ k ih =>
    intro t ht hcard
    by_cases hmin : ∃ u ∈ L, u ⊂ t
    · rcases hmin with ⟨u, huL, hut⟩
      have hucard : u.card ≤ k := by
        have hlt := Finset.card_lt_card hut
        omega
      rcases ih u huL hucard with ⟨s', hs', hs'u⟩
      exact ⟨s', hs', hs'u.trans hut.1⟩
    · exact ⟨t, (mem_selfReduceMinimal_iff minSize L t).mpr ⟨ht, hmin⟩, Finset.Subset.refl _⟩

/-- Membership characterization for `selfReduceMaximal`. -/
theorem mem_selfReduceMaximal_iff (minSize : ℕ) (L : List (Finset (Fin n)))
    (s : Finset (Fin n)) :
    s ∈ selfReduceMaximal minSize L ↔ s ∈ L ∧ ¬ ∃ t ∈ L, s ⊂ t := by
  unfold selfReduceMaximal
  dsimp only
  rw [mem_markProperSubsets_kept_iff minSize (lexSortDedup L) (lexSortDedup L)]
  simp only [mem_lexSortDedup]

/-- Every element of `L` is contained in a maximal element surviving `selfReduceMaximal`. -/
theorem exists_superset_in_selfReduceMaximal (minSize : ℕ) (L : List (Finset (Fin n)))
    {s : Finset (Fin n)} (hs : s ∈ L) :
    ∃ s' ∈ selfReduceMaximal minSize L, s ⊆ s' := by
  suffices h : ∀ k : ℕ, ∀ t ∈ L, n - t.card ≤ k →
      ∃ s' ∈ selfReduceMaximal minSize L, t ⊆ s' from
    h (n - s.card) s hs le_rfl
  intro k
  induction k with
  | zero =>
    intro t ht hgap
    refine ⟨t, (mem_selfReduceMaximal_iff minSize L t).mpr ⟨ht, ?_⟩, Finset.Subset.refl _⟩
    rintro ⟨u, _, htu⟩
    have hlt := Finset.card_lt_card htu
    have hle : u.card ≤ n := by simpa using Finset.card_le_univ u
    omega
  | succ k ih =>
    intro t ht hgap
    by_cases hmax : ∃ u ∈ L, t ⊂ u
    · rcases hmax with ⟨u, huL, htu⟩
      have hlt := Finset.card_lt_card htu
      have hle : u.card ≤ n := by simpa using Finset.card_le_univ u
      have hugap : n - u.card ≤ k := by omega
      rcases ih u huL hugap with ⟨s', hs', hus'⟩
      exact ⟨s', hs', htu.1.trans hus'⟩
    · exact ⟨t, (mem_selfReduceMaximal_iff minSize L t).mpr ⟨ht, hmax⟩, Finset.Subset.refl _⟩

end ExtremalReduction

end Papers.arxiv_2207_05495
