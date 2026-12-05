module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jishnu Roychoudhury, Jatin Yadav,
   "Efficient Algorithms for Sorting in Trees", arXiv:2205.15912,
   https://arxiv.org/abs/2205.15912. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.Query.BinarySearch
public import CslibFrontier.Algorithms.Lean.Query.Sort.Merge.CountBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2205_15912.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared Deterministic Subroutines and Centroid Lemmas (`arXiv:2205.15912`)

This module formalizes the deterministic `FreeM (TimedCompQuery α)` subroutines shared across
Sections 4, 5, and 6 of *Efficient Algorithms for Sorting in Trees* (`arXiv:2205.15912`), together
with the Centroid and Pseudo-Centroid definitions and lemmas:

- **Centroid & Pseudo-Centroid (Section 4 L167–L176, Section 5 L340–L342)**: `IsCentroid`,
  `IsPseudoCentroid`, `IsCentroid.isPseudoCentroid`, and `existsUnique_centroid`.
- **`GET-ROOT` (Section 4, L203–L219)** and minimal-element finder (Section 6, L537 / L698–L703):
  `getRootProg`, `getMinimalProg`, with `O(n)` worst-case query and time complexity.
- **Linear-time tree partitioners**: `filterStrictDescProg`, `partitionSubtreeProg`,
  `partitionAncestorsProg`, `filterStrictAncProg`, `findParentProg`, `countSubtreeInProg`.
- **Chain merge sort & binary search**: `sortChainDescProg` (via `CslibFrontier`'s
  `List.mergeSortM`) and `lastIndexTrueProg` (via `CslibFrontier`'s `Cslib.Query.lowerBoundBy`).
- **`GET-SUBTREES-OF-CHILDREN` (Section 4, L231–L255)**: `getSubtreesOfChildrenProg` and its
  correctness and `O(dn)` time complexity bound (`getSubtreesOfChildrenProg_spec`).
- **Centroid & Pseudo-Centroid testers**: `isCentroidProg` and `isPseudoCentroidProg` (`O(dn)`).
-/

public section

namespace Papers.arxiv_2205_15912

open Cslib Cslib.Query

/-! ## 1. `TimedCompQuery` Cost Helpers -/

section TimedHelpers

/-- Helper converting `Nat.log 2 n` to `Real.log n / Real.log 2`. -/
theorem nat_log_two_le_real_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  have hpow : (2 : ℕ) ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hpow_r : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 n := by positivity
  have hle := Real.log_le_log hpos hpow_r
  rwa [Real.log_pow] at hle

/-- Helper converting `Nat.clog 2 n` to `Real.log n / Real.log 2 + 1`. -/
theorem nat_clog_two_le_real_log_add_one {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + 1 := by
  have hle : Nat.clog 2 n ≤ Nat.log 2 n + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    exact le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)
  have hcast : (Nat.clog 2 n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by exact_mod_cast hle
  linarith [nat_log_two_le_real_log hn]

end TimedHelpers

/-! ## 2. Centroid and Pseudo-Centroid (Section 4 L167–L176, Section 5 L340–L342) -/

section Centroids

variable {α : Type*} [PartialOrder α]

/-- **Definition (Centroid, Section 4, L167–L169)**: an element `c ∈ H` whose subtree has size
at least `|H| / 2` (`|H| ≤ 2 * |Sub_c|`) and all of whose children have subtree size strictly
less than `|H| / 2` (`2 * |Sub_x| < |H|`). -/
@[expose] def IsCentroid (H : Finset α) (c : α) : Prop :=
  c ∈ H ∧ H.card ≤ 2 * (subtree H c).card ∧
    ∀ x ∈ children H c, 2 * (subtree H x).card < H.card

/-- **Definition (Pseudo-Centroid, Section 5, L340–L342)**: an element `c ∈ H` whose subtree has
size at least `|H| / 4` (`|H| ≤ 4 * |Sub_c|`) and all of whose children have subtree size strictly
less than `|H| / 2` (`2 * |Sub_x| < |H|`). -/
@[expose] def IsPseudoCentroid (H : Finset α) (c : α) : Prop :=
  c ∈ H ∧ H.card ≤ 4 * (subtree H c).card ∧
    ∀ x ∈ children H c, 2 * (subtree H x).card < H.card

/-- Every centroid is a pseudo-centroid (Section 5, L341). -/
theorem IsCentroid.isPseudoCentroid {H : Finset α} {c : α} (hc : IsCentroid H c) :
    IsPseudoCentroid H c :=
  ⟨hc.1, by have := hc.2.1; omega, hc.2.2⟩

/-- Every proper descendant of a centroid (or pseudo-centroid) has subtree size `< |H| / 2`. -/
theorem card_subtree_lt_half_of_lt_pseudoCentroid (hT : IsTreePoset α) {H : Finset α}
    {c y : α} (hc : IsPseudoCentroid H c) (hy : y ∈ H) (hylt : y < c) :
    2 * (subtree H y).card < H.card := by
  obtain ⟨x, ⟨hxch, hyx⟩, _⟩ := hT.existsUnique_child_ge hc.1 hy hylt
  have hsub : subtree H y ⊆ subtree H x := subtree_mono hyx
  have hle := Finset.card_le_card hsub
  have hx := hc.2.2 x (mem_children_iff.mpr hxch)
  omega

/-- **Lemma (Section 4, L171–L176)**: in any single-rooted finite tree poset `H`, the centroid
exists and is unique. -/
theorem existsUnique_centroid (hT : IsTreePoset α) {H : Finset α}
    (hSR : SingleRooted H) : ∃! c, IsCentroid H c := by
  classical
  obtain ⟨r, hrH, hrTop⟩ := singleRooted_iff_exists_top.mp hSR
  have hsub_r : subtree H r = H := by
    ext x
    simp only [mem_subtree]
    exact ⟨And.left, fun hx ↦ ⟨hx, hrTop x hx⟩⟩
  let S : Finset α := H.filter fun u ↦ H.card ≤ 2 * (subtree H u).card
  have hrS : r ∈ S := by
    refine Finset.mem_filter.mpr ⟨hrH, ?_⟩
    rw [hsub_r]
    omega
  obtain ⟨c, hcS, hcMin⟩ := Finset.exists_minimal (s := S) ⟨r, hrS⟩
  have hcH : c ∈ H := (Finset.mem_filter.mp hcS).1
  have hcSize : H.card ≤ 2 * (subtree H c).card := (Finset.mem_filter.mp hcS).2
  have hcCent : IsCentroid H c := by
    refine ⟨hcH, hcSize, fun x hxch ↦ ?_⟩
    have hxC := mem_children_iff.mp hxch
    have hxH : x ∈ H := hxC.2.1
    have hxlt : x < c := hxC.2.2.1
    by_contra hge
    push Not at hge
    have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxH, hge⟩
    exact hxlt.not_ge (hcMin hxS hxlt.le)
  refine ⟨c, hcCent, fun c' hc' ↦ ?_⟩
  by_contra hne
  by_cases hlt1 : c' < c
  · have h := card_subtree_lt_half_of_lt_pseudoCentroid hT hcCent.isPseudoCentroid hc'.1 hlt1
    have := hc'.2.1
    omega
  · by_cases hlt2 : c < c'
    · have h := card_subtree_lt_half_of_lt_pseudoCentroid hT hc'.isPseudoCentroid hcH hlt2
      omega
    · have hinc1 : ¬ c' ≤ c := fun h ↦ hlt1 (lt_of_le_of_ne h hne)
      have hinc2 : ¬ c ≤ c' := fun h ↦ hlt2 (lt_of_le_of_ne h (Ne.symm hne))
      have hdisj := hT.disjoint_subtree_of_incomparable (H := H) hinc1 hinc2
      have hcr : c ≠ r := fun h ↦ hinc1 (h ▸ hrTop c' hc'.1)
      have hc'r : c' ≠ r := fun h ↦ hinc2 (h ▸ hrTop c hcH)
      have hr_not_c : r ∉ subtree H c := by
        rw [mem_subtree]
        intro ⟨_, hrc⟩
        exact hcr (le_antisymm (hrTop c hcH) hrc)
      have hr_not_c' : r ∉ subtree H c' := by
        rw [mem_subtree]
        intro ⟨_, hrc'⟩
        exact hc'r (le_antisymm (hrTop c' hc'.1) hrc')
      have hunion : subtree H c' ∪ subtree H c ⊆ H.erase r := by
        intro z hz
        rw [Finset.mem_erase]
        rcases Finset.mem_union.mp hz with hz' | hzc
        · exact ⟨fun h ↦ hr_not_c' (h ▸ hz'), (mem_subtree.mp hz').1⟩
        · exact ⟨fun h ↦ hr_not_c (h ▸ hzc), (mem_subtree.mp hzc).1⟩
      have hcard_le := Finset.card_le_card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_erase_of_mem hrH] at hcard_le
      have hpos : 0 < H.card := Finset.card_pos.mpr ⟨r, hrH⟩
      have := hc'.2.1
      omega

end Centroids

/-! ## 3. `GET-ROOT` (Section 4, L203–L219) and Minimal-Element Finder (Section 6, L537) -/

section RootAndMinimal

/-- Loop body of `GET-ROOT` (Section 4, L213–L217). -/
def getRootLoop {α : Type} (cur : α) : List α → FreeM (TimedCompQuery α) α
  | [] => pure cur
  | h :: hs => do
    let r ← TimedCompQuery.ask h cur
    getRootLoop (if r == .gt then h else cur) hs

/-- **Algorithm `GET-ROOT` (Section 4, L203–L219)**: finds a maximal element of a nonempty list `xs`
in at most `xs.length - 1` comparison queries and time. -/
def getRootProg {α : Type} : List α → FreeM (TimedCompQuery α) (Option α)
  | [] => pure none
  | h :: hs => do
    let r ← getRootLoop h hs
    pure (some r)

private theorem timedTimeCost_getRootLoop {α : Type} (O : α → α → CompResult)
    (cur : α) (xs : List α) :
    timedTimeCost O (getRootLoop cur xs) = xs.length := by
  induction xs generalizing cur with
  | nil => rfl
  | cons h hs ih =>
    simp only [getRootLoop, timedTimeCost_bind, timedTimeCost_ask, eval_ask, ih, List.length_cons]
    omega

/-- Worst-case time cost of `GET-ROOT` is `≤ xs.length`. -/
theorem timedTimeCost_getRootProg_le {α : Type} (O : α → α → CompResult) (xs : List α) :
    timedTimeCost O (getRootProg xs) ≤ xs.length := by
  cases xs with
  | nil => simp [getRootProg]
  | cons h hs =>
    simp [getRootProg, timedTimeCost_getRootLoop]

private theorem eval_getRootLoop_spec {α : Type} [PartialOrder α] [DecidableLT α]
    (cur : α) (xs : List α) :
    let r := (getRootLoop cur xs).eval (TimedCompQuery.oracleOf compOracleFn)
    (r ∈ cur :: xs) ∧ cur ≤ r ∧ (∀ y ∈ cur :: xs, ¬ r < y) := by
  induction xs generalizing cur with
  | nil =>
    refine ⟨List.mem_cons_self .., le_rfl, fun y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact lt_irrefl _
  | cons h hs ih =>
    dsimp only [getRootLoop]
    rw [FreeM.eval_bind, eval_ask]
    set next := if compOracleFn h cur == .gt then h else cur
    have hcur_le : cur ≤ next := by
      dsimp only [next]
      by_cases hlt : cur < h
      · have hgt : compOracleFn h cur = .gt := (compOracleFn_gt_iff h cur).mpr hlt
        simp [hgt, hlt.le]
      · have hne : compOracleFn h cur ≠ .gt := fun heq ↦ hlt ((compOracleFn_gt_iff h cur).mp heq)
        have hbeq : (compOracleFn h cur == .gt) = false := beq_false_of_ne hne
        simp [hbeq]
    have hnext_mem : next ∈ cur :: h :: hs := by
      dsimp only [next]
      split_ifs <;> simp
    have hnot_lt_h : ¬ next < h := by
      dsimp only [next]
      by_cases hlt : cur < h
      · have hgt : compOracleFn h cur = .gt := (compOracleFn_gt_iff h cur).mpr hlt
        simp [hgt]
      · have hne : compOracleFn h cur ≠ .gt := fun heq ↦ hlt ((compOracleFn_gt_iff h cur).mp heq)
        have hbeq : (compOracleFn h cur == .gt) = false := beq_false_of_ne hne
        simp [hbeq, hlt]
    obtain ⟨hmem, hle, hmax⟩ := ih next
    refine ⟨?_, le_trans hcur_le hle, fun y hy ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with hEq | hms
      · rw [hEq]; exact hnext_mem
      · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem h hms)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact not_lt_of_ge (le_trans hcur_le hle)
      · rcases List.mem_cons.mp hy' with rfl | hys
        · exact fun hlt ↦ hnot_lt_h (lt_of_le_of_lt hle hlt)
        · exact hmax y (List.mem_cons_of_mem next hys)

/-- Correctness of `GET-ROOT` (Section 4, L195–L219): on any nonempty list `xs`, `getRootProg xs`
returns `some r` where `r ∈ xs` is maximal in `xs.toFinset`. -/
theorem eval_getRootProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    {xs : List α} (hne : xs ≠ []) :
    ∃ r, (getRootProg xs).eval (TimedCompQuery.oracleOf compOracleFn) = some r ∧
      r ∈ xs ∧ IsMaximalIn xs.toFinset r := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons h hs =>
    simp only [getRootProg, FreeM.eval_bind, FreeM.eval_pure]
    obtain ⟨hmem, _, hmax⟩ := eval_getRootLoop_spec h hs
    refine ⟨_, rfl, hmem, List.mem_toFinset.mpr hmem, fun y hy ↦ ?_⟩
    exact hmax y (List.mem_toFinset.mp hy)

/-- Loop body for finding a minimal element (Section 6, L537 / L698–L703). -/
def getMinimalLoop {α : Type} (cur : α) : List α → FreeM (TimedCompQuery α) α
  | [] => pure cur
  | h :: hs => do
    let r ← TimedCompQuery.ask cur h
    getMinimalLoop (if r == .gt then h else cur) hs

/-- **Minimal-element finder (Section 6, L537 / L698–L703)**: finds a minimal element of a
nonempty list `xs` in at most `xs.length - 1` comparison queries and time. -/
def getMinimalProg {α : Type} : List α → FreeM (TimedCompQuery α) (Option α)
  | [] => pure none
  | h :: hs => do
    let r ← getMinimalLoop h hs
    pure (some r)

private theorem timedTimeCost_getMinimalLoop {α : Type} (O : α → α → CompResult)
    (cur : α) (xs : List α) :
    timedTimeCost O (getMinimalLoop cur xs) = xs.length := by
  induction xs generalizing cur with
  | nil => rfl
  | cons h hs ih =>
    simp only [getMinimalLoop, timedTimeCost_bind, timedTimeCost_ask, eval_ask, ih,
      List.length_cons]
    omega

/-- Worst-case time cost of `getMinimalProg` is `≤ xs.length`. -/
theorem timedTimeCost_getMinimalProg_le {α : Type} (O : α → α → CompResult) (xs : List α) :
    timedTimeCost O (getMinimalProg xs) ≤ xs.length := by
  cases xs with
  | nil => simp [getMinimalProg]
  | cons h hs =>
    simp [getMinimalProg, timedTimeCost_getMinimalLoop]

private theorem eval_getMinimalLoop_spec {α : Type} [PartialOrder α] [DecidableLT α]
    (cur : α) (xs : List α) :
    let m := (getMinimalLoop cur xs).eval (TimedCompQuery.oracleOf compOracleFn)
    (m ∈ cur :: xs) ∧ m ≤ cur ∧ (∀ y ∈ cur :: xs, ¬ y < m) := by
  induction xs generalizing cur with
  | nil =>
    refine ⟨List.mem_cons_self .., le_rfl, fun y hy ↦ ?_⟩
    simp only [List.mem_singleton] at hy
    subst hy
    exact lt_irrefl _
  | cons h hs ih =>
    dsimp only [getMinimalLoop]
    rw [FreeM.eval_bind, eval_ask]
    set next := if compOracleFn cur h == .gt then h else cur
    have hnext_le : next ≤ cur := by
      dsimp only [next]
      by_cases hlt : h < cur
      · have hgt : compOracleFn cur h = .gt := (compOracleFn_gt_iff cur h).mpr hlt
        simp [hgt, hlt.le]
      · have hne : compOracleFn cur h ≠ .gt := fun heq ↦ hlt ((compOracleFn_gt_iff cur h).mp heq)
        have hbeq : (compOracleFn cur h == .gt) = false := beq_false_of_ne hne
        simp [hbeq]
    have hnext_mem : next ∈ cur :: h :: hs := by
      dsimp only [next]
      split_ifs <;> simp
    have hnot_h_lt : ¬ h < next := by
      dsimp only [next]
      by_cases hlt : h < cur
      · have hgt : compOracleFn cur h = .gt := (compOracleFn_gt_iff cur h).mpr hlt
        simp [hgt]
      · have hne : compOracleFn cur h ≠ .gt := fun heq ↦ hlt ((compOracleFn_gt_iff cur h).mp heq)
        have hbeq : (compOracleFn cur h == .gt) = false := beq_false_of_ne hne
        simp [hbeq, hlt]
    obtain ⟨hmem, hle, hmin⟩ := ih next
    refine ⟨?_, le_trans hle hnext_le, fun y hy ↦ ?_⟩
    · rcases List.mem_cons.mp hmem with hEq | hms
      · rw [hEq]; exact hnext_mem
      · exact List.mem_cons_of_mem cur (List.mem_cons_of_mem h hms)
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact not_lt_of_ge (le_trans hle hnext_le)
      · rcases List.mem_cons.mp hy' with rfl | hys
        · exact fun hlt ↦ hnot_h_lt (lt_of_lt_of_le hlt hle)
        · exact hmin y (List.mem_cons_of_mem next hys)

/-- Correctness of `getMinimalProg` (Section 6, L537 / L698–L703): on any nonempty list `xs`,
`getMinimalProg xs` returns `some m` where `m ∈ xs` is minimal in `xs.toFinset`. -/
theorem eval_getMinimalProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    {xs : List α} (hne : xs ≠ []) :
    ∃ m, (getMinimalProg xs).eval (TimedCompQuery.oracleOf compOracleFn) = some m ∧
      m ∈ xs ∧ IsMinimalIn xs.toFinset m := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons h hs =>
    simp only [getMinimalProg, FreeM.eval_bind, FreeM.eval_pure]
    obtain ⟨hmem, _, hmin⟩ := eval_getMinimalLoop_spec h hs
    refine ⟨_, rfl, hmem, List.mem_toFinset.mpr hmem, fun y hy ↦ ?_⟩
    exact hmin y (List.mem_toFinset.mp hy)

end RootAndMinimal

/-! ## 4. Linear-Time Filters, Partitioners, and Parent Finder -/

section LinearPartitioners

/-- Filter elements strictly dominated by `r`: `{x ∈ xs | r ≻ x}` in `xs.length` time. -/
def filterStrictDescProg {α : Type} (r : α) : List α → FreeM (TimedCompQuery α) (List α)
  | [] => pure []
  | x :: xs => do
    let res ← TimedCompQuery.ask r x
    let rest ← filterStrictDescProg r xs
    pure (if res == .gt then x :: rest else rest)

theorem timedTimeCost_filterStrictDescProg {α : Type} (O : α → α → CompResult)
    (r : α) (xs : List α) :
    timedTimeCost O (filterStrictDescProg r xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterStrictDescProg, timedTimeCost_bind, timedTimeCost_ask, eval_ask, ih,
      timedTimeCost_pure, add_zero, List.length_cons]
    omega

theorem eval_filterStrictDescProg {α : Type} [PartialOrder α] [DecidableLT α]
    (r : α) (xs : List α) :
    (filterStrictDescProg r xs).eval (TimedCompQuery.oracleOf compOracleFn) =
      xs.filter fun x ↦ decide (compOracleFn r x = .gt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [filterStrictDescProg, FreeM.eval_bind, eval_ask, ih, FreeM.eval_pure,
      List.filter_cons]
    cases h : compOracleFn r x <;> simp

theorem mem_eval_filterStrictDescProg {α : Type} [PartialOrder α] [DecidableLT α]
    (r x : α) (xs : List α) :
    x ∈ (filterStrictDescProg r xs).eval (TimedCompQuery.oracleOf compOracleFn) ↔
      x ∈ xs ∧ x < r := by
  rw [eval_filterStrictDescProg, List.mem_filter, decide_eq_true_eq, compOracleFn_gt_iff]

theorem nodup_eval_filterStrictDescProg {α : Type} [PartialOrder α] [DecidableLT α]
    (r : α) {xs : List α} (hnd : xs.Nodup) :
    ((filterStrictDescProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).Nodup := by
  rw [eval_filterStrictDescProg]
  exact hnd.filter _

/-- Filter elements strictly dominating `c`: `{y ∈ xs | y ≻ c}` in `xs.length` time. -/
def filterStrictAncProg {α : Type} (c : α) : List α → FreeM (TimedCompQuery α) (List α)
  | [] => pure []
  | y :: xs => do
    let res ← TimedCompQuery.ask y c
    let rest ← filterStrictAncProg c xs
    pure (if res == .gt then y :: rest else rest)

theorem timedTimeCost_filterStrictAncProg {α : Type} (O : α → α → CompResult)
    (c : α) (xs : List α) :
    timedTimeCost O (filterStrictAncProg c xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    simp only [filterStrictAncProg, timedTimeCost_bind, timedTimeCost_ask, eval_ask, ih,
      timedTimeCost_pure, add_zero, List.length_cons]
    omega

theorem eval_filterStrictAncProg {α : Type} [PartialOrder α] [DecidableLT α]
    (c : α) (xs : List α) :
    (filterStrictAncProg c xs).eval (TimedCompQuery.oracleOf compOracleFn) =
      xs.filter fun y ↦ decide (compOracleFn y c = .gt) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    simp only [filterStrictAncProg, FreeM.eval_bind, eval_ask, ih, FreeM.eval_pure,
      List.filter_cons]
    cases h : compOracleFn y c <;> simp

theorem mem_eval_filterStrictAncProg {α : Type} [PartialOrder α] [DecidableLT α]
    (c y : α) (xs : List α) :
    y ∈ (filterStrictAncProg c xs).eval (TimedCompQuery.oracleOf compOracleFn) ↔
      y ∈ xs ∧ c < y := by
  rw [eval_filterStrictAncProg, List.mem_filter, decide_eq_true_eq, compOracleFn_gt_iff]

/-- Partition `xs` into `({x ∈ xs | x = r ∨ r ≻ x}, {x ∈ xs | x ≠ r ∧ ¬ r ≻ x})` in `xs.length`
time. -/
def partitionSubtreeProg {α : Type} [DecidableEq α] (r : α) :
    List α → FreeM (TimedCompQuery α) (List α × List α)
  | [] => pure ([], [])
  | x :: xs => do
    let inSub ←
      if x = r then do
        let _ ← TimedCompQuery.step
        pure true
      else do
        let res ← TimedCompQuery.ask r x
        pure (res == .gt)
    let (l, rgt) ← partitionSubtreeProg r xs
    pure (if inSub then (x :: l, rgt) else (l, x :: rgt))

theorem timedTimeCost_partitionSubtreeProg {α : Type} [DecidableEq α] (O : α → α → CompResult)
    (r : α) (xs : List α) :
    timedTimeCost O (partitionSubtreeProg r xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [partitionSubtreeProg]
    by_cases hxr : x = r
    · simp only [hxr, ↓reduceIte, timedTimeCost_bind, timedTimeCost_step, timedTimeCost_pure,
        ih, List.length_cons]
      omega
    · simp only [hxr, ↓reduceIte, timedTimeCost_bind, timedTimeCost_ask, timedTimeCost_pure,
        ih, List.length_cons]
      omega

theorem eval_partitionSubtreeProg_fst {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (r : α) (xs : List α) :
    ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).1 =
      xs.filter fun x ↦ decide (x = r ∨ compOracleFn r x = .gt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [partitionSubtreeProg]
    by_cases hxr : x = r
    · simp [hxr, ih]
    · simp only [hxr, ↓reduceIte, FreeM.eval_bind, eval_ask, FreeM.eval_pure, List.filter_cons,
        false_or]
      cases h : compOracleFn r x <;> simp [ih]

theorem eval_partitionSubtreeProg_snd {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (r : α) (xs : List α) :
    ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).2 =
      xs.filter fun x ↦ decide ¬(x = r ∨ compOracleFn r x = .gt) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [partitionSubtreeProg]
    by_cases hxr : x = r
    · simp [hxr, ih]
    · simp only [hxr, ↓reduceIte, FreeM.eval_bind, eval_ask, FreeM.eval_pure, List.filter_cons,
        false_or]
      cases h : compOracleFn r x <;> simp [ih]

theorem mem_eval_partitionSubtreeProg_fst {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (r x : α) (xs : List α) :
    x ∈ ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).1 ↔
      x ∈ xs ∧ x ≤ r := by
  rw [eval_partitionSubtreeProg_fst, List.mem_filter, decide_eq_true_eq, compOracleFn_gt_iff,
    le_iff_eq_or_lt]

theorem mem_eval_partitionSubtreeProg_snd {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (r x : α) (xs : List α) :
    x ∈ ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).2 ↔
      x ∈ xs ∧ ¬ x ≤ r := by
  rw [eval_partitionSubtreeProg_snd, List.mem_filter, decide_eq_true_eq, compOracleFn_gt_iff,
    le_iff_eq_or_lt]

theorem nodup_eval_partitionSubtreeProg {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (r : α) {xs : List α} (hnd : xs.Nodup) :
    ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).1.Nodup ∧
      ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).2.Nodup := by
  rw [eval_partitionSubtreeProg_fst, eval_partitionSubtreeProg_snd]
  exact ⟨hnd.filter _, hnd.filter _⟩

theorem length_eval_partitionSubtreeProg_add {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (r : α) (xs : List α) :
    ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).1.length +
      ((partitionSubtreeProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)).2.length =
      xs.length := by
  rw [eval_partitionSubtreeProg_fst, eval_partitionSubtreeProg_snd]
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases h : x = r ∨ compOracleFn r x = .gt
    · rw [decide_eq_true h, decide_eq_false (not_not.mpr h)]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · rw [decide_eq_false h, decide_eq_true h]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

/-- Partition `xs` into `({y ∈ xs | y = x ∨ y ≻ x}, {y ∈ xs | y ≠ x ∧ ¬ y ≻ x})` in `xs.length`
time. -/
def partitionAncestorsProg {α : Type} [DecidableEq α] (x : α) :
    List α → FreeM (TimedCompQuery α) (List α × List α)
  | [] => pure ([], [])
  | y :: xs => do
    let inAnc ←
      if y = x then do
        let _ ← TimedCompQuery.step
        pure true
      else do
        let res ← TimedCompQuery.ask y x
        pure (res == .gt)
    let (l, rgt) ← partitionAncestorsProg x xs
    pure (if inAnc then (y :: l, rgt) else (l, y :: rgt))

theorem timedTimeCost_partitionAncestorsProg {α : Type} [DecidableEq α] (O : α → α → CompResult)
    (x : α) (xs : List α) :
    timedTimeCost O (partitionAncestorsProg x xs) = xs.length := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    dsimp only [partitionAncestorsProg]
    by_cases hyx : y = x
    · simp only [hyx, ↓reduceIte, timedTimeCost_bind, timedTimeCost_step, timedTimeCost_pure,
        ih, List.length_cons]
      omega
    · simp only [hyx, ↓reduceIte, timedTimeCost_bind, timedTimeCost_ask, timedTimeCost_pure,
        ih, List.length_cons]
      omega

theorem eval_partitionAncestorsProg_fst {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (x : α) (xs : List α) :
    ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1 =
      xs.filter fun y ↦ decide (y = x ∨ compOracleFn y x = .gt) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    dsimp only [partitionAncestorsProg]
    by_cases hyx : y = x
    · simp [hyx, ih]
    · simp only [hyx, ↓reduceIte, FreeM.eval_bind, eval_ask, FreeM.eval_pure, List.filter_cons,
        false_or]
      cases h : compOracleFn y x <;> simp [ih]

theorem eval_partitionAncestorsProg_snd {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (x : α) (xs : List α) :
    ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).2 =
      xs.filter fun y ↦ decide ¬(y = x ∨ compOracleFn y x = .gt) := by
  induction xs with
  | nil => rfl
  | cons y xs ih =>
    dsimp only [partitionAncestorsProg]
    by_cases hyx : y = x
    · simp [hyx, ih]
    · simp only [hyx, ↓reduceIte, FreeM.eval_bind, eval_ask, FreeM.eval_pure, List.filter_cons,
        false_or]
      cases h : compOracleFn y x <;> simp [ih]

theorem mem_eval_partitionAncestorsProg_fst {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (x y : α) (xs : List α) :
    y ∈ ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1 ↔
      y ∈ xs ∧ x ≤ y := by
  rw [eval_partitionAncestorsProg_fst, List.mem_filter, decide_eq_true_eq, compOracleFn_gt_iff,
    le_iff_eq_or_lt, eq_comm]

theorem mem_eval_partitionAncestorsProg_snd {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (x y : α) (xs : List α) :
    y ∈ ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).2 ↔
      y ∈ xs ∧ ¬ x ≤ y := by
  rw [eval_partitionAncestorsProg_snd, List.mem_filter, decide_eq_true_eq, compOracleFn_gt_iff,
    le_iff_eq_or_lt, eq_comm]

theorem nodup_eval_partitionAncestorsProg {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (x : α) {xs : List α} (hnd : xs.Nodup) :
    ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1.Nodup ∧
      ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).2.Nodup := by
  rw [eval_partitionAncestorsProg_fst, eval_partitionAncestorsProg_snd]
  exact ⟨hnd.filter _, hnd.filter _⟩

theorem length_eval_partitionAncestorsProg_add {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (x : α) (xs : List α) :
    ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).1.length +
      ((partitionAncestorsProg x xs).eval (TimedCompQuery.oracleOf compOracleFn)).2.length =
      xs.length := by
  rw [eval_partitionAncestorsProg_fst, eval_partitionAncestorsProg_snd]
  induction xs with
  | nil => simp
  | cons y xs ih =>
    simp only [List.filter_cons, List.length_cons]
    by_cases h : y = x ∨ compOracleFn y x = .gt
    · rw [decide_eq_true h, decide_eq_false (not_not.mpr h)]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega
    · rw [decide_eq_false h, decide_eq_true h]
      simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
      omega

/-- Count elements `v ∈ vs` lying in `Sub_r` (`v = r ∨ r ≻ v`) in `vs.length` time. Used both
for exact subtree size (`vs = H`) and sampled subtree size (`vs = V`). -/
def countSubtreeInProg {α : Type} [DecidableEq α] (r : α) (vs : List α) :
    FreeM (TimedCompQuery α) ℕ := do
  let p ← partitionSubtreeProg r vs
  pure p.1.length

theorem timedTimeCost_countSubtreeInProg {α : Type} [DecidableEq α] (O : α → α → CompResult)
    (r : α) (vs : List α) :
    timedTimeCost O (countSubtreeInProg r vs) = vs.length := by
  simp [countSubtreeInProg, timedTimeCost_partitionSubtreeProg]

theorem eval_countSubtreeInProg_eq_card {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (r : α) {vs : List α} (hnd : vs.Nodup) :
    (countSubtreeInProg r vs).eval (TimedCompQuery.oracleOf compOracleFn) =
      (subtree vs.toFinset r).card := by
  simp only [countSubtreeInProg, FreeM.eval_bind, FreeM.eval_pure]
  have hnd1 := (nodup_eval_partitionSubtreeProg r hnd).1
  rw [← List.toFinset_card_of_nodup hnd1]
  congr 1
  ext x
  simp only [List.mem_toFinset, mem_eval_partitionSubtreeProg_fst, mem_subtree]

/-- Find the parent of `c` among `ys` (minimal element of `{y ∈ ys | y ≻ c}`), as used in
`GET-EDGES` (L315), `GET-EDGES-OPTIMIZED` (L515), and `GET-EDGES-DET` (L718–L724). -/
def findParentProg {α : Type} (c : α) (ys : List α) : FreeM (TimedCompQuery α) (Option α) := do
  let ancs ← filterStrictAncProg c ys
  getMinimalProg ancs

theorem timedTimeCost_findParentProg_le {α : Type} (O : α → α → CompResult)
    (c : α) (ys : List α) :
    timedTimeCost O (findParentProg c ys) ≤ 2 * ys.length := by
  simp only [findParentProg, timedTimeCost_bind, timedTimeCost_filterStrictAncProg]
  have hlen : ((filterStrictAncProg c ys).eval (TimedCompQuery.oracleOf O)).length ≤ ys.length := by
    induction ys with
    | nil => simp [filterStrictAncProg]
    | cons y ys ih =>
      simp only [filterStrictAncProg, FreeM.eval_bind, eval_ask, FreeM.eval_pure, List.length_cons]
      by_cases h : (O y c == CompResult.gt) = true <;> simp [h] <;> omega
  have hmin := timedTimeCost_getMinimalProg_le O
    ((filterStrictAncProg c ys).eval (TimedCompQuery.oracleOf O))
  omega

/-- Correctness of `findParentProg`: if `ys.toFinset` contains `ancestors H c` and is contained
in `H`, then `findParentProg c ys` returns `some p` iff `c` is not maximal in `H`, in which case
`p` is the unique parent of `c` in `H` (`IsChildIn H p c`). -/
theorem eval_findParentProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    {H : Finset α} {c : α} (hcH : c ∈ H)
    {ys : List α} (hsub : ys.toFinset ⊆ H) (hanc : ancestors H c ⊆ ys.toFinset) :
    match (findParentProg c ys).eval (TimedCompQuery.oracleOf compOracleFn) with
    | none => IsMaximalIn H c
    | some p => IsChildIn H p c := by
  simp only [findParentProg, FreeM.eval_bind]
  set ancs := (filterStrictAncProg c ys).eval (TimedCompQuery.oracleOf compOracleFn)
  have hancs_set : ancs.toFinset = ancestors H c := by
    ext y
    simp only [ancs, List.mem_toFinset, mem_eval_filterStrictAncProg, mem_ancestors]
    constructor
    · intro ⟨hy, hlt⟩; exact ⟨hsub (List.mem_toFinset.mpr hy), hlt⟩
    · intro ⟨hyH, hlt⟩
      exact ⟨List.mem_toFinset.mp (hanc (mem_ancestors.mpr ⟨hyH, hlt⟩)), hlt⟩
  cases hnil : ancs with
  | nil =>
    simp only [getMinimalProg, FreeM.eval_pure]
    refine ⟨hcH, fun y hyH hlt ↦ ?_⟩
    have hmem : y ∈ ancs.toFinset := by
      rw [hancs_set, mem_ancestors]
      exact ⟨hyH, hlt⟩
    simp [hnil] at hmem
  | cons a as =>
    have hne : a :: as ≠ [] := List.cons_ne_nil a as
    obtain ⟨m, hmEq, _, hmMin⟩ := eval_getMinimalProg_spec hne
    rw [hmEq]
    dsimp only
    rw [← hnil, hancs_set] at hmMin
    have hmH : m ∈ H := (mem_ancestors.mp hmMin.1).1
    have hcm : c < m := (mem_ancestors.mp hmMin.1).2
    refine ⟨hmH, hcH, hcm, fun z hzH ⟨hcz, hzm⟩ ↦ ?_⟩
    exact hmMin.2 z (mem_ancestors.mpr ⟨hzH, hcz⟩) hzm

end LinearPartitioners

/-! ## 5. Chain Merge Sort and Binary Search (`CslibFrontier` Reuse) -/

section ChainSortAndBinarySearch

/-- Sort a chain in decreasing `≻` order using `CslibFrontier`'s `List.mergeSortM`. -/
def sortChainDescProg {α : Type} (xs : List α) : FreeM (TimedCompQuery α) (List α) := do
  let sorted ← List.mergeSortM xs.attach fun a b ↦ do
    let r ← TimedCompQuery.ask a.1 b.1
    pure (r != CompResult.lt)
  pure (sorted.map Subtype.val)

/-- Exact query and time complexity bound for `sortChainDescProg` via
`Cslib.Query.mergeSortM_countQueries_le`: at most `xs.length * ⌈log₂ xs.length⌉`. -/
theorem timedTimeCost_sortChainDescProg_le {α : Type} (O : α → α → CompResult) (xs : List α) :
    timedTimeCost O (sortChainDescProg xs) ≤ xs.length * Nat.clog 2 xs.length := by
  simp only [sortChainDescProg, timedTimeCost_bind, timedTimeCost_pure, add_zero]
  rw [timedTimeCost_eq_countQueries]
  have h := mergeSortM_countQueries_le (TimedCompQuery.oracleOf O) xs.attach
    (fun a b ↦ do let r ← TimedCompQuery.ask a.1 b.1; pure (r != CompResult.lt)) fun a b ↦ by
      rw [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure]
  simpa [List.length_attach] using h

/-- Output of `sortChainDescProg` is a permutation of its input. -/
theorem eval_sortChainDescProg_perm {α : Type} (O : α → α → CompResult) (xs : List α) :
    ((sortChainDescProg xs).eval (TimedCompQuery.oracleOf O)).Perm xs := by
  simp only [sortChainDescProg, FreeM.eval_bind, eval_mergeSortM, FreeM.eval_pure]
  have hperm := (List.mergeSort_perm xs.attach
    (fun x y ↦ (TimedCompQuery.ask x.1 y.1).eval (TimedCompQuery.oracleOf O) != CompResult.lt)).map
    Subtype.val
  simpa [List.attach_map_val] using hperm

/-- When `xs` is a chain (`∀ a ∈ xs, ∀ b ∈ xs, a ≤ b ∨ b ≤ a`), `sortChainDescProg xs` produces
a list sorted in decreasing `≥` order (`Pairwise (fun a b ↦ b ≤ a)`). -/
theorem eval_sortChainDescProg_pairwise {α : Type} [PartialOrder α] [DecidableLT α] {xs : List α}
    (hchain : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b ∨ b ≤ a) :
    ((sortChainDescProg xs).eval (TimedCompQuery.oracleOf compOracleFn)).Pairwise
      (fun a b ↦ b ≤ a) := by
  simp only [sortChainDescProg, FreeM.eval_bind, eval_mergeSortM, FreeM.eval_pure,
    List.pairwise_map]
  set le : {x // x ∈ xs} → {x // x ∈ xs} → Bool := fun a b ↦
    (do let r ← TimedCompQuery.ask a.1 b.1; pure (r != CompResult.lt)).eval
      (TimedCompQuery.oracleOf compOracleFn)
  have hle_iff : ∀ a b : {x // x ∈ xs}, le a b = true ↔ b.1 ≤ a.1 := by
    intro a b
    simp only [le, FreeM.eval_bind, eval_ask, FreeM.eval_pure, bne_iff_ne, ne_eq,
      compOracleFn_lt_iff]
    constructor
    · intro hnot
      rcases hchain a.1 a.2 b.1 b.2 with hab | hba
      · rcases eq_or_lt_of_le hab with heq | hlt
        · exact heq.symm.le
        · exact absurd hlt hnot
      · exact hba
    · exact not_lt_of_ge
  have htrans : ∀ a b c : {x // x ∈ xs}, le a b = true → le b c = true → le a c = true := by
    intro a b c hab hbc
    exact (hle_iff a c).mpr (le_trans ((hle_iff b c).mp hbc) ((hle_iff a b).mp hab))
  have htotal : ∀ a b : {x // x ∈ xs}, (le a b || le b a) = true := by
    intro a b
    simp only [Bool.or_eq_true, hle_iff]
    rcases hchain a.1 a.2 b.1 b.2 with hab | hba
    · exact Or.inr hab
    · exact Or.inl hba
  exact (List.pairwise_mergeSort htrans htotal xs.attach).imp fun {a b} hab ↦ (hle_iff a b).mp hab

/-- When `xs` is a duplicate-free chain, `sortChainDescProg xs` produces a strictly decreasing
list (`Pairwise (fun a b ↦ b < a)`). -/
theorem eval_sortChainDescProg_strictPairwise {α : Type} [PartialOrder α] [DecidableLT α]
    {xs : List α} (hnd : xs.Nodup) (hchain : ∀ a ∈ xs, ∀ b ∈ xs, a ≤ b ∨ b ≤ a) :
    ((sortChainDescProg xs).eval (TimedCompQuery.oracleOf compOracleFn)).Pairwise
      (fun a b ↦ b < a) := by
  have hpw := eval_sortChainDescProg_pairwise hchain
  have hnd' : ((sortChainDescProg xs).eval (TimedCompQuery.oracleOf compOracleFn)).Pairwise
      (· ≠ ·) :=
    List.nodup_iff_pairwise_ne.mp ((eval_sortChainDescProg_perm compOracleFn xs).nodup_iff.mpr hnd)
  rw [List.pairwise_iff_getElem] at hpw hnd' ⊢
  intro i j hi hj hij
  have hle := hpw i j hi hj hij
  have hne := hnd' i j hi hj hij
  exact lt_of_le_of_ne hle (Ne.symm hne)

/-- Binary search for the largest index `i < n` satisfying an antitone predicate `ask` on `[0, n)`
(assuming `ask 0 = true`), directly reusing `CslibFrontier`'s `Cslib.Query.lowerBoundBy`. -/
def lastIndexTrueProg {α : Type} (ask : ℕ → FreeM (TimedCompQuery α) Bool) (n : ℕ) :
    FreeM (TimedCompQuery α) ℕ := do
  let k ← lowerBoundBy ask 0 n
  pure (k - 1)

/-- Worst-case time bound for `lastIndexTrueProg`: direct corollary of
`Cslib.Query.cost_lowerBoundBy_le`. -/
theorem timedTimeCost_lastIndexTrueProg_le {α : Type} (O : α → α → CompResult)
    (ask : ℕ → FreeM (TimedCompQuery α) Bool) {c n : ℕ}
    (hc : ∀ m, m < n → timedTimeCost O (ask m) ≤ c) :
    timedTimeCost O (lastIndexTrueProg ask n) ≤ c * (Nat.log 2 n + 1) := by
  simp only [lastIndexTrueProg, timedTimeCost_bind, timedTimeCost_pure, add_zero]
  exact timedTimeCost_le_of_cost_le O _ (by
    simpa using cost_lowerBoundBy_le (TimedCompQuery.oracleOf O) timedTimeWeight ask
      (lo := 0) (hi := n) (fun m _ hm ↦ hc m hm))

/-- Correctness of `lastIndexTrueProg`: if `ask` is antitone on `[0, n)` and `ask 0 = true` with
`0 < n`, then `lastIndexTrueProg ask n` returns the unique index `i < n` where `ask i = true` and
`ask m = false` for all `i < m < n`. -/
theorem eval_lastIndexTrueProg_spec {α : Type} (O : α → α → CompResult)
    (ask : ℕ → FreeM (TimedCompQuery α) Bool) {n : ℕ} (hn : 0 < n)
    (h0 : (ask 0).eval (TimedCompQuery.oracleOf O) = true)
    (hmono : ∀ m m', m ≤ m' → m' < n →
      (ask m').eval (TimedCompQuery.oracleOf O) = true →
      (ask m).eval (TimedCompQuery.oracleOf O) = true) :
    let i := (lastIndexTrueProg ask n).eval (TimedCompQuery.oracleOf O)
    i < n ∧
      (ask i).eval (TimedCompQuery.oracleOf O) = true ∧
      (∀ m, i < m → m < n → (ask m).eval (TimedCompQuery.oracleOf O) = false) := by
  simp only [lastIndexTrueProg, FreeM.eval_bind, eval_lowerBoundBy, FreeM.eval_pure]
  obtain ⟨_, hk_le, htrue, hfalse⟩ :=
    Cslib.Algorithms.Lean.lowerBound_spec (fun m ↦ (ask m).eval (TimedCompQuery.oracleOf O))
      (lo := 0) (hi := n) (fun m m' _ hmm' hm' ↦ hmono m m' hmm' hm')
  have hk_le' : Cslib.Algorithms.Lean.lowerBound
      (fun m ↦ (ask m).eval (TimedCompQuery.oracleOf O)) 0 n ≤ n := by
    simpa [Nat.max_eq_right (Nat.zero_le n)] using hk_le
  have hk_pos : 0 < Cslib.Algorithms.Lean.lowerBound
      (fun m ↦ (ask m).eval (TimedCompQuery.oracleOf O)) 0 n := by
    by_contra h0'
    have hkeq : Cslib.Algorithms.Lean.lowerBound
        (fun m ↦ (ask m).eval (TimedCompQuery.oracleOf O)) 0 n = 0 := by omega
    have hf0 := hfalse 0 (by omega) hn
    simp [h0] at hf0
  refine ⟨by omega, htrue _ (Nat.zero_le _) (by omega), fun m hm1 hm2 ↦ hfalse m (by omega) hm2⟩

end ChainSortAndBinarySearch

/-! ## 6. `GET-SUBTREES-OF-CHILDREN` (Section 4, L231–L255) and Centroid Testers -/

section SubtreesOfChildren

/-- Fuel-bounded while loop for `GET-SUBTREES-OF-CHILDREN` (Section 4, L241–L246). -/
def getSubtreesOfChildrenLoop {α : Type} [DecidableEq α] :
    ℕ → List α → FreeM (TimedCompQuery α) (List (List α))
  | 0, _ => pure []
  | fuel + 1, s =>
    match s with
    | [] => pure []
    | _ :: _ => do
      let ox ← getRootProg s
      match ox with
      | none => pure []
      | some x => do
        let (X, s') ← partitionSubtreeProg x s
        let rest ← getSubtreesOfChildrenLoop fuel s'
        pure (X :: rest)

/-- **Algorithm `GET-SUBTREES-OF-CHILDREN` (Section 4, L231–L248)**: given `H` (as a duplicate-free
list `xs`) and `r ∈ H`, computes the list of subtrees of all children of `r` in `O(dn)` time. -/
def getSubtreesOfChildrenProg {α : Type} [DecidableEq α] (r : α) (xs : List α) :
    FreeM (TimedCompQuery α) (List (List α)) := do
  let s ← filterStrictDescProg r xs
  getSubtreesOfChildrenLoop xs.length s

private theorem getSubtreesOfChildrenLoop_spec {α : Type} [PartialOrder α] [DecidableEq α]
    [DecidableLT α] (hT : IsTreePoset α) {H : Finset α} {r : α} :
    ∀ (fuel : ℕ) (A : Finset α) (s : List α),
      s.Nodup →
      A ⊆ children H r →
      s.toFinset = A.biUnion (subtree H) →
      A.card ≤ fuel →
      let C := (getSubtreesOfChildrenLoop fuel s).eval (TimedCompQuery.oracleOf compOracleFn)
      (∀ X ∈ C, X.Nodup ∧ ∃ x ∈ A, X.toFinset = subtree H x) ∧
      (∀ x ∈ A, ∃ X ∈ C, X.toFinset = subtree H x) ∧
      C.length = A.card ∧
      C.Pairwise (fun X Y ↦ Disjoint X.toFinset Y.toFinset) ∧
      timedTimeCost compOracleFn (getSubtreesOfChildrenLoop fuel s) ≤ 2 * A.card * s.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro A s _ _ hsEq hcard
    have hA : A = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    subst hA
    simp only [Finset.biUnion_empty, List.toFinset_eq_empty_iff] at hsEq
    subst hsEq
    simp [getSubtreesOfChildrenLoop]
  | succ fuel ih =>
    intro A s hnd hAsub hsEq hcard
    cases s with
    | nil =>
      have hA : A = ∅ := by
        by_contra hne
        obtain ⟨a, haA⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have haH : a ∈ H := (mem_children_iff.mp (hAsub haA)).2.1
        have haMem : a ∈ A.biUnion (subtree H) :=
          Finset.mem_biUnion.mpr ⟨a, haA, mem_subtree.mpr ⟨haH, le_rfl⟩⟩
        rw [← hsEq] at haMem
        simp at haMem
      subst hA
      simp [getSubtreesOfChildrenLoop]
    | cons h hs =>
      set sl := h :: hs
      have hsl_ne : sl ≠ [] := List.cons_ne_nil h hs
      obtain ⟨x, hxEq, hxMem, hxMax⟩ := eval_getRootProg_spec hsl_ne
      have hxInUnion : x ∈ A.biUnion (subtree H) := hsEq ▸ List.mem_toFinset.mpr hxMem
      obtain ⟨a, haA, hxa⟩ := Finset.mem_biUnion.mp hxInUnion
      have haH : a ∈ H := (mem_children_iff.mp (hAsub haA)).2.1
      have haMem : a ∈ sl.toFinset := by
        rw [hsEq]
        exact Finset.mem_biUnion.mpr ⟨a, haA, mem_subtree.mpr ⟨haH, le_rfl⟩⟩
      have hxle : x ≤ a := (mem_subtree.mp hxa).2
      have hxa_eq : x = a := by
        rcases eq_or_lt_of_le hxle with hEq | hlt
        · exact hEq
        · exact absurd hlt (hxMax.2 a haMem)
      subst hxa_eq
      set part := (partitionSubtreeProg x sl).eval (TimedCompQuery.oracleOf compOracleFn)
      set X := part.1
      set s' := part.2
      have hndPair := nodup_eval_partitionSubtreeProg x hnd
      have hndX : X.Nodup := hndPair.1
      have hnds' : s'.Nodup := hndPair.2
      have hXset : X.toFinset = subtree H x := by
        ext z
        simp only [X, part, List.mem_toFinset, mem_eval_partitionSubtreeProg_fst, mem_subtree]
        constructor
        · intro ⟨hz, hzx⟩
          have hzU : z ∈ A.biUnion (subtree H) := hsEq ▸ List.mem_toFinset.mpr hz
          obtain ⟨b, _, hzb⟩ := Finset.mem_biUnion.mp hzU
          exact ⟨(mem_subtree.mp hzb).1, hzx⟩
        · intro ⟨hzH, hzx⟩
          have hzU : z ∈ A.biUnion (subtree H) :=
            Finset.mem_biUnion.mpr ⟨x, haA, mem_subtree.mpr ⟨hzH, hzx⟩⟩
          exact ⟨List.mem_toFinset.mp (hsEq.symm ▸ hzU), hzx⟩
      have hs'set : s'.toFinset = (A.erase x).biUnion (subtree H) := by
        ext z
        simp only [s', part, List.mem_toFinset, mem_eval_partitionSubtreeProg_snd,
          Finset.mem_biUnion, Finset.mem_erase]
        constructor
        · intro ⟨hz, hnot⟩
          have hzU : z ∈ A.biUnion (subtree H) := hsEq ▸ List.mem_toFinset.mpr hz
          obtain ⟨b, hbA, hzb⟩ := Finset.mem_biUnion.mp hzU
          have hbx : b ≠ x := fun hEq ↦ hnot (hEq ▸ (mem_subtree.mp hzb).2)
          exact ⟨b, ⟨hbx, hbA⟩, hzb⟩
        · intro ⟨b, ⟨hbx, hbA⟩, hzb⟩
          have hzU : z ∈ A.biUnion (subtree H) := Finset.mem_biUnion.mpr ⟨b, hbA, hzb⟩
          have hdisj := hT.disjoint_subtree_of_children (mem_children_iff.mp (hAsub hbA))
            (mem_children_iff.mp (hAsub haA)) hbx
          have hnot : ¬ z ≤ x := fun hzx ↦
            Finset.disjoint_left.mp hdisj hzb (mem_subtree.mpr ⟨(mem_subtree.mp hzb).1, hzx⟩)
          exact ⟨List.mem_toFinset.mp (hsEq.symm ▸ hzU), hnot⟩
      have hA'sub : A.erase x ⊆ children H r := Finset.Subset.trans (Finset.erase_subset x A) hAsub
      have hA'card : (A.erase x).card = A.card - 1 := Finset.card_erase_of_mem haA
      have hApos : 0 < A.card := Finset.card_pos.mpr ⟨x, haA⟩
      have hlen_s' : s'.length ≤ sl.length := by
        have := length_eval_partitionSubtreeProg_add x sl
        dsimp only [s', part]
        omega
      obtain ⟨ihMem, ihCov, ihLen, ihPw, ihCost⟩ :=
        ih (A.erase x) s' hnds' hA'sub hs'set (by omega)
      have heval : (getSubtreesOfChildrenLoop (fuel + 1) sl).eval
            (TimedCompQuery.oracleOf compOracleFn) =
          X :: (getSubtreesOfChildrenLoop fuel s').eval (TimedCompQuery.oracleOf compOracleFn) := by
        dsimp only [sl, getSubtreesOfChildrenLoop]
        rw [FreeM.eval_bind, hxEq]
        simp only [FreeM.eval_bind, FreeM.eval_pure]
        rfl
      have hcost : timedTimeCost compOracleFn (getSubtreesOfChildrenLoop (fuel + 1) sl) =
          timedTimeCost compOracleFn (getRootProg sl) +
          timedTimeCost compOracleFn (partitionSubtreeProg x sl) +
          timedTimeCost compOracleFn (getSubtreesOfChildrenLoop fuel s') := by
        dsimp only [sl, getSubtreesOfChildrenLoop]
        rw [timedTimeCost_bind, hxEq]
        simp only [timedTimeCost_bind, timedTimeCost_pure, add_zero]
        rw [Nat.add_assoc]
      rw [heval]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro Y hY
        rcases List.mem_cons.mp hY with rfl | hY'
        · exact ⟨hndX, x, haA, hXset⟩
        · obtain ⟨hndY, b, hb, hYeq⟩ := ihMem Y hY'
          exact ⟨hndY, b, Finset.mem_of_mem_erase hb, hYeq⟩
      · intro b hbA
        by_cases hbx : b = x
        · subst hbx; exact ⟨X, List.mem_cons_self .., hXset⟩
        · obtain ⟨Y, hY, hYeq⟩ := ihCov b (Finset.mem_erase.mpr ⟨hbx, hbA⟩)
          exact ⟨Y, List.mem_cons_of_mem X hY, hYeq⟩
      · simp only [List.length_cons, ihLen, hA'card]
        omega
      · rw [List.pairwise_cons]
        refine ⟨fun Y hY ↦ ?_, ihPw⟩
        obtain ⟨_, b, hb, hYeq⟩ := ihMem Y hY
        rw [hXset, hYeq]
        exact hT.disjoint_subtree_of_children (mem_children_iff.mp (hAsub haA))
          (mem_children_iff.mp (hAsub (Finset.mem_of_mem_erase hb)))
          (Finset.ne_of_mem_erase hb).symm
      · rw [hcost]
        have hc1 := timedTimeCost_getRootProg_le compOracleFn sl
        have hc2 := timedTimeCost_partitionSubtreeProg compOracleFn x sl
        have hstep1 : 2 * (A.erase x).card * s'.length ≤ 2 * (A.card - 1) * sl.length := by
          rw [hA'card]
          exact Nat.mul_le_mul_left _ hlen_s'
        have hmul : 2 * (A.card - 1) * sl.length + 2 * sl.length = 2 * A.card * sl.length := by
          have : (A.card - 1) + 1 = A.card := by omega
          calc 2 * (A.card - 1) * sl.length + 2 * sl.length
              = 2 * ((A.card - 1) + 1) * sl.length := by ring
            _ = 2 * A.card * sl.length := by rw [this]
        omega

/-- **Lemma (Section 4, L250–L255)**: `GET-SUBTREES-OF-CHILDREN` (`getSubtreesOfChildrenProg r xs`)
correctly outputs a duplicate-free list of the exact subtrees of all children of `r` in `H`, in
worst-case time at most `(2 * maxTreeDeg H + 1) * H.card` (`O(dn)`). -/
theorem getSubtreesOfChildrenProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} {r : α} (hrH : r ∈ H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) :
    let C := (getSubtreesOfChildrenProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)
    (∀ X ∈ C, X.Nodup ∧ ∃ x ∈ children H r, X.toFinset = subtree H x) ∧
    (∀ x ∈ children H r, ∃ X ∈ C, X.toFinset = subtree H x) ∧
    C.length = (children H r).card ∧
    C.Pairwise (fun X Y ↦ Disjoint X.toFinset Y.toFinset) ∧
    timedTimeCost compOracleFn (getSubtreesOfChildrenProg r xs) ≤
      (2 * maxTreeDeg H + 1) * H.card := by
  set s := (filterStrictDescProg r xs).eval (TimedCompQuery.oracleOf compOracleFn)
  have hnds : s.Nodup := nodup_eval_filterStrictDescProg r hnd
  have hsset : s.toFinset = (children H r).biUnion (subtree H) := by
    rw [← hT.descendants_eq_biUnion_children hrH]
    ext x
    simp only [s, List.mem_toFinset, mem_eval_filterStrictDescProg, mem_descendants, ← hxs]
  have hlen_xs : xs.length = H.card := by rw [← hxs, List.toFinset_card_of_nodup hnd]
  have hlen_s : s.length ≤ H.card := by
    rw [← List.toFinset_card_of_nodup hnds, hsset, ← hT.descendants_eq_biUnion_children hrH]
    exact Finset.card_le_card (fun z hz ↦ (mem_descendants.mp hz).1)
  have hch_le_H : (children H r).card ≤ xs.length := by
    rw [hlen_xs]
    exact Finset.card_le_card (fun z hz ↦ (mem_children_iff.mp hz).2.1)
  have hch_le_d : (children H r).card ≤ maxTreeDeg H := card_children_le_maxTreeDeg hrH
  obtain ⟨h1, h2, h3, h4, hcost⟩ :=
    getSubtreesOfChildrenLoop_spec hT xs.length (children H r) s hnds Finset.Subset.rfl
      hsset hch_le_H
  simp only [getSubtreesOfChildrenProg, FreeM.eval_bind]
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [timedTimeCost_bind, timedTimeCost_filterStrictDescProg]
  have hmul : 2 * (children H r).card * s.length ≤ 2 * maxTreeDeg H * H.card := by
    calc 2 * (children H r).card * s.length
        ≤ 2 * maxTreeDeg H * s.length :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hch_le_d)
      _ ≤ 2 * maxTreeDeg H * H.card := Nat.mul_le_mul_left _ hlen_s
  calc xs.length + timedTimeCost compOracleFn (getSubtreesOfChildrenLoop xs.length s)
      ≤ H.card + 2 * (children H r).card * s.length := by omega
    _ ≤ H.card + 2 * maxTreeDeg H * H.card := Nat.add_le_add_left hmul _
    _ = (2 * maxTreeDeg H + 1) * H.card := by ring

/-- Test whether `c ∈ H` is a centroid of `H` in `O(dn)` time (Section 4, L256). -/
def isCentroidProg {α : Type} [DecidableEq α] (xs : List α) (c : α) :
    FreeM (TimedCompQuery α) Bool := do
  let sz ← countSubtreeInProg c xs
  let chi ← getSubtreesOfChildrenProg c xs
  pure (decide (xs.length ≤ 2 * sz) && chi.all fun X ↦ decide (2 * X.length < xs.length))

/-- Correctness and `(2 * maxTreeDeg H + 2) * H.card` (`O(dn)`) time bound for `isCentroidProg`. -/
theorem isCentroidProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} {c : α} (hcH : c ∈ H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) :
    ((isCentroidProg xs c).eval (TimedCompQuery.oracleOf compOracleFn) = true ↔ IsCentroid H c) ∧
    timedTimeCost compOracleFn (isCentroidProg xs c) ≤ (2 * maxTreeDeg H + 2) * H.card := by
  have hlen_xs : xs.length = H.card := by rw [← hxs, List.toFinset_card_of_nodup hnd]
  have hsz := eval_countSubtreeInProg_eq_card c hnd
  rw [hxs] at hsz
  obtain ⟨hMem, hCov, _, _, hCostChi⟩ := getSubtreesOfChildrenProg_spec hT hcH hnd hxs
  constructor
  · simp only [isCentroidProg, FreeM.eval_bind, FreeM.eval_pure, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, hsz, hlen_xs, IsCentroid]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨hcH, h1, fun x hx ↦ ?_⟩
      obtain ⟨X, hXC, hXeq⟩ := hCov x hx
      obtain ⟨hndX, _, _, _⟩ := hMem X hXC
      have hXlen : X.length = (subtree H x).card := by
        rw [← hXeq, List.toFinset_card_of_nodup hndX]
      simpa [hXlen] using h2 X hXC
    · intro ⟨_, h1, h2⟩
      refine ⟨h1, fun X hXC ↦ ?_⟩
      obtain ⟨hndX, x, hx, hXeq⟩ := hMem X hXC
      have hXlen : X.length = (subtree H x).card := by
        rw [← hXeq, List.toFinset_card_of_nodup hndX]
      rw [hXlen]
      exact h2 x hx
  · simp only [isCentroidProg, timedTimeCost_bind, timedTimeCost_countSubtreeInProg,
      timedTimeCost_pure, add_zero, hlen_xs]
    calc H.card + timedTimeCost compOracleFn (getSubtreesOfChildrenProg c xs)
        ≤ H.card + (2 * maxTreeDeg H + 1) * H.card := Nat.add_le_add_left hCostChi _
      _ = (2 * maxTreeDeg H + 2) * H.card := by ring

/-- Test whether `c ∈ H` is a pseudo-centroid of `H` in `O(dn)` time (Section 5, L479). -/
def isPseudoCentroidProg {α : Type} [DecidableEq α] (xs : List α) (c : α) :
    FreeM (TimedCompQuery α) Bool := do
  let sz ← countSubtreeInProg c xs
  let chi ← getSubtreesOfChildrenProg c xs
  pure (decide (xs.length ≤ 4 * sz) && chi.all fun X ↦ decide (2 * X.length < xs.length))

/-- Correctness and `(2 * maxTreeDeg H + 2) * H.card` (`O(dn)`) time bound for
`isPseudoCentroidProg`. -/
theorem isPseudoCentroidProg_spec {α : Type} [PartialOrder α] [DecidableEq α] [DecidableLT α]
    (hT : IsTreePoset α) {H : Finset α} {c : α} (hcH : c ∈ H)
    {xs : List α} (hnd : xs.Nodup) (hxs : xs.toFinset = H) :
    ((isPseudoCentroidProg xs c).eval (TimedCompQuery.oracleOf compOracleFn) = true ↔
      IsPseudoCentroid H c) ∧
    timedTimeCost compOracleFn (isPseudoCentroidProg xs c) ≤ (2 * maxTreeDeg H + 2) * H.card := by
  have hlen_xs : xs.length = H.card := by rw [← hxs, List.toFinset_card_of_nodup hnd]
  have hsz := eval_countSubtreeInProg_eq_card c hnd
  rw [hxs] at hsz
  obtain ⟨hMem, hCov, _, _, hCostChi⟩ := getSubtreesOfChildrenProg_spec hT hcH hnd hxs
  constructor
  · simp only [isPseudoCentroidProg, FreeM.eval_bind, FreeM.eval_pure, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, hsz, hlen_xs, IsPseudoCentroid]
    constructor
    · intro ⟨h1, h2⟩
      refine ⟨hcH, h1, fun x hx ↦ ?_⟩
      obtain ⟨X, hXC, hXeq⟩ := hCov x hx
      obtain ⟨hndX, _, _, _⟩ := hMem X hXC
      have hXlen : X.length = (subtree H x).card := by
        rw [← hXeq, List.toFinset_card_of_nodup hndX]
      simpa [hXlen] using h2 X hXC
    · intro ⟨_, h1, h2⟩
      refine ⟨h1, fun X hXC ↦ ?_⟩
      obtain ⟨hndX, x, hx, hXeq⟩ := hMem X hXC
      have hXlen : X.length = (subtree H x).card := by
        rw [← hXeq, List.toFinset_card_of_nodup hndX]
      rw [hXlen]
      exact h2 x hx
  · simp only [isPseudoCentroidProg, timedTimeCost_bind, timedTimeCost_countSubtreeInProg,
      timedTimeCost_pure, add_zero, hlen_xs]
    calc H.card + timedTimeCost compOracleFn (getSubtreesOfChildrenProg c xs)
        ≤ H.card + (2 * maxTreeDeg H + 1) * H.card := Nat.add_le_add_left hCostChi _
      _ = (2 * maxTreeDeg H + 2) * H.card := by ring

end SubtreesOfChildren

end Papers.arxiv_2205_15912
