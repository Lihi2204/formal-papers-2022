module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Paging.LRU
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Multiset.Bind
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Data Movement Distance Framework and LRU Reuse Distance

This module formalizes Section 3 of Wesley Smith, Aidan Goldfarb, and Chen Ding,
*Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication*
(`arXiv:2203.02536`, `main.tex` lines 222–259).

## Main definitions

* `lruStackStep` and `lruStack`: unbounded recency-ordered LRU stack (most recently used first).
* `prevAccess`: index of the most recent previous access to `tr[t]` before time `t`.
* `reuseDist`: exact 1-based reuse distance (`ℕ∞`, with `⊤` for cold misses) counting the number
  of distinct memory locations in the closed window `[prev, t]` (`main.tex:224-230`).
* `reuseDistMultiset`: multiset of finite reuse distances in an access trace.
* `dmd` and `traceDmd`: Data Movement Distance `∑ i, √(d i)` (Definition 1, `def:dmd`,
  `main.tex:241-247`).
* `missRatio`: LRU cache miss ratio on a trace (`main.tex:234`).

## Main results

* `lruRun_eq_take_lruStack`: connects `Cslib.DataStructure.Paging.lruRun` to the prefix of the
  unbounded LRU stack.
* `reuseDist_eq_idxOf_lruStack`: proves the window-cardinality reuse distance equals the 1-based
  LRU stack position.
* `lruFaults_eq_card_reuseDist_gt` and `missRatio_eq_prob_reuseDist_gt`: exact interconvertibility
  `MR(c) = P(rd > c)` (`main.tex:234`) using `Cslib.DataStructure.Paging.lruFaults`.
* `example_abbca_b` and `example_abbca_a`: verifies the `abbca` example (`main.tex:228-230`).
* `dmd_bounds_exact` and `dmd_bounds_asymptotic`: Theorem 1 (`main.tex:249-256`).
-/

public section

namespace Papers.arxiv_2203_02536

open Cslib.DataStructure.Paging

section ReuseDistance

variable {α : Type} [DecidableEq α]

/-- Advance the unbounded recency-ordered LRU stack (most recently used first) on datum `p`. -/
def lruStackStep (q : List α) (p : α) : List α :=
  p :: q.erase p

/-- Unbounded LRU stack after processing a trace `tr` from empty memory. -/
def lruStack (tr : List α) : List α :=
  tr.foldl lruStackStep []

/-- The most recent index `s < t` at which `tr[s] = tr[t]`, if one exists. -/
def prevAccess (tr : List α) (t : ℕ) : Option ℕ :=
  if ht : t < tr.length then
    (List.range t).reverse.find? (fun s ↦
      if hs : s < tr.length then tr[s] = tr[t] else false)
  else
    none

/-- Exact 1-based reuse distance (`ℕ∞`) of the access at position `t` in trace `tr`
(`main.tex:224-230`): counts the distinct memory locations accessed in the closed window from the
most recent prior use of `tr[t]` through `t`, or `⊤` if `t` is a cold (first) access or out of
bounds. -/
def reuseDist (tr : List α) (t : ℕ) : ℕ∞ :=
  match prevAccess tr t with
  | none => ⊤
  | some s => (((tr.drop s).take (t - s + 1)).toFinset.card : ℕ)

/-- List of finite reuse distances incurred at all non-cold accesses of trace `tr`. -/
def reuseDistList (tr : List α) : List ℕ :=
  (List.range tr.length).filterMap fun t ↦
    match prevAccess tr t with
    | none => none
    | some s => some ((tr.drop s).take (t - s + 1)).toFinset.card

/-- Multiset of finite reuse distances incurred across a memory access trace `tr`. -/
def reuseDistMultiset (tr : List α) : Multiset ℕ :=
  (reuseDistList tr : Multiset ℕ)

/-- Exact LRU miss ratio `MR(c)` for a fully-associative LRU cache of capacity `c`
(`main.tex:234`), built directly on `Cslib.DataStructure.Paging.lruFaults`. -/
noncomputable def missRatio (c : ℕ) (tr : List α) : ℝ :=
  (lruFaults c [] tr : ℝ) / (tr.length : ℝ)

@[simp]
theorem lruStack_nil : lruStack ([] : List α) = [] := by
  simp [lruStack]

theorem lruStack_concat (tr : List α) (p : α) :
    lruStack (tr ++ [p]) = lruStackStep (lruStack tr) p := by
  simp [lruStack, List.foldl_append]

private theorem idxOf_eq_of_nodup {l : List α} (hl : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.idxOf (l[i]'hi) = i := by
  have hmem : l[i]'hi ∈ l := List.getElem_mem hi
  have hlt : l.idxOf (l[i]'hi) < l.length := List.idxOf_lt_length_of_mem hmem
  exact (List.Nodup.getElem_inj_iff hl).mp (List.getElem_idxOf hlt)

private theorem lruStackStep_nodup {q : List α} (hq : q.Nodup) (p : α) :
    (lruStackStep q p).Nodup := by
  simp only [lruStackStep, List.nodup_cons]
  exact ⟨hq.not_mem_erase, hq.erase p⟩

private theorem lruStack_nodup (tr : List α) : (lruStack tr).Nodup := by
  induction tr using List.reverseRecOn with
  | nil => simp [lruStack]
  | append_singleton tr p ih =>
    rw [lruStack_concat]
    exact lruStackStep_nodup ih p

private theorem mem_lruStackStep {q : List α} {p x : α} :
    x ∈ lruStackStep q p ↔ x = p ∨ x ∈ q := by
  simp only [lruStackStep, List.mem_cons]
  by_cases hxp : x = p
  · simp [hxp]
  · simp [hxp, List.mem_erase_of_ne hxp]

/-- Membership in `lruStack tr` coincides with membership in `tr`. -/
theorem mem_lruStack {tr : List α} {x : α} : x ∈ lruStack tr ↔ x ∈ tr := by
  induction tr using List.reverseRecOn with
  | nil => simp [lruStack]
  | append_singleton tr p ih =>
    rw [lruStack_concat, mem_lruStackStep, ih, List.mem_append, List.mem_singleton]
    tauto

private theorem take_erase_of_not_mem_take {q : List α} {p : α} {k : ℕ}
    (hp : p ∉ q.take k) : (q.erase p).take k = q.take k := by
  induction q generalizing k with
  | nil => simp
  | cons a qs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.mem_cons, not_or] at hp
      have hne : (a == p) = false := beq_false_of_ne (Ne.symm hp.1)
      simp only [List.erase_cons, hne, List.take_succ_cons]
      exact congrArg (a :: ·) (ih hp.2)

private theorem take_erase_of_mem_take {q : List α} (hq : q.Nodup) {p : α} {k : ℕ}
    (hp : p ∈ q.take (k + 1)) : (q.erase p).take k = (q.take (k + 1)).erase p := by
  induction q generalizing k with
  | nil => simp at hp
  | cons a qs ih =>
    simp only [List.take_succ_cons, List.mem_cons] at hp
    have ⟨_, hqs⟩ := List.nodup_cons.mp hq
    by_cases hap : a = p
    · subst hap
      simp [List.erase_cons_head]
    · have hne : (a == p) = false := beq_false_of_ne hap
      have hp' : p ∈ qs.take k := hp.resolve_left (Ne.symm hap)
      cases k with
      | zero => simp at hp'
      | succ k' =>
        simp only [List.erase_cons, hne, List.take_succ_cons]
        exact congrArg (a :: ·) (ih hqs hp')

private theorem lruNext_take (c : ℕ) {q : List α} (hq : q.Nodup) (p : α) :
    lruNext c (q.take c) p = (lruStackStep q p).take c := by
  cases c with
  | zero =>
    simp [lruNext, lruStackStep]
  | succ c' =>
    simp only [lruNext, lruStackStep, List.take_succ_cons]
    split_ifs with hp
    · rw [take_erase_of_mem_take hq hp]
    · have hp' : p ∉ q.take c' := fun h ↦ by
        apply hp
        have hsub : q.take c' = (q.take (c' + 1)).take c' := by
          rw [List.take_take, Nat.min_eq_left (Nat.le_succ c')]
        rw [hsub] at h
        exact List.mem_of_mem_take h
      rw [take_erase_of_not_mem_take hp', List.take_take, Nat.min_eq_left (Nat.le_succ c')]

private theorem lruRun_take_aux (c : ℕ) {q : List α} (hq : q.Nodup) (tr : List α) :
    lruRun c (q.take c) tr = (tr.foldl lruStackStep q).take c := by
  induction tr generalizing q with
  | nil => simp [lruRun]
  | cons p ps ih =>
    simp only [lruRun_cons, List.foldl_cons]
    rw [lruNext_take c hq p]
    exact ih (lruStackStep_nodup hq p)

/-- Running bounded-capacity `Cslib.DataStructure.Paging.lruRun` from an empty cache produces the
top `c` entries of `lruStack tr`. -/
theorem lruRun_eq_take_lruStack (c : ℕ) (tr : List α) :
    lruRun c [] tr = (lruStack tr).take c := by
  simpa [lruStack] using lruRun_take_aux c List.nodup_nil tr

private theorem lruFaults_append (c : ℕ) (q tr₁ tr₂ : List α) :
    lruFaults c q (tr₁ ++ tr₂) =
      lruFaults c q tr₁ + lruFaults c (lruRun c q tr₁) tr₂ := by
  induction tr₁ generalizing q with
  | nil => simp [lruFaults, lruRun]
  | cons p ps ih =>
    simp only [List.cons_append, lruFaults_cons, lruRun_cons]
    rw [ih (lruNext c q p), Nat.add_assoc]

/-- Decomposition of `lruFaults` as a count over trace indices. -/
theorem lruFaults_eq_card_not_mem (c : ℕ) (tr : List α) :
    lruFaults c [] tr =
      ((Finset.range tr.length).filter fun t ↦
        if ht : t < tr.length then tr[t] ∉ lruRun c [] (tr.take t) else false).card := by
  induction tr using List.reverseRecOn with
  | nil => simp [lruFaults]
  | append_singleton tr p ih =>
    rw [lruFaults_append, ih, lruFaults_cons, lruFaults_nil, Nat.add_zero]
    have hlen_eq : (tr ++ [p]).length = tr.length + 1 := by simp
    have hlt : tr.length < (tr ++ [p]).length := by omega
    have hget : (tr ++ [p])[tr.length]'hlt = p := by simp
    have htake : (tr ++ [p]).take tr.length = tr := by simp
    have hsplit :
        (Finset.range (tr ++ [p]).length).filter (fun t ↦
          if ht : t < (tr ++ [p]).length then
            (tr ++ [p])[t] ∉ lruRun c [] ((tr ++ [p]).take t)
          else false) =
        (insert tr.length (Finset.range tr.length)).filter (fun t ↦
          if ht : t < (tr ++ [p]).length then
            (tr ++ [p])[t] ∉ lruRun c [] ((tr ++ [p]).take t)
          else false) := by
      congr 1
      rw [hlen_eq, Finset.range_add_one]
    rw [hsplit, Finset.filter_insert]
    have hfilter :
        (Finset.range tr.length).filter (fun t ↦
          if ht : t < (tr ++ [p]).length then
            (tr ++ [p])[t] ∉ lruRun c [] ((tr ++ [p]).take t)
          else false) =
        (Finset.range tr.length).filter (fun t ↦
          if ht : t < tr.length then tr[t] ∉ lruRun c [] (tr.take t) else false) := by
      apply Finset.filter_congr
      intro t ht
      have ht' : t < tr.length := Finset.mem_range.mp ht
      have ht'' : t < (tr ++ [p]).length := Nat.lt_trans ht' hlt
      simp only [ht', ht'', ↓reduceDIte, List.getElem_append_left ht',
        List.take_append_of_le_length (Nat.le_of_lt ht')]
    rw [hfilter]
    by_cases hp : p ∈ lruRun c [] tr
    · simp [hget, htake, hp]
    · simp [hget, htake, hp, Nat.add_comm]

/-- Characterization of `prevAccess tr t = some s`: `s < t`, `tr[s] = tr[t]`, and `tr[t]` does not
occur strictly between `s` and `t`. -/
theorem prevAccess_eq_some_iff {tr : List α} {t s : ℕ} :
    prevAccess tr t = some s ↔
      ∃ (ht : t < tr.length) (hs : s < t),
        tr[s]'(Nat.lt_trans hs ht) = tr[t]'ht ∧
        ∀ r, s < r → (hr : r < t) → tr[r]'(Nat.lt_trans hr ht) ≠ tr[t]'ht := by
  unfold prevAccess
  split_ifs with ht
  · rw [List.find?_eq_some_iff_append]
    constructor
    · rintro ⟨hpred, xs, ys, heq, hxs⟩
      have hmem : s ∈ (List.range t).reverse := by rw [heq]; simp
      have hs : s < t := List.mem_range.mp (List.mem_reverse.mp hmem)
      have hs_len : s < tr.length := Nat.lt_trans hs ht
      simp only [hs_len, ↓reduceDIte, decide_eq_true_eq] at hpred
      refine ⟨ht, hs, hpred, ?_⟩
      intro r hsr hrt
      have hr_len : r < tr.length := Nat.lt_trans hrt ht
      have hnodup : (List.range t).reverse.Nodup := List.nodup_reverse.mpr List.nodup_range
      have hpos_r : (List.range t).reverse.idxOf r = t - 1 - r := by
        have hidx : t - 1 - r < (List.range t).reverse.length := by simp; omega
        have hget : (List.range t).reverse[t - 1 - r]'hidx = r := by
          rw [List.getElem_reverse]; simp only [List.length_range, List.getElem_range]; omega
        simpa [hget] using idxOf_eq_of_nodup hnodup hidx
      have hpos_s : (List.range t).reverse.idxOf s = t - 1 - s := by
        have hidx : t - 1 - s < (List.range t).reverse.length := by simp; omega
        have hget : (List.range t).reverse[t - 1 - s]'hidx = s := by
          rw [List.getElem_reverse]; simp only [List.length_range, List.getElem_range]; omega
        simpa [hget] using idxOf_eq_of_nodup hnodup hidx
      have hmem_r : r ∈ xs := by
        have hidx_lt : (List.range t).reverse.idxOf r < (List.range t).reverse.idxOf s := by
          omega
        rw [heq] at hnodup hidx_lt
        have hs_not_xs : s ∉ xs := fun hmem' ↦
          (List.nodup_append.mp hnodup).2.2 s hmem' s (by simp) rfl
        have hidx_s : (xs ++ s :: ys).idxOf s = xs.length := by
          rw [List.idxOf_append_of_notMem hs_not_xs, List.idxOf_cons_self, Nat.add_zero]
        rw [hidx_s] at hidx_lt
        by_contra hr_not_xs
        rw [List.idxOf_append_of_notMem hr_not_xs] at hidx_lt
        omega
      have hfalse := hxs r hmem_r
      simp only [hr_len, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not] at hfalse
      exact hfalse
    · rintro ⟨_, hs, hget, hmax⟩
      have hs_len : s < tr.length := Nat.lt_trans hs ht
      refine ⟨by simp [hs_len, hget], ?_⟩
      have hidx : t - 1 - s < (List.range t).reverse.length := by simp; omega
      have hget_rev : (List.range t).reverse[t - 1 - s]'hidx = s := by
        rw [List.getElem_reverse]; simp only [List.length_range, List.getElem_range]; omega
      refine ⟨(List.range t).reverse.take (t - 1 - s),
        (List.range t).reverse.drop (t - 1 - s + 1), ?_, ?_⟩
      · have hsplit := List.take_append_drop (t - 1 - s) (List.range t).reverse
        have hdrop : (List.range t).reverse.drop (t - 1 - s) =
            s :: (List.range t).reverse.drop (t - 1 - s + 1) := by
          rw [List.drop_eq_getElem_cons hidx, hget_rev]
        rw [← hdrop, hsplit]
      · intro r hr
        rw [List.mem_iff_getElem] at hr
        rcases hr with ⟨i, hi, rfl⟩
        have hi_lt : i < t - 1 - s := by
          rw [List.length_take] at hi; simp only [List.length_reverse, List.length_range] at hi
          omega
        rw [List.getElem_take, List.getElem_reverse]
        simp only [List.length_range, List.getElem_range]
        have hsr : s < t - 1 - i := by omega
        have hrt : t - 1 - i < t := by omega
        have hr_len : t - 1 - i < tr.length := Nat.lt_trans hrt ht
        simp only [hr_len, ↓reduceDIte, Bool.not_eq_true', decide_eq_false_iff_not]
        exact hmax (t - 1 - i) hsr hrt
  · simp [ht]

/-- `prevAccess tr t = none` iff `t` is out of bounds or `tr[t]` never occurred before `t`. -/
theorem prevAccess_eq_none_iff {tr : List α} {t : ℕ} :
    prevAccess tr t = none ↔
      (ht : t < tr.length) → ∀ s (hs : s < t), tr[s]'(Nat.lt_trans hs ht) ≠ tr[t]'ht := by
  unfold prevAccess
  split_ifs with ht
  · rw [List.find?_eq_none]
    constructor
    · intro h _ s hs
      have hmem : s ∈ (List.range t).reverse := List.mem_reverse.mpr (List.mem_range.mpr hs)
      have h1 := h s hmem
      have hs_len : s < tr.length := Nat.lt_trans hs ht
      simpa [hs_len] using h1
    · intro h s hmem
      have hs : s < t := List.mem_range.mp (List.mem_reverse.mp hmem)
      have hs_len : s < tr.length := Nat.lt_trans hs ht
      simpa [hs_len] using h ht s hs
  · simp [ht]

private theorem lruStack_idxOf_cons_eq_card (tr : List α) {p : α} (hp : p ∈ tr) :
    ∀ s (hs : s < tr.length), tr[s]'hs = p →
      (∀ r (hr : r < tr.length), s < r → tr[r]'hr ≠ p) →
      (lruStack tr).idxOf p + 1 = (tr.drop s).toFinset.card := by
  induction tr using List.reverseRecOn generalizing p with
  | nil => simp at hp
  | append_singleton tr a ih =>
    intro s hs hget hlast
    rw [lruStack_concat]
    by_cases hs_eq : s = tr.length
    · subst hs_eq
      have hap : a = p := by simpa using hget
      subst hap
      simp [lruStackStep]
    · have hs_lt : s < tr.length := by
        simp only [List.length_append, List.length_singleton] at hs; omega
      have hget' : tr[s]'hs_lt = p := by simpa [List.getElem_append_left hs_lt] using hget
      have hne : a ≠ p := by
        have h := hlast tr.length (by simp) hs_lt
        simpa using h
      have hlast' : ∀ r (hr : r < tr.length), s < r → tr[r]'hr ≠ p := by
        intro r hr hsr
        have h := hlast r (by simp; omega) hsr
        simpa [List.getElem_append_left hr] using h
      have hp_tr : p ∈ tr := List.mem_iff_getElem.mpr ⟨s, hs_lt, hget'⟩
      have hih := ih hp_tr s hs_lt hget' hlast'
      have hdrop : (tr ++ [a]).drop s = tr.drop s ++ [a] := by
        rw [List.drop_append_of_le_length (Nat.le_of_lt hs_lt)]
      rw [hdrop, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
      have hnodup : (lruStack tr).Nodup := lruStack_nodup tr
      have hp_stack : p ∈ lruStack tr := mem_lruStack.mpr hp_tr
      by_cases ha_in : a ∈ tr.drop s
      · have ha_finset : a ∈ (tr.drop s).toFinset := List.mem_toFinset.mpr ha_in
        rw [Finset.union_insert, Finset.union_empty, Finset.insert_eq_of_mem ha_finset]
        have ha_tr : a ∈ tr := List.mem_of_mem_drop ha_in
        have ha_stack : a ∈ lruStack tr := mem_lruStack.mpr ha_tr
        have ha_idx_lt : (lruStack tr).idxOf a < (lruStack tr).idxOf p := by
          have ha_prev : ∃ r, ∃ hr : r < tr.length, s < r ∧ tr[r]'hr = a := by
            rw [List.mem_iff_getElem] at ha_in
            rcases ha_in with ⟨j, hj, hj_eq⟩
            have hj_lt : s + j < tr.length := by
              rw [List.length_drop] at hj; omega
            have hj_get : tr[s + j]'hj_lt = a := by simpa [List.getElem_drop] using hj_eq
            have hj_pos : 0 < j := by
              by_contra h0
              have hj0 : j = 0 := by omega
              subst hj0
              exact hne (by simpa [hget'] using hj_get.symm)
            exact ⟨s + j, hj_lt, by omega, hj_get⟩
          have hfind : ∃ sₐ, ∃ hsa : sₐ < tr.length, tr[sₐ]'hsa = a ∧
              ∀ r (hr : r < tr.length), sₐ < r → tr[r]'hr ≠ a := by
            have hne_set : (Finset.filter (fun r ↦ if hr : r < tr.length then tr[r] = a else false)
                (Finset.range tr.length)).Nonempty := by
              rcases ha_prev with ⟨r, hr, _, hreq⟩
              exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp [hr, hreq]⟩⟩
            let sₐ := (Finset.filter (fun r ↦ if hr : r < tr.length then tr[r] = a else false)
              (Finset.range tr.length)).max' hne_set
            have hsₐ_mem := Finset.max'_mem _ hne_set
            rw [Finset.mem_filter, Finset.mem_range] at hsₐ_mem
            rcases hsₐ_mem with ⟨hsₐ_lt, hsₐ_eq⟩
            simp only [hsₐ_lt, ↓reduceDIte] at hsₐ_eq
            refine ⟨sₐ, hsₐ_lt, hsₐ_eq, fun r hr hgt hreq ↦ ?_⟩
            have hr_mem : r ∈ Finset.filter
                (fun r ↦ if hr : r < tr.length then tr[r] = a else false)
                (Finset.range tr.length) :=
              Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp [hr, hreq]⟩
            have hle := Finset.le_max' _ r hr_mem
            omega
          rcases hfind with ⟨sₐ, hsa, hsa_eq, hsa_last⟩
          have hs_lt_sa : s < sₐ := by
            rcases ha_prev with ⟨r, hr, hsr, hreq⟩
            by_contra hle
            have hlt_r : sₐ < r := by
              have hne_sr : sₐ ≠ r := fun h ↦ by
                have : s < sₐ := h ▸ hsr
                omega
              omega
            exact hsa_last r hr hlt_r hreq
          have hih_a := ih ha_tr sₐ hsa hsa_eq hsa_last
          have hsub : (tr.drop sₐ).toFinset ⊂ (tr.drop s).toFinset := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨?_, ?_⟩
            · intro x hx
              rw [List.mem_toFinset, List.mem_iff_getElem] at hx ⊢
              rcases hx with ⟨j, hj, rfl⟩
              refine ⟨(sₐ - s) + j, ?_, ?_⟩
              · rw [List.length_drop] at hj ⊢; omega
              · simp only [List.getElem_drop]
                congr 1; omega
            · intro heq
              have hp_in_s : p ∈ (tr.drop s).toFinset := by
                rw [List.mem_toFinset, List.mem_iff_getElem]
                exact ⟨0, by rw [List.length_drop]; omega, by simpa using hget'⟩
              rw [← heq, List.mem_toFinset, List.mem_iff_getElem] at hp_in_s
              rcases hp_in_s with ⟨j, hj, hj_eq⟩
              have hj_lt : sₐ + j < tr.length := by rw [List.length_drop] at hj; omega
              have hj_get : tr[sₐ + j]'hj_lt = p := by simpa [List.getElem_drop] using hj_eq
              exact hlast' (sₐ + j) hj_lt (by omega) hj_get
          have hcard_lt := Finset.card_lt_card hsub
          omega
        have hidx_erase : ((lruStack tr).erase a).idxOf p + 1 = (lruStack tr).idxOf p := by
          have hsplit : ∃ l₁ l₂, lruStack tr = l₁ ++ a :: l₂ ∧ a ∉ l₁ := by
            rcases List.append_of_mem ha_stack with ⟨l₁, l₂, h⟩
            have hnd := hnodup
            rw [h] at hnd
            have ha_not_l1 : a ∉ l₁ := fun hm ↦
              (List.nodup_append.mp hnd).2.2 a hm a (by simp) rfl
            exact ⟨l₁, l₂, h, ha_not_l1⟩
          rcases hsplit with ⟨l₁, l₂, hst, ha_not_l1⟩
          have hidx_a : (lruStack tr).idxOf a = l₁.length := by
            rw [hst, List.idxOf_append_of_notMem ha_not_l1, List.idxOf_cons_self, Nat.add_zero]
          have hp_not_l1 : p ∉ l₁ := by
            intro hp_l1
            have hle : (lruStack tr).idxOf p < l₁.length := by
              rw [hst, List.idxOf_append_of_mem hp_l1]
              exact List.idxOf_lt_length_of_mem hp_l1
            omega
          have herase : (lruStack tr).erase a = l₁ ++ l₂ := by
            rw [hst, List.erase_append_right (a :: l₂) ha_not_l1, List.erase_cons_head]
          rw [herase, hst, List.idxOf_append_of_notMem hp_not_l1,
            List.idxOf_append_of_notMem hp_not_l1, List.idxOf_cons_ne _ hne]
          omega
        simp only [lruStackStep, List.idxOf_cons_ne _ hne]
        omega
      · have ha_not_finset : a ∉ (tr.drop s).toFinset := by simpa using ha_in
        rw [Finset.union_insert, Finset.union_empty, Finset.card_insert_of_notMem ha_not_finset]
        have hidx_erase : ((lruStack tr).erase a).idxOf p = (lruStack tr).idxOf p := by
          by_cases ha_stack : a ∈ lruStack tr
          · have hfind : ∃ sₐ, ∃ hsa : sₐ < tr.length, tr[sₐ]'hsa = a ∧
                ∀ r (hr : r < tr.length), sₐ < r → tr[r]'hr ≠ a := by
              have ha_tr : a ∈ tr := mem_lruStack.mp ha_stack
              have hne_set : (Finset.filter
                  (fun r ↦ if hr : r < tr.length then tr[r] = a else false)
                  (Finset.range tr.length)).Nonempty := by
                rcases List.mem_iff_getElem.mp ha_tr with ⟨r, hr, hreq⟩
                exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp [hr, hreq]⟩⟩
              let sₐ := (Finset.filter (fun r ↦ if hr : r < tr.length then tr[r] = a else false)
                (Finset.range tr.length)).max' hne_set
              have hsₐ_mem := Finset.max'_mem _ hne_set
              rw [Finset.mem_filter, Finset.mem_range] at hsₐ_mem
              rcases hsₐ_mem with ⟨hsₐ_lt, hsₐ_eq⟩
              simp only [hsₐ_lt, ↓reduceDIte] at hsₐ_eq
              refine ⟨sₐ, hsₐ_lt, hsₐ_eq, fun r hr hgt hreq ↦ ?_⟩
              have hr_mem : r ∈ Finset.filter
                  (fun r ↦ if hr : r < tr.length then tr[r] = a else false)
                  (Finset.range tr.length) :=
                Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, by simp [hr, hreq]⟩
              have hle := Finset.le_max' _ r hr_mem
              omega
            rcases hfind with ⟨sₐ, hsa, hsa_eq, hsa_last⟩
            have hsa_lt_s : sₐ < s := by
              by_contra hge
              apply ha_in
              rw [List.mem_iff_getElem]
              refine ⟨sₐ - s, ?_, ?_⟩
              · rw [List.length_drop]; omega
              · simp only [List.getElem_drop]
                convert hsa_eq using 2; omega
            have hih_a := ih (mem_lruStack.mp ha_stack) sₐ hsa hsa_eq hsa_last
            have hsub : (tr.drop s).toFinset ⊂ (tr.drop sₐ).toFinset := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨?_, ?_⟩
              · intro x hx
                rw [List.mem_toFinset, List.mem_iff_getElem] at hx ⊢
                rcases hx with ⟨j, hj, rfl⟩
                refine ⟨(s - sₐ) + j, ?_, ?_⟩
                · rw [List.length_drop] at hj ⊢; omega
                · simp only [List.getElem_drop]; congr 1; omega
              · intro heq
                have ha_in_sa : a ∈ (tr.drop sₐ).toFinset := by
                  rw [List.mem_toFinset, List.mem_iff_getElem]
                  exact ⟨0, by rw [List.length_drop]; omega, by simpa using hsa_eq⟩
                rw [← heq, List.mem_toFinset] at ha_in_sa
                exact ha_in ha_in_sa
            have hcard_lt := Finset.card_lt_card hsub
            have hp_lt_a : (lruStack tr).idxOf p < (lruStack tr).idxOf a := by omega
            have hsplit : ∃ l₁ l₂, lruStack tr = l₁ ++ a :: l₂ ∧ a ∉ l₁ := by
              rcases List.append_of_mem ha_stack with ⟨l₁, l₂, h⟩
              have hnd := hnodup
              rw [h] at hnd
              have ha_not_l1 : a ∉ l₁ := fun hm ↦
                (List.nodup_append.mp hnd).2.2 a hm a (by simp) rfl
              exact ⟨l₁, l₂, h, ha_not_l1⟩
            rcases hsplit with ⟨l₁, l₂, hst, ha_not_l1⟩
            have hidx_a : (lruStack tr).idxOf a = l₁.length := by
              rw [hst, List.idxOf_append_of_notMem ha_not_l1, List.idxOf_cons_self, Nat.add_zero]
            have hp_in_l1 : p ∈ l₁ := by
              by_contra hp_not
              have hge : l₁.length ≤ (lruStack tr).idxOf p := by
                rw [hst, List.idxOf_append_of_notMem hp_not]
                exact Nat.le_add_right _ _
              omega
            have herase : (lruStack tr).erase a = l₁ ++ l₂ := by
              rw [hst, List.erase_append_right (a :: l₂) ha_not_l1, List.erase_cons_head]
            rw [herase, hst, List.idxOf_append_of_mem hp_in_l1, List.idxOf_append_of_mem hp_in_l1]
          · rw [List.erase_of_not_mem ha_stack]
        simp only [lruStackStep, List.idxOf_cons_ne _ hne, hidx_erase]
        omega

/-- **Window-cardinality vs. LRU stack-distance equivalence** (`main.tex:224-230`):
for every index `t < tr.length`, the reuse distance `reuseDist tr t` is finite iff `tr[t]` occurred
before `t`, in which case it equals `1 + (lruStack (tr.take t)).idxOf tr[t]`. -/
theorem reuseDist_eq_idxOf_lruStack {tr : List α} {t : ℕ} (ht : t < tr.length) :
    reuseDist tr t =
      if tr[t] ∈ lruStack (tr.take t) then
        (((lruStack (tr.take t)).idxOf tr[t] + 1 : ℕ) : ℕ∞)
      else
        ⊤ := by
  unfold reuseDist
  cases hprev : prevAccess tr t with
  | none =>
    have hnone := prevAccess_eq_none_iff.mp hprev ht
    have hnot : tr[t] ∉ lruStack (tr.take t) := by
      rw [mem_lruStack, List.mem_iff_getElem]
      rintro ⟨s, hs, hget⟩
      have hs_lt : s < t := by rw [List.length_take] at hs; omega
      have hget' : tr[s]'(Nat.lt_trans hs_lt ht) = tr[t]'ht := by
        simpa [List.getElem_take] using hget
      exact hnone s hs_lt hget'
    simp [hnot]
  | some s =>
    rcases prevAccess_eq_some_iff.mp hprev with ⟨_, hs, hget, hmax⟩
    have hmem_take : tr[t] ∈ tr.take t := by
      rw [List.mem_iff_getElem]
      exact ⟨s, by rw [List.length_take]; omega, by simpa [List.getElem_take] using hget⟩
    have hmem_stack : tr[t] ∈ lruStack (tr.take t) := mem_lruStack.mpr hmem_take
    simp only [hmem_stack, ↓reduceIte]
    have hlen_take : (tr.take t).length = t := List.length_take_of_le (Nat.le_of_lt ht)
    have hidx := lruStack_idxOf_cons_eq_card (tr.take t) hmem_take s (by omega)
      (by simpa [List.getElem_take] using hget)
      (fun r hr hsr ↦ by
        have hrt : r < t := by omega
        simpa [List.getElem_take] using hmax r hsr hrt)
    congr 1
    rw [hidx]
    have hslice : (tr.drop s).take (t - s + 1) = (tr.take t).drop s ++ [tr[t]'ht] := by
      have h1 : (tr.drop s).take (t - s + 1) =
          (tr.drop s).take (t - s) ++ [(tr.drop s)[t - s]'(by rw [List.length_drop]; omega)] := by
        rw [List.take_succ_eq_append_getElem (by rw [List.length_drop]; omega)]
      rw [h1, List.drop_take]
      simp only [List.getElem_drop]
      have hadd : s + (t - s) = t := by omega
      simp [hadd]
    rw [hslice, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
    have hmem_drop : tr[t]'ht ∈ ((tr.take t).drop s).toFinset := by
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨0, by rw [List.length_drop, hlen_take]; omega, ?_⟩
      simp [List.getElem_drop, List.getElem_take, hget]
    rw [Finset.union_insert, Finset.union_empty, Finset.insert_eq_of_mem hmem_drop]

/-- **LRU cache fault characterization (`main.tex:234-236`)**:
an access at index `t < tr.length` misses in a capacity-`c` fully-associative LRU cache iff
`reuseDist tr t > c`. -/
theorem not_mem_lruRun_iff_reuseDist_gt {c : ℕ} {tr : List α} {t : ℕ} (ht : t < tr.length) :
    tr[t] ∉ lruRun c [] (tr.take t) ↔ (c : ℕ∞) < reuseDist tr t := by
  rw [lruRun_eq_take_lruStack, reuseDist_eq_idxOf_lruStack ht]
  by_cases hmem : tr[t] ∈ lruStack (tr.take t)
  · simp only [hmem, ↓reduceIte, Nat.cast_lt]
    have hnodup := lruStack_nodup (tr.take t)
    constructor
    · intro hnot
      by_contra hle
      have hlt : (lruStack (tr.take t)).idxOf tr[t] < c := by omega
      apply hnot
      rw [List.mem_iff_getElem]
      refine ⟨(lruStack (tr.take t)).idxOf tr[t], ?_, ?_⟩
      · rw [List.length_take]
        exact Nat.lt_min.mpr ⟨hlt, List.idxOf_lt_length_of_mem hmem⟩
      · rw [List.getElem_take, List.getElem_idxOf]
    · intro hgt hmem_take
      rw [List.mem_iff_getElem] at hmem_take
      rcases hmem_take with ⟨j, hj, hj_eq⟩
      have hj_c : j < c := by rw [List.length_take] at hj; omega
      have hj_len : j < (lruStack (tr.take t)).length := by rw [List.length_take] at hj; omega
      have hidx_eq : (lruStack (tr.take t)).idxOf tr[t] = j := by
        rw [List.getElem_take] at hj_eq
        simpa [hj_eq] using idxOf_eq_of_nodup hnodup hj_len
      omega
  · simp only [hmem, ↓reduceIte, ENat.natCast_lt_top, iff_true]
    exact fun h ↦ hmem (List.mem_of_mem_take h)

/-- **Exact LRU miss count vs. reuse distance (`main.tex:234`)**:
total LRU faults on capacity `c` equal the number of trace accesses with reuse distance `> c`. -/
theorem lruFaults_eq_card_reuseDist_gt (c : ℕ) (tr : List α) :
    lruFaults c [] tr =
      ((Finset.range tr.length).filter fun t ↦ (c : ℕ∞) < reuseDist tr t).card := by
  rw [lruFaults_eq_card_not_mem]
  congr 1
  apply Finset.filter_congr
  intro t ht
  have ht' : t < tr.length := Finset.mem_range.mp ht
  simp only [ht', ↓reduceDIte]
  exact not_mem_lruRun_iff_reuseDist_gt ht'

/-- **Miss ratio interconvertibility (`MR(c) = P(rd > c)`, `main.tex:234`)**:
the miss ratio of a fully-associative LRU cache of capacity `c` equals the empirical fraction of
accesses with reuse distance strictly greater than `c`. -/
theorem missRatio_eq_prob_reuseDist_gt (c : ℕ) (tr : List α) :
    missRatio c tr =
      (((Finset.range tr.length).filter fun t ↦ (c : ℕ∞) < reuseDist tr t).card : ℝ) /
        (tr.length : ℝ) := by
  unfold missRatio
  rw [lruFaults_eq_card_reuseDist_gt]

/-- Verification of the trace example `abbca` (`main.tex:228-230`):
the second access to `b` (0-based index 2) has reuse distance 1. -/
theorem example_abbca_b : reuseDist ['a', 'b', 'b', 'c', 'a'] 2 = (1 : ℕ) := by
  unfold reuseDist prevAccess
  decide

/-- Verification of the trace example `abbca` (`main.tex:228-230`):
the second access to `a` (0-based index 4) has reuse distance 3. -/
theorem example_abbca_a : reuseDist ['a', 'b', 'b', 'c', 'a'] 4 = (3 : ℕ) := by
  unfold reuseDist prevAccess
  decide

/-- Evaluate `reuseDist tr t` when `prevAccess tr t = some s`. -/
theorem reuseDist_of_prevAccess_eq_some {tr : List α} {t s : ℕ} (h : prevAccess tr t = some s) :
    reuseDist tr t = (((tr.drop s).take (t - s + 1)).toFinset.card : ℕ) := by
  simp [reuseDist, h]

/-- Evaluate `reuseDist tr t` when `prevAccess tr t = none`. -/
theorem reuseDist_of_prevAccess_eq_none {tr : List α} {t : ℕ} (h : prevAccess tr t = none) :
    reuseDist tr t = ⊤ := by
  simp [reuseDist, h]

/-- Express `reuseDistMultiset tr` directly as a `Finset.range` image on non-cold indices. -/
theorem reuseDistMultiset_eq_val_map (tr : List α) :
    reuseDistMultiset tr =
      ((Finset.range tr.length).filter fun t ↦ (prevAccess tr t).isSome).val.map
        fun t ↦ match prevAccess tr t with
          | none => 0
          | some s => ((tr.drop s).take (t - s + 1)).toFinset.card := by
  unfold reuseDistMultiset reuseDistList
  have h1 : ∀ (l : List ℕ),
      (l.filterMap fun t ↦
        match prevAccess tr t with
        | none => none
        | some s => some ((tr.drop s).take (t - s + 1)).toFinset.card) =
      (l.filter fun t ↦ (prevAccess tr t).isSome).map
        fun t ↦ match prevAccess tr t with
          | none => 0
          | some s => ((tr.drop s).take (t - s + 1)).toFinset.card := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      cases hp : prevAccess tr x <;> simp [hp, ih]
  rw [h1, Finset.filter_val]
  rfl

end ReuseDistance

section DataMovementDistance

/-- **Definition 1 (`def:dmd`, `main.tex:241-247`)**: Data Movement Distance of a multiset of reuse
distances `ds` is `∑ d ∈ ds, √d`. -/
noncomputable def dmd (ds : Multiset ℕ) : ℝ :=
  (ds.map fun (d : ℕ) ↦ Real.sqrt (d : ℝ)).sum

/-- Data Movement Distance of a memory access trace `tr`, over its finite reuse distances. -/
@[expose] noncomputable def traceDmd {α : Type} [DecidableEq α] (tr : List α) : ℝ :=
  dmd (reuseDistMultiset tr)

theorem traceDmd_eq_dmd_of_eq {α : Type} [DecidableEq α] {tr : List α} {ds : Multiset ℕ}
    (h : reuseDistMultiset tr = ds) : traceDmd tr = dmd ds := by
  unfold traceDmd; rw [h]

theorem traceDmd_nonneg {α : Type} [DecidableEq α] (tr : List α) : 0 ≤ traceDmd tr := by
  unfold traceDmd
  unfold dmd
  exact Multiset.sum_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨d, _, rfl⟩
    exact Real.sqrt_nonneg _

theorem traceDmd_nil {α : Type} [DecidableEq α] : traceDmd ([] : List α) = 0 := by
  simp [traceDmd, reuseDistMultiset, reuseDistList, dmd]

/-- Express `traceDmd tr` as a `Finset.sum` over all trace indices, contributing `√(rd)` on finite
reuses and `0` on cold accesses. -/
theorem traceDmd_eq_sum_range {α : Type} [DecidableEq α] (tr : List α) :
    traceDmd tr =
      ∑ t ∈ Finset.range tr.length,
        match prevAccess tr t with
        | none => (0 : ℝ)
        | some s => Real.sqrt (((tr.drop s).take (t - s + 1)).toFinset.card : ℝ) := by
  unfold traceDmd dmd
  rw [reuseDistMultiset_eq_val_map, Multiset.map_map]
  change ∑ t ∈ (Finset.range tr.length).filter (fun t ↦ (prevAccess tr t).isSome),
      ((fun (d : ℕ) ↦ Real.sqrt (d : ℝ)) ∘ fun t ↦
        match prevAccess tr t with
        | none => 0
        | some s => ((tr.drop s).take (t - s + 1)).toFinset.card) t = _
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  cases h : prevAccess tr t <;> simp [h]

@[simp]
theorem dmd_zero : dmd 0 = 0 := by
  simp [dmd]

@[simp]
theorem dmd_singleton (d : ℕ) : dmd {d} = Real.sqrt (d : ℝ) := by
  simp [dmd]

@[simp]
theorem dmd_add (ds₁ ds₂ : Multiset ℕ) : dmd (ds₁ + ds₂) = dmd ds₁ + dmd ds₂ := by
  simp [dmd, Multiset.map_add, Multiset.sum_add]

@[simp]
theorem dmd_nsmul (n : ℕ) (ds : Multiset ℕ) : dmd (n • ds) = (n : ℝ) * dmd ds := by
  simp [dmd, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

theorem dmd_nonneg (ds : Multiset ℕ) : 0 ≤ dmd ds := by
  unfold dmd
  exact Multiset.sum_nonneg fun x hx ↦ by
    rcases Multiset.mem_map.mp hx with ⟨d, _, rfl⟩
    exact Real.sqrt_nonneg _

theorem dmd_replicate (n d : ℕ) : dmd (Multiset.replicate n d) = (n : ℝ) * Real.sqrt (d : ℝ) := by
  simp [dmd, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]

/-- Evaluate `dmd` on the image of a `Finset` under `f : β → ℕ`. -/
theorem dmd_map_finset {β : Type} (s : Finset β) (f : β → ℕ) :
    dmd (s.val.map f) = ∑ p ∈ s, Real.sqrt (f p : ℝ) := by
  unfold dmd
  rw [Multiset.map_map]
  rfl

/-- Every finite reuse distance in a trace is at least `1` and at most the trace's working-set
size `tr.toFinset.card`. -/
theorem reuseDistMultiset_bounds {α : Type} [DecidableEq α] {tr : List α} {d : ℕ}
    (hd : d ∈ reuseDistMultiset tr) :
    1 ≤ d ∧ d ≤ tr.toFinset.card := by
  simp only [reuseDistMultiset, Multiset.mem_coe, reuseDistList, List.mem_filterMap,
    List.mem_range] at hd
  rcases hd with ⟨t, _, hcase⟩
  cases hprev : prevAccess tr t with
  | none => simp [hprev] at hcase
  | some s =>
    simp only [hprev, Option.some.injEq] at hcase
    subst hcase
    rcases prevAccess_eq_some_iff.mp hprev with ⟨ht_len, hs_lt, _, _⟩
    constructor
    · refine Finset.card_pos.mpr ⟨tr[s]'(Nat.lt_trans hs_lt ht_len), ?_⟩
      rw [List.mem_toFinset, List.mem_iff_getElem]
      refine ⟨0, ?_, ?_⟩
      · rw [List.length_take, List.length_drop]; omega
      · simp [List.getElem_take, List.getElem_drop]
    · apply Finset.card_le_card
      intro x hx
      rw [List.mem_toFinset] at hx ⊢
      exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- **Theorem 1 (DMD bounds, exact finite form; `main.tex:249-256`)**:
if a program performs `m = ds.card` accesses whose reuse distances satisfy `1 ≤ d ≤ s`, then
`m ≤ dmd ds ≤ m * √s`. -/
theorem dmd_bounds_exact {ds : Multiset ℕ} {s : ℕ}
    (hlo : ∀ d ∈ ds, 1 ≤ d) (hhi : ∀ d ∈ ds, d ≤ s) :
    (ds.card : ℝ) ≤ dmd ds ∧ dmd ds ≤ (ds.card : ℝ) * Real.sqrt (s : ℝ) := by
  constructor
  · have h1 : (ds.card : ℝ) = (ds.map fun (_ : ℕ) ↦ (1 : ℝ)).sum := by
      simp [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    rw [h1, dmd]
    exact Multiset.sum_map_le_sum_map _ _ fun d hd ↦ by
      have hge : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hlo d hd
      calc (1 : ℝ) = Real.sqrt 1 := by simp
        _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hge
  · have h2 : (ds.card : ℝ) * Real.sqrt (s : ℝ) =
        (ds.map fun (_ : ℕ) ↦ Real.sqrt (s : ℝ)).sum := by
      simp [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    rw [h2, dmd]
    exact Multiset.sum_map_le_sum_map _ _ fun d hd ↦
      Real.sqrt_le_sqrt (by exact_mod_cast hhi d hd)

/-- **Theorem 1 (DMD bounds, trace form; `main.tex:249-256`)**:
for any memory access trace `tr`, its Data Movement Distance is bounded between the number of
finite reuses and that count times `√(working set size)`. -/
theorem traceDmd_bounds {α : Type} [DecidableEq α] (tr : List α) :
    ((reuseDistMultiset tr).card : ℝ) ≤ traceDmd tr ∧
      traceDmd tr ≤ ((reuseDistMultiset tr).card : ℝ) * Real.sqrt (tr.toFinset.card : ℝ) :=
  dmd_bounds_exact (fun _ hd ↦ (reuseDistMultiset_bounds hd).1)
    (fun _ hd ↦ (reuseDistMultiset_bounds hd).2)

/-- **Theorem 1 (DMD bounds, asymptotic form; `main.tex:249-256`)**:
if a family of programs has access count `Θ(f n)` and working-set bound `O(g n)` (with
`1 ≤ d ≤ s n` for every reuse distance `d ∈ ds n`), then `f = O(dmd ∘ ds)` and
`(dmd ∘ ds) = O(fun n ↦ f n * √(g n))`. -/
theorem dmd_bounds_asymptotic {ds : ℕ → Multiset ℕ} {s : ℕ → ℕ} {f g : ℕ → ℝ}
    (hg_nonneg : ∀ᶠ n in Filter.atTop, 0 ≤ g n)
    (hlo : ∀ᶠ n in Filter.atTop, ∀ d ∈ ds n, 1 ≤ d)
    (hhi : ∀ᶠ n in Filter.atTop, ∀ d ∈ ds n, d ≤ s n)
    (htime : (fun n ↦ ((ds n).card : ℝ)) =Θ[Filter.atTop] f)
    (hspace : (fun n ↦ (s n : ℝ)) =O[Filter.atTop] g) :
    f =O[Filter.atTop] (fun n ↦ dmd (ds n)) ∧
      (fun n ↦ dmd (ds n)) =O[Filter.atTop] (fun n ↦ f n * Real.sqrt (g n)) := by
  constructor
  · have h_f_le_card : f =O[Filter.atTop] (fun n ↦ ((ds n).card : ℝ)) := htime.2
    have h_card_le_dmd : (fun n ↦ ((ds n).card : ℝ)) =O[Filter.atTop] (fun n ↦ dmd (ds n)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hlo] with n hn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (dmd_nonneg _), one_mul]
      have h1 : (((ds n).card : ℝ)) = ((ds n).map fun (_ : ℕ) ↦ (1 : ℝ)).sum := by
        simp [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
      rw [h1, dmd]
      exact Multiset.sum_map_le_sum_map _ _ fun d hd ↦ by
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hn d hd
        calc (1 : ℝ) = Real.sqrt 1 := by simp
          _ ≤ Real.sqrt (d : ℝ) := Real.sqrt_le_sqrt hd1
    exact h_f_le_card.trans h_card_le_dmd
  · rcases hspace.bound with ⟨C_g, hCg_ev⟩
    have hsqrt : (fun n ↦ Real.sqrt (s n : ℝ)) =O[Filter.atTop] (fun n ↦ Real.sqrt (g n)) := by
      refine Asymptotics.IsBigO.of_bound (Real.sqrt (max C_g 0)) ?_
      filter_upwards [hCg_ev, hg_nonneg] with n hn hgn
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hgn] at hn
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      calc Real.sqrt (s n : ℝ) ≤ Real.sqrt (max C_g 0 * g n) := by
            apply Real.sqrt_le_sqrt
            exact hn.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hgn)
        _ = Real.sqrt (max C_g 0) * Real.sqrt (g n) :=
            Real.sqrt_mul (le_max_right _ _) (g n)
    have hprod :
        (fun n ↦ ((ds n).card : ℝ) * Real.sqrt (s n : ℝ)) =O[Filter.atTop]
          (fun n ↦ f n * Real.sqrt (g n)) :=
      htime.1.mul hsqrt
    have hdmd_le :
        (fun n ↦ dmd (ds n)) =O[Filter.atTop]
          (fun n ↦ ((ds n).card : ℝ) * Real.sqrt (s n : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 1 ?_
      filter_upwards [hlo, hhi] with n hnlo hnhi
      have hbd := (dmd_bounds_exact hnlo hnhi).2
      rw [Real.norm_of_nonneg (dmd_nonneg _),
        Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)), one_mul]
      exact hbd
    exact hdmd_le.trans hprod

/-- Non-vacuity witness for Theorem 1 (`dmd_bounds_asymptotic`) on a concrete family of traces
with `n^2` reuses and working-set size `n`. -/
theorem dmd_bounds_asymptotic_nonvacuity :
    (fun n : ℕ ↦ (n : ℝ) ^ 2) =O[Filter.atTop] (fun n ↦ dmd (Multiset.replicate (n ^ 2) n)) ∧
      (fun n : ℕ ↦ dmd (Multiset.replicate (n ^ 2) n)) =O[Filter.atTop]
        (fun n ↦ (n : ℝ) ^ 2 * Real.sqrt (n : ℝ)) := by
  apply dmd_bounds_asymptotic (s := id)
  · exact Filter.Eventually.of_forall fun n ↦ by positivity
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn d hd
    rw [Multiset.mem_replicate] at hd
    omega
  · exact Filter.Eventually.of_forall fun n d hd ↦ by
      rw [Multiset.mem_replicate] at hd; exact hd.2.le
  · refine ⟨Asymptotics.IsBigO.of_bound 1 ?_, Asymptotics.IsBigO.of_bound 1 ?_⟩
    · exact Filter.Eventually.of_forall fun n ↦ by simp
    · exact Filter.Eventually.of_forall fun n ↦ by simp
  · exact Asymptotics.isBigO_refl _ _

end DataMovementDistance

end Papers.arxiv_2203_02536
