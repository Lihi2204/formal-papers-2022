module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Tord
   Stordalen, "The Complexity of the Co-Occurrence Problem", arXiv:2206.10383,
   https://arxiv.org/abs/2206.10383. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10383.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Structure of Minimal and Left-Minimal Co-Occurrences (`arXiv:2206.10383`)

This module proves the core combinatorial results from Sections 2, 3, 4, and Appendix A of
Philip Bille, Inge Li Gørtz, and Tord Stordalen, *The Complexity of the Co-Occurrence Problem*
(`arXiv:2206.10383`, `main.tex`):

* **Property 1** (`minimal_order`, `minRight_strictMono`, `minLeft_strictMono`): strict
  simultaneous ordering of minimal co-occurrences (`main.tex:163-169`).
* **Lemma 1** (`no_leftMinimal_ending_lt_firstRight`, `isLeftMinimal_of_between_minRight`):
  exact characterization of left-minimal co-occurrences from minimal ones (`main.tex:172-186`).
* **Section 2.1 identities** (`lmco_eq_card_minimal`, `delta_eq_sum_minimal`): expressing
  `lmco` and `delta` via minimal co-occurrences (`main.tex:212-221`).
* **Lemma 2** (`lmco_eq_sum_nonzeroSet_le`, `lmco_eq_sum_nonzeroList_predIdx`,
  `lmco_eq_lmco_predVal`, `lmco_eq_zero_of_predVal_none`): sparse evaluation of `lmco` via
  predecessor queries in `Z_{S,Q}` (`main.tex:224-235`).
* **Lemma 3** (`card_minimal_containing_le`, `sum_minimal_len_le`) and **Section 2.2**
  (`sum_nonzeroSet_le`, `paramD_mul_succ_le`, `paramD_sq_le`, `candLengths_card_sq_le`):
  the $O(\sqrt{nq})$ upper bound on $d$ and candidate lengths (`main.tex:242-266`).
* **Lemma 4** (`co_eq_sum_lmco_sub`, `co_eq_sum_lmco_sub_int`) and **Equation (1)**
  (`sum_lmco_eq_pred_formula`, `co_eq_pred_formula`): reducing `co` queries to `lmco` and
  weighted prefix sums over `Z_{S,Q}` (`main.tex:271-294`).
* **Section 4 reduction** (`co_sub_co_eq_lmco_sub`, `lmco_eq_co_sub_add_indicator`): reducing
  `lmco` queries to `co` queries plus $r_1$ (`main.tex:299-304`).
* **Appendix A characterization** (`runningLm_at_minRight`, `runningLm_step_between`,
  `runningLm_le_pred_at_minRight`, `exists_isMinimal_ending_iff_runningLm`): characterizing
  minimal co-occurrences from `lm(j)` (`main.tex:429-432`).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset

variable {α : Type*}

/-! ## Property 1: Strict Ordering of Minimal Co-Occurrences (`main.tex:163-169`) -/

/-- **Property 1** (`prop:minimal_match_order`, `main.tex:163-169`):
Any two distinct minimal co-occurrences `[a, b]` and `[a', b']` satisfy either
`a < a' ∧ b < b'` or `a' < a ∧ b' < b`. -/
theorem minimal_order {S : List α} {Q : Finset α} {a b a' b' : ℕ}
    (h1 : IsMinimal S Q a b) (h2 : IsMinimal S Q a' b') (hne : (a, b) ≠ (a', b')) :
    (a < a' ∧ b < b') ∨ (a' < a ∧ b' < b) := by
  have h1c := h1.isCoOccurrence
  have h2c := h2.isCoOccurrence
  have h1a := h1c.one_le_left
  have h1ab := h1c.left_le_right
  have h1b := h1c.right_le_length
  have h2a := h2c.one_le_left
  have h2ab := h2c.left_le_right
  have h2b := h2c.right_le_length
  by_cases ha : a < a'
  · left
    refine ⟨ha, ?_⟩
    by_contra hge
    have hba : b' ≤ b := by omega
    exact h1.not_succ_left (h2c.mono (by omega) (by omega) hba h1b)
  · by_cases ha' : a' < a
    · right
      refine ⟨ha', ?_⟩
      by_contra hge
      have hba : b ≤ b' := by omega
      exact h2.not_succ_left (h1c.mono (by omega) (by omega) hba h2b)
    · have haeq : a = a' := by omega
      subst haeq
      have hbne : b ≠ b' := fun hb => hne (by simp [hb])
      rcases lt_or_gt_of_ne hbne with hlt | hgt
      · exfalso
        exact h2.not_pred_right (h1c.mono h1a le_rfl (by omega) (by omega))
      · exfalso
        exact h1.not_pred_right (h2c.mono h2a le_rfl (by omega) (by omega))

/-- Right endpoints of minimal co-occurrences are strictly increasing (`main.tex:162`). -/
theorem minRight_strictMono (S : List α) (Q : Finset α) {i j : ℕ}
    (hij : i < j) (hj : j < numMinimal S Q) :
    minRight S Q i < minRight S Q j := by
  have hi : i < numMinimal S Q := lt_trans hij hj
  have hpair := minimalList_pairwise_snd_le S Q
  have hi' : i < (minimalList S Q).length := by rw [minimalList_length]; exact hi
  have hj' : j < (minimalList S Q).length := by rw [minimalList_length]; exact hj
  have hle : ((minimalList S Q)[i]'hi').2 ≤ ((minimalList S Q)[j]'hj').2 :=
    (List.pairwise_iff_getElem.mp hpair) i j hi' hj' hij
  rw [minimalList_getElem_eq S Q hi, minimalList_getElem_eq S Q hj] at hle
  have hnd := minimalList_nodup S Q
  have hne : (minLeft S Q i, minRight S Q i) ≠ (minLeft S Q j, minRight S Q j) := by
    rw [← minimalList_getElem_eq S Q hi, ← minimalList_getElem_eq S Q hj]
    exact fun heq => absurd ((List.Nodup.getElem_inj_iff hnd).mp heq) (Nat.ne_of_lt hij)
  rcases minimal_order (isMinimal_minLeft_minRight S Q hi)
      (isMinimal_minLeft_minRight S Q hj) hne with ⟨_, hlt⟩ | ⟨_, hgt⟩
  · exact hlt
  · omega

/-- Left endpoints of minimal co-occurrences are strictly increasing (`main.tex:162`). -/
theorem minLeft_strictMono (S : List α) (Q : Finset α) {i j : ℕ}
    (hij : i < j) (hj : j < numMinimal S Q) :
    minLeft S Q i < minLeft S Q j := by
  have hi : i < numMinimal S Q := lt_trans hij hj
  have hrlt := minRight_strictMono S Q hij hj
  have hne : (minLeft S Q i, minRight S Q i) ≠ (minLeft S Q j, minRight S Q j) := by
    intro heq
    have := congrArg Prod.snd heq
    omega
  rcases minimal_order (isMinimal_minLeft_minRight S Q hi)
      (isMinimal_minLeft_minRight S Q hj) hne with ⟨hlt, _⟩ | ⟨_, hgt⟩
  · exact hlt
  · omega

/-- Every minimal right endpoint is strictly less than the next one (including the sentinel
`minRight S Q μ = S.length + 1`, `main.tex:162`). -/
theorem minRight_lt_succ (S : List α) (Q : Finset α) {i : ℕ}
    (hi : i < numMinimal S Q) :
    minRight S Q i < minRight S Q (i + 1) := by
  by_cases hsucc : i + 1 < numMinimal S Q
  · exact minRight_strictMono S Q (Nat.lt_succ_self i) hsucc
  · rw [minRight_of_ge S Q (i := i + 1) (by omega)]
    have hlen := (isMinimal_minLeft_minRight S Q hi).isCoOccurrence.right_le_length
    omega

/-- `minRight S Q` is monotone on all `ℕ`. -/
theorem minRight_mono (S : List α) (Q : Finset α) {i j : ℕ} (hij : i ≤ j) :
    minRight S Q i ≤ minRight S Q j := by
  by_cases hj : j < numMinimal S Q
  · rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (minRight_strictMono S Q hlt hj)
  · rw [minRight_of_ge S Q (i := j) (by omega)]
    by_cases hi : i < numMinimal S Q
    · have hlen := (isMinimal_minLeft_minRight S Q hi).isCoOccurrence.right_le_length
      omega
    · rw [minRight_of_ge S Q (i := i) (by omega)]

/-- Every minimal co-occurrence `[a, b]` appears at a unique index `i < numMinimal S Q`. -/
theorem exists_index_of_isMinimal {S : List α} {Q : Finset α} {a b : ℕ}
    (h : IsMinimal S Q a b) :
    ∃ i < numMinimal S Q, minLeft S Q i = a ∧ minRight S Q i = b := by
  have hmem : (a, b) ∈ minimalList S Q := mem_minimalList.mpr h
  obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
  have hi' : i < numMinimal S Q := by rw [← minimalList_length]; exact hi
  rw [minimalList_getElem_eq S Q hi'] at heq
  exact ⟨i, hi', congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Every minimal right endpoint is at least `firstRightEndpoint S Q`. -/
theorem firstRightEndpoint_le_of_isMinimal {S : List α} {Q : Finset α} {a b : ℕ}
    (h : IsMinimal S Q a b) : firstRightEndpoint S Q ≤ b := by
  obtain ⟨i, _, _, rfl⟩ := exists_index_of_isMinimal h
  rw [firstRightEndpoint_eq]
  exact minRight_mono S Q (Nat.zero_le i)

/-! ## Lemma 1: Characterizing Left-Minimal Co-Occurrences (`main.tex:172-186`) -/

/-- **Lemma 1(a)** (`lem:lmm_start`, `main.tex:175`):
There are no left-minimal co-occurrences ending before `r₁ = firstRightEndpoint S Q`. -/
theorem no_leftMinimal_ending_lt_firstRight {S : List α} {Q : Finset α} {j k : ℕ}
    (hk : k < firstRightEndpoint S Q) : ¬ IsLeftMinimal S Q j k := by
  intro hlm
  obtain ⟨a, b, _, hbk, hmin⟩ := exists_isMinimal_of_isCoOccurrence hlm.isCoOccurrence
  have hr1 := firstRightEndpoint_le_of_isMinimal hmin
  omega

/-- **Lemma 1(b)** (`lem:lmm_start`, `main.tex:176`):
For each `i < μ` and `r_{i+1} ≤ k < r_{i+2}` (0-indexed), `[ℓ_{i+1}, k]` is the left-minimal
co-occurrence ending at `k`. -/
theorem isLeftMinimal_of_between_minRight {S : List α} {Q : Finset α} {i k : ℕ}
    (hi : i < numMinimal S Q) (hk1 : minRight S Q i ≤ k) (hk2 : k < minRight S Q (i + 1)) :
    IsLeftMinimal S Q (minLeft S Q i) k := by
  have hmin := isMinimal_minLeft_minRight S Q hi
  have hco := hmin.isCoOccurrence
  have hklen : k ≤ S.length := by
    have hle : minRight S Q (i + 1) ≤ S.length + 1 := by
      by_cases hsucc : i + 1 < numMinimal S Q
      · have := (isMinimal_minLeft_minRight S Q hsucc).isCoOccurrence.right_le_length
        omega
      · rw [minRight_of_ge S Q (by omega)]
    omega
  rw [isLeftMinimal_iff]
  refine ⟨hco.mono hco.one_le_left le_rfl hk1 hklen, ?_⟩
  intro hsucc
  obtain ⟨s, t, hs, htk, hst⟩ := exists_isMinimal_of_isCoOccurrence hsucc
  have hne : (minLeft S Q i, minRight S Q i) ≠ (s, t) := by
    intro heq
    have := congrArg Prod.fst heq
    omega
  have htgt : minRight S Q i < t := by
    rcases minimal_order hmin hst hne with ⟨_, hlt⟩ | ⟨hgt, _⟩
    · exact hlt
    · omega
  obtain ⟨m, hm, _, hmt⟩ := exists_index_of_isMinimal hst
  have him : i < m := by
    by_contra hle
    have hrm := minRight_mono S Q (by omega : m ≤ i)
    omega
  have hrm1 : minRight S Q (i + 1) ≤ minRight S Q m := minRight_mono S Q (by omega)
  omega

/-- Every index `k ∈ [r₁, n]` lies in a unique interval `[r_i, r_{i+1})`. -/
theorem exists_unique_minIdx_of_ge_firstRight {S : List α} {Q : Finset α} {k : ℕ}
    (hk1 : firstRightEndpoint S Q ≤ k) (hk2 : k ≤ S.length) :
    ∃! i, i < numMinimal S Q ∧ minRight S Q i ≤ k ∧ k < minRight S Q (i + 1) := by
  have hpos : 0 < numMinimal S Q := by
    by_contra h0
    have hge : numMinimal S Q ≤ 0 := by omega
    have hr := minRight_of_ge S Q hge
    rw [firstRightEndpoint_eq, hr] at hk1
    omega
  let s := (Finset.range (numMinimal S Q)).filter (fun i => minRight S Q i ≤ k)
  have hne : s.Nonempty := ⟨0, by
    simp only [s, mem_filter, mem_range]
    rw [firstRightEndpoint_eq] at hk1
    exact ⟨hpos, hk1⟩⟩
  let i := s.max' hne
  have himem : i ∈ s := Finset.max'_mem s hne
  simp only [s, mem_filter, mem_range] at himem
  have hik2 : k < minRight S Q (i + 1) := by
    by_contra hle
    have hle' : minRight S Q (i + 1) ≤ k := by omega
    by_cases hsucc : i + 1 < numMinimal S Q
    · have hmem' : i + 1 ∈ s := by simp [s, hsucc, hle']
      have := Finset.le_max' s (i + 1) hmem'
      omega
    · rw [minRight_of_ge S Q (by omega)] at hle'
      omega
  refine ⟨i, ⟨himem.1, himem.2, hik2⟩, ?_⟩
  rintro j ⟨hj, hjk1, hjk2⟩
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have := minRight_mono S Q (by omega : j + 1 ≤ i)
    omega
  · have := minRight_mono S Q (by omega : i + 1 ≤ j)
    omega

/-- Complete iff-characterization of left-minimal co-occurrences via minimal co-occurrences. -/
theorem isLeftMinimal_iff_exists_minIdx {S : List α} {Q : Finset α} {l k : ℕ} :
    IsLeftMinimal S Q l k ↔
      ∃ i < numMinimal S Q,
        l = minLeft S Q i ∧ minRight S Q i ≤ k ∧ k < minRight S Q (i + 1) := by
  constructor
  · intro hlm
    have hk1 : firstRightEndpoint S Q ≤ k := by
      by_contra hlt
      exact no_leftMinimal_ending_lt_firstRight (by omega) hlm
    have hk2 : k ≤ S.length := hlm.isCoOccurrence.right_le_length
    obtain ⟨i, ⟨hi, hki1, hki2⟩, _⟩ := exists_unique_minIdx_of_ge_firstRight hk1 hk2
    have hlm' := isLeftMinimal_of_between_minRight hi hki1 hki2
    exact ⟨i, hi, hlm.left_unique hlm', hki1, hki2⟩
  · rintro ⟨i, hi, rfl, hk1, hk2⟩
    exact isLeftMinimal_of_between_minRight hi hk1 hk2

/-! ## Section 2.1: Counting `lmco` and `delta` via Minimal Co-Occurrences (`main.tex:212-221`) -/

/-- `lmco(w)` equals the number of minimal co-occurrences `[ℓ_i, r_i]` such that
`len(ℓ_i, r_i) ≤ w < len(ℓ_i, r_{i+1})` (`main.tex:212`). -/
theorem lmco_eq_card_minimal (S : List α) (Q : Finset α) (w : ℕ) :
    lmco S Q w =
      ((Finset.range (numMinimal S Q)).filter (fun i =>
        intervalLen (minLeft S Q i) (minRight S Q i) ≤ w ∧
        w < intervalLen (minLeft S Q i) (minRight S Q (i + 1)))).card := by
  rw [lmco_eq_card_lmcoIntervals]
  symm
  refine Finset.card_bij (fun i _ => (minLeft S Q i, minLeft S Q i + w - 1)) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter, mem_range] at hi
    rcases hi with ⟨hi, hlo, hhi⟩
    have hco := (isMinimal_minLeft_minRight S Q hi).isCoOccurrence
    have hlr : minLeft S Q i ≤ minRight S Q i := hco.left_le_right
    have hrlt : minRight S Q i < minRight S Q (i + 1) := minRight_lt_succ S Q hi
    rw [intervalLen_of_le hlr] at hlo
    rw [intervalLen_of_le (by omega)] at hhi
    have hwpos : 1 ≤ w := by omega
    have hk1 : minRight S Q i ≤ minLeft S Q i + w - 1 := by omega
    have hk2 : minLeft S Q i + w - 1 < minRight S Q (i + 1) := by omega
    rw [mem_lmcoIntervals]
    refine ⟨?_, isLeftMinimal_of_between_minRight hi hk1 hk2⟩
    rw [intervalLen_of_le (by omega)]
    omega
  · intro i hi j hj heq
    simp only [mem_filter, mem_range] at hi hj
    have hfst : minLeft S Q i = minLeft S Q j := congrArg Prod.fst heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := minLeft_strictMono S Q hlt hj.1
      omega
    · have := minLeft_strictMono S Q hgt hi.1
      omega
  · intro p hp
    rw [mem_lmcoIntervals] at hp
    rcases hp with ⟨hlen, hlm⟩
    obtain ⟨i, hi, hp1, hk1, hk2⟩ := isLeftMinimal_iff_exists_minIdx.mp hlm
    have hco := (isMinimal_minLeft_minRight S Q hi).isCoOccurrence
    have hlr : minLeft S Q i ≤ minRight S Q i := hco.left_le_right
    have hrlt : minRight S Q i < minRight S Q (i + 1) := minRight_lt_succ S Q hi
    have hlen' : p.2 - p.1 + 1 = w := by
      rw [← hlen, intervalLen_of_le hlm.isCoOccurrence.left_le_right]
    refine ⟨i, ?_, Prod.ext hp1.symm (by omega)⟩
    simp only [mem_filter, mem_range]
    rw [intervalLen_of_le hlr, intervalLen_of_le (by omega)]
    omega

/-- `delta(w)` as a sum of `±1` contributions from each minimal co-occurrence (`main.tex:214-218`,
difference-of-indicators form). -/
theorem delta_eq_sum_minimal (S : List α) {Q : Finset α} {w : ℕ} (hw : 2 ≤ w) :
    delta S Q w =
      ∑ i ∈ Finset.range (numMinimal S Q),
        ((if intervalLen (minLeft S Q i) (minRight S Q i) = w then (1 : ℤ) else 0) -
         (if intervalLen (minLeft S Q i) (minRight S Q (i + 1)) = w then 1 else 0)) := by
  rw [delta_of_two_le S Q hw, lmco_eq_card_minimal S Q w, lmco_eq_card_minimal S Q (w - 1)]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < numMinimal S Q := Finset.mem_range.mp hi
  have hlr := (isMinimal_minLeft_minRight S Q hi').isCoOccurrence.left_le_right
  have hrlt := minRight_lt_succ S Q hi'
  have hlt : intervalLen (minLeft S Q i) (minRight S Q i) <
      intervalLen (minLeft S Q i) (minRight S Q (i + 1)) := by
    rw [intervalLen_of_le hlr, intervalLen_of_le (by omega)]
    omega
  split_ifs <;> omega

/-- `delta(w)` in the paper's exact piecewise-cases form (`main.tex:214-218`): `+1` when
`len(ℓ_i, r_i) = w`, `-1` when `len(ℓ_i, r_{i+1}) = w`, and `0` otherwise. -/
theorem delta_eq_sum_minimal_cases (S : List α) {Q : Finset α} {w : ℕ} (hw : 2 ≤ w) :
    delta S Q w =
      ∑ i ∈ Finset.range (numMinimal S Q),
        if intervalLen (minLeft S Q i) (minRight S Q i) = w then (1 : ℤ)
        else if intervalLen (minLeft S Q i) (minRight S Q (i + 1)) = w then -1
        else 0 := by
  rw [delta_eq_sum_minimal S hw]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i < numMinimal S Q := Finset.mem_range.mp hi
  have hlr := (isMinimal_minLeft_minRight S Q hi').isCoOccurrence.left_le_right
  have hrlt := minRight_lt_succ S Q hi'
  have hlt : intervalLen (minLeft S Q i) (minRight S Q i) <
      intervalLen (minLeft S Q i) (minRight S Q (i + 1)) := by
    rw [intervalLen_of_le hlr, intervalLen_of_le (by omega)]
    omega
  split_ifs <;> omega

/-! ## Lemma 2: Sparse Evaluation of `lmco` (`main.tex:224-235`) -/

/-- **Lemma 2 (set form)** (`lem:sparse_lmm_evaluation`, `main.tex:228`):
For `2 ≤ Q.card` and `w ≤ S.length`, `lmco(w)` equals the sum of `δ(z)` over `z ∈ Z_{S,Q}` with
`z ≤ w`. -/
theorem lmco_eq_sum_nonzeroSet_le (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    (lmco S Q w : ℤ) = ∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), delta S Q z := by
  rw [lmco_eq_sum_delta S hQ w]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro z hz
    simp only [mem_filter, mem_nonzeroSet, mem_Icc] at hz ⊢
    exact ⟨hz.1.1, hz.2⟩
  · intro z hz hnot
    simp only [mem_Icc] at hz
    by_contra hne
    exact hnot (mem_filter.mpr ⟨mem_nonzeroSet.mpr ⟨hz.1, le_trans hz.2 hw, hne⟩, hz.2⟩)

/-- Relating any sum over `(nonzeroSet S Q).filter (· ≤ w)` to the prefix of length `predIdx S Q w`
of the sorted list `nonzeroList S Q`. -/
theorem sum_nonzeroSet_filter_eq_sum_range_predIdx (S : List α) (Q : Finset α) (w : ℕ)
    (f : ℕ → ℤ) :
    ∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), f z =
      ∑ k ∈ Finset.range (predIdx S Q w), f ((nonzeroList S Q).getD k 0) := by
  have hpw : (nonzeroList S Q).Pairwise (· < ·) := nonzeroList_pairwise_lt S Q
  have hlen : (nonzeroList S Q).length = paramD S Q := nonzeroList_length S Q
  have hget : ∀ k (hk : k < (nonzeroList S Q).length),
      (nonzeroList S Q).getD k 0 = (nonzeroList S Q)[k]'hk := fun k hk => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
  have hmono : ∀ a b (ha : a < (nonzeroList S Q).length) (hb : b < (nonzeroList S Q).length),
      a < b → (nonzeroList S Q)[a]'ha < (nonzeroList S Q)[b]'hb :=
    List.pairwise_iff_getElem.mp hpw
  -- The filtered set is the image of `Finset.range (predIdx S Q w)` under `k ↦ nonzeroList[k]`.
  have hcard : predIdx S Q w ≤ (nonzeroList S Q).length := by
    rw [hlen]; exact predIdx_le_paramD S Q w
  -- First show that for `k < (nonzeroList S Q).length`, `nonzeroList[k] ≤ w ↔ k < predIdx S Q w`.
  have hidx_iff : ∀ k (hk : k < (nonzeroList S Q).length),
      (nonzeroList S Q)[k]'hk ≤ w ↔ k < predIdx S Q w := by
    -- Let `T = (Finset.range (nonzeroList S Q).length).filter (fun j => nonzeroList[j] ≤ w)`.
    -- Since `nonzeroList` is strictly increasing, `T` is downward closed, hence `T = range |T|`.
    have hTcard : ((Finset.range (nonzeroList S Q).length).filter
        (fun j => if hj : j < (nonzeroList S Q).length then
          (nonzeroList S Q)[j]'hj ≤ w else False)).card = predIdx S Q w := by
      rw [predIdx_eq_card]
      refine Finset.card_bij
        (fun j hj => (nonzeroList S Q).getD j 0) ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_range] at hj
        rcases hj with ⟨hj, hle⟩
        simp only [hj, ↓reduceDIte] at hle
        rw [hget j hj, mem_filter]
        exact ⟨mem_nonzeroList.mp (List.getElem_mem hj), hle⟩
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [mem_filter, mem_range] at hj₁ hj₂
        rw [hget j₁ hj₁.1, hget j₂ hj₂.1] at heq
        exact (List.Nodup.getElem_inj_iff (nonzeroList_nodup S Q)).mp heq
      · intro z hz
        simp only [mem_filter] at hz
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (mem_nonzeroList.mpr hz.1)
        refine ⟨j, ?_, hget j hj⟩
        rw [mem_filter, mem_range]
        exact ⟨hj, by simp [hj, hz.2]⟩
    intro k hk
    let T := (Finset.range (nonzeroList S Q).length).filter
      (fun j => if hj : j < (nonzeroList S Q).length then
        (nonzeroList S Q)[j]'hj ≤ w else False)
    have hdown : ∀ a b, a < b → b ∈ T → a ∈ T := by
      intro a b hab hb
      simp only [T, mem_filter, mem_range] at hb ⊢
      rcases hb with ⟨hb, hble⟩
      simp only [hb, ↓reduceDIte] at hble
      have ha : a < (nonzeroList S Q).length := lt_trans hab hb
      exact ⟨ha, by simp [ha, le_of_lt (lt_of_lt_of_le (hmono a b ha hb hab) hble)]⟩
    have hTeq : T = Finset.range T.card := by
      -- Standard downward-closed subset of `ℕ` equals `range card`.
      have hsub : ∀ x ∈ T, x < T.card := by
        intro x hx
        have hrx : Finset.range (x + 1) ⊆ T := by
          intro y hy
          rw [mem_range] at hy
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hy) with rfl | hlt
          · exact hx
          · exact hdown y x hlt hx
        have hle := Finset.card_le_card hrx
        rw [Finset.card_range] at hle
        omega
      exact Finset.eq_of_subset_of_card_le (fun x hx => mem_range.mpr (hsub x hx))
        (by rw [Finset.card_range])
    have hkT : k ∈ T ↔ (nonzeroList S Q)[k]'hk ≤ w := by
      simp [T, hk]
    rw [← hkT, hTeq, mem_range, hTcard]
  symm
  refine Finset.sum_bij (fun k _ => (nonzeroList S Q).getD k 0) ?_ ?_ ?_ ?_
  · intro k hk
    rw [mem_range] at hk
    have hk' : k < (nonzeroList S Q).length := lt_of_lt_of_le hk hcard
    rw [hget k hk', mem_filter]
    exact ⟨mem_nonzeroList.mp (List.getElem_mem hk'), (hidx_iff k hk').mpr hk⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [mem_range] at hk₁ hk₂
    have hk₁' : k₁ < (nonzeroList S Q).length := lt_of_lt_of_le hk₁ hcard
    have hk₂' : k₂ < (nonzeroList S Q).length := lt_of_lt_of_le hk₂ hcard
    rw [hget k₁ hk₁', hget k₂ hk₂'] at heq
    exact (List.Nodup.getElem_inj_iff (nonzeroList_nodup S Q)).mp heq
  · intro z hz
    rw [mem_filter] at hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (mem_nonzeroList.mpr hz.1)
    exact ⟨k, mem_range.mpr ((hidx_iff k hk).mp hz.2), hget k hk⟩
  · intro k _
    rfl

/-- **Lemma 2 (indexed sum form)** (`lem:sparse_lmm_evaluation`, `main.tex:228`):
`lmco(w) = ∑_{k=1}^{pred(w)} δ(z_k)`. -/
theorem lmco_eq_sum_nonzeroList_predIdx (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    (lmco S Q w : ℤ) =
      ∑ k ∈ Finset.range (predIdx S Q w), delta S Q ((nonzeroList S Q).getD k 0) := by
  rw [lmco_eq_sum_nonzeroSet_le S hQ hw, sum_nonzeroSet_filter_eq_sum_range_predIdx]

/-- **Lemma 2 (predecessor form)** (`lem:sparse_lmm_evaluation`, `main.tex:228`):
If `z` is the predecessor of `w` in `Z_{S,Q}` (with `w ≤ S.length`), then `lmco(w) = lmco(z)`. -/
theorem lmco_eq_lmco_predVal (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w z : ℕ} (hw : w ≤ S.length) (hpred : predVal S Q w = some z) :
    lmco S Q w = lmco S Q z := by
  obtain ⟨hzmem, hzw, hmax⟩ := predVal_eq_some_iff.mp hpred
  have hzlen : z ≤ S.length := (mem_nonzeroSet.mp hzmem).2.1
  have hint : (lmco S Q w : ℤ) = (lmco S Q z : ℤ) := by
    rw [lmco_eq_sum_nonzeroSet_le S hQ hw, lmco_eq_sum_nonzeroSet_le S hQ hzlen]
    congr 1
    ext y
    simp only [mem_filter]
    constructor
    · rintro ⟨hy, hyw⟩; exact ⟨hy, hmax y hy hyw⟩
    · rintro ⟨hy, hyz⟩; exact ⟨hy, le_trans hyz hzw⟩
  exact Int.ofNat.inj hint

/-- **Lemma 2 (no-predecessor case)** (`lem:sparse_lmm_evaluation`, `main.tex:230`):
If `w ≤ S.length` has no predecessor in `Z_{S,Q}`, then `lmco(w) = 0`. -/
theorem lmco_eq_zero_of_predVal_none (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) (hpred : predVal S Q w = none) :
    lmco S Q w = 0 := by
  have hall := predVal_eq_none_iff.mp hpred
  have hempty : (nonzeroSet S Q).filter (· ≤ w) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    simp only [mem_filter] at hy
    have := hall y hy.1
    omega
  have hint : (lmco S Q w : ℤ) = 0 := by
    rw [lmco_eq_sum_nonzeroSet_le S hQ hw, hempty, Finset.sum_empty]
  exact Int.ofNat.inj hint

/-! ## Lemma 3 and Section 2.2: The $O(\sqrt{nq})$ Upper Bound (`main.tex:242-266`) -/

/-- **Lemma 3 (pointwise crossing bound)** (`lem:minimal_match_crossing_index`, `main.tex:249`):
For every index `k`, at most `q = |Q|` minimal co-occurrences contain `k`. -/
theorem card_minimal_containing_le (S : List α) {Q : Finset α} (hQ : Q.Nonempty) (k : ℕ) :
    ((Finset.range (numMinimal S Q)).filter
      (fun i => minLeft S Q i ≤ k ∧ k ≤ minRight S Q i)).card ≤ Q.card := by
  let A := (Finset.range (numMinimal S Q)).filter
    (fun i => minLeft S Q i ≤ k ∧ k ≤ minRight S Q i)
  -- Each `i ∈ A` has a unique witness character `c ∈ Q` at `minLeft S Q i`.
  have hex : ∀ i ∈ A, ∃ c ∈ Q, charAt S (minLeft S Q i) = some c ∧
      ∀ t, minLeft S Q i + 1 ≤ t → t ≤ minRight S Q i → charAt S t ≠ some c := by
    intro i hi
    simp only [A, mem_filter, mem_range] at hi
    exact (isMinimal_minLeft_minRight S Q hi.1).isLeftMinimal.left_char_mem_and_unique hQ
  -- Map `i ∈ A` to its character in `Q`; this map is injective on `A`.
  classical
  let f : ℕ → α := fun i =>
    if h : i ∈ A then Classical.choose (hex i h) else Classical.choose hQ
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hi' : i ∈ A := Finset.mem_coe.mp hi
    rw [Finset.mem_coe]
    simp only [f, hi', ↓reduceDIte]
    exact (Classical.choose_spec (hex i hi')).1
  · intro i hi j hj hfeq
    have hi' : i ∈ A := Finset.mem_coe.mp hi
    have hj' : j ∈ A := Finset.mem_coe.mp hj
    simp only [f, hi', hj', ↓reduceDIte] at hfeq
    have hsi := Classical.choose_spec (hex i hi')
    have hsj := Classical.choose_spec (hex j hj')
    have hci : charAt S (minLeft S Q i) = some (Classical.choose (hex i hi')) := hsi.2.1
    have hcj : charAt S (minLeft S Q j) = some (Classical.choose (hex i hi')) := by
      rw [hfeq]; exact hsj.2.1
    have hci' : charAt S (minLeft S Q i) = some (Classical.choose (hex j hj')) := by
      rw [← hfeq]; exact hci
    simp only [A, mem_filter, mem_range] at hi' hj'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hll := minLeft_strictMono S Q hlt hj'.1
      exact hsi.2.2 (minLeft S Q j) (by omega) (le_trans hj'.2.1 hi'.2.2) hcj
    · have hll := minLeft_strictMono S Q hgt hi'.1
      exact hsj.2.2 (minLeft S Q i) (by omega) (le_trans hi'.2.1 hj'.2.2) hci'

/-- **Lemma 3** (`lem:minimal_match_crossing_index`, `main.tex:242-253`):
The sum of the lengths of all minimal co-occurrences is at most `n * q`. -/
theorem sum_minimal_len_le (S : List α) {Q : Finset α} (hQ : Q.Nonempty) :
    ∑ i ∈ Finset.range (numMinimal S Q), intervalLen (minLeft S Q i) (minRight S Q i) ≤
      S.length * Q.card := by
  have hrew : ∀ i ∈ Finset.range (numMinimal S Q),
      intervalLen (minLeft S Q i) (minRight S Q i) =
        ((Finset.Icc 1 S.length).filter
          (fun k => minLeft S Q i ≤ k ∧ k ≤ minRight S Q i)).card := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    have hco := (isMinimal_minLeft_minRight S Q hi').isCoOccurrence
    have h1 := hco.one_le_left
    have hlr := hco.left_le_right
    have hr := hco.right_le_length
    have hfilt : (Finset.Icc 1 S.length).filter
        (fun k => minLeft S Q i ≤ k ∧ k ≤ minRight S Q i) =
        Finset.Icc (minLeft S Q i) (minRight S Q i) := by
      ext k
      simp only [mem_filter, mem_Icc]
      omega
    rw [hfilt, Nat.card_Icc, intervalLen_of_le hlr]
    omega
  calc
    ∑ i ∈ Finset.range (numMinimal S Q), intervalLen (minLeft S Q i) (minRight S Q i)
        = ∑ i ∈ Finset.range (numMinimal S Q),
            ∑ k ∈ Finset.Icc 1 S.length,
              if minLeft S Q i ≤ k ∧ k ≤ minRight S Q i then 1 else 0 := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [hrew i hi, Finset.card_filter]
    _ = ∑ k ∈ Finset.Icc 1 S.length,
          ∑ i ∈ Finset.range (numMinimal S Q),
            if minLeft S Q i ≤ k ∧ k ≤ minRight S Q i then 1 else 0 := Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc 1 S.length,
          ((Finset.range (numMinimal S Q)).filter
            (fun i => minLeft S Q i ≤ k ∧ k ≤ minRight S Q i)).card := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.card_filter]
    _ ≤ ∑ _k ∈ Finset.Icc 1 S.length, Q.card :=
          Finset.sum_le_sum fun k _ => card_minimal_containing_le S hQ k
    _ = S.length * Q.card := by
          simp [Nat.card_Icc]

/-- The finset of all candidate lengths `len(ℓ_i, r_i)` and `len(ℓ_i, r_{i+1})` in `[2, n]`
generated by minimal co-occurrences (`main.tex:255`). -/
noncomputable def candLengths (S : List α) (Q : Finset α) : Finset ℕ :=
  (((Finset.range (numMinimal S Q)).image
      (fun i => intervalLen (minLeft S Q i) (minRight S Q i))) ∪
   ((Finset.range (numMinimal S Q)).image
      (fun i => intervalLen (minLeft S Q i) (minRight S Q (i + 1))))).filter
    (fun k => 2 ≤ k ∧ k ≤ S.length)

/-- Every element of `Z_{S,Q}` belongs to `candLengths S Q` (`main.tex:255`). -/
theorem nonzeroSet_subset_candLengths (S : List α) (Q : Finset α) :
    nonzeroSet S Q ⊆ candLengths S Q := by
  intro w hw
  rcases mem_nonzeroSet.mp hw with ⟨hw2, hwlen, hne⟩
  simp only [candLengths, mem_filter, mem_union, mem_image, mem_range]
  refine ⟨?_, hw2, hwlen⟩
  by_contra hnot
  push Not at hnot
  have hzero : delta S Q w = 0 := by
    rw [delta_eq_sum_minimal S hw2]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    have h1 := hnot.1 i hi'
    have h2 := hnot.2 i hi'
    simp [h1, h2]
  exact hne hzero

/-- Telescoping bound on gap lengths between consecutive minimal right endpoints:
`∑_{i=0}^{μ-1} len(r_i + 1, r_{i+1}) ≤ S.length`. -/
theorem sum_minRight_gaps_le (S : List α) (Q : Finset α) :
    ∑ i ∈ Finset.range (numMinimal S Q),
      intervalLen (minRight S Q i + 1) (minRight S Q (i + 1)) ≤ S.length := by
  cases hμ : numMinimal S Q with
  | zero => simp
  | succ m =>
    have htele : ∀ t ≤ m + 1,
        ∑ i ∈ Finset.range t, intervalLen (minRight S Q i + 1) (minRight S Q (i + 1)) =
          minRight S Q t - minRight S Q 0 := by
      intro t ht
      induction t with
      | zero => simp
      | succ k ih =>
        have hk : k < numMinimal S Q := by omega
        have hrlt := minRight_lt_succ S Q hk
        have hrmono := minRight_mono S Q (Nat.zero_le k)
        rw [Finset.sum_range_succ, ih (by omega), intervalLen_of_le (by omega)]
        omega
    rw [htele (m + 1) le_rfl, minRight_of_ge S Q (by omega)]
    have hpos : 1 ≤ minRight S Q 0 := by
      have h0 : 0 < numMinimal S Q := by omega
      have hco := (isMinimal_minLeft_minRight S Q h0).isCoOccurrence
      have := hco.one_le_left
      have := hco.left_le_right
      omega
    omega

/-- Sum of all distinct candidate lengths is at most `2 n q + n` (`main.tex:256-261`). -/
theorem sum_candLengths_le (S : List α) {Q : Finset α} (hQ : Q.Nonempty) :
    ∑ z ∈ candLengths S Q, z ≤ 2 * S.length * Q.card + S.length := by
  let A := (Finset.range (numMinimal S Q)).image
    (fun i => intervalLen (minLeft S Q i) (minRight S Q i))
  let B := (Finset.range (numMinimal S Q)).image
    (fun i => intervalLen (minLeft S Q i) (minRight S Q (i + 1)))
  have hsub : candLengths S Q ⊆ A ∪ B := Finset.filter_subset _ _
  have h1 : ∑ z ∈ candLengths S Q, z ≤ ∑ z ∈ A ∪ B, z :=
    Finset.sum_le_sum_of_subset hsub
  have h2 : ∑ z ∈ A ∪ B, z ≤ (∑ z ∈ A, z) + (∑ z ∈ B, z) := by
    have hui := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := id)
    dsimp only [id] at hui
    omega
  have hA : ∑ z ∈ A, z ≤ ∑ i ∈ Finset.range (numMinimal S Q),
      intervalLen (minLeft S Q i) (minRight S Q i) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have hB : ∑ z ∈ B, z ≤ ∑ i ∈ Finset.range (numMinimal S Q),
      intervalLen (minLeft S Q i) (minRight S Q (i + 1)) :=
    Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
  have hsplit : ∑ i ∈ Finset.range (numMinimal S Q),
        intervalLen (minLeft S Q i) (minRight S Q (i + 1)) =
      (∑ i ∈ Finset.range (numMinimal S Q),
        intervalLen (minLeft S Q i) (minRight S Q i)) +
      (∑ i ∈ Finset.range (numMinimal S Q),
        intervalLen (minRight S Q i + 1) (minRight S Q (i + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    exact intervalLen_add_right
      (isMinimal_minLeft_minRight S Q hi').isCoOccurrence.left_le_right
      (minRight_lt_succ S Q hi')
  have hL3 := sum_minimal_len_le S hQ
  have hgap := sum_minRight_gaps_le S Q
  linarith

/-- **Section 2.2 sum bound** (`main.tex:256-261`): `∑_{z ∈ Z} z ≤ 2 n q + n`. -/
theorem sum_nonzeroSet_le (S : List α) {Q : Finset α} (hQ : Q.Nonempty) :
    ∑ z ∈ nonzeroSet S Q, z ≤ 2 * S.length * Q.card + S.length :=
  le_trans (Finset.sum_le_sum_of_subset (nonzeroSet_subset_candLengths S Q))
    (sum_candLengths_le S hQ)

/-- Auxiliary triangular inequality: any finset `A ⊆ ℕ` of positive integers satisfies
`|A|(|A| + 1) ≤ 2 ∑_{z ∈ A} z` (`main.tex:265`). -/
theorem card_mul_succ_le_two_mul_sum {A : Finset ℕ} (hpos : ∀ z ∈ A, 1 ≤ z) :
    A.card * (A.card + 1) ≤ 2 * ∑ z ∈ A, z := by
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases hne : A.Nonempty
    · let m := A.max' hne
      have hm : m ∈ A := Finset.max'_mem A hne
      have hss : A.erase m ⊂ A := Finset.erase_ssubset hm
      have hpos' : ∀ z ∈ A.erase m, 1 ≤ z := fun z hz => hpos z (Finset.mem_of_mem_erase hz)
      have hrec := ih (A.erase m) hss hpos'
      have hcard : (A.erase m).card + 1 = A.card := Finset.card_erase_add_one hm
      have hsum : ∑ z ∈ A.erase m, z + m = ∑ z ∈ A, z := Finset.sum_erase_add A _ hm
      have hmge : A.card ≤ m := by
        have hsub : A ⊆ Finset.Icc 1 m := fun z hz =>
          Finset.mem_Icc.mpr ⟨hpos z hz, Finset.le_max' A z hz⟩
        have hle := Finset.card_le_card hsub
        rw [Nat.card_Icc] at hle
        omega
      nlinarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- **Section 2.2 bound** (`main.tex:263-266`): `d(d + 1) ≤ 4 n q + 2 n`. -/
theorem paramD_mul_succ_le (S : List α) {Q : Finset α} (hQ : Q.Nonempty) :
    paramD S Q * (paramD S Q + 1) ≤ 4 * S.length * Q.card + 2 * S.length := by
  rw [paramD_eq_card]
  have hpos : ∀ z ∈ nonzeroSet S Q, 1 ≤ z := fun z hz => by
    have := (mem_nonzeroSet.mp hz).1; omega
  have htri := card_mul_succ_le_two_mul_sum hpos
  have hsum := sum_nonzeroSet_le S hQ
  linarith

/-- **Theorem 1(c) upper bound (explicit quadratic form)** (`main.tex:131,263-266`):
For `2 ≤ |Q|`, `d^2 ≤ 5 n q` (hence `d = O(√(nq))`). -/
theorem paramD_sq_le (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) :
    paramD S Q ^ 2 ≤ 5 * S.length * Q.card := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have htri := paramD_mul_succ_le S hQne
  have h2n : 2 * S.length ≤ S.length * Q.card := by nlinarith
  nlinarith

/-- The number of distinct candidate lengths `d_cand = |candLengths S Q|` also satisfies
`d_cand^2 ≤ 5 n q` (used in the sharp single-pass working-space repair of Appendix A). -/
theorem candLengths_card_sq_le (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) :
    (candLengths S Q).card ^ 2 ≤ 5 * S.length * Q.card := by
  have hQne : Q.Nonempty := Finset.card_pos.mp (by omega)
  have hpos : ∀ z ∈ candLengths S Q, 1 ≤ z := fun z hz => by
    simp only [candLengths, mem_filter] at hz; omega
  have htri := card_mul_succ_le_two_mul_sum hpos
  have hsum := sum_candLengths_le S hQne
  have h2n : 2 * S.length ≤ S.length * Q.card := by nlinarith
  nlinarith

/-! ## Section 3: Lemma 4 and Equation (1) (`main.tex:271-294`) -/

/-- Additive form of **Lemma 4** (`lem:coocc_eval_lmm`, `main.tex:271-282`):
For `2 ≤ |Q|` and `w ≤ S.length`, `∑_{i=2}^w lmco(i) = co(w) + (w - r₁)`. -/
theorem sum_lmco_eq_co_add (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    ∑ i ∈ Finset.Icc 2 w, lmco S Q i = co S Q w + (w - firstRightEndpoint S Q) := by
  classical
  -- Express `∑_{i=2}^w lmco(i)` as the number of right endpoints `k ∈ [1, n]` that have a
  -- left-minimal co-occurrence of length `≤ w`.
  have hLHS : ∑ i ∈ Finset.Icc 2 w, lmco S Q i =
      ((Finset.Icc 1 S.length).filter (fun k =>
        ∃ l, IsLeftMinimal S Q l k ∧ intervalLen l k ≤ w)).card := by
    have hsigma : ∑ i ∈ Finset.Icc 2 w, lmco S Q i =
        ((Finset.Icc 2 w).biUnion (lmcoIntervals S Q)).card := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun i _ => lmco_eq_card_lmcoIntervals S Q i
      · intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hpi hpj
        rw [mem_lmcoIntervals] at hpi hpj
        exact hij (hpi.1.symm.trans hpj.1)
    rw [hsigma]
    refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_biUnion] at hp
      rcases hp with ⟨i, hi, hp⟩
      rw [mem_Icc] at hi
      rw [mem_lmcoIntervals] at hp
      rw [mem_filter, mem_Icc]
      have hco := hp.2.isCoOccurrence
      exact ⟨⟨le_trans hco.one_le_left hco.left_le_right, hco.right_le_length⟩,
        p.1, hp.2, by omega⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_biUnion] at hp₁ hp₂
      rcases hp₁ with ⟨_, _, hp₁⟩
      rcases hp₂ with ⟨_, _, hp₂⟩
      rw [mem_lmcoIntervals] at hp₁ hp₂
      have hp2 : p₁.2 = p₂.2 := heq
      rw [← hp2] at hp₂
      exact Prod.ext (hp₁.2.left_unique hp₂.2) hp2
    · intro k hk
      rw [mem_filter, mem_Icc] at hk
      rcases hk with ⟨_, l, hlm, hlen⟩
      have h2 := hlm.isCoOccurrence.two_le_intervalLen hQ
      refine ⟨(l, k), ?_, rfl⟩
      rw [Finset.mem_biUnion]
      exact ⟨intervalLen l k, mem_Icc.mpr ⟨h2, hlen⟩, mem_lmcoIntervals.mpr ⟨rfl, hlm⟩⟩
  rw [hLHS]
  -- Partition the `k`-set into `k < w` and `k ≥ w`.
  let K := (Finset.Icc 1 S.length).filter (fun k =>
    ∃ l, IsLeftMinimal S Q l k ∧ intervalLen l k ≤ w)
  have hpart : K.card =
      (K.filter (fun k => w ≤ k)).card + (K.filter (fun k => ¬ w ≤ k)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext k
      simp only [mem_union, mem_filter]
      by_cases hwk : w ≤ k <;> simp [hwk]
    · rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [mem_filter] at hk1 hk2
      exact hk2.2 hk1.2
  rw [hpart]
  -- Part 1: `K.filter (w ≤ ·)` is in bijection with `coIntervals S Q w`.
  have hge : (K.filter (fun k => w ≤ k)).card = co S Q w := by
    rw [co_eq_card_coIntervals]
    refine Finset.card_bij (fun k _ => (k + 1 - w, k)) ?_ ?_ ?_
    · intro k hk
      simp only [K, mem_filter, mem_Icc] at hk
      rcases hk with ⟨⟨⟨hk1, hklen⟩, l, hlm, hlen⟩, hwk⟩
      have hco := hlm.isCoOccurrence
      have hwpos : 1 ≤ w := by
        have := hco.two_le_intervalLen hQ; omega
      have hlen' : k - l + 1 ≤ w := by
        rwa [intervalLen_of_le hco.left_le_right] at hlen
      rw [mem_coIntervals]
      refine ⟨?_, hco.mono (by omega) (by omega) le_rfl hklen⟩
      rw [intervalLen_of_le (by omega)]
      omega
    · intro k₁ _ k₂ _ heq
      exact congrArg Prod.snd heq
    · intro p hp
      rw [mem_coIntervals] at hp
      rcases hp with ⟨hlen, hco⟩
      obtain ⟨l, hpl, hlm⟩ := exists_isLeftMinimal_of_isCoOccurrence hco
      have h1 := hco.one_le_left
      have hlr := hco.left_le_right
      have hr := hco.right_le_length
      have hlm_lr := hlm.isCoOccurrence.left_le_right
      have hlen' : p.2 - p.1 + 1 = w := by rwa [intervalLen_of_le hlr] at hlen
      refine ⟨p.2, ?_, Prod.ext (by omega) rfl⟩
      simp only [K, mem_filter, mem_Icc]
      refine ⟨⟨⟨by omega, hr⟩, l, hlm, ?_⟩, by omega⟩
      rw [intervalLen_of_le hlm_lr]
      omega
  -- Part 2: `K.filter (¬ w ≤ ·)` is exactly `Finset.Ico (firstRightEndpoint S Q) w`.
  have hlt : (K.filter (fun k => ¬ w ≤ k)).card = w - firstRightEndpoint S Q := by
    have heq : K.filter (fun k => ¬ w ≤ k) = Finset.Ico (firstRightEndpoint S Q) w := by
      ext k
      simp only [K, mem_filter, mem_Icc, mem_Ico, not_le]
      constructor
      · rintro ⟨⟨_, l, hlm, _⟩, hkw⟩
        have hr1 : firstRightEndpoint S Q ≤ k := by
          by_contra hlt'
          exact no_leftMinimal_ending_lt_firstRight (by omega) hlm
        exact ⟨hr1, hkw⟩
      · rintro ⟨hr1, hkw⟩
        have hklen : k ≤ S.length := by omega
        obtain ⟨i, ⟨hi, hki1, hki2⟩, _⟩ := exists_unique_minIdx_of_ge_firstRight hr1 hklen
        have hlm := isLeftMinimal_of_between_minRight hi hki1 hki2
        have hco := hlm.isCoOccurrence
        have h1 := hco.one_le_left
        have hlr := hco.left_le_right
        refine ⟨⟨⟨by omega, hklen⟩, minLeft S Q i, hlm, ?_⟩, hkw⟩
        rw [intervalLen_of_le hlr]
        omega
    rw [heq, Nat.card_Ico]
  rw [hge, hlt]

/-- **Lemma 4 (`ℕ` form)** (`lem:coocc_eval_lmm`, `main.tex:275`):
`co(w) = (∑_{i=2}^w lmco(i)) - (w - r₁)` for `2 ≤ |Q|` and `w ≤ n`. -/
theorem co_eq_sum_lmco_sub (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    co S Q w = (∑ i ∈ Finset.Icc 2 w, lmco S Q i) - (w - firstRightEndpoint S Q) := by
  have h := sum_lmco_eq_co_add S hQ hw
  omega

/-- **Lemma 4 (`ℤ` `max` form)** (`lem:coocc_eval_lmm`, `main.tex:275`):
`co(w) = (∑_{i=2}^w lmco(i)) - max(w - r₁, 0)` for `2 ≤ |Q|` and `w ≤ n`. -/
theorem co_eq_sum_lmco_sub_int (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    (co S Q w : ℤ) =
      (∑ i ∈ Finset.Icc 2 w, (lmco S Q i : ℤ)) -
        max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 := by
  have h := sum_lmco_eq_co_add S hQ hw
  have hcast : (∑ i ∈ Finset.Icc 2 w, (lmco S Q i : ℤ)) =
      (co S Q w : ℤ) + ((w - firstRightEndpoint S Q : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, h, Nat.cast_add]
  have hmax : ((w - firstRightEndpoint S Q : ℕ) : ℤ) =
      max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 := by
    by_cases hle : firstRightEndpoint S Q ≤ w
    · rw [Nat.cast_sub hle, max_eq_left (by omega)]
    · have hsub : w - firstRightEndpoint S Q = 0 := by omega
      rw [hsub, Nat.cast_zero, max_eq_right (by omega)]
  linarith

/-- **Equation (1) (set form)** (`eq:lmm_sum_rewrite`, `main.tex:285-291`):
For `2 ≤ |Q|` and `w ≤ n`,
`∑_{i=2}^w lmco(i) = (w + 1) * lmco(w) - ∑_{z ∈ Z, z ≤ w} z * δ(z)`. -/
theorem sum_lmco_eq_pred_formula (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    ∑ i ∈ Finset.Icc 2 w, (lmco S Q i : ℤ) =
      ((w : ℤ) + 1) * (lmco S Q w : ℤ) -
        ∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), (z : ℤ) * delta S Q z := by
  have h1 : ∑ i ∈ Finset.Icc 2 w, (lmco S Q i : ℤ) =
      ∑ i ∈ Finset.Icc 2 w, ∑ z ∈ (nonzeroSet S Q).filter (· ≤ w),
        if z ≤ i then delta S Q z else 0 := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiw : i ≤ w := (mem_Icc.mp hi).2
    rw [lmco_eq_sum_nonzeroSet_le S hQ (le_trans hiw hw), ← Finset.sum_filter]
    congr 1
    ext z
    simp only [mem_filter]
    exact ⟨fun ⟨hz, hzi⟩ => ⟨⟨hz, le_trans hzi hiw⟩, hzi⟩, fun ⟨⟨hz, _⟩, hzi⟩ => ⟨hz, hzi⟩⟩
  rw [h1, Finset.sum_comm]
  have h2 : ∀ z ∈ (nonzeroSet S Q).filter (· ≤ w),
      (∑ i ∈ Finset.Icc 2 w, if z ≤ i then delta S Q z else 0) =
        ((w : ℤ) + 1 - (z : ℤ)) * delta S Q z := by
    intro z hz
    simp only [mem_filter, mem_nonzeroSet] at hz
    rcases hz with ⟨⟨hz2, _, _⟩, hzw⟩
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 2 w).filter (fun i => z ≤ i) = Finset.Icc z w := by
      ext i
      simp only [mem_filter, mem_Icc]
      omega
    rw [hfilt, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcast : ((w + 1 - z : ℕ) : ℤ) = (w : ℤ) + 1 - (z : ℤ) := by omega
    rw [hcast]
  rw [Finset.sum_congr rfl h2]
  have hlin : ∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), ((w : ℤ) + 1 - (z : ℤ)) * delta S Q z =
      ((w : ℤ) + 1) * (∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), delta S Q z) -
        ∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), (z : ℤ) * delta S Q z := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => by ring
  rw [hlin, ← lmco_eq_sum_nonzeroSet_le S hQ hw]

/-- **Equation (1) (indexed `nonzeroList` form)** (`eq:lmm_sum_rewrite`, `main.tex:285-291`):
`∑_{i=2}^w lmco(i) = (w + 1) * lmco(w) - ∑_{k=1}^{pred(w)} z_k δ(z_k)`. -/
theorem sum_lmco_eq_pred_formula_list (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    ∑ i ∈ Finset.Icc 2 w, (lmco S Q i : ℤ) =
      ((w : ℤ) + 1) * (lmco S Q w : ℤ) -
        ∑ k ∈ Finset.range (predIdx S Q w),
          (((nonzeroList S Q).getD k 0 : ℕ) : ℤ) * delta S Q ((nonzeroList S Q).getD k 0) := by
  rw [sum_lmco_eq_pred_formula S hQ hw]
  congr 1
  exact sum_nonzeroSet_filter_eq_sum_range_predIdx S Q w (fun z => (z : ℤ) * delta S Q z)

/-- Combined Section 3 query formula for `co(w)` (`main.tex:294`):
`co(w) = (w + 1) * lmco(w) - ∑_{z ∈ Z, z ≤ w} z * δ(z) - max(w - r₁, 0)`. -/
theorem co_eq_pred_formula (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw : w ≤ S.length) :
    (co S Q w : ℤ) =
      ((w : ℤ) + 1) * (lmco S Q w : ℤ) -
        (∑ z ∈ (nonzeroSet S Q).filter (· ≤ w), (z : ℤ) * delta S Q z) -
        max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 := by
  rw [co_eq_sum_lmco_sub_int S hQ hw, sum_lmco_eq_pred_formula S hQ hw]

/-! ## Section 4: Reducing `lmco` Queries to `co` Queries (`main.tex:299-304`) -/

/-- **Section 4 identity** (`main.tex:300-304`):
`co(w) - co(w - 1) = lmco(w) - max(w - r₁, 0) + max(w - 1 - r₁, 0)` for `1 ≤ w ≤ n`. -/
theorem co_sub_co_eq_lmco_sub (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ S.length) :
    (co S Q w : ℤ) - (co S Q (w - 1) : ℤ) =
      (lmco S Q w : ℤ) - max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 +
        max (((w - 1 : ℕ) : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 := by
  rw [co_eq_sum_lmco_sub_int S hQ hw2, co_eq_sum_lmco_sub_int S hQ (by omega : w - 1 ≤ S.length)]
  by_cases hw2' : 2 ≤ w
  · have hIcc : Finset.Icc 2 w = insert w (Finset.Icc 2 (w - 1)) := by
      ext x; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp; omega)]
    ring
  · have hw_eq : w = 1 := by omega
    subst hw_eq
    simp [lmco_one_of_two_le_card S hQ]

/-- **Section 4 `lmco`-to-`co` reduction** (`main.tex:299-304`):
`lmco(w) = co(w) - co(w - 1) + 1_{r₁ < w}` for `1 ≤ w ≤ n`. -/
theorem lmco_eq_co_sub_add_indicator (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {w : ℕ} (hw1 : 1 ≤ w) (hw2 : w ≤ S.length) :
    (lmco S Q w : ℤ) =
      (co S Q w : ℤ) - (co S Q (w - 1) : ℤ) +
        if firstRightEndpoint S Q < w then 1 else 0 := by
  have h := co_sub_co_eq_lmco_sub S hQ hw1 hw2
  have hwsub : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := by omega
  rw [hwsub] at h
  split_ifs with hlt
  · have h1 : max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 =
        (w : ℤ) - (firstRightEndpoint S Q : ℤ) := max_eq_left (by omega)
    have h2 : max ((w : ℤ) - 1 - (firstRightEndpoint S Q : ℤ)) 0 =
        (w : ℤ) - 1 - (firstRightEndpoint S Q : ℤ) := max_eq_left (by omega)
    linarith
  · have h1 : max ((w : ℤ) - (firstRightEndpoint S Q : ℤ)) 0 = 0 := max_eq_right (by omega)
    have h2 : max ((w : ℤ) - 1 - (firstRightEndpoint S Q : ℤ)) 0 = 0 := max_eq_right (by omega)
    linarith

/-! ## Appendix A: Characterization of Minimal Co-Occurrences via `runningLm` (`main.tex:429`) -/

/-- `lm(j) = 0` for `j < r₁`. -/
theorem runningLm_eq_zero_of_lt_firstRight {S : List α} {Q : Finset α} {j : ℕ}
    (hj : j < firstRightEndpoint S Q) : runningLm S Q j = 0 := by
  apply runningLm_eq_zero_of_not_exists
  rintro ⟨i, hlm⟩
  exact no_leftMinimal_ending_lt_firstRight hj hlm

/-- `lm(r_i) = len(ℓ_i, r_i)` (`main.tex:429`). -/
theorem runningLm_at_minRight (S : List α) (Q : Finset α) {i : ℕ}
    (hi : i < numMinimal S Q) :
    runningLm S Q (minRight S Q i) = intervalLen (minLeft S Q i) (minRight S Q i) :=
  runningLm_eq_of_isLeftMinimal (isMinimal_minLeft_minRight S Q hi).isLeftMinimal

/-- For `r_i < j < r_{i+1}`, `lm(j) = lm(j - 1) + 1` (`main.tex:429`). -/
theorem runningLm_step_between (S : List α) (Q : Finset α) {i j : ℕ}
    (hi : i < numMinimal S Q) (hj1 : minRight S Q i < j)
    (hj2 : j < minRight S Q (i + 1)) :
    runningLm S Q j = runningLm S Q (j - 1) + 1 := by
  have h1 := isLeftMinimal_of_between_minRight hi (le_of_lt hj1) hj2
  have h2 := isLeftMinimal_of_between_minRight hi (by omega : minRight S Q i ≤ j - 1)
    (by omega : j - 1 < minRight S Q (i + 1))
  rw [runningLm_eq_of_isLeftMinimal h1, runningLm_eq_of_isLeftMinimal h2]
  have hlr := (isMinimal_minLeft_minRight S Q hi).isCoOccurrence.left_le_right
  rw [intervalLen_of_le (by omega), intervalLen_of_le (by omega)]
  omega

/-- For `1 ≤ i < μ` (i.e. 2nd through `μ`-th minimal co-occurrence),
`lm(r_i) ≤ lm(r_i - 1)` (`main.tex:429`). -/
theorem runningLm_le_pred_at_minRight (S : List α) (Q : Finset α) {i : ℕ}
    (hi0 : 0 < i) (hi : i < numMinimal S Q) :
    runningLm S Q (minRight S Q i) ≤ runningLm S Q (minRight S Q i - 1) := by
  have him1 : i - 1 < numMinimal S Q := by omega
  have hrlt : minRight S Q (i - 1) < minRight S Q i :=
    minRight_strictMono S Q (by omega) hi
  have hllt : minLeft S Q (i - 1) < minLeft S Q i :=
    minLeft_strictMono S Q (by omega) hi
  have hsucc : (i - 1) + 1 = i := by omega
  have hlm_prev : IsLeftMinimal S Q (minLeft S Q (i - 1)) (minRight S Q i - 1) := by
    apply isLeftMinimal_of_between_minRight him1 (by omega)
    rw [hsucc]
    omega
  rw [runningLm_at_minRight S Q hi, runningLm_eq_of_isLeftMinimal hlm_prev]
  have hlr1 := (isMinimal_minLeft_minRight S Q hi).isCoOccurrence.left_le_right
  have hlr0 := (isMinimal_minLeft_minRight S Q him1).isCoOccurrence.left_le_right
  rw [intervalLen_of_le hlr1, intervalLen_of_le (by omega)]
  omega

/-- **Appendix A detection criterion** (`main.tex:432`):
For `2 ≤ |Q|` and `1 ≤ j ≤ n`, a minimal co-occurrence ends at `j` iff `lm(j) > 0` and
`lm(j) ≠ lm(j - 1) + 1`. -/
theorem exists_isMinimal_ending_iff_runningLm (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ S.length) :
    (∃ l, IsMinimal S Q l j) ↔
      0 < runningLm S Q j ∧ runningLm S Q j ≠ runningLm S Q (j - 1) + 1 := by
  constructor
  · rintro ⟨l, hmin⟩
    obtain ⟨i, hi, rfl, rfl⟩ := exists_index_of_isMinimal hmin
    have h2 := hmin.isCoOccurrence.two_le_intervalLen hQ
    rw [runningLm_at_minRight S Q hi]
    refine ⟨by omega, ?_⟩
    cases i with
    | zero =>
      have hlt : minRight S Q 0 - 1 < firstRightEndpoint S Q := by
        rw [firstRightEndpoint_eq]
        have := hmin.isCoOccurrence.one_le_left
        have := hmin.isCoOccurrence.left_le_right
        omega
      rw [runningLm_eq_zero_of_lt_firstRight hlt]
      omega
    | succ k =>
      have hle := runningLm_le_pred_at_minRight S Q (by omega : 0 < k + 1) hi
      rw [runningLm_at_minRight S Q hi] at hle
      omega
  · rintro ⟨hpos, hne⟩
    have hr1 : firstRightEndpoint S Q ≤ j := by
      by_contra hlt
      have h0 := runningLm_eq_zero_of_lt_firstRight (by omega : j < firstRightEndpoint S Q)
      omega
    obtain ⟨i, ⟨hi, hki1, hki2⟩, _⟩ := exists_unique_minIdx_of_ge_firstRight hr1 hj2
    rcases eq_or_lt_of_le hki1 with rfl | hgt
    · exact ⟨minLeft S Q i, isMinimal_minLeft_minRight S Q hi⟩
    · exfalso
      exact hne (runningLm_step_between S Q hi hgt hki2)

/-- Whenever `0 < runningLm S Q j` and `runningLm S Q j ≠ runningLm S Q (j - 1) + 1` (with
`2 ≤ |Q|` and `1 ≤ j ≤ n`), the interval `[j - lm(j) + 1, j]` is a minimal co-occurrence
(`main.tex:432`). -/
theorem isMinimal_of_runningLm_drop (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ S.length)
    (hpos : 0 < runningLm S Q j) (hne : runningLm S Q j ≠ runningLm S Q (j - 1) + 1) :
    IsMinimal S Q (j - runningLm S Q j + 1) j := by
  obtain ⟨l, hmin⟩ := (exists_isMinimal_ending_iff_runningLm S hQ hj1 hj2).mpr ⟨hpos, hne⟩
  have hlm := runningLm_eq_of_isLeftMinimal hmin.isLeftMinimal
  have hlr := hmin.isCoOccurrence.left_le_right
  have h1 := hmin.isCoOccurrence.one_le_left
  rw [intervalLen_of_le hlr] at hlm
  have heq : j - runningLm S Q j + 1 = l := by omega
  rwa [heq]

end Papers.arxiv_2206_10383
