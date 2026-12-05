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

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import CslibFrontier.DataStructure.OrderedSet.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for the Co-Occurrence Problem (`arXiv:2206.10383`)

This module defines the fundamental objects of Philip Bille, Inge Li Gørtz, and Tord Stordalen,
*The Complexity of the Co-Occurrence Problem* (`arXiv:2206.10383`,
`main.tex`):

* 1-indexed character access (`charAt`) and interval length (`intervalLen`),
* co-occurrences (`IsCoOccurrence`), left-minimal co-occurrences (`IsLeftMinimal`), and minimal
  co-occurrences (`IsMinimal`),
* query functions `co` ($\mathrm{co}_{S,Q}(w)$) and `lmco` ($\mathrm{lmco}_{S,Q}(w)$),
* the difference encoding `delta` ($\delta_{S,Q}(i)$), its nonzero support `nonzeroSet`
  ($Z_{S,Q}$), and the sparsity parameter `paramD` ($d_{S,Q} = |Z_{S,Q}|$),
* the sorted enumeration of minimal co-occurrences `minimalList` ($[\ell_1, r_1], \ldots,
  [\ell_\mu, r_\mu]$ with sentinel $r_{\mu+1} = n + 1$),
* the predecessor index `predIdx` ($\mathrm{pred}(w)$), bridged to
  `Cslib.DataStructure.OrderedSet.predecessor`,
* the running left-minimal length `runningLm` ($\mathrm{lm}(j)$ from Appendix A),
* verification of the paper's Section 1 running example (`S = ----BC-ACCB--`, `Q = {A, B, C}`).
-/

public section

namespace Papers.arxiv_2206_10383

open Finset

section Basic

variable {α : Type*}

/-! ## 1-Indexed Substrings and Interval Lengths -/

/-- 1-indexed character access into a string `S : List α`: position `t ∈ [1, S.length]` returns
`some S[t - 1]`, and out-of-range positions (including `0`) return `none`. -/
def charAt (S : List α) : ℕ → Option α
  | 0 => none
  | k + 1 => S[k]?

@[simp]
theorem charAt_zero (S : List α) : charAt S 0 = none := by
  unfold charAt; rfl

@[simp]
theorem charAt_succ (S : List α) (k : ℕ) : charAt S (k + 1) = S[k]? := by
  unfold charAt; rfl

/-- `charAt S t = some c` holds iff `1 ≤ t ≤ S.length` and `S[t - 1] = c`. -/
theorem charAt_eq_some_iff {S : List α} {t : ℕ} {c : α} :
    charAt S t = some c ↔ ∃ (h1 : 1 ≤ t) (h2 : t ≤ S.length), S[t - 1]'(by omega) = c := by
  cases t with
  | zero => simp
  | succ k =>
    simp only [charAt_succ, List.getElem?_eq_some_iff, Nat.add_sub_cancel]
    constructor
    · rintro ⟨hk, rfl⟩
      exact ⟨by omega, by omega, rfl⟩
    · rintro ⟨_, h2, rfl⟩
      exact ⟨by omega, rfl⟩

/-- `charAt S t` is `none` outside `[1, S.length]`. -/
theorem charAt_eq_none_of_gt {S : List α} {t : ℕ} (ht : S.length < t) :
    charAt S t = none := by
  cases t with
  | zero => omega
  | succ k => exact List.getElem?_eq_none (by omega)

/-- `charAt` on a list concatenation. -/
theorem charAt_append (S₁ S₂ : List α) (t : ℕ) :
    charAt (S₁ ++ S₂) t =
      if t ≤ S₁.length then charAt S₁ t else charAt S₂ (t - S₁.length) := by
  cases t with
  | zero => simp
  | succ k =>
    simp only [charAt_succ, List.getElem?_append]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · have hk : k + 1 - S₁.length = (k - S₁.length) + 1 := by omega
      rw [hk, charAt_succ]

/-- Length `len(i, j) = j - i + 1` of a 1-indexed interval `[i, j]` (returns `0` if `j < i`). -/
def intervalLen (i j : ℕ) : ℕ :=
  if i ≤ j then j - i + 1 else 0

/-- `intervalLen i j = j - i + 1` whenever `i ≤ j`. -/
theorem intervalLen_of_le {i j : ℕ} (h : i ≤ j) : intervalLen i j = j - i + 1 := by
  simp [intervalLen, h]

/-- `intervalLen i j = 0` whenever `j < i`. -/
theorem intervalLen_of_gt {i j : ℕ} (h : j < i) : intervalLen i j = 0 := by
  have h' : ¬ i ≤ j := by omega
  simp [intervalLen, h']

/-- Positive interval lengths satisfy `1 ≤ intervalLen i j`. -/
theorem intervalLen_pos_of_le {i j : ℕ} (h : i ≤ j) : 0 < intervalLen i j := by
  rw [intervalLen_of_le h]; omega

/-- Splitting an interval `[i, k]` at `j` with `i ≤ j < k`. -/
theorem intervalLen_add_right {i j k : ℕ} (hij : i ≤ j) (hjk : j < k) :
    intervalLen i k = intervalLen i j + intervalLen (j + 1) k := by
  rw [intervalLen_of_le hij, intervalLen_of_le (by omega), intervalLen_of_le (by omega)]
  omega

/-! ## Co-Occurrences, Left-Minimal, and Minimal Co-Occurrences -/

/-- The 1-indexed interval `[i, j]` is a co-occurrence of `Q` in `S` if `1 ≤ i ≤ j ≤ S.length`
and every character `c ∈ Q` appears at some position `t ∈ [i, j]` of `S`. -/
def IsCoOccurrence (S : List α) (Q : Finset α) (i j : ℕ) : Prop :=
  1 ≤ i ∧ i ≤ j ∧ j ≤ S.length ∧ ∀ c ∈ Q, ∃ t, i ≤ t ∧ t ≤ j ∧ charAt S t = some c

/-- Semantic characterization of `IsCoOccurrence`. -/
theorem isCoOccurrence_iff {S : List α} {Q : Finset α} {i j : ℕ} :
    IsCoOccurrence S Q i j ↔
      1 ≤ i ∧ i ≤ j ∧ j ≤ S.length ∧ ∀ c ∈ Q, ∃ t, i ≤ t ∧ t ≤ j ∧ charAt S t = some c :=
  Iff.rfl

theorem IsCoOccurrence.one_le_left {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) : 1 ≤ i := h.1

theorem IsCoOccurrence.left_le_right {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) : i ≤ j := h.2.1

theorem IsCoOccurrence.right_le_length {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) : j ≤ S.length := h.2.2.1

theorem IsCoOccurrence.exists_charAt {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) {c : α} (hc : c ∈ Q) :
    ∃ t, i ≤ t ∧ t ≤ j ∧ charAt S t = some c := h.2.2.2 c hc

/-- Enlarging a co-occurrence `[i', j']` to a valid super-interval `[i, j]` preserves being a
co-occurrence. -/
theorem IsCoOccurrence.mono {S : List α} {Q : Finset α} {i j i' j' : ℕ}
    (h : IsCoOccurrence S Q i' j') (h1 : 1 ≤ i) (hi : i ≤ i') (hj : j' ≤ j)
    (h2 : j ≤ S.length) : IsCoOccurrence S Q i j := by
  rcases h with ⟨_, hij', _, hcov⟩
  refine ⟨h1, by omega, h2, fun c hc => ?_⟩
  obtain ⟨t, ht1, ht2, hct⟩ := hcov c hc
  exact ⟨t, by omega, by omega, hct⟩

/-- When `2 ≤ Q.card`, every co-occurrence has `i < j`. -/
theorem IsCoOccurrence.lt_of_two_le_card {S : List α} {Q : Finset α} {i j : ℕ}
    (hQ : 2 ≤ Q.card) (h : IsCoOccurrence S Q i j) : i < j := by
  rcases h with ⟨_, hij, _, hcov⟩
  by_contra hge
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < Q.card)
  obtain ⟨ta, hta1, hta2, hca⟩ := hcov a ha
  obtain ⟨tb, htb1, htb2, hcb⟩ := hcov b hb
  have htab : ta = tb := by omega
  rw [htab, hcb] at hca
  exact hab (Option.some.inj hca).symm

/-- When `2 ≤ Q.card`, every co-occurrence has length at least `2`. -/
theorem IsCoOccurrence.two_le_intervalLen {S : List α} {Q : Finset α} {i j : ℕ}
    (hQ : 2 ≤ Q.card) (h : IsCoOccurrence S Q i j) : 2 ≤ intervalLen i j := by
  have hlt := h.lt_of_two_le_card hQ
  rw [intervalLen_of_le (by omega)]
  omega

/-- Every co-occurrence has length at most `S.length`. -/
theorem IsCoOccurrence.intervalLen_le {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) : intervalLen i j ≤ S.length := by
  rcases h with ⟨h1, hij, hlen, _⟩
  rw [intervalLen_of_le hij]
  omega

/-- The interval `[i, j]` is a left-minimal co-occurrence of `Q` in `S` if it is a co-occurrence
and `[i + 1, j]` is not a co-occurrence. -/
def IsLeftMinimal (S : List α) (Q : Finset α) (i j : ℕ) : Prop :=
  IsCoOccurrence S Q i j ∧ ¬ IsCoOccurrence S Q (i + 1) j

/-- Semantic characterization of `IsLeftMinimal`. -/
theorem isLeftMinimal_iff {S : List α} {Q : Finset α} {i j : ℕ} :
    IsLeftMinimal S Q i j ↔ IsCoOccurrence S Q i j ∧ ¬ IsCoOccurrence S Q (i + 1) j :=
  Iff.rfl

theorem IsLeftMinimal.isCoOccurrence {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsLeftMinimal S Q i j) : IsCoOccurrence S Q i j := h.1

theorem IsLeftMinimal.not_succ_left {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsLeftMinimal S Q i j) : ¬ IsCoOccurrence S Q (i + 1) j := h.2

/-- The interval `[i, j]` is a minimal co-occurrence of `Q` in `S` if it is a co-occurrence and
neither `[i + 1, j]` nor `[i, j - 1]` is a co-occurrence. -/
def IsMinimal (S : List α) (Q : Finset α) (i j : ℕ) : Prop :=
  IsCoOccurrence S Q i j ∧ ¬ IsCoOccurrence S Q (i + 1) j ∧ ¬ IsCoOccurrence S Q i (j - 1)

/-- Semantic characterization of `IsMinimal`. -/
theorem isMinimal_iff {S : List α} {Q : Finset α} {i j : ℕ} :
    IsMinimal S Q i j ↔
      IsCoOccurrence S Q i j ∧ ¬ IsCoOccurrence S Q (i + 1) j ∧ ¬ IsCoOccurrence S Q i (j - 1) :=
  Iff.rfl

theorem IsMinimal.isCoOccurrence {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsMinimal S Q i j) : IsCoOccurrence S Q i j := h.1

theorem IsMinimal.not_succ_left {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsMinimal S Q i j) : ¬ IsCoOccurrence S Q (i + 1) j := h.2.1

theorem IsMinimal.not_pred_right {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsMinimal S Q i j) : ¬ IsCoOccurrence S Q i (j - 1) := h.2.2

/-- Every minimal co-occurrence is left-minimal. -/
theorem IsMinimal.isLeftMinimal {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsMinimal S Q i j) : IsLeftMinimal S Q i j :=
  ⟨h.1, h.2.1⟩

/-- If `[i, j]` is left-minimal and `Q` is nonempty, then `S[i]` belongs to `Q` and does not
reappear in `[i + 1, j]`. -/
theorem IsLeftMinimal.left_char_mem_and_unique {S : List α} {Q : Finset α} {i j : ℕ}
    (hQ : Q.Nonempty) (h : IsLeftMinimal S Q i j) :
    ∃ c ∈ Q, charAt S i = some c ∧ ∀ t, i + 1 ≤ t → t ≤ j → charAt S t ≠ some c := by
  rcases h with ⟨⟨h1, hij, hlen, hcov⟩, hnot⟩
  by_cases heq : i = j
  · subst heq
    obtain ⟨c, hc⟩ := hQ
    obtain ⟨t, ht1, ht2, hct⟩ := hcov c hc
    have hti : t = i := by omega
    subst hti
    exact ⟨c, hc, hct, fun t' ht'1 ht'2 => by omega⟩
  · by_contra hall
    push Not at hall
    apply hnot
    refine ⟨by omega, by omega, hlen, fun c hc => ?_⟩
    obtain ⟨t, ht1, ht2, hct⟩ := hcov c hc
    by_cases hti : t = i
    · subst hti
      obtain ⟨t', ht'1, ht'2, hct'⟩ := hall c hc hct
      exact ⟨t', ht'1, ht'2, hct'⟩
    · exact ⟨t, by omega, ht2, hct⟩

/-- If `[i, j]` is minimal and `Q` is nonempty, then `S[j]` belongs to `Q` and does not appear
in `[i, j - 1]`. -/
theorem IsMinimal.right_char_mem_and_unique {S : List α} {Q : Finset α} {i j : ℕ}
    (hQ : Q.Nonempty) (h : IsMinimal S Q i j) :
    ∃ c ∈ Q, charAt S j = some c ∧ ∀ t, i ≤ t → t + 1 ≤ j → charAt S t ≠ some c := by
  rcases h with ⟨⟨h1, hij, hlen, hcov⟩, _, hnot⟩
  by_cases heq : i = j
  · subst heq
    obtain ⟨c, hc⟩ := hQ
    obtain ⟨t, ht1, ht2, hct⟩ := hcov c hc
    have hti : t = i := by omega
    subst hti
    exact ⟨c, hc, hct, fun t' ht'1 ht'2 => by omega⟩
  · by_contra hall
    push Not at hall
    apply hnot
    refine ⟨h1, by omega, by omega, fun c hc => ?_⟩
    obtain ⟨t, ht1, ht2, hct⟩ := hcov c hc
    by_cases htj : t = j
    · subst htj
      obtain ⟨t', ht'1, ht'2, hct'⟩ := hall c hc hct
      exact ⟨t', ht'1, by omega, hct'⟩
    · exact ⟨t, ht1, by omega, hct⟩

/-- At most one left-minimal co-occurrence can end at a given index `j`. -/
theorem IsLeftMinimal.left_unique {S : List α} {Q : Finset α} {i₁ i₂ j : ℕ}
    (h₁ : IsLeftMinimal S Q i₁ j) (h₂ : IsLeftMinimal S Q i₂ j) : i₁ = i₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h₁.2 (h₂.1.mono (by omega) (by omega) le_rfl h₁.1.2.2.1)
  · exact h₂.2 (h₁.1.mono (by omega) (by omega) le_rfl h₂.1.2.2.1)

/-- Every co-occurrence `[i, j]` contains a left-minimal co-occurrence `[i', j]` ending at the
same right endpoint `j` with `i ≤ i'`. -/
theorem exists_isLeftMinimal_of_isCoOccurrence {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) : ∃ i', i ≤ i' ∧ IsLeftMinimal S Q i' j := by
  classical
  let s := (Finset.Icc i j).filter (fun i' => IsCoOccurrence S Q i' j)
  have hne : s.Nonempty := ⟨i, by simp [s, h, h.2.1]⟩
  refine ⟨s.max' hne, ?_, ?_, ?_⟩
  · have hmem := Finset.max'_mem s hne
    simp only [s, mem_filter, mem_Icc] at hmem
    exact hmem.1.1
  · have hmem := Finset.max'_mem s hne
    simp only [s, mem_filter, mem_Icc] at hmem
    exact hmem.2
  · intro hsucc
    have hmem_succ : s.max' hne + 1 ∈ s := by
      have hm := Finset.max'_mem s hne
      simp only [s, mem_filter, mem_Icc] at hm ⊢
      exact ⟨⟨by omega, hsucc.2.1⟩, hsucc⟩
    have hle := Finset.le_max' s (s.max' hne + 1) hmem_succ
    omega

/-- Every co-occurrence `[i, j]` contains a minimal co-occurrence `[i', j']` with
`i ≤ i' ≤ j' ≤ j`. -/
theorem exists_isMinimal_of_isCoOccurrence {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsCoOccurrence S Q i j) : ∃ i' j', i ≤ i' ∧ j' ≤ j ∧ IsMinimal S Q i' j' := by
  classical
  let sR := (Finset.Icc i j).filter (fun j' => IsCoOccurrence S Q i j')
  have hneR : sR.Nonempty := ⟨j, by simp [sR, h, h.2.1]⟩
  let j' := sR.min' hneR
  have hj'mem : j' ∈ sR := Finset.min'_mem sR hneR
  simp only [sR, mem_filter, mem_Icc] at hj'mem
  obtain ⟨i', hi', hlm⟩ := exists_isLeftMinimal_of_isCoOccurrence hj'mem.2
  refine ⟨i', j', hi', hj'mem.1.2, hlm.1, hlm.2, ?_⟩
  intro hsub
  have hj'len : j' ≤ S.length := hj'mem.2.2.2.1
  have hsub' : IsCoOccurrence S Q i (j' - 1) :=
    hsub.mono h.1 hi' le_rfl (by omega)
  have hmem' : j' - 1 ∈ sR := by
    simp only [sR, mem_filter, mem_Icc]
    exact ⟨⟨hsub'.2.1, by omega⟩, hsub'⟩
  have hle := Finset.min'_le sR (j' - 1) hmem'
  have hj'pos : 0 < j' := by have := hj'mem.2.1; have := hj'mem.2.2.1; omega
  omega

/-! ## Query Functions `co`, `lmco`, Difference Encoding `delta`, `Z`, and `d` -/

/-- The finset of 1-indexed co-occurrences of `Q` in `S` of length `w`. -/
noncomputable def coIntervals (S : List α) (Q : Finset α) (w : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 S.length ×ˢ Finset.Icc 1 S.length).filter
    fun p => intervalLen p.1 p.2 = w ∧ IsCoOccurrence S Q p.1 p.2

/-- `co_{S,Q}(w)`: the number of length-`w` substrings of `S` that are co-occurrences of `Q`. -/
noncomputable def co (S : List α) (Q : Finset α) (w : ℕ) : ℕ :=
  (coIntervals S Q w).card

/-- `co S Q w` is the cardinality of `coIntervals S Q w`. -/
theorem co_eq_card_coIntervals (S : List α) (Q : Finset α) (w : ℕ) :
    co S Q w = (coIntervals S Q w).card := by
  unfold co; rfl

/-- The finset of 1-indexed left-minimal co-occurrences of `Q` in `S` of length `w`. -/
noncomputable def lmcoIntervals (S : List α) (Q : Finset α) (w : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 S.length ×ˢ Finset.Icc 1 S.length).filter
    fun p => intervalLen p.1 p.2 = w ∧ IsLeftMinimal S Q p.1 p.2

/-- `lmco_{S,Q}(w)`: the number of length-`w` left-minimal co-occurrences of `Q` in `S`. -/
noncomputable def lmco (S : List α) (Q : Finset α) (w : ℕ) : ℕ :=
  (lmcoIntervals S Q w).card

/-- `lmco S Q w` is the cardinality of `lmcoIntervals S Q w`. -/
theorem lmco_eq_card_lmcoIntervals (S : List α) (Q : Finset α) (w : ℕ) :
    lmco S Q w = (lmcoIntervals S Q w).card := by
  unfold lmco; rfl

/-- Membership characterization for `coIntervals`. -/
theorem mem_coIntervals {S : List α} {Q : Finset α} {w : ℕ} {p : ℕ × ℕ} :
    p ∈ coIntervals S Q w ↔ intervalLen p.1 p.2 = w ∧ IsCoOccurrence S Q p.1 p.2 := by
  classical
  simp only [coIntervals, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨_, h1, hij, hlen, _⟩
  exact ⟨⟨h1, by omega⟩, ⟨by omega, hlen⟩⟩

/-- Membership characterization for `lmcoIntervals`. -/
theorem mem_lmcoIntervals {S : List α} {Q : Finset α} {w : ℕ} {p : ℕ × ℕ} :
    p ∈ lmcoIntervals S Q w ↔ intervalLen p.1 p.2 = w ∧ IsLeftMinimal S Q p.1 p.2 := by
  classical
  simp only [lmcoIntervals, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨_, ⟨h1, hij, hlen, _⟩, _⟩
  exact ⟨⟨h1, by omega⟩, ⟨by omega, hlen⟩⟩

@[simp]
theorem co_zero (S : List α) (Q : Finset α) : co S Q 0 = 0 := by
  rw [co, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_coIntervals] at hp
  have hpos := intervalLen_pos_of_le hp.2.2.1
  omega

@[simp]
theorem lmco_zero (S : List α) (Q : Finset α) : lmco S Q 0 = 0 := by
  rw [lmco, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_lmcoIntervals] at hp
  have hpos := intervalLen_pos_of_le hp.2.1.2.1
  omega

/-- When `2 ≤ Q.card`, no co-occurrence has length `1`. -/
theorem co_one_of_two_le_card (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) :
    co S Q 1 = 0 := by
  rw [co, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_coIntervals] at hp
  have h2 := hp.2.two_le_intervalLen hQ
  omega

/-- When `2 ≤ Q.card`, no left-minimal co-occurrence has length `1` (`main.tex:122`). -/
theorem lmco_one_of_two_le_card (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) :
    lmco S Q 1 = 0 := by
  rw [lmco, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_lmcoIntervals] at hp
  have h2 := hp.2.1.two_le_intervalLen hQ
  omega

/-- No co-occurrence has length exceeding `S.length`. -/
theorem co_eq_zero_of_gt (S : List α) (Q : Finset α) {w : ℕ} (hw : S.length < w) :
    co S Q w = 0 := by
  rw [co, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_coIntervals] at hp
  have hle := hp.2.intervalLen_le
  omega

/-- No left-minimal co-occurrence has length exceeding `S.length`. -/
theorem lmco_eq_zero_of_gt (S : List α) (Q : Finset α) {w : ℕ} (hw : S.length < w) :
    lmco S Q w = 0 := by
  rw [lmco, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [mem_lmcoIntervals] at hp
  have hle := hp.2.1.intervalLen_le
  omega

/-- Difference encoding `δ_{S,Q}(i) = lmco_{S,Q}(i) - lmco_{S,Q}(i - 1)` in `ℤ` for `i ≥ 2`
(and `0` for `i < 2`, `main.tex:122`). -/
noncomputable def delta (S : List α) (Q : Finset α) (i : ℕ) : ℤ :=
  if 2 ≤ i then (lmco S Q i : ℤ) - (lmco S Q (i - 1) : ℤ) else 0

/-- Evaluation of `delta` for `i ≥ 2`. -/
theorem delta_of_two_le (S : List α) (Q : Finset α) {i : ℕ} (hi : 2 ≤ i) :
    delta S Q i = (lmco S Q i : ℤ) - (lmco S Q (i - 1) : ℤ) := by
  simp [delta, hi]

/-- Evaluation of `delta` for `i < 2`. -/
theorem delta_of_lt_two (S : List α) (Q : Finset α) {i : ℕ} (hi : i < 2) :
    delta S Q i = 0 := by
  have h : ¬ 2 ≤ i := by omega
  simp [delta, h]

/-- Telescoping sum: `lmco(w) = ∑_{i=2}^w δ(i)` for all `w` when `2 ≤ Q.card`
(`main.tex:147,212`). -/
theorem lmco_eq_sum_delta (S : List α) {Q : Finset α} (hQ : 2 ≤ Q.card) (w : ℕ) :
    (lmco S Q w : ℤ) = ∑ i ∈ Finset.Icc 2 w, delta S Q i := by
  induction w with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero =>
      simp [lmco_one_of_two_le_card S hQ]
    | succ m =>
      have hIcc : Finset.Icc 2 (m + 2) = insert (m + 2) (Finset.Icc 2 (m + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih, delta_of_two_le S Q (by omega)]
      simp

/-- Support `Z_{S,Q} = {i ∈ [2, n] | δ_{S,Q}(i) ≠ 0}` (`main.tex:122`). -/
noncomputable def nonzeroSet (S : List α) (Q : Finset α) : Finset ℕ := by
  classical
  exact (Finset.Icc 2 S.length).filter (fun i => delta S Q i ≠ 0)

/-- Membership characterization for `nonzeroSet`. -/
theorem mem_nonzeroSet {S : List α} {Q : Finset α} {i : ℕ} :
    i ∈ nonzeroSet S Q ↔ 2 ≤ i ∧ i ≤ S.length ∧ delta S Q i ≠ 0 := by
  classical
  simp [nonzeroSet, and_assoc]

/-- Parameter `d_{S,Q} = |Z_{S,Q}|` (`main.tex:122`). -/
noncomputable def paramD (S : List α) (Q : Finset α) : ℕ :=
  (nonzeroSet S Q).card

/-- `paramD S Q` is the cardinality of `nonzeroSet S Q`. -/
theorem paramD_eq_card (S : List α) (Q : Finset α) :
    paramD S Q = (nonzeroSet S Q).card := by
  unfold paramD; rfl

/-- Sorted enumeration `z₁ < z₂ < ⋯ < z_d` of `Z_{S,Q}` (0-indexed in Lean). -/
noncomputable def nonzeroList (S : List α) (Q : Finset α) : List ℕ :=
  (nonzeroSet S Q).sort (· ≤ ·)

/-- Membership characterization for `nonzeroList`. -/
theorem mem_nonzeroList {S : List α} {Q : Finset α} {x : ℕ} :
    x ∈ nonzeroList S Q ↔ x ∈ nonzeroSet S Q := by
  rw [nonzeroList, Finset.mem_sort]

/-- Length of `nonzeroList` equals `paramD`. -/
theorem nonzeroList_length (S : List α) (Q : Finset α) :
    (nonzeroList S Q).length = paramD S Q := by
  rw [nonzeroList, paramD, Finset.length_sort]

/-- `nonzeroList` has no duplicate elements. -/
theorem nonzeroList_nodup (S : List α) (Q : Finset α) :
    (nonzeroList S Q).Nodup :=
  (nonzeroSet S Q).sort_nodup (· ≤ ·)

/-- `nonzeroList` is strictly increasing. -/
theorem nonzeroList_pairwise_lt (S : List α) (Q : Finset α) :
    (nonzeroList S Q).Pairwise (· < ·) := by
  have hle := (nonzeroSet S Q).pairwise_sort (· ≤ ·)
  have hnd := nonzeroList_nodup S Q
  exact (hle.and hnd).imp (by intro a b ⟨hab, hne⟩; omega)

/-- `pred(w)`: the number of elements of `Z_{S,Q}` that are at most `w` (equivalently the
1-based index of the predecessor of `w` in `Z_{S,Q}`, or `0` if `w` has no predecessor,
`main.tex:223`). -/
noncomputable def predIdx (S : List α) (Q : Finset α) (w : ℕ) : ℕ :=
  ((nonzeroSet S Q).filter (· ≤ w)).card

/-- `predIdx S Q w` is the cardinality of `(nonzeroSet S Q).filter (· ≤ w)`. -/
theorem predIdx_eq_card (S : List α) (Q : Finset α) (w : ℕ) :
    predIdx S Q w = ((nonzeroSet S Q).filter (· ≤ w)).card := by
  unfold predIdx; rfl

/-- `predIdx S Q w ≤ paramD S Q`. -/
theorem predIdx_le_paramD (S : List α) (Q : Finset α) (w : ℕ) :
    predIdx S Q w ≤ paramD S Q :=
  Finset.card_filter_le _ _

/-- The predecessor of `w` in `Z_{S,Q}`, defined directly via
`Cslib.DataStructure.OrderedSet.predecessor (nonzeroSet S Q) (w + 1)`. -/
noncomputable def predVal (S : List α) (Q : Finset α) (w : ℕ) : Option ℕ :=
  Cslib.DataStructure.OrderedSet.predecessor (nonzeroSet S Q) (w + 1)

/-- `predVal S Q w = some z` iff `z` is the maximum element of `Z_{S,Q}` with `z ≤ w`. -/
theorem predVal_eq_some_iff {S : List α} {Q : Finset α} {w z : ℕ} :
    predVal S Q w = some z ↔
      z ∈ nonzeroSet S Q ∧ z ≤ w ∧ ∀ y ∈ nonzeroSet S Q, y ≤ w → y ≤ z := by
  rw [predVal, Cslib.DataStructure.OrderedSet.predecessor_eq_some_iff]
  constructor
  · rintro ⟨hz, hlt, hmax⟩
    exact ⟨hz, by omega, fun y hy hyw => hmax y hy (by omega)⟩
  · rintro ⟨hz, hle, hmax⟩
    exact ⟨hz, by omega, fun y hy hylt => hmax y hy (by omega)⟩

/-- `predVal S Q w = none` iff every element of `Z_{S,Q}` is strictly greater than `w`. -/
theorem predVal_eq_none_iff {S : List α} {Q : Finset α} {w : ℕ} :
    predVal S Q w = none ↔ ∀ y ∈ nonzeroSet S Q, w < y := by
  rw [predVal, Cslib.DataStructure.OrderedSet.predecessor_eq_none_iff]
  constructor
  · intro h y hy; have := h y hy; omega
  · intro h y hy; have := h y hy; omega

/-! ## Minimal Co-Occurrences Enumeration and `runningLm` -/

/-- The finset of all minimal co-occurrences of `Q` in `S`. -/
noncomputable def minimalSet (S : List α) (Q : Finset α) : Finset (ℕ × ℕ) := by
  classical
  exact (Finset.Icc 1 S.length ×ˢ Finset.Icc 1 S.length).filter
    (fun p => IsMinimal S Q p.1 p.2)

/-- Membership characterization for `minimalSet`. -/
theorem mem_minimalSet {S : List α} {Q : Finset α} {p : ℕ × ℕ} :
    p ∈ minimalSet S Q ↔ IsMinimal S Q p.1 p.2 := by
  classical
  simp only [minimalSet, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  rintro ⟨⟨h1, hij, hlen, _⟩, _, _⟩
  exact ⟨⟨h1, by omega⟩, ⟨by omega, hlen⟩⟩

/-- Order on intervals by right endpoint, breaking ties by left endpoint. -/
private def rightEndLE (p q : ℕ × ℕ) : Prop :=
  p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)

private instance instDecidableRelRightEndLE : DecidableRel rightEndLE := fun p q =>
  inferInstanceAs (Decidable (p.2 < q.2 ∨ (p.2 = q.2 ∧ p.1 ≤ q.1)))

private instance instTotalRightEndLE : Std.Total rightEndLE where
  total p q := by
    simp only [rightEndLE]
    omega

private instance instTransRightEndLE : IsTrans (ℕ × ℕ) rightEndLE where
  trans p q r hpq hqr := by
    simp only [rightEndLE] at hpq hqr ⊢
    omega

private instance instAntisymmRightEndLE : Std.Antisymm rightEndLE where
  antisymm p q hpq hqp := by
    simp only [rightEndLE] at hpq hqp
    exact Prod.ext (by omega) (by omega)

/-- The sorted list `[(\ell_1, r_1), \ldots, (\ell_\mu, r_\mu)]` of minimal co-occurrences of `Q`
in `S` ordered by strictly increasing right endpoints (`main.tex:162`). -/
noncomputable def minimalList (S : List α) (Q : Finset α) : List (ℕ × ℕ) :=
  (minimalSet S Q).sort rightEndLE

/-- The number `μ` of minimal co-occurrences of `Q` in `S`. -/
noncomputable def numMinimal (S : List α) (Q : Finset α) : ℕ :=
  (minimalList S Q).length

/-- Left endpoint `\ell_{i+1}` of the `(i + 1)`-th minimal co-occurrence (0-indexed; `0` if out of
range). -/
noncomputable def minLeft (S : List α) (Q : Finset α) (i : ℕ) : ℕ :=
  ((minimalList S Q)[i]?.map Prod.fst).getD 0

/-- Right endpoint `r_{i+1}` of the `(i + 1)`-th minimal co-occurrence (0-indexed), with the
paper's sentinel `r_{μ+1} = n + 1` for `i ≥ μ` (`main.tex:162`). -/
noncomputable def minRight (S : List α) (Q : Finset α) (i : ℕ) : ℕ :=
  ((minimalList S Q)[i]?.map Prod.snd).getD (S.length + 1)

/-- The first minimal right endpoint `r₁` (or `n + 1` if there are no co-occurrences). -/
noncomputable def firstRightEndpoint (S : List α) (Q : Finset α) : ℕ :=
  minRight S Q 0

/-- `firstRightEndpoint S Q = minRight S Q 0`. -/
theorem firstRightEndpoint_eq (S : List α) (Q : Finset α) :
    firstRightEndpoint S Q = minRight S Q 0 := by
  unfold firstRightEndpoint; rfl

/-- Basic membership of `minimalList`. -/
theorem mem_minimalList {S : List α} {Q : Finset α} {p : ℕ × ℕ} :
    p ∈ minimalList S Q ↔ IsMinimal S Q p.1 p.2 := by
  rw [minimalList, Finset.mem_sort, mem_minimalSet]

/-- `minimalList` has no duplicate entries. -/
theorem minimalList_nodup (S : List α) (Q : Finset α) :
    (minimalList S Q).Nodup :=
  (minimalSet S Q).sort_nodup rightEndLE

/-- `minimalList` is pairwise ordered by right endpoint. -/
theorem minimalList_pairwise_snd_le (S : List α) (Q : Finset α) :
    (minimalList S Q).Pairwise (fun p q => p.2 ≤ q.2) := by
  have hp := Finset.pairwise_sort (minimalSet S Q) rightEndLE
  exact hp.imp (by rintro p q (h | ⟨h, _⟩) <;> omega)

/-- `(minimalList S Q).length = numMinimal S Q`. -/
theorem minimalList_length (S : List α) (Q : Finset α) :
    (minimalList S Q).length = numMinimal S Q := by
  unfold numMinimal; rfl

/-- `numMinimal S Q = (minimalSet S Q).card`. -/
theorem numMinimal_eq_card (S : List α) (Q : Finset α) :
    numMinimal S Q = (minimalSet S Q).card :=
  Finset.length_sort rightEndLE

/-- The `i`-th entry of `minimalList S Q` is `(minLeft S Q i, minRight S Q i)` for `i < μ`. -/
theorem minimalList_getElem_eq (S : List α) (Q : Finset α) {i : ℕ}
    (hi : i < numMinimal S Q) :
    (minimalList S Q)[i]'(by rw [minimalList_length]; exact hi) =
      (minLeft S Q i, minRight S Q i) := by
  have hi' : i < (minimalList S Q).length := by rw [minimalList_length]; exact hi
  simp only [minLeft, minRight, List.getElem?_eq_getElem hi', Option.map_some, Option.getD_some,
    Prod.mk.eta]

/-- For `i < μ`, `[minLeft S Q i, minRight S Q i]` is a minimal co-occurrence. -/
theorem isMinimal_minLeft_minRight (S : List α) (Q : Finset α) {i : ℕ}
    (hi : i < numMinimal S Q) : IsMinimal S Q (minLeft S Q i) (minRight S Q i) := by
  have hmem : (minLeft S Q i, minRight S Q i) ∈ minimalList S Q := by
    rw [← minimalList_getElem_eq S Q hi]
    exact List.getElem_mem _
  exact mem_minimalList.mp hmem

/-- Sentinel value `minRight S Q i = S.length + 1` for `i ≥ μ`. -/
theorem minRight_of_ge (S : List α) (Q : Finset α) {i : ℕ}
    (hi : numMinimal S Q ≤ i) : minRight S Q i = S.length + 1 := by
  have hi' : (minimalList S Q).length ≤ i := by rw [minimalList_length]; exact hi
  simp only [minRight, List.getElem?_eq_none hi', Option.map_none, Option.getD_none]

/-- `lm(j)` (`main.tex:429`): the length of the unique left-minimal co-occurrence ending at
index `j`, or `0` if no co-occurrence ends at `j`. -/
noncomputable def runningLm (S : List α) (Q : Finset α) (j : ℕ) : ℕ := by
  classical
  exact if h : ∃ i, IsLeftMinimal S Q i j then intervalLen (Classical.choose h) j else 0

/-- If `[i, j]` is a left-minimal co-occurrence, then `runningLm S Q j = intervalLen i j`. -/
theorem runningLm_eq_of_isLeftMinimal {S : List α} {Q : Finset α} {i j : ℕ}
    (h : IsLeftMinimal S Q i j) : runningLm S Q j = intervalLen i j := by
  classical
  have hex : ∃ i', IsLeftMinimal S Q i' j := ⟨i, h⟩
  simp only [runningLm, hex, ↓reduceDIte]
  have heq := (Classical.choose_spec hex).left_unique h
  rw [heq]

/-- If no left-minimal co-occurrence ends at `j`, then `runningLm S Q j = 0`. -/
theorem runningLm_eq_zero_of_not_exists {S : List α} {Q : Finset α} {j : ℕ}
    (h : ¬ ∃ i, IsLeftMinimal S Q i j) : runningLm S Q j = 0 := by
  classical
  simp [runningLm, h]

end Basic

/-! ## Section 1 Running Example (`main.tex:83-105`) -/

/-- The four-character alphabet `{A, B, C, -}` of the Section 1 example (`main.tex:83`). -/
inductive ExampleAlpha
  | A | B | C | dash
  deriving DecidableEq

/-- The length-13 string `----BC-ACCB--` (`main.tex:84-99`). -/
def exampleString : List ExampleAlpha :=
  [.dash, .dash, .dash, .dash, .B, .C, .dash, .A, .C, .C, .B, .dash, .dash]

/-- The query set `Q = {A, B, C}` of the Section 1 example (`main.tex:83`). -/
def exampleQuery : Finset ExampleAlpha := {.A, .B, .C}

/-- Computable Boolean check for `IsCoOccurrence` when `[DecidableEq α]`. -/
def isCoOccurrenceBool {α : Type*} [DecidableEq α] (S : List α) (Q : Finset α) (i j : ℕ) : Bool :=
  decide (1 ≤ i ∧ i ≤ j ∧ j ≤ S.length ∧ ∀ c ∈ Q, ∃ t ∈ Finset.Icc i j, charAt S t = some c)

/-- `isCoOccurrenceBool` decides `IsCoOccurrence`. -/
theorem isCoOccurrenceBool_eq_true_iff {α : Type*} [DecidableEq α] (S : List α) (Q : Finset α)
    (i j : ℕ) : isCoOccurrenceBool S Q i j = true ↔ IsCoOccurrence S Q i j := by
  simp only [isCoOccurrenceBool, decide_eq_true_eq, IsCoOccurrence, mem_Icc, and_assoc]

/-- Computable formula for `co` when `[DecidableEq α]`. -/
theorem co_eq_card_bool {α : Type*} [DecidableEq α] (S : List α) (Q : Finset α) (w : ℕ) :
    co S Q w =
      ((Finset.Icc 1 S.length ×ˢ Finset.Icc 1 S.length).filter
        fun p => intervalLen p.1 p.2 = w ∧ isCoOccurrenceBool S Q p.1 p.2 = true).card := by
  rw [co]
  congr 1
  ext p
  simp only [mem_coIntervals, mem_filter, mem_product, mem_Icc, isCoOccurrenceBool_eq_true_iff]
  constructor
  · rintro ⟨hw, hco⟩
    rcases hco with ⟨h1, hij, hlen, hcov⟩
    exact ⟨⟨⟨h1, by omega⟩, ⟨by omega, hlen⟩⟩, hw, h1, hij, hlen, hcov⟩
  · rintro ⟨_, hw, hco⟩
    exact ⟨hw, hco⟩

/-- Computable formula for `lmco` when `[DecidableEq α]`. -/
theorem lmco_eq_card_bool {α : Type*} [DecidableEq α] (S : List α) (Q : Finset α) (w : ℕ) :
    lmco S Q w =
      ((Finset.Icc 1 S.length ×ˢ Finset.Icc 1 S.length).filter
        fun p => intervalLen p.1 p.2 = w ∧
          isCoOccurrenceBool S Q p.1 p.2 = true ∧
          isCoOccurrenceBool S Q (p.1 + 1) p.2 = false).card := by
  rw [lmco]
  congr 1
  ext p
  simp only [mem_lmcoIntervals, mem_filter, mem_product, mem_Icc, IsLeftMinimal,
    Bool.eq_false_iff, ne_eq, isCoOccurrenceBool_eq_true_iff]
  constructor
  · rintro ⟨hw, hco, hnot⟩
    rcases hco with ⟨h1, hij, hlen, hcov⟩
    exact ⟨⟨⟨h1, by omega⟩, ⟨by omega, hlen⟩⟩, hw, ⟨h1, hij, hlen, hcov⟩, hnot⟩
  · rintro ⟨_, hw, hco, hnot⟩
    exact ⟨hw, hco, hnot⟩

/-- Verification of the Section 1 example (`main.tex:102-105`):
`co(3) = 0`, `co(4) = 2`, and `co(8) = 6`. -/
theorem example_co_values :
    co exampleString exampleQuery 3 = 0 ∧
    co exampleString exampleQuery 4 = 2 ∧
    co exampleString exampleQuery 8 = 6 := by
  rw [co_eq_card_bool, co_eq_card_bool, co_eq_card_bool]
  decide

end Papers.arxiv_2206_10383
