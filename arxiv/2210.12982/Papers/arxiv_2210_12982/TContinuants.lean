module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Nat.Fib.Basic
public import Papers.arxiv_2210_12982.TSingularities

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating-Parity Index Sets, T-Continuants, and Product Formulas

Formalizes Appendix B (`\label{tcontinuants}`, lines 2408–2584) of Markus Perling,
*Unfocused notes on the Markoff equation and T-Singularities* (`arXiv:2210.12982v1`,
`markov_notes.tex`), under standard Lean axioms.

## Main declarations

- `jSets`, `iSets`, `jSets_card`, `iSets_card`, `IsEvenOdd`, `mem_jSets_succ_iff`,
  `mem_iSets_iff`, `jSets_inter_succ`
- `tSemiContinuant`, `tContinuant`, `tContinuant_eq_sum_iSets`, `tSemiContinuant_add_two`,
  `tSemiContinuant_two`, `tSemiContinuant_three`, `tSemiContinuant_four`, `tContinuant_one`,
  `tContinuant_two`, `tContinuant_three`
- `tContinuant_eq_continuant_leToCF`, `tSemiContinuant_eq_continuant_leToCF_tail`,
  `tContinuant_reverse`, `tSemiContinuant_eq_of_isLengthEncoding`,
  `tContinuant_eq_of_isLengthEncoding`, `isLengthEncoding_reverse_of_isLengthEncoding`
- `tContinuant_add`, `tContinuant_update`, `tContinuant_update_last`, `tContinuant_update_zero`,
  `tContinuant_update_add_two`, `tSemiContinuant_add_signed_eq`,
  `tSemiContinuant_eq_sum_tContinuant`, `productformulas_iv_paper_counterexample`,
  `tContinuant_sub_tContinuant`

## Source correspondence

- Index families `J_m`, `I_m`, and Fibonacci cardinalities (Appendix B, lines 2412–2423):
  `jSets`, `iSets`, `jSets_card`, `iSets_card`, `jSets_inter_succ`.
- Lemma B.1: `IsEvenOdd`, `mem_jSets_succ_iff`,
  `mem_iSets_iff`.
- Definition B.2 and low-order evaluations (Appendix B, lines 2460–2484): `tSemiContinuant`,
  `tContinuant`, `tContinuant_eq_sum_iSets`, `tSemiContinuant_add_two`, `tSemiContinuant_two`,
  `tSemiContinuant_three`, `tSemiContinuant_four`, `tContinuant_one`, `tContinuant_two`,
  `tContinuant_three`.
- Lemma B.3: `tSemiContinuant_eq_of_isLengthEncoding` and
  `tContinuant_eq_of_isLengthEncoding`,
  `tContinuant_eq_continuant_leToCF` and `tSemiContinuant_eq_continuant_leToCF_tail`,
  `tContinuant_reverse`,
  `isLengthEncoding_reverse_of_isLengthEncoding`.
- Lemma B.4: `tContinuant_add`,
  `tContinuant_update`, `tContinuant_update_last`, `tContinuant_update_zero`,
  `tContinuant_update_add_two`,
  `tSemiContinuant_add_signed_eq`, `tSemiContinuant_eq_sum_tContinuant`,
  `productformulas_iv_paper_counterexample`,
  `tContinuant_sub_tContinuant`.

## Formalization Notes

- In `arXiv:2210.12982v1`, Appendix B, Lemma `\label{productformulas}` (`\ref{productformulasiv}`,
  lines 2551–2560), the summand sign is printed as `(-1)^j` rather than `(-1)^(j - 1)`. At
  `m = 2, i = 2, c = (1)`, `S_2(1) + (-1)^2 S_1 = 3` whereas `(-1)^1 T_1(1) = -3`, and
  `S_2(1) = 2` whereas `(-1)^1 T_1(1) - (-1)^2 = -4` (`productformulas_iv_paper_counterexample`).
  The repaired identities with `(-1)^(j - 1)` are proved in `tSemiContinuant_add_signed_eq` and
  `tSemiContinuant_eq_sum_tContinuant`.
-/

@[expose] public section

namespace Papers.arxiv_2210_12982

open GenContFract (continuant continuantMatrix)

/-! ### 1. Alternating-Parity Index Sets -/

/-- Family `J_m` of subsets of `{1, ..., m - 1}` defined recursively by `J_0 = J_1 = {∅}` and
`J_{m + 2} = J_m ∪ {X ∪ {m + 1} | X ∈ J_{m + 1}}`. -/
def jSets : ℕ → Finset (Finset ℕ)
  | 0 | 1 => {∅}
  | m + 2 => jSets m ∪ (jSets (m + 1)).image (insert (m + 1))

/-- Multiset `I_m = J_m + J_{m + 1}` containing `∅` with multiplicity `2`. -/
def iSets (m : ℕ) : Multiset (Finset ℕ) := (jSets m).val + (jSets (m + 1)).val

/-- Defining equation for `iSets`. -/
theorem iSets_def (m : ℕ) : iSets m = (jSets m).val + (jSets (m + 1)).val := rfl

/-- `jSets 0` consists solely of `∅`. -/
@[simp]
theorem jSets_zero : jSets 0 = {∅} := rfl

/-- `jSets 1` consists solely of `∅`. -/
@[simp]
theorem jSets_one : jSets 1 = {∅} := rfl

/-- Two-step recursive formula `J_{m + 2} = J_m ∪ {X ∪ {m + 1} | X ∈ J_{m + 1}}`. -/
theorem jSets_add_two (m : ℕ) :
    jSets (m + 2) = jSets m ∪ (jSets (m + 1)).image (insert (m + 1)) := rfl

/-- Every element `i` of any `X ∈ jSets m` satisfies `1 ≤ i < m`. -/
theorem bounds_of_mem_jSets : ∀ {m : ℕ} {X : Finset ℕ}, X ∈ jSets m → ∀ i ∈ X, 1 ≤ i ∧ i < m := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro X hX i hi; match m with
    | 0 => simp only [jSets_zero, Finset.mem_singleton] at hX; subst hX; simp at hi
    | 1 => simp only [jSets_one, Finset.mem_singleton] at hX; subst hX; simp at hi
    | k + 2 =>
      rw [jSets_add_two, Finset.mem_union] at hX; rcases hX with h | h
      · have := ih k (by omega) h i hi; omega
      · rcases Finset.mem_image.mp h with ⟨Y, hY, rfl⟩
        exact (Finset.mem_insert.mp hi).elim (by rintro rfl; omega)
          (fun hiY ↦ by have := ih (k + 1) (by omega) hY i hiY; omega)

/-- The empty set belongs to `jSets m` for every `m`. -/
theorem empty_mem_jSets : ∀ m : ℕ, ∅ ∈ jSets m
  | 0 | 1 => Finset.mem_singleton_self ∅
  | m + 2 => Finset.mem_union_left _ (empty_mem_jSets m)

private lemma jSets_disjoint_and_inj (m : ℕ) :
    Disjoint (jSets m) ((jSets (m + 1)).image (insert (m + 1))) ∧
      Set.InjOn (insert (m + 1)) (jSets (m + 1) : Set (Finset ℕ)) :=
  ⟨Finset.disjoint_left.mpr fun X hXm hXimg ↦ by
      rcases Finset.mem_image.mp hXimg with ⟨Y, _, rfl⟩
      have := (bounds_of_mem_jSets hXm (m + 1) (Finset.mem_insert_self _ _)).2; omega,
    fun Y₁ hY₁ Y₂ hY₂ heq ↦ by
      have h1 : m + 1 ∉ Y₁ := fun h ↦ Nat.lt_irrefl _ (bounds_of_mem_jSets hY₁ (m + 1) h).2
      have h2 : m + 1 ∉ Y₂ := fun h ↦ Nat.lt_irrefl _ (bounds_of_mem_jSets hY₂ (m + 1) h).2
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using
        congrArg (fun s ↦ Finset.erase s (m + 1)) heq⟩

/-- Cardinality of `jSets m` equals the `(m + 1)`-st Fibonacci number `Nat.fib (m + 1)`. -/
theorem jSets_card : ∀ m : ℕ, (jSets m).card = Nat.fib (m + 1) := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 | 1 => simp
    | k + 2 =>
      obtain ⟨hdisj, hinj⟩ := jSets_disjoint_and_inj k
      rw [jSets_add_two, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hinj,
        ih k (by omega), ih (k + 1) (by omega), show k + 2 + 1 = (k + 1) + 2 by ring,
        Nat.fib_add_two (n := k + 1)]

/-- Cardinality of `iSets m` equals the `(m + 3)`-rd Fibonacci number `Nat.fib (m + 3)`. -/
theorem iSets_card (m : ℕ) : (iSets m).card = Nat.fib (m + 3) := by
  simp [iSets, jSets_card, Nat.fib_add_two, add_comm]

/-- `IsEvenOdd s m` holds if `s ⊆ {1, ..., m}` and its elements in increasing order alternate in
parity modulo `2`. -/
def IsEvenOdd (s : Finset ℕ) (m : ℕ) : Prop :=
  (∀ i ∈ s, 1 ≤ i ∧ i ≤ m) ∧ (s.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2)

/-- Defining equation for `IsEvenOdd`. -/
theorem isEvenOdd_def (s : Finset ℕ) (m : ℕ) :
    IsEvenOdd s m =
      ((∀ i ∈ s, 1 ≤ i ∧ i ≤ m) ∧ (s.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2)) := rfl

/-- Unfolding characterization of `IsEvenOdd`. -/
theorem isEvenOdd_iff {s : Finset ℕ} {m : ℕ} :
    IsEvenOdd s m ↔
      (∀ i ∈ s, 1 ≤ i ∧ i ≤ m) ∧ (s.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2) := Iff.rfl

private lemma isChain_mod_two_head_last : ∀ {l : List ℕ} (hl : l ≠ []),
    l.IsChain (fun a b ↦ a % 2 ≠ b % 2) → (l.head hl + l.getLast hl + l.length) % 2 = 1
  | [], hl, _ => absurd rfl hl
  | [a], _, _ => by simp; omega
  | a :: b :: r, _, h => by
    rw [List.isChain_cons_cons] at h
    have h1 := isChain_mod_two_head_last (List.cons_ne_nil b r) h.2; have hne := h.1
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b r), List.length_cons] at h1 ⊢
    omega

private lemma sorted_min_max_mod_two {s : Finset ℕ} (hs : s.Nonempty)
    (hc : (s.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2)) :
    (s.min' hs + s.max' hs + s.card) % 2 = 1 := by
  have hne : s.sort (· ≤ ·) ≠ [] := fun h0 ↦ by
    have := congrArg List.length h0
    simp only [Finset.length_sort, List.length_nil] at this; have := hs.card_pos; omega
  have h := isChain_mod_two_head_last hne hc
  rw [List.head_eq_getElem, List.getLast_eq_getElem, ← Finset.min'_eq_sorted_zero (h := hs),
    ← Finset.max'_eq_sorted_last (h := hs), Finset.length_sort] at h; exact h

/-- A nonempty finite set `s` belongs to `jSets (m + 1)` if and only if `s` is an even-odd subset
of `{1, ..., m}` whose minimum satisfies `min(s) ≡ |s| + m + 1 (mod 2)`. -/
theorem mem_jSets_succ_iff : ∀ {m : ℕ} {s : Finset ℕ} (hs : s.Nonempty),
    s ∈ jSets (m + 1) ↔ IsEvenOdd s m ∧ s.min' hs % 2 = (s.card + m + 1) % 2 := by
  intro m; induction m using Nat.strongRecOn with
  | ind m ih =>
    intro s hs; match m with
    | 0 =>
      refine ⟨fun h0 ↦ absurd (by simpa using h0 : s = ∅) hs.ne_empty, ?_⟩
      rintro ⟨⟨hb, _⟩, _⟩; obtain ⟨x, hx⟩ := hs; have := hb x hx; omega
    | k + 1 =>
      by_cases hmem : k + 1 ∈ s
      · set t := s.erase (k + 1)
        have hst : insert (k + 1) t = s := Finset.insert_erase hmem
        have hkt : k + 1 ∉ t := Finset.notMem_erase _ _
        rcases t.eq_empty_or_nonempty with ht0 | ht
        · have hs_sing : s = {k + 1} := by rw [← hst, ht0]; ext; simp
          subst hs_sing; refine ⟨fun _ ↦ ⟨⟨fun i hi ↦ by rw [Finset.mem_singleton.mp hi]; omega,
              by simp [Finset.sort_singleton]⟩, by simp; omega⟩, fun _ ↦ ?_⟩
          rw [show ({k + 1} : Finset ℕ) = insert (k + 1) ∅ from rfl, jSets_add_two]
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (empty_mem_jSets (k + 1)))
        · have hmem_iff : s ∈ jSets (k + 2) ↔ t ∈ jSets (k + 1) := by
            rw [jSets_add_two, Finset.mem_union]; refine ⟨?_, fun ht_m ↦ Or.inr
              (Finset.mem_image.mpr ⟨t, ht_m, hst⟩)⟩
            rintro (hk | himg)
            · have := (bounds_of_mem_jSets hk (k + 1) hmem).2; omega
            · rcases Finset.mem_image.mp himg with ⟨Y, hY, hYs⟩
              have hYk : k + 1 ∉ Y := fun h ↦ Nat.lt_irrefl _ (bounds_of_mem_jSets hY (k + 1) h).2
              have heq : Y = t := by
                simpa [Finset.erase_insert hYk, t] using
                  congrArg (fun x ↦ Finset.erase x (k + 1)) hYs
              rwa [← heq]
          have hcard : s.card = t.card + 1 := by rw [← hst, Finset.card_insert_of_notMem hkt]
          have hts_ne : t.sort (· ≤ ·) ≠ [] := fun h0 ↦ by
            have := congrArg List.length h0
            simp only [Finset.length_sort, List.length_nil] at this; have := ht.card_pos; omega
          have hstep : ∀ (hlt : ∀ x ∈ t, x < k + 1), s.min' hs = t.min' ht ∧
              ((s.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2) ↔
                (t.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2) ∧
                  t.max' ht % 2 ≠ (k + 1) % 2) := fun hlt ↦ by
            have hsort : s.sort (· ≤ ·) = t.sort (· ≤ ·) ++ [k + 1] := by
              rw [← hst]
              have hs' : (t.sort (· ≤ ·) ++ [k + 1]).SortedLT := (List.pairwise_append.mpr
                ⟨t.sortedLT_sort.pairwise, List.pairwise_singleton _ _, fun x hx y hy ↦ by
                  simp only [List.mem_singleton] at hy; subst hy
                  exact hlt x ((t.mem_sort _).mp hx)⟩).sortedLT
              exact (insert (k + 1) t).sortedLT_sort.eq_of_mem_iff hs' (fun x ↦ by
                simp only [Finset.mem_sort, Finset.mem_insert, List.mem_append, List.mem_singleton]
                tauto)
            have hchain_app : (t.sort (· ≤ ·) ++ [k + 1]).IsChain (fun a b ↦ a % 2 ≠ b % 2) ↔
                (t.sort (· ≤ ·)).IsChain (fun a b ↦ a % 2 ≠ b % 2) ∧
                  t.max' ht % 2 ≠ (k + 1) % 2 := by
              have hsp : t.sort (· ≤ ·) ++ [k + 1] =
                  (t.sort (· ≤ ·)).dropLast ++ (t.sort (· ≤ ·)).getLast hts_ne :: [k + 1] := by
                conv_lhs => rw [← List.dropLast_append_getLast hts_ne]
                simp [List.append_assoc]
              rw [hsp, List.isChain_split, List.dropLast_append_getLast hts_ne, List.isChain_pair,
                List.getLast_eq_getElem, ← Finset.max'_eq_sorted_last (h := ht)]
            refine ⟨le_antisymm (Finset.min'_le s (t.min' ht) (by
                rw [← hst]; exact Finset.mem_insert.mpr (Or.inr (t.min'_mem ht))))
              (Finset.le_min' s hs (t.min' ht) fun x hx ↦ by
                rw [← hst, Finset.mem_insert] at hx; rcases hx with rfl | hxt
                · exact (hlt _ (t.min'_mem ht)).le
                · exact Finset.min'_le t x hxt), hsort ▸ hchain_app⟩
          rw [hmem_iff, ih k (by omega) ht]; constructor
          · rintro ⟨⟨htb, htc⟩, htm⟩
            obtain ⟨hmin, hch⟩ := hstep (fun x hx ↦ by have := htb x hx; omega)
            have hchain := sorted_min_max_mod_two ht htc
            refine ⟨⟨fun i hi ↦ ?_, hch.mpr ⟨htc, by omega⟩⟩, by rw [hmin, htm, hcard]; omega⟩
            rw [← hst, Finset.mem_insert] at hi
            exact hi.elim (by rintro rfl; omega) (fun hit ↦ by have := htb i hit; omega)
          · rintro ⟨⟨hsb, hsc⟩, hsm⟩
            have hlt : ∀ x ∈ t, x < k + 1 := fun x hx ↦ by
              have hxe := Finset.mem_erase.mp hx; have := hsb x hxe.2; omega
            obtain ⟨hmin, hch⟩ := hstep hlt
            refine ⟨⟨fun i hi ↦ ⟨(hsb i (Finset.mem_of_mem_erase hi)).1, ?_⟩, (hch.mp hsc).1⟩,
              by rw [← hmin, hsm, hcard]; omega⟩
            have := hlt i hi; omega
      · have hnot : s ∉ (jSets (k + 1)).image (insert (k + 1)) := fun himg ↦ by
          rcases Finset.mem_image.mp himg with ⟨Y, _, rfl⟩
          exact hmem (Finset.mem_insert_self _ _)
        rw [show (s ∈ jSets (k + 2)) ↔ s ∈ jSets k by
          rw [jSets_add_two, Finset.mem_union]; exact ⟨fun h ↦ h.resolve_right hnot, Or.inl⟩]
        cases k with
        | zero =>
          refine ⟨fun h0 ↦ absurd (by simpa using h0 : s = ∅) hs.ne_empty, ?_⟩
          rintro ⟨⟨hb, _⟩, _⟩; have := hb _ (s.min'_mem hs)
          have : s.min' hs ≠ 1 := fun h1 ↦ by
            have hm1 := s.min'_mem hs; rw [h1] at hm1; exact hmem hm1
          omega
        | succ n =>
          rw [ih n (by omega) hs]; refine ⟨?_, ?_⟩
          · rintro ⟨⟨hb, hc⟩, hm⟩
            exact ⟨⟨fun i hi ↦ ⟨(hb i hi).1, by have := (hb i hi).2; omega⟩, hc⟩, by rw [hm]; omega⟩
          · rintro ⟨⟨hb, hc⟩, hm⟩
            have hchain := sorted_min_max_mod_two hs hc
            have hmax_ne2 : s.max' hs ≠ n + 2 := fun h ↦ hmem (h ▸ s.max'_mem hs)
            have hmax_le : s.max' hs ≤ n := by have hle2 := (hb _ (s.max'_mem hs)).2; omega
            exact ⟨⟨fun i hi ↦ ⟨(hb i hi).1, (s.le_max' i hi).trans hmax_le⟩, hc⟩,
              by rw [hm]; omega⟩

/-- A finite set `s` belongs to `iSets m` if and only if `s` is an even-odd subset of
`{1, ..., m}`. -/
theorem mem_iSets_iff {m : ℕ} {s : Finset ℕ} : s ∈ iSets m ↔ IsEvenOdd s m := by
  simp only [iSets, Multiset.mem_add, Finset.mem_val]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ ↦ ⟨fun _ h ↦ by simp at h, by simp⟩, fun _ ↦ Or.inl (empty_mem_jSets m)⟩
  · constructor
    · rintro (h1 | h2)
      · cases m with
        | zero => simp only [jSets_zero, Finset.mem_singleton] at h1; exact absurd h1 hs.ne_empty
        | succ k =>
          rw [mem_jSets_succ_iff hs] at h1
          exact ⟨fun i hi ↦ ⟨(h1.1.1 i hi).1, by have := (h1.1.1 i hi).2; omega⟩, h1.1.2⟩
      · exact ((mem_jSets_succ_iff hs).mp h2).1
    · intro hev; by_cases hpar : s.min' hs % 2 = (s.card + m + 1) % 2
      · exact Or.inr ((mem_jSets_succ_iff hs).mpr ⟨hev, hpar⟩)
      · left; cases m with
        | zero => obtain ⟨x, hx⟩ := hs; have := hev.1 x hx; omega
        | succ k =>
          have hchain := sorted_min_max_mod_two hs hev.2
          have hmax_le : s.max' hs ≤ k := by have := (hev.1 _ (s.max'_mem hs)).2; omega
          exact (mem_jSets_succ_iff hs).mpr ⟨⟨fun i hi ↦
            ⟨(hev.1 i hi).1, (s.le_max' i hi).trans hmax_le⟩, hev.2⟩, by omega⟩

/-- The intersection `jSets m ∩ jSets (m + 1)` consists solely of `{∅}`. -/
theorem jSets_inter_succ (m : ℕ) : jSets m ∩ jSets (m + 1) = {∅} := by
  ext s; simp only [Finset.mem_inter, Finset.mem_singleton]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [empty_mem_jSets]
  · refine ⟨fun ⟨hm, hm1⟩ ↦ ?_, fun h0 ↦ absurd h0 hs.ne_empty⟩; exfalso; cases m with
    | zero => exact hs.ne_empty (by simpa using hm)
    | succ k =>
      have := ((mem_jSets_succ_iff hs).mp hm).2; have := ((mem_jSets_succ_iff hs).mp hm1).2; omega

/-! ### 2. T-Semicontinuants, T-Continuants, and Continuant Bridges -/

/-- The `m`-th T-semicontinuant `S_m(c) = ∑ X ∈ jSets m, ∏ i ∈ X, c (i - 1)`. -/
def tSemiContinuant {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) : R :=
  ∑ X ∈ jSets m, ∏ i ∈ X, c (i - 1)

/-- Defining sum formula for `tSemiContinuant`. -/
theorem tSemiContinuant_def {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    tSemiContinuant m c = ∑ X ∈ jSets m, ∏ i ∈ X, c (i - 1) := rfl

/-- The `m`-th T-continuant `T_m(c) = S_m(c) + S_{m + 1}(c)`. -/
def tContinuant {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) : R :=
  tSemiContinuant m c + tSemiContinuant (m + 1) c

/-- Defining sum formula for `tContinuant`. -/
theorem tContinuant_def {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    tContinuant m c = tSemiContinuant m c + tSemiContinuant (m + 1) c := rfl

/-- Multiset sum representation `T_m(c) = ∑ X ∈ iSets m, ∏ i ∈ X, c (i - 1)`. -/
theorem tContinuant_eq_sum_iSets {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    tContinuant m c = ((iSets m).map fun X ↦ ∏ i ∈ X, c (i - 1)).sum := by
  simp [tContinuant, tSemiContinuant, iSets]

/-- Zeroth T-semicontinuant `S_0(c) = 1`. -/
@[simp] theorem tSemiContinuant_zero {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tSemiContinuant 0 c = 1 := by simp [tSemiContinuant]

/-- First T-semicontinuant `S_1(c) = 1`. -/
@[simp] theorem tSemiContinuant_one {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tSemiContinuant 1 c = 1 := by simp [tSemiContinuant]

/-- Zeroth T-continuant `T_0(c) = 2`. -/
@[simp] theorem tContinuant_zero {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tContinuant 0 c = 2 := by simp [tContinuant]; norm_num

/-- Two-step recurrence `S_{m + 2}(c) = S_m(c) + c m * S_{m + 1}(c)`. -/
theorem tSemiContinuant_add_two {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    tSemiContinuant (m + 2) c = tSemiContinuant m c + c m * tSemiContinuant (m + 1) c := by
  unfold tSemiContinuant; obtain ⟨hdisj, hinj⟩ := jSets_disjoint_and_inj m
  rw [jSets_add_two, Finset.sum_union hdisj, Finset.sum_image (fun _ hx _ hy h ↦ hinj hx hy h),
    Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun Y hY ↦ ?_
  have hnotin : m + 1 ∉ Y := fun h ↦ Nat.lt_irrefl _ (bounds_of_mem_jSets hY (m + 1) h).2
  rw [Finset.prod_insert hnotin, Nat.add_sub_cancel]

private lemma tSemiContinuant_congr {R : Type*} [CommSemiring R] {m : ℕ} {c₁ c₂ : ℕ → R}
    (h : ∀ i, i + 1 < m → c₁ i = c₂ i) : tSemiContinuant m c₁ = tSemiContinuant m c₂ := by
  unfold tSemiContinuant; refine Finset.sum_congr rfl fun X hX ↦ Finset.prod_congr rfl ?_
  intro i hi; exact h (i - 1) (by obtain ⟨_, him⟩ := bounds_of_mem_jSets hX i hi; omega)

/-- Explicit formula `S_2(c) = 1 + c 0`. -/
theorem tSemiContinuant_two {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tSemiContinuant 2 c = 1 + c 0 := by rw [tSemiContinuant_add_two 0]; simp

/-- Explicit formula `S_3(c) = 1 + c 1 + c 0 * c 1`. -/
theorem tSemiContinuant_three {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tSemiContinuant 3 c = 1 + c 1 + c 0 * c 1 := by
  rw [tSemiContinuant_add_two 1, tSemiContinuant_two]; simp; ring

/-- Explicit formula `S_4(c) = 1 + c 0 + c 2 + c 1 * c 2 + c 0 * c 1 * c 2`. -/
theorem tSemiContinuant_four {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tSemiContinuant 4 c = 1 + c 0 + c 2 + c 1 * c 2 + c 0 * c 1 * c 2 := by
  rw [tSemiContinuant_add_two 2, tSemiContinuant_two, tSemiContinuant_three]; ring

/-- Explicit formula `T_1(c) = 2 + c 0`. -/
theorem tContinuant_one {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tContinuant 1 c = 2 + c 0 := by rw [tContinuant, tSemiContinuant_one, tSemiContinuant_two]; ring

/-- Explicit formula `T_2(c) = 2 + c 0 + c 1 + c 0 * c 1`. -/
theorem tContinuant_two {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tContinuant 2 c = 2 + c 0 + c 1 + c 0 * c 1 := by
  rw [tContinuant, tSemiContinuant_two, tSemiContinuant_three]; ring

/-- Explicit formula `T_3(c) = 2 + c 0 + c 1 + c 2 + c 0 * c 1 + c 1 * c 2 + c 0 * c 1 * c 2`. -/
theorem tContinuant_three {R : Type*} [CommSemiring R] (c : ℕ → R) :
    tContinuant 3 c = 2 + c 0 + c 1 + c 2 + c 0 * c 1 + c 1 * c 2 + c 0 * c 1 * c 2 := by
  rw [tContinuant, tSemiContinuant_three, tSemiContinuant_four]; ring

private lemma tSemiContinuant_add_two_eq_continuant {R : Type*} [CommSemiring R] (m : ℕ)
    (c : ℕ → R) : tSemiContinuant (m + 2) c =
      continuant (((List.range m).map (fun i ↦ c (i + 1))).reverse ++ [c 0 + 1]) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    match m with
    | 0 => simp [tSemiContinuant_two, add_comm]
    | 1 => simp [tSemiContinuant_three]; ring
    | k + 2 =>
      rw [tSemiContinuant_add_two (k + 2), ih k (by omega), ih (k + 1) (by omega),
        show List.range (k + 2) = List.range (k + 1) ++ [k + 1] from List.range_succ,
        List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons_append,
        show List.range (k + 1) = List.range k ++ [k] from List.range_succ,
        List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.cons_append, GenContFract.continuant_cons_cons]; ring

private lemma tContinuant_add_two_eq_continuant {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    tContinuant (m + 2) c = continuant ((c (m + 1) + 1) ::
        ((List.range m).map (fun i ↦ c (i + 1))).reverse ++ [c 0 + 1]) := by
  rw [tContinuant, tSemiContinuant_add_two_eq_continuant m c,
    tSemiContinuant_add_two_eq_continuant (m + 1) c, List.range_succ, List.map_append,
    List.map_singleton, List.reverse_append, List.reverse_singleton, List.singleton_append,
    List.cons_append]
  cases m with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.reverse_nil, List.nil_append, List.cons_append,
      GenContFract.continuant_pair, GenContFract.continuant_singleton]; ring
  | succ k =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.reverse_append,
      List.reverse_singleton, List.singleton_append]; simp only [List.cons_append]
    rw [GenContFract.continuant_cons_cons, GenContFract.continuant_cons_cons]; ring

/-- The last element `getLast!` of `l ++ [a]` equals `a`. -/
theorem getLast!_append_singleton {α : Type*} [Inhabited α] (l : List α) (a : α) :
    (l ++ [a]).getLast! = a := by
  induction l with | nil => rfl | cons _ xs _ => cases xs <;> simp [List.getLast!]

/-- Any nonempty list decomposes as `l.dropLast ++ [l.getLast!]`. -/
theorem eq_dropLast_append_getLast! {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.dropLast ++ [l.getLast!] = l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons _ _ =>
      simpa [List.dropLast_cons_of_ne_nil, List.getLast!] using congrArg (x :: ·) (ih (by simp))

private lemma leToCF_eq_tCFList {c : List ℕ} (hm : 2 ≤ c.length) :
    leToCF c = (c.getD (c.length - 1) 0 + 1) ::
      ((List.range (c.length - 2)).map (fun i ↦ c.getD (i + 1) 0)).reverse ++
        [c.getD 0 0 + 1] := by
  have hc_ne : c ≠ [] := fun h ↦ by rw [h] at hm; simp at hm
  obtain ⟨c₀, r, rfl⟩ := List.exists_cons_of_ne_nil hc_ne
  have hr_ne : r ≠ [] := fun h ↦ by rw [h] at hm; simp at hm
  obtain ⟨r', x, hr_eq⟩ := r.eq_nil_or_concat.resolve_left hr_ne
  rw [List.concat_eq_append] at hr_eq
  rw [leToCF_cons_ne_nil c₀ hr_ne, hr_eq, getLast!_append_singleton, List.dropLast_concat]
  have hmap : (List.range r'.length).map (fun i ↦ (c₀ :: (r' ++ [x])).getD (i + 1) 0) = r' := by
    apply List.ext_getElem (by simp); intro i hi1 _
    simp only [List.length_map, List.length_range] at hi1
    simp [List.getElem?_eq_getElem (by simp; omega : i < (r' ++ [x]).length),
      List.getElem_append_left hi1]
  rw [show (c₀ :: (r' ++ [x])).length = r'.length + 2 by simp,
    show r'.length + 2 - 1 = r'.length + 1 by omega, show r'.length + 2 - 2 = r'.length by omega,
    show (c₀ :: (r' ++ [x])).getD (r'.length + 1) 0 = x by
      change (r' ++ [x]).getD r'.length 0 = x; simp, hmap]; rfl

/-- For any list `c` of length `m ≥ 2`, `T_m(c)` equals the ordinary continuant `K(leToCF c)`. -/
theorem tContinuant_eq_continuant_leToCF {c : List ℕ} (hm : 2 ≤ c.length) :
    tContinuant c.length (fun i ↦ c.getD i 0) = continuant (leToCF c) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  rw [hk, tContinuant_add_two_eq_continuant, leToCF_eq_tCFList (hk ▸ hm), hk]; simp

/-- For any list `c` of length `m ≥ 2`, `S_m(c)` equals the tail continuant
`K((leToCF c).tail)`. -/
theorem tSemiContinuant_eq_continuant_leToCF_tail {c : List ℕ} (hm : 2 ≤ c.length) :
    tSemiContinuant c.length (fun i ↦ c.getD i 0) = continuant (leToCF c).tail := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hm
  rw [hk, tSemiContinuant_add_two_eq_continuant, leToCF_eq_tCFList (hk ▸ hm), hk]; simp

/-- Reversal symmetry `T_m(c_{m - 1}, ..., c_0) = T_m(c_0, ..., c_{m - 1})` of T-continuants. -/
theorem tContinuant_reverse {R : Type*} [CommSemiring R] (m : ℕ) (c : ℕ → R) :
    tContinuant m (fun i ↦ c (m - 1 - i)) = tContinuant m c := by
  cases m with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp [tContinuant_one]
    | succ m =>
      rw [tContinuant_add_two_eq_continuant, tContinuant_add_two_eq_continuant]
      have hrev : ((c (m + 2 - 1 - (m + 1)) + 1) ::
          ((List.range m).map (fun i ↦ c (m + 2 - 1 - (i + 1)))).reverse ++
            [c (m + 2 - 1 - 0) + 1]) = ((c (m + 1) + 1) ::
          ((List.range m).map (fun i ↦ c (i + 1))).reverse ++ [c 0 + 1]).reverse := by
        simp only [List.cons_append, List.reverse_cons, List.reverse_append, List.reverse_reverse,
          List.append_assoc, List.nil_append]
        rw [show m + 2 - 1 - (m + 1) = 0 by omega, show m + 2 - 1 - 0 = m + 1 by omega]; congr 1
        have hmap : (List.range m).map (fun i ↦ c (m + 2 - 1 - (i + 1))) =
            ((List.range m).map (fun i ↦ c (i + 1))).reverse := by
          rw [← List.map_reverse]; apply List.ext_getElem (by simp); intro i hi1 _
          simp only [List.length_map, List.length_range] at hi1
          simp [List.getElem_reverse]; congr 1; omega
        rw [hmap, List.reverse_reverse]
      rw [hrev, GenContFract.continuant_reverse]

/-- Dichotomy for coprime pairs `(e, k)` with `0 < k ≤ e - k` admitting a length encoding `c`:
either `(c, e, k) = ([], 2, 1)` or `c` is nonempty with `k < e - k`. -/
theorem isLengthEncoding_bounds_cases {c : List ℕ} {e k : ℕ}
    (hle : IsLengthEncoding c e k) (hk : 0 < k) (hkek : k ≤ e - k) (hcop : Nat.Coprime e k) :
    (c = [] ∧ e = 2 ∧ k = 1) ∨ (c ≠ [] ∧ k < e - k) := by
  obtain ⟨hpos, hfrac⟩ := isLengthEncoding_iff.mp hle
  by_cases hne : c = []
  · subst hne; left; refine ⟨rfl, ?_⟩
    have h4 : (4 : ℚ) = (e : ℚ) ^ 2 / (e * k - 1) := by simpa using hfrac
    have h1k : (1 : ℚ) ≤ k := by exact_mod_cast hk
    have h2e : (2 : ℚ) ≤ e := by exact_mod_cast (by omega : 2 ≤ e)
    rw [eq_div_iff (by nlinarith : (e : ℚ) * k - 1 ≠ 0)] at h4
    have he4 : e ^ 2 + 4 = 4 * (e * k) := by
      exact_mod_cast (by linarith : ((e : ℚ) ^ 2 + 4 = 4 * ((e : ℚ) * k)))
    have hle4 : e ≤ 4 * k := by nlinarith
    have he_le : e ≤ 4 := Nat.le_of_dvd (by decide) ⟨4 * k - e, by zify [hle4]; linarith⟩
    rcases (by omega : e = 2 ∨ e = 3 ∨ e = 4) with rfl | rfl | rfl <;> omega
  · right; refine ⟨hne, lt_of_le_of_ne hkek (fun hke ↦ ?_)⟩
    have hk1 : k = 1 := Nat.eq_one_of_dvd_coprimes hcop ⟨2, by omega⟩ (dvd_refl k)
    have he2 : e = 2 := by omega
    subst hk1 he2
    have hlen := two_le_length_leToHJ hne hpos
    have hne_l := leToHJ_ne_nil c; have hl2 := two_le_of_mem_leToHJ c
    have h4 : TauCeti.hjFraction (leToHJ c) = TauCeti.hjFraction [4] ∨
        TauCeti.hjFraction (leToHJ c).reverse = TauCeti.hjFraction [4] := by
      rw [show ((2 : ℕ) : ℚ) ^ 2 / ((2 : ℕ) * (1 : ℕ) - 1) = 4 by norm_num] at hfrac
      simpa using hfrac
    rcases h4 with h | h
    · rw [TauCeti.hjFraction_injOn ⟨hne_l, hl2⟩ ⟨by simp, by simp⟩ h] at hlen; simp at hlen
    · rw [← List.length_reverse (as := leToHJ c), TauCeti.hjFraction_injOn
        ⟨by simp [hne_l], fun x hx ↦ hl2 x (List.mem_reverse.mp hx)⟩ ⟨by simp, by simp⟩ h] at hlen
      simp at hlen

/-- If `c` is a length encoding of a coprime pair `(e, k)` with `0 < k ≤ e - k`, then
`k = S_m(c)`. -/
theorem tSemiContinuant_eq_of_isLengthEncoding {c : List ℕ} {e k : ℕ}
    (hle : IsLengthEncoding c e k) (hk : 0 < k) (hkek : k ≤ e - k) (hcop : Nat.Coprime e k) :
    k = tSemiContinuant c.length (fun i ↦ c.getD i 0) := by
  have hpos := pos_of_isLengthEncoding hle
  rcases isLengthEncoding_bounds_cases hle hk hkek hcop with ⟨rfl, rfl, rfl⟩ | ⟨hne, hlt⟩
  · simp
  · obtain ⟨hk₀, hkn₀, _, hle₀⟩ := leToCF_bounds_and_le hne hpos
    obtain ⟨rfl, rfl⟩ := eq_of_isLengthEncoding_both hne hpos hle hle₀ hk hlt hk₀ hkn₀
    cases c with
    | nil => exact absurd rfl hne
    | cons a cs =>
      cases cs with
      | nil => simp
      | cons b s => exact (tSemiContinuant_eq_continuant_leToCF_tail (by simp)).symm

/-- If `c` is a length encoding of a coprime pair `(e, k)` with `0 < k ≤ e - k`, then
`e = T_m(c)`. -/
theorem tContinuant_eq_of_isLengthEncoding {c : List ℕ} {e k : ℕ}
    (hle : IsLengthEncoding c e k) (hk : 0 < k) (hkek : k ≤ e - k) (hcop : Nat.Coprime e k) :
    e = tContinuant c.length (fun i ↦ c.getD i 0) := by
  have hpos := pos_of_isLengthEncoding hle
  rcases isLengthEncoding_bounds_cases hle hk hkek hcop with ⟨rfl, rfl, rfl⟩ | ⟨hne, hlt⟩
  · simp
  · obtain ⟨hk₀, hkn₀, _, hle₀⟩ := leToCF_bounds_and_le hne hpos
    obtain ⟨rfl, rfl⟩ := eq_of_isLengthEncoding_both hne hpos hle hle₀ hk hlt hk₀ hkn₀
    cases c with
    | nil => exact absurd rfl hne
    | cons a cs =>
      cases cs with
      | nil => simp [tContinuant_one]; ring
      | cons b s => exact (tContinuant_eq_continuant_leToCF (by simp)).symm

/-- Reversing a length encoding `c` of a coprime pair `(e, k)` (`0 < k ≤ e - k`) yields a length
encoding of `(e, k')` where `k' = S_m(c.reverse)` and `k * k' ≡ (-1)^(m + 1) (mod e)`. -/
theorem isLengthEncoding_reverse_of_isLengthEncoding {c : List ℕ} {e k : ℕ}
    (hle : IsLengthEncoding c e k) (hk : 0 < k) (hkek : k ≤ e - k) (hcop : Nat.Coprime e k) :
    let k' := tSemiContinuant c.length (fun i ↦ c.reverse.getD i 0)
    IsLengthEncoding c.reverse e k' ∧
      ((k : ℤ) * (k' : ℤ) ≡ (-1 : ℤ) ^ (c.length + 1) [ZMOD (e : ℤ)]) := by
  dsimp only
  have hpos := pos_of_isLengthEncoding hle
  rcases isLengthEncoding_bounds_cases hle hk hkek hcop with ⟨rfl, rfl, rfl⟩ | ⟨hne, hlt⟩
  · exact ⟨by simp, by decide⟩
  · obtain ⟨hk₀, hkn₀, _, hle₀⟩ := leToCF_bounds_and_le hne hpos
    obtain ⟨rfl, rfl⟩ := eq_of_isLengthEncoding_both hne hpos hle hle₀ hk hlt hk₀ hkn₀
    cases hc : c with
    | nil => exact absurd hc hne
    | cons a cs =>
      cases cs with
      | nil => exact ⟨by simpa [hc] using hle, by simp [Int.ModEq]⟩
      | cons b s =>
        set c' := a :: b :: s
        obtain ⟨r', x, hr_eq⟩ := (b :: s).eq_nil_or_concat.resolve_left (List.cons_ne_nil _ _)
        rw [List.concat_eq_append] at hr_eq
        have hc' : c' = a :: (r' ++ [x]) := by simp [c', hr_eq]
        have hcf_rev : leToCF c'.reverse = (leToCF c').reverse := by
          rw [hc', leToCF_cons_ne_nil a (by simp), getLast!_append_singleton,
            List.dropLast_concat, show (a :: (r' ++ [x])).reverse = x :: (r'.reverse ++ [a]) by
              simp [List.reverse_cons, List.reverse_append], leToCF_cons_ne_nil x (by simp),
            getLast!_append_singleton, List.dropLast_concat, List.reverse_reverse]
          simp [List.reverse_cons, List.reverse_append]
        have hlen_cf : (leToCF c').length = c'.length := by
          rw [hc', leToCF_cons_ne_nil a (by simp), getLast!_append_singleton,
            List.dropLast_concat]; simp
        have hle_rev := (leToCF_bounds_and_le (by simp [c'] : c'.reverse ≠ [])
          (fun y hy ↦ hpos y (hc ▸ List.mem_reverse.mp hy))).2.2.2
        have hKt_rev : continuant (leToCF c'.reverse).tail =
            tSemiContinuant c'.length (fun i ↦ c'.reverse.getD i 0) := by
          rw [← tSemiContinuant_eq_continuant_leToCF_tail (by simp [c']), List.length_reverse]
        rw [hcf_rev, GenContFract.continuant_reverse, ← hcf_rev, hKt_rev] at hle_rev
        refine ⟨hle_rev, ?_⟩
        have hcast : ∀ l : List ℕ,
            ((continuant l : ℕ) : ℤ) = continuant (l.map (Nat.cast : ℕ → ℤ)) := fun l ↦ by
          simpa [Function.comp_def] using GenContFract.map_continuant (Nat.castRingHom ℤ) l
        have hdet := GenContFract.det_continuantMatrix ((leToCF c').map (Nat.cast : ℕ → ℤ))
        have hcf_ne : leToCF c' ≠ [] := fun h0 ↦ by rw [h0] at hlen_cf; simp [c'] at hlen_cf
        have h10 : continuantMatrix ((leToCF c').map (Nat.cast : ℕ → ℤ)) 1 0 =
            ((continuant (leToCF c').tail : ℕ) : ℤ) := by
          cases hcf : leToCF c' with
          | nil => exact absurd hcf hcf_ne
          | cons u us =>
            rw [List.map_cons, GenContFract.continuantMatrix_one_zero, List.tail_cons, ← hcast]
        have h01 : continuantMatrix ((leToCF c').map (Nat.cast : ℕ → ℤ)) 0 1 =
            ((tSemiContinuant c'.length (fun i ↦ c'.reverse.getD i 0) : ℕ) : ℤ) := by
          rw [← hKt_rev, hcf_rev]
          obtain ⟨r0, x0, hrx⟩ := (leToCF c').eq_nil_or_concat.resolve_left hcf_ne
          rw [List.concat_eq_append] at hrx
          rw [show (leToCF c').reverse.tail = r0.reverse by
              conv_lhs => rw [hrx, List.reverse_append, List.reverse_singleton,
                List.singleton_append]
              rfl, GenContFract.continuant_reverse]
          conv_lhs => rw [hrx, List.map_append, List.map_singleton]
          rw [GenContFract.continuantMatrix_zero_one, ← hcast]
        rw [Matrix.det_fin_two, List.length_map, hlen_cf, GenContFract.continuantMatrix_zero_zero,
          ← hcast, h10, h01] at hdet
        rw [Int.modEq_iff_dvd]
        exact ⟨-continuantMatrix ((leToCF c').map (Nat.cast : ℕ → ℤ)) 1 1,
          by rw [pow_succ]; linarith⟩

/-! ### 3. Product, Shift, and Telescoping Formulas -/

/-- Splitting identity expressing `T_{m + n}(c)` in terms of prefix and reversed-suffix
T-semicontinuants. -/
theorem tContinuant_add {R : Type*} [CommSemiring R] (m n : ℕ) (c : ℕ → R) :
    tContinuant (m + n) c =
      tSemiContinuant (m + 1) c * tSemiContinuant (n + 1) (fun j ↦ c (m + n - 1 - j)) +
        tSemiContinuant m c * tSemiContinuant n (fun j ↦ c (m + n - 1 - j)) := by
  set N := m + n; let d : ℕ → R := fun j ↦ c (N - 1 - j)
  suffices h : ∀ k ≤ N, tContinuant N d =
      tSemiContinuant (k + 1) c * tSemiContinuant (N - k + 1) d +
        tSemiContinuant k c * tSemiContinuant (N - k) d by
    have hrev : tContinuant N d = tContinuant N c := tContinuant_reverse N c
    simpa [N, d, Nat.add_sub_cancel_left, hrev] using h m (Nat.le_add_right m n)
  intro k hk; induction k with
  | zero => simp [tContinuant, add_comm]
  | succ k ih =>
    have hkN : k < N := by omega
    rw [ih hkN.le, show N - k = (N - (k + 1)) + 1 by omega,
      tSemiContinuant_add_two (N - (k + 1)) d,
      show d (N - (k + 1)) = c k by simp [d]; congr 1; omega, tSemiContinuant_add_two k c]; ring

/-- Single-entry shift identity for `T_m` when `c i` (`i < m`) is incremented by `d`. -/
theorem tContinuant_update {R : Type*} [CommSemiring R] {m i : ℕ} (hi : i < m)
    (c : ℕ → R) (d : R) :
    tContinuant m (Function.update c i (c i + d)) =
      tContinuant m c + d * tSemiContinuant (i + 1) c *
        tSemiContinuant (m - i) (fun j ↦ c (m - 1 - j)) := by
  have hm : (i + 1) + (m - 1 - i) = m := by omega
  have h1 := tContinuant_add (i + 1) (m - 1 - i) (Function.update c i (c i + d))
  have h2 := tContinuant_add (i + 1) (m - 1 - i) c; rw [hm] at h1 h2
  have hS1 : tSemiContinuant (i + 1) (Function.update c i (c i + d)) = tSemiContinuant (i + 1) c :=
    tSemiContinuant_congr fun j hj ↦ Function.update_of_ne (by omega) _ _
  have hS2 : tSemiContinuant (i + 2) (Function.update c i (c i + d)) =
      tSemiContinuant (i + 2) c + d * tSemiContinuant (i + 1) c := by
    rw [tSemiContinuant_add_two, tSemiContinuant_add_two, hS1,
      tSemiContinuant_congr (fun j hj ↦ Function.update_of_ne (by omega) _ _ :
        ∀ j, j + 1 < i → Function.update c i (c i + d) j = c j)]; simp; ring
  have hrev1 : tSemiContinuant (m - 1 - i + 1) (fun j ↦ Function.update c i (c i + d) (m - 1 - j)) =
      tSemiContinuant (m - i) (fun j ↦ c (m - 1 - j)) := by
    rw [show m - 1 - i + 1 = m - i by omega]
    exact tSemiContinuant_congr fun j hj ↦ Function.update_of_ne (by omega) _ _
  have hrev2 : tSemiContinuant (m - 1 - i) (fun j ↦ Function.update c i (c i + d) (m - 1 - j)) =
      tSemiContinuant (m - 1 - i) (fun j ↦ c (m - 1 - j)) :=
    tSemiContinuant_congr fun j hj ↦ Function.update_of_ne (by omega) _ _
  rw [h1, h2, hS1, hS2, hrev1, hrev2, show m - 1 - i + 1 = m - i by omega]; ring

/-- Specialization of `tContinuant_update` at the last index `m - 1`. -/
theorem tContinuant_update_last {R : Type*} [CommSemiring R] {m : ℕ} (hm : 0 < m)
    (c : ℕ → R) (d : R) : tContinuant m (Function.update c (m - 1) (c (m - 1) + d)) =
      tContinuant m c + d * tSemiContinuant m c := by
  have h := tContinuant_update (m := m) (i := m - 1) (by omega) c d
  rw [show m - 1 + 1 = m by omega, show m - (m - 1) = 1 by omega, tSemiContinuant_one, mul_one]
    at h; exact h

/-- Specialization of `tContinuant_update` at the initial index `0`. -/
theorem tContinuant_update_zero {R : Type*} [CommSemiring R] {m : ℕ} (hm : 0 < m)
    (c : ℕ → R) (d : R) : tContinuant m (Function.update c 0 (c 0 + d)) =
      tContinuant m c + d * tSemiContinuant m (fun j ↦ c (m - 1 - j)) := by
  simpa using tContinuant_update hm c d

/-- Shift-by-`2` decomposition of `T_m` at index `i < m` into products of prefix and suffix
T-continuants and T-semicontinuants. -/
theorem tContinuant_update_add_two {R : Type*} [CommSemiring R] {m i : ℕ} (hi : i < m)
    (c : ℕ → R) : tContinuant m (Function.update c i (c i + 2)) =
      tSemiContinuant (m - i) (fun j ↦ c (m - 1 - j)) * tContinuant (i + 1) c +
        tSemiContinuant (i + 1) c * tContinuant (m - 1 - i) (fun j ↦ c (i + 1 + j)) := by
  have hadd := tContinuant_add (i + 1) (m - 1 - i) c
  rw [show (i + 1) + (m - 1 - i) = m by omega, show m - 1 - i + 1 = m - i by omega] at hadd
  have hrev := tContinuant_reverse (m - 1 - i) (fun j ↦ c (m - 1 - j))
  have hsh : tContinuant (m - 1 - i) (fun j ↦ c (m - 1 - (m - 1 - i - 1 - j))) =
      tContinuant (m - 1 - i) (fun j ↦ c (i + 1 + j)) :=
    congrArg₂ (· + ·)
      (tSemiContinuant_congr fun j hj ↦ congrArg c (by omega))
      (tSemiContinuant_congr fun j hj ↦ congrArg c (by omega))
  rw [hsh] at hrev
  have hT : tContinuant (m - 1 - i) (fun j ↦ c (i + 1 + j)) =
      tSemiContinuant (m - 1 - i) (fun j ↦ c (m - 1 - j)) +
        tSemiContinuant (m - i) (fun j ↦ c (m - 1 - j)) := by
    rw [hrev, tContinuant, show m - 1 - i + 1 = m - i by omega]
  rw [tContinuant_update hi c 2, hadd, tContinuant, hT]; ring

/-- Alternating-sign telescoping sum `S_m(c) + (-1)^i * S_{m - i + 1}(c) =
∑ j ∈ Ico 1 i, (-1)^(j - 1) * T_{m - j}(c)` for `1 ≤ i ≤ m`. -/
theorem tSemiContinuant_add_signed_eq {R : Type*} [CommRing R] {m i : ℕ} (hi1 : 1 ≤ i)
    (him : i ≤ m) (c : ℕ → R) :
    tSemiContinuant m c + (-1 : R) ^ i * tSemiContinuant (m - i + 1) c =
      ∑ j ∈ Finset.Ico 1 i, (-1 : R) ^ (j - 1) * tContinuant (m - j) c := by
  induction i with
  | zero => exact absurd hi1 (by omega)
  | succ i ih =>
    cases i with
    | zero => rw [show m - 1 + 1 = m by omega]; simp
    | succ k =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), Nat.add_sub_cancel,
        ← ih (by omega) (by omega), show tContinuant (m - (k + 1)) c =
          tSemiContinuant (m - (k + 2) + 1) c + tSemiContinuant (m - (k + 1) + 1) c by
            rw [tContinuant, show m - (k + 1) + 1 = (m - (k + 2) + 1) + 1 by omega,
              show m - (k + 1) = m - (k + 2) + 1 by omega, add_comm], pow_succ]; ring

/-- Alternating-sign expansion `S_m(c) = (∑ j ∈ Ico 1 m, (-1)^(j - 1) * T_{m - j}(c)) - (-1)^m`
for `1 ≤ m`. -/
theorem tSemiContinuant_eq_sum_tContinuant {R : Type*} [CommRing R] {m : ℕ} (hm : 1 ≤ m)
    (c : ℕ → R) : tSemiContinuant m c =
      (∑ j ∈ Finset.Ico 1 m, (-1 : R) ^ (j - 1) * tContinuant (m - j) c) - (-1 : R) ^ m := by
  have h := tSemiContinuant_add_signed_eq hm le_rfl c
  rw [Nat.sub_self, zero_add, tSemiContinuant_one, mul_one] at h; exact eq_sub_of_add_eq h

/-- Counterexample at `m = 2, i = 2` and positive constant sequence `c = 1` showing that replacing
`(-1)^(j - 1)` by `(-1)^j` in `tSemiContinuant_add_signed_eq` and
`tSemiContinuant_eq_sum_tContinuant` is false (`3 ≠ -3` and `2 ≠ -4`). -/
theorem productformulas_iv_paper_counterexample :
    tSemiContinuant 2 (fun _ ↦ (1 : ℤ)) + (-1 : ℤ) ^ 2 * tSemiContinuant (2 - 2 + 1)
      (fun _ ↦ (1 : ℤ)) ≠ ∑ j ∈ Finset.Ico 1 2, (-1 : ℤ) ^ j *
        tContinuant (2 - j) (fun _ ↦ (1 : ℤ)) ∧
    tSemiContinuant 2 (fun _ ↦ (1 : ℤ)) ≠ (∑ j ∈ Finset.Ico 1 2, (-1 : ℤ) ^ j *
      tContinuant (2 - j) (fun _ ↦ (1 : ℤ))) - (-1 : ℤ) ^ 2 := by
  simp [tSemiContinuant_two, tContinuant_one]

/-- Telescoping difference identity `T_m(c) - T_i(c) = ∑ j ∈ Ico i m, c j * S_{j + 1}(c)` for
`i ≤ m`. -/
theorem tContinuant_sub_tContinuant {R : Type*} [CommRing R] {i m : ℕ} (him : i ≤ m)
    (c : ℕ → R) : tContinuant m c - tContinuant i c =
      ∑ j ∈ Finset.Ico i m, c j * tSemiContinuant (j + 1) c := by
  induction m with
  | zero => rw [show i = 0 by omega]; simp
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le him with rfl | him_lt
    · simp
    · have hstep : tContinuant (m + 1) c - tContinuant m c = c m * tSemiContinuant (m + 1) c := by
        rw [tContinuant, tContinuant, tSemiContinuant_add_two]; ring
      rw [Finset.sum_Ico_succ_top (by omega), ← ih (by omega), ← hstep]; ring

end Papers.arxiv_2210_12982
