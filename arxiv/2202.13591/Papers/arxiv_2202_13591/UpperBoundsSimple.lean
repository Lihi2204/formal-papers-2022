module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tooru Akagi, Kouta Okabe, Takuya Mieno,
   Yuto Nakashima, Shunsuke Inenaga, "Minimal Absent Words on Run-Length Encoded Strings",
   arXiv:2202.13591, https://arxiv.org/abs/2202.13591. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Fin
public import Papers.arxiv_2202_13591.Defs

import Mathlib.Tactic.IntervalCases

/-!
# Example 1 and Upper Bounds for MAWs of Types 1, 2, 3, and 5

This module formalizes Example 1 (`main.tex:305-312`) and Section 3.1 (`main.tex:320-392`) of
Akagi–Okabe–Mieno–Nakashima–Inenaga (`arXiv:2202.13591`):

## Main definitions

- `maxRunLen`: the length of the longest maximal run of character `a` in `S` (or `0` if `a ∉ S`).
- `example1String`: the string `bbacccbaa` of Example 1 (`main.tex:305-312`).

## Main results

- `example1_M1`..`example1_M5`, `example1_ab_mem_M2`, `example1_aac_mem_M5`,
  `example1_cbb_mem_M5`: exact computation of Example 1 (`main.tex:305-312`) and witnesses for the
  three words omitted from `ℳ₂` and `ℳ₅`.
- `card_M1_eq` (Lemma 1, `M1_number`, `main.tex:324`): `|ℳ₁| = σ`.
- `card_M2_le` (Lemma 2, `M2_number`, `main.tex:341`): `|ℳ₂| ≤ σ'(σ' - 1) ≤ (σ')² ≤ m²`.
- `card_M3_unbounded` and `card_M3_unbounded_exact` (Lemma 3, `M3_number`, `main.tex:353`):
  `|ℳ₃|` is unbounded by `m = R(T)`.
- `card_M5_le` (Lemma 4, `M5_number`, `main.tex:365`): `|ℳ₅| ≤ 2m` (`∈ O(m)`).
-/

public section

namespace Papers.arxiv_2202_13591

/-! ### Example 1 (`main.tex:305-312`) and Formalization-Note Witnesses -/

section Example1

/-- Core string `bbacccbaa` of Example 1 (`main.tex:305-312`), encoding `a = 0, b = 1, c = 2`
over `Fin 3`. -/
@[expose] def example1String : List (Fin 3) :=
  [1, 1, 0, 2, 2, 2, 1, 0, 0]

private def allSubstringsList {β : Type*} (S : List β) : List (List β) :=
  (List.range (S.length + 1)).flatMap fun i =>
    (List.range (S.length + 1 - i)).map fun d => listSlice S i (i + d)

private theorem mem_allSubstringsList_of_infix {β : Type*} {S w : List β} (h : w <:+: S) :
    w ∈ allSubstringsList S := by
  rcases h with ⟨l₁, l₂, hEq⟩
  have hlen : (l₁ ++ w ++ l₂).length = S.length := congrArg List.length hEq
  simp only [List.length_append] at hlen
  simp only [allSubstringsList, List.mem_flatMap, List.mem_map, List.mem_range]
  refine ⟨l₁.length, by omega, w.length, by omega, ?_⟩
  rw [listSlice_eq_drop_take, ← hEq, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left,
    List.take_left]

private def candidateMAWs (S : List (Fin 3)) : List (List (Fin 3)) :=
  [[0], [1], [2]] ++ (allSubstringsList S).flatMap fun p => [p ++ [0], p ++ [1], p ++ [2]]

private theorem mem_candidateMAWs_of_isMAW {S w : List (Fin 3)} (h : IsMAW S w) :
    w ∈ candidateMAWs S := by
  have hne := h.ne_nil
  by_cases h1 : w.length = 1
  · rcases List.length_eq_one_iff.mp h1 with ⟨a, rfl⟩
    rcases a with ⟨v, hv⟩
    interval_cases v
    · exact List.mem_append_left _ (by simp [Fin.ext_iff])
    · exact List.mem_append_left _ (by simp [Fin.ext_iff])
    · exact List.mem_append_left _ (by simp [Fin.ext_iff])
  · have h2 : 2 ≤ w.length := by have := List.length_pos_of_ne_nil hne; omega
    have hsplit : w.dropLast ++ [w.getLast hne] = w := List.dropLast_append_getLast hne
    have hdl : w.dropLast <:+: S :=
      h.proper_infix w.dropLast ⟨[], [w.getLast hne], by simp [hsplit]⟩ fun heq => by
        have := congrArg List.length heq; simp at this; omega
    have hmem := mem_allSubstringsList_of_infix hdl
    simp only [candidateMAWs, List.mem_append, List.mem_flatMap]
    right
    refine ⟨w.dropLast, hmem, ?_⟩
    rcases hb : w.getLast hne with ⟨v, hv⟩
    rw [hb] at hsplit
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    interval_cases v
    · exact Or.inl hsplit.symm
    · exact Or.inr (Or.inl hsplit.symm)
    · exact Or.inr (Or.inr hsplit.symm)

private def checkFin3Sublist (w : List (Fin 3)) (S : List (Fin 3)) : Bool :=
  (List.range (S.length + 1)).any fun i => w.isPrefixOf (S.drop i)

private theorem checkFin3Sublist_eq_true {w S : List (Fin 3)} :
    checkFin3Sublist w S = true ↔ w <:+: S := by
  simp only [checkFin3Sublist, List.any_eq_true, List.mem_range, List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨i, -, hpre⟩
    exact hpre.isInfix.trans (List.drop_suffix _ _).isInfix
  · rintro ⟨l₁, l₂, hEq⟩
    have hlen : (l₁ ++ w ++ l₂).length = S.length := congrArg List.length hEq
    simp only [List.length_append] at hlen
    refine ⟨l₁.length, by omega, ?_⟩
    rw [← hEq, List.append_assoc, List.drop_left]
    exact List.prefix_append _ _

private def checkIsMAW (S w : List (Fin 3)) : Bool :=
  !w.isEmpty && !checkFin3Sublist w S &&
    checkFin3Sublist w.dropLast S && checkFin3Sublist w.tail S

private theorem checkIsMAW_eq_true {S w : List (Fin 3)} :
    checkIsMAW S w = true ↔ IsMAW S w := by
  rw [isMAW_iff_dropLast_tail]
  simp only [checkIsMAW, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_iff,
    checkFin3Sublist_eq_true, Bool.eq_false_iff, ne_eq, and_assoc]

private def example1Expected : List (List (Fin 3)) :=
  [[0, 0, 0], [1, 1, 1], [2, 2, 2, 2],
   [0, 1], [1, 2], [2, 0],
   [0, 2, 1], [0, 2, 2, 1],
   [2, 1, 0, 2],
   [0, 0, 2], [1, 1, 0, 0], [2, 1, 1]]

private theorem example1_check_from (i : ℕ) (hi : i < 10) :
    ∀ d < 10 - i, ∀ c : Fin 3,
      checkIsMAW example1String (listSlice example1String i (i + d) ++ [c]) = true →
        listSlice example1String i (i + d) ++ [c] ∈ example1Expected := by
  interval_cases i
  all_goals decide

private theorem example1_candidate_check :
    ∀ w ∈ candidateMAWs example1String,
      checkIsMAW example1String w = true → w ∈ example1Expected := by
  intro w hw hchk
  simp only [candidateMAWs, allSubstringsList, List.mem_append, List.mem_flatMap, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with (rfl | rfl | rfl) | ⟨p, ⟨i, hi, d, hd, rfl⟩, hc⟩
  · exact absurd hchk (by decide)
  · exact absurd hchk (by decide)
  · exact absurd hchk (by decide)
  · rcases hc with rfl | rfl | rfl
    · exact example1_check_from i hi d hd 0 hchk
    · exact example1_check_from i hi d hd 1 hchk
    · exact example1_check_from i hi d hd 2 hchk

private theorem example1_mawSet :
    mawSet example1String =
      {[0, 0, 0], [1, 1, 1], [2, 2, 2, 2],
       [0, 1], [1, 2], [2, 0],
       [0, 2, 1], [0, 2, 2, 1],
       [2, 1, 0, 2],
       [0, 0, 2], [1, 1, 0, 0], [2, 1, 1]} := by
  ext w
  rw [mem_mawSet_iff]
  constructor
  · intro h
    have hmem := example1_candidate_check w (mem_candidateMAWs_of_isMAW h)
      (checkIsMAW_eq_true.mpr h)
    simpa [example1Expected] using hmem
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact checkIsMAW_eq_true.mp (by decide)

private theorem isBridge_iff_opt {w : List (Fin 3)} :
    IsBridge w ↔ 2 ≤ w.length ∧ w[0]? ≠ w[1]? ∧ w[w.length - 2]? ≠ w[w.length - 1]? := by
  constructor
  · intro h
    have h2 := h.two_le
    refine ⟨h2, ?_, ?_⟩
    · simp only [List.getElem?_eq_getElem (by omega : 0 < w.length),
        List.getElem?_eq_getElem (by omega : 1 < w.length), ne_eq, Option.some.injEq]
      exact h.head_ne
    · simp only [List.getElem?_eq_getElem (by omega : w.length - 2 < w.length),
        List.getElem?_eq_getElem (by omega : w.length - 1 < w.length), ne_eq, Option.some.injEq]
      exact h.last_ne
  · rintro ⟨h2, h0, hl⟩
    refine ⟨h2, ?_, ?_⟩
    · intro heq; apply h0
      simp only [List.getElem?_eq_getElem (by omega : 0 < w.length),
        List.getElem?_eq_getElem (by omega : 1 < w.length), heq]
    · intro heq; apply hl
      simp only [List.getElem?_eq_getElem (by omega : w.length - 2 < w.length),
        List.getElem?_eq_getElem (by omega : w.length - 1 < w.length), heq]

/-- `ℳ₁` of Example 1 equals `{aaa, bbb, cccc}`, matching `main.tex:307`. -/
theorem example1_M1 :
    M1 example1String = {[0, 0, 0], [1, 1, 1], [2, 2, 2, 2]} := by
  ext w
  rw [mem_M1_iff, ← mem_mawSet_iff, example1_mawSet, isType1_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, ht⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact absurd ht (by decide)
  · rintro (rfl | rfl | rfl)
    all_goals exact ⟨by decide, by decide⟩

/-- `ℳ₂` of Example 1 equals `{ab, bc, ca}` (`main.tex:308` listed `{ca, bc}`, omitting `ab`). -/
theorem example1_M2 :
    M2 example1String = {[0, 1], [1, 2], [2, 0]} := by
  ext w
  rw [mem_M2_iff, ← mem_mawSet_iff, example1_mawSet, isType2_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, ht⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact absurd ht (by decide)
  · rintro (rfl | rfl | rfl)
    all_goals exact ⟨by decide, by decide⟩

/-- Witness that `ab` belongs to `ℳ₂` for Example 1 (`main.tex:305-312`) while missing from
`{ca, bc}` in `main.tex:308`. -/
theorem example1_ab_mem_M2 :
    ([0, 1] : List (Fin 3)) ∈ M2 example1String ∧
      ([0, 1] : List (Fin 3)) ∉ ({[2, 0], [1, 2]} : Finset (List (Fin 3))) := by
  refine ⟨?_, by decide⟩
  rw [example1_M2]; decide

/-- `ℳ₃` of Example 1 equals `{acb, accb}`, matching `main.tex:309`. -/
theorem example1_M3 :
    M3 example1String = {[0, 2, 1], [0, 2, 2, 1]} := by
  ext w
  rw [mem_M3_iff, ← mem_mawSet_iff, example1_mawSet, isType3_iff, isBridge_iff_opt]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, ht⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact absurd ht (by decide)
  · rintro (rfl | rfl)
    all_goals exact ⟨by decide, by decide⟩

/-- `ℳ₄` of Example 1 equals `{cbac}`, matching `main.tex:310`. -/
theorem example1_M4 :
    M4 example1String = {[2, 1, 0, 2]} := by
  ext w
  rw [mem_M4_iff, ← mem_mawSet_iff, example1_mawSet, isType4_iff, isBridge_iff_opt]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, ht⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact absurd ht (by decide)
  · rintro rfl
    exact ⟨by decide, by decide⟩

/-- `ℳ₅` of Example 1 equals `{aac, bbaa, cbb}` (`main.tex:311` listed `{bbaa}`, omitting `aac`
and `cbb`). -/
theorem example1_M5 :
    M5 example1String = {[0, 0, 2], [1, 1, 0, 0], [2, 1, 1]} := by
  ext w
  rw [mem_M5_iff, ← mem_mawSet_iff, example1_mawSet, isType5_iff, isBridge_iff_opt]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨h, ht⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | decide | exact absurd ht (by decide)
  · rintro (rfl | rfl | rfl)
    all_goals exact ⟨by decide, by decide⟩

/-- Witness that `aac` belongs to `ℳ₅` for Example 1 (`main.tex:305-312`) while missing from
`{bbaa}` in `main.tex:311`. -/
theorem example1_aac_mem_M5 :
    ([0, 0, 2] : List (Fin 3)) ∈ M5 example1String ∧
      ([0, 0, 2] : List (Fin 3)) ∉ ({[1, 1, 0, 0]} : Finset (List (Fin 3))) := by
  refine ⟨?_, by decide⟩
  rw [example1_M5]; decide

/-- Witness that `cbb` belongs to `ℳ₅` for Example 1 (`main.tex:305-312`) while missing from
`{bbaa}` in `main.tex:311`. -/
theorem example1_cbb_mem_M5 :
    ([2, 1, 1] : List (Fin 3)) ∈ M5 example1String ∧
      ([2, 1, 1] : List (Fin 3)) ∉ ({[1, 1, 0, 0]} : Finset (List (Fin 3))) := by
  refine ⟨?_, by decide⟩
  rw [example1_M5]; decide

end Example1

/-! ### Lemma 1 (`M1_number`, `main.tex:324-338`) -/

section Lemma1

variable {α : Type*} [DecidableEq α]

/-- The length of the longest consecutive run of `a` occurring in `S` (`0` if `a ∉ S`). -/
def maxRunLen (S : List α) (a : α) : ℕ :=
  ((Finset.range (S.length + 1)).filter fun k => List.replicate k a <:+: S).max'
    ⟨0, by simp⟩

theorem replicate_maxRunLen_isInfix (S : List α) (a : α) :
    List.replicate (maxRunLen S a) a <:+: S := by
  have hmem := Finset.max'_mem
    ((Finset.range (S.length + 1)).filter fun k => List.replicate k a <:+: S)
    ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

theorem le_maxRunLen_of_replicate_isInfix {S : List α} {a : α} {k : ℕ}
    (h : List.replicate k a <:+: S) : k ≤ maxRunLen S a := by
  have hlen : k ≤ S.length := by simpa using h.length_le
  exact Finset.le_max' _ k (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), h⟩)

theorem not_replicate_maxRunLen_succ_isInfix (S : List α) (a : α) :
    ¬ (List.replicate (maxRunLen S a + 1) a <:+: S) := fun h => by
  have := le_maxRunLen_of_replicate_isInfix h
  omega

/-- Exact characterization of `ℳ₁`: `w ∈ ℳ₁(S)` iff `w = a^(maxRunLen S a + 1)` for some `a`. -/
theorem mem_M1_iff_maxRunLen [Fintype α] {S w : List α} :
    w ∈ M1 S ↔ ∃ a : α, w = List.replicate (maxRunLen S a + 1) a := by
  rw [mem_M1_iff, isType1_iff]
  constructor
  · rintro ⟨hmaw, hr1⟩
    have hrlen : (rle w).length = 1 := hr1
    rcases List.length_eq_one_iff.mp hrlen with ⟨⟨a, k⟩, hrw⟩
    have hval := isValidRLE_rle w
    have hk1 : 1 ≤ k := hval.pos (a, k) (by rw [hrw]; simp)
    have hw : w = List.replicate k a := by
      rw [← expandRLE_rle w, hrw, expandRLE_singleton]
    refine ⟨a, ?_⟩
    rw [hw]
    congr 1
    have hgt : maxRunLen S a < k := by
      by_contra hle
      push Not at hle
      have hsub : List.replicate k a <:+: List.replicate (maxRunLen S a) a := by
        refine ⟨[], List.replicate (maxRunLen S a - k) a, ?_⟩
        rw [List.nil_append, ← List.replicate_add, show k + (maxRunLen S a - k) = maxRunLen S a by
          omega]
      exact hmaw.not_infix (hw ▸ hsub.trans (replicate_maxRunLen_isInfix S a))
    by_contra hne
    have hlt : maxRunLen S a + 1 < k := by omega
    have hsub : List.replicate (maxRunLen S a + 1) a <:+: w := by
      rw [hw]
      refine ⟨[], List.replicate (k - (maxRunLen S a + 1)) a, ?_⟩
      rw [List.nil_append, ← List.replicate_add,
        show maxRunLen S a + 1 + (k - (maxRunLen S a + 1)) = k by omega]
    have hne_w : List.replicate (maxRunLen S a + 1) a ≠ w := by
      intro h; have := congrArg List.length h; rw [hw] at this; simp at this; omega
    exact not_replicate_maxRunLen_succ_isInfix S a (hmaw.proper_infix _ hsub hne_w)
  · rintro ⟨a, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isMAW_iff_dropLast_tail]
      refine ⟨by simp, not_replicate_maxRunLen_succ_isInfix S a, ?_, ?_⟩
      · have hdl : (List.replicate (maxRunLen S a + 1) a).dropLast =
            List.replicate (maxRunLen S a) a := by
          rw [List.replicate_succ', List.dropLast_append_of_ne_nil (List.cons_ne_nil a []),
            List.dropLast_singleton, List.append_nil]
        rw [hdl]
        exact replicate_maxRunLen_isInfix S a
      · have htl : (List.replicate (maxRunLen S a + 1) a).tail =
            List.replicate (maxRunLen S a) a := by
          rw [List.replicate_succ, List.tail_cons]
        rw [htl]
        exact replicate_maxRunLen_isInfix S a
    · simp [rleSize_eq_length_rle, rle_replicate (by omega : 1 ≤ maxRunLen S a + 1)]

/-- **Lemma 1** (`M1_number`, `main.tex:324-338`): `|ℳ₁| = σ`. -/
theorem card_M1_eq [Fintype α] (S : List α) :
    (M1 S).card = Fintype.card α := by
  symm
  refine Finset.card_bij (fun a _ => List.replicate (maxRunLen S a + 1) a) ?_ ?_ ?_
  · intro a _
    exact mem_M1_iff_maxRunLen.mpr ⟨a, rfl⟩
  · intro a₁ _ a₂ _ heq
    have h0 := congrArg (fun l => l[0]?) heq
    simp only [List.replicate_succ, List.getElem?_cons_zero, Option.some.injEq] at h0
    exact h0
  · intro w hw
    rcases mem_M1_iff_maxRunLen.mp hw with ⟨a, rfl⟩
    exact ⟨a, Finset.mem_univ a, rfl⟩

end Lemma1

/-! ### Lemma 2 (`M2_number`, `main.tex:341-351`) -/

section Lemma2

variable {α : Type*} [DecidableEq α]

/-- The number `σ'` of distinct characters occurring in `S` is at most `R(S)`. -/
theorem card_distinctChars_le_rleSize (S : List α) :
    (distinctChars S).card ≤ rleSize S := by
  have hsub : distinctChars S ⊆ ((rle S).map Prod.fst).toFinset := by
    intro a ha
    rw [mem_distinctChars_iff] at ha
    rw [List.mem_toFinset, List.mem_map]
    obtain ⟨p, hp, rfl⟩ := mem_iff_exists_mem_rle.mp ha
    exact ⟨p, hp, rfl⟩
  calc (distinctChars S).card
      ≤ ((rle S).map Prod.fst).toFinset.card := Finset.card_le_card hsub
    _ ≤ ((rle S).map Prod.fst).length := List.toFinset_card_le _
    _ = rleSize S := by simp [rleSize_eq_length_rle]

/-- **Lemma 2** (`M2_number`, `main.tex:341-351`): `|ℳ₂| ≤ σ'(σ' - 1)`. -/
theorem card_M2_le [Fintype α] (S : List α) :
    (M2 S).card ≤ (distinctChars S).card * ((distinctChars S).card - 1) := by
  rcases (M2 S).eq_empty_or_nonempty with hemp | ⟨w₀, hw₀⟩
  · simp [hemp]
  · obtain ⟨a₀, _, -, _⟩ := isType2_iff_pair.mp (mem_M2_iff.mp hw₀).2
    have hinj : (M2 S).card ≤ (distinctChars S).offDiag.card := by
      refine Finset.card_le_card_of_injOn
        (fun w => match w with | a :: b :: _ => (a, b) | _ => (a₀, a₀)) ?_ ?_
      · intro w hw
        rw [Finset.mem_coe, mem_M2_iff] at hw
        rcases isType2_iff_pair.mp hw.2 with ⟨a, b, hab, rfl⟩
        rw [Finset.mem_coe, Finset.mem_offDiag, mem_distinctChars_iff, mem_distinctChars_iff]
        have ha : [a] <:+: S := hw.1.proper_infix [a] ⟨[], [b], rfl⟩ (by simp)
        have hb : [b] <:+: S := hw.1.proper_infix [b] ⟨[a], [], rfl⟩ (by simp)
        exact ⟨ha.subset List.mem_cons_self, hb.subset List.mem_cons_self, hab⟩
      · intro w₁ hw₁ w₂ hw₂ heq
        rw [Finset.mem_coe, mem_M2_iff] at hw₁ hw₂
        rcases isType2_iff_pair.mp hw₁.2 with ⟨a₁, b₁, -, rfl⟩
        rcases isType2_iff_pair.mp hw₂.2 with ⟨a₂, b₂, -, rfl⟩
        simp only [Prod.mk.injEq] at heq
        rw [heq.1, heq.2]
    have hoff : (distinctChars S).offDiag.card =
        (distinctChars S).card * ((distinctChars S).card - 1) := by
      rw [Finset.offDiag_card]
      cases h : (distinctChars S).card with
      | zero => simp
      | succ k => simp [Nat.mul_succ]
    exact hinj.trans (le_of_eq hoff)

/-- Corollary of Lemma 2: `|ℳ₂| ≤ (σ')²` and `|ℳ₂| ≤ m²` (`main.tex:343, 350`). -/
theorem card_M2_le_sq [Fintype α] (S : List α) :
    (M2 S).card ≤ (distinctChars S).card ^ 2 ∧ (M2 S).card ≤ (rleSize S) ^ 2 := by
  have h1 := card_M2_le S
  have h2 : (distinctChars S).card * ((distinctChars S).card - 1) ≤ (distinctChars S).card ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h3 := card_distinctChars_le_rleSize S
  exact ⟨h1.trans h2, (h1.trans h2).trans (Nat.pow_le_pow_left h3 2)⟩

end Lemma2

/-! ### Lemma 3 (`M3_number`, `main.tex:353-362`) -/

section Lemma3

/-- **Lemma 3** (`M3_number`, `main.tex:353-362`), exact ternary version: for any `N : ℕ`
(setting `n = N + 3`), `S = a c^(N+1) b` over `Fin 3` has `R(S) = 3` and `|ℳ₃(S)| = N`. -/
theorem card_M3_unbounded_exact (N : ℕ) :
    ∃ S : List (Fin 3), S ≠ [] ∧ rleSize S = 3 ∧ (M3 S).card = N := by
  let S : List (Fin 3) := expandRLE [((0 : Fin 3), 1), ((2 : Fin 3), N + 1), ((1 : Fin 3), 1)]
  have hvalS : IsValidRLE [((0 : Fin 3), 1), ((2 : Fin 3), N + 1), ((1 : Fin 3), 1)] :=
    ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> omega,
     by simp [List.isChain_cons_cons]⟩
  have hrleS : rle S = [((0 : Fin 3), 1), ((2 : Fin 3), N + 1), ((1 : Fin 3), 1)] :=
    rle_expandRLE hvalS
  have hS_ne : S ≠ [] := by
    intro h; have := congrArg rle h; rw [hrleS] at this; simp at this
  have hrleSizeS : rleSize S = 3 := by rw [rleSize_eq_length_rle, hrleS]; rfl
  refine ⟨S, hS_ne, hrleSizeS, ?_⟩
  let f : ℕ → List (Fin 3) := fun k => expandRLE [(0, 1), (2, k), (1, 1)]
  have hmem : ∀ w, w ∈ M3 S ↔ ∃ k ∈ Finset.Icc 1 N, w = f k := by
    intro w
    rw [mem_M3_iff, isType3_iff]
    constructor
    · rintro ⟨hmaw, hr3, hbr⟩
      obtain ⟨_, hf, hl⟩ := isBridge_iff_rle.mp hbr
      have hrlen : (rle w).length = 3 := hr3
      rcases List.length_eq_three.mp hrlen with ⟨⟨x, e₀⟩, ⟨y, k⟩, ⟨z, e₂⟩, hrw⟩
      simp only [hrw, List.getElem_cons_zero, List.getElem_cons_succ, List.length_cons,
        List.length_nil] at hf hl
      subst hf; subst hl
      have hvalw := isValidRLE_rle w
      rw [hrw] at hvalw
      have hk1 : 1 ≤ k := hvalw.pos (y, k) (by simp)
      have hxy : x ≠ y := (List.isChain_cons_cons.mp hvalw.chain).1
      have hyz : y ≠ z := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hvalw.chain).2).1
      have hw_eq : w = expandRLE [(x, 1), (y, k), (z, 1)] := by rw [← expandRLE_rle w, hrw]
      have hdl_eq : w.dropLast = expandRLE [(x, 1), (y, k)] := by
        rw [hw_eq]
        simp [List.dropLast_cons_of_ne_nil,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil z [])]
      have htl_eq : w.tail = expandRLE [(y, k), (z, 1)] := by
        rw [hw_eq]; simp
      have hval_dl : IsValidRLE [(x, 1), (y, k)] :=
        ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> omega,
         List.isChain_cons_cons.mpr ⟨hxy, List.IsChain.singleton _⟩⟩
      have hval_tl : IsValidRLE [(y, k), (z, 1)] :=
        ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl <;> omega,
         List.isChain_cons_cons.mpr ⟨hyz, List.IsChain.singleton _⟩⟩
      have hdl_inf : expandRLE [(x, 1), (y, k)] <:+: S :=
        hdl_eq ▸ (isMAW_iff_dropLast_tail.mp hmaw).2.2.1
      have htl_inf : expandRLE [(y, k), (z, 1)] <:+: S :=
        htl_eq ▸ (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
      rw [isInfix_expandRLE_ge_two_iff hval_dl hvalS (by simp)] at hdl_inf
      rw [isInfix_expandRLE_ge_two_iff hval_tl hvalS (by simp)] at htl_inf
      obtain ⟨idx₁, hlen₁, -, hx_eq, -, hy_eq₁, hk_le₁⟩ := hdl_inf
      obtain ⟨idx₂, hlen₂, -, hy_eq₂, -, hz_eq, -⟩ := htl_inf
      simp only [List.length_cons, List.length_nil] at hlen₁ hlen₂
      have hidx1_cases : idx₁ = 0 ∨ idx₁ = 1 := by omega
      have hidx2_cases : idx₂ = 0 ∨ idx₂ = 1 := by omega
      rcases hidx1_cases with rfl | rfl <;> rcases hidx2_cases with rfl | rfl
      · simp at hy_eq₁ hy_eq₂; exact absurd (hy_eq₁.trans hy_eq₂.symm) (by decide)
      · dsimp at hx_eq hy_eq₁ hz_eq hk_le₁
        subst hx_eq; subst hy_eq₁; subst hz_eq
        have hnot : k ≠ N + 1 := by
          intro hkn
          subst hkn
          exact hmaw.not_infix (hw_eq ▸ List.infix_refl _)
        exact ⟨k, Finset.mem_Icc.mpr ⟨hk1, by omega⟩, hw_eq⟩
      · simp at hy_eq₁ hy_eq₂; exact absurd (hy_eq₁.trans hy_eq₂.symm) (by decide)
      · simp at hy_eq₁ hy_eq₂; exact absurd (hy_eq₁.trans hy_eq₂.symm) (by decide)
    · rintro ⟨k, hk, rfl⟩
      rcases Finset.mem_Icc.mp hk with ⟨hk1, hkN⟩
      have hvalw : IsValidRLE [((0 : Fin 3), 1), ((2 : Fin 3), k), ((1 : Fin 3), 1)] :=
        ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl <;> omega,
         by simp [List.isChain_cons_cons]⟩
      have hrw : rle (f k) = [(0, 1), (2, k), (1, 1)] := rle_expandRLE hvalw
      refine ⟨?_, ?_, ?_⟩
      · rw [isMAW_iff_dropLast_tail]
        refine ⟨by simp [f], ?_, ?_, ?_⟩
        · rw [isInfix_expandRLE_ge_two_iff hvalw hvalS (by simp)]
          rintro ⟨idx, hlen, -, -, hmid, -, -⟩
          simp only [List.length_cons, List.length_nil] at hlen
          have hidx0 : idx = 0 := by omega
          subst hidx0
          have hm := hmid 1 (le_refl 1) (by simp)
          simp only [Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero,
            Prod.mk.injEq, true_and] at hm
          omega
        · have hdl : (f k).dropLast = expandRLE [(0, 1), (2, k)] := by
            simp [f, List.dropLast_cons_of_ne_nil,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil (1 : Fin 3) [])]
          rw [hdl, isInfix_expandRLE_ge_two_iff
            ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> omega,
             by simp [List.isChain_cons_cons]⟩ hvalS (by simp)]
          exact ⟨0, by simp, by simp, by simp, fun j hj hj' => by simp at hj'; omega, by simp,
            by simp; omega⟩
        · have htl : (f k).tail = expandRLE [(2, k), (1, 1)] := by simp [f]
          rw [htl, isInfix_expandRLE_ge_two_iff
            ⟨by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
                rcases hp with rfl | rfl <;> omega,
             by simp [List.isChain_cons_cons]⟩ hvalS (by simp)]
          exact ⟨1, by simp, by simp; omega, by simp, fun j hj hj' => by simp at hj'; omega,
            by simp, by simp⟩
      · simp [rleSize_eq_length_rle, hrw]
      · rw [isBridge_iff_rle]
        exact ⟨by simp [hrw], by simp [hrw], by simp [hrw]⟩
  have hcard : (M3 S).card = (Finset.Icc 1 N).card := by
    symm
    refine Finset.card_bij (fun k _ => f k) ?_ ?_ ?_
    · intro k hk; exact (hmem (f k)).mpr ⟨k, hk, rfl⟩
    · intro k₁ _ k₂ _ heq
      have hlen := congrArg List.length heq
      simp only [f, length_expandRLE, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at hlen
      omega
    · intro w hw
      obtain ⟨k, hk, rfl⟩ := (hmem w).mp hw
      exact ⟨k, hk, rfl⟩
  rw [hcard, Nat.card_Icc]
  omega

/-- **Lemma 3** (`M3_number`, `main.tex:353-362`), unboundedness form: no function of `R(S)`
upper-bounds `|ℳ₃(S)|`. -/
theorem card_M3_unbounded :
    ¬ ∃ B : ℕ → ℕ, ∀ S : List (Fin 3), S ≠ [] → (M3 S).card ≤ B (rleSize S) := by
  rintro ⟨B, hB⟩
  obtain ⟨S, hne, hr3, hcard⟩ := card_M3_unbounded_exact (B 3 + 1)
  have := hB S hne
  rw [hr3, hcard] at this
  omega

end Lemma3

/-! ### Lemma 4 (`M5_number`, `main.tex:365-391`) -/

section Lemma4

variable {α : Type*} [DecidableEq α]

private theorem expandRLE_reverse {γ : Type*} (rs : List (γ × ℕ)) :
    expandRLE rs.reverse = (expandRLE rs).reverse := by
  induction rs with
  | nil => rfl
  | cons p rest ih =>
    rw [List.reverse_cons, expandRLE_append, expandRLE_singleton, expandRLE_cons,
      List.reverse_append, List.reverse_replicate, ih]

private theorem isValidRLE_reverse {γ : Type*} {rs : List (γ × ℕ)} (h : IsValidRLE rs) :
    IsValidRLE rs.reverse := by
  refine ⟨fun p hp => h.pos p (List.mem_reverse.mp hp), ?_⟩
  rw [List.isChain_reverse]
  exact h.chain.imp fun _ _ hne => hne.symm

/-- `rle` commutes with `List.reverse`. -/
theorem rle_reverse (w : List α) : rle w.reverse = (rle w).reverse := by
  have hval := isValidRLE_reverse (isValidRLE_rle w)
  have hexp : expandRLE (rle w).reverse = w.reverse := by
    rw [expandRLE_reverse, expandRLE_rle]
  rw [← hexp, rle_expandRLE hval]

/-- `rleSize w.reverse = rleSize w`. -/
theorem rleSize_reverse (w : List α) : rleSize w.reverse = rleSize w := by
  simp [rleSize_eq_length_rle, rle_reverse]

private theorem infix_reverse_iff {γ : Type*} {w S : List γ} :
    w.reverse <:+: S.reverse ↔ w <:+: S := by
  constructor
  · rintro ⟨l₁, l₂, hEq⟩
    refine ⟨l₂.reverse, l₁.reverse, ?_⟩
    have := congrArg List.reverse hEq
    simpa [List.reverse_append, List.append_assoc] using this
  · rintro ⟨l₁, l₂, rfl⟩
    refine ⟨l₂.reverse, l₁.reverse, ?_⟩
    simp [List.reverse_append, List.append_assoc]

private theorem isMAW_reverse_iff {γ : Type*} {S w : List γ} :
    IsMAW S.reverse w.reverse ↔ IsMAW S w := by
  constructor
  · intro h
    refine ⟨fun hw => h.ne_nil (by simp [hw]),
      fun hinf => h.not_infix (infix_reverse_iff.mpr hinf), fun v hv hne => ?_⟩
    have hvr := h.proper_infix v.reverse (infix_reverse_iff.mpr hv) (fun heq =>
      hne (by simpa using congrArg List.reverse heq))
    exact infix_reverse_iff.mp hvr
  · intro h
    refine ⟨fun hw => h.ne_nil (by simpa using congrArg List.reverse hw),
      fun hinf => h.not_infix (infix_reverse_iff.mp hinf), fun v hv hne => ?_⟩
    have hv' : v.reverse <:+: w := by simpa using infix_reverse_iff.mp (by simpa using hv)
    have hne' : v.reverse ≠ w := fun heq => hne (by simp [← heq])
    have := h.proper_infix v.reverse hv' hne'
    simpa using infix_reverse_iff.mpr this

private theorem isBridge_reverse_iff {γ : Type*} {w : List γ} :
    IsBridge w.reverse ↔ IsBridge w := by
  have hlen : w.reverse.length = w.length := List.length_reverse
  constructor
  · rintro ⟨h2, h0, hl⟩
    refine ⟨by omega, ?_, ?_⟩
    · have hget0 : w.reverse[w.reverse.length - 1]'(by omega) = w[0]'(by omega) := by
        simp [List.getElem_reverse]
      have hget1 : w.reverse[w.reverse.length - 2]'(by omega) = w[1]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [← hget0, ← hget1]; exact hl.symm
    · have hget0 : w.reverse[0]'(by omega) = w[w.length - 1]'(by omega) := by
        simp [List.getElem_reverse]
      have hget1 : w.reverse[1]'(by omega) = w[w.length - 2]'(by omega) := by
        rw [List.getElem_reverse]; congr 1
      rw [← hget0, ← hget1]; exact h0.symm
  · rintro ⟨h2, h0, hl⟩
    refine ⟨by omega, ?_, ?_⟩
    · have hget0 : w.reverse[0]'(by omega) = w[w.length - 1]'(by omega) := by
        simp [List.getElem_reverse]
      have hget1 : w.reverse[1]'(by omega) = w[w.length - 2]'(by omega) := by
        rw [List.getElem_reverse]; congr 1
      rw [hget0, hget1]; exact hl.symm
    · have hget0 : w.reverse[w.reverse.length - 1]'(by omega) = w[0]'(by omega) := by
        simp [List.getElem_reverse]
      have hget1 : w.reverse[w.reverse.length - 2]'(by omega) = w[1]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      rw [hget0, hget1]; exact h0.symm

/-- Left-heavy type-5 MAWs: `w ∈ ℳ₅(S)` whose first run has exponent `≥ 2` (`a = u[1]`). -/
private def M5Left [Fintype α] (S : List α) : Finset (List α) :=
  (M5 S).filter fun w => 2 ≤ ((rle w)[0]?).elim 0 Prod.snd

/-- Right-heavy type-5 MAWs: `w ∈ ℳ₅(S)` whose last run has exponent `≥ 2` (`b = u[|u|]`). -/
private def M5Right [Fintype α] (S : List α) : Finset (List α) :=
  (M5 S).filter fun w => 2 ≤ ((rle w).getLast?).elim 0 Prod.snd

private theorem exists_run_prefix_of_mem_M5Left [Fintype α] {S w : List α} (hw : w ∈ M5Left S) :
    ∃ idx, idx < rleSize S ∧
      ((rle S)[idx]? = none → False) ∧
      ((rle S)[idx]?.map Prod.fst = (rle w)[0]?.map Prod.fst) ∧
      w.tail <+: S.drop (runStart (rle S) idx) := by
  obtain ⟨hwM5, hfirst2⟩ := Finset.mem_filter.mp hw
  obtain ⟨hmaw, ht5⟩ := mem_M5_iff.mp hwM5
  obtain ⟨hr2, -, -⟩ := isType5_iff.mp ht5
  have hrlen2 : 2 ≤ (rle w).length := hr2
  cases hrw : rle w with
  | nil => rw [hrw] at hrlen2; simp at hrlen2
  | cons p₀ rest =>
    rcases p₀ with ⟨a, e⟩
    have hrest_ne : rest ≠ [] := by
      intro h; rw [hrw, h] at hrlen2; simp at hrlen2
    have he2 : 2 ≤ e := by simpa [hrw] using hfirst2
    have hvalw := isValidRLE_rle w
    rw [hrw] at hvalw
    have hw_eq : w = List.replicate e a ++ expandRLE rest := by
      rw [← expandRLE_rle w, hrw, expandRLE_cons]
    have htail_eq : w.tail = expandRLE ((a, e - 1) :: rest) := by
      conv_lhs => rw [hw_eq, show e = (e - 1) + 1 by omega]
      rw [List.replicate_succ, List.cons_append, List.tail_cons, expandRLE_cons]
    have hval_tail : IsValidRLE ((a, e - 1) :: rest) := by
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · omega
        · exact hvalw.pos p (List.mem_cons_of_mem _ hp)
      · cases rest with
        | nil => exact absurd rfl hrest_ne
        | cons bq rest' =>
          have hc := hvalw.chain
          rw [List.isChain_cons_cons] at hc ⊢
          exact ⟨hc.1, hc.2⟩
    have htl_inf : expandRLE ((a, e - 1) :: rest) <:+: expandRLE (rle S) := by
      rw [← htail_eq, expandRLE_rle]
      exact (isMAW_iff_dropLast_tail.mp hmaw).2.2.2
    have hrlen_tail : 2 ≤ ((a, e - 1) :: rest).length := by
      rw [hrw] at hrlen2; simpa using hrlen2
    obtain ⟨idx, hlen, hkle, hcha, hmid, hlast_ch, hlast_le⟩ :=
      (isInfix_expandRLE_ge_two_iff hval_tail (isValidRLE_rle S) hrlen_tail).mp htl_inf
    dsimp only [List.getElem_cons_zero] at hkle hcha
    have hts_eq : ((rle S)[idx]'(by omega)).2 = e - 1 := by
      by_contra hne
      have hge : e ≤ ((rle S)[idx]'(by omega)).2 := by omega
      have hw_inf : w <:+: S := by
        rw [← expandRLE_rle w, ← expandRLE_rle S, hrw,
          isInfix_expandRLE_ge_two_iff hvalw (isValidRLE_rle S)
            (by rw [hrw] at hrlen2; exact hrlen2)]
        refine ⟨idx, by simpa using hlen, by simpa using hge, by simpa using hcha, ?_, ?_, ?_⟩
        · intro j hj hj'
          have h := hmid j hj (by simpa using hj')
          cases j with
          | zero => omega
          | succ j' => simpa using h
        · cases rest with
          | nil => exact absurd rfl hrest_ne
          | cons bq rest' => simpa using hlast_ch
        · cases rest with
          | nil => exact absurd rfl hrest_ne
          | cons bq rest' => simpa using hlast_le
      exact hmaw.not_infix hw_inf
    refine ⟨idx, by rw [rleSize_eq_length_rle]; omega,
      by rw [List.getElem?_eq_getElem (by omega)]; simp,
      by rw [List.getElem?_eq_getElem (by omega)]; simp [hcha], ?_⟩
    have hpre : expandRLE ((a, e - 1) :: rest) <+:
        (expandRLE (rle S)).drop (runStart (rle S) idx) := by
      rw [expandRLE_isPrefix_drop_expandRLE_iff hval_tail (isValidRLE_rle S) hrlen_tail]
      have hs := runStart_succ (rle S) (by omega : idx < (rle S).length)
      exact ⟨idx, hlen, by dsimp; omega, hkle, hcha, hmid, hlast_ch, hlast_le⟩
    rw [htail_eq]
    simpa only [expandRLE_rle] using hpre

private theorem card_M5Left_le [Fintype α] (S : List α) :
    (M5Left S).card ≤ rleSize S := by
  classical
  choose f hf_lt _ hf_ch hf_pre using fun w (hw : w ∈ M5Left S) =>
    exists_run_prefix_of_mem_M5Left hw
  suffices hle : (M5Left S).card ≤ (Finset.range (rleSize S)).card by simpa using hle
  refine Finset.card_le_card_of_injOn (fun w => if h : w ∈ M5Left S then f w h else 0) ?_ ?_
  · intro w hw
    rw [Finset.mem_coe] at hw ⊢
    simp only [hw, ↓reduceDIte, Finset.mem_range]
    exact hf_lt w hw
  · intro w₁ hw₁ w₂ hw₂ heq
    rw [Finset.mem_coe] at hw₁ hw₂
    simp only [hw₁, hw₂, ↓reduceDIte] at heq
    have hch1 := hf_ch w₁ hw₁
    have hch2 := hf_ch w₂ hw₂
    have hpre1 := hf_pre w₁ hw₁
    have hpre2 := hf_pre w₂ hw₂
    rw [heq] at hch1 hpre1
    have hhead : ∀ w (hw : w ∈ M5Left S),
        ∃ a, (rle w)[0]?.map Prod.fst = some a ∧ w = a :: w.tail := by
      intro w hw
      have hr2 := (isType5_iff.mp (mem_M5_iff.mp (Finset.mem_filter.mp hw).1).2).1
      cases hrw : rle w with
      | nil => rw [rleSize_eq_length_rle, hrw] at hr2; simp at hr2
      | cons p rest =>
        rcases p with ⟨a, e⟩
        have he : 1 ≤ e := (isValidRLE_rle w).pos (a, e) (by rw [hrw]; simp)
        have hweq : w = a :: (List.replicate (e - 1) a ++ expandRLE rest) := by
          conv_lhs =>
            rw [← expandRLE_rle w, hrw, expandRLE_cons, show e = (e - 1) + 1 by omega]
          rw [List.replicate_succ, List.cons_append]
        refine ⟨a, by simp, ?_⟩
        conv_lhs => rw [hweq]
        simp [hweq]
    obtain ⟨a₁, ha1_r, hw1_eq⟩ := hhead w₁ hw₁
    obtain ⟨a₂, ha2_r, hw2_eq⟩ := hhead w₂ hw₂
    have ha_eq : a₁ = a₂ := by
      have h : some a₁ = some a₂ := by rw [← ha1_r, ← hch1, hch2, ha2_r]
      exact Option.some.inj h
    have hmaw1 := (mem_M5_iff.mp (Finset.mem_filter.mp hw₁).1).1
    have hmaw2 := (mem_M5_iff.mp (Finset.mem_filter.mp hw₂).1).1
    rcases lt_trichotomy w₁.tail.length w₂.tail.length with hlt | heqlen | hgt
    · have htl_pre : w₁.tail <+: w₂.tail := by
        rcases hpre1 with ⟨t₁, ht₁⟩
        rcases hpre2 with ⟨t₂, ht₂⟩
        have htake1 : (S.drop (runStart (rle S) (f w₂ hw₂))).take w₁.tail.length = w₁.tail := by
          rw [← ht₁, List.take_left]
        have htake2 : (S.drop (runStart (rle S) (f w₂ hw₂))).take w₂.tail.length = w₂.tail := by
          rw [← ht₂, List.take_left]
        have htake_eq : w₁.tail = w₂.tail.take w₁.tail.length := by
          conv_lhs => rw [← htake1]
          conv_rhs => rw [← htake2]
          rw [List.take_take, Nat.min_eq_left (le_of_lt hlt)]
        rw [htake_eq]
        exact List.take_prefix _ _
      have htl_drop : w₁.tail <+: w₂.tail.dropLast := by
        rcases htl_pre with ⟨t, ht⟩
        have ht_ne : t ≠ [] := by
          intro h; subst h; rw [List.append_nil] at ht; have := congrArg List.length ht; omega
        refine ⟨t.dropLast, ?_⟩
        rw [← ht, List.dropLast_append_of_ne_nil ht_ne]
      have hw1_pre : w₁ <+: w₂.dropLast := by
        have hne_tl : w₂.tail ≠ [] := by
          have h3 := (isType5_iff.mp (mem_M5_iff.mp (Finset.mem_filter.mp hw₂).1).2).2.1
          cases w₂ with
          | nil => simp at h3
          | cons _ tl => cases tl <;> simp at h3 ⊢
        have hdl2 : w₂.dropLast = a₂ :: w₂.tail.dropLast := by
          conv_lhs => rw [hw2_eq]
          rw [List.dropLast_cons_of_ne_nil hne_tl]
        rw [hw1_eq, hdl2, ha_eq]
        exact List.cons_prefix_cons.mpr ⟨rfl, htl_drop⟩
      exact absurd (hw1_pre.isInfix.trans (isMAW_iff_dropLast_tail.mp hmaw2).2.2.1) hmaw1.not_infix
    · have htl_eq : w₁.tail = w₂.tail := by
        rcases hpre1 with ⟨t₁, ht₁⟩
        rcases hpre2 with ⟨t₂, ht₂⟩
        have htake1 : (S.drop (runStart (rle S) (f w₂ hw₂))).take w₁.tail.length = w₁.tail := by
          rw [← ht₁, List.take_left]
        have htake2 : (S.drop (runStart (rle S) (f w₂ hw₂))).take w₂.tail.length = w₂.tail := by
          rw [← ht₂, List.take_left]
        rw [← htake1, heqlen, htake2]
      rw [hw1_eq, hw2_eq, ha_eq, htl_eq]
    · have htl_pre : w₂.tail <+: w₁.tail := by
        rcases hpre1 with ⟨t₁, ht₁⟩
        rcases hpre2 with ⟨t₂, ht₂⟩
        have htake1 : (S.drop (runStart (rle S) (f w₂ hw₂))).take w₁.tail.length = w₁.tail := by
          rw [← ht₁, List.take_left]
        have htake2 : (S.drop (runStart (rle S) (f w₂ hw₂))).take w₂.tail.length = w₂.tail := by
          rw [← ht₂, List.take_left]
        have htake_eq : w₂.tail = w₁.tail.take w₂.tail.length := by
          conv_lhs => rw [← htake2]
          conv_rhs => rw [← htake1]
          rw [List.take_take, Nat.min_eq_left (le_of_lt hgt)]
        rw [htake_eq]
        exact List.take_prefix _ _
      have htl_drop : w₂.tail <+: w₁.tail.dropLast := by
        rcases htl_pre with ⟨t, ht⟩
        have ht_ne : t ≠ [] := by
          intro h; subst h; rw [List.append_nil] at ht; have := congrArg List.length ht; omega
        refine ⟨t.dropLast, ?_⟩
        rw [← ht, List.dropLast_append_of_ne_nil ht_ne]
      have hw2_pre : w₂ <+: w₁.dropLast := by
        have hne_tl : w₁.tail ≠ [] := by
          have h3 := (isType5_iff.mp (mem_M5_iff.mp (Finset.mem_filter.mp hw₁).1).2).2.1
          cases w₁ with
          | nil => simp at h3
          | cons _ tl => cases tl <;> simp at h3 ⊢
        have hdl1 : w₁.dropLast = a₁ :: w₁.tail.dropLast := by
          conv_lhs => rw [hw1_eq]
          rw [List.dropLast_cons_of_ne_nil hne_tl]
        rw [hw2_eq, hdl1, ← ha_eq]
        exact List.cons_prefix_cons.mpr ⟨rfl, htl_drop⟩
      exact absurd (hw2_pre.isInfix.trans (isMAW_iff_dropLast_tail.mp hmaw1).2.2.1) hmaw2.not_infix

private theorem card_M5Right_le [Fintype α] (S : List α) :
    (M5Right S).card ≤ rleSize S := by
  have hbij : (M5Right S).card = (M5Left S.reverse).card := by
    refine Finset.card_bij (fun w _ => w.reverse) ?_ ?_ ?_
    · intro w hw
      obtain ⟨hwM5, hlast2⟩ := Finset.mem_filter.mp hw
      obtain ⟨hmaw, ht5⟩ := mem_M5_iff.mp hwM5
      obtain ⟨hr2, hw3, hnbr⟩ := isType5_iff.mp ht5
      refine Finset.mem_filter.mpr ⟨mem_M5_iff.mpr ⟨isMAW_reverse_iff.mpr hmaw,
        isType5_iff.mpr ⟨by rwa [rleSize_reverse], by simpa using hw3,
          fun hbr => hnbr (isBridge_reverse_iff.mp hbr)⟩⟩, ?_⟩
      rw [rle_reverse]
      cases hrw : (rle w).reverse with
      | nil =>
        have : rle w = [] := by simpa using congrArg List.reverse hrw
        rw [rleSize_eq_length_rle, this] at hr2; simp at hr2
      | cons p rest =>
        have hgl : (rle w).getLast? = some p := by rw [← List.head?_reverse, hrw]; rfl
        simpa [hgl] using hlast2
    · intro w₁ _ w₂ _ heq; exact List.reverse_injective heq
    · intro w hw
      obtain ⟨hwM5, hfirst2⟩ := Finset.mem_filter.mp hw
      obtain ⟨hmaw, ht5⟩ := mem_M5_iff.mp hwM5
      obtain ⟨hr2, hw3, hnbr⟩ := isType5_iff.mp ht5
      refine ⟨w.reverse, Finset.mem_filter.mpr ⟨mem_M5_iff.mpr ⟨
        isMAW_reverse_iff.mp (by simpa using hmaw),
        isType5_iff.mpr ⟨by rwa [rleSize_reverse], by simpa using hw3,
          fun hbr => hnbr (by simpa using isBridge_reverse_iff.mpr hbr)⟩⟩, ?_⟩,
        List.reverse_reverse w⟩
      rw [rle_reverse, List.getLast?_reverse]
      cases hrw : rle w with
      | nil => rw [rleSize_eq_length_rle, hrw] at hr2; simp at hr2
      | cons p rest => simpa [hrw] using hfirst2
  rw [hbij, ← rleSize_reverse S]
  exact card_M5Left_le S.reverse

/-- **Lemma 4** (`M5_number`, `main.tex:365-391`): `|ℳ₅| ≤ 2m` (hence `|ℳ₅| ∈ O(m)`). -/
theorem card_M5_le [Fintype α] (S : List α) :
    (M5 S).card ≤ 2 * rleSize S := by
  have hsub : M5 S ⊆ M5Left S ∪ M5Right S := by
    intro w hw
    rw [Finset.mem_union]
    obtain ⟨hmaw, ht5⟩ := mem_M5_iff.mp hw
    obtain ⟨hr2, hw3, hnbr⟩ := isType5_iff.mp ht5
    have hrlen : 2 ≤ (rle w).length := hr2
    have hval := isValidRLE_rle w
    have h0pos : 1 ≤ ((rle w)[0]'(by omega)).2 := hval.pos _ (List.getElem_mem _)
    have hlpos : 1 ≤ ((rle w)[(rle w).length - 1]'(by omega)).2 := hval.pos _ (List.getElem_mem _)
    by_cases hf : ((rle w)[0]'(by omega)).2 = 1
    · right
      refine Finset.mem_filter.mpr ⟨hw, ?_⟩
      have hlne : ((rle w)[(rle w).length - 1]'(by omega)).2 ≠ 1 := fun hl =>
        hnbr (isBridge_iff_rle.mpr ⟨hrlen, hf, hl⟩)
      have hgl : (rle w).getLast? = some ((rle w)[(rle w).length - 1]'(by omega)) := by
        rw [List.getLast?_eq_some_getLast (by intro h; rw [h] at hrlen; simp at hrlen),
          List.getLast_eq_getElem]
      rw [hgl]; simp; omega
    · left
      refine Finset.mem_filter.mpr ⟨hw, ?_⟩
      rw [List.getElem?_eq_getElem (by omega)]; simp; omega
  calc (M5 S).card
      ≤ (M5Left S ∪ M5Right S).card := Finset.card_le_card hsub
    _ ≤ (M5Left S).card + (M5Right S).card := Finset.card_union_le _ _
    _ ≤ rleSize S + rleSize S := Nat.add_le_add (card_M5Left_le S) (card_M5Right_le S)
    _ = 2 * rleSize S := by omega

end Lemma4

end Papers.arxiv_2202_13591
