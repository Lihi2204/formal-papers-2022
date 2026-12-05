module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Émilie Charlier, Célia Cisternino, Manon
   Stipulanti, "A full characterization of Bertrand numeration systems", arXiv:2202.04938,
   https://arxiv.org/abs/2202.04938. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.Words.Bifix
public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Combinatorics.Words.PrefixOrder
public import PaperLib.Dynamics.IntervalMap.CantorAdmissibility
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Lexicographic Word Orders, Greedy $\beta$-Expansions, and Quasi-Greedy Expansions

Formalizes the paper's same-length word lexicographic orders (via `List.Lex` and
`List.WordLexLe`), bridges between `Pi.Lex` (`toLex`), `SymbolicDynamics.FullShift.shift`, and
`List.infPrefix`, Bertrand's strict shift construction (`\label{Lem : Bertrand}`), greedy
$\beta$-expansions $d_\beta(x)$ and quasi-greedy expansions $d_\beta^*(1)$ (specialized from
`PaperLib.Dynamics.IntervalMap.{CantorRealBase, CantorAdmissibility}` to constant base
`fun _ : ℕ ↦ β`), Parry and simple Parry numbers (via `Numeration.IsFiniteSeq` and
`InfiniteWord.IsEventuallyPeriodicOneSided`), and the left-limit characterization
$d_\beta^*(1) = \lim_{x \to 1^-} d_\beta(x)$.

## Main declarations

- `wordLexLt`, `wordLexLe`: strict and weak lexicographic orders on same-length `List α`, built on
  `List.Lex` and `List.WordLexLe`.
- `toLex_lt_iff`, `toLex_lt_iff_exists_prefix`, `toLex_le_iff_forall_prefix`,
  `toLex_zeroPad_le_of_wordLexLe`: prefix-order bridges for `Pi.Lex` (`toLex`) and
  `SymbolicDynamics.FullShift.shift`.
- `bertrandSeq`, `lem_bertrand`: Bertrand's sequence satisfying $\sigma^i(d) <_{\mathrm{lex}} d$
  for $i \ge 1$ (`\label{Lem : Bertrand}`).
- `IsBetaRepresentation`, `betaRemainder`, `betaExpansion`: constant-base specializations of
  `Numeration.{IsCantorRep, greedyRem, greedyDigit}` and their core properties.
- `IsSimpleParry`, `IsParry`, `quasiGreedyRemainder`, `quasiGreedyBetaExpansion`,
  `tendsto_betaExpansion_nhdsWithin_Iio_one`, `bertrandSeq_quasiGreedyBetaExpansion`: Parry
  numbers, constant-base specialization of `Numeration.{quasiGreedyRem, quasiGreedyOne}`,
  left-limit characterization of $d_\beta^*(1)$, and recovery of $d_\beta(1)$.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2202.04938`):
- Section 1: `IsBetaRepresentation`, `betaRemainder`, `betaExpansion`, `quasiGreedyBetaExpansion`,
  `tendsto_betaExpansion_nhdsWithin_Iio_one`, `IsSimpleParry`, `IsParry`.
- Section 2 (`\label{Sec : Preli}`): `wordLexLt`, `wordLexLe`, `toLex` and `shift` bridges.
- Section 3 (`\label{Lem : Bertrand}`): `bertrandSeq`, `lem_bertrand`, and quasi-greedy identities.

-/

public section

namespace Papers.arxiv_2202_04938

open SymbolicDynamics.FullShift

private lemma exists_first_diff {α : Type*} {f g : ℕ → α} (h : f ≠ g) :
    ∃ i : ℕ, (∀ j < i, f j = g j) ∧ f i ≠ g i := by
  classical
  have hex := Function.ne_iff.mp h
  exact ⟨Nat.find hex, fun j hj ↦ not_not.mp (Nat.find_min hex hj), Nat.find_spec hex⟩

section FiniteWordLexOrder

variable {α : Type*}

/-- Strict lexicographic order on same-length finite words over `(α, <)` (`paper.tex:127`),
defined via Mathlib's `List.Lex`. -/
def wordLexLt [LT α] (u v : List α) : Prop :=
  u.length = v.length ∧ List.Lex (· < ·) u v

/-- Definitional equation for `wordLexLt`. -/
lemma wordLexLt_def [LT α] (u v : List α) :
    wordLexLt u v = (u.length = v.length ∧ List.Lex (· < ·) u v) := by rfl

/-- Characterization of `wordLexLt`. -/
@[simp] lemma wordLexLt_iff [LT α] {u v : List α} :
    wordLexLt u v ↔ u.length = v.length ∧ List.Lex (· < ·) u v := by rfl

/-- Weak lexicographic order on same-length finite words over `(α, <)` (`paper.tex:127`),
defined via `List.WordLexLe`. -/
def wordLexLe [LT α] (u v : List α) : Prop :=
  u.length = v.length ∧ List.WordLexLe u v

/-- Definitional equation for `wordLexLe`. -/
lemma wordLexLe_def [LT α] (u v : List α) :
    wordLexLe u v = (u.length = v.length ∧ List.WordLexLe u v) := by rfl

/-- `wordLexLe u v` holds iff `u = v` or `wordLexLt u v`. -/
lemma wordLexLe_iff [LT α] {u v : List α} : wordLexLe u v ↔ u = v ∨ wordLexLt u v := by
  rw [wordLexLe_def, wordLexLt_def, List.wordLexLe_iff]
  exact ⟨fun ⟨hl, h⟩ ↦ h.elim Or.inl (fun hlt ↦ Or.inr ⟨hl, hlt⟩),
    fun h ↦ h.elim (fun heq ↦ ⟨heq ▸ rfl, Or.inl heq⟩) (fun ⟨hl, hlt⟩ ↦ ⟨hl, Or.inr hlt⟩)⟩

/-- Equal lengths from `wordLexLt`. -/
lemma wordLexLt.length_eq [LT α] {u v : List α} (h : wordLexLt u v) : u.length = v.length := h.1

/-- Equal lengths from `wordLexLe`. -/
lemma wordLexLe.length_eq [LT α] {u v : List α} (h : wordLexLe u v) : u.length = v.length := h.1

/-- Strict implies weak same-length lexicographic order. -/
lemma wordLexLt.le [LT α] {u v : List α} (h : wordLexLt u v) : wordLexLe u v :=
  wordLexLe_iff.mpr (Or.inr h)

/-- Reflexivity of `wordLexLe`. -/
@[simp] lemma wordLexLe_refl [LT α] (u : List α) : wordLexLe u u := wordLexLe_iff.mpr (Or.inl rfl)

/-- No word is strictly less than or strictly greater than `[]` in `wordLexLt`. -/
lemma not_wordLexLt_nil_left [LT α] (v : List α) : ¬ wordLexLt [] v := by
  rintro ⟨hl, hlex⟩; cases v with | nil => cases hlex | cons _ _ => simp at hl

/-- No word is strictly less than `[]` in `wordLexLt`. -/
lemma not_wordLexLt_nil_right [LT α] (u : List α) : ¬ wordLexLt u [] := by
  rintro ⟨hl, hlex⟩; cases u with | nil => cases hlex | cons _ _ => simp at hl

/-- `wordLexLt` on cons-lists. -/
lemma wordLexLt_cons_cons_iff [LT α] {a b : α} {u v : List α} :
    wordLexLt (a :: u) (b :: v) ↔
      u.length = v.length ∧ (a < b ∨ (a = b ∧ wordLexLt u v)) := by
  rw [wordLexLt_def, wordLexLt_def, List.length_cons, List.length_cons, Nat.succ_inj]
  constructor
  · rintro ⟨hl, hlex⟩
    cases hlex with
    | rel hab => exact ⟨hl, Or.inl hab⟩
    | cons htail => exact ⟨hl, Or.inr ⟨rfl, hl, htail⟩⟩
  · rintro ⟨hl, hab | ⟨rfl, _, htail⟩⟩
    · exact ⟨hl, List.Lex.rel hab⟩
    · exact ⟨hl, List.Lex.cons htail⟩

/-- `wordLexLe` on cons-lists. -/
lemma wordLexLe_cons_cons_iff [LT α] {a b : α} {u v : List α} :
    wordLexLe (a :: u) (b :: v) ↔
      u.length = v.length ∧ (a < b ∨ (a = b ∧ wordLexLe u v)) := by
  rw [wordLexLe_iff, wordLexLt_cons_cons_iff, wordLexLe_iff, List.cons.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨hl, hab | ⟨rfl, hlt⟩⟩)
    · exact ⟨rfl, Or.inr ⟨rfl, Or.inl rfl⟩⟩
    · exact ⟨hl, Or.inl hab⟩
    · exact ⟨hl, Or.inr ⟨rfl, Or.inr hlt⟩⟩
  · rintro ⟨hl, hab | ⟨rfl, rfl | hlt⟩⟩
    · exact Or.inr ⟨hl, Or.inl hab⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hl, Or.inr ⟨rfl, hlt⟩⟩

/-- Elementwise characterization of `wordLexLt`. -/
lemma wordLexLt_iff_exists_getElem [LT α] {u v : List α} :
    wordLexLt u v ↔ u.length = v.length ∧ ∃ (i : ℕ) (hi : i < u.length) (hi' : i < v.length),
      (∀ (j : ℕ) (hj : j < i), u[j]'(hj.trans hi) = v[j]'(hj.trans hi')) ∧ u[i] < v[i] := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => simp
    | cons _ _ => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      rw [wordLexLt_cons_cons_iff, ih]
      constructor
      · rintro ⟨hl, hab | ⟨rfl, _, i, hi, hi', hpre, hlt⟩⟩
        · exact ⟨by simpa using hl, 0, Nat.succ_pos _, Nat.succ_pos _,
            fun _ hj ↦ absurd hj (Nat.not_lt_zero _), hab⟩
        · refine ⟨by simpa using hl, i + 1, Nat.succ_lt_succ hi, Nat.succ_lt_succ hi',
            fun j hj ↦ ?_, hlt⟩
          cases j with | zero => rfl | succ j => exact hpre j (Nat.lt_of_succ_lt_succ hj)
      · rintro ⟨hl, i, hi, hi', hpre, hlt⟩
        have hl' : u.length = v.length := by simpa using hl
        cases i with
        | zero => exact ⟨hl', Or.inl hlt⟩
        | succ i =>
          exact ⟨hl', Or.inr ⟨hpre 0 (Nat.succ_pos i), hl', i, Nat.lt_of_succ_lt_succ hi,
            Nat.lt_of_succ_lt_succ hi',
            fun j hj ↦ hpre (j + 1) (Nat.succ_lt_succ hj), hlt⟩⟩

/-- Left-concatenation preserves `wordLexLt`. -/
lemma wordLexLt_append_left [LT α] (w : List α) {u v : List α} (h : wordLexLt u v) :
    wordLexLt (w ++ u) (w ++ v) := by
  induction w with
  | nil => exact h
  | cons x w ih => exact wordLexLt_cons_cons_iff.mpr ⟨by simp [h.length_eq], Or.inr ⟨rfl, ih⟩⟩

/-- Left-concatenation preserves `wordLexLe`. -/
lemma wordLexLe_append_left [LT α] (w : List α) {u v : List α} (h : wordLexLe u v) :
    wordLexLe (w ++ u) (w ++ v) :=
  (wordLexLe_iff.mp h).elim (fun heq ↦ heq ▸ wordLexLe_refl _)
    fun hlt ↦ (wordLexLt_append_left w hlt).le

/-- Right-concatenation with equal-length suffixes preserves `wordLexLt`. -/
lemma wordLexLt_append_right [LT α] {u v w₁ w₂ : List α}
    (h : wordLexLt u v) (hw : w₁.length = w₂.length) : wordLexLt (u ++ w₁) (v ++ w₂) := by
  rcases wordLexLt_iff_exists_getElem.mp h with ⟨hlen, i, hi, hi', hpre, hlt⟩
  refine wordLexLt_iff_exists_getElem.mpr ⟨by simp [hlen, hw], i, by simp [Nat.lt_add_right _ hi],
    by simp [Nat.lt_add_right _ hi'], fun j hj ↦ ?_, ?_⟩
  · simpa only [List.getElem_append_left (hj.trans hi), List.getElem_append_left (hj.trans hi')]
      using hpre j hj
  · simpa only [List.getElem_append_left hi, List.getElem_append_left hi'] using hlt

/-- Right-concatenation with the same suffix preserves `wordLexLe`. -/
lemma wordLexLe_append_right [LT α] {u v : List α} (w : List α) (h : wordLexLe u v) :
    wordLexLe (u ++ w) (v ++ w) :=
  (wordLexLe_iff.mp h).elim (fun heq ↦ heq ▸ wordLexLe_refl _)
    fun hlt ↦ (wordLexLt_append_right hlt rfl).le

/-- Taking prefixes of the same length preserves `wordLexLe`. -/
lemma wordLexLe_take [LT α] {u v : List α} (h : wordLexLe u v) (n : ℕ) :
    wordLexLe (u.take n) (v.take n) := by
  rcases wordLexLe_iff.mp h with rfl | hlt
  · exact wordLexLe_refl _
  · rcases wordLexLt_iff_exists_getElem.mp hlt with ⟨hlen, i, hi, hi', hpre, hilt⟩
    by_cases hin : i < n
    · refine (wordLexLt_iff_exists_getElem.mpr ⟨by simp [hlen], i, by simp [hi, hin],
        by simp [hi', hin], fun j hj ↦ by simp [hpre j hj], by simp [hilt]⟩).le
    · refine wordLexLe_iff.mpr (Or.inl (List.ext_getElem (by simp [hlen]) fun j hj _ ↦ ?_))
      simp only [List.length_take, lt_min_iff] at hj
      simpa only [List.getElem_take] using hpre j (lt_of_lt_of_le hj.1 (not_lt.mp hin))

/-- Irreflexivity of `wordLexLt`. -/
lemma wordLexLt_irrefl [Preorder α] (u : List α) : ¬ wordLexLt u u := fun h ↦ by
  rcases wordLexLt_iff_exists_getElem.mp h with ⟨_, _, _, _, _, hlt⟩
  exact lt_irrefl _ hlt

/-- Transitivity of `wordLexLe`. -/
lemma wordLexLe_trans [Preorder α] {u v w : List α}
    (h1 : wordLexLe u v) (h2 : wordLexLe v w) : wordLexLe u w :=
  ⟨h1.1.trans h2.1, List.wordLexLe_trans h1.2 h2.2⟩

/-- Antisymmetry of `wordLexLe`. -/
lemma wordLexLe_antisymm [Preorder α] {u v : List α}
    (h1 : wordLexLe u v) (h2 : wordLexLe v u) : u = v :=
  List.wordLexLe_antisymm h1.2 h2.2

/-- Transitivity of `wordLexLt`. -/
lemma wordLexLt_trans [Preorder α] {u v w : List α}
    (h1 : wordLexLt u v) (h2 : wordLexLt v w) : wordLexLt u w := by
  have hle := wordLexLe_trans h1.le h2.le
  refine (wordLexLe_iff.mp hle).resolve_left fun heq ↦ ?_
  subst heq
  exact wordLexLt_irrefl u ((wordLexLe_antisymm h1.le h2.le) ▸ h1)

/-- Trichotomy / negation for `wordLexLe` on equal-length words over a linear order. -/
lemma not_wordLexLe_iff_wordLexLt [LinearOrder α] {u v : List α} (hlen : u.length = v.length) :
    ¬ wordLexLe u v ↔ wordLexLt v u := by
  refine ⟨fun hnot ↦ ?_, fun hlt hle ↦ wordLexLt_irrefl _ (wordLexLt_trans hlt ?_)⟩
  · have htot : List.WordLexLe u v ∨ List.WordLexLe v u := total_of List.WordLexLe u v
    rcases htot with huv | hvu
    · exact absurd ⟨hlen, huv⟩ hnot
    · rcases List.wordLexLe_iff.mp hvu with rfl | hlt
      · exact absurd (wordLexLe_refl _) hnot
      · exact ⟨hlen.symm, hlt⟩
  · rcases wordLexLe_iff.mp hle with rfl | hlt'
    · exact absurd hlt (wordLexLt_irrefl _)
    · exact hlt'

/-- Left prefixes of equal length inherit `wordLexLe` from concatenated words. -/
lemma wordLexLe_of_append_left [LinearOrder α] {u v s t : List α}
    (hlen : u.length = v.length) (h : wordLexLe (u ++ s) (v ++ t)) : wordLexLe u v := by
  have hst : s.length = t.length := by
    have := h.length_eq; simp only [List.length_append] at this; omega
  by_contra hnot
  have hgt := (not_wordLexLe_iff_wordLexLt hlen).mp hnot
  have hgt' := wordLexLt_append_right hgt hst.symm
  exact (not_wordLexLe_iff_wordLexLt h.length_eq).mpr hgt' h

/-- Appending `0` on the left vs an arbitrary digit `c` on the right preserves `wordLexLe` over `ℕ`.
-/
lemma wordLexLe_append_zero_iff {u v : List ℕ} {c : ℕ} (hlen : u.length = v.length) :
    wordLexLe (u ++ [0]) (v ++ [c]) ↔ wordLexLe u v := by
  refine ⟨wordLexLe_of_append_left hlen, fun h ↦ ?_⟩
  rcases wordLexLe_iff.mp h with rfl | hlt
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact wordLexLe_refl _
    · have h0c : wordLexLt [0] [c] := ⟨rfl, List.Lex.rel (a₁ := 0) (a₂ := c) hc⟩
      exact (wordLexLt_append_left u h0c).le
  · exact (wordLexLt_append_right (w₁ := [0]) (w₂ := [c]) hlt rfl).le

end FiniteWordLexOrder

section InfiniteWordLexAndShift

variable {α : Type*}

/-- `List.infPrefix (shift i w) n = List.infSlice w i n`. -/
lemma infPrefix_shift (w : ℕ → α) (i n : ℕ) :
    List.infPrefix (shift i w) n = List.infSlice w i n := by
  rw [← List.infSlice_zero_left]
  exact List.ext_getElem (by simp) fun j hj _ ↦ by
    rw [List.length_infSlice] at hj; simp [shift_apply]

/-- Elementwise characterization of `toLex u < toLex v` on `ℕ → α`. -/
lemma toLex_lt_iff [LT α] {u v : ℕ → α} :
    toLex u < toLex v ↔ ∃ i : ℕ, (∀ j < i, u j = v j) ∧ u i < v i := by rfl

/-- `toLex u < toLex v` holds iff some finite prefix satisfies `wordLexLt`. -/
lemma toLex_lt_iff_exists_prefix [LT α] {u v : ℕ → α} :
    toLex u < toLex v ↔ ∃ n : ℕ, wordLexLt (List.infPrefix u n) (List.infPrefix v n) := by
  rw [toLex_lt_iff]
  constructor
  · rintro ⟨i, hpre, hlt⟩
    refine ⟨i + 1, wordLexLt_iff_exists_getElem.mpr ⟨by simp, i, by simp, by simp,
      fun j hj ↦ ?_, by simpa only [List.getElem_infPrefix] using hlt⟩⟩
    simpa only [List.getElem_infPrefix] using hpre j hj
  · rintro ⟨n, h⟩
    rcases wordLexLt_iff_exists_getElem.mp h with ⟨_, i, hi, _, hpre, hlt⟩
    rw [List.length_infPrefix] at hi
    refine ⟨i, fun j hj ↦ ?_, by simpa only [List.getElem_infPrefix] using hlt⟩
    simpa only [List.getElem_infPrefix] using hpre j hj

/-- `toLex u ≤ toLex v` holds iff every finite prefix satisfies `wordLexLe`. -/
lemma toLex_le_iff_forall_prefix [LinearOrder α] {u v : ℕ → α} :
    toLex u ≤ toLex v ↔ ∀ n : ℕ, wordLexLe (List.infPrefix u n) (List.infPrefix v n) := by
  constructor
  · intro hle n
    rcases eq_or_lt_of_le hle with heq | hlt'
    · rw [toLex.injective heq]; exact wordLexLe_refl _
    · obtain ⟨i, hpre, hlt⟩ := toLex_lt_iff.mp hlt'
      by_cases hin : i < n
      · exact (wordLexLt_iff_exists_getElem.mpr ⟨by simp, i, by simp [hin], by simp [hin],
          fun j hj ↦ by simpa only [List.getElem_infPrefix] using hpre j hj,
          by simpa only [List.getElem_infPrefix] using hlt⟩).le
      · exact wordLexLe_iff.mpr (Or.inl (List.ext_getElem (by simp) fun j hj _ ↦ by
          rw [List.length_infPrefix] at hj
          simpa only [List.getElem_infPrefix] using hpre j (lt_of_lt_of_le hj (not_lt.mp hin))))
  · intro hall
    by_contra hnot
    obtain ⟨i, hpre, hlt⟩ := toLex_lt_iff.mp (lt_of_not_ge hnot)
    have hgt : wordLexLt (List.infPrefix v (i + 1)) (List.infPrefix u (i + 1)) :=
      wordLexLt_iff_exists_getElem.mpr ⟨by simp, i, by simp, by simp,
        fun j hj ↦ by simpa only [List.getElem_infPrefix] using hpre j hj,
        by simpa only [List.getElem_infPrefix] using hlt⟩
    exact (not_wordLexLe_iff_wordLexLt (by simp)).mpr hgt (hall (i + 1))

/-- If two infinite words agree on their length-`n` prefix and their `n`-shifts satisfy `≤`,
then the words satisfy `toLex u ≤ toLex v`. -/
lemma toLex_le_of_infPrefix_eq [LinearOrder α] {u v : ℕ → α} {n : ℕ}
    (hpre : List.infPrefix u n = List.infPrefix v n)
    (htail : toLex (shift n u) ≤ toLex (shift n v)) : toLex u ≤ toLex v := by
  have hpre' : ∀ j < n, u j = v j := fun j hj ↦ by
    have hget := congrArg (fun l : List α ↦ l[j]?) hpre
    simpa [List.getElem?_infPrefix, hj] using hget
  rcases eq_or_lt_of_le htail with heq | hlt'
  · have hfn := toLex.injective heq
    have huv : u = v := funext fun j ↦ by
      by_cases hj : j < n
      · exact hpre' j hj
      · have h := congrFun hfn (j - n)
        simpa [shift_apply, Nat.add_sub_cancel' (not_lt.mp hj)] using h
    rw [huv]
  · obtain ⟨k, hkeq, hklt⟩ := toLex_lt_iff.mp hlt'
    refine le_of_lt (toLex_lt_iff.mpr ⟨n + k, fun j hj ↦ ?_, by simpa [shift_apply] using hklt⟩)
    by_cases hjn : j < n
    · exact hpre' j hjn
    · have h := hkeq (j - n) (by omega)
      simpa [shift_apply, Nat.add_sub_cancel' (not_lt.mp hjn)] using h

/-- Right-padding a finite word `w : List ℕ` with `0^ω`. -/
def zeroPad (w : List ℕ) : ℕ → ℕ := fun i ↦ if h : i < w.length then w[i] else 0

/-- Definitional equation for `zeroPad`. -/
lemma zeroPad_def (w : List ℕ) :
    zeroPad w = fun i ↦ if h : i < w.length then w[i] else 0 := by rfl

/-- Evaluation of `zeroPad w` at index `i`. -/
@[simp] lemma zeroPad_apply (w : List ℕ) (i : ℕ) :
    zeroPad w i = if h : i < w.length then w[i] else 0 := by rfl

/-- Prefix of `zeroPad w` of length `w.length` recovers `w`. -/
@[simp] lemma infPrefix_zeroPad (w : List ℕ) : List.infPrefix (zeroPad w) w.length = w :=
  List.ext_getElem (by simp) fun j hj _ ↦ by rw [List.length_infPrefix] at hj; simp [hj]

/-- Shifting `zeroPad w` by `i` yields `zeroPad (w.drop i)`. -/
lemma shift_zeroPad (w : List ℕ) (i : ℕ) : shift i (zeroPad w) = zeroPad (w.drop i) := by
  ext k; simp only [shift_apply, zeroPad_apply, List.length_drop]
  by_cases h : k < w.length - i
  · have hik : i + k < w.length := by omega
    simp [h, hik]
  · have hik : ¬ i + k < w.length := by omega
    simp [h, hik]

/-- If `wordLexLe w (List.infPrefix a w.length)`, then `toLex (zeroPad w) ≤ toLex a`. -/
lemma toLex_zeroPad_le_of_wordLexLe {w : List ℕ} {a : ℕ → ℕ}
    (h : wordLexLe w (List.infPrefix a w.length)) : toLex (zeroPad w) ≤ toLex a := by
  rcases wordLexLe_iff.mp h with heq | hlt
  · refine toLex_le_of_infPrefix_eq (n := w.length) (by rw [infPrefix_zeroPad]; exact heq) ?_
    rw [shift_zeroPad, List.drop_length]
    by_cases h0 : zeroPad [] = shift w.length a
    · rw [h0]
    · obtain ⟨k, hpre, hne⟩ := exists_first_diff h0
      refine le_of_lt (toLex_lt_iff.mpr ⟨k, hpre, ?_⟩)
      simp only [zeroPad_apply, List.length_nil, Nat.not_lt_zero, ↓reduceDIte] at hne ⊢
      exact Nat.pos_of_ne_zero (Ne.symm hne)
  · exact le_of_lt (toLex_lt_iff_exists_prefix.mpr ⟨w.length, by rwa [infPrefix_zeroPad]⟩)

end InfiniteWordLexAndShift

section PeriodicityAndBertrand

/-- Bertrand modification of `a : ℕ → ℕ`: `a` if not purely periodic, else
`a 0, ..., a (n - 2), a (n - 1) + 1, 0^ω` for its minimal positive period `n`. -/
noncomputable def bertrandSeq (a : ℕ → ℕ) : ℕ → ℕ :=
  @dite (ℕ → ℕ) (InfiniteWord.IsPeriodicOneSided a) (Classical.propDecidable _)
    (fun h ↦ let n := @Nat.find _ (Classical.decPred _) h
      fun k ↦ if k < n - 1 then a k else if k = n - 1 then a k + 1 else 0)
    (fun _ ↦ a)

/-- Definitional equation for `bertrandSeq`. -/
lemma bertrandSeq_def (a : ℕ → ℕ) : bertrandSeq a =
    @dite (ℕ → ℕ) (InfiniteWord.IsPeriodicOneSided a) (Classical.propDecidable _)
      (fun h ↦ let n := @Nat.find _ (Classical.decPred _) h
        fun k ↦ if k < n - 1 then a k else if k = n - 1 then a k + 1 else 0)
      (fun _ ↦ a) := by rfl

/-- Evaluation of `bertrandSeq` when `a` is not purely periodic. -/
lemma bertrandSeq_of_not_isPeriodicOneSided {a : ℕ → ℕ}
    (h : ¬ InfiniteWord.IsPeriodicOneSided a) : bertrandSeq a = a := by
  rw [bertrandSeq_def, dite_eq_right (fun hper ↦ absurd hper h)]

/-- Evaluation of `bertrandSeq` when `a` is purely periodic with minimal positive period `n`. -/
lemma bertrandSeq_of_isPeriodicOneSided {a : ℕ → ℕ}
    {n : ℕ} (hn1 : 1 ≤ n) (hn2 : ∀ k : ℕ, a (k + n) = a k)
    (hmin : ∀ m : ℕ, 1 ≤ m → (∀ k : ℕ, a (k + m) = a k) → n ≤ m) :
    bertrandSeq a = fun k ↦ if k < n - 1 then a k else if k = n - 1 then a k + 1 else 0 := by
  classical
  have hper : InfiniteWord.IsPeriodicOneSided a := ⟨n, hn1, hn2⟩
  have hfind : @Nat.find _ (Classical.decPred _) hper = n := by
    refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) hper _ ⟨hn1, hn2⟩) ?_
    have hsp := @Nat.find_spec _ (Classical.decPred _) hper
    exact hmin _ hsp.1 hsp.2
  rw [bertrandSeq_def, dite_eq_left hper]; dsimp only; rw [hfind]

/-- `bertrandSeq a` agrees with `a` strictly before `n - 1`. -/
lemma bertrandSeq_apply_lt {a : ℕ → ℕ} {n k : ℕ} (hn1 : 1 ≤ n) (hn2 : ∀ j, a (j + n) = a j)
    (hmin : ∀ m, 1 ≤ m → (∀ j, a (j + m) = a j) → n ≤ m) (hk : k < n - 1) :
    bertrandSeq a k = a k := by
  rw [bertrandSeq_of_isPeriodicOneSided hn1 hn2 hmin]; simp [hk]

/-- `bertrandSeq a` increments position `n - 1` by `1`. -/
lemma bertrandSeq_apply_sub_one {a : ℕ → ℕ} {n : ℕ} (hn1 : 1 ≤ n) (hn2 : ∀ j, a (j + n) = a j)
    (hmin : ∀ m, 1 ≤ m → (∀ j, a (j + m) = a j) → n ≤ m) :
    bertrandSeq a (n - 1) = a (n - 1) + 1 := by
  rw [bertrandSeq_of_isPeriodicOneSided hn1 hn2 hmin]; simp

/-- `bertrandSeq a` vanishes from index `n` onward. -/
lemma bertrandSeq_apply_ge {a : ℕ → ℕ} {n k : ℕ} (hn1 : 1 ≤ n) (hn2 : ∀ j, a (j + n) = a j)
    (hmin : ∀ m, 1 ≤ m → (∀ j, a (j + m) = a j) → n ≤ m) (hk : n ≤ k) :
    bertrandSeq a k = 0 := by
  rw [bertrandSeq_of_isPeriodicOneSided hn1 hn2 hmin]
  have h1 : ¬ k < n - 1 := by omega
  have h2 : k ≠ n - 1 := by omega
  simp [h1, h2]

private lemma shift_zero_tail_lt {d : ℕ → ℕ} {i n : ℕ} (hi : 1 ≤ i)
    (hdpos : 0 < d (n - 1)) (hzero : ∀ k, n ≤ i + k → d (i + k) = 0)
    (hstart : n ≤ i ∨ List.infPrefix d (n - i) = List.infPrefix (shift i d) (n - i)) :
    toLex (shift i d) < toLex d := by
  have hne_fn : shift i d ≠ d := fun h ↦ by
    have h0 := congrFun h (n - 1)
    rw [shift_apply, hzero (n - 1) (by omega)] at h0; omega
  obtain ⟨k, hpre, hne⟩ := exists_first_diff hne_fn
  have hnik : n ≤ i + k := by
    rcases hstart with hin | heq
    · omega
    · by_contra hlt
      have hget := congrArg (fun l : List ℕ ↦ l[k]?) heq
      simp only [List.getElem?_infPrefix, show k < n - i by omega, ↓reduceIte,
        Option.some.injEq] at hget
      exact hne hget.symm
  have hk0 : shift i d k = 0 := by rw [shift_apply, hzero k hnik]
  refine toLex_lt_iff.mpr ⟨k, hpre, ?_⟩
  rw [hk0]; exact Nat.pos_of_ne_zero fun h0 ↦ hne (hk0.trans h0.symm)

/-- Bertrand's lemma (`\label{Lem : Bertrand}`): if `toLex (shift i a) ≤ toLex a` for all
`i ≥ 1`, then `toLex (shift i (bertrandSeq a)) < toLex (bertrandSeq a)` for all `i ≥ 1`. -/
theorem lem_bertrand {a : ℕ → ℕ} (ha : ∀ i ≥ 1, toLex (shift i a) ≤ toLex a) :
    ∀ i ≥ 1, toLex (shift i (bertrandSeq a)) < toLex (bertrandSeq a) := by
  by_cases hper : InfiniteWord.IsPeriodicOneSided a
  · classical
    let n := Nat.find hper
    have hn1 : 1 ≤ n := (Nat.find_spec hper).1
    have hn2 : ∀ k, a (k + n) = a k := (Nat.find_spec hper).2
    have hmin : ∀ m, 1 ≤ m → (∀ k, a (k + m) = a k) → n ≤ m :=
      fun m hm1 hm2 ↦ Nat.find_min' hper ⟨hm1, hm2⟩
    set d := bertrandSeq a
    have hdpos : 0 < d (n - 1) := by
      change 0 < bertrandSeq a (n - 1)
      rw [bertrandSeq_apply_sub_one hn1 hn2 hmin]; omega
    have hzero : ∀ {i k : ℕ}, n ≤ i + k → d (i + k) = 0 := bertrandSeq_apply_ge hn1 hn2 hmin
    have hd_j : ∀ m < n - 1, d m = a m := fun m hm ↦ bertrandSeq_apply_lt hn1 hn2 hmin hm
    intro i hi
    by_cases hin : n ≤ i
    · exact shift_zero_tail_lt hi hdpos (fun _ ↦ hzero) (Or.inl hin)
    · by_contra hnot
      have hle : toLex d ≤ toLex (shift i d) := not_lt.mp hnot
      have hpre_ne : List.infPrefix d (n - i) ≠ List.infPrefix (shift i d) (n - i) :=
        fun heq ↦ hnot (shift_zero_tail_lt hi hdpos (fun _ ↦ hzero) (Or.inr heq))
      have hpre_lt :=
        (wordLexLe_iff.mp ((toLex_le_iff_forall_prefix.mp hle) (n - i))).resolve_left hpre_ne
      rcases wordLexLt_iff_exists_getElem.mp hpre_lt with ⟨_, j, hj, _, hjeq, hjlt⟩
      rw [List.length_infPrefix] at hj; simp only [List.getElem_infPrefix] at hjeq hjlt
      by_cases hj_lt : j < n - i - 1
      · have hlt_a : toLex a < toLex (shift i a) := by
          refine toLex_lt_iff.mpr ⟨j, fun m hm ↦ ?_, ?_⟩
          · rw [shift_apply, ← hd_j m (by omega), ← hd_j (i + m) (by omega)]
            simpa only [shift_apply] using hjeq m hm
          · rw [shift_apply, ← hd_j j (by omega), ← hd_j (i + j) (by omega)]
            simpa only [shift_apply] using hjlt
        exact not_le_of_gt hlt_a (ha i hi)
      · have hj_eq : j = n - i - 1 := by omega
        have hle_last : a (n - i - 1) ≤ a (n - 1) := by
          have h1 : d (n - i - 1) = a (n - i - 1) := hd_j (n - i - 1) (by omega)
          have h2 : d (i + (n - i - 1)) = a (n - 1) + 1 := by
            rw [show i + (n - i - 1) = n - 1 by omega]; exact bertrandSeq_apply_sub_one hn1 hn2 hmin
          have hlt' : d (n - i - 1) < d (i + (n - i - 1)) := by
            simpa only [hj_eq, shift_apply] using hjlt
          omega
        have h_all_eq : List.infPrefix (shift i a) (n - i) = List.infPrefix a (n - i) := by
          have h_rev : wordLexLe (List.infPrefix a (n - i))
              (List.infPrefix (shift i a) (n - i)) := by
            rcases eq_or_lt_of_le hle_last with hlast | hlast
            · refine wordLexLe_iff.mpr (Or.inl (List.ext_getElem (by simp) fun m hm₁ _ ↦ ?_))
              rw [List.length_infPrefix] at hm₁; simp only [List.getElem_infPrefix, shift_apply]
              by_cases hm_lt : m < n - i - 1
              · have hmeq : d m = d (i + m) := by
                  simpa only [shift_apply] using hjeq m (hj_eq ▸ hm_lt)
                rw [← hd_j m (by omega), ← hd_j (i + m) (by omega), hmeq]
              · have hm_eq : m = n - i - 1 := by omega
                subst hm_eq; rw [show i + (n - i - 1) = n - 1 by omega, hlast]
            · refine (wordLexLt_iff_exists_getElem.mpr ⟨by simp, n - i - 1,
                by simp [show n - i - 1 < n - i by omega],
                by simp [show n - i - 1 < n - i by omega], fun m hm ↦ ?_, ?_⟩).le
              · simp only [List.getElem_infPrefix, shift_apply]
                have hmeq : d m = d (i + m) := by
                  simpa only [shift_apply] using hjeq m (hj_eq ▸ hm)
                rw [← hd_j m (by omega), ← hd_j (i + m) (by omega), hmeq]
              · simp only [List.getElem_infPrefix, shift_apply,
                  show i + (n - i - 1) = n - 1 by omega]
                exact hlast
          exact wordLexLe_antisymm ((toLex_le_iff_forall_prefix.mp (ha i hi)) (n - i)) h_rev
        have hshift_le : toLex (shift (n - i) a) ≤ toLex (shift (n - i) (shift i a)) := by
          have hper_eq : shift (n - i) (shift i a) = a := by
            ext k; simp only [shift_apply, show i + (n - i + k) = k + n by omega]; exact hn2 k
          rw [hper_eq]; exact ha (n - i) (by omega)
        have hshift_eq := toLex.injective <|
          le_antisymm (ha i hi) (toLex_le_of_infPrefix_eq h_all_eq.symm hshift_le)
        exact absurd (hmin i hi fun k ↦ by simpa [Nat.add_comm] using congrFun hshift_eq k)
          (by omega)
  · rw [bertrandSeq_of_not_isPeriodicOneSided hper]
    intro i hi
    rcases eq_or_lt_of_le (ha i hi) with heq | hlt
    · have hfn := toLex.injective heq
      exact absurd ⟨i, hi, fun k ↦ by simpa [Nat.add_comm] using congrFun hfn k⟩ hper
    · exact hlt

end PeriodicityAndBertrand

section BetaExpansion

private lemma isCantorBase_const {β : ℝ} (hβ : 1 < β) : Numeration.IsCantorBase (fun _ : ℕ ↦ β) :=
  fun _ ↦ hβ

private lemma baseProd_const (β : ℝ) (n : ℕ) : Numeration.baseProd (fun _ : ℕ ↦ β) n = β ^ n := by
  rw [Numeration.baseProd_def, Finset.prod_const, Finset.card_range]

private lemma hasDivergentProd_const {β : ℝ} (hβ : 1 < β) :
    Numeration.HasDivergentProd (fun _ : ℕ ↦ β) := by
  rw [Numeration.hasDivergentProd_iff,
    show Numeration.baseProd (fun _ : ℕ ↦ β) = fun n ↦ β ^ n from funext (baseProd_const β)]
  exact tendsto_pow_atTop_atTop_of_one_lt hβ

/-- `a : ℕ → ℕ` is a `β`-representation of `x : ℝ` when `∑' i, a i / β ^ (i + 1) = x`,
specialized from `Numeration.IsCantorRep` to constant base `fun _ : ℕ ↦ β`. -/
def IsBetaRepresentation (β x : ℝ) (a : ℕ → ℕ) : Prop :=
  Numeration.IsCantorRep (fun _ : ℕ ↦ β) x a

/-- Definitional equation for `IsBetaRepresentation`. -/
lemma isBetaRepresentation_def (β x : ℝ) (a : ℕ → ℕ) :
    IsBetaRepresentation β x a = Numeration.IsCantorRep (fun _ : ℕ ↦ β) x a := by rfl

/-- Series characterization of `IsBetaRepresentation`. -/
@[simp] lemma isBetaRepresentation_iff {β x : ℝ} {a : ℕ → ℕ} :
    IsBetaRepresentation β x a ↔ HasSum (fun i : ℕ ↦ (a i : ℝ) / β ^ (i + 1)) x := by
  rw [isBetaRepresentation_def, Numeration.isCantorRep_iff]
  simp only [baseProd_const]

/-- Greedy `β`-expansion remainders `r_i(x)`, specialized from `Numeration.greedyRem`. -/
noncomputable def betaRemainder (β x : ℝ) : ℕ → ℝ :=
  Numeration.greedyRem (fun _ : ℕ ↦ β) x

/-- Definitional equation for `betaRemainder`. -/
lemma betaRemainder_def (β x : ℝ) :
    betaRemainder β x = Numeration.greedyRem (fun _ : ℕ ↦ β) x := by rfl

/-- Greedy `β`-expansion `d_β(x)`, specialized from `Numeration.greedyDigit`. -/
noncomputable def betaExpansion (β x : ℝ) : ℕ → ℕ :=
  Numeration.greedyDigit (fun _ : ℕ ↦ β) x

/-- Definitional equation for `betaExpansion`. -/
lemma betaExpansion_def (β x : ℝ) :
    betaExpansion β x = Numeration.greedyDigit (fun _ : ℕ ↦ β) x := by rfl

/-- Initial greedy remainder `r_0(x) = x`. -/
@[simp] lemma betaRemainder_zero (β x : ℝ) : betaRemainder β x 0 = x :=
  Numeration.greedyRem_zero (fun _ ↦ β) x

/-- Greedy digit `d_β(x)(i) = ⌊β * r_i(x)⌋₊`. -/
lemma betaExpansion_apply (β x : ℝ) (i : ℕ) :
    betaExpansion β x i = Nat.floor (β * betaRemainder β x i) :=
  Numeration.greedyDigit_def (fun _ ↦ β) x i

/-- Greedy remainder recurrence `r_{i+1}(x) = β * r_i(x) - d_β(x)(i)`. -/
lemma betaRemainder_succ (β x : ℝ) (i : ℕ) :
    betaRemainder β x (i + 1) = β * betaRemainder β x i - (betaExpansion β x i : ℝ) :=
  Numeration.greedyRem_succ (fun _ ↦ β) x i

/-- Remainders stay nonnegative when `0 ≤ β` and `0 ≤ x`. -/
lemma betaRemainder_nonneg {β x : ℝ} (hβ : 0 ≤ β) (hx : 0 ≤ x) (i : ℕ) :
    0 ≤ betaRemainder β x i := by
  induction i with
  | zero => simpa using hx
  | succ i ih =>
    rw [betaRemainder_succ, betaExpansion_apply]
    exact sub_nonneg.mpr (Nat.floor_le (mul_nonneg hβ ih))

/-- Remainders for `i ≥ 1` are strictly less than `1`. -/
lemma betaRemainder_lt_one_of_pos {β x : ℝ} {i : ℕ} (hi : 1 ≤ i) :
    betaRemainder β x i < 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact Numeration.greedyRem_succ_lt_one (fun _ ↦ β) x k

/-- Remainders stay strictly less than `1` when `x < 1`. -/
lemma betaRemainder_lt_one {β x : ℝ} (hx : x < 1) (i : ℕ) : betaRemainder β x i < 1 :=
  Numeration.greedyRem_lt_one (fun _ ↦ β) hx i

/-- Remainders stay at most `1` when `x ≤ 1`. -/
lemma betaRemainder_le_one {β x : ℝ} (hx : x ≤ 1) (i : ℕ) : betaRemainder β x i ≤ 1 := by
  cases i with
  | zero => simpa using hx
  | succ k => exact (betaRemainder_lt_one_of_pos (Nat.succ_pos k)).le

/-- Digits of `d_β(x)` lie in `{0, ..., ⌊β⌋}` for `0 ≤ β` and `x ≤ 1`. -/
lemma betaExpansion_le_floor {β x : ℝ} (hβ : 0 ≤ β) (hx : x ≤ 1) (i : ℕ) :
    betaExpansion β x i ≤ Nat.floor β := by
  rw [betaExpansion_apply]
  exact Nat.floor_mono (mul_le_of_le_one_right hβ (betaRemainder_le_one hx i))

/-- Leading digit of `d_β(1)` is `⌊β⌋₊`. -/
lemma betaExpansion_one_zero_eq_floor (β : ℝ) : betaExpansion β 1 0 = Nat.floor β := by
  rw [betaExpansion_apply, betaRemainder_zero, mul_one]

/-- Leading digit of `d_β(1)` is at least `1` when `1 < β`. -/
lemma betaExpansion_one_zero_pos {β : ℝ} (hβ : 1 < β) : 1 ≤ betaExpansion β 1 0 :=
  Numeration.one_le_greedyDigit_one_zero (isCantorBase_const hβ)

/-- Shifting `betaRemainder` by `k` starts from `betaRemainder β x k`. -/
lemma betaRemainder_add (β x : ℝ) (k i : ℕ) :
    betaRemainder β x (k + i) = betaRemainder β (betaRemainder β x k) i :=
  Numeration.greedyRem_add (fun _ ↦ β) x k i

/-- Shifting `betaExpansion` by `k` gives the expansion of `betaRemainder β x k`. -/
lemma shift_betaExpansion (β x : ℝ) (k : ℕ) :
    shift k (betaExpansion β x) = betaExpansion β (betaRemainder β x k) :=
  Numeration.shiftSeq_greedyDigit (fun _ ↦ β) x k

/-- `d_β(x)` is a `β`-representation of `x` for `1 < β` and `x ∈ [0, 1]`. -/
theorem isBetaRepresentation_betaExpansion {β x : ℝ} (hβ : 1 < β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    IsBetaRepresentation β x (betaExpansion β x) :=
  Numeration.isCantorRep_greedyDigit (isCantorBase_const hβ) (hasDivergentProd_const hβ) ⟨hx0, hx1⟩

/-- Series convergence `∑' i, d_β(x)(i) / β^{i+1} = x` for `1 < β` and `x ∈ [0, 1]`. -/
theorem betaExpansion_hasSum {β x : ℝ} (hβ : 1 < β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    HasSum (fun i : ℕ ↦ (betaExpansion β x i : ℝ) / β ^ (i + 1)) x :=
  isBetaRepresentation_iff.mp (isBetaRepresentation_betaExpansion hβ hx0 hx1)

/-- Tail series of `d_β(x)` from index `k` sums to `betaRemainder β x k`. -/
theorem betaExpansion_tail_hasSum {β x : ℝ} (hβ : 1 < β) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    HasSum (fun i : ℕ ↦ (betaExpansion β x (k + i) : ℝ) / β ^ (i + 1)) (betaRemainder β x k) := by
  have h := betaExpansion_hasSum hβ
    (betaRemainder_nonneg (zero_lt_one.trans hβ).le hx0 k) (betaRemainder_le_one hx1 k)
  simpa only [← shift_apply, ← shift_betaExpansion] using h

/-- Maximality of `d_β(x)`: any `β`-representation `a` of `x` satisfies `toLex a ≤ toLex (d_β(x))`.
-/
theorem betaExpansion_maximal {β x : ℝ} {a : ℕ → ℕ} (hβ : 1 < β)
    (ha : IsBetaRepresentation β x a) : toLex a ≤ toLex (betaExpansion β x) :=
  Numeration.toLex_le_greedyDigit_of_isCantorRep (isCantorBase_const hβ) ha

/-- Monotonicity of `x ↦ toLex (d_β(x))` on `ℝ` for `1 < β`. -/
theorem betaExpansion_mono {β : ℝ} (hβ : 1 < β) :
    Monotone (fun x : ℝ ↦ toLex (betaExpansion β x)) :=
  Numeration.monotone_toLex_greedyDigit (isCantorBase_const hβ)

/-- Strict monotonicity of `x ↦ toLex (d_β(x))` on `[0, 1]` for `1 < β`. -/
theorem betaExpansion_strictMono {β x y : ℝ} (hβ : 1 < β)
    (hx0 : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x < y) :
    toLex (betaExpansion β x) < toLex (betaExpansion β y) :=
  Numeration.strictMonoOn_toLex_greedyDigit (isCantorBase_const hβ) (hasDivergentProd_const hβ)
    ⟨hx0, hxy.le.trans hy1⟩ ⟨hx0.trans hxy.le, hy1⟩ hxy

/-- Every positive shift of `d_β(1)` is strictly less than `d_β(1)` (`1 < β`). -/
theorem toLex_shift_betaExpansion_one_lt {β : ℝ} (hβ : 1 < β) {k : ℕ} (hk : 1 ≤ k) :
    toLex (shift k (betaExpansion β 1)) < toLex (betaExpansion β 1) := by
  rw [shift_betaExpansion]
  exact betaExpansion_strictMono hβ
    (betaRemainder_nonneg (zero_lt_one.trans hβ).le zero_le_one k) le_rfl
    (betaRemainder_lt_one_of_pos hk)

/-- Every shift of `d_β(1)` is lexicographically at most `d_β(1)` (`1 < β`). -/
theorem toLex_shift_betaExpansion_one_le {β : ℝ} (hβ : 1 < β) (k : ℕ) :
    toLex (shift k (betaExpansion β 1)) ≤ toLex (betaExpansion β 1) := by
  cases k with
  | zero => rw [shift_zero]
  | succ k => exact (toLex_shift_betaExpansion_one_lt hβ (Nat.succ_pos k)).le

end BetaExpansion

section ParryAndQuasiGreedy

/-- A real number `β > 1` is a simple Parry number if `d_β(1)` is finite (`Numeration.IsFiniteSeq`).
-/
def IsSimpleParry (β : ℝ) : Prop :=
  1 < β ∧ Numeration.IsFiniteSeq (betaExpansion β 1)

/-- Definitional equation for `IsSimpleParry`. -/
lemma isSimpleParry_def (β : ℝ) :
    IsSimpleParry β = (1 < β ∧ Numeration.IsFiniteSeq (betaExpansion β 1)) := by rfl

/-- Characterization of `IsSimpleParry`. -/
lemma isSimpleParry_iff {β : ℝ} :
    IsSimpleParry β ↔ 1 < β ∧ ∃ N : ℕ, ∀ i ≥ N, betaExpansion β 1 i = 0 := by
  rw [isSimpleParry_def, Numeration.isFiniteSeq_iff, Filter.eventually_atTop]

/-- A real number `β > 1` is a Parry number if `d_β(1)` is eventually periodic
(`InfiniteWord.IsEventuallyPeriodicOneSided`). -/
def IsParry (β : ℝ) : Prop :=
  1 < β ∧ InfiniteWord.IsEventuallyPeriodicOneSided (betaExpansion β 1)

/-- Definitional equation for `IsParry`. -/
lemma isParry_def (β : ℝ) :
    IsParry β = (1 < β ∧ InfiniteWord.IsEventuallyPeriodicOneSided (betaExpansion β 1)) := by rfl

/-- Characterization of `IsParry`. -/
lemma isParry_iff {β : ℝ} :
    IsParry β ↔ 1 < β ∧ ∃ m p : ℕ, 1 ≤ p ∧
      ∀ k ≥ m, betaExpansion β 1 (k + p) = betaExpansion β 1 k := by
  rw [isParry_def, InfiniteWord.isEventuallyPeriodicOneSided_iff]
  exact and_congr_right fun _ ↦
    ⟨fun ⟨p, hp, m, h⟩ ↦ ⟨m, p, hp, h⟩, fun ⟨m, p, hp, h⟩ ↦ ⟨p, hp, m, h⟩⟩

/-- Every simple Parry number is a Parry number. -/
lemma IsSimpleParry.isParry {β : ℝ} (h : IsSimpleParry β) : IsParry β := by
  rcases isSimpleParry_iff.mp h with ⟨hβ, N, hN⟩
  exact isParry_iff.mpr ⟨hβ, N, 1, le_rfl, fun k hk ↦ by rw [hN (k + 1) (by omega), hN k hk]⟩

private lemma betaRemainder_zero_tail {β x : ℝ} {N : ℕ} (hN : betaRemainder β x N = 0) :
    ∀ i ≥ N, betaRemainder β x i = 0 ∧ betaExpansion β x i = 0 := fun i hi ↦ by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  have hr : betaRemainder β x (N + d) = 0 := by
    rw [betaRemainder_add, hN]; exact Numeration.greedyRem_zero_left (fun _ ↦ β) d
  exact ⟨hr, by rw [betaExpansion_apply, hr, mul_zero, Nat.floor_zero]⟩

/-- For `1 < β`, `IsSimpleParry β` iff some positive remainder `r_N(1)` equals `0`. -/
theorem isSimpleParry_iff_exists_betaRemainder_eq_zero {β : ℝ} (hβ : 1 < β) :
    IsSimpleParry β ↔ ∃ N : ℕ, 1 ≤ N ∧ betaRemainder β 1 N = 0 := by
  rw [isSimpleParry_iff]
  constructor
  · rintro ⟨_, N, hN⟩
    have hsum := betaExpansion_tail_hasSum hβ zero_le_one le_rfl (max N 1)
    have h0 : (fun i : ℕ ↦ (betaExpansion β 1 (max N 1 + i) : ℝ) / β ^ (i + 1)) = 0 :=
      funext fun i ↦ by simp [hN (max N 1 + i) (by omega)]
    rw [h0] at hsum
    exact ⟨max N 1, le_max_right N 1, (hasSum_zero.unique hsum).symm⟩
  · rintro ⟨N, _, hN⟩
    exact ⟨hβ, N, fun i hi ↦ (betaRemainder_zero_tail hN i hi).2⟩

/-- Quasi-greedy remainders `r_i^*(1)`, specialized from `Numeration.quasiGreedyRem`. -/
noncomputable def quasiGreedyRemainder (β : ℝ) : ℕ → ℝ :=
  Numeration.quasiGreedyRem (fun _ : ℕ ↦ β)

/-- Definitional equation for `quasiGreedyRemainder`. -/
lemma quasiGreedyRemainder_def (β : ℝ) :
    quasiGreedyRemainder β = Numeration.quasiGreedyRem (fun _ : ℕ ↦ β) := by rfl

/-- Quasi-greedy `β`-expansion `d_β^*(1)`, specialized from `Numeration.quasiGreedyOne`. -/
noncomputable def quasiGreedyBetaExpansion (β : ℝ) : ℕ → ℕ :=
  Numeration.quasiGreedyOne (fun _ : ℕ ↦ β)

/-- Definitional equation for `quasiGreedyBetaExpansion`. -/
lemma quasiGreedyBetaExpansion_def (β : ℝ) :
    quasiGreedyBetaExpansion β = Numeration.quasiGreedyOne (fun _ : ℕ ↦ β) := by rfl

/-- Initial quasi-greedy remainder `r_0^*(1) = 1`. -/
@[simp] lemma quasiGreedyRemainder_zero (β : ℝ) : quasiGreedyRemainder β 0 = 1 :=
  Numeration.quasiGreedyRem_zero (fun _ ↦ β)

/-- Quasi-greedy digit `d_β^*(1)(i) = ⌈β * r_i^*(1)⌉₊ - 1`. -/
lemma quasiGreedyBetaExpansion_apply (β : ℝ) (i : ℕ) :
    quasiGreedyBetaExpansion β i = Nat.ceil (β * quasiGreedyRemainder β i) - 1 :=
  Numeration.quasiGreedyOne_def (fun _ ↦ β) i

/-- Quasi-greedy remainder recurrence `r_{i+1}^*(1) = β * r_i^*(1) - d_β^*(1)(i)`. -/
lemma quasiGreedyRemainder_succ (β : ℝ) (i : ℕ) :
    quasiGreedyRemainder β (i + 1) =
      β * quasiGreedyRemainder β i - (quasiGreedyBetaExpansion β i : ℝ) :=
  Numeration.quasiGreedyRem_succ (fun _ ↦ β) i

/-- Quasi-greedy remainders are strictly positive for `1 < β`. -/
lemma quasiGreedyRemainder_pos {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    0 < quasiGreedyRemainder β i :=
  (Numeration.quasiGreedyRem_mem_Ioc (isCantorBase_const hβ) i).1

/-- Quasi-greedy remainders are at most `1` for `1 < β`. -/
lemma quasiGreedyRemainder_le_one {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    quasiGreedyRemainder β i ≤ 1 :=
  (Numeration.quasiGreedyRem_mem_Ioc (isCantorBase_const hβ) i).2

/-- Leading digit of `d_β^*(1)` is `⌈β⌉₊ - 1`. -/
lemma quasiGreedyBetaExpansion_zero_eq_ceil_sub_one (β : ℝ) :
    quasiGreedyBetaExpansion β 0 = Nat.ceil β - 1 := by
  rw [quasiGreedyBetaExpansion_apply, quasiGreedyRemainder_zero, mul_one]

/-- Leading digit of `d_β^*(1)` is at least `1` for `1 < β`. -/
lemma one_le_quasiGreedyBetaExpansion_zero {β : ℝ} (hβ : 1 < β) :
    1 ≤ quasiGreedyBetaExpansion β 0 :=
  Numeration.one_le_quasiGreedyOne_zero (isCantorBase_const hβ)

/-- Every digit of `d_β^*(1)` is strictly less than `⌈β⌉₊`. -/
lemma quasiGreedyBetaExpansion_lt_ceil {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    quasiGreedyBetaExpansion β i < Nat.ceil β :=
  Nat.lt_ceil.mpr (Numeration.quasiGreedyOne_lt_base (isCantorBase_const hβ) i)

/-- `quasiGreedyBetaExpansion β` is a `β`-representation of `1`. -/
theorem isBetaRepresentation_quasiGreedyBetaExpansion {β : ℝ} (hβ : 1 < β) :
    IsBetaRepresentation β 1 (quasiGreedyBetaExpansion β) :=
  Numeration.isCantorRep_quasiGreedyOne (isCantorBase_const hβ) (hasDivergentProd_const hβ)

private lemma betaExpansion_close_of_lt_one {β : ℝ} (hβ : 1 < β) :
    ∀ N : ℕ, ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, 1 - δ < x → x < 1 →
      (∀ i < N, betaExpansion β x i = quasiGreedyBetaExpansion β i) ∧
        (∀ j ≤ N, betaRemainder β x j < quasiGreedyRemainder β j) ∧
          quasiGreedyRemainder β N - ε < betaRemainder β x N
  | 0, ε, hε => ⟨ε, hε, fun _ h1 h2 ↦
      ⟨fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
       fun j hj ↦ by rw [Nat.le_zero.mp hj]; exact h2, by simpa using h1⟩⟩
  | N + 1, ε, hε => by
    have hβpos : 0 < β := zero_lt_one.trans hβ
    set rStar := quasiGreedyRemainder β N; set dStar := quasiGreedyBetaExpansion β N
    set rNext := quasiGreedyRemainder β (N + 1)
    obtain ⟨δ, hδ, hIH⟩ := betaExpansion_close_of_lt_one hβ N _
      (lt_min (div_pos hε hβpos) (div_pos (quasiGreedyRemainder_pos hβ (N + 1)) hβpos))
    refine ⟨δ, hδ, fun x hx1 hx2 ↦ ?_⟩
    obtain ⟨hpref, hrems, hlow⟩ := hIH x hx1 hx2
    have hhigh : betaRemainder β x N < rStar := hrems N le_rfl
    have hrNext_eq : rNext = β * rStar - (dStar : ℝ) := quasiGreedyRemainder_succ β N
    have hle_dStar : β * rStar ≤ (dStar : ℝ) + 1 := by
      have hcast : (dStar : ℝ) = (Nat.ceil (β * rStar) : ℝ) - 1 := by
        dsimp only [dStar]; rw [quasiGreedyBetaExpansion_apply,
          Nat.cast_sub (Nat.ceil_pos.mpr (mul_pos hβpos (quasiGreedyRemainder_pos hβ N))),
          Nat.cast_one]
      have := Nat.le_ceil (β * rStar); linarith
    have hmul_lt : β * betaRemainder β x N < (dStar : ℝ) + 1 :=
      (mul_lt_mul_of_pos_left hhigh hβpos).trans_le hle_dStar
    have hmul_gt : (dStar : ℝ) < β * betaRemainder β x N := by
      have h2 := mul_lt_mul_of_pos_left ((sub_le_sub_left (min_le_right _ _) rStar).trans_lt hlow)
        hβpos
      rw [mul_sub, mul_div_cancel₀ _ hβpos.ne'] at h2; linarith [hrNext_eq]
    have hdig : betaExpansion β x N = dStar :=
      (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg dStar) hmul_gt.le)).mpr ⟨hmul_gt.le, hmul_lt⟩
    have hnext_lt : betaRemainder β x (N + 1) < rNext := by
      rw [betaRemainder_succ, hdig, hrNext_eq]; linarith [mul_lt_mul_of_pos_left hhigh hβpos]
    have hnext_gt : rNext - ε < betaRemainder β x (N + 1) := by
      have h2 := mul_lt_mul_of_pos_left ((sub_le_sub_left (min_le_left _ _) rStar).trans_lt hlow)
        hβpos
      rw [mul_sub, mul_div_cancel₀ _ hβpos.ne'] at h2
      rw [betaRemainder_succ, hdig, hrNext_eq]; linarith
    refine ⟨fun i hi ↦ (Nat.lt_succ_iff_lt_or_eq.mp hi).elim (hpref i) (fun h ↦ h ▸ hdig),
      fun j hj ↦ (Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj)).elim
        (fun h ↦ hrems j (Nat.le_of_lt_succ h)) (fun h ↦ h ▸ hnext_lt), hnext_gt⟩

/-- Left-limit characterization of `quasiGreedyBetaExpansion β`:
`lim_{x → 1^-} d_β(x) = d_β^*(1)` in `ℕ → ℕ`. -/
theorem tendsto_betaExpansion_nhdsWithin_Iio_one {β : ℝ} (hβ : 1 < β) :
    Filter.Tendsto (fun x : ℝ ↦ betaExpansion β x)
      (nhdsWithin 1 (Set.Iio 1)) (nhds (quasiGreedyBetaExpansion β)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ ?_
  rw [nhds_discrete, Filter.tendsto_pure]
  obtain ⟨δ, hδ, hclose⟩ := betaExpansion_close_of_lt_one hβ (i + 1) 1 zero_lt_one
  have hmem : Set.Ioo (1 - δ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds (sub_lt_self 1 hδ))) self_mem_nhdsWithin
  exact Filter.Eventually.mono hmem fun x ⟨hx1, hx2⟩ ↦ (hclose x hx1 hx2).1 i (Nat.lt_succ_self i)

/-- When `β > 1` is not a simple Parry number, `quasiGreedyBetaExpansion β = betaExpansion β 1`. -/
theorem quasiGreedyBetaExpansion_of_not_isSimpleParry {β : ℝ} (hβ : 1 < β)
    (hnot : ¬ IsSimpleParry β) : quasiGreedyBetaExpansion β = betaExpansion β 1 := by
  have hinf : {k : ℕ | Numeration.greedyDigit (fun _ ↦ β) 1 k ≠ 0}.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N; by_contra hle; push Not at hle
    exact hnot (isSimpleParry_iff.mpr ⟨hβ, N + 1, fun i hi ↦ by
      by_contra hne; exact absurd (hle i hne) (by omega)⟩)
  exact Numeration.quasiGreedyOne_eq_greedyDigit_one_of_infinite
    (isCantorBase_const hβ) (hasDivergentProd_const hβ) hinf

private lemma isSimpleParry_exists_last_pos {β : ℝ} (hβ : 1 < β) (hsp : IsSimpleParry β) :
    ∃ n : ℕ, 1 ≤ n ∧ betaExpansion β 1 (n - 1) ≠ 0 ∧ ∀ i ≥ n, betaExpansion β 1 i = 0 := by
  classical
  have hex : ∃ m : ℕ, ∀ i ≥ m, betaExpansion β 1 i = 0 := (isSimpleParry_iff.mp hsp).2
  let n := Nat.find hex
  have hn1 : 1 ≤ n := by
    by_contra h0; have := (Nat.find_spec hex) 0 (by omega); have := betaExpansion_one_zero_pos hβ
    omega
  have hnz : betaExpansion β 1 (n - 1) ≠ 0 := fun hz ↦ Nat.find_min hex (Nat.sub_lt hn1 zero_lt_one)
    fun i hi ↦ (eq_or_lt_of_le hi).elim (fun h ↦ h ▸ hz) fun h ↦ (Nat.find_spec hex) i (by omega)
  exact ⟨n, hn1, hnz, Nat.find_spec hex⟩

/-- Explicit periodic formula for `quasiGreedyBetaExpansion β` when `β` is a simple Parry
number with `d_β(1) = t_1 ⋯ t_n 0^ω` (`n ≥ 1`, `t_n ≠ 0`). -/
theorem quasiGreedyBetaExpansion_of_isSimpleParry {β : ℝ} (hβ : 1 < β) {n : ℕ} (hn : 1 ≤ n)
    (ht : betaExpansion β 1 (n - 1) ≠ 0) (hz : ∀ i ≥ n, betaExpansion β 1 i = 0) :
    quasiGreedyBetaExpansion β = fun i : ℕ ↦
      if i % n = n - 1 then betaExpansion β 1 (n - 1) - 1 else betaExpansion β 1 (i % n) := by
  have hstep : ∀ k : ℕ, quasiGreedyBetaExpansion β k =
      if k < n - 1 then betaExpansion β 1 k
      else if k = n - 1 then betaExpansion β 1 (n - 1) - 1
      else quasiGreedyBetaExpansion β (k - n) := fun k ↦ by
    have h := Numeration.quasiGreedyOne_of_greedyDigit_one_eq_zero_after
      (isCantorBase_const hβ) (hasDivergentProd_const hβ) (m := n - 1) ht
      (fun j hj ↦ hz j (by omega)) k
    have hsh : Numeration.shiftBase (fun _ : ℕ ↦ β) n = fun _ : ℕ ↦ β := rfl
    rw [Nat.sub_add_cancel hn, hsh] at h
    exact h
  ext i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    rw [hstep i]
    by_cases h1 : i < n - 1
    · simp [h1, show i ≠ n - 1 by omega, Nat.mod_eq_of_lt (show i < n by omega)]
    · by_cases h2 : i = n - 1
      · simp [h2, Nat.mod_eq_of_lt (show n - 1 < n by omega)]
      · have hin : n ≤ i := by omega
        rw [ite_eq_right h1, ite_eq_right h2, ih (i - n) (by omega), ← Nat.mod_eq_sub_mod hin]

/-- Every shift of `quasiGreedyBetaExpansion β` is lexicographically at most
`quasiGreedyBetaExpansion β`. -/
theorem toLex_shift_quasiGreedyBetaExpansion_le {β : ℝ} (hβ : 1 < β) (i : ℕ) :
    toLex (shift i (quasiGreedyBetaExpansion β)) ≤ toLex (quasiGreedyBetaExpansion β) := by
  rw [toLex_le_iff_forall_prefix]; intro N
  rcases eq_or_lt_of_le (quasiGreedyRemainder_le_one hβ i) with hr1 | hr_lt
  · have hr_shift : ∀ k : ℕ, quasiGreedyRemainder β (i + k) = quasiGreedyRemainder β k := by
      intro k; induction k with
      | zero => simpa only [Nat.add_zero, quasiGreedyRemainder_zero] using hr1
      | succ k ih =>
        rw [← Nat.add_assoc, quasiGreedyRemainder_succ, quasiGreedyBetaExpansion_apply, ih]; rfl
    have hd_shift : shift i (quasiGreedyBetaExpansion β) = quasiGreedyBetaExpansion β :=
      funext fun k ↦ by rw [shift_apply, quasiGreedyBetaExpansion_apply,
        quasiGreedyBetaExpansion_apply, hr_shift k]
    rw [hd_shift]; exact wordLexLe_refl _
  · obtain ⟨δ, hδ, hclose⟩ := betaExpansion_close_of_lt_one hβ (i + N) 1 zero_lt_one
    obtain ⟨x, hx_gt, hx_lt⟩ := exists_between (max_lt (sub_lt_self 1 hδ) hr_lt)
    have hx_sub : 1 - δ < x := (le_max_left _ _).trans_lt hx_gt
    have hx_rem : quasiGreedyRemainder β i < x := (le_max_right _ _).trans_lt hx_gt
    have hx_nonneg : 0 ≤ x := (quasiGreedyRemainder_pos hβ i).le.trans hx_rem.le
    obtain ⟨hpref, hrems, _⟩ := hclose x hx_sub hx_lt
    have hlt_shift : toLex (shift i (betaExpansion β x)) < toLex (betaExpansion β x) := by
      rw [shift_betaExpansion]
      exact betaExpansion_strictMono hβ (betaRemainder_nonneg (zero_lt_one.trans hβ).le hx_nonneg i)
        hx_lt.le ((hrems i (Nat.le_add_right i N)).trans hx_rem)
    have hle_N := (toLex_le_iff_forall_prefix.mp hlt_shift.le) N
    have hpre1 : List.infPrefix (shift i (quasiGreedyBetaExpansion β)) N =
        List.infPrefix (shift i (betaExpansion β x)) N :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        rw [List.length_infPrefix] at hj; simp only [List.getElem_infPrefix, shift_apply]
        exact (hpref (i + j) (by omega)).symm
    have hpre2 : List.infPrefix (betaExpansion β x) N =
        List.infPrefix (quasiGreedyBetaExpansion β) N :=
      List.ext_getElem (by simp) fun j hj _ ↦ by
        rw [List.length_infPrefix] at hj; simp only [List.getElem_infPrefix]
        exact hpref j (by omega)
    rwa [hpre1, ← hpre2]

/-- `β > 1` is a simple Parry number iff `quasiGreedyBetaExpansion β` is purely periodic. -/
theorem isSimpleParry_iff_isPeriodicOneSided_quasiGreedy {β : ℝ} (hβ : 1 < β) :
    IsSimpleParry β ↔ InfiniteWord.IsPeriodicOneSided (quasiGreedyBetaExpansion β) := by
  constructor
  · intro hsp
    obtain ⟨n₀, hn₀1, hnz, hz⟩ := isSimpleParry_exists_last_pos hβ hsp
    have hqg := quasiGreedyBetaExpansion_of_isSimpleParry hβ hn₀1 hnz hz
    exact ⟨n₀, hn₀1, fun k ↦ by rw [hqg]; simp [Nat.add_mod_right]⟩
  · intro ⟨p, hp, hshift⟩; by_contra hnot
    rw [quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hnot] at hshift
    have hshift' : shift p (betaExpansion β 1) = betaExpansion β 1 :=
      funext fun k ↦ by simpa only [shift_apply, Nat.add_comm] using hshift k
    have hlt := toLex_shift_betaExpansion_one_lt hβ hp
    rw [hshift'] at hlt; exact lt_irrefl _ hlt

/-- Applying `bertrandSeq` to `quasiGreedyBetaExpansion β` recovers `betaExpansion β 1`. -/
theorem bertrandSeq_quasiGreedyBetaExpansion {β : ℝ} (hβ : 1 < β) :
    bertrandSeq (quasiGreedyBetaExpansion β) = betaExpansion β 1 := by
  by_cases hsp : IsSimpleParry β
  · obtain ⟨n, hn1, hnz, hz⟩ := isSimpleParry_exists_last_pos hβ hsp
    have hqg := quasiGreedyBetaExpansion_of_isSimpleParry hβ hn1 hnz hz
    have hd_per : ∀ k, quasiGreedyBetaExpansion β (k + n) = quasiGreedyBetaExpansion β k :=
      fun k ↦ by rw [hqg]; simp [Nat.add_mod_right]
    have hd_lt : ∀ k < n - 1, quasiGreedyBetaExpansion β k = betaExpansion β 1 k := fun k hk ↦ by
      rw [hqg]; simp [Nat.mod_eq_of_lt (by omega : k < n), show k ≠ n - 1 by omega]
    have hd_last : quasiGreedyBetaExpansion β (n - 1) = betaExpansion β 1 (n - 1) - 1 := by
      rw [hqg]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have hmin : ∀ m : ℕ, 1 ≤ m →
        (∀ k, quasiGreedyBetaExpansion β (k + m) = quasiGreedyBetaExpansion β k) → n ≤ m := by
      intro m hm1 hm2; by_contra hmn
      have hm_lt : m < n := Nat.lt_of_not_ge hmn
      have hr_eq : ∀ k < n, quasiGreedyRemainder β k = betaRemainder β 1 k := fun k ↦ by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
          intro hk1; rw [quasiGreedyRemainder_succ, betaRemainder_succ, ih (by omega),
            hd_lt k (by omega)]
      have hsum_m : HasSum (fun k : ℕ ↦ (quasiGreedyBetaExpansion β (m + k) : ℝ) / β ^ (k + 1))
          (quasiGreedyRemainder β m) := by
        have hβpos : 0 < β := zero_lt_one.trans hβ
        refine (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ div_nonneg (Nat.cast_nonneg _)
          (pow_nonneg hβpos.le _)) _).mpr ?_
        have hpart : ∀ N : ℕ,
            ∑ k ∈ Finset.range N, (quasiGreedyBetaExpansion β (m + k) : ℝ) / β ^ (k + 1) +
              quasiGreedyRemainder β (m + N) / β ^ N = quasiGreedyRemainder β m := fun N ↦ by
          induction N with
          | zero => simp
          | succ N ih =>
            rw [Finset.sum_range_succ, add_assoc, show (quasiGreedyBetaExpansion β (m + N) : ℝ) /
                β ^ (N + 1) + quasiGreedyRemainder β (m + (N + 1)) / β ^ (N + 1) =
                quasiGreedyRemainder β (m + N) / β ^ N by
              rw [← Nat.add_assoc, quasiGreedyRemainder_succ, ← add_div, add_sub_cancel,
                pow_succ', mul_div_mul_left _ _ hβpos.ne'], ih]
        rw [show (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
              (quasiGreedyBetaExpansion β (m + k) : ℝ) / β ^ (k + 1)) =
            fun N ↦ quasiGreedyRemainder β m - quasiGreedyRemainder β (m + N) / β ^ N
          from funext fun N ↦ eq_sub_of_add_eq (hpart N)]
        have hrem : Filter.Tendsto (fun N ↦ quasiGreedyRemainder β (m + N) / β ^ N)
            Filter.atTop (nhds 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
            (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hβpos.le)
              (inv_lt_one_of_one_lt₀ hβ))
            (fun N ↦ div_nonneg (quasiGreedyRemainder_pos hβ (m + N)).le (pow_nonneg hβpos.le N))
            fun N ↦ by
              dsimp only; rw [div_eq_mul_inv, ← inv_pow]
              exact mul_le_of_le_one_left (pow_nonneg (inv_nonneg.mpr hβpos.le) N)
                (quasiGreedyRemainder_le_one hβ (m + N))
        simpa only [sub_zero] using tendsto_const_nhds.sub hrem
      have heq_seq : (fun k : ℕ ↦ (quasiGreedyBetaExpansion β (m + k) : ℝ) / β ^ (k + 1)) =
          (fun k : ℕ ↦ (quasiGreedyBetaExpansion β k : ℝ) / β ^ (k + 1)) :=
        funext fun k ↦ by rw [Nat.add_comm m k, hm2 k]
      rw [heq_seq] at hsum_m
      have hr_one : quasiGreedyRemainder β m = 1 :=
        hsum_m.unique
          (isBetaRepresentation_iff.mp (isBetaRepresentation_quasiGreedyBetaExpansion hβ))
      rw [hr_eq m hm_lt] at hr_one
      exact (betaRemainder_lt_one_of_pos hm1).ne hr_one
    ext k
    rcases lt_trichotomy k (n - 1) with hk_lt | rfl | hk_gt
    · rw [bertrandSeq_apply_lt hn1 hd_per hmin hk_lt, hd_lt k hk_lt]
    · rw [bertrandSeq_apply_sub_one hn1 hd_per hmin, hd_last,
        Nat.sub_add_cancel (Nat.pos_of_ne_zero hnz)]
    · rw [bertrandSeq_apply_ge hn1 hd_per hmin (by omega), hz k (by omega)]
  · have hnot_per : ¬ InfiniteWord.IsPeriodicOneSided (quasiGreedyBetaExpansion β) := fun hper ↦
      hsp ((isSimpleParry_iff_isPeriodicOneSided_quasiGreedy hβ).mpr hper)
    rw [bertrandSeq_of_not_isPeriodicOneSided hnot_per,
      quasiGreedyBetaExpansion_of_not_isSimpleParry hβ hsp]

end ParryAndQuasiGreedy

end Papers.arxiv_2202_04938
