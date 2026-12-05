module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02879.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# 01-Sequence Representation of Prescribed-Perimeter Partitions

This module develops the 01-sequence encoding $\Lambda_n$ of integer partitions with prescribed
perimeter $\mathcal{H}_n$, proves $\mathcal{H}_n \simeq \Lambda_n$ and
$|\mathcal{H}_n| = 2^{n-1}$, and translates all partition statistics ($\ell$, $\mathrm{rep}$,
$\mathrm{even}$, $\mathrm{mod}'_d$, $\mathrm{dif}_d$, $\mathrm{rep}^*$, $\mathrm{even}^*$) to
$\Lambda_n$.

## Main declarations

- `LambdaSeq`, `incToWord`, `partsToWord`, `wordToInc`, `wordToParts`, `equivLambdaSeq`,
  `lambdaSeqEquivFun`, `card_H`: 01-sequence encoding and bijection with $\mathcal{H}_n$.
- `seqLen`, `seqRep`, `zerosBefore`, `seqEven`, `seqModCompl`, `seqDif`, `seqRepVal`,
  `seqEvenVal`: 01-sequence statistics and translation identities (`card_parts_eq_seqLen`,
  `rep_eq_seqRep`, `evenCount_eq_seqEven`, `modComplCount_eq_seqModCompl`,
  `difCount_eq_seqDif`, `repVal_eq_seqRepVal`, `evenVal_eq_seqEvenVal`).

## Source correspondence

Corresponds to Section 2.3 (`main.tex:462-507`), Section 3.3 (`main.tex:755-760`), and
Section 4 (`main.tex:838-840`) of `arXiv:2204.02879`.

## Formalization Notes

None in the definitions and statistic translations of this module (see `Word01Stats.lean` and
`README.md#formalization-notes` for Section 4 Remark 1).
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### 01-sequences and bijection with $\mathcal{H}_n$ -/

/-- The type $\Lambda_n$ of 01-sequences of length `n + 1` starting with `false` (`0`) and
ending with `true` (`1`). -/
@[expose] def LambdaSeq (n : ℕ) : Type :=
  { w : List Bool // w.length = n + 1 ∧ w.head? = some false ∧ w.getLast? = some true }

/-- Definitional unfolding of `LambdaSeq`. -/
theorem LambdaSeq_def (n : ℕ) :
    LambdaSeq n =
      { w : List Bool // w.length = n + 1 ∧ w.head? = some false ∧ w.getLast? = some true } :=
  rfl

theorem lambdaSeq_length {n : ℕ} (w : LambdaSeq n) : w.1.length = n + 1 := w.2.1
theorem lambdaSeq_head? {n : ℕ} (w : LambdaSeq n) : w.1.head? = some false := w.2.2.1
theorem lambdaSeq_getLast? {n : ℕ} (w : LambdaSeq n) : w.1.getLast? = some true := w.2.2.2

theorem lambdaSeq_ne_nil {n : ℕ} (w : LambdaSeq n) : w.1 ≠ [] := by
  intro h
  have := w.2.1
  rw [h] at this
  simp at this

theorem lambdaSeq_getElem_zero {n : ℕ} (w : LambdaSeq n) :
    w.1[0]'(by rw [w.2.1]; omega) = false := by
  rcases List.head?_eq_some_iff.mp w.2.2.1 with ⟨t, ht⟩
  have h0 : w.1[0]'(by rw [w.2.1]; omega) = (false :: t)[0] := by simp [ht]
  simpa using h0

theorem lambdaSeq_getElem_last {n : ℕ} (w : LambdaSeq n) :
    w.1[n]'(by rw [w.2.1]; omega) = true := by
  have hne := lambdaSeq_ne_nil w
  have hgl := w.2.2.2
  rw [List.getLast?_eq_some_getLast hne] at hgl
  have hval := Option.some.inj hgl
  rw [List.getLast_eq_getElem hne] at hval
  simpa [w.2.1] using hval

theorem lambdaSeq_ext {n : ℕ} {w₁ w₂ : LambdaSeq n} (h : w₁.1 = w₂.1) : w₁ = w₂ := Subtype.ext h

instance instDecidableEqLambdaSeq (n : ℕ) : DecidableEq (LambdaSeq n) :=
  fun a b ↦ decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

instance instIsEmptyLambdaSeqZero : IsEmpty (LambdaSeq 0) :=
  ⟨fun w ↦ by
    rcases w with ⟨w, hlen, hhd, hgl⟩
    rcases w with _ | ⟨a, t⟩
    · simp at hlen
    · have ht : t = [] := by simpa using hlen
      subst ht
      simp only [List.head?_cons, List.getLast?_singleton] at hhd hgl
      rw [hhd] at hgl
      cases hgl⟩

/-- Converts a weakly increasing list of parts starting from `c` into a 01-sequence. -/
def incToWord (c : ℕ) : List ℕ → List Bool
  | [] => []
  | a :: as => List.replicate (a - c) false ++ [true] ++ incToWord a as

@[simp] theorem incToWord_nil (c : ℕ) : incToWord c [] = [] := by rfl

@[simp] theorem incToWord_cons (c a : ℕ) (as : List ℕ) :
    incToWord c (a :: as) = List.replicate (a - c) false ++ [true] ++ incToWord a as := by rfl

/-- Converts a decreasing list of partition parts `L` into its boundary 01-sequence. -/
def partsToWord (L : List ℕ) : List Bool := incToWord 0 L.reverse

theorem partsToWord_def (L : List ℕ) : partsToWord L = incToWord 0 L.reverse := by rfl
@[simp] theorem partsToWord_nil : partsToWord [] = [] := by rfl

/-- Decodes a 01-sequence into a weakly increasing list of part sizes starting from `c`. -/
def wordToInc (c : ℕ) : List Bool → List ℕ
  | [] => []
  | false :: w => wordToInc (c + 1) w
  | true :: w => c :: wordToInc c w

@[simp] theorem wordToInc_nil (c : ℕ) : wordToInc c [] = [] := by rfl
@[simp] theorem wordToInc_cons_false (c : ℕ) (w : List Bool) :
    wordToInc c (false :: w) = wordToInc (c + 1) w := by rfl
@[simp] theorem wordToInc_cons_true (c : ℕ) (w : List Bool) :
    wordToInc c (true :: w) = c :: wordToInc c w := by rfl

/-- Decodes a 01-sequence into a decreasingly sorted list of partition parts. -/
def wordToParts (w : List Bool) : List ℕ := (wordToInc 0 w).reverse

theorem wordToParts_def (w : List Bool) : wordToParts w = (wordToInc 0 w).reverse := by rfl
@[simp] theorem wordToParts_nil : wordToParts [] = [] := by rfl

theorem wordToInc_replicate_false_append (c k : ℕ) (w : List Bool) :
    wordToInc c (List.replicate k false ++ w) = wordToInc (c + k) w := by
  induction k generalizing c with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, wordToInc_cons_false]
    rw [ih (c + 1), Nat.add_right_comm, Nat.add_assoc]

theorem wordToInc_add (c k : ℕ) (w : List Bool) :
    wordToInc (c + k) w = (wordToInc c w).map (· + k) := by
  induction w generalizing c with
  | nil => simp
  | cons b t ih =>
    cases b <;> simp only [wordToInc_cons_false, wordToInc_cons_true, List.map_cons]
    · rw [Nat.add_right_comm, ih (c + 1)]
    · rw [ih c]

theorem wordToInc_append (c : ℕ) (u v : List Bool) :
    wordToInc c (u ++ v) = wordToInc c u ++ wordToInc (c + u.count false) v := by
  induction u generalizing c with
  | nil => simp
  | cons b t ih =>
    cases b with
    | false =>
      simp only [List.cons_append, wordToInc_cons_false, List.count_cons_self]
      rw [ih (c + 1), Nat.add_right_comm, Nat.add_assoc]
    | true =>
      simp [ih c]

@[simp] theorem length_wordToInc (c : ℕ) (w : List Bool) :
    (wordToInc c w).length = w.count true := by
  induction w generalizing c with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih]

@[simp] theorem length_wordToParts (w : List Bool) : (wordToParts w).length = w.count true := by
  rw [wordToParts_def, List.length_reverse, length_wordToInc]

theorem le_of_mem_wordToInc {c : ℕ} {w : List Bool} {a : ℕ} (ha : a ∈ wordToInc c w) : c ≤ a := by
  induction w generalizing c with
  | nil => simp at ha
  | cons b t ih =>
    cases b with
    | false => exact Nat.le_of_succ_le (ih (by simpa using ha))
    | true =>
      simp only [wordToInc_cons_true, List.mem_cons] at ha
      rcases ha with rfl | ht
      · exact le_rfl
      · exact ih ht

theorem sortedLE_wordToInc (c : ℕ) (w : List Bool) : (wordToInc c w).SortedLE := by
  induction w generalizing c with
  | nil => exact List.sortedLE_iff_pairwise.mpr List.Pairwise.nil
  | cons b t ih =>
    cases b with
    | false => simpa using ih (c + 1)
    | true =>
      rw [wordToInc_cons_true]
      exact List.sortedLE_iff_pairwise.mpr
        (List.pairwise_cons.mpr ⟨fun _ ha ↦ le_of_mem_wordToInc ha, (ih c).pairwise⟩)

theorem sortedGE_wordToParts (w : List Bool) : (wordToParts w).SortedGE := by
  rw [wordToParts_def, List.sortedGE_iff_pairwise, List.pairwise_reverse]
  exact (sortedLE_wordToInc 0 w).pairwise

theorem pos_of_mem_wordToParts {w : List Bool} (hw : w.head? = some false) {a : ℕ}
    (ha : a ∈ wordToParts w) : 0 < a := by
  rw [wordToParts_def, List.mem_reverse] at ha
  rcases w with _ | ⟨b, t⟩
  · simp at hw
  · simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    exact le_of_mem_wordToInc (by simpa using ha)

theorem getLast?_wordToInc_of_getLast? (c : ℕ) {w : List Bool} (hw : w.getLast? = some true) :
    (wordToInc c w).getLast? = some (c + w.count false) := by
  induction w generalizing c with
  | nil => simp at hw
  | cons b t ih =>
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hw
      subst hw; simp
    | cons b' s =>
      have ht : (b' :: s).getLast? = some true := by simpa using hw
      cases b with
      | false =>
        simpa [List.count_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          ih (c + 1) ht
      | true =>
        have hih := ih c ht
        have hne : wordToInc c (b' :: s) ≠ [] := fun h0 ↦ by rw [h0] at hih; simp at hih
        rw [wordToInc_cons_true, List.getLast?_cons_of_ne_nil hne]
        simpa [List.count_cons] using hih

theorem wordToInc_ne_nil_of_getLast? (c : ℕ) {w : List Bool} (hw : w.getLast? = some true) :
    wordToInc c w ≠ [] := fun h0 ↦ by
  have := getLast?_wordToInc_of_getLast? c hw
  rw [h0] at this; simp at this

private theorem length_eq_count_false_add_count_true (w : List Bool) :
    w.length = w.count false + w.count true := by
  induction w with
  | nil => simp
  | cons b t ih => cases b <;> simp [ih] <;> omega

@[simp] theorem count_true_incToWord (c : ℕ) (A : List ℕ) :
    (incToWord c A).count true = A.length := by
  induction A generalizing c with
  | nil => simp
  | cons a as ih =>
    rw [incToWord_cons, List.append_assoc, List.count_append, List.count_append,
      List.count_replicate]
    simp [ih a]; omega

theorem count_false_incToWord (c : ℕ) {A : List ℕ} (hne : A ≠ []) (hsort : A.SortedLE)
    (hle : ∀ a ∈ A, c ≤ a) : (incToWord c A).count false = A.getLast hne - c := by
  induction A generalizing c with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [incToWord_cons, List.count_append]
    | cons b t =>
      have hpair := List.sortedLE_iff_pairwise.mp hsort
      rw [List.pairwise_cons] at hpair
      have hih := ih (c := a) (List.cons_ne_nil b t)
        (List.sortedLE_iff_pairwise.mpr hpair.2) hpair.1
      have hca : c ≤ a := hle a List.mem_cons_self
      have hlast : a ≤ (b :: t).getLast (List.cons_ne_nil b t) :=
        hpair.1 _ (List.getLast_mem (List.cons_ne_nil b t))
      rw [incToWord_cons, List.count_append, List.count_append, List.count_replicate, hih,
        List.getLast_cons (List.cons_ne_nil b t)]
      simp
      omega

theorem length_incToWord (c : ℕ) {A : List ℕ} (hne : A ≠ []) (hsort : A.SortedLE)
    (hle : ∀ a ∈ A, c ≤ a) : (incToWord c A).length = (A.getLast hne - c) + A.length := by
  rw [length_eq_count_false_add_count_true, count_false_incToWord c hne hsort hle,
    count_true_incToWord]

theorem head?_incToWord {c a : ℕ} (ha : c < a) (as : List ℕ) :
    (incToWord c (a :: as)).head? = some false := by
  rw [incToWord_cons, show a - c = (a - c - 1) + 1 from by omega, List.replicate_succ]
  simp

theorem getLast?_incToWord {c : ℕ} {A : List ℕ} (hne : A ≠ []) :
    (incToWord c A).getLast? = some true := by
  induction A generalizing c with
  | nil => exact absurd rfl hne
  | cons a as ih =>
    cases as with
    | nil => simp [incToWord_cons, List.getLast?_append]
    | cons b t =>
      have hih := ih (c := a) (List.cons_ne_nil b t)
      have hne' : incToWord a (b :: t) ≠ [] := fun h0 ↦ by rw [h0] at hih; simp at hih
      rw [incToWord_cons, List.getLast?_append_of_ne_nil _ hne', hih]

theorem wordToInc_incToWord (c : ℕ) (A : List ℕ) (hsort : A.SortedLE)
    (hle : ∀ a ∈ A, c ≤ a) : wordToInc c (incToWord c A) = A := by
  induction A generalizing c with
  | nil => simp
  | cons a as ih =>
    have hpair := List.sortedLE_iff_pairwise.mp hsort
    rw [List.pairwise_cons] at hpair
    rw [incToWord_cons, List.append_assoc, wordToInc_replicate_false_append,
      Nat.add_sub_of_le (hle a List.mem_cons_self), List.singleton_append, wordToInc_cons_true,
      ih a (List.sortedLE_iff_pairwise.mpr hpair.2) hpair.1]

theorem incToWord_wordToInc (c : ℕ) (w : List Bool)
    (hw : w = [] ∨ w.getLast? = some true) : incToWord c (wordToInc c w) = w := by
  induction w generalizing c with
  | nil => simp
  | cons b t ih =>
    cases b with
    | true =>
      have ht : t = [] ∨ t.getLast? = some true := by
        rcases t with _ | ⟨b', s⟩
        · exact Or.inl rfl
        · right
          rcases hw with h | h
          · cases h
          · simpa using h
      simp [ih c ht]
    | false =>
      have hgl : (false :: t).getLast? = some true := by
        rcases hw with h | h
        · cases h
        · exact h
      rcases t with _ | ⟨b', s⟩
      · simp at hgl
      · have ht_gl : (b' :: s).getLast? = some true := by simpa using hgl
        rcases hres : wordToInc (c + 1) (b' :: s) with _ | ⟨a, as⟩
        · exact absurd hres (wordToInc_ne_nil_of_getLast? (c + 1) ht_gl)
        · have ha : c + 1 ≤ a :=
            le_of_mem_wordToInc (by rw [hres]; exact List.mem_cons_self)
          have hsub : a - c = (a - (c + 1)) + 1 := by omega
          rw [wordToInc_cons_false, hres, incToWord_cons, hsub, List.replicate_succ]
          have hih := ih (c + 1) (Or.inr ht_gl)
          rw [hres, incToWord_cons] at hih
          simpa [List.cons_append] using hih

theorem wordToParts_partsToWord {L : List ℕ} (hsort : L.SortedGE) :
    wordToParts (partsToWord L) = L := by
  rw [wordToParts_def, partsToWord_def]
  have hrev := List.sortedLE_iff_pairwise.mpr (List.pairwise_reverse.mpr hsort.pairwise)
  rw [wordToInc_incToWord 0 L.reverse hrev (fun _ _ ↦ Nat.zero_le _), List.reverse_reverse]

theorem partsToWord_wordToParts {w : List Bool} (hw : w = [] ∨ w.getLast? = some true) :
    partsToWord (wordToParts w) = w := by
  rw [partsToWord_def, wordToParts_def, List.reverse_reverse]
  exact incToWord_wordToInc 0 w hw

private theorem mem_lambdaSeq_of_H {n : ℕ} (lam : { lam : SizedPartition // lam ∈ H n }) :
    (partsToWord (partsList lam.1.2)).length = n + 1 ∧
      (partsToWord (partsList lam.1.2)).head? = some false ∧
      (partsToWord (partsList lam.1.2)).getLast? = some true := by
  obtain ⟨hpos_m, hper⟩ := mem_H_iff_pos.mp lam.2
  set L := partsList lam.1.2
  have hLne : L ≠ [] := fun h0 ↦ by
    have hs := sum_partsList lam.1.2
    change L.sum = lam.1.1 at hs
    rw [h0, List.sum_nil] at hs; omega
  have hAne : L.reverse ≠ [] := mt List.reverse_eq_nil_iff.mp hLne
  have hAsort : L.reverse.SortedLE :=
    List.sortedLE_iff_pairwise.mpr
      (List.pairwise_reverse.mpr (sortedGE_partsList lam.1.2).pairwise)
  have hhead : (partsToWord L).head? = some false := by
    rw [partsToWord_def]
    rcases hAeq : L.reverse with _ | ⟨a, as⟩
    · exact absurd hAeq hAne
    · exact head?_incToWord
        (pos_of_mem_partsList
          (List.mem_reverse.mp (by rw [hAeq]; exact List.mem_cons_self)))
        as
  have hlast : (partsToWord L).getLast? = some true := by
    rw [partsToWord_def]; exact getLast?_incToWord hAne
  have hlen : (partsToWord L).length = n + 1 := by
    rw [partsToWord_def, length_incToWord 0 hAne hAsort (fun _ _ ↦ Nat.zero_le _)]
    have hgl : L.reverse.getLast hAne = L.head hLne := by
      have h1 := List.getLast?_eq_some_getLast hAne
      rw [List.getLast?_reverse, List.head?_eq_some_head hLne] at h1
      exact (Option.some.inj h1).symm
    have hhd : L.head hLne = lam.1.2.largestPart := by
      have h1 := headD_partsList lam.1.2
      rcases hL : partsList lam.1.2 with _ | ⟨a, t⟩
      · exact absurd hL hLne
      · change (partsList lam.1.2).head hLne = _
        simpa [hL] using h1
    have hcards := largestPart_add_card_of_pos hpos_m lam.1.2
    rw [Nat.sub_zero, hgl, hhd, List.length_reverse]
    change lam.1.2.largestPart + L.length = n + 1
    rw [show L.length = lam.1.2.parts.card from length_partsList lam.1.2]
    rw [perimeter_def] at hper; omega
  exact ⟨hlen, hhead, hlast⟩

private theorem mem_H_of_lambdaSeq {n : ℕ} (w : LambdaSeq n) :
    ofPosSortedList (wordToParts w.1)
      (fun _ ha ↦ pos_of_mem_wordToParts w.2.2.1 ha) ∈ H n := by
  let hpos : ∀ a ∈ wordToParts w.1, 0 < a := fun _ ha ↦ pos_of_mem_wordToParts w.2.2.1 ha
  let lam := ofPosSortedList (wordToParts w.1) hpos
  have hL : partsList lam.2 = wordToParts w.1 :=
    partsList_ofPosSortedList (wordToParts w.1) hpos (sortedGE_wordToParts w.1)
  have hne : w.1 ≠ [] := lambdaSeq_ne_nil w
  have htrue : true ∈ w.1 := by
    have h1 := List.getLast?_eq_some_getLast hne; rw [w.2.2.2] at h1
    have hlast : w.1.getLast hne = true := (Option.some.inj h1).symm
    have hmem := List.getLast_mem hne
    rw [hlast] at hmem; exact hmem
  have hfalse : false ∈ w.1 := by
    have h1 := List.head?_eq_some_head hne; rw [w.2.2.1] at h1
    have hhd : w.1.head hne = false := (Option.some.inj h1).symm
    have hmem := List.head_mem hne
    rw [hhd] at hmem; exact hmem
  have hc_true : 1 ≤ w.1.count true := List.count_pos_iff.mpr htrue
  have hc_false : 1 ≤ w.1.count false := List.count_pos_iff.mpr hfalse
  have hLne : wordToParts w.1 ≠ [] := fun h0 ↦ by
    have := length_wordToParts w.1; rw [h0] at this; simp at this; omega
  have hlam_pos : 0 < lam.1 := by
    rw [ofPosSortedList_fst]
    rcases hwt : wordToParts w.1 with _ | ⟨a, t⟩
    · exact absurd hwt hLne
    · have ha : 0 < a := hpos a (by rw [hwt]; exact List.mem_cons_self)
      simp only [List.sum_cons]; omega
  have hcard : lam.2.parts.card = w.1.count true := by
    rw [← length_partsList lam.2, hL, length_wordToParts]
  have hlargest : lam.2.largestPart = w.1.count false := by
    rw [← headD_partsList lam.2, hL, wordToParts_def]
    have hhd : (wordToInc 0 w.1).reverse.head? = some (w.1.count false) := by
      rw [List.head?_reverse]; simpa using getLast?_wordToInc_of_getLast? 0 w.2.2.2
    rcases hrev : (wordToInc 0 w.1).reverse with _ | ⟨a, t⟩
    · rw [hrev] at hhd; simp at hhd
    · rw [hrev] at hhd; simpa using Option.some.inj hhd
  have hper : perimeter lam.2 = n := by
    rw [perimeter_def, hlargest, hcard]
    have hsum := length_eq_count_false_add_count_true w.1; rw [w.2.1] at hsum; omega
  exact mem_H_iff_pos.mpr ⟨hlam_pos, hper⟩

/-- Explicit bijection between $\mathcal{H}_n$ and $\Lambda_n$ (Lemma `lem:01sequence`). -/
def equivLambdaSeq (n : ℕ) : { lam : SizedPartition // lam ∈ H n } ≃ LambdaSeq n where
  toFun lam := ⟨partsToWord (partsList lam.1.2), mem_lambdaSeq_of_H lam⟩
  invFun w :=
    ⟨ofPosSortedList (wordToParts w.1) (fun _ ha ↦ pos_of_mem_wordToParts w.2.2.1 ha),
      mem_H_of_lambdaSeq w⟩
  left_inv lam := by
    apply Subtype.ext
    have hparts : partsList (ofPosSortedList (wordToParts (partsToWord (partsList lam.1.2)))
        (fun _ ha ↦ pos_of_mem_wordToParts (mem_lambdaSeq_of_H lam).2.1 ha)).2 =
        partsList lam.1.2 := by
      rw [partsList_ofPosSortedList _ _ (sortedGE_wordToParts _),
        wordToParts_partsToWord (sortedGE_partsList lam.1.2)]
    obtain ⟨hm, hheq⟩ := partsList_eq_iff_eq.mp hparts
    exact Sigma.ext hm hheq
  right_inv w := by
    apply Subtype.ext
    dsimp only
    rw [partsList_ofPosSortedList _ _ (sortedGE_wordToParts w.1)]
    exact partsToWord_wordToParts (Or.inr w.2.2.2)

@[simp] theorem equivLambdaSeq_apply_val (n : ℕ) (lam : { lam : SizedPartition // lam ∈ H n }) :
    (equivLambdaSeq n lam).1 = partsToWord (partsList lam.1.2) := by rfl

@[simp] theorem equivLambdaSeq_symm_apply_partsList (n : ℕ) (w : LambdaSeq n) :
    partsList ((equivLambdaSeq n).symm w).1.2 = wordToParts w.1 := by
  change partsList (ofPosSortedList (wordToParts w.1) _).2 = wordToParts w.1
  exact partsList_ofPosSortedList _ _ (sortedGE_wordToParts w.1)

theorem equivLambdaSeq_symm_apply_fst (n : ℕ) (w : LambdaSeq n) :
    ((equivLambdaSeq n).symm w).1.1 = (wordToParts w.1).sum := by
  change (ofPosSortedList (wordToParts w.1) _).1 = (wordToParts w.1).sum
  exact ofPosSortedList_fst _ _

instance instFintypeLambdaSeq (n : ℕ) : Fintype (LambdaSeq n) :=
  Fintype.ofEquiv { lam : SizedPartition // lam ∈ H n } (equivLambdaSeq n)

/-- For `1 ≤ n`, deleting `w[0] = false` and `w[n] = true` identifies `LambdaSeq n` with
`Fin (n - 1) → Bool`. -/
def lambdaSeqEquivFun (n : ℕ) (hn : 1 ≤ n) : LambdaSeq n ≃ (Fin (n - 1) → Bool) where
  toFun w i := w.1[i.val + 1]'(by rw [w.2.1]; omega)
  invFun f :=
    ⟨false :: List.ofFn f ++ [true], by
      refine ⟨by simp; omega, rfl, ?_⟩
      rw [List.cons_append, List.getLast?_cons_of_ne_nil (by simp)]; simp⟩
  left_inv w := by
    apply Subtype.ext
    apply List.ext_getElem (by simp [w.2.1]; omega)
    intro i hi1 hi2
    rcases i with _ | i
    · simpa using (lambdaSeq_getElem_zero w).symm
    · by_cases hin : i < n - 1
      · simp [List.cons_append, List.getElem_append_left, hin]
      · have hin' : i = n - 1 := by rw [w.2.1] at hi2; omega
        subst hin'
        have hlen : (List.ofFn (fun j : Fin (n - 1) ↦
            w.1[j.val + 1]'(by rw [w.2.1]; omega))).length = n - 1 := by simp
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen])]
        have hidx : n - 1 - (List.ofFn (fun j : Fin (n - 1) ↦
            w.1[j.val + 1]'(by rw [w.2.1]; omega))).length = 0 := by omega
        simp only [hidx, List.getElem_singleton]
        have hlast := lambdaSeq_getElem_last w
        have heq : n - 1 + 1 = n := by omega
        simpa [heq] using hlast.symm
  right_inv f := by ext i; simp [List.cons_append, List.getElem_append_left]

@[simp] theorem lambdaSeqEquivFun_apply (n : ℕ) (hn : 1 ≤ n) (w : LambdaSeq n)
    (i : Fin (n - 1)) :
    lambdaSeqEquivFun n hn w i = w.1[i.val + 1]'(by rw [w.2.1]; omega) := by rfl

@[simp] theorem lambdaSeqEquivFun_symm_apply_val (n : ℕ) (hn : 1 ≤ n)
    (f : Fin (n - 1) → Bool) :
    ((lambdaSeqEquivFun n hn).symm f).1 = false :: List.ofFn f ++ [true] := by rfl

theorem card_lambdaSeq {n : ℕ} (hn : 1 ≤ n) : Fintype.card (LambdaSeq n) = 2 ^ (n - 1) := by
  rw [Fintype.card_congr (lambdaSeqEquivFun n hn), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

theorem card_H {n : ℕ} (hn : 1 ≤ n) : (H n).card = 2 ^ (n - 1) := by
  rw [← Fintype.card_coe (H n), Fintype.card_congr (equivLambdaSeq n), card_lambdaSeq hn]

/-! ### Partition statistics on 01-sequences -/

theorem count_eq_length_filter {α : Type*} [BEq α] [LawfulBEq α] (a : α) (L : List α) :
    L.count a = (L.filter (· == a)).length := by
  induction L with
  | nil => simp
  | cons x t ih =>
    by_cases hx : x = a
    · subst hx; simp [ih]
    · simp [List.count_cons, beq_false_of_ne hx, ih]

/-- Number of `true` (`1`) entries in a 01-sequence `w`, corresponding to $\ell(\lambda)$. -/
def seqLen (w : List Bool) : ℕ := w.count true

theorem seqLen_def (w : List Bool) : seqLen w = w.count true := by rfl
@[simp] theorem seqLen_nil : seqLen [] = 0 := by rfl
@[simp] theorem seqLen_cons_true (w : List Bool) : seqLen (true :: w) = seqLen w + 1 := by
  simp [seqLen_def]
@[simp] theorem seqLen_cons_false (w : List Bool) : seqLen (false :: w) = seqLen w := by
  simp [seqLen_def]
@[simp] theorem seqLen_append (u v : List Bool) : seqLen (u ++ v) = seqLen u + seqLen v := by
  simp [seqLen_def, List.count_append]

theorem seqLen_eq_card_fin (w : List Bool) :
    seqLen w = #{i : Fin w.length | w[i.val] = true} := by
  rw [seqLen_def, count_eq_length_filter, length_filter_eq_card_fin]; simp

theorem seqLen_eq_card_fin_of_head? {w : List Bool} (hw : w.head? = some false) :
    seqLen w = #{i : Fin w.length | 1 ≤ i.val ∧ w[i.val] = true} := by
  rw [seqLen_eq_card_fin]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hi ↦ ⟨?_, hi⟩, And.right⟩
  by_contra h0
  rcases w with _ | ⟨b, t⟩
  · simp at hw
  · simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have : i.val = 0 := by omega
    simp [this] at hi

theorem card_parts_eq_seqLen {n : ℕ} (lam : { lam : SizedPartition // lam ∈ H n }) :
    lam.1.2.parts.card = seqLen (equivLambdaSeq n lam).1 := by
  rw [equivLambdaSeq_apply_val, seqLen_def, partsToWord_def, count_true_incToWord,
    List.length_reverse, length_partsList]

/-- Recursive count of adjacent `(true, true)` pairs in a `List Bool`. -/
def listBoolRep : List Bool → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = true ∧ b = true then 1 else 0) + listBoolRep (b :: t)

@[simp] theorem listBoolRep_nil : listBoolRep [] = 0 := by rfl
@[simp] theorem listBoolRep_singleton (a : Bool) : listBoolRep [a] = 0 := by rfl
@[simp] theorem listBoolRep_cons_cons (a b : Bool) (t : List Bool) :
    listBoolRep (a :: b :: t) = (if a = true ∧ b = true then 1 else 0) + listBoolRep (b :: t) := by
  rfl

@[simp] theorem listBoolRep_cons_false (w : List Bool) :
    listBoolRep (false :: w) = listBoolRep w := by
  cases w <;> simp

@[simp] theorem listBoolRep_replicate_false_append (k : ℕ) (w : List Bool) :
    listBoolRep (List.replicate k false ++ w) = listBoolRep w := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ, List.cons_append] using ih

/-- Number of adjacent `11` pairs $\widetilde{\mathrm{rep}}(w)$ in a 01-sequence `w`. -/
def seqRep (w : List Bool) : ℕ :=
  #{i : Fin (w.length - 1) | w[i.val] = true ∧ w[i.val + 1] = true}

theorem seqRep_def (w : List Bool) :
    seqRep w = #{i : Fin (w.length - 1) | w[i.val] = true ∧ w[i.val + 1] = true} := by rfl

theorem seqRep_eq_listBoolRep (w : List Bool) : seqRep w = listBoolRep w := by
  rw [seqRep_def]
  induction w with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [listBoolRep_cons_cons]
      have hsplit := Fin.card_filter_univ_succ' (p := fun i : Fin (s.length + 1) ↦
        (a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt) = true ∧
          (a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1) = true)
      have htail : #{x : Fin s.length | (a :: b :: s)[x.succ.val]'(by simp) = true ∧
          (a :: b :: s)[x.succ.val + 1]'(by simp) = true} =
          #{i : Fin s.length | (b :: s)[i.val] = true ∧ (b :: s)[i.val + 1] = true} := by
        congr 1
      have hhead : #{i : Fin ((a :: b :: s).length - 1) |
          (a :: b :: s)[i.val] = true ∧ (a :: b :: s)[i.val + 1] = true} =
          #{i : Fin (s.length + 1) |
            (a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt) = true ∧
              (a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1) = true} := by
        congr 1
      rw [hhead, hsplit, htail, ← ih]; simp

private theorem listRep_reverse (L : List ℕ) : listRep L.reverse = listRep L := by
  rw [listRep_eq_card_fin, listRep_eq_card_fin]
  refine Finset.card_equiv
    ((finCongr (congrArg (· - 1) List.length_reverse)).trans Fin.revPerm) fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, finCongr_apply,
    Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
  have hi : i.val < L.reverse.length - 1 := i.isLt
  have hlen : L.reverse.length = L.length := List.length_reverse
  have h1 : L.length - 1 - i.val = L.length - 1 - (i.val + 1) + 1 := by omega
  rw [List.getElem_reverse, List.getElem_reverse]
  simp only [h1, eq_comm]

private theorem listBoolRep_true_incToWord (a : ℕ) (as : List ℕ) (hsort : as.SortedLE)
    (hle : ∀ b ∈ as, a ≤ b) : listBoolRep (true :: incToWord a as) = listRep (a :: as) := by
  induction as generalizing a with
  | nil => simp
  | cons b t ih =>
    have hpair := List.sortedLE_iff_pairwise.mp hsort
    rw [List.pairwise_cons] at hpair
    have hih := ih b (List.sortedLE_iff_pairwise.mpr hpair.2) hpair.1
    rcases eq_or_lt_of_le (hle b List.mem_cons_self) with rfl | hlt
    · simp only [incToWord_cons, Nat.sub_self, List.replicate_zero, List.nil_append,
        List.singleton_append, listBoolRep_cons_cons, true_and, ↓reduceIte, listRep_cons_cons]
      omega
    · have hk : b - a = (b - a - 1) + 1 := by omega
      rw [incToWord_cons, hk, List.replicate_succ, List.cons_append, List.cons_append,
        listBoolRep_cons_cons]
      have hne : a ≠ b := by omega
      simp [hne, hih]

theorem rep_eq_seqRep {n : ℕ} (lam : { lam : SizedPartition // lam ∈ H n }) :
    rep lam.1.2 = seqRep (equivLambdaSeq n lam).1 := by
  rw [equivLambdaSeq_apply_val, seqRep_eq_listBoolRep, partsToWord_def, rep_def, ← listRep_reverse]
  have hsort : (partsList lam.1.2).reverse.SortedLE :=
    List.sortedLE_iff_pairwise.mpr
      (List.pairwise_reverse.mpr (sortedGE_partsList lam.1.2).pairwise)
  rcases hA : (partsList lam.1.2).reverse with _ | ⟨a, as⟩
  · simp
  · have hpair := List.sortedLE_iff_pairwise.mp (hA ▸ hsort)
    rw [List.pairwise_cons] at hpair
    rw [incToWord_cons, List.append_assoc, listBoolRep_replicate_false_append,
      List.singleton_append]
    exact (listBoolRep_true_incToWord a as
      (List.sortedLE_iff_pairwise.mpr hpair.2) hpair.1).symm

/-- Number of `false` (`0`) entries strictly before index `i` in `w`. -/
def zerosBefore (w : List Bool) (i : ℕ) : ℕ := (w.take i).count false

theorem zerosBefore_def (w : List Bool) (i : ℕ) : zerosBefore w i = (w.take i).count false := by rfl
@[simp] theorem zerosBefore_zero (w : List Bool) : zerosBefore w 0 = 0 := by simp [zerosBefore_def]
@[simp] theorem zerosBefore_nil (i : ℕ) : zerosBefore [] i = 0 := by simp [zerosBefore_def]
@[simp] theorem zerosBefore_cons_false (w : List Bool) (i : ℕ) :
    zerosBefore (false :: w) (i + 1) = zerosBefore w i + 1 := by simp [zerosBefore_def]
@[simp] theorem zerosBefore_cons_true (w : List Bool) (i : ℕ) :
    zerosBefore (true :: w) (i + 1) = zerosBefore w i := by simp [zerosBefore_def]

theorem zerosBefore_append (u v : List Bool) (i : ℕ) :
    zerosBefore (u ++ v) (u.length + i) = u.count false + zerosBefore v i := by
  simp [zerosBefore_def, List.take_append, List.count_append,
    List.take_of_length_le (Nat.le_add_right u.length i)]

theorem zerosBefore_append_of_le {u v : List Bool} {i : ℕ} (hi : i ≤ u.length) :
    zerosBefore (u ++ v) i = zerosBefore u i := by
  simp [zerosBefore_def, List.take_append_of_le_length hi]

theorem zerosBefore_le (w : List Bool) (i : ℕ) : zerosBefore w i ≤ w.count false := by
  rw [zerosBefore_def]; exact List.Sublist.count_le false (List.take_sublist i w)

theorem zerosBefore_mono {w : List Bool} {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    zerosBefore w i₁ ≤ zerosBefore w i₂ := by
  rw [zerosBefore_def, zerosBefore_def]
  exact List.Sublist.count_le false
    (by simpa [List.take_take, h] using List.take_sublist i₁ (w.take i₂))

theorem zerosBefore_succ_of_true {w : List Bool} {i : ℕ} (hi : i < w.length)
    (hwi : w[i] = true) : zerosBefore w (i + 1) = zerosBefore w i := by
  rw [zerosBefore_def, zerosBefore_def, List.take_add_one, List.getElem?_eq_getElem hi, hwi]
  simp [List.count_append]

theorem zerosBefore_succ_of_false {w : List Bool} {i : ℕ} (hi : i < w.length)
    (hwi : w[i] = false) : zerosBefore w (i + 1) = zerosBefore w i + 1 := by
  rw [zerosBefore_def, zerosBefore_def, List.take_add_one, List.getElem?_eq_getElem hi, hwi]
  simp [List.count_append]

theorem zerosBefore_lt_of_false {w : List Bool} {i₁ i₂ : ℕ} (hi1 : i₁ < i₂) (hi2 : i₂ ≤ w.length)
    (hf : w[i₁]'(by omega) = false) : zerosBefore w i₁ < zerosBefore w i₂ := by
  have hsucc := zerosBefore_succ_of_false (by omega) hf
  have hle := zerosBefore_mono (w := w) (i₁ := i₁ + 1) (i₂ := i₂) (by omega)
  omega

theorem length_filter_wordToInc (c : ℕ) (w : List Bool) (P : ℕ → Prop) [DecidablePred P] :
    ((wordToInc c w).filter (fun x ↦ decide (P x))).length =
      #{i : Fin w.length | w[i.val] = true ∧ P (c + zerosBefore w i.val)} := by
  induction w generalizing c with
  | nil => simp
  | cons b t ih =>
    have hsplit := Fin.card_filter_univ_succ' (p := fun i : Fin (t.length + 1) ↦
      (b :: t)[i.val] = true ∧ P (c + zerosBefore (b :: t) i.val))
    cases b with
    | false =>
      have htail : #{x : Fin t.length | (false :: t)[x.succ.val] = true ∧
          P (c + zerosBefore (false :: t) x.succ.val)} =
          #{i : Fin t.length | t[i.val] = true ∧ P ((c + 1) + zerosBefore t i.val)} := by
        congr 1; ext j; simp [Nat.add_assoc, Nat.add_comm]
      rw [wordToInc_cons_false, ih (c + 1), ← htail]
      change _ = #{i : Fin (t.length + 1) |
        (false :: t)[i.val] = true ∧ P (c + zerosBefore (false :: t) i.val)}
      rw [hsplit]; simp
    | true =>
      have htail : #{x : Fin t.length | (true :: t)[x.succ.val] = true ∧
          P (c + zerosBefore (true :: t) x.succ.val)} =
          #{i : Fin t.length | t[i.val] = true ∧ P (c + zerosBefore t i.val)} := by
        congr 1
      rw [wordToInc_cons_true, List.filter_cons]
      change _ = #{i : Fin (t.length + 1) |
        (true :: t)[i.val] = true ∧ P (c + zerosBefore (true :: t) i.val)}
      rw [hsplit, htail, ← ih c]
      by_cases hPc : P c <;> simp [hPc, add_comm]

theorem count_wordToInc (c : ℕ) (w : List Bool) (a : ℕ) :
    (wordToInc c w).count a =
      #{i : Fin w.length | w[i.val] = true ∧ c + zerosBefore w i.val = a} := by
  rw [count_eq_length_filter]
  have hfilt : (wordToInc c w).filter (· == a) =
      (wordToInc c w).filter (fun x ↦ decide (x = a)) := by
    congr 1
  rw [hfilt, length_filter_wordToInc c w (fun x ↦ x = a)]

/-- Number of `1` entries in `w` having an even number of `0`s strictly to their left,
corresponding to $\mathrm{even}(\lambda)$. -/
def seqEven (w : List Bool) : ℕ :=
  #{i : Fin w.length | 1 ≤ i.val ∧ w[i.val] = true ∧ Even (zerosBefore w i.val)}

theorem seqEven_def (w : List Bool) :
    seqEven w =
      #{i : Fin w.length | 1 ≤ i.val ∧ w[i.val] = true ∧ Even (zerosBefore w i.val)} := by rfl

theorem evenCount_eq_seqEven {n : ℕ} (lam : { lam : SizedPartition // lam ∈ H n }) :
    evenCount lam.1.2 = seqEven (equivLambdaSeq n lam).1 := by
  set w := equivLambdaSeq n lam
  have hL : partsList lam.1.2 = wordToParts w.1 := by
    rw [← equivLambdaSeq_symm_apply_partsList n w, Equiv.symm_apply_apply]
  rw [evenCount_def, ← coe_partsList lam.1.2, Multiset.filter_coe, Multiset.coe_card, hL,
    wordToParts_def, List.filter_reverse, List.length_reverse]
  have hfilt : (wordToInc 0 w.1).filter (fun x ↦ decide (Even x)) =
      (wordToInc 0 w.1).filter (fun a ↦ decide (Even a)) := rfl
  rw [hfilt, length_filter_wordToInc 0 w.1 Even, seqEven_def]
  congr 1; ext i
  simp only [Nat.zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hwt, hev⟩ ↦ ⟨?_, hwt, hev⟩, fun ⟨_, hwt, hev⟩ ↦ ⟨hwt, hev⟩⟩
  by_contra h0
  have hi0 : i.val = 0 := by omega
  simp [hi0, lambdaSeq_getElem_zero w] at hwt

/-- Number of `1` entries at index `i ≥ 2` whose number of preceding `0`s is not congruent to
`1` mod `d + 1`, corresponding to $\mathrm{mod}'_d(\lambda)$. -/
def seqModCompl (d : ℕ) (w : List Bool) : ℕ :=
  #{i : Fin w.length |
    2 ≤ i.val ∧ w[i.val] = true ∧ ¬ (zerosBefore w i.val ≡ 1 [MOD d + 1])}

theorem seqModCompl_def (d : ℕ) (w : List Bool) :
    seqModCompl d w = #{i : Fin w.length |
      2 ≤ i.val ∧ w[i.val] = true ∧ ¬ (zerosBefore w i.val ≡ 1 [MOD d + 1])} := by rfl

@[simp] theorem seqModCompl_one_of_head? {w : List Bool} (hw : w.head? = some false) :
    seqModCompl 1 w = seqEven w := by
  rw [seqModCompl_def, seqEven_def]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    show ¬ (zerosBefore w i.val ≡ 1 [MOD 2]) ↔ Even (zerosBefore w i.val) by
      simp [Nat.ModEq, Nat.even_iff]]
  refine ⟨fun ⟨hi2, hwt, hev⟩ ↦ ⟨by omega, hwt, hev⟩, fun ⟨hi1, hwt, hev⟩ ↦ ⟨?_, hwt, hev⟩⟩
  by_contra hi2
  rcases w with _ | ⟨b, t⟩
  · simp at hw
  · simp only [List.head?_cons, Option.some.injEq] at hw
    subst hw
    have : i.val = 1 := by omega
    simp [this] at hev

theorem modComplCount_eq_seqModCompl {n : ℕ} (d : ℕ)
    (lam : { lam : SizedPartition // lam ∈ H n }) :
    modComplCount d lam.1.2 = seqModCompl d (equivLambdaSeq n lam).1 := by
  set w := equivLambdaSeq n lam
  have hL : partsList lam.1.2 = wordToParts w.1 := by
    rw [← equivLambdaSeq_symm_apply_partsList n w, Equiv.symm_apply_apply]
  rw [modComplCount_eq_filter, ← coe_partsList lam.1.2, Multiset.filter_coe, Multiset.coe_card,
    hL, wordToParts_def, List.filter_reverse, List.length_reverse]
  have hfilt : (wordToInc 0 w.1).filter (fun x ↦ decide (¬ (x ≡ 1 [MOD d + 1]))) =
      (wordToInc 0 w.1).filter (fun a ↦ decide (¬ (a ≡ 1 [MOD d + 1]))) := rfl
  rw [hfilt, length_filter_wordToInc 0 w.1 (fun a ↦ ¬ (a ≡ 1 [MOD d + 1])), seqModCompl_def]
  congr 1; ext i
  simp only [Nat.zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hwt, hmod⟩ ↦ ⟨?_, hwt, hmod⟩, fun ⟨_, hwt, hmod⟩ ↦ ⟨hwt, hmod⟩⟩
  by_contra h2
  rcases Nat.lt_trichotomy i.val 1 with hi0 | hi1 | _
  · have : i.val = 0 := by omega
    simp [this, lambdaSeq_getElem_zero w] at hwt
  · rcases hweq : w.1 with _ | ⟨b, t⟩
    · exact absurd hweq (lambdaSeq_ne_nil w)
    · have hb : b = false := by have := w.2.2.1; rw [hweq] at this; simpa using this
      subst hb
      have hz1 : zerosBefore w.1 i.val = 1 := by rw [zerosBefore_def, hi1, hweq]; simp
      rw [hz1] at hmod
      exact hmod rfl
  · omega

/-- Checks whether `true` appears within the first `d` positions of `w`. -/
def hasTrueWithin : ℕ → List Bool → Bool
  | 0, _ => false
  | _ + 1, [] => false
  | _ + 1, true :: _ => true
  | d + 1, false :: t => hasTrueWithin d t

@[simp] theorem hasTrueWithin_zero (w : List Bool) : hasTrueWithin 0 w = false := by rfl
@[simp] theorem hasTrueWithin_succ_nil (d : ℕ) : hasTrueWithin (d + 1) [] = false := by rfl
@[simp] theorem hasTrueWithin_nil (d : ℕ) : hasTrueWithin d [] = false := by
  cases d <;> rfl
@[simp] theorem hasTrueWithin_succ_true (d : ℕ) (t : List Bool) :
    hasTrueWithin (d + 1) (true :: t) = true := by rfl
@[simp] theorem hasTrueWithin_succ_false (d : ℕ) (t : List Bool) :
    hasTrueWithin (d + 1) (false :: t) = hasTrueWithin d t := by rfl

theorem hasTrueWithin_iff (d : ℕ) (w : List Bool) :
    hasTrueWithin d w = true ↔ ∃ m < d, w[m]? = some true := by
  induction d generalizing w with
  | zero => simp
  | succ d ih =>
    cases w with
    | nil => simp
    | cons b t =>
      cases b with
      | true =>
        simp only [hasTrueWithin_succ_true, true_iff]
        exact ⟨0, Nat.zero_lt_succ d, by simp⟩
      | false =>
        rw [hasTrueWithin_succ_false, ih t]
        refine ⟨fun ⟨m, hm, htm⟩ ↦ ⟨m + 1, by omega, by simpa using htm⟩,
          fun ⟨m, hm, htm⟩ ↦ ?_⟩
        rcases m with _ | m
        · simp at htm
        · exact ⟨m, by omega, by simpa using htm⟩

theorem hasTrueWithin_append_of_true (d : ℕ) (u v : List Bool) (h : hasTrueWithin d u = true) :
    hasTrueWithin d (u ++ v) = true := by
  rw [hasTrueWithin_iff] at h ⊢
  rcases h with ⟨m, hm, hum⟩
  refine ⟨m, hm, ?_⟩
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hum).1]
  exact hum

theorem hasTrueWithin_replicate_false_true (d k : ℕ) (v : List Bool) :
    hasTrueWithin d (List.replicate k false ++ true :: v) = decide (k < d) := by
  induction d generalizing k with
  | zero => simp
  | succ d ih =>
    cases k with
    | zero => simp
    | succ k => simp [List.replicate_succ, ih k]

theorem hasTrueWithin_of_count_false_lt {d : ℕ} (hd : 1 ≤ d) {u : List Bool}
    (hu : u.count false < d) (htrue : true ∈ u) : hasTrueWithin d u = true := by
  induction u generalizing d with
  | nil => simp at htrue
  | cons b t ih =>
    rcases d with _ | d'
    · omega
    · cases b with
      | true => simp
      | false =>
        simp only [List.count_cons_self] at hu
        rw [hasTrueWithin_succ_false]
        exact ih (by omega) (by omega) (by simpa using htrue)

/-- Recursive count of all `true` entries in `w` followed by another `true` within `d` steps. -/
def listBoolDifAll (d : ℕ) : List Bool → ℕ
  | [] => 0
  | false :: t => listBoolDifAll d t
  | true :: t => (if hasTrueWithin d t = true then 1 else 0) + listBoolDifAll d t

@[simp] theorem listBoolDifAll_nil (d : ℕ) : listBoolDifAll d [] = 0 := by rfl
@[simp] theorem listBoolDifAll_cons_false (d : ℕ) (t : List Bool) :
    listBoolDifAll d (false :: t) = listBoolDifAll d t := by rfl
@[simp] theorem listBoolDifAll_cons_true (d : ℕ) (t : List Bool) :
    listBoolDifAll d (true :: t) =
      (if hasTrueWithin d t = true then 1 else 0) + listBoolDifAll d t := by rfl

@[simp] theorem listBoolDifAll_replicate_false_append (d k : ℕ) (w : List Bool) :
    listBoolDifAll d (List.replicate k false ++ w) = listBoolDifAll d w := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ, List.cons_append] using ih

theorem listBoolDifAll_append_le (d : ℕ) (u v : List Bool) :
    listBoolDifAll d u + listBoolDifAll d v ≤ listBoolDifAll d (u ++ v) := by
  induction u with
  | nil => simp
  | cons b t ih =>
    cases b with
    | false => simpa using ih
    | true =>
      simp only [List.cons_append, listBoolDifAll_cons_true]
      by_cases h : hasTrueWithin d t = true
      · simp [h, hasTrueWithin_append_of_true d t v h]; omega
      · simp [h]; omega

/-- Number of indices `1 ≤ i < w.length - 1` with `w[i] = true` whose next `true` occurs at
`i + k` with `1 ≤ k ≤ d`, corresponding to $\mathrm{dif}_d(\lambda)$. -/
def seqDif (d : ℕ) (w : List Bool) : ℕ :=
  #{i : Fin (w.length - 1) |
    1 ≤ i.val ∧ w[i.val] = true ∧
      ∃ k ∈ (Finset.Icc 1 d : Finset ℕ), w[i.val + k]? = some true ∧
        ∀ j < k, 1 ≤ j → w[i.val + j]? = some false}

theorem seqDif_def (d : ℕ) (w : List Bool) :
    seqDif d w = #{i : Fin (w.length - 1) |
      1 ≤ i.val ∧ w[i.val] = true ∧
        ∃ k ∈ (Finset.Icc 1 d : Finset ℕ), w[i.val + k]? = some true ∧
          ∀ j < k, 1 ≤ j → w[i.val + j]? = some false} := by rfl

private theorem exists_min_true_iff_hasTrueWithin (d : ℕ) (v : List Bool) :
    (∃ k ∈ Finset.Icc 1 d, v[k - 1]? = some true ∧ ∀ j < k, 1 ≤ j → v[j - 1]? = some false) ↔
      hasTrueWithin d v = true := by
  rw [hasTrueWithin_iff]
  refine ⟨fun ⟨k, hk, hvk, _⟩ ↦ ⟨k - 1, by have := Finset.mem_Icc.mp hk; omega, hvk⟩, ?_⟩
  rintro ⟨m, hm, hvm⟩
  let S : Finset ℕ := (Finset.Icc 1 d).filter fun k ↦ v[k - 1]? = some true
  have hS : S.Nonempty := ⟨m + 1, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by simpa using hvm⟩⟩
  let k₀ := S.min' hS
  have hk₀ := Finset.mem_filter.mp (Finset.min'_mem S hS)
  refine ⟨k₀, hk₀.1, hk₀.2, fun j hjk hj1 ↦ ?_⟩
  have hj_mem : j ∈ Finset.Icc 1 d :=
    Finset.mem_Icc.mpr ⟨hj1, by have := (Finset.mem_Icc.mp hk₀.1).2; omega⟩
  have hvne : v[j - 1]? ≠ some true := fun h ↦ by
    have := Finset.min'_le S j (Finset.mem_filter.mpr ⟨hj_mem, h⟩); omega
  have hlt : j - 1 < v.length := by
    have := (List.getElem?_eq_some_iff.mp hk₀.2).1; omega
  rw [List.getElem?_eq_getElem hlt] at hvne ⊢
  cases hv : v[j - 1] <;> simp_all

private theorem listBoolDifAll_eq_card_fin (d : ℕ) (t : List Bool) :
    listBoolDifAll d t =
      #{j : Fin t.length | t[j.val] = true ∧ hasTrueWithin d (t.drop (j.val + 1)) = true} := by
  induction t with
  | nil => simp
  | cons b s ih =>
    have hsplit := Fin.card_filter_univ_succ' (p := fun j : Fin (s.length + 1) ↦
      (b :: s)[j.val] = true ∧ hasTrueWithin d ((b :: s).drop (j.val + 1)) = true)
    have htail : #{x : Fin s.length | (b :: s)[x.succ.val] = true ∧
        hasTrueWithin d ((b :: s).drop (x.succ.val + 1)) = true} =
        #{j : Fin s.length | s[j.val] = true ∧ hasTrueWithin d (s.drop (j.val + 1)) = true} := by
      congr 1
    change _ = #{j : Fin (s.length + 1) |
      (b :: s)[j.val] = true ∧ hasTrueWithin d ((b :: s).drop (j.val + 1)) = true}
    rw [hsplit, htail, ← ih]
    cases b with
    | false => simp
    | true => by_cases h : hasTrueWithin d s = true <;> simp [h]

theorem seqDif_cons (d : ℕ) (a : Bool) (t : List Bool) :
    seqDif d (a :: t) = listBoolDifAll d t := by
  rw [seqDif_def, listBoolDifAll_eq_card_fin]
  refine Finset.card_bij
    (fun (i : Fin ((a :: t).length - 1)) _ ↦
      ⟨i.val - 1, by
        have := i.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this; omega⟩)
    ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hi with ⟨hi1, hwi, k, hk, hwk, hwf⟩
    refine ⟨?_, ?_⟩
    · have hq : t[i.val - 1]? = some true := by
        have hget := List.getElem?_eq_getElem (l := a :: t) (i := i.val) (by have := i.isLt; omega)
        rw [hwi, ← Nat.sub_add_cancel hi1, List.getElem?_cons_succ] at hget
        exact hget
      have hlt : i.val - 1 < t.length := by
        have := i.isLt; simp only [List.length_cons, Nat.add_sub_cancel] at this; omega
      rw [List.getElem?_eq_getElem hlt, Option.some.injEq] at hq
      exact hq
    · rw [← exists_min_true_iff_hasTrueWithin]
      refine ⟨k, hk, ?_, fun j hjk hj1 ↦ ?_⟩
      · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        rw [List.getElem?_drop,
          show (i.val - 1) + 1 + (k - 1) = (i.val + k) - 1 from by omega]
        have hwk' := hwk
        rw [show i.val + k = ((i.val + k) - 1) + 1 from by omega, List.getElem?_cons_succ] at hwk'
        exact hwk'
      · rw [List.getElem?_drop,
          show (i.val - 1) + 1 + (j - 1) = (i.val + j) - 1 from by omega]
        have hwf' := hwf j hjk hj1
        rw [show i.val + j = ((i.val + j) - 1) + 1 from by omega, List.getElem?_cons_succ] at hwf'
        exact hwf'
  · intro i₁ hi₁ i₂ hi₂ h
    have hi1 : 1 ≤ i₁.val := (Finset.mem_filter.mp hi₁).2.1
    have hi2 : 1 ≤ i₂.val := (Finset.mem_filter.mp hi₂).2.1
    have hval := congrArg Fin.val h
    dsimp at hval
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj with ⟨hjt, hdrop⟩
    rw [← exists_min_true_iff_hasTrueWithin] at hdrop
    rcases hdrop with ⟨k, hk, hvk, hvf⟩
    have hvk_lt : k - 1 < (t.drop (j.val + 1)).length := (List.getElem?_eq_some_iff.mp hvk).1
    have hj_lt : j.val + 1 < t.length := by rw [List.length_drop] at hvk_lt; omega
    refine ⟨⟨j.val + 1, by simpa using hj_lt⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨by omega, by simpa using hjt, k, hk, ?_, fun m hmk hm1 ↦ ?_⟩
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [List.getElem?_drop] at hvk
      rw [show (j.val + 1) + k = (j.val + 1 + (k - 1)) + 1 from by omega,
        List.getElem?_cons_succ]
      exact hvk
    · have hm := hvf m hmk hm1
      rw [List.getElem?_drop] at hm
      rw [show (j.val + 1) + m = (j.val + 1 + (m - 1)) + 1 from by omega,
        List.getElem?_cons_succ]
      exact hm

/-- Recursive count of adjacent pairs `b - a < d` in a weakly increasing list `A`. -/
def listIncDifCount (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if b - a < d then 1 else 0) + listIncDifCount d (b :: t)

theorem listIncDifCount_def (d : ℕ) (L : List ℕ) :
    listIncDifCount d L = match L with
      | [] => 0
      | [_] => 0
      | a :: b :: t => (if b - a < d then 1 else 0) + listIncDifCount d (b :: t) := by
  cases L with
  | nil => rfl
  | cons a t => cases t <;> rfl

@[simp] theorem listIncDifCount_nil (d : ℕ) : listIncDifCount d [] = 0 := by rfl
@[simp] theorem listIncDifCount_singleton (d a : ℕ) : listIncDifCount d [a] = 0 := by rfl
@[simp] theorem listIncDifCount_cons_cons (d a b : ℕ) (t : List ℕ) :
    listIncDifCount d (a :: b :: t) =
      (if b - a < d then 1 else 0) + listIncDifCount d (b :: t) := by rfl

private theorem listIncDifCount_eq_card_fin (d : ℕ) (A : List ℕ) :
    listIncDifCount d A = #{i : Fin (A.length - 1) | A[i.val + 1] - A[i.val] < d} := by
  induction A with
  | nil => simp
  | cons a t ih =>
    cases t with
    | nil => simp
    | cons b s =>
      rw [listIncDifCount_cons_cons, ih]
      have hsplit := Fin.card_filter_univ_succ' (p := fun i : Fin (s.length + 1) ↦
        (a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1) -
          (a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt) < d)
      have htail : #{x : Fin s.length | (a :: b :: s)[x.succ.val + 1]'(by simp) -
          (a :: b :: s)[x.succ.val]'(by simp) < d} =
          #{i : Fin s.length | (b :: s)[i.val + 1] - (b :: s)[i.val] < d} := by congr 1
      have hhead : #{i : Fin ((a :: b :: s).length - 1) |
          (a :: b :: s)[i.val + 1] - (a :: b :: s)[i.val] < d} =
          #{i : Fin (s.length + 1) |
            (a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1) -
              (a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt) < d} := by congr 1
      rw [hhead, hsplit, htail]; simp

private theorem listDifCount_reverse (d : ℕ) (A : List ℕ) :
    listDifCount d A.reverse = listIncDifCount d A := by
  rw [listDifCount_eq_card_fin, listIncDifCount_eq_card_fin]
  refine Finset.card_equiv
    ((finCongr (congrArg (· - 1) List.length_reverse)).trans Fin.revPerm) fun i ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.trans_apply, finCongr_apply,
    Fin.revPerm_apply, Fin.val_rev, Fin.val_cast]
  have hi : i.val < A.reverse.length - 1 := i.isLt
  have hlen : A.reverse.length = A.length := List.length_reverse
  have h1 : A.length - 1 - i.val = A.length - 1 - (i.val + 1) + 1 := by omega
  rw [List.getElem_reverse, List.getElem_reverse]
  simp only [h1]

theorem listBoolDifAll_incToWord (d c : ℕ) (A : List ℕ) (hsort : A.SortedLE)
    (hle : ∀ a ∈ A, c ≤ a) : listBoolDifAll d (incToWord c A) = listIncDifCount d A := by
  induction A generalizing c with
  | nil => simp
  | cons a as ih =>
    have hpair := List.sortedLE_iff_pairwise.mp hsort
    rw [List.pairwise_cons] at hpair
    cases as with
    | nil =>
      rw [incToWord_cons, incToWord_nil, List.append_nil,
        listBoolDifAll_replicate_false_append]
      simp
    | cons b t =>
      have hih := ih a (List.sortedLE_iff_pairwise.mpr hpair.2) hpair.1
      rw [incToWord_cons, List.append_assoc, listBoolDifAll_replicate_false_append,
        List.singleton_append, listBoolDifAll_cons_true]
      have hinc : incToWord a (b :: t) =
          List.replicate (b - a) false ++ true :: incToWord b t := by
        simp [incToWord_cons]
      rw [hinc, hasTrueWithin_replicate_false_true, ← hinc, hih, listIncDifCount_cons_cons]
      simp

theorem difCount_eq_seqDif {n : ℕ} (d : ℕ) (lam : { lam : SizedPartition // lam ∈ H n }) :
    difCount d lam.1.2 = seqDif d (equivLambdaSeq n lam).1 := by
  set w := equivLambdaSeq n lam
  rcases List.head?_eq_some_iff.mp w.2.2.1 with ⟨t, ht⟩
  have h1 : seqDif d w.1 = listBoolDifAll d w.1 := by
    rw [ht, seqDif_cons, listBoolDifAll_cons_false]
  rw [h1, equivLambdaSeq_apply_val, partsToWord_def]
  have hsort : (partsList lam.1.2).reverse.SortedLE :=
    List.sortedLE_iff_pairwise.mpr
      (List.pairwise_reverse.mpr (sortedGE_partsList lam.1.2).pairwise)
  rw [listBoolDifAll_incToWord d 0 _ hsort (fun _ _ ↦ Nat.zero_le _), ← listDifCount_reverse,
    List.reverse_reverse, difCount_def]

/-- Number of distinct part sizes occurring at least twice in `wordToInc 0 w`
(maximal contiguous runs of `true` of length `≥ 2`), corresponding to $\mathrm{rep}^*(\lambda)$. -/
def seqRepVal (w : List Bool) : ℕ :=
  ((wordToInc 0 w).toFinset.filter fun a ↦ 2 ≤ (wordToInc 0 w).count a).card

theorem seqRepVal_def (w : List Bool) :
    seqRepVal w = ((wordToInc 0 w).toFinset.filter fun a ↦ 2 ≤ (wordToInc 0 w).count a).card := by
  rfl

/-- Number of distinct even positive entries in `wordToInc 0 w`, corresponding to
$\mathrm{even}^*(\lambda)$. -/
def seqEvenVal (w : List Bool) : ℕ :=
  ((wordToInc 0 w).toFinset.filter fun a ↦ 0 < a ∧ Even a).card

theorem seqEvenVal_def (w : List Bool) :
    seqEvenVal w = ((wordToInc 0 w).toFinset.filter fun a ↦ 0 < a ∧ Even a).card := by rfl

theorem repVal_eq_seqRepVal {n : ℕ} (lam : { lam : SizedPartition // lam ∈ H n }) :
    repVal lam.1.2 = seqRepVal (equivLambdaSeq n lam).1 := by
  set w := equivLambdaSeq n lam
  have hL : partsList lam.1.2 = wordToParts w.1 := by
    rw [← equivLambdaSeq_symm_apply_partsList n w, Equiv.symm_apply_apply]
  rw [repVal_def, seqRepVal_def]
  have htofin : lam.1.2.parts.toFinset = (wordToInc 0 w.1).toFinset := by
    ext a
    rw [Multiset.mem_toFinset, ← mem_partsList, hL, wordToParts_def, List.mem_toFinset,
      List.mem_reverse]
  have hcnt : ∀ a : ℕ, lam.1.2.parts.count a = (wordToInc 0 w.1).count a := fun a ↦ by
    rw [← coe_partsList lam.1.2, hL, wordToParts_def, Multiset.coe_count, List.count_reverse]
  rw [htofin]; congr 1; ext a; simp [hcnt a]

theorem evenVal_eq_seqEvenVal {n : ℕ} (lam : { lam : SizedPartition // lam ∈ H n }) :
    evenVal lam.1.2 = seqEvenVal (equivLambdaSeq n lam).1 := by
  set w := equivLambdaSeq n lam
  have hL : partsList lam.1.2 = wordToParts w.1 := by
    rw [← equivLambdaSeq_symm_apply_partsList n w, Equiv.symm_apply_apply]
  rw [evenVal_def, seqEvenVal_def]
  have htofin : lam.1.2.parts.toFinset = (wordToInc 0 w.1).toFinset := by
    ext a
    rw [Multiset.mem_toFinset, ← mem_partsList, hL, wordToParts_def, List.mem_toFinset,
      List.mem_reverse]
  rw [htofin]; congr 1; ext a
  simp only [Finset.mem_filter, List.mem_toFinset, and_congr_right_iff]
  intro ha
  have hapos := pos_of_mem_wordToParts w.2.2.1 (by rw [wordToParts_def, List.mem_reverse]; exact ha)
  simp [hapos]

end Papers.arxiv_2204_02879
