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

public import Papers.arxiv_2204_02879.Word01

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Run-Start, Block Decomposition, and Sum Identities for 01-Sequences

This module extends `Word01` with run-start characterizations (`seqEvenVal_eq_card_runs`,
`seqRepVal_eq_card_runs`), block/gap-list decompositions (`blocksToWord`, `diffsOfInc`,
`incOfDiffs`, `diffsEquivLambdaSeq`), prefix/append statistic lemmas for `seqDif`, `seqModCompl`,
`seqRepVal`, and `seqEvenVal`, and the direct 01-sequence sum formulas for
$\sum_{\lambda \in \mathcal{H}_n} \mathrm{dif}_d(\lambda)$ (Section 4, Remark 1).

## Main declarations

- `seqEvenVal_eq_card_runs`, `seqRepVal_eq_card_runs`: run-start formulas for $\mathrm{even}^*$
  and $\mathrm{rep}^*$.
- `blocksToWord`, `diffsOfInc`, `incOfDiffs`, `diffsEquivLambdaSeq`: block decomposition and
  prefix/append identities (`seqDif_false_false`, `seqDif_append_le`,
  `seqDif_false_true_of_count_false_lt`, `seqModCompl_false_true`,
  `seqModCompl_false_false_of_count_false_lt`, `seqModCompl_append_of_count_false`,
  `seqRepVal_false_false`, `seqEvenVal_false_true`,
  `seqRepVal_false_true_replicate_true_append`, `seqEvenVal_false_false_replicate_true_append`).
- `sum_card_lambdaSeq_gap`, `sum_difCount_H_of_gt`, `sum_difCount_H_of_le`: Section 4 Remark 1
  closed formulas.

## Source correspondence

Corresponds to Section 2.3 (`main.tex:462-507`), Section 3.3 (`main.tex:755-760`), and
Section 4 (`main.tex:821-833, 838-840`) of `arXiv:2204.02879`.

## Formalization Notes

- Section 4 Remark 1 (`main.tex:828-830`): the compiled display swaps `0` and `1` in the
  condition characterizing $\widetilde{\mathrm{dif}}_d$; the true condition is
  $w_i = w_{i+j} = 1$ with $w_{i+1} = \dots = w_{i+j-1} = 0$.
- Section 4 Remark 1 (`main.tex:823, 832`): the closed formula
  $(n-1)2^{n-2} - (n-d-1)2^{n-d-2}$ requires $d + 1 \le n$; for $1 \le n \le d$, the sum equals
  $(n-1)2^{n-2}$.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-! ### Run-start formulas for $\mathrm{even}^*$ and $\mathrm{rep}^*$ -/

private theorem card_run_starts (w : List Bool) (Q : ℕ → Prop) [DecidablePred Q] :
    ((wordToInc 0 w).toFinset.filter Q).card =
      #{i : Fin w.length |
        w[i.val] = true ∧ (i.val = 0 ∨ w[i.val - 1]'(by omega) = false) ∧
          Q (zerosBefore w i.val)} := by
  symm
  refine Finset.card_bij (fun i _ ↦ zerosBefore w i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hcnt : 1 ≤ (wordToInc 0 w).count (zerosBefore w i.val) := by
      rw [count_wordToInc]; exact Finset.card_pos.mpr ⟨i, by simp [hi.1]⟩
    simp [List.count_pos_iff.mp hcnt, hi.2.2]
  · intro i₁ hi₁ i₂ hi₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · rcases hi₂.2.1 with h0 | hprev
      · omega
      · have := zerosBefore_lt_of_false (i₁ := i₂.val - 1) (i₂ := i₂.val)
          (by omega) (le_of_lt i₂.isLt) hprev
        have := zerosBefore_mono (w := w) (i₁ := i₁.val) (i₂ := i₂.val - 1) (by omega)
        omega
    · rcases hi₁.2.1 with h0 | hprev
      · omega
      · have := zerosBefore_lt_of_false (i₁ := i₁.val - 1) (i₂ := i₁.val)
          (by omega) (le_of_lt i₁.isLt) hprev
        have := zerosBefore_mono (w := w) (i₁ := i₂.val) (i₂ := i₁.val - 1) (by omega)
        omega
  · intro a ha
    simp only [Finset.mem_filter, List.mem_toFinset] at ha
    let J : Finset (Fin w.length) :=
      Finset.univ.filter fun j : Fin w.length ↦ w[j.val] = true ∧ 0 + zerosBefore w j.val = a
    have hJne : J.Nonempty := by
      rw [← Finset.card_pos]
      simpa [J, count_wordToInc] using List.count_pos_iff.mpr ha.1
    let i₀ := J.min' hJne
    have hi₀_mem := Finset.mem_filter.mp (Finset.min'_mem J hJne)
    have hza : zerosBefore w i₀.val = a := by simpa using hi₀_mem.2.2
    have hstart : i₀.val = 0 ∨ w[i₀.val - 1]'(by omega) = false := by
      by_cases h0 : i₀.val = 0
      · exact Or.inl h0
      · right; by_contra hnt
        have htrue : w[i₀.val - 1]'(by omega) = true := by
          cases h : w[i₀.val - 1]'(by omega) <;> simp_all
        have hzb : zerosBefore w (i₀.val - 1) = zerosBefore w i₀.val := by
          have := zerosBefore_succ_of_true (w := w) (i := i₀.val - 1) (by omega) htrue
          rw [show i₀.val - 1 + 1 = i₀.val from by omega] at this
          exact this.symm
        let prev : Fin w.length := ⟨i₀.val - 1, by omega⟩
        have hle := Finset.min'_le J prev (by simp [J, prev, htrue, hzb, hza])
        change i₀.val ≤ prev.val at hle; simp only [prev] at hle; omega
    exact ⟨i₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hi₀_mem.2.1, hstart, by rw [hza]; exact ha.2⟩, hza⟩

theorem seqEvenVal_eq_card_runs (w : List Bool) :
    seqEvenVal w =
      #{i : Fin w.length |
        w[i.val] = true ∧ (i.val = 0 ∨ w[i.val - 1] = false) ∧
          0 < zerosBefore w i.val ∧ Even (zerosBefore w i.val)} := by
  rw [seqEvenVal_def, card_run_starts w (fun a ↦ 0 < a ∧ Even a)]

theorem seqRepVal_eq_card_runs (w : List Bool) :
    seqRepVal w =
      #{i : Fin (w.length - 1) |
        w[i.val] = true ∧ w[i.val + 1] = true ∧ (i.val = 0 ∨ w[i.val - 1] = false)} := by
  rw [seqRepVal_def, card_run_starts w (fun a ↦ 2 ≤ (wordToInc 0 w).count a)]
  refine Finset.card_bij (fun i hi ↦ ⟨i.val, by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    let J : Finset (Fin w.length) := Finset.univ.filter fun j : Fin w.length ↦
      w[j.val] = true ∧ 0 + zerosBefore w j.val = zerosBefore w i.val
    have hJ : 2 ≤ J.card := by simpa [J, count_wordToInc] using hi.2.2
    have hne : (J.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [J, hi.1])]
      omega
    rcases hne with ⟨j, hj⟩
    rcases Finset.mem_erase.mp hj with ⟨hjne, hjJ⟩
    have hj_mem := Finset.mem_filter.mp hjJ
    have hlt : i.val < j.val := by
      by_contra hle
      have hlt' : j.val < i.val := lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hjne)
      rcases hi.2.1 with h0 | hprev
      · omega
      · have := zerosBefore_lt_of_false (i₁ := i.val - 1) (i₂ := i.val)
          (by omega) (le_of_lt i.isLt) hprev
        have := zerosBefore_mono (w := w) (i₁ := j.val) (i₂ := i.val - 1) (by omega)
        have hzj : zerosBefore w j.val = zerosBefore w i.val := by simpa using hj_mem.2.2
        omega
    have := j.isLt; omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    let J : Finset (Fin w.length) := Finset.univ.filter fun j : Fin w.length ↦
      w[j.val] = true ∧ 0 + zerosBefore w j.val = zerosBefore w i.val
    have hJ : 2 ≤ J.card := by simpa [J, count_wordToInc] using hi.2.2
    have hne : (J.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [J, hi.1])]
      omega
    rcases hne with ⟨j, hj⟩
    rcases Finset.mem_erase.mp hj with ⟨hjne, hjJ⟩
    have hj_mem := Finset.mem_filter.mp hjJ
    have hzj : zerosBefore w j.val = zerosBefore w i.val := by simpa using hj_mem.2.2
    have hlt : i.val < j.val := by
      by_contra hle
      have hlt' : j.val < i.val := lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hjne)
      rcases hi.2.1 with h0 | hprev
      · omega
      · have := zerosBefore_lt_of_false (i₁ := i.val - 1) (i₂ := i.val)
          (by omega) (le_of_lt i.isLt) hprev
        have := zerosBefore_mono (w := w) (i₁ := j.val) (i₂ := i.val - 1) (by omega)
        omega
    have hi1_lt : i.val + 1 < w.length := by have := j.isLt; omega
    have hwi1 : w[i.val + 1]'hi1_lt = true := by
      by_contra hnt
      have hfb : w[i.val + 1]'hi1_lt = false := by
        cases h : w[i.val + 1]'hi1_lt <;> simp_all
      rcases eq_or_lt_of_le (by omega : i.val + 1 ≤ j.val) with heq | hlt1
      · have hjf : w[j.val] = false := by
          have h' : w[i.val + 1]'hi1_lt = false := hfb
          simpa [heq] using h'
        have hwj : w[j.val] = true := hj_mem.2.1
        rw [hwj] at hjf; cases hjf
      · have := zerosBefore_lt_of_false (i₁ := i.val + 1) (i₂ := j.val) hlt1 (le_of_lt j.isLt) hfb
        have := zerosBefore_mono (w := w) (i₁ := i.val) (i₂ := i.val + 1) (by omega)
        omega
    exact ⟨hi.1, hwi1, hi.2.1⟩
  · intro _ _ _ _ h
    have hval := congrArg Fin.val h
    dsimp at hval
    exact Fin.ext hval
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi_lt : i.val < w.length := by have := i.isLt; omega
    have hi1_lt : i.val + 1 < w.length := by have := i.isLt; omega
    refine ⟨⟨i.val, hi_lt⟩, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hi.1, hi.2.2, ?_⟩
    rw [count_wordToInc]
    let j₀ : Fin w.length := ⟨i.val, hi_lt⟩
    let j₁ : Fin w.length := ⟨i.val + 1, hi1_lt⟩
    have hz1 := zerosBefore_succ_of_true hi_lt hi.1
    have hsub : ({j₀, j₁} : Finset (Fin w.length)) ⊆ Finset.univ.filter fun j : Fin w.length ↦
        w[j.val] = true ∧ 0 + zerosBefore w j.val = zerosBefore w i.val := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp [j₀, hi.1]
      · rw [Finset.mem_singleton.mp hx']; simp [j₁, hi.2.1, hz1]
    have hne : j₀ ≠ j₁ := fun h ↦ by
      have hval := congrArg Fin.val h
      simp only [j₀, j₁] at hval
      omega
    calc 2 = ({j₀, j₁} : Finset (Fin w.length)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hsub

/-! ### Block decomposition and prefix/run lemmas -/

/-- Encodes a list of gap lengths `[b₀, k₁, ..., kᵣ]` as `0^{b₀} 1 0^{k₁} 1 ... 0^{kᵣ} 1`. -/
def blocksToWord (ks : List ℕ) : List Bool :=
  ks.flatMap fun k ↦ List.replicate k false ++ [true]

theorem blocksToWord_def (ks : List ℕ) :
    blocksToWord ks = ks.flatMap fun k ↦ List.replicate k false ++ [true] := by rfl
@[simp] theorem blocksToWord_nil : blocksToWord [] = [] := by rfl
@[simp] theorem blocksToWord_cons (k : ℕ) (ks : List ℕ) :
    blocksToWord (k :: ks) = List.replicate k false ++ [true] ++ blocksToWord ks := by
  simp [blocksToWord_def]
@[simp] theorem blocksToWord_append (ks₁ ks₂ : List ℕ) :
    blocksToWord (ks₁ ++ ks₂) = blocksToWord ks₁ ++ blocksToWord ks₂ := by
  simp [blocksToWord_def, List.flatMap_append]

@[simp] theorem length_blocksToWord (ks : List ℕ) :
    (blocksToWord ks).length = ks.sum + ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih => simp [blocksToWord_cons, ih]; omega

@[simp] theorem count_true_blocksToWord (ks : List ℕ) :
    (blocksToWord ks).count true = ks.length := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [blocksToWord_cons, List.append_assoc, List.count_append, List.count_append,
      List.count_replicate]
    simp [ih]; omega

@[simp] theorem count_false_blocksToWord (ks : List ℕ) :
    (blocksToWord ks).count false = ks.sum := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    rw [blocksToWord_cons, List.append_assoc, List.count_append, List.count_append,
      List.count_replicate]
    simp [ih]

theorem head?_blocksToWord_cons {b₀ : ℕ} (hb : 1 ≤ b₀) (ks : List ℕ) :
    (blocksToWord (b₀ :: ks)).head? = some false := by
  rw [blocksToWord_cons, show b₀ = (b₀ - 1) + 1 from by omega, List.replicate_succ]; simp

theorem getLast?_blocksToWord_cons (b₀ : ℕ) (ks : List ℕ) :
    (blocksToWord (b₀ :: ks)).getLast? = some true := by
  induction ks generalizing b₀ with
  | nil => simp [blocksToWord_cons, List.getLast?_append]
  | cons k ks ih =>
    have hih := ih k
    have hne : blocksToWord (k :: ks) ≠ [] := fun h0 ↦ by rw [h0] at hih; simp at hih
    rw [blocksToWord_cons, List.getLast?_append_of_ne_nil _ hne, hih]

/-- Successive differences of a weakly increasing list starting from `c`. -/
def diffsOfInc (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as => (a - c) :: diffsOfInc a as

/-- Cumulative sums reconstructing a weakly increasing list from initial offset `c` and gaps. -/
def incOfDiffs (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | k :: ks => (c + k) :: incOfDiffs (c + k) ks

@[simp] theorem diffsOfInc_nil (c : ℕ) : diffsOfInc c [] = [] := by rfl
@[simp] theorem diffsOfInc_cons (c a : ℕ) (as : List ℕ) :
    diffsOfInc c (a :: as) = (a - c) :: diffsOfInc a as := by rfl
@[simp] theorem incOfDiffs_nil (c : ℕ) : incOfDiffs c [] = [] := by rfl
@[simp] theorem incOfDiffs_cons (c k : ℕ) (ks : List ℕ) :
    incOfDiffs c (k :: ks) = (c + k) :: incOfDiffs (c + k) ks := by rfl

theorem incToWord_eq_blocksToWord (c : ℕ) (A : List ℕ) :
    incToWord c A = blocksToWord (diffsOfInc c A) := by
  induction A generalizing c with
  | nil => simp
  | cons a as ih => simp [incToWord_cons, diffsOfInc_cons, blocksToWord_cons, ih a]

theorem wordToInc_blocksToWord (c : ℕ) (ks : List ℕ) :
    wordToInc c (blocksToWord ks) = incOfDiffs c ks := by
  induction ks generalizing c with
  | nil => simp
  | cons k ks ih =>
    rw [blocksToWord_cons, List.append_assoc, wordToInc_replicate_false_append,
      List.singleton_append, wordToInc_cons_true, incOfDiffs_cons, ih (c + k)]

theorem incOfDiffs_diffsOfInc (c : ℕ) (A : List ℕ) (hsort : A.SortedLE)
    (hle : ∀ a ∈ A, c ≤ a) : incOfDiffs c (diffsOfInc c A) = A := by
  induction A generalizing c with
  | nil => simp
  | cons a as ih =>
    have hpair := List.sortedLE_iff_pairwise.mp hsort
    rw [List.pairwise_cons] at hpair
    rw [diffsOfInc_cons, incOfDiffs_cons, Nat.add_sub_of_le (hle a List.mem_cons_self),
      ih a (List.sortedLE_iff_pairwise.mpr hpair.2) hpair.1]

theorem diffsOfInc_incOfDiffs (c : ℕ) (ks : List ℕ) : diffsOfInc c (incOfDiffs c ks) = ks := by
  induction ks generalizing c with
  | nil => simp
  | cons k ks ih => simp [ih (c + k)]

private theorem listIncDifCount_incOfDiffs (d c b₀ : ℕ) (ks : List ℕ) :
    listIncDifCount d (incOfDiffs c (b₀ :: ks)) =
      (ks.filter (fun k ↦ decide (k < d))).length := by
  induction ks generalizing c b₀ with
  | nil => simp
  | cons k ks ih =>
    rw [incOfDiffs_cons, incOfDiffs_cons, listIncDifCount_cons_cons]
    have hsub : (c + b₀ + k) - (c + b₀) = k := by omega
    rw [hsub, ← incOfDiffs_cons, ih (c + b₀) k, List.filter_cons]
    by_cases hk : k < d <;> simp [hk, Nat.add_comm]

theorem seqDif_blocksToWord_cons (d : ℕ) {b₀ : ℕ} (hb : 1 ≤ b₀) (ks : List ℕ) :
    seqDif d (blocksToWord (b₀ :: ks)) = (ks.filter (fun k ↦ decide (k < d))).length := by
  have hcons : blocksToWord (b₀ :: ks) =
      false :: (List.replicate (b₀ - 1) false ++ [true] ++ blocksToWord ks) := by
    rw [blocksToWord_cons, show b₀ = (b₀ - 1) + 1 from by omega, List.replicate_succ]
    simp [List.cons_append, List.append_assoc]
  have heq : incToWord 0 (incOfDiffs 0 (b₀ :: ks)) = blocksToWord (b₀ :: ks) := by
    rw [incToWord_eq_blocksToWord, diffsOfInc_incOfDiffs]
  rw [hcons, seqDif_cons, ← listBoolDifAll_cons_false d, ← hcons, ← heq]
  have hsort : (incOfDiffs 0 (b₀ :: ks)).SortedLE := by
    rw [← wordToInc_blocksToWord]; exact sortedLE_wordToInc 0 _
  rw [listBoolDifAll_incToWord d 0 _ hsort (fun _ _ ↦ Nat.zero_le _), listIncDifCount_incOfDiffs]

private def diffsOfWord {n : ℕ} (w : LambdaSeq n) : ℕ × List ℕ :=
  match wordToInc 0 w.1 with
  | [] => (0, [])
  | a :: as => (a - 1, diffsOfInc a as)

private theorem diffsOfWord_spec {n : ℕ} (w : LambdaSeq n) :
    (diffsOfWord w).1 + 1 + (diffsOfWord w).2.sum + (diffsOfWord w).2.length = n ∧
      blocksToWord (((diffsOfWord w).1 + 1) :: (diffsOfWord w).2) = w.1 := by
  unfold diffsOfWord
  rcases hA : wordToInc 0 w.1 with _ | ⟨a, as⟩
  · exact absurd hA (wordToInc_ne_nil_of_getLast? 0 w.2.2.2)
  · have ha : 0 < a :=
      pos_of_mem_wordToParts w.2.2.1 (by rw [wordToParts_def, List.mem_reverse, hA]; simp)
    have hrec : blocksToWord (a :: diffsOfInc a as) = w.1 := by
      rw [show a :: diffsOfInc a as = diffsOfInc 0 (a :: as) by simp,
        ← incToWord_eq_blocksToWord, ← hA]
      exact incToWord_wordToInc 0 w.1 (Or.inr w.2.2.2)
    have hlen : (blocksToWord (a :: diffsOfInc a as)).length = n + 1 := by
      rw [hrec]; exact w.2.1
    simp only [length_blocksToWord, List.sum_cons, List.length_cons] at hlen
    simp only [show a - 1 + 1 = a from by omega]
    exact ⟨by omega, hrec⟩

private theorem diffsOfWord_blocksToWord {n a₀ : ℕ} {ks : List ℕ}
    (hp : a₀ + 1 + ks.sum + ks.length = n) :
    diffsOfWord (⟨blocksToWord ((a₀ + 1) :: ks),
      ⟨by simp; omega, head?_blocksToWord_cons (by omega) ks,
        getLast?_blocksToWord_cons _ _⟩⟩ : LambdaSeq n) = (a₀, ks) := by
  dsimp only [diffsOfWord]
  rw [wordToInc_blocksToWord, incOfDiffs_cons]
  dsimp only
  rw [diffsOfInc_incOfDiffs]
  simp

/-- Bijection between initial-part offset / gap-list pairs `(a₀, ks)` with
`a₀ + 1 + ks.sum + ks.length = n` and `LambdaSeq n`. -/
def diffsEquivLambdaSeq (n : ℕ) :
    { p : ℕ × List ℕ // p.1 + 1 + p.2.sum + p.2.length = n } ≃ LambdaSeq n where
  toFun p :=
    ⟨blocksToWord ((p.1.1 + 1) :: p.1.2), by
      refine ⟨?_, head?_blocksToWord_cons (by omega) p.1.2, getLast?_blocksToWord_cons _ _⟩
      have hp := p.2; simp only [length_blocksToWord, List.sum_cons, List.length_cons]; omega⟩
  invFun w := ⟨diffsOfWord w, (diffsOfWord_spec w).1⟩
  left_inv p := by
    apply Subtype.ext
    rcases p with ⟨⟨a₀, ks⟩, hp⟩
    exact diffsOfWord_blocksToWord hp
  right_inv w := by
    apply Subtype.ext
    exact (diffsOfWord_spec w).2

theorem seqDif_false_false (d : ℕ) (u : List Bool) :
    seqDif d (false :: false :: u) = seqDif d (false :: u) := by
  rw [seqDif_cons, listBoolDifAll_cons_false, seqDif_cons]

theorem seqDif_append_le {d : ℕ} {u v : List Bool} (hu : u.head? = some false)
    (hv : v.head? = some false) : seqDif d u + seqDif d v ≤ seqDif d (u ++ v) := by
  rcases u with _ | ⟨a, u'⟩
  · simp at hu
  · rcases v with _ | ⟨b, v'⟩
    · simp at hv
    · simp only [List.head?_cons, Option.some.injEq] at hu hv
      subst hu; subst hv
      rw [List.cons_append, seqDif_cons, seqDif_cons, seqDif_cons]
      rw [← listBoolDifAll_cons_false d u', ← listBoolDifAll_cons_false d v']
      simpa [List.cons_append] using listBoolDifAll_append_le d (false :: u') (false :: v')

theorem seqDif_false_true_of_count_false_lt {d : ℕ} (hd : 1 ≤ d) {u : List Bool}
    (hu : u.count false < d) : seqDif d (false :: true :: u) = u.count true := by
  rw [seqDif_cons, listBoolDifAll_cons_true]
  suffices h : ∀ (v : List Bool), v.count false < d →
      (if hasTrueWithin d v = true then 1 else 0) + listBoolDifAll d v = v.count true from h u hu
  intro v hv
  induction v with
  | nil => simp
  | cons b s ih =>
    cases b with
    | false =>
      simp only [List.count_cons_self] at hv
      have hih := ih (by omega)
      by_cases hs : true ∈ s
      · have ht1 := hasTrueWithin_of_count_false_lt (u := false :: s) hd
          (by simpa using hv) (List.mem_cons_of_mem false hs)
        have ht2 := hasTrueWithin_of_count_false_lt hd (by omega) hs
        simp [ht1, ht2] at hih ⊢; omega
      · have hcnt0 : s.count true = 0 := List.count_eq_zero.mpr hs
        have hf1 : hasTrueWithin d (false :: s) ≠ true := fun h ↦ by
          rw [hasTrueWithin_iff] at h
          rcases h with ⟨m, _, hm⟩
          have hmem := (List.getElem?_eq_some_iff.mp hm).2 ▸
            List.getElem_mem (List.getElem?_eq_some_iff.mp hm).1
          simp [hs] at hmem
        have hf2 : hasTrueWithin d s ≠ true := fun h ↦ by
          rw [hasTrueWithin_iff] at h
          rcases h with ⟨m, _, hm⟩
          exact hs ((List.getElem?_eq_some_iff.mp hm).2 ▸
            List.getElem_mem (List.getElem?_eq_some_iff.mp hm).1)
        simp [hf1, hf2] at hih ⊢; simpa [hcnt0] using hih
    | true =>
      have hv' : s.count false < d := by simpa [List.count_cons] using hv
      simp [hasTrueWithin_of_count_false_lt hd hv (by simp), ih hv']; omega

private theorem seqModCompl_eq_sum (d : ℕ) (w : List Bool) :
    seqModCompl d w = ∑ i : Fin w.length,
      if 2 ≤ i.val ∧ w[i.val] = true ∧ ¬ (zerosBefore w i.val ≡ 1 [MOD d + 1]) then 1 else 0 := by
  rw [seqModCompl_def, Finset.card_filter]

theorem seqModCompl_false_true (d : ℕ) (u : List Bool) :
    seqModCompl d (false :: true :: u) = seqModCompl d (false :: u) := by
  rw [seqModCompl_eq_sum, seqModCompl_eq_sum]
  have hs1 : (∑ i : Fin (false :: true :: u).length,
      if 2 ≤ i.val ∧ (false :: true :: u)[i.val] = true ∧
          ¬ (zerosBefore (false :: true :: u) i.val ≡ 1 [MOD d + 1]) then 1 else 0) =
      ∑ i : Fin (u.length + 2),
        if 2 ≤ i.val ∧ (false :: true :: u)[i.val]'(by simp; omega) = true ∧
            ¬ (zerosBefore (false :: true :: u) i.val ≡ 1 [MOD d + 1]) then 1 else 0 :=
    Fintype.sum_equiv (finCongr (show (false :: true :: u).length = u.length + 2 by simp))
      _ _ (fun _ ↦ rfl)
  have hs2 : (∑ i : Fin (false :: u).length,
      if 2 ≤ i.val ∧ (false :: u)[i.val] = true ∧
          ¬ (zerosBefore (false :: u) i.val ≡ 1 [MOD d + 1]) then 1 else 0) =
      ∑ i : Fin (u.length + 1),
        if 2 ≤ i.val ∧ (false :: u)[i.val]'(by simp; omega) = true ∧
            ¬ (zerosBefore (false :: u) i.val ≡ 1 [MOD d + 1]) then 1 else 0 :=
    Fintype.sum_equiv (finCongr (show (false :: u).length = u.length + 1 by simp))
      _ _ (fun _ ↦ rfl)
  rw [hs1, hs2, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.not_ofNat_le_one, false_and, ↓reduceIte, zero_add, Fin.val_succ,
    Fin.sum_univ_succ, Nat.reduceLeDiff, List.getElem_cons_succ, List.getElem_cons_zero,
    Bool.false_eq_true, zerosBefore_cons_false, zerosBefore_cons_true, true_and]
  have heq : (∑ x : Fin u.length, if u[x.val] = true ∧
        ¬ (zerosBefore u x.val + 1 ≡ 1 [MOD d + 1]) then 1 else 0) =
      ∑ x : Fin u.length, if 1 ≤ x.val ∧ u[x.val] = true ∧
        ¬ (zerosBefore u x.val + 1 ≡ 1 [MOD d + 1]) then 1 else 0 := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx0 : x.val = 0
    · simp [hx0, Nat.ModEq.refl]
    · simp [show 1 ≤ x.val from by omega]
  simpa [← Nat.add_assoc] using heq

theorem seqModCompl_false_false_of_count_false_lt {d : ℕ} (hd : 1 ≤ d) {u : List Bool}
    (hu : u.count false < d) : seqModCompl d (false :: false :: u) = u.count true := by
  rw [seqModCompl_eq_sum, count_eq_length_filter, length_filter_eq_card_fin, Finset.card_filter]
  have hs : (∑ i : Fin (false :: false :: u).length,
      if 2 ≤ i.val ∧ (false :: false :: u)[i.val] = true ∧
          ¬ (zerosBefore (false :: false :: u) i.val ≡ 1 [MOD d + 1]) then 1 else 0) =
      ∑ i : Fin (u.length + 2),
        if 2 ≤ i.val ∧ (false :: false :: u)[i.val]'(by simp; omega) = true ∧
            ¬ (zerosBefore (false :: false :: u) i.val ≡ 1 [MOD d + 1]) then 1 else 0 :=
    Fintype.sum_equiv (finCongr (show (false :: false :: u).length = u.length + 2 by simp))
      _ _ (fun _ ↦ rfl)
  rw [hs, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.not_ofNat_le_one, false_and, ↓reduceIte, zero_add, Fin.val_succ,
    Nat.reduceLeDiff, List.getElem_cons_succ, List.getElem_cons_zero, Bool.false_eq_true,
    zerosBefore_cons_false, true_and]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hle : zerosBefore u j.val ≤ u.count false := zerosBefore_le u j.val
  have hnot : ¬ (zerosBefore u j.val + 1 + 1 ≡ 1 [MOD d + 1]) := by
    intro hmod
    rcases eq_or_lt_of_le (show zerosBefore u j.val + 1 + 1 ≤ d + 1 from by omega)
      with heq | hlt
    · rw [Nat.ModEq, heq, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
    · rw [Nat.ModEq, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega)] at hmod
      omega
  simp [hnot]

theorem seqModCompl_append_of_count_false {d : ℕ} (hd : 1 ≤ d) {u v : List Bool}
    (hu : u.count false = d + 1) (hv : v.head? = some false) :
    seqModCompl d (u ++ v) = seqModCompl d u + seqModCompl d v := by
  have hulen : 2 ≤ u.length := by have := List.count_le_length (a := false) (l := u); omega
  rw [seqModCompl_eq_sum, seqModCompl_eq_sum, seqModCompl_eq_sum]
  have hs : (∑ i : Fin (u ++ v).length,
      if 2 ≤ i.val ∧ (u ++ v)[i.val] = true ∧
          ¬ (zerosBefore (u ++ v) i.val ≡ 1 [MOD d + 1]) then 1 else 0) =
      ∑ i : Fin (u.length + v.length),
        if 2 ≤ i.val ∧ (u ++ v)[i.val]'(by simp) = true ∧
            ¬ (zerosBefore (u ++ v) i.val ≡ 1 [MOD d + 1]) then 1 else 0 :=
    Fintype.sum_equiv (finCongr (List.length_append (as := u) (bs := v))) _ _ (fun _ ↦ rfl)
  rw [hs, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [List.getElem_append_left i.isLt, zerosBefore_append_of_le (le_of_lt i.isLt)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hge : u.length ≤ u.length + j.val := Nat.le_add_right _ _
    have hwt : (u ++ v)[u.length + j.val]'(by simp [j.isLt]) = v[j.val] := by
      simp [List.getElem_append_right hge]
    have hzb : zerosBefore (u ++ v) (u.length + j.val) = (d + 1) + zerosBefore v j.val := by
      rw [zerosBefore_append, hu]
    have hmod_iff : (zerosBefore (u ++ v) (u.length + j.val) ≡ 1 [MOD d + 1]) ↔
        (zerosBefore v j.val ≡ 1 [MOD d + 1]) := by
      rw [hzb]
      have hcong : (d + 1) + zerosBefore v j.val ≡ 0 + zerosBefore v j.val [MOD d + 1] :=
        (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).add_right _
      exact ⟨fun h ↦ (by simpa using hcong.symm.trans h),
        fun h ↦ hcong.trans (by simpa using h)⟩
    rcases v with _ | ⟨b, t⟩
    · simp at hv
    · simp only [List.head?_cons, Option.some.injEq] at hv
      subst hv
      rcases j with ⟨_ | _ | m, hm⟩
      · simp
      · simp [hmod_iff, Nat.ModEq.refl]
      · simp [hwt, hmod_iff, show 2 ≤ u.length + (m + 2) from by omega]

theorem seqRepVal_false_false (u : List Bool) :
    seqRepVal (false :: false :: u) = seqRepVal (false :: u) := by
  rw [seqRepVal_def, seqRepVal_def]
  have hmap : wordToInc 0 (false :: false :: u) = (wordToInc 0 (false :: u)).map (· + 1) := by
    rw [wordToInc_cons_false, wordToInc_cons_false, wordToInc_cons_false, Nat.zero_add,
      wordToInc_add 1 1 u]
  rw [hmap]
  have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun _ _ h ↦ Nat.add_right_cancel h
  have hfin : ((wordToInc 0 (false :: u)).map (· + 1)).toFinset.filter
      (fun a ↦ 2 ≤ ((wordToInc 0 (false :: u)).map (· + 1)).count a) =
      ((wordToInc 0 (false :: u)).toFinset.filter
        (fun b ↦ 2 ≤ (wordToInc 0 (false :: u)).count b)).image (· + 1) := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_map, Finset.mem_image]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, hcnt⟩
      rw [List.count_map_of_injective _ _ hinj] at hcnt; exact ⟨b, ⟨hb, hcnt⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hcnt⟩, rfl⟩
      rw [List.count_map_of_injective _ _ hinj]; exact ⟨⟨b, hb, rfl⟩, hcnt⟩
  rw [hfin, Finset.card_image_of_injective _ hinj]

theorem seqEvenVal_false_true (u : List Bool) :
    seqEvenVal (false :: true :: u) = seqEvenVal (false :: u) := by
  rw [seqEvenVal_def, seqEvenVal_def]
  have hwt : wordToInc 0 (false :: true :: u) = 1 :: wordToInc 0 (false :: u) := by simp
  rw [hwt]
  congr 1; ext a
  simp only [Finset.mem_filter, List.mem_toFinset, List.mem_cons]
  exact ⟨fun ⟨h, hp, he⟩ ↦ ⟨h.resolve_left (by rintro rfl; simp at he), hp, he⟩,
    fun ⟨h, hp, he⟩ ↦ ⟨Or.inr h, hp, he⟩⟩

private theorem wordToInc_replicate_true_append (k c : ℕ) (v : List Bool) :
    wordToInc c (List.replicate k true ++ v) = List.replicate k c ++ wordToInc c v := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, List.cons_append, ih]

theorem seqRepVal_false_true_replicate_true_append (r : ℕ) {v : List Bool}
    (hv : v.head? = some false) :
    seqRepVal (false :: true :: List.replicate r true ++ v) =
      (if 1 ≤ r then 1 else 0) + seqRepVal v := by
  rw [seqRepVal_def, seqRepVal_def]
  have hwt : wordToInc 0 (false :: true :: List.replicate r true ++ v) =
      List.replicate (r + 1) 1 ++ (wordToInc 0 v).map (· + 1) := by
    rw [List.cons_append, List.cons_append, wordToInc_cons_false, Nat.zero_add,
      wordToInc_cons_true, wordToInc_replicate_true_append r 1 v, ← List.cons_append,
      ← List.replicate_succ, show (1 : ℕ) = 0 + 1 from rfl, wordToInc_add 0 1 v, Nat.zero_add]
  have hge2 : ∀ x ∈ (wordToInc 0 v).map (· + 1), 2 ≤ x := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have := pos_of_mem_wordToParts hv (by rw [wordToParts_def, List.mem_reverse]; exact hb); omega
  have hinj : Function.Injective (· + 1 : ℕ → ℕ) := fun _ _ h ↦ Nat.add_right_cancel h
  let S := (wordToInc 0 v).toFinset.filter fun b ↦ 2 ≤ (wordToInc 0 v).count b
  have hnot : (1 : ℕ) ∉ S.image (· + 1) := by
    intro h; rcases Finset.mem_image.mp h with ⟨b, hb, hb1⟩
    simp only [S, Finset.mem_filter, List.mem_toFinset] at hb
    have := pos_of_mem_wordToParts hv (by rw [wordToParts_def, List.mem_reverse]; exact hb.1)
    omega
  have htail : ((List.replicate (r + 1) 1 ++ (wordToInc 0 v).map (· + 1)).toFinset.filter
      fun a ↦ 2 ≤ (List.replicate (r + 1) 1 ++ (wordToInc 0 v).map (· + 1)).count a) =
      if 1 ≤ r then insert 1 (S.image (· + 1)) else S.image (· + 1) := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append, List.count_append]
    by_cases ha1 : a = 1
    · subst ha1
      have hcnt0 : ((wordToInc 0 v).map (· + 1)).count 1 = 0 :=
        List.count_eq_zero.mpr (fun h ↦ by have := hge2 1 h; omega)
      by_cases hr : 1 ≤ r
      · simp [hr, hcnt0, show 2 ≤ r + 1 from by omega]
      · simp [hr, hcnt0, hnot, show ¬ 2 ≤ r + 1 from by omega]
    · have h0 : (List.replicate (r + 1) 1).count a = 0 := by
        simp [List.count_replicate, Ne.symm ha1]
      have hmem : a ∉ List.replicate (r + 1) 1 := by simp [ha1]
      by_cases hr : 1 ≤ r <;>
        simp only [hr, ↓reduceIte, Finset.mem_insert, ha1, false_or, Finset.mem_image,
          Finset.mem_filter, List.mem_toFinset, S, hmem, false_or, h0, Nat.zero_add, List.mem_map]
      · constructor
        · rintro ⟨⟨b, hb, rfl⟩, hcnt⟩
          rw [List.count_map_of_injective _ _ hinj] at hcnt; exact ⟨b, ⟨hb, hcnt⟩, rfl⟩
        · rintro ⟨b, ⟨hb, hcnt⟩, rfl⟩
          rw [List.count_map_of_injective _ _ hinj]; exact ⟨⟨b, hb, rfl⟩, hcnt⟩
      · constructor
        · rintro ⟨⟨b, hb, rfl⟩, hcnt⟩
          rw [List.count_map_of_injective _ _ hinj] at hcnt; exact ⟨b, ⟨hb, hcnt⟩, rfl⟩
        · rintro ⟨b, ⟨hb, hcnt⟩, rfl⟩
          rw [List.count_map_of_injective _ _ hinj]; exact ⟨⟨b, hb, rfl⟩, hcnt⟩
  rw [hwt, htail]
  change _ = (if 1 ≤ r then 1 else 0) + S.card
  by_cases hr : 1 ≤ r
  · simp [hr, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
      Nat.add_comm]
  · simp [hr, Finset.card_image_of_injective _ hinj]

theorem seqEvenVal_false_false_replicate_true_append (r : ℕ) {v : List Bool}
    (hv : v.head? = some false) :
    seqEvenVal (false :: false :: List.replicate r true ++ v) =
      (if 1 ≤ r then 1 else 0) + seqEvenVal v := by
  rw [seqEvenVal_def, seqEvenVal_def]
  have hwt : wordToInc 0 (false :: false :: List.replicate r true ++ v) =
      List.replicate r 2 ++ (wordToInc 0 v).map (· + 2) := by
    rw [List.cons_append, List.cons_append, wordToInc_cons_false, wordToInc_cons_false,
      Nat.zero_add, wordToInc_replicate_true_append r 2 v,
      show (2 : ℕ) = 0 + 2 from rfl, wordToInc_add 0 2 v, Nat.zero_add]
  have hge3 : ∀ x ∈ (wordToInc 0 v).map (· + 2), 3 ≤ x := fun x hx ↦ by
    rcases List.mem_map.mp hx with ⟨b, hb, rfl⟩
    have := pos_of_mem_wordToParts hv (by rw [wordToParts_def, List.mem_reverse]; exact hb); omega
  have hinj : Function.Injective (· + 2 : ℕ → ℕ) := fun _ _ h ↦ Nat.add_right_cancel h
  let S := (wordToInc 0 v).toFinset.filter fun b ↦ 0 < b ∧ Even b
  have hnot : (2 : ℕ) ∉ S.image (· + 2) := by simp [S]
  have htail : ((List.replicate r 2 ++ (wordToInc 0 v).map (· + 2)).toFinset.filter
      fun a ↦ 0 < a ∧ Even a) =
      if 1 ≤ r then insert 2 (S.image (· + 2)) else S.image (· + 2) := by
    ext a
    simp only [Finset.mem_filter, List.mem_toFinset, List.mem_append]
    by_cases ha2 : a = 2
    · subst ha2
      have hnot2 : 2 ∉ (wordToInc 0 v).map (· + 2) := fun h ↦ by have := hge3 2 h; omega
      by_cases hr : 1 ≤ r
      · simp [hr, hnot2, Nat.ne_of_gt (by omega : 0 < r)]
      · simp [hnot2, hnot, show r = 0 from by omega]
    · have hmem : a ∉ List.replicate r 2 := by simp [ha2]
      by_cases hr : 1 ≤ r <;>
        simp only [hr, ↓reduceIte, Finset.mem_insert, ha2, false_or, Finset.mem_image,
          Finset.mem_filter, List.mem_toFinset, S, hmem, false_or, List.mem_map]
      · constructor
        · rintro ⟨⟨b, hb, rfl⟩, _, hev⟩
          have hbpos := pos_of_mem_wordToParts hv
            (by rw [wordToParts_def, List.mem_reverse]; exact hb)
          exact ⟨b, ⟨hb, hbpos, (Nat.even_add.mp hev).mpr (by decide)⟩, rfl⟩
        · rintro ⟨b, ⟨hb, _, hbev⟩, rfl⟩
          exact ⟨⟨b, hb, rfl⟩, by omega, hbev.add (by decide)⟩
      · constructor
        · rintro ⟨⟨b, hb, rfl⟩, _, hev⟩
          have hbpos := pos_of_mem_wordToParts hv
            (by rw [wordToParts_def, List.mem_reverse]; exact hb)
          exact ⟨b, ⟨hb, hbpos, (Nat.even_add.mp hev).mpr (by decide)⟩, rfl⟩
        · rintro ⟨b, ⟨hb, _, hbev⟩, rfl⟩
          exact ⟨⟨b, hb, rfl⟩, by omega, hbev.add (by decide)⟩
  rw [hwt, htail]
  change _ = (if 1 ≤ r then 1 else 0) + S.card
  by_cases hr : 1 ≤ r
  · simp [hr, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
      Nat.add_comm]
  · simp [hr, Finset.card_image_of_injective _ hinj]

/-! ### Section 4 Remark 1: Direct sum of $\mathrm{dif}_d$ over $\mathcal{H}_n$ -/

private def fixedCoordsEquiv {α : Type*} (P : α → Prop) [DecidablePred P] (c : α → Bool) :
    { g : α → Bool // ∀ a, P a → g a = c a } ≃ ({ a : α // ¬ P a } → Bool) where
  toFun g a := g.1 a.1
  invFun h := ⟨fun a ↦ if ha : P a then c a else h ⟨a, ha⟩, fun a ha ↦ by simp [ha]⟩
  left_inv g := by
    apply Subtype.ext; ext a
    by_cases ha : P a <;> simp [ha, g.2]
  right_inv h := by ext a; simp [a.2]

private theorem card_lambdaSeq_fixed {n : ℕ} (hn : 1 ≤ n) (P : Fin (n - 1) → Prop)
    [DecidablePred P] (c : Fin (n - 1) → Bool) :
    #{w : LambdaSeq n | ∀ p : Fin (n - 1), P p → lambdaSeqEquivFun n hn w p = c p} =
      2 ^ (n - 1 - #{p : Fin (n - 1) | P p}) := by
  let s : Finset (LambdaSeq n) :=
    Finset.univ.filter fun w : LambdaSeq n ↦
      ∀ p : Fin (n - 1), P p → lambdaSeqEquivFun n hn w p = c p
  have e : { w : LambdaSeq n // ∀ p : Fin (n - 1), P p → lambdaSeqEquivFun n hn w p = c p } ≃
      { g : Fin (n - 1) → Bool // ∀ p, P p → g p = c p } :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨lambdaSeqEquivFun n hn w, hw⟩
      invFun := fun ⟨g, hg⟩ ↦ ⟨(lambdaSeqEquivFun n hn).symm g, by
        intro p hp; rw [Equiv.apply_symm_apply]; exact hg p hp⟩
      left_inv := fun ⟨w, _⟩ ↦ by simp
      right_inv := fun ⟨g, _⟩ ↦ by simp }
  have e2 : s ≃
      { w : LambdaSeq n // ∀ p : Fin (n - 1), P p → lambdaSeqEquivFun n hn w p = c p } :=
    { toFun := fun ⟨w, hw⟩ ↦ ⟨w, (Finset.mem_filter.mp hw).2⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  change s.card = _
  rw [← Fintype.card_coe s, Fintype.card_congr ((e2.trans e).trans (fixedCoordsEquiv P c)),
    Fintype.card_fun, Fintype.card_bool]
  congr 1
  have hsum := Fintype.card_subtype_compl P
  simp only [Fintype.card_fin, Fintype.card_subtype] at hsum ⊢
  convert hsum using 2

theorem card_lambdaSeq_gap_at_lt {n j i : ℕ} (hj : 1 ≤ j) (hi1 : 1 ≤ i) (hi2 : i < n - j) :
    #{w : LambdaSeq n |
      w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
        ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} =
      2 ^ (n - j - 2) := by
  have hn1 : 1 ≤ n := by omega
  let P : Fin (n - 1) → Prop := fun p ↦ i - 1 ≤ p.val ∧ p.val ≤ i + j - 1
  let c : Fin (n - 1) → Bool := fun p ↦ decide (p.val = i - 1 ∨ p.val = i + j - 1)
  have hflt : Finset.univ.filter (fun w : LambdaSeq n ↦
      w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
        ∀ t < j, 1 ≤ t → w.1[i + t]? = some false) =
      Finset.univ.filter (fun w : LambdaSeq n ↦
        ∀ p : Fin (n - 1), P p → lambdaSeqEquivFun n hn1 w p = c p) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, c, lambdaSeqEquivFun_apply]
    have hlt1 : i < w.1.length := by rw [w.2.1]; omega
    have hlt2 : i + j < w.1.length := by rw [w.2.1]; omega
    constructor
    · rintro ⟨hw1, hw2, hwf⟩ p hp
      rcases eq_or_lt_of_le hp.1 with hleft | hmid
      · have heq : p.val + 1 = i := by omega
        rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at hw1
        simp only [← hleft, decide_true, true_or]
        simpa [← heq] using hw1
      · rcases eq_or_lt_of_le hp.2 with hright | hmid2
        · have heq : p.val + 1 = i + j := by omega
          rw [List.getElem?_eq_getElem hlt2, Option.some.injEq] at hw2
          simp only [hright, or_true, decide_true]
          simpa [← heq] using hw2
        · have ht1 : 1 ≤ p.val + 1 - i := by omega
          have ht2 : p.val + 1 - i < j := by omega
          have hwt := hwf (p.val + 1 - i) ht2 ht1
          have hlt3 : i + (p.val + 1 - i) < w.1.length := by rw [w.2.1]; omega
          rw [List.getElem?_eq_getElem hlt3, Option.some.injEq] at hwt
          have heq : i + (p.val + 1 - i) = p.val + 1 := by omega
          simp only [heq] at hwt
          simp [show p.val ≠ i - 1 from by omega, show p.val ≠ i + j - 1 from by omega, hwt]
    · intro hg
      refine ⟨?_, ?_, fun t htj ht1 ↦ ?_⟩
      · have hp1 : P ⟨i - 1, by omega⟩ := ⟨le_rfl, show i - 1 ≤ i + j - 1 from by omega⟩
        have h1 := hg ⟨i - 1, by omega⟩ hp1
        simp only [decide_true, true_or] at h1
        rw [List.getElem?_eq_getElem hlt1]
        simpa [show (i - 1) + 1 = i from by omega] using h1
      · have hp2 : P ⟨i + j - 1, by omega⟩ :=
          ⟨show i - 1 ≤ i + j - 1 from by omega, le_rfl⟩
        have h2 := hg ⟨i + j - 1, by omega⟩ hp2
        simp only [or_true, decide_true] at h2
        rw [List.getElem?_eq_getElem hlt2]
        simpa [show (i + j - 1) + 1 = i + j from by omega] using h2
      · have hpt : P ⟨i + t - 1, by omega⟩ :=
          ⟨show i - 1 ≤ i + t - 1 from by omega, show i + t - 1 ≤ i + j - 1 from by omega⟩
        have ht := hg ⟨i + t - 1, by omega⟩ hpt
        have hne1 : i + t - 1 ≠ i - 1 := by omega
        have hne2 : i + t - 1 ≠ i + j - 1 := by omega
        simp only [hne1, hne2, or_self, decide_false] at ht
        rw [List.getElem?_eq_getElem (by rw [w.2.1]; omega)]
        simpa [show (i + t - 1) + 1 = i + t from by omega] using ht
  rw [hflt, card_lambdaSeq_fixed hn1 P c]
  have hP : #{p : Fin (n - 1) | P p} = j + 1 := by
    rw [← Finset.card_range (j + 1)]
    refine Finset.card_bij (fun (p : Fin (n - 1)) _ ↦ p.val - (i - 1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
      rw [Finset.mem_range]; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp₁ hp₂
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨(i - 1) + k, by omega⟩, by simp [P]; omega, by simp⟩
  rw [hP]; congr 1; omega

theorem card_lambdaSeq_gap_at_last {n j : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) :
    #{w : LambdaSeq n |
      w.1[n - j]? = some true ∧ w.1[(n - j) + j]? = some true ∧
        ∀ t < j, 1 ≤ t → w.1[(n - j) + t]? = some false} =
      2 ^ (n - j - 1) := by
  have hn1 : 1 ≤ n := by omega
  let P : Fin (n - 1) → Prop := fun p ↦ n - j - 1 ≤ p.val
  let c : Fin (n - 1) → Bool := fun p ↦ decide (p.val = n - j - 1)
  have hflt : Finset.univ.filter (fun w : LambdaSeq n ↦
      w.1[n - j]? = some true ∧ w.1[(n - j) + j]? = some true ∧
        ∀ t < j, 1 ≤ t → w.1[(n - j) + t]? = some false) =
      Finset.univ.filter (fun w : LambdaSeq n ↦
        ∀ p : Fin (n - 1), P p → lambdaSeqEquivFun n hn1 w p = c p) := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, c, lambdaSeqEquivFun_apply]
    have hlt1 : n - j < w.1.length := by rw [w.2.1]; omega
    have hlt2 : (n - j) + j < w.1.length := by rw [w.2.1]; omega
    constructor
    · rintro ⟨hw1, _, hwf⟩ p hp
      rcases eq_or_lt_of_le hp with hleft | hmid
      · have heq : p.val + 1 = n - j := by omega
        rw [List.getElem?_eq_getElem hlt1, Option.some.injEq] at hw1
        simp only [← hleft, decide_true]
        simpa [← heq] using hw1
      · have ht1 : 1 ≤ p.val + 1 - (n - j) := by omega
        have ht2 : p.val + 1 - (n - j) < j := by have := p.isLt; omega
        have hwt := hwf (p.val + 1 - (n - j)) ht2 ht1
        have hlt3 : (n - j) + (p.val + 1 - (n - j)) < w.1.length := by rw [w.2.1]; omega
        rw [List.getElem?_eq_getElem hlt3, Option.some.injEq] at hwt
        have heq : (n - j) + (p.val + 1 - (n - j)) = p.val + 1 := by omega
        simp only [heq] at hwt
        simp [show p.val ≠ n - j - 1 from by omega, hwt]
    · intro hg
      refine ⟨?_, ?_, fun t htj ht1 ↦ ?_⟩
      · have h1 := hg ⟨n - j - 1, by omega⟩ le_rfl
        simp only [decide_true] at h1
        rw [List.getElem?_eq_getElem hlt1]
        simpa [show (n - j - 1) + 1 = n - j from by omega] using h1
      · have hlast := lambdaSeq_getElem_last w
        rw [List.getElem?_eq_getElem hlt2]
        simpa [show (n - j) + j = n from by omega] using hlast
      · have hpt : P ⟨(n - j) + t - 1, by omega⟩ :=
          show n - j - 1 ≤ (n - j) + t - 1 from by omega
        have ht := hg ⟨(n - j) + t - 1, by omega⟩ hpt
        have hne : (n - j) + t - 1 ≠ n - j - 1 := by omega
        simp only [hne, decide_false] at ht
        rw [List.getElem?_eq_getElem (by rw [w.2.1]; omega)]
        simpa [show ((n - j) + t - 1) + 1 = (n - j) + t from by omega] using ht
  rw [hflt, card_lambdaSeq_fixed hn1 P c]
  have hP : #{p : Fin (n - 1) | P p} = j := by
    suffices h : #{p : Fin (n - 1) | P p} = (Finset.range j).card by simpa using h
    refine Finset.card_bij (fun (p : Fin (n - 1)) _ ↦ p.val - (n - j - 1)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp
      rw [Finset.mem_range]; have := p.isLt; omega
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hp₁ hp₂
      exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ⟨⟨(n - j - 1) + k, by omega⟩, by simp [P]; omega, by simp⟩
  rw [hP]; congr 1; omega

theorem sum_card_lambdaSeq_gap {n j : ℕ} (hj : 1 ≤ j) (hn : j + 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - j),
      #{w : LambdaSeq n |
        w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
          ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} =
      (n - j - 1) * 2 ^ (n - j - 2) + 2 ^ (n - j - 1) := by
  have hsplit : Finset.Icc 1 (n - j) = insert (n - j) (Finset.Ico 1 (n - j)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have hrest : ∑ i ∈ Finset.Ico 1 (n - j), #{w : LambdaSeq n |
      w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
        ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} =
      (n - j - 1) * 2 ^ (n - j - 2) := by
    have hcongr : ∀ i ∈ Finset.Ico 1 (n - j),
        #{w : LambdaSeq n |
          w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
            ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} =
          2 ^ (n - j - 2) := fun i hi ↦ by
      rw [Finset.mem_Ico] at hi; exact card_lambdaSeq_gap_at_lt hj hi.1 hi.2
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Ico, smul_eq_mul]
  rw [hrest, card_lambdaSeq_gap_at_last hj hn, add_comm]

private theorem seqDif_eq_sum_Icc (n d : ℕ) (w : LambdaSeq n) :
    seqDif d w.1 = ∑ j ∈ Finset.Icc 1 d, #{i : Fin n |
      1 ≤ i.val ∧ i.val ≤ n - j ∧ w.1[i.val]? = some true ∧ w.1[i.val + j]? = some true ∧
        ∀ t < j, 1 ≤ t → w.1[i.val + t]? = some false} := by
  rw [seqDif_def]
  have hlen : w.1.length - 1 = n := by rw [w.2.1]; omega
  have hcard : #{i : Fin (w.1.length - 1) |
      1 ≤ i.val ∧ w.1[i.val] = true ∧
        ∃ k ∈ (Finset.Icc 1 d : Finset ℕ), w.1[i.val + k]? = some true ∧
          ∀ j < k, 1 ≤ j → w.1[i.val + j]? = some false} =
      #{i : Fin n |
        1 ≤ i.val ∧ w.1[i.val]'(by rw [w.2.1]; omega) = true ∧
          ∃ k ∈ (Finset.Icc 1 d : Finset ℕ), w.1[i.val + k]? = some true ∧
            ∀ j < k, 1 ≤ j → w.1[i.val + j]? = some false} := by
    refine Finset.card_equiv (finCongr hlen) fun i ↦ ?_
    simp [finCongr_apply]
  rw [hcard, ← Finset.card_biUnion]
  · congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_Icc]
    constructor
    · rintro ⟨hi1, hwi, k, hk, hwk, hwf⟩
      have hlt : i.val + k < w.1.length := (List.getElem?_eq_some_iff.mp hwk).1
      have hi_lt : i.val < w.1.length := by rw [w.2.1]; omega
      exact ⟨k, hk, hi1, by rw [w.2.1] at hlt; omega,
        by rw [List.getElem?_eq_getElem hi_lt, hwi], hwk, hwf⟩
    · rintro ⟨j, hj, hi1, _, hwi, hwj, hwf⟩
      have hi_lt : i.val < w.1.length := by rw [w.2.1]; omega
      rw [List.getElem?_eq_getElem hi_lt, Option.some.injEq] at hwi
      exact ⟨hi1, hwi, j, hj, hwj, hwf⟩
  · intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h2 := hi2.2.2.2.2 j₁ hlt (Finset.mem_Icc.mp hj₁).1
      rw [hi1.2.2.2.1] at h2; cases h2
    · have h2 := hi1.2.2.2.2 j₂ hgt (Finset.mem_Icc.mp hj₂).1
      rw [hi2.2.2.2.1] at h2; cases h2

private theorem sum_gap_step_algebra (k : ℕ) (hk : 1 ≤ k) :
    (k - 1) * 2 ^ (k - 2) + 2 ^ (k - 1) = k * 2 ^ (k - 1) - (k - 1) * 2 ^ (k - 2) ∧
      (k - 1) * 2 ^ (k - 2) ≤ k * 2 ^ (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · have hpow : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
      rw [show k - 1 = (k - 2) + 1 from by omega, pow_succ']
    set p := 2 ^ (k - 2)
    set m := k - 1
    have hkm : k = m + 1 := by omega
    rw [hpow, hkm]
    have heq : (m + 1) * (2 * p) = m * p + (m * p + 2 * p) := by ring
    refine ⟨?_, ?_⟩
    · rw [heq, Nat.add_sub_cancel_left]
    · rw [heq]; exact Nat.le_add_right _ _

private theorem sum_gap_telescope (n d : ℕ) (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∑ j ∈ Finset.Icc 1 d, ((n - j) * 2 ^ (n - j - 1) - (n - j - 1) * 2 ^ (n - j - 2)) =
      (n - 1) * 2 ^ (n - 2) - (n - d - 1) * 2 ^ (n - d - 2) := by
  induction d, hd using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have h1 : n - 1 - 1 = n - 2 := by omega
    rw [h1]
  | succ k hk ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih (by omega)]
    have hle1 := (sum_gap_step_algebra (n - (k + 1)) (by omega)).2
    have hle2 : (n - k - 1) * 2 ^ (n - k - 2) ≤ (n - 1) * 2 ^ (n - 2) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    have heq : n - k - 1 = n - (k + 1) := by omega
    have heq2 : n - k - 2 = n - (k + 1) - 1 := by omega
    rw [heq, heq2] at hle2 ⊢
    omega

theorem sum_difCount_H_of_gt {n d : ℕ} (hd : 1 ≤ d) (hn : d + 1 ≤ n) :
    ∑ lam ∈ H n, difCount d lam.2 =
      (n - 1) * 2 ^ (n - 2) - (n - d - 1) * 2 ^ (n - d - 2) := by
  have h1 : ∑ lam ∈ H n, difCount d lam.2 = ∑ w : LambdaSeq n, seqDif d w.1 := by
    rw [← Finset.sum_coe_sort (H n)]
    exact Fintype.sum_equiv (equivLambdaSeq n) _ _ fun lam ↦ difCount_eq_seqDif d lam
  have h2 : ∑ w : LambdaSeq n, seqDif d w.1 =
      ∑ j ∈ Finset.Icc 1 d, ∑ i ∈ Finset.Icc 1 (n - j),
        #{w : LambdaSeq n |
          w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
            ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} := by
    calc ∑ w : LambdaSeq n, seqDif d w.1
        = ∑ w : LambdaSeq n, ∑ j ∈ Finset.Icc 1 d, #{i : Fin n |
            1 ≤ i.val ∧ i.val ≤ n - j ∧ w.1[i.val]? = some true ∧
              w.1[i.val + j]? = some true ∧ ∀ t < j, 1 ≤ t → w.1[i.val + t]? = some false} :=
          Finset.sum_congr rfl fun w _ ↦ seqDif_eq_sum_Icc n d w
      _ = ∑ j ∈ Finset.Icc 1 d, ∑ w : LambdaSeq n, #{i : Fin n |
            1 ≤ i.val ∧ i.val ≤ n - j ∧ w.1[i.val]? = some true ∧
              w.1[i.val + j]? = some true ∧ ∀ t < j, 1 ≤ t → w.1[i.val + t]? = some false} :=
          Finset.sum_comm
      _ = ∑ j ∈ Finset.Icc 1 d, ∑ i ∈ Finset.Icc 1 (n - j), #{w : LambdaSeq n |
            w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
              ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          have hpull : ∀ i : Fin n,
              (∑ x : LambdaSeq n, if 1 ≤ i.val ∧ i.val ≤ n - j ∧ x.1[i.val]? = some true ∧
                  x.1[i.val + j]? = some true ∧ ∀ t < j, 1 ≤ t → x.1[i.val + t]? = some false
                then 1 else 0) =
              if 1 ≤ i.val ∧ i.val ≤ n - j then
                ∑ x : LambdaSeq n, if x.1[i.val]? = some true ∧
                    x.1[i.val + j]? = some true ∧ ∀ t < j, 1 ≤ t → x.1[i.val + t]? = some false
                  then 1 else 0
              else 0 := fun i ↦ by
            by_cases hi1 : 1 ≤ i.val
            · by_cases hi2 : i.val ≤ n - j
              · simp [hi1, hi2]
              · simp [hi1, hi2]
            · simp [hi1]
          simp_rw [hpull]
          rw [← Finset.sum_filter (p := fun i : Fin n ↦ 1 ≤ i.val ∧ i.val ≤ n - j)]
          refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
          · intro i hi; simpa using hi
          · intro i₁ _ i₂ _ h; exact Fin.ext h
          · intro i hi
            have hi_lt : i < n := by
              rw [Finset.mem_Icc] at hi; have := (Finset.mem_Icc.mp hj).1; omega
            exact ⟨⟨i, hi_lt⟩, by simpa using Finset.mem_Icc.mp hi, rfl⟩
          · intro i _
            rfl
  rw [h1, h2]
  have hsum_j : ∑ j ∈ Finset.Icc 1 d, ∑ i ∈ Finset.Icc 1 (n - j), #{w : LambdaSeq n |
        w.1[i]? = some true ∧ w.1[i + j]? = some true ∧
          ∀ t < j, 1 ≤ t → w.1[i + t]? = some false} =
      ∑ j ∈ Finset.Icc 1 d, ((n - j) * 2 ^ (n - j - 1) - (n - j - 1) * 2 ^ (n - j - 2)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_Icc] at hj
    rw [sum_card_lambdaSeq_gap hj.1 (by omega)]
    exact (sum_gap_step_algebra (n - j) (by omega)).1
  rw [hsum_j, sum_gap_telescope n d hd hn]

theorem sum_difCount_H_of_le {n d : ℕ} (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    ∑ lam ∈ H n, difCount d lam.2 = (n - 1) * 2 ^ (n - 2) := by
  rcases eq_or_lt_of_le hn1 with rfl | hn2
  · simp [H_one, difCount_def, partsList_def]
  · have h_eq : ∑ lam ∈ H n, difCount d lam.2 = ∑ lam ∈ H n, difCount (n - 1) lam.2 := by
      refine Finset.sum_congr rfl fun lam hlam ↦ ?_
      rw [difCount_eq_seqDif d ⟨lam, hlam⟩, difCount_eq_seqDif (n - 1) ⟨lam, hlam⟩,
        seqDif_def, seqDif_def]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
      · rintro ⟨k, hk, hwk, hwf⟩
        have hlt := (List.getElem?_eq_some_iff.mp hwk).1
        have hlen := lambdaSeq_length (equivLambdaSeq n ⟨lam, hlam⟩)
        exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by omega⟩, hwk, hwf⟩
      · rintro ⟨k, hk, hwk, hwf⟩
        exact ⟨k, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1,
          by have := (Finset.mem_Icc.mp hk).2; omega⟩, hwk, hwf⟩
    rw [h_eq, sum_difCount_H_of_gt (by omega : 1 ≤ n - 1) (by omega : (n - 1) + 1 ≤ n)]
    rw [show n - (n - 1) - 1 = 0 from by omega, zero_mul, Nat.sub_zero]

end Papers.arxiv_2204_02879
