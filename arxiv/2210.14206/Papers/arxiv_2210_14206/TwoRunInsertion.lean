module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Zoe
   Markman, Izah Tahir, Amanda Verga, "On Flattened Parking Functions", arXiv:2210.14206,
   https://arxiv.org/abs/2210.14206. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Papers.arxiv_2210_14206.SInsertion

import Mathlib.Tactic.FinCases
import Papers.arxiv_2210_14206.WordOps

/-!
# Two-Run Singleton-Insertion Flattened Parking Functions and Hook Partitions

This module formalizes the second half of Section 3 of Elder, Harris, Markman, Tahir, and Verga,
*On Flattened Parking Functions* (`arXiv:2210.14206`), under standard Lean axioms: the two-run
singleton-insertion swap bijection together with its $\ell = 2$ boundary erratum and three-run
counterexample, the hook-partition product-sum identity (OEIS A077802) on canonical
`Nat.Partition`, the inductive enumeration of $\mathrm{flat}_2(\mathcal{PF}_n(\{2\}))$, and the
general enumerative formula for $\lvert\mathrm{flat}_2(\mathcal{PF}_n(\{\ell\}))\rvert$ together
with its $\ell = n + 1$ upper-bound erratum.

## Main declarations

* **Two-run swap bijection, Erratum #2, and 3-run remark**:
  * `flatInsCountRuns_three_singleton_one_two`, `flatInsCountRuns_three_singleton_two_two`,
    `flatInsCountRuns_three_two_ne`, `not_nonempty_flatInsertionPFOfRuns_three_two_equiv`,
    `flatInsCountRuns_two_singleton_one_and_two`,
    `not_nonempty_flatInsertionPFOfRuns_two_two_equiv`: counterexamples at $\ell = 2$.
  * `pf14232`, `pf13242`, `mem_flatInsertionPFOfRuns_pf14232`,
    `mem_flatInsertionPFOfRuns_pf13242`, `flatInsCountRuns_four_singleton_two_three`,
    `flatInsertionPFOfRuns_four_singleton_two_three_eq`, `swapUp_pf14232_eq`,
    `not_isFlattened_swapUp_pf14232`: concrete $3$-run counterexample at $n = 4$, $\ell = 3$.
  * `flatInsertionPFOfRunsTwoSwapEquiv`, `flatInsCountRuns_singleton_two_swap`: repaired bijection
    and counting identity for $3 \le \ell \le n$.
* **Hook partitions (`\label{prop:help_from_A}`, OEIS A077802)**:
  * `IsHookPartition`, `hookPartitions`, `hookPartitionOfFin`, `hookPartitionsEquivFin`,
    `sum_prod_succ_hookPartitions`.
* **Two-run $\{2\}$-insertion enumeration**:
  * `flatInsCount_three_singleton_two`, `monoSingletonTwoWord`,
    `flatInsertionPFOfRuns_singleton_two_one_eq`, `flatInsCountRuns_singleton_two_one`,
    `flatInsertionPFOfRunsSingletonTwoStepEquiv`, `flatInsCountRuns_singleton_two_succ`,
    `flatInsCountRuns_singleton_two_eq_sum`.
* **General two-run $\{\ell\}$-insertion enumeration and Erratum #3**:
  * `flatInsCountRuns_three_singleton_four_two`, `flatInsCountRuns_three_singleton_four_ne_sum`:
    counterexample at $n = 3$, $\ell = 4$.
  * `flatInsCountRuns_singleton_two_runs`,
    `flatInsCountRuns_singleton_two_runs_eq_hookPartitions`: repaired enumerative formula for
    $3 \le n$ and $2 \le \ell \le n$.

## Source correspondence

* `main.tex`, Section 3 (lines 376–498):
  * Theorem `\label{bijection2runs}` (lines 378–446) and Remark (lines 448–451).
  * Theorem `\label{enum result}` (lines 454–456).
  * Lemma `\label{prop:help_from_A}` (lines 459–468).
  * Lemma `\label{thm:hooknumbersbijection}` (lines 470–496).

## Formalization Notes

1. **Erratum #2 (`\label{bijection2runs}`, lines 378–380)**: The statement allows $\ell = 2$ via
   $2 \le \ell \le n$, but when $\ell = 2$ the map $\psi$ in Case 2 ($a_i = 1, a_j = 2, a_k = 1$)
   replaces the initial entry $a_1 = 1$ of Run 1 with $2$, breaking flattenedness at line 417.
   Concretely, at $n = 3, \ell = 2$, $\lvert\mathrm{flat}_2(\mathcal{PF}_3(\{1\}))\rvert = 4 \neq
   2 = \lvert\mathrm{flat}_2(\mathcal{PF}_3(\{2\}))\rvert$, and at $n = 2, \ell = 2$,
   $\lvert\mathrm{flat}_2(\mathcal{PF}_2(\{1\}))\rvert = 1 \neq 0 =
   \lvert\mathrm{flat}_2(\mathcal{PF}_2(\{2\}))\rvert$. Repaired by requiring $3 \le \ell \le n$.
2. **Erratum #3 (`\label{enum result}`, lines 454–456)**: The statement writes $n \ge 3$ and
   $\ell \ge 2$, omitting the upper bound $\ell \le n$ from `\label{bijection2runs}` even though
   $\{\ell\} \subseteq [n + 1]$ is valid at $\ell = n + 1$. At $n = 3, \ell = 4$,
   $\lvert\mathrm{flat}_2(\mathcal{PF}_3(\{4\}))\rvert = 4 \neq 2 = \sum_{i=0}^{0} 2^i (2 - i)$.
   Repaired by requiring $2 \le \ell \le n$.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### Two-run swap bijection, $\ell = 2$ boundary erratum, and three-run remark -/

/-- At `n = 3`, there are `4` flattened `{1}`-insertion parking functions with `2` runs
(`1132`, `1231`, `1312`, `1321`). -/
theorem flatInsCountRuns_three_singleton_one_two :
    flatInsCountRuns ({1} : Multiset ℕ) 3 2 = 4 := by
  rw [flatInsCountRuns_eq_card_fin (m := 4) (b := 3) rfl (by decide)]
  decide

/-- At `n = 3`, there are `2` flattened `{2}`-insertion parking functions with `2` runs
(`1232` and `1322`). -/
theorem flatInsCountRuns_three_singleton_two_two :
    flatInsCountRuns ({2} : Multiset ℕ) 3 2 = 2 := by
  rw [flatInsCountRuns_eq_card_fin (m := 4) (b := 3) rfl (by decide)]
  decide

/-- Counterexample at `n = 3`, `ℓ = 2`: `flatInsCountRuns {1} 3 2 ≠ flatInsCountRuns {2} 3 2`. -/
theorem flatInsCountRuns_three_two_ne :
    flatInsCountRuns ({1} : Multiset ℕ) 3 2 ≠ flatInsCountRuns ({2} : Multiset ℕ) 3 2 := by
  rw [flatInsCountRuns_three_singleton_one_two, flatInsCountRuns_three_singleton_two_two]
  decide

/-- At `n = 3` and `ℓ = 2` (satisfying `2 ≤ ℓ ≤ n`), `flatInsertionPFOfRuns 3 {ℓ - 1} 2` and
`flatInsertionPFOfRuns 3 {ℓ} 2` are not in bijection. -/
theorem not_nonempty_flatInsertionPFOfRuns_three_two_equiv :
    (2 ≤ 2 ∧ 2 ≤ 3) ∧
      ¬ Nonempty
        ({w // w ∈ flatInsertionPFOfRuns 3 ({2 - 1} : Multiset ℕ) 2} ≃
          {w // w ∈ flatInsertionPFOfRuns 3 ({2} : Multiset ℕ) 2}) := by
  refine ⟨⟨le_rfl, by decide⟩, fun ⟨e⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Nat.reduceSub, ← flatInsCountRuns_def] at hcard
  exact flatInsCountRuns_three_two_ne hcard

/-- At `n = 2` and `ℓ = 2`, `flatInsCountRuns {1} 2 2 = 1` whereas
`flatInsCountRuns {2} 2 2 = 0`. -/
theorem flatInsCountRuns_two_singleton_one_and_two :
    flatInsCountRuns ({1} : Multiset ℕ) 2 2 = 1 ∧
      flatInsCountRuns ({2} : Multiset ℕ) 2 2 = 0 := by
  constructor
  · rw [flatInsCountRuns_eq_card_fin (m := 3) (b := 2) rfl (by decide)]
    decide
  · rw [flatInsCountRuns_eq_card_fin (m := 3) (b := 2) rfl (by decide)]
    decide

/-- At `n = 2` and `ℓ = 2` (satisfying `2 ≤ ℓ ≤ n`), `flatInsertionPFOfRuns 2 {ℓ - 1} 2` and
`flatInsertionPFOfRuns 2 {ℓ} 2` are not in bijection. -/
theorem not_nonempty_flatInsertionPFOfRuns_two_two_equiv :
    (2 ≤ 2 ∧ 2 ≤ 2) ∧
      ¬ Nonempty
        ({w // w ∈ flatInsertionPFOfRuns 2 ({2 - 1} : Multiset ℕ) 2} ≃
          {w // w ∈ flatInsertionPFOfRuns 2 ({2} : Multiset ℕ) 2}) := by
  refine ⟨⟨le_rfl, le_rfl⟩, fun ⟨e⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, Nat.reduceSub, ← flatInsCountRuns_def] at hcard
  rw [flatInsCountRuns_two_singleton_one_and_two.1,
    flatInsCountRuns_two_singleton_one_and_two.2] at hcard
  exact Nat.one_ne_zero hcard

/-- The five-letter word `14232` in `flatInsertionPFOfRuns 4 {2} 3`. -/
def pf14232 : Fin (4 + ({2} : Multiset ℕ).card) → ℕ := ![1, 4, 2, 3, 2]

/-- Definitional unfolding of `pf14232`. -/
theorem pf14232_def :
    pf14232 = ![1, 4, 2, 3, 2] ∘ Fin.cast (show 4 + ({2} : Multiset ℕ).card = 5 from rfl) := by
  rfl

/-- The five-letter word `13242` in `flatInsertionPFOfRuns 4 {2} 3`. -/
def pf13242 : Fin (4 + ({2} : Multiset ℕ).card) → ℕ := ![1, 3, 2, 4, 2]

/-- Definitional unfolding of `pf13242`. -/
theorem pf13242_def :
    pf13242 = ![1, 3, 2, 4, 2] ∘ Fin.cast (show 4 + ({2} : Multiset ℕ).card = 5 from rfl) := by
  rfl

/-- The five-letter word `14332` obtained by applying `swapUp` at `v = 2` to `14232`. -/
def pf14332 : Fin (4 + ({2} : Multiset ℕ).card) → ℕ := ![1, 4, 3, 3, 2]

/-- Definitional unfolding of `pf14332`. -/
theorem pf14332_def :
    pf14332 = ![1, 4, 3, 3, 2] ∘ Fin.cast (show 4 + ({2} : Multiset ℕ).card = 5 from rfl) := by
  rfl

/-- `14232` belongs to `flatInsertionPFOfRuns 4 {2} 3`. -/
theorem mem_flatInsertionPFOfRuns_pf14232 :
    pf14232 ∈ flatInsertionPFOfRuns 4 ({2} : Multiset ℕ) 3 := by
  rw [mem_flatInsertionPFOfRuns, mem_insertionParkingFunctions_iff_wordMultiset, pf14232_def]
  decide

/-- `13242` belongs to `flatInsertionPFOfRuns 4 {2} 3`. -/
theorem mem_flatInsertionPFOfRuns_pf13242 :
    pf13242 ∈ flatInsertionPFOfRuns 4 ({2} : Multiset ℕ) 3 := by
  rw [mem_flatInsertionPFOfRuns, mem_insertionParkingFunctions_iff_wordMultiset, pf13242_def]
  decide

private lemma eq_14232_or_13242_of_props {u : Fin 5 → ℕ}
    (hms : wordMultiset u = (Finset.Icc 1 4).val + {2})
    (hflat : IsFlattened u) (hrun : runCount u = 3) :
    u = ![1, 4, 2, 3, 2] ∨ u = ![1, 3, 2, 4, 2] := by
  have hc1 : (Finset.univ.filter fun i : Fin 5 ↦ u i = 1).card = 1 := by
    rw [← count_wordMultiset, hms]; decide
  have hc2 : (Finset.univ.filter fun i : Fin 5 ↦ u i = 2).card = 2 := by
    rw [← count_wordMultiset, hms]; decide
  have hc3 : (Finset.univ.filter fun i : Fin 5 ↦ u i = 3).card = 1 := by
    rw [← count_wordMultiset, hms]; decide
  have hc4 : (Finset.univ.filter fun i : Fin 5 ↦ u i = 4).card = 1 := by
    rw [← count_wordMultiset, hms]; decide
  have hb : ∀ i : Fin 5, 1 ≤ u i ∧ u i ≤ 4 := fun i ↦ by
    have hmem : u i ∈ (Finset.Icc 1 4).val + ({2} : Multiset ℕ) :=
      hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩
    rcases Multiset.mem_add.mp hmem with hI | hs
    · exact Finset.mem_Icc.mp (Finset.mem_val.mp hI)
    · rw [Multiset.mem_singleton.mp hs]; decide
  have hb0 := hb 0; have hb1 := hb 1; have hb2 := hb 2; have hb3 := hb 3; have hb4 := hb 4
  obtain ⟨i₁, hi₁⟩ := mem_wordMultiset.mp (show 1 ∈ wordMultiset u by rw [hms]; decide)
  have h0_le := apply_zero_le_of_isFlattened hflat i₁
  have h0 : u 0 = 1 := by omega
  rw [Finset.card_filter, Fin.sum_univ_five] at hc1 hc2 hc3 hc4
  have hne1 : u 1 ≠ 1 ∧ u 2 ≠ 1 ∧ u 3 ≠ 1 ∧ u 4 ≠ 1 := by split_ifs at hc1 <;> omega
  have hdesc : (Finset.univ.filter fun j : Fin 4 ↦ u j.succ < u j.castSucc).card + 1 = 3 :=
    (runCount_succ_eq_add_one u).symm.trans hrun
  rw [Finset.card_filter, Fin.sum_univ_four] at hdesc
  have hn1 : ¬ u (0 : Fin 4).succ < u (0 : Fin 4).castSucc := by
    change ¬ u 1 < u 0; omega
  have hn12 : ¬ (u (1 : Fin 4).succ < u (1 : Fin 4).castSucc ∧
      u (2 : Fin 4).succ < u (2 : Fin 4).castSucc) := fun ⟨h21, h32⟩ ↦ by
    have hle := hflat ((isRunStart_succ_iff u 1).mpr h21) ((isRunStart_succ_iff u 2).mpr h32)
      (by decide)
    change u 2 ≤ u 3 at hle; change u 3 < u 2 at h32; omega
  have hn23 : ¬ (u (2 : Fin 4).succ < u (2 : Fin 4).castSucc ∧
      u (3 : Fin 4).succ < u (3 : Fin 4).castSucc) := fun ⟨h32, h43⟩ ↦ by
    have hle := hflat ((isRunStart_succ_iff u 2).mpr h32) ((isRunStart_succ_iff u 3).mpr h43)
      (by decide)
    change u 3 ≤ u 4 at hle; change u 4 < u 3 at h43; omega
  have hd : u 2 < u 1 ∧ u 4 < u 3 := by
    change u (1 : Fin 4).succ < u (1 : Fin 4).castSucc ∧
      u (3 : Fin 4).succ < u (3 : Fin 4).castSucc
    split_ifs at hdesc <;> omega
  have hle24 : u 2 ≤ u 4 :=
    hflat ((isRunStart_succ_iff u 1).mpr hd.1) ((isRunStart_succ_iff u 3).mpr hd.2) (by decide)
  have h24 : u 2 = 2 ∧ u 4 = 2 := by split_ifs at hc2 <;> omega
  have h3_or : u 1 = 3 ∨ u 3 = 3 := by split_ifs at hc3 <;> omega
  have h4_or : u 1 = 4 ∨ u 3 = 4 := by split_ifs at hc4 <;> omega
  have hvals : (u 1 = 4 ∧ u 3 = 3) ∨ (u 1 = 3 ∧ u 3 = 4) := by omega
  rcases hvals with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · left; ext i; fin_cases i <;> simp [h0, h1, h24.1, h3, h24.2]
  · right; ext i; fin_cases i <;> simp [h0, h1, h24.1, h3, h24.2]

/-- `flatInsertionPFOfRuns 4 {2} 3` consists of `14232` and `13242`. -/
theorem flatInsertionPFOfRuns_four_singleton_two_three_eq :
    flatInsertionPFOfRuns 4 ({2} : Multiset ℕ) 3 = {pf14232, pf13242} := by
  ext w
  simp only [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hw ↦ ?_, ?_⟩
  · obtain ⟨hwins, hflat, hrun⟩ := mem_flatInsertionPFOfRuns.mp hw
    have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
    rcases eq_14232_or_13242_of_props (u := w) hms hflat hrun with hw1 | hw2
    · left; rw [pf14232_def]; exact funext fun i ↦ congrFun hw1 i
    · right; rw [pf13242_def]; exact funext fun i ↦ congrFun hw2 i
  · rintro (rfl | rfl)
    · exact mem_flatInsertionPFOfRuns_pf14232
    · exact mem_flatInsertionPFOfRuns_pf13242

/-- At `n = 4`, there are `2` flattened `{2}`-insertion parking functions with `3` runs. -/
theorem flatInsCountRuns_four_singleton_two_three :
    flatInsCountRuns ({2} : Multiset ℕ) 4 3 = 2 := by
  have hne : pf14232 ≠ pf13242 := fun h ↦ by
    have h1 := congrFun h 1
    rw [pf14232_def, pf13242_def] at h1
    exact absurd h1 (by decide)
  rw [flatInsCountRuns_def, flatInsertionPFOfRuns_four_singleton_two_three_eq,
    Finset.card_pair hne]

/-- `pf14232` has `3` occurrences of `2` and `3` combined. -/
theorem card_threeOccSet_pf14232 : (threeOccSet pf14232 2).card = 3 := by
  rw [threeOccSet_def, pf14232_def]
  decide

/-- Applying the upward swap `swapUp` at value `2` (`ℓ = 3`) to `14232` yields `14332`. -/
theorem swapUp_pf14232_eq :
    swapUp pf14232 2 card_threeOccSet_pf14232 = pf14332 := by
  let e := (threeOccSet pf14232 2).orderEmbOfFin card_threeOccSet_pf14232
  have hset : threeOccSet pf14232 2 = {2, 3, 4} := by
    ext p; rw [mem_threeOccSet_iff, pf14232_def]; fin_cases p <;> decide
  have hm0 : e 0 ∈ ({2, 3, 4} : Finset (Fin (4 + ({2} : Multiset ℕ).card))) :=
    hset ▸ Finset.orderEmbOfFin_mem _ _ 0
  have hm1 : e 1 ∈ ({2, 3, 4} : Finset (Fin (4 + ({2} : Multiset ℕ).card))) :=
    hset ▸ Finset.orderEmbOfFin_mem _ _ 1
  have hm2 : e 2 ∈ ({2, 3, 4} : Finset (Fin (4 + ({2} : Multiset ℕ).card))) :=
    hset ▸ Finset.orderEmbOfFin_mem _ _ 2
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
  have h12 : (e 1).1 < (e 2).1 := e.strictMono (by decide)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  have he0 : e 0 = 2 := by
    rcases hm0 with h | h | h <;> rcases hm1 with h' | h' | h' <;>
      rcases hm2 with h'' | h'' | h'' <;> simp_all
  have he1 : e 1 = 3 := by
    rcases hm1 with h' | h' | h' <;> rcases hm2 with h'' | h'' | h'' <;> simp_all
  have he2 : e 2 = 4 := by
    rcases hm2 with h'' | h'' | h'' <;> simp_all
  have hidx : swapUpIdx pf14232 2 card_threeOccSet_pf14232 = 2 := by
    rw [swapUpIdx_def]
    change (if pf14232 (e 2) = 3 then e 1 else if pf14232 (e 1) = 3 then e 0 else e 2) = 2
    rw [he0, he1, he2, pf14232_def]
    decide
  rw [swapUp_def, hidx, pf14232_def, pf14332_def]
  ext i; fin_cases i <;> decide

/-- The image `14332` of `14232` under `swapUp` at `v = 2` is not flattened (its three runs have
leading entries `1, 3, 2`). -/
theorem not_isFlattened_swapUp_pf14232 :
    ¬ IsFlattened (swapUp pf14232 2 card_threeOccSet_pf14232) := by
  rw [swapUp_pf14232_eq, pf14332_def]
  decide

private lemma two_swap_bounds {n a : ℕ} (hn : 1 ≤ n) (ha : 1 ≤ a) {m : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + {a}) :
    1 ∈ wordMultiset w ∧ ∀ x ∈ wordMultiset w, 1 ≤ x := by
  refine ⟨hms ▸ Multiset.mem_add.mpr
      (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))), fun x hx ↦ ?_⟩
  rw [hms] at hx
  rcases Multiset.mem_add.mp hx with hI | hs
  · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hI)).1
  · rw [Multiset.mem_singleton.mp hs]; exact ha

private lemma two_swap_counts_up {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) {m : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + {ℓ - 1}) :
    (wordMultiset w).count (ℓ - 1) = 2 ∧ (wordMultiset w).count (ℓ - 1 + 1) = 1 := by
  have hsucc : ℓ - 1 + 1 = ℓ := by omega
  refine ⟨?_, ?_⟩
  · rw [hms, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      Multiset.count_singleton_self]
  · rw [hsucc, hms, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, hℓn⟩)),
      Multiset.count_singleton, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma two_swap_counts_down {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) {m : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + {ℓ}) :
    (wordMultiset w).count (ℓ - 1) = 1 ∧ (wordMultiset w).count (ℓ - 1 + 1) = 2 := by
  have hsucc : ℓ - 1 + 1 = ℓ := by omega
  refine ⟨?_, ?_⟩
  · rw [hms, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      Multiset.count_singleton, ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [hsucc, hms, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, hℓn⟩)),
      Multiset.count_singleton_self]

private lemma two_swapUp_step {n ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) (hm : 0 < m)
    {w : Fin m → ℕ} (hms : wordMultiset w = (Finset.Icc 1 n).val + {ℓ - 1})
    (hflat : IsFlattened w) (hrun : runCount w = 2)
    (h3 : (threeOccSet w (ℓ - 1)).card = 3) :
    wordMultiset (swapUp w (ℓ - 1) h3) = (Finset.Icc 1 n).val + {ℓ} ∧
      IsFlattened (swapUp w (ℓ - 1) h3) ∧
      runCount (swapUp w (ℓ - 1) h3) = 2 := by
  obtain ⟨hv, hv1⟩ := two_swap_counts_up hℓ hℓn hms
  obtain ⟨h1, hge⟩ := two_swap_bounds (by omega) (by omega) hms
  have hw0 : w ⟨0, hm⟩ = 1 := apply_zero_eq_one_of_wordMultiset hm h1 hge hflat
  have hval := apply_swapUpIdx hv hv1 h3
  have hne0 : ⟨0, hm⟩ ≠ swapUpIdx w (ℓ - 1) h3 := fun heq ↦ by
    rw [← heq, hw0] at hval; omega
  have hms' : wordMultiset (swapUp w (ℓ - 1) h3) = (Finset.Icc 1 n).val + {ℓ} := by
    simpa [show ℓ - 1 + 1 = ℓ by omega] using wordMultiset_swapUp hms hv hv1 h3
  have hrun' : runCount (swapUp w (ℓ - 1) h3) = 2 := (runCount_swapUp hv hv1 h3).trans hrun
  have h0' : swapUp w (ℓ - 1) h3 ⟨0, hm⟩ = 1 := by
    rw [swapUp_def, Function.update_of_ne hne0, hw0]
  have hge' : ∀ t : Fin m, 1 ≤ swapUp w (ℓ - 1) h3 t := fun t ↦
    (two_swap_bounds (by omega) (by omega) hms').2 _ (mem_wordMultiset.mpr ⟨t, rfl⟩)
  exact ⟨hms', isFlattened_of_runCount_le_two_zero_eq_one hm h0' hge' hrun'.le, hrun'⟩

private lemma two_swapDown_step {n ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) (hm : 0 < m)
    {w : Fin m → ℕ} (hms : wordMultiset w = (Finset.Icc 1 n).val + {ℓ})
    (hflat : IsFlattened w) (hrun : runCount w = 2)
    (h3 : (threeOccSet w (ℓ - 1)).card = 3) :
    wordMultiset (swapDown w (ℓ - 1) h3) = (Finset.Icc 1 n).val + {ℓ - 1} ∧
      IsFlattened (swapDown w (ℓ - 1) h3) ∧
      runCount (swapDown w (ℓ - 1) h3) = 2 := by
  obtain ⟨hv, hv1⟩ := two_swap_counts_down hℓ hℓn hms
  obtain ⟨h1, hge⟩ := two_swap_bounds (by omega) (by omega) hms
  have hw0 : w ⟨0, hm⟩ = 1 := apply_zero_eq_one_of_wordMultiset hm h1 hge hflat
  have hval := apply_swapDownIdx hv hv1 h3
  have hne0 : ⟨0, hm⟩ ≠ swapDownIdx w (ℓ - 1) h3 := fun heq ↦ by
    rw [← heq, hw0] at hval; omega
  have hms_eq : wordMultiset w = (Finset.Icc 1 n).val + {ℓ - 1 + 1} := by
    simpa [show ℓ - 1 + 1 = ℓ by omega] using hms
  have hms' : wordMultiset (swapDown w (ℓ - 1) h3) = (Finset.Icc 1 n).val + {ℓ - 1} :=
    wordMultiset_swapDown hms_eq hv hv1 h3
  have hrun' : runCount (swapDown w (ℓ - 1) h3) = 2 := (runCount_swapDown hv hv1 h3).trans hrun
  have h0' : swapDown w (ℓ - 1) h3 ⟨0, hm⟩ = 1 := by
    rw [swapDown_def, Function.update_of_ne hne0, hw0]
  have hge' : ∀ t : Fin m, 1 ≤ swapDown w (ℓ - 1) h3 t := fun t ↦
    (two_swap_bounds (by omega) (by omega) hms').2 _ (mem_wordMultiset.mpr ⟨t, rfl⟩)
  exact ⟨hms', isFlattened_of_runCount_le_two_zero_eq_one hm h0' hge' hrun'.le, hrun'⟩

/-- Explicit bijection between `flatInsertionPFOfRuns n {ℓ - 1} 2` and
`flatInsertionPFOfRuns n {ℓ} 2` when `3 ≤ ℓ` and `ℓ ≤ n`. -/
def flatInsertionPFOfRunsTwoSwapEquiv {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) :
    {w // w ∈ flatInsertionPFOfRuns n ({ℓ - 1} : Multiset ℕ) 2} ≃
      {w // w ∈ flatInsertionPFOfRuns n ({ℓ} : Multiset ℕ) 2} := by
  have hm : 0 < n + 1 := Nat.succ_pos n
  have hm_l1 : n + ({ℓ - 1} : Multiset ℕ).card = n + 1 := rfl
  have hm_l : n + ({ℓ} : Multiset ℕ).card = n + 1 := rfl
  refine (flatInsertionPFOfRunsWordEquiv hm_l1).trans
    (Equiv.trans ?_ (flatInsertionPFOfRunsWordEquiv hm_l).symm)
  refine
    { toFun := fun x ↦ by
        obtain ⟨hv, hv1⟩ := two_swap_counts_up hℓ hℓn x.2.1
        have h3 : (threeOccSet x.1 (ℓ - 1)).card = 3 := by rw [card_threeOccSet, hv, hv1]
        obtain ⟨hms', hflat', hrun'⟩ :=
          two_swapUp_step hℓ hℓn hm x.2.1 x.2.2.1 x.2.2.2 h3
        exact ⟨swapUp x.1 (ℓ - 1) h3, hms', hflat', hrun'⟩
      invFun := fun y ↦ by
        obtain ⟨hv, hv1⟩ := two_swap_counts_down hℓ hℓn y.2.1
        have h3 : (threeOccSet y.1 (ℓ - 1)).card = 3 := by rw [card_threeOccSet, hv, hv1]
        obtain ⟨hms', hflat', hrun'⟩ :=
          two_swapDown_step hℓ hℓn hm y.2.1 y.2.2.1 y.2.2.2 h3
        exact ⟨swapDown y.1 (ℓ - 1) h3, hms', hflat', hrun'⟩
      left_inv := fun x ↦ by
        obtain ⟨hv, hv1⟩ := two_swap_counts_up hℓ hℓn x.2.1
        exact Subtype.ext (swapDown_swapUp hv hv1 _ _)
      right_inv := fun y ↦ by
        obtain ⟨hv, hv1⟩ := two_swap_counts_down hℓ hℓn y.2.1
        exact Subtype.ext (swapUp_swapDown hv hv1 _ _) }

/-- Counting corollary of `flatInsertionPFOfRunsTwoSwapEquiv`: when `3 ≤ ℓ` and `ℓ ≤ n`,
`flatInsCountRuns {ℓ - 1} n 2 = flatInsCountRuns {ℓ} n 2`. -/
theorem flatInsCountRuns_singleton_two_swap {n ℓ : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n) :
    flatInsCountRuns ({ℓ - 1} : Multiset ℕ) n 2 = flatInsCountRuns ({ℓ} : Multiset ℕ) n 2 := by
  simp only [flatInsCountRuns_def]
  simpa using Fintype.card_congr (flatInsertionPFOfRunsTwoSwapEquiv hℓ hℓn)

/-! ### Hook partitions and OEIS A077802 -/

/-- A partition `p : Nat.Partition m` is a *hook partition* if at most one part of `p` has size at
least `2` (equivalently, for `1 ≤ m`, `p` consists of one part of size `m - i` and `i` parts of
size `1` for some `0 ≤ i < m`). -/
def IsHookPartition {m : ℕ} (p : Nat.Partition m) : Prop :=
  (p.parts.filter (2 ≤ ·)).card ≤ 1

/-- Decidability instance for `IsHookPartition`. -/
instance instDecidablePredIsHookPartition {m : ℕ} : DecidablePred (@IsHookPartition m) :=
  fun p ↦ inferInstanceAs (Decidable ((p.parts.filter (2 ≤ ·)).card ≤ 1))

/-- Definitional unfolding of `IsHookPartition`. -/
theorem isHookPartition_def {m : ℕ} (p : Nat.Partition m) :
    IsHookPartition p = ((p.parts.filter (2 ≤ ·)).card ≤ 1) := by rfl

/-- Characterization of `IsHookPartition`. -/
@[simp, grind =]
theorem isHookPartition_iff {m : ℕ} {p : Nat.Partition m} :
    IsHookPartition p ↔ (p.parts.filter (2 ≤ ·)).card ≤ 1 := by
  rw [isHookPartition_def]

/-- The finset of hook partitions of `m`. -/
def hookPartitions (m : ℕ) : Finset (Nat.Partition m) :=
  Finset.univ.filter IsHookPartition

/-- Definitional unfolding of `hookPartitions`. -/
theorem hookPartitions_def (m : ℕ) :
    hookPartitions m = Finset.univ.filter IsHookPartition := by rfl

/-- Membership in `hookPartitions m` is equivalent to `IsHookPartition`. -/
@[simp, grind =]
theorem mem_hookPartitions {m : ℕ} {p : Nat.Partition m} :
    p ∈ hookPartitions m ↔ IsHookPartition p := by
  simp [hookPartitions_def]

/-- For `1 ≤ m` and `i : Fin m`, the hook partition of `m` having one row of length `m - i` and `i`
rows of length `1`. -/
def hookPartitionOfFin {m : ℕ} (_hm : 1 ≤ m) (i : Fin m) : Nat.Partition m where
  parts := (m - i.1) ::ₘ Multiset.replicate i.1 1
  parts_pos {x} hx := by
    rcases Multiset.mem_cons.mp hx with rfl | hrep
    · have := i.isLt; omega
    · rw [(Multiset.mem_replicate.mp hrep).2]; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have := i.isLt; omega

/-- The multiset of parts of `hookPartitionOfFin hm i` is `(m - i) ::ₘ replicate i 1`. -/
@[simp, grind =]
theorem parts_hookPartitionOfFin {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    (hookPartitionOfFin hm i).parts = (m - i.1) ::ₘ Multiset.replicate i.1 1 := by rfl

private lemma filter_ge_two_replicate_one (k : ℕ) :
    (Multiset.replicate k 1).filter (2 ≤ ·) = 0 :=
  Multiset.filter_eq_nil.mpr fun x hx ↦ by
    rw [(Multiset.mem_replicate.mp hx).2]; omega

/-- Every `hookPartitionOfFin hm i` belongs to `hookPartitions m`. -/
theorem hookPartitionOfFin_mem_hookPartitions {m : ℕ} (hm : 1 ≤ m) (i : Fin m) :
    hookPartitionOfFin hm i ∈ hookPartitions m := by
  rw [mem_hookPartitions, isHookPartition_iff, parts_hookPartitionOfFin, Multiset.filter_cons,
    filter_ge_two_replicate_one]
  split_ifs <;> simp

private lemma card_le_sum_of_one_le :
    ∀ {s : Multiset ℕ}, (∀ x ∈ s, 1 ≤ x) → s.card ≤ s.sum := by
  intro s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    intro h
    rw [Multiset.card_cons, Multiset.sum_cons]
    have ha : 1 ≤ a := h a (Multiset.mem_cons_self a t)
    have ht : t.card ≤ t.sum := ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)
    omega

private lemma eq_replicate_one_of_filter_ge_two_eq_zero {s : Multiset ℕ}
    (hpos : ∀ x ∈ s, 0 < x) (hf : s.filter (2 ≤ ·) = 0) :
    s = Multiset.replicate s.card 1 := by
  refine Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ ?_⟩
  have hx1 : 0 < x := hpos x hx
  have hx2 : ¬ 2 ≤ x := fun h2 ↦ by
    have hmem : x ∈ s.filter (2 ≤ ·) := Multiset.mem_filter.mpr ⟨hx, h2⟩
    simp [hf] at hmem
  omega

private lemma parts_eq_of_isHookPartition {m : ℕ} (hm : 1 ≤ m) {p : Nat.Partition m}
    (hp : IsHookPartition p) :
    1 ≤ p.parts.card ∧ p.parts.card ≤ m ∧
      p.parts = (m - (p.parts.card - 1)) ::ₘ Multiset.replicate (p.parts.card - 1) 1 := by
  have hle : p.parts.card ≤ m :=
    (card_le_sum_of_one_le fun x hx ↦ p.parts_pos hx).trans_eq p.parts_sum
  have hpos : 1 ≤ p.parts.card := by
    by_contra h0
    have hemp : p.parts = 0 := Multiset.card_eq_zero.mp (by omega)
    have hsum := p.parts_sum
    rw [hemp, Multiset.sum_zero] at hsum
    omega
  refine ⟨hpos, hle, ?_⟩
  rw [isHookPartition_iff] at hp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hp with hc0 | hc1
  · have hrep := eq_replicate_one_of_filter_ge_two_eq_zero (fun x hx ↦ p.parts_pos hx)
      (Multiset.card_eq_zero.mp hc0)
    have hsum := p.parts_sum
    rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    have hsub : m - (p.parts.card - 1) = 1 := by omega
    have hsucc : p.parts.card = (p.parts.card - 1) + 1 := by omega
    conv_lhs => rw [hrep, hsucc, Multiset.replicate_succ]
    rw [hsub]
  · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hc1
    have ha_mem_f : a ∈ p.parts.filter (2 ≤ ·) := ha ▸ Multiset.mem_singleton_self a
    obtain ⟨ha_mem, ha2⟩ := Multiset.mem_filter.mp ha_mem_f
    let t := p.parts.erase a
    have hcons : p.parts = a ::ₘ t := (Multiset.cons_erase ha_mem).symm
    have htf : t.filter (2 ≤ ·) = 0 := by
      rw [hcons, Multiset.filter_cons_of_pos _ ha2, ← Multiset.cons_zero] at ha
      exact (Multiset.cons_inj_right a).mp ha
    have htrep : t = Multiset.replicate t.card 1 :=
      eq_replicate_one_of_filter_ge_two_eq_zero
        (fun x hx ↦ p.parts_pos (Multiset.mem_of_mem_erase hx)) htf
    have htcard : t.card = p.parts.card - 1 := by
      rw [hcons, Multiset.card_cons]; omega
    have hsum := p.parts_sum
    rw [hcons, htrep, Multiset.sum_cons, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
    have ha_eq : a = m - (p.parts.card - 1) := by omega
    conv_lhs => rw [hcons, ha_eq, htrep, htcard]

/-- Bijection between `Fin m` and `{p // p ∈ hookPartitions m}` for `1 ≤ m`, sending `i` to the
hook partition with one row of length `m - i` and `i` rows of length `1`. -/
def hookPartitionsEquivFin {m : ℕ} (hm : 1 ≤ m) :
    Fin m ≃ {p // p ∈ hookPartitions m} where
  toFun i := ⟨hookPartitionOfFin hm i, hookPartitionOfFin_mem_hookPartitions hm i⟩
  invFun p :=
    have h := parts_eq_of_isHookPartition hm (mem_hookPartitions.mp p.2)
    ⟨p.1.parts.card - 1, by omega⟩
  left_inv i := by
    ext
    simp [parts_hookPartitionOfFin]
  right_inv p := by
    obtain ⟨h1, h2, hparts⟩ := parts_eq_of_isHookPartition hm (mem_hookPartitions.mp p.2)
    ext1
    ext1
    simpa [parts_hookPartitionOfFin] using hparts.symm

/-- For `1 ≤ m`, the sum over all hook partitions of `m` of the product of their parts increased by
`1` equals `∑ i ∈ Finset.range m, 2 ^ i * (m + 1 - i)` (OEIS A077802). -/
theorem sum_prod_succ_hookPartitions {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ hookPartitions m, (p.parts.map (· + 1)).prod =
      ∑ i ∈ Finset.range m, 2 ^ i * (m + 1 - i) := by
  rw [← Finset.sum_attach (hookPartitions m), Finset.attach_eq_univ,
    ← Equiv.sum_comp (hookPartitionsEquivFin hm), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (((hookPartitionOfFin hm i).parts).map (· + 1)).prod = 2 ^ i.1 * (m + 1 - i.1)
  rw [parts_hookPartitionOfFin, Multiset.map_cons, Multiset.map_replicate, Multiset.prod_cons,
    Multiset.prod_replicate]
  have := i.isLt
  have hsub : m - i.1 + 1 = m + 1 - i.1 := by omega
  rw [hsub, mul_comm]

/-! ### Inductive enumeration of $\mathrm{flat}_2(\mathcal{PF}_n(\{2\}))$ -/

/-- At `n = 3`, there are `3` flattened `{2}`-insertion parking functions in total (`1223`, `1232`,
and `1322`). -/
theorem flatInsCount_three_singleton_two : flatInsCount ({2} : Multiset ℕ) 3 = 3 := by
  rw [flatInsCount_eq_card_fin (m := 4) (b := 3) rfl (by decide)]
  decide

/-- The unique weakly increasing `{2}`-insertion parking function `1 2 2 3 … n` on `Fin (n + 1)`. -/
def monoSingletonTwoWord (n : ℕ) : Fin (n + 1) → ℕ :=
  fun i ↦ if i.1 ≤ 1 then i.1 + 1 else i.1

/-- Definitional unfolding of `monoSingletonTwoWord`. -/
theorem monoSingletonTwoWord_def (n : ℕ) :
    monoSingletonTwoWord n = fun i : Fin (n + 1) ↦ if i.1 ≤ 1 then i.1 + 1 else i.1 := by rfl

/-- Pointwise evaluation of `monoSingletonTwoWord`. -/
@[simp, grind =]
theorem monoSingletonTwoWord_apply (n : ℕ) (i : Fin (n + 1)) :
    monoSingletonTwoWord n i = if i.1 ≤ 1 then i.1 + 1 else i.1 := by rfl

private lemma monotone_monoSingletonTwoWord (n : ℕ) : Monotone (monoSingletonTwoWord n) := by
  intro a b hab
  have hle := Fin.le_def.mp hab
  simp only [monoSingletonTwoWord_apply]
  split_ifs <;> omega

private lemma wordMultiset_monoSingletonTwoWord {n : ℕ} (hn : 2 ≤ n) :
    wordMultiset (monoSingletonTwoWord n) = (Finset.Icc 1 n).val + {2} := by
  let p₁ : Fin (n + 1) := ⟨1, by omega⟩
  let idWord : Fin n → ℕ := fun j ↦ j.1 + 1
  have heq : monoSingletonTwoWord n = insertAt p₁ 2 idWord := by
    funext i
    rcases lt_trichotomy i.1 1 with hlt | h1 | hgt
    · rw [insertAt_apply_of_lt (Fin.mk_lt_mk.mpr hlt)]
      simp only [monoSingletonTwoWord_apply]
      dsimp only [idWord]
      split_ifs <;> omega
    · have hi : i = p₁ := Fin.ext h1
      subst hi
      simp [p₁]
    · rw [insertAt_apply_of_gt (Fin.mk_lt_mk.mpr hgt)]
      simp only [monoSingletonTwoWord_apply]
      dsimp only [idWord]
      split_ifs <;> omega
  have hid_ms : wordMultiset idWord = (Finset.Icc 1 n).val := by
    have hinj : Function.Injective (fun j : Fin n ↦ j.1 + 1) :=
      fun _ _ h ↦ Fin.ext (Nat.succ.inj h)
    have hIcc : (Finset.univ : Finset (Fin n)).map ⟨fun j : Fin n ↦ j.1 + 1, hinj⟩ =
        Finset.Icc 1 n := by
      ext x
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_Icc]
      exact ⟨fun ⟨j, hj⟩ ↦ by change j.1 + 1 = x at hj; have := j.isLt; omega,
        fun ⟨h1, hxn⟩ ↦ ⟨⟨x - 1, by omega⟩, by change (x - 1) + 1 = x; omega⟩⟩
    exact (Finset.map_val ⟨fun j : Fin n ↦ j.1 + 1, hinj⟩ Finset.univ).symm.trans
      (congrArg Finset.val hIcc)
  rw [heq, insertAt_def, wordMultiset_insertNth, hid_ms, ← Multiset.singleton_add, add_comm]

/-- For `2 ≤ n`, `monoSingletonTwoWord n` is the unique element of
`flatInsertionPFOfRuns n {2} 1`. -/
theorem flatInsertionPFOfRuns_singleton_two_one_eq {n : ℕ} (hn : 2 ≤ n) :
    flatInsertionPFOfRuns n ({2} : Multiset ℕ) 1 =
      {monoSingletonTwoWord n ∘ Fin.cast (show n + ({2} : Multiset ℕ).card = n + 1 from rfl)} := by
  have hlen : n + ({2} : Multiset ℕ).card = n + 1 := rfl
  have hpos : 0 < n + ({2} : Multiset ℕ).card := Nat.succ_pos n
  have hcomp : monoSingletonTwoWord n ∘ Fin.cast hlen =
      (show Fin (n + ({2} : Multiset ℕ).card) → ℕ from monoSingletonTwoWord n) := rfl
  ext w
  rw [mem_flatInsertionPFOfRuns, mem_insertionParkingFunctions_iff_wordMultiset,
    isFlattened_and_runCount_eq_one_iff hpos, Finset.mem_singleton, hcomp]
  refine ⟨fun ⟨hms, hmono⟩ ↦ ?_, by
    rintro rfl
    exact ⟨wordMultiset_monoSingletonTwoWord hn, monotone_monoSingletonTwoWord n⟩⟩
  exact eq_of_monotone_of_wordMultiset (m := n + 1) hmono (monotone_monoSingletonTwoWord n)
    (hms.trans (wordMultiset_monoSingletonTwoWord hn).symm)

/-- For `2 ≤ n`, there is a single `{2}`-insertion flattened parking function of `n` with `1`
run. -/
theorem flatInsCountRuns_singleton_two_one {n : ℕ} (hn : 2 ≤ n) :
    flatInsCountRuns ({2} : Multiset ℕ) n 1 = 1 := by
  rw [flatInsCountRuns_def, flatInsertionPFOfRuns_singleton_two_one_eq hn, Finset.card_singleton]

private lemma runStartFinset_insertAt_succ_of_not_endRun {m : ℕ} {q : Fin (m + 1)} {x : ℕ}
    {u : Fin (m + 1) → ℕ} (hx : ∀ j, u j < x) (hq : q.1 + 1 < m + 1) :
    runStartFinset (insertAt q.succ x u) =
      insert (q.succ.succAbove ⟨q.1 + 1, hq⟩)
        ((runStartFinset u).map (Fin.succAboveOrderEmb q.succ).toEmbedding) := by
  let j₀ : Fin (m + 1) := ⟨q.1 + 1, hq⟩
  ext i
  simp only [mem_runStartFinset, Finset.mem_insert, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Fin.succAboveOrderEmb_apply]
  rcases Fin.eq_self_or_eq_succAbove q.succ i with rfl | ⟨j, rfl⟩
  · refine ⟨fun h ↦ False.elim (isRunStart_insertAt_of_gt (Nat.succ_pos q.1) hx h), ?_⟩
    rintro (heq | ⟨a, _, ha⟩)
    · exact False.elim (Fin.ne_succAbove q.succ j₀ heq)
    · exact False.elim (Fin.succAbove_ne q.succ a ha)
  · by_cases hjj : j = j₀
    · subst hjj
      dsimp only [j₀]
      simp only [true_or, iff_true]
      have hsa : q.succ.succAbove j₀ = j₀.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (le_refl (q.1 + 1)))
      have hcs : j₀.castSucc = q.succ := Fin.ext rfl
      rw [hsa, isRunStart_succ_iff, ← hsa, insertAt_apply_succAbove, hcs, insertAt_apply_same]
      exact hx j₀
    · have hne_sa : q.succ.succAbove j ≠ q.succ.succAbove j₀ :=
        Fin.succAbove_right_injective.ne hjj
      dsimp only [j₀] at hne_sa ⊢
      simp only [hne_sa, false_or]
      refine ⟨fun hj ↦ ⟨j, ?_, rfl⟩, fun ⟨a, ha, hea⟩ ↦ ?_⟩
      · by_cases hj0 : j.1 = 0
        · exact isRunStart_iff.mpr (Or.inl hj0)
        · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
          by_cases hle_q : j.1 ≤ q.1
          · have hsa : q.succ.succAbove j = j.castSucc :=
              Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))
            rw [hsa, isRunStart_iff] at hj
            simp only [Fin.val_castSucc, hj0, false_or] at hj
            obtain ⟨_, hlt⟩ := hj
            have h1 : insertAt q.succ x u j.castSucc = u j := by
              rw [← hsa, insertAt_apply_succAbove]
            have h2 : insertAt q.succ x u
                ⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.castSucc.isLt⟩ =
                u ⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.isLt⟩ :=
              insertAt_apply_of_lt (Fin.mk_lt_mk.mpr (by have := q.val_succ; omega)) x u
            rw [h1, h2] at hlt
            exact isRunStart_iff.mpr (Or.inr ⟨hjpos, hlt⟩)
          · have hgt2 : q.1 + 1 < j.1 := by
              have hne_val : j.1 ≠ q.1 + 1 := fun h ↦ hjj (Fin.ext h)
              omega
            have hsa : q.succ.succAbove j = j.succ :=
              Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
            rw [hsa, isRunStart_succ_iff] at hj
            have h1 : insertAt q.succ x u j.succ = u j := by
              rw [← hsa, insertAt_apply_succAbove]
            have h2 : insertAt q.succ x u j.castSucc =
                u ⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.isLt⟩ :=
              insertAt_apply_of_gt
                (Fin.mk_lt_mk.mpr (by have := q.val_succ; have := j.val_castSucc; omega)) x u
            rw [h1, h2] at hj
            exact isRunStart_iff.mpr (Or.inr ⟨hjpos, hj⟩)
      · have haj : a = j := Fin.succAbove_right_injective hea
        subst haj
        by_cases hj0 : a.1 = 0
        · have hz : (q.succ.succAbove a).1 = 0 := by
            rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp [hj0]))]
            exact hj0
          exact isRunStart_iff.mpr (Or.inl hz)
        · have hjpos : 0 < a.1 := Nat.pos_of_ne_zero hj0
          rcases isRunStart_iff.mp ha with h0 | ⟨_, hlt⟩
          · omega
          · by_cases hle_q : a.1 ≤ q.1
            · have hsa : q.succ.succAbove a = a.castSucc :=
                Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))
              have h1 : insertAt q.succ x u a.castSucc = u a := by
                rw [← hsa, insertAt_apply_succAbove]
              have h2 : insertAt q.succ x u
                  ⟨a.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans a.castSucc.isLt⟩ =
                  u ⟨a.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans a.isLt⟩ :=
                insertAt_apply_of_lt (Fin.mk_lt_mk.mpr (by have := q.val_succ; omega)) x u
              rw [hsa, isRunStart_iff]
              refine Or.inr ⟨by simp [hjpos], ?_⟩
              simp only [Fin.val_castSucc]
              rwa [h1, h2]
            · have hgt2 : q.1 + 1 < a.1 := by
                have hne_val : a.1 ≠ q.1 + 1 := fun h ↦ hjj (Fin.ext h)
                omega
              have hsa : q.succ.succAbove a = a.succ :=
                Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
              have h1 : insertAt q.succ x u a.succ = u a := by
                rw [← hsa, insertAt_apply_succAbove]
              have h2 : insertAt q.succ x u a.castSucc =
                  u ⟨a.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans a.isLt⟩ :=
                insertAt_apply_of_gt
                  (Fin.mk_lt_mk.mpr (by have := q.val_succ; have := a.val_castSucc; omega)) x u
              rw [hsa, isRunStart_succ_iff, h1, h2]
              exact hlt

private lemma runCount_insertAt_succ_of_not_endRun {m : ℕ} {q : Fin (m + 1)} {x : ℕ}
    {u : Fin (m + 1) → ℕ} (hx : ∀ j, u j < x) (hq : q.1 + 1 < m + 1)
    (hle : u q ≤ u ⟨q.1 + 1, hq⟩) :
    runCount (insertAt q.succ x u) = runCount u + 1 := by
  let j₀ : Fin (m + 1) := ⟨q.1 + 1, hq⟩
  have hnrs : ¬ IsRunStart u j₀ := by
    rw [isRunStart_iff]
    rintro (h0 | ⟨hpos, hlt⟩)
    · simp [j₀] at h0
    · have hprev : (⟨j₀.1 - 1, (Nat.sub_lt hpos Nat.one_pos).trans j₀.isLt⟩ : Fin (m + 1)) = q :=
        Fin.ext (by simp [j₀])
      rw [hprev] at hlt
      exact not_lt_of_ge hle hlt
  have hnotMem :
      q.succ.succAbove j₀ ∉
        (runStartFinset u).map (Fin.succAboveOrderEmb q.succ).toEmbedding := by
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.succAboveOrderEmb_apply,
      mem_runStartFinset]
    rintro ⟨a, ha, heq⟩
    exact hnrs (Fin.succAbove_right_injective heq ▸ ha)
  rw [runCount_def, runStartFinset_insertAt_succ_of_not_endRun hx hq,
    Finset.card_insert_of_notMem hnotMem, Finset.card_map, ← runCount_def]

private def descentFinset {n : ℕ} (u : Fin (n + 1) → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun r : Fin n ↦ u r.succ < u r.castSucc

private lemma card_descentFinset_of_runCount_eq_two {n : ℕ} {u : Fin (n + 1) → ℕ}
    (hrun : runCount u = 2) : (descentFinset u).card = 1 := by
  have h := runCount_succ_eq_add_one u
  rw [hrun] at h
  dsimp only [descentFinset]
  omega

private def firstRunEndIdx {n : ℕ} (u : Fin (n + 1) → ℕ) (hrun : runCount u = 2) : Fin n :=
  (descentFinset u).min'
    (Finset.card_pos.mp (by rw [card_descentFinset_of_runCount_eq_two hrun]; exact Nat.one_pos))

private lemma firstRunEndIdx_spec {n : ℕ} {u : Fin (n + 1) → ℕ} (hrun : runCount u = 2) :
    u (firstRunEndIdx u hrun).succ < u (firstRunEndIdx u hrun).castSucc ∧
      ∀ r : Fin n, u r.succ < u r.castSucc → r = firstRunEndIdx u hrun := by
  have hcard := card_descentFinset_of_runCount_eq_two hrun
  have hmem : firstRunEndIdx u hrun ∈ descentFinset u :=
    Finset.min'_mem _ _
  refine ⟨(Finset.mem_filter.mp hmem).2, fun r hr ↦ ?_⟩
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have hr_mem : r ∈ descentFinset u := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
  rw [ha] at hmem hr_mem
  rw [Finset.mem_singleton.mp hr_mem, Finset.mem_singleton.mp hmem]

private lemma word_entry_bounds_singleton_two {n m : ℕ} (hn : 2 ≤ n) {u : Fin m → ℕ}
    (hms : wordMultiset u = (Finset.Icc 1 n).val + {2}) (j : Fin m) :
    1 ≤ u j ∧ u j < n + 1 := by
  have hmem : u j ∈ (Finset.Icc 1 n).val + {2} := hms ▸ mem_wordMultiset.mpr ⟨j, rfl⟩
  rcases Multiset.mem_add.mp hmem with hI | hs
  · obtain ⟨h1, hle⟩ := Finset.mem_Icc.mp (Finset.mem_val.mp hI)
    exact ⟨h1, Nat.lt_succ_of_le hle⟩
  · rw [Multiset.mem_singleton.mp hs]; omega

private lemma icc_succ_add_two (n : ℕ) :
    (n + 1) ::ₘ ((Finset.Icc 1 n).val + ({2} : Multiset ℕ)) =
      (Finset.Icc 1 (n + 1)).val + {2} := by
  have hset : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : n + 1 ∉ Finset.Icc 1 n := by simp
  rw [hset, Finset.insert_val_of_notMem hnot, Multiset.cons_add]

private lemma unique_pos_eq_succ {n : ℕ} (hn : 2 ≤ n) {w : Fin (n + 2) → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 (n + 1)).val + {2})
    {p₁ p₂ : Fin (n + 2)} (hp₁ : w p₁ = n + 1) (hp₂ : w p₂ = n + 1) :
    p₁ = p₂ := by
  by_contra hne
  have hcnt1 : (wordMultiset w).count (n + 1) = 1 := by
    rw [hms, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 (n + 1)).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)),
      Multiset.count_singleton, ite_eq_right_iff.mpr fun h ↦ by omega]
  have hcnt2 : 2 ≤ (wordMultiset w).count (n + 1) := by
    rw [count_wordMultiset]
    exact Finset.one_lt_card.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₁⟩,
      p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩, hne⟩
  omega

private def stepInsertMap {n : ℕ} (hn : 2 ≤ n) :
    Fin n ⊕ ({w : Fin (n + 1) → ℕ //
        wordMultiset w = (Finset.Icc 1 n).val + {2} ∧ IsFlattened w ∧ runCount w = 2} × Bool) →
      {w : Fin (n + 2) → ℕ //
        wordMultiset w = (Finset.Icc 1 (n + 1)).val + {2} ∧ IsFlattened w ∧ runCount w = 2}
  | Sum.inl r =>
    let u : Fin (n + 1) → ℕ := monoSingletonTwoWord n
    let w := insertAt r.castSucc.succ (n + 1) u
    have hms_u : wordMultiset u = (Finset.Icc 1 n).val + {2} :=
      wordMultiset_monoSingletonTwoWord hn
    have hlt : ∀ j, u j < n + 1 := fun j ↦ (word_entry_bounds_singleton_two hn hms_u j).2
    have hms_w : wordMultiset w = (Finset.Icc 1 (n + 1)).val + {2} := by
      change wordMultiset (insertAt r.castSucc.succ (n + 1) u) = _
      rw [insertAt_def, wordMultiset_insertNth, hms_u, icc_succ_add_two]
    have hq : r.castSucc.1 + 1 < n + 1 := Nat.succ_lt_succ r.isLt
    have hle : u r.castSucc ≤ u ⟨r.castSucc.1 + 1, hq⟩ :=
      monotone_monoSingletonTwoWord n (Fin.le_def.mpr (Nat.le_succ _))
    have hrun_u : runCount u = 1 :=
      (runCount_eq_one_iff_monotone (Nat.succ_pos n) u).mpr (monotone_monoSingletonTwoWord n)
    have hrun_w : runCount w = 2 := by
      rw [runCount_insertAt_succ_of_not_endRun hlt hq hle, hrun_u]
    have hw0 : w ⟨0, Nat.succ_pos (n + 1)⟩ = 1 := by
      have h0 : (⟨0, Nat.succ_pos (n + 1)⟩ : Fin (n + 2)) < r.castSucc.succ :=
        Fin.mk_lt_mk.mpr (Nat.succ_pos _)
      change insertAt r.castSucc.succ (n + 1) u ⟨0, Nat.succ_pos (n + 1)⟩ = 1
      rw [insertAt_apply_of_lt h0]
      simp [u]
    have hge_w : ∀ t, 1 ≤ w t := fun t ↦
      (word_entry_bounds_singleton_two (by omega) hms_w t).1
    ⟨w, hms_w, isFlattened_of_runCount_le_two_zero_eq_one (Nat.succ_pos (n + 1)) hw0 hge_w
      hrun_w.le, hrun_w⟩
  | Sum.inr (⟨u, hms_u, hflat_u, hrun_u⟩, b) =>
    let q : Fin (n + 1) := if b then Fin.last n else (firstRunEndIdx u hrun_u).castSucc
    let w := insertAt q.succ (n + 1) u
    have hlt : ∀ j, u j < n + 1 := fun j ↦ (word_entry_bounds_singleton_two hn hms_u j).2
    have hms_w : wordMultiset w = (Finset.Icc 1 (n + 1)).val + {2} := by
      change wordMultiset (insertAt q.succ (n + 1) u) = _
      rw [insertAt_def, wordMultiset_insertNth, hms_u, icc_succ_add_two]
    have hend : q.1 + 1 = n + 1 ∨ ∃ h : q.1 + 1 < n + 1, u ⟨q.1 + 1, h⟩ < u q := by
      by_cases hb : b
      · exact Or.inl (by simp [q, hb])
      · refine Or.inr ?_
        have hq_eq : q = (firstRunEndIdx u hrun_u).castSucc := by simp [q, hb]
        rw [hq_eq]
        exact ⟨Nat.succ_lt_succ (firstRunEndIdx u hrun_u).isLt, (firstRunEndIdx_spec hrun_u).1⟩
    have hrun_w : runCount w = 2 := (runCount_insertAt_succ_of_endRun hlt hend).trans hrun_u
    have hflat_w : IsFlattened w := (isFlattened_insertAt_succ_of_endRun hlt hend).mpr hflat_u
    ⟨w, hms_w, hflat_w, hrun_w⟩

private lemma stepInsertMap_bijective {n : ℕ} (hn : 2 ≤ n) :
    Function.Bijective (stepInsertMap hn) := by
  have q_of : ∀ x, ∃ (q : Fin (n + 1)) (u : Fin (n + 1) → ℕ),
      (stepInsertMap hn x).1 = insertAt q.succ (n + 1) u ∧
        (match x with
          | Sum.inl r => q = r.castSucc ∧ u = monoSingletonTwoWord n
          | Sum.inr (⟨u', _, _, hrun'⟩, b) =>
            q = (if b then Fin.last n else (firstRunEndIdx u' hrun').castSucc) ∧ u = u') := by
    rintro (r | ⟨⟨u, hms, hflat, hrun⟩, b⟩)
    · exact ⟨r.castSucc, monoSingletonTwoWord n, rfl, rfl, rfl⟩
    · exact ⟨if b then Fin.last n else (firstRunEndIdx u hrun).castSucc, u, rfl, rfl, rfl⟩
  refine ⟨fun x₁ x₂ heq ↦ ?_, fun ⟨w, hms_w, hflat_w, hrun_w⟩ ↦ ?_⟩
  · have hval : (stepInsertMap hn x₁).1 = (stepInsertMap hn x₂).1 := congrArg Subtype.val heq
    obtain ⟨q₁, u₁, hw₁, hx₁⟩ := q_of x₁
    obtain ⟨q₂, u₂, hw₂, hx₂⟩ := q_of x₂
    have hp₁ : (stepInsertMap hn x₁).1 q₁.succ = n + 1 := by rw [hw₁, insertAt_apply_same]
    have hp₂ : (stepInsertMap hn x₁).1 q₂.succ = n + 1 := by rw [hval, hw₂, insertAt_apply_same]
    have hq_eq : q₁ = q₂ :=
      Fin.succ_injective _ (unique_pos_eq_succ hn (stepInsertMap hn x₁).2.1 hp₁ hp₂)
    have hu_eq : u₁ = u₂ := by
      have hrem := congrArg (removeAt q₁.succ) hval
      rwa [hw₁, hw₂, hq_eq, removeAt_insertAt, removeAt_insertAt] at hrem
    rcases x₁ with r₁ | ⟨⟨u₁', hms₁, hflat₁, hrun₁⟩, b₁⟩ <;>
      rcases x₂ with r₂ | ⟨⟨u₂', hms₂, hflat₂, hrun₂⟩, b₂⟩
    · obtain ⟨rfl, _⟩ := hx₁; obtain ⟨rfl, _⟩ := hx₂
      exact congrArg Sum.inl (Fin.castSucc_injective n hq_eq)
    · obtain ⟨_, rfl⟩ := hx₁; obtain ⟨_, rfl⟩ := hx₂
      have hr1 : runCount (monoSingletonTwoWord n) = 1 :=
        (runCount_eq_one_iff_monotone (Nat.succ_pos n) _).mpr (monotone_monoSingletonTwoWord n)
      rw [hu_eq, hrun₂] at hr1; omega
    · obtain ⟨_, rfl⟩ := hx₁; obtain ⟨_, rfl⟩ := hx₂
      have hr1 : runCount (monoSingletonTwoWord n) = 1 :=
        (runCount_eq_one_iff_monotone (Nat.succ_pos n) _).mpr (monotone_monoSingletonTwoWord n)
      rw [← hu_eq, hrun₁] at hr1; omega
    · obtain ⟨hq₁', rfl⟩ := hx₁; obtain ⟨hq₂', rfl⟩ := hx₂
      subst hu_eq
      have hb_eq : b₁ = b₂ := by
        rw [hq₁', hq₂'] at hq_eq
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hq_eq
          have := (firstRunEndIdx u₁ hrun₁).isLt
          exact False.elim (by have := Fin.ext_iff.mp hq_eq; simp at this; omega)
        · simp only [Bool.false_eq_true, ↓reduceIte] at hq_eq
          have := (firstRunEndIdx u₁ hrun₁).isLt
          exact False.elim (by have := Fin.ext_iff.mp hq_eq; simp at this; omega)
        · rfl
      subst hb_eq
      rfl
  · have hmem_n1 : n + 1 ∈ wordMultiset w :=
      hms_w ▸ Multiset.mem_add.mpr
        (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)))
    obtain ⟨p, hp⟩ := mem_wordMultiset.mp hmem_n1
    obtain ⟨h1_w, hge_w⟩ := two_swap_bounds (by omega) (by omega) hms_w
    have hw0 : w 0 = 1 :=
      apply_zero_eq_one_of_wordMultiset (Nat.succ_pos (n + 1)) h1_w hge_w hflat_w
    have hp0 : p ≠ 0 := fun h ↦ by subst h; omega
    obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hp0
    let u := removeAt q.succ w
    have hins : insertAt q.succ (n + 1) u = w := by
      simpa [u, hp] using insertAt_removeAt q.succ w
    have hms_u : wordMultiset u = (Finset.Icc 1 n).val + {2} := by
      have hcons : (n + 1) ::ₘ wordMultiset u =
          (n + 1) ::ₘ ((Finset.Icc 1 n).val + {2}) := by
        rw [← wordMultiset_insertNth q.succ (n + 1) u, ← insertAt_def, hins, hms_w,
          icc_succ_add_two]
      exact (Multiset.cons_inj_right (n + 1)).mp hcons
    have hlt_u : ∀ j, u j < n + 1 := fun j ↦ (word_entry_bounds_singleton_two hn hms_u j).2
    have hge_u : ∀ j, 1 ≤ u j := fun j ↦ (word_entry_bounds_singleton_two hn hms_u j).1
    have hu0 : u ⟨0, Nat.succ_pos n⟩ = 1 := by
      have h0lt : (0 : Fin (n + 2)) < q.succ := Fin.succ_pos q
      have := insertAt_apply_of_lt h0lt (n + 1) u
      rw [hins, hw0] at this
      exact this.symm
    by_cases hend : q.1 + 1 = n + 1 ∨ ∃ h : q.1 + 1 < n + 1, u ⟨q.1 + 1, h⟩ < u q
    · have hrun_u : runCount u = 2 := by
        have hr := runCount_insertAt_succ_of_endRun hlt_u hend
        rw [hins, hrun_w] at hr
        exact hr.symm
      have hflat_u : IsFlattened u :=
        isFlattened_of_runCount_le_two_zero_eq_one (Nat.succ_pos n) hu0 hge_u hrun_u.le
      rcases hend with hlast | ⟨hqlt, hdesc⟩
      · have hq_last : q = Fin.last n := Fin.ext (by simp; omega)
        refine ⟨Sum.inr (⟨u, hms_u, hflat_u, hrun_u⟩, true), Subtype.ext ?_⟩
        simpa [stepInsertMap, hq_last] using hins
      · let r : Fin n := ⟨q.1, by omega⟩
        have hr_desc : u r.succ < u r.castSucc := hdesc
        have hr_eq : r = firstRunEndIdx u hrun_u := (firstRunEndIdx_spec hrun_u).2 r hr_desc
        have hq_eq : q = (firstRunEndIdx u hrun_u).castSucc := by
          rw [← hr_eq]; exact Fin.ext rfl
        refine ⟨Sum.inr (⟨u, hms_u, hflat_u, hrun_u⟩, false), Subtype.ext ?_⟩
        simpa [stepInsertMap, hq_eq] using hins
    · push Not at hend
      have hqlt : q.1 + 1 < n + 1 := by have := q.isLt; have := hend.1; omega
      have hle_u : u q ≤ u ⟨q.1 + 1, hqlt⟩ := hend.2 hqlt
      have hrun_u : runCount u = 1 := by
        have hr := runCount_insertAt_succ_of_not_endRun hlt_u hqlt hle_u
        rw [hins, hrun_w] at hr
        omega
      have hmono_u : Monotone u := (runCount_eq_one_iff_monotone (Nat.succ_pos n) u).mp hrun_u
      have hu_mono : u = monoSingletonTwoWord n :=
        eq_of_monotone_of_wordMultiset hmono_u (monotone_monoSingletonTwoWord n)
          (hms_u.trans (wordMultiset_monoSingletonTwoWord hn).symm)
      let r : Fin n := ⟨q.1, by omega⟩
      have hq_r : r.castSucc = q := Fin.ext rfl
      refine ⟨Sum.inl r, Subtype.ext ?_⟩
      simpa [stepInsertMap, hq_r, ← hu_mono] using hins

/-- Inductive step bijection decomposing `flatInsertionPFOfRuns (n + 1) {2} 2` (`2 ≤ n`) into `n`
insertions of `n + 1` into the unique single-run word together with `2` run-end insertions of
`n + 1` into each word of `flatInsertionPFOfRuns n {2} 2`. -/
noncomputable def flatInsertionPFOfRunsSingletonTwoStepEquiv {n : ℕ} (hn : 2 ≤ n) :
    Fin n ⊕ ({w // w ∈ flatInsertionPFOfRuns n ({2} : Multiset ℕ) 2} × Bool) ≃
      {w // w ∈ flatInsertionPFOfRuns (n + 1) ({2} : Multiset ℕ) 2} :=
  (Equiv.sumCongr (Equiv.refl (Fin n))
      (Equiv.prodCongr (flatInsertionPFOfRunsWordEquiv (m := n + 1) rfl) (Equiv.refl Bool))).trans
    ((Equiv.ofBijective (stepInsertMap hn) (stepInsertMap_bijective hn)).trans
      (flatInsertionPFOfRunsWordEquiv (m := n + 2) rfl).symm)

/-- Inductive recurrence for `flatInsCountRuns {2} n 2`: for `2 ≤ n`,
`flatInsCountRuns {2} (n + 1) 2 = n + 2 * flatInsCountRuns {2} n 2`. -/
theorem flatInsCountRuns_singleton_two_succ {n : ℕ} (hn : 2 ≤ n) :
    flatInsCountRuns ({2} : Multiset ℕ) (n + 1) 2 =
      n + 2 * flatInsCountRuns ({2} : Multiset ℕ) n 2 := by
  have hcard := Fintype.card_congr (flatInsertionPFOfRunsSingletonTwoStepEquiv hn)
  simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool, ← flatInsCountRuns_def] at hcard
  omega

/-- For `3 ≤ n`, the number of `{2}`-insertion flattened parking functions of `n` with `2` runs is
`∑ i ∈ Finset.range (n - 2), 2 ^ i * (n - 1 - i)`. -/
theorem flatInsCountRuns_singleton_two_eq_sum {n : ℕ} (hn : 3 ≤ n) :
    flatInsCountRuns ({2} : Multiset ℕ) n 2 =
      ∑ i ∈ Finset.range (n - 2), 2 ^ i * (n - 1 - i) := by
  refine Nat.le_induction ?_ (fun k hk ih ↦ ?_) n hn
  · rw [flatInsCountRuns_three_singleton_two_two]
    decide
  · rw [flatInsCountRuns_singleton_two_succ (by omega : 2 ≤ k), ih]
    set m := k - 2
    have hkm : k = m + 2 := by omega
    have hk1 : k + 1 - 2 = m + 1 := by omega
    have hk1_sub : k + 1 - 1 = m + 2 := by omega
    have hk_sub : k - 1 = m + 1 := by omega
    rw [hk1, hk1_sub, hk_sub, hkm, Finset.mul_sum, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, add_comm (m + 2)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : m + 2 - (i + 1) = m + 1 - i := by omega
    rw [pow_succ', hsub, mul_assoc]

/-! ### General two-run $\{\ell\}$-insertion enumeration and $\ell = n + 1$ erratum -/

/-- At `n = 3` and `ℓ = 4` (where `{4} ⊆ [3 + 1]`), `flatInsCountRuns {4} 3 2 = 4` (`1243`,
`1324`, `1342`, `1423`). -/
theorem flatInsCountRuns_three_singleton_four_two :
    flatInsCountRuns ({4} : Multiset ℕ) 3 2 = 4 := by
  rw [flatInsCountRuns_eq_card_fin (m := 4) (b := 4) rfl (by decide)]
  decide

/-- Counterexample at `n = 3`, `ℓ = 4` (`{4} ⊆ [3 + 1]`): omitting `ℓ ≤ n` makes the formula
`∑ i ∈ Finset.range (n - 2), 2 ^ i * (n - 1 - i)` evaluate to `2 ≠ 4`. -/
theorem flatInsCountRuns_three_singleton_four_ne_sum :
    (3 ≤ 3 ∧ 2 ≤ 4 ∧ ∀ s ∈ ({4} : Multiset ℕ), 1 ≤ s ∧ s ≤ 3 + 1) ∧
      flatInsCountRuns ({4} : Multiset ℕ) 3 2 ≠
        ∑ i ∈ Finset.range (3 - 2), 2 ^ i * (3 - 1 - i) := by
  refine ⟨⟨le_rfl, by decide, by decide⟩, ?_⟩
  rw [flatInsCountRuns_three_singleton_four_two]
  decide

/-- For `3 ≤ n` and `2 ≤ ℓ ≤ n`, the number of `{ℓ}`-insertion flattened parking functions of `n`
with `2` runs equals `∑ i ∈ Finset.range (n - 2), 2 ^ i * (n - 1 - i)`. -/
theorem flatInsCountRuns_singleton_two_runs {n ℓ : ℕ} (hn : 3 ≤ n) (hℓ2 : 2 ≤ ℓ)
    (hℓn : ℓ ≤ n) :
    flatInsCountRuns ({ℓ} : Multiset ℕ) n 2 =
      ∑ i ∈ Finset.range (n - 2), 2 ^ i * (n - 1 - i) := by
  revert hℓn
  refine Nat.le_induction (fun _ ↦ flatInsCountRuns_singleton_two_eq_sum hn)
    (fun k hk ih hk1n ↦ ?_) ℓ hℓ2
  have hswap := flatInsCountRuns_singleton_two_swap (n := n) (ℓ := k + 1) (by omega) hk1n
  simpa using hswap.symm.trans (ih (by omega))

/-- Equivalent hook-partition formulation: for `3 ≤ n` and `2 ≤ ℓ ≤ n`,
`flatInsCountRuns {ℓ} n 2` equals the sum of products of parts increased by `1` over all hook
partitions of `n - 2`. -/
theorem flatInsCountRuns_singleton_two_runs_eq_hookPartitions {n ℓ : ℕ} (hn : 3 ≤ n)
    (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n) :
    flatInsCountRuns ({ℓ} : Multiset ℕ) n 2 =
      ∑ p ∈ hookPartitions (n - 2), (p.parts.map (· + 1)).prod := by
  rw [flatInsCountRuns_singleton_two_runs hn hℓ2 hℓn,
    sum_prod_succ_hookPartitions (by omega : 1 ≤ n - 2)]
  have hsub : n - 2 + 1 = n - 1 := by omega
  rw [hsub]

end

end Papers.arxiv_2210_14206
