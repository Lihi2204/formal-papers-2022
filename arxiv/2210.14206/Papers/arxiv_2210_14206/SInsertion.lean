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

public import Papers.arxiv_2210_14206.InsertionDefs

import Mathlib.Tactic.FinCases

/-!
# $\mathcal{S}$-Insertion Flattened Parking Functions and Extreme-Value Bijections

This module formalizes the general $\mathcal{S}$-insertion results in Section 3 of Elder, Harris,
Markman, Tahir, and Verga, *On Flattened Parking Functions* (`arXiv:2210.14206`), under standard
Lean axioms: the non-surjectivity remark on `111111119`, the inclusion of $\mathcal{S}$-insertion
parking functions in classical parking functions, the shift bijection, reusable three-occurrence
swap operations, and the extreme-value swap bijection together with its $n = 2$ boundary erratum.

## Main declarations

* **Shared word and multiset helpers**:
  * `flatInsertionPFWordEquiv`, `flatInsertionPFOfRunsWordEquiv`: transport to fixed-length word
    subtypes on `Fin m → ℕ`.
  * `flatInsCount_eq_card_fin`, `flatInsCountRuns_eq_card_fin`: finite-alphabet characterizations
    for concrete enumeration.
  * `threeOccSet`, `swapUpIdx`, `swapDownIdx`, `swapUp`, `swapDown`, `isRunStart_swapUp_iff`,
    `isRunStart_swapDown_iff`: three-occurrence value swaps preserving run starts and run counts.
* **Remark on `111111119`**: `pf111111119`, `isParkingFunction_toZeroIndexed_pf111111119`,
  `not_mem_insertionParkingFunctions_pf111111119`.
* **Validity**:
  `isParkingFunction_toZeroIndexed_of_mem_insertionParkingFunctions`,
  `toZeroIndexed_mem_flatParkingFunctions`, `toZeroIndexed_mem_flatParkingFunctionsOfRuns`.
* **Shift bijection (unlabelled theorem, `main.tex` lines 314–336)**:
  `flatInsertionPFShiftEquiv`, `flatInsertionPFOfRunsShiftEquiv`, `flatInsCount_shift`,
  `flatInsCountRuns_shift`.
* **Extreme-value swap (`\label{thm:n(n-1)Bijec}`, Erratum #1)**:
  `flatInsCount_two_singleton_two_and_one`, `flatInsCount_two_singleton_two_ne_one`,
  `not_nonempty_flatInsertionPF_two_zero_equiv` (counterexample at `n = 2`, `S = 0`),
  `flatInsertionPFMaxSwapEquiv`, `flatInsertionPFOfRunsMaxSwapEquiv`,
  `flatInsCount_add_max_swap`, `flatInsCountRuns_add_max_swap` (repaired for `3 ≤ n`).

## Source correspondence

* `main.tex`, Section 3 (lines 276–375).

## Formalization Notes

1. **Erratum #1 (`\label{thm:n(n-1)Bijec}`, lines 338–341)**: The statement omits `3 ≤ n`. At
   `n = 2`, `S = 0` vacuously satisfies the hypothesis `S ⊆ [n - 2] = ∅`, yet
   `flatInsCount {2} 2 = 1 ≠ 2 = flatInsCount {1} 2`. Repaired by requiring `3 ≤ n`.
-/

namespace Papers.arxiv_2210_14206

open Combinatorics

public section

/-! ### Shared word, multiset, and run-structure helpers -/

/-- Equivalence identifying `flatInsertionPF n S` with flattened words `Fin m → ℕ` of multiset
`{1, …, n} + S` whenever `n + S.card = m`. -/
def flatInsertionPFWordEquiv {n m : ℕ} {S : Multiset ℕ} (hm : n + S.card = m) :
    {w // w ∈ flatInsertionPF n S} ≃
      {w : Fin m → ℕ // wordMultiset w = (Finset.Icc 1 n).val + S ∧ IsFlattened w} := by
  subst hm
  refine
    { toFun := fun x ↦
        ⟨x.1, mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp x.2).1,
          (mem_flatInsertionPF.mp x.2).2⟩
      invFun := fun y ↦
        ⟨y.1, mem_flatInsertionPF.mpr
          ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr y.2.1, y.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Equivalence identifying `flatInsertionPFOfRuns n S k` with `k`-run flattened words `Fin m → ℕ`
of multiset `{1, …, n} + S` whenever `n + S.card = m`. -/
def flatInsertionPFOfRunsWordEquiv {n m k : ℕ} {S : Multiset ℕ} (hm : n + S.card = m) :
    {w // w ∈ flatInsertionPFOfRuns n S k} ≃
      {w : Fin m → ℕ //
        wordMultiset w = (Finset.Icc 1 n).val + S ∧ IsFlattened w ∧ runCount w = k} := by
  subst hm
  refine
    { toFun := fun x ↦
        ⟨x.1, mem_insertionParkingFunctions_iff_wordMultiset.mp
            (mem_flatInsertionPFOfRuns.mp x.2).1,
          (mem_flatInsertionPFOfRuns.mp x.2).2.1, (mem_flatInsertionPFOfRuns.mp x.2).2.2⟩
      invFun := fun y ↦
        ⟨y.1, mem_flatInsertionPFOfRuns.mpr
          ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr y.2.1, y.2.2.1, y.2.2.2⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Express `flatInsCount S n` as the cardinality of a filtered finset on `Fin m → Fin b` when
`n + S.card = m` and all entries of `{1, …, n} + S` lie in `{1, …, b}`. -/
theorem flatInsCount_eq_card_fin {n m b : ℕ} {S : Multiset ℕ} (hm : n + S.card = m)
    (hb : ∀ x ∈ (Finset.Icc 1 n).val + S, 1 ≤ x ∧ x ≤ b) :
    flatInsCount S n =
      ((Finset.univ : Finset (Fin m → Fin b)).filter fun f ↦
        wordMultiset (fun i ↦ (f i).1 + 1) = (Finset.Icc 1 n).val + S ∧ IsFlattened f).card := by
  subst hm
  rw [flatInsCount_def]
  have hshift : StrictMono (fun x : Fin b ↦ x.1 + 1) :=
    fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1
  symm
  refine Finset.card_bij (fun f _ i ↦ (f i).1 + 1) (fun f hf ↦ ?_)
    (fun f₁ _ f₂ _ h ↦ funext fun i ↦ Fin.ext (Nat.succ.inj (congrFun h i))) (fun w hw ↦ ?_)
  · obtain ⟨_, hms, hflat⟩ := Finset.mem_filter.mp hf
    exact mem_flatInsertionPF.mpr ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms,
      (isFlattened_comp_strictMono hshift f).mpr hflat⟩
  · obtain ⟨hwins, hflat⟩ := mem_flatInsertionPF.mp hw
    have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
    have hbounds : ∀ i, 1 ≤ w i ∧ w i ≤ b :=
      fun i ↦ hb _ (hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩)
    let f : Fin (n + S.card) → Fin b := fun i ↦ ⟨w i - 1, by have := hbounds i; omega⟩
    have hf_eq : (fun i ↦ (f i).1 + 1) = w :=
      funext fun i ↦ by dsimp only [f]; have := (hbounds i).1; omega
    have hf_comp : ((fun x : Fin b ↦ x.1 + 1) ∘ f) = w := hf_eq
    exact ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf_eq.symm ▸ hms,
      (isFlattened_comp_strictMono hshift f).mp (by rwa [hf_comp])⟩, hf_eq⟩

/-- Express `flatInsCountRuns S n k` as the cardinality of a filtered finset on `Fin m → Fin b`
when `n + S.card = m` and all entries of `{1, …, n} + S` lie in `{1, …, b}`. -/
theorem flatInsCountRuns_eq_card_fin {n m k b : ℕ} {S : Multiset ℕ} (hm : n + S.card = m)
    (hb : ∀ x ∈ (Finset.Icc 1 n).val + S, 1 ≤ x ∧ x ≤ b) :
    flatInsCountRuns S n k =
      ((Finset.univ : Finset (Fin m → Fin b)).filter fun f ↦
        wordMultiset (fun i ↦ (f i).1 + 1) = (Finset.Icc 1 n).val + S ∧
          IsFlattened f ∧ runCount f = k).card := by
  subst hm
  rw [flatInsCountRuns_def]
  have hshift : StrictMono (fun x : Fin b ↦ x.1 + 1) :=
    fun _ _ hlt ↦ Nat.add_lt_add_right hlt 1
  symm
  refine Finset.card_bij (fun f _ i ↦ (f i).1 + 1) (fun f hf ↦ ?_)
    (fun f₁ _ f₂ _ h ↦ funext fun i ↦ Fin.ext (Nat.succ.inj (congrFun h i))) (fun w hw ↦ ?_)
  · obtain ⟨_, hms, hflat, hrun⟩ := Finset.mem_filter.mp hf
    exact mem_flatInsertionPFOfRuns.mpr ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms,
      (isFlattened_comp_strictMono hshift f).mpr hflat,
      (runCount_comp_strictMono hshift f).trans hrun⟩
  · obtain ⟨hwins, hflat, hrun⟩ := mem_flatInsertionPFOfRuns.mp hw
    have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp hwins
    have hbounds : ∀ i, 1 ≤ w i ∧ w i ≤ b :=
      fun i ↦ hb _ (hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩)
    let f : Fin (n + S.card) → Fin b := fun i ↦ ⟨w i - 1, by have := hbounds i; omega⟩
    have hf_eq : (fun i ↦ (f i).1 + 1) = w :=
      funext fun i ↦ by dsimp only [f]; have := (hbounds i).1; omega
    have hf_comp : ((fun x : Fin b ↦ x.1 + 1) ∘ f) = w := hf_eq
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, hf_eq.symm ▸ hms,
      (isFlattened_comp_strictMono hshift f).mp (by rwa [hf_comp]), ?_⟩, hf_eq⟩
    exact (runCount_comp_strictMono hshift f).symm.trans (by rwa [hf_comp])

/-- In any nonempty flattened word `w : Fin m → ℕ`, the entry at index `0` is a global minimum. -/
theorem apply_mk_zero_le_of_isFlattened {m : ℕ} (hm : 0 < m) {w : Fin m → ℕ}
    (hw : IsFlattened w) (i : Fin m) : w ⟨0, hm⟩ ≤ w i := by
  rcases m with _ | k
  · omega
  · exact apply_zero_le_of_isFlattened hw i

/-- In any flattened word `w : Fin m → ℕ` whose multiset contains `1` and has all entries at least
`1`, the leading entry `w ⟨0, hm⟩` equals `1`. -/
theorem apply_zero_eq_one_of_wordMultiset {m : ℕ} (hm : 0 < m) {w : Fin m → ℕ}
    (h1 : 1 ∈ wordMultiset w) (hge : ∀ x ∈ wordMultiset w, 1 ≤ x) (hflat : IsFlattened w) :
    w ⟨0, hm⟩ = 1 := by
  obtain ⟨i, hi⟩ := mem_wordMultiset.mp h1
  have hle : w ⟨0, hm⟩ ≤ 1 := hi ▸ apply_mk_zero_le_of_isFlattened hm hflat i
  have hge0 : 1 ≤ w ⟨0, hm⟩ := hge _ (mem_wordMultiset.mpr ⟨⟨0, hm⟩, rfl⟩)
  omega

/-- In any `S`-insertion flattened parking function whose multiset `{1, …, n} + S` contains `1`
and has all entries at least `1`, the leading entry at index `0` equals `1`. -/
theorem apply_zero_eq_one_of_flatInsertionPF {n : ℕ} {S : Multiset ℕ} (hm : 0 < n + S.card)
    (h1 : 1 ∈ (Finset.Icc 1 n).val + S) (hge : ∀ x ∈ (Finset.Icc 1 n).val + S, 1 ≤ x)
    {w : Fin (n + S.card) → ℕ} (hw : w ∈ flatInsertionPF n S) :
    w ⟨0, hm⟩ = 1 := by
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
  exact apply_zero_eq_one_of_wordMultiset hm (hms.symm ▸ h1) (hms.symm ▸ hge)
    (mem_flatInsertionPF.mp hw).2

/-- Any nonempty word `w : Fin m → ℕ` with `w 0 = 1`, positive entries, and at most `2` runs is
automatically flattened. -/
theorem isFlattened_of_runCount_le_two_zero_eq_one {m : ℕ} (hm : 0 < m) {w : Fin m → ℕ}
    (h0 : w ⟨0, hm⟩ = 1) (hge : ∀ t : Fin m, 1 ≤ w t) (hrun : runCount w ≤ 2) :
    IsFlattened w := by
  intro a b ha hb hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · by_cases ha0 : a = ⟨0, hm⟩
    · rw [ha0, h0]; exact hge b
    · have h0a : ⟨0, hm⟩ < a := lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le a.1)) (Ne.symm ha0)
      have hsub : {⟨0, hm⟩, a, b} ⊆ runStartFinset w := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl | rfl
        · exact mem_runStartFinset.mpr (isRunStart_mk_zero w hm)
        · exact mem_runStartFinset.mpr ha
        · exact mem_runStartFinset.mpr hb
      have hcard : ({⟨0, hm⟩, a, b} : Finset (Fin m)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair (ne_of_lt hlt)]
        simp [ne_of_lt h0a, ne_of_lt (h0a.trans hlt)]
      have h3 : 3 ≤ runCount w := hcard ▸ Finset.card_le_card hsub
      omega

/-- Updating a single position `p` of `w` from `w p` to `y` trades `{w p}` for `{y}` in
`wordMultiset`. -/
theorem wordMultiset_update {m : ℕ} (w : Fin m → ℕ) (p : Fin m) (y : ℕ) :
    wordMultiset (Function.update w p y) + {w p} = wordMultiset w + {y} := by
  ext z
  simp only [Multiset.count_add, count_wordMultiset, Multiset.count_singleton,
    Finset.card_filter]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase Finset.univ (fun q ↦ if w q = z then 1 else 0) (Finset.mem_univ p)]
  have hrest :
      (∑ q ∈ Finset.univ.erase p, if Function.update w p y q = z then 1 else 0) =
        ∑ q ∈ Finset.univ.erase p, if w q = z then 1 else 0 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [Function.update_self, hrest]
  split_ifs <;> omega

/-- Inserting `x` at position `p` adds `x` to `wordMultiset`. -/
theorem wordMultiset_insertNth {m : ℕ} (p : Fin (m + 1)) (x : ℕ) (w' : Fin m → ℕ) :
    wordMultiset (p.insertNth x w') = x ::ₘ wordMultiset w' := by
  ext z
  simp only [count_wordMultiset, Multiset.count_cons, Finset.card_filter]
  rw [Fin.sum_univ_succAbove _ p]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  by_cases hxz : x = z
  · subst hxz; simp [add_comm]
  · simp [hxz, Ne.symm hxz]

/-- Two monotone words on `Fin m` with equal entry multisets are equal. -/
theorem eq_of_monotone_of_wordMultiset {m : ℕ} :
    ∀ {f g : Fin m → ℕ}, Monotone f → Monotone g → wordMultiset f = wordMultiset g → f = g := by
  induction m with
  | zero => intro f g _ _ _; exact Subsingleton.elim f g
  | succ k ih =>
    intro f g hf hg hms
    have h0 : f 0 = g 0 := by
      obtain ⟨j₁, hj₁⟩ := mem_wordMultiset.mp (hms ▸ mem_wordMultiset.mpr ⟨0, rfl⟩)
      obtain ⟨j₂, hj₂⟩ := mem_wordMultiset.mp (hms.symm ▸ mem_wordMultiset.mpr ⟨0, rfl⟩)
      exact le_antisymm (hj₂ ▸ hf (Fin.zero_le j₂)) (hj₁ ▸ hg (Fin.zero_le j₁))
    have hsplit : ∀ h : Fin (k + 1) → ℕ, wordMultiset h = h 0 ::ₘ wordMultiset (h ∘ Fin.succ) :=
      fun h ↦ by
        have hinj : (0 : Fin (k + 1)).insertNth (h 0) (h ∘ Fin.succ) = h := by
          ext i
          refine Fin.cases ?_ (fun j ↦ ?_) i
          · simp
          · simp
        simpa [hinj] using wordMultiset_insertNth 0 (h 0) (h ∘ Fin.succ)
    have hms' : wordMultiset (f ∘ Fin.succ) = wordMultiset (g ∘ Fin.succ) := by
      rw [hsplit f, hsplit g, h0] at hms
      exact (Multiset.cons_inj_right _).mp hms
    have hsucc := ih (hf.comp Fin.strictMono_succ.monotone)
      (hg.comp Fin.strictMono_succ.monotone) hms'
    ext i
    refine Fin.cases h0 (fun j ↦ congrArg (· j) hsucc) i


/-! ### Remark on `111111119` -/

/-- The one-indexed nine-letter word `111111119`. -/
def pf111111119 : Fin 9 → ℕ := ![1, 1, 1, 1, 1, 1, 1, 1, 9]

/-- Definitional unfolding of `pf111111119`. -/
theorem pf111111119_def : pf111111119 = ![1, 1, 1, 1, 1, 1, 1, 1, 9] := by rfl

/-- All entries of `pf111111119` lie in `{1, …, 9}`. -/
theorem entry_bounds_pf111111119 : ∀ i : Fin 9, 1 ≤ pf111111119 i ∧ pf111111119 i ≤ 9 := by
  decide

/-- The zero-indexed word corresponding to `111111119` is a valid parking function of length `9`.
-/
theorem isParkingFunction_toZeroIndexed_pf111111119 :
    IsParkingFunction (toZeroIndexed pf111111119 entry_bounds_pf111111119) := by
  have hzero :
      toZeroIndexed pf111111119 entry_bounds_pf111111119 =
        (![0, 0, 0, 0, 0, 0, 0, 0, 8] : Fin 9 → Fin 9) := by
    ext i; fin_cases i <;> rfl
  rw [hzero]
  decide

/-- For every `n : ℕ` and multiset `S` with elements in `[n + 1]` satisfying `n + S.card = 9`,
the word `111111119` is not an `S`-insertion parking function of `n`. -/
theorem not_mem_insertionParkingFunctions_pf111111119 {n : ℕ} {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n + 1) (hn : n + S.card = 9) :
    (pf111111119 ∘ Fin.cast hn) ∉ insertionParkingFunctions n S := by
  intro hw
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp hw
  have hcast : wordMultiset (pf111111119 ∘ Fin.cast hn) = wordMultiset pf111111119 := by
    ext x
    simp only [count_wordMultiset, Function.comp_apply]
    exact Finset.card_bij (fun i _ ↦ Fin.cast hn i)
      (fun i hi ↦ by simpa using hi)
      (fun _ _ _ _ h ↦ Fin.cast_injective hn h)
      (fun j hj ↦ ⟨Fin.cast hn.symm j, by simpa using hj, by simp⟩)
  rw [hcast] at hms
  have hcnt1 : (wordMultiset pf111111119).count 1 = 8 := by decide
  have hrhs1 : ((Finset.Icc 1 n).val + S).count 1 ≤ 1 + S.card := by
    rw [Multiset.count_add]
    exact Nat.add_le_add (Multiset.nodup_iff_count_le_one.mp (Finset.Icc 1 n).nodup 1)
      (Multiset.count_le_card 1 S)
  have hle_n : n ≤ 2 := by rw [hms] at hcnt1; omega
  have hmem9 : 9 ∈ (Finset.Icc 1 n).val + S := by
    rw [← hms]
    exact mem_wordMultiset.mpr ⟨8, rfl⟩
  rcases Multiset.mem_add.mp hmem9 with hIcc | hS9
  · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hIcc)).2; omega
  · have := (hS 9 hS9).2; omega

/-! ### Validity of $\mathcal{S}$-insertion parking functions -/

/-- Every `S`-insertion parking function (with `S ⊆ [n + 1]`) becomes a valid zero-indexed
parking function under `toZeroIndexed`. -/
theorem isParkingFunction_toZeroIndexed_of_mem_insertionParkingFunctions
    {n : ℕ} {S : Multiset ℕ} (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n + 1)
    {w : Fin (n + S.card) → ℕ} (hw : w ∈ insertionParkingFunctions n S) :
    IsParkingFunction (toZeroIndexed w (entry_bounds_of_mem_insertionParkingFunctions hS hw)) := by
  have hb := entry_bounds_of_mem_insertionParkingFunctions hS hw
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp hw
  rw [isParkingFunction_iff]
  intro j
  have hcard :
      (Finset.univ.filter fun i : Fin (n + S.card) ↦ toZeroIndexed w hb i ≤ j).card =
        ((wordMultiset w).filter (· ≤ j.1 + 1)).card := by
    rw [wordMultiset_def, Multiset.filter_map, Multiset.card_map]
    change _ = (Finset.univ.filter fun i : Fin (n + S.card) ↦ w i ≤ j.1 + 1).card
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
      val_toZeroIndexed_apply]
    have := (hb i).1
    omega
  rw [hcard, hms, Multiset.filter_add, Multiset.card_add]
  by_cases hjn : j.1 + 1 ≤ n
  · have hsub : (Finset.Icc 1 (j.1 + 1)).val ≤ ((Finset.Icc 1 n).val.filter (· ≤ j.1 + 1)) := by
      refine (Multiset.le_iff_subset (Finset.Icc 1 (j.1 + 1)).nodup).mpr fun x hx ↦ ?_
      have hx' := Finset.mem_Icc.mp (Finset.mem_val.mp hx)
      exact Multiset.mem_filter.mpr
        ⟨Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨hx'.1, hx'.2.trans hjn⟩), hx'.2⟩
    have hcard_icc : ((Finset.Icc 1 (j.1 + 1)).val).card = j.1 + 1 := by
      rw [← Finset.card_def, Nat.card_Icc]; omega
    exact (hcard_icc ▸ Multiset.card_le_card hsub).trans (Nat.le_add_right _ _)
  · have hIcc : ((Finset.Icc 1 n).val.filter (· ≤ j.1 + 1)) = (Finset.Icc 1 n).val := by
      refine Multiset.filter_eq_self.mpr fun x hx ↦ ?_
      exact (Finset.mem_Icc.mp (Finset.mem_val.mp hx)).2.trans (by omega)
    have hSf : S.filter (· ≤ j.1 + 1) = S :=
      Multiset.filter_eq_self.mpr fun s hs ↦ (hS s hs).2.trans (by omega)
    rw [hIcc, hSf, ← Finset.card_def, Nat.card_Icc]
    have hjlt := j.isLt
    omega

/-- Shifting a flattened `S`-insertion parking function via `toZeroIndexed` yields a zero-indexed
flattened parking function of length `n + S.card`. -/
theorem toZeroIndexed_mem_flatParkingFunctions {n : ℕ} {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n + 1) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ flatInsertionPF n S) :
    toZeroIndexed w
        (entry_bounds_of_mem_insertionParkingFunctions hS (mem_flatInsertionPF.mp hw).1) ∈
      flatParkingFunctions (n + S.card) := by
  obtain ⟨hwins, hflat⟩ := mem_flatInsertionPF.mp hw
  exact mem_flatParkingFunctions.mpr
    ⟨isParkingFunction_toZeroIndexed_of_mem_insertionParkingFunctions hS hwins,
      (isFlattened_toZeroIndexed w _).mpr hflat⟩

/-- Shifting a `k`-run flattened `S`-insertion parking function via `toZeroIndexed` yields a
zero-indexed `k`-run flattened parking function of length `n + S.card`. -/
theorem toZeroIndexed_mem_flatParkingFunctionsOfRuns {n k : ℕ} {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n + 1) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ flatInsertionPFOfRuns n S k) :
    toZeroIndexed w
        (entry_bounds_of_mem_insertionParkingFunctions hS
          (mem_flatInsertionPFOfRuns.mp hw).1) ∈
      flatParkingFunctionsOfRuns (n + S.card) k := by
  obtain ⟨hwins, hflat, hrun⟩ := mem_flatInsertionPFOfRuns.mp hw
  exact mem_flatParkingFunctionsOfRuns.mpr
    ⟨isParkingFunction_toZeroIndexed_of_mem_insertionParkingFunctions hS hwins,
      (isFlattened_toZeroIndexed w _).mpr hflat, (runCount_toZeroIndexed w _).trans hrun⟩

/-! ### Shift bijection (`main.tex`, unlabelled theorem) -/

private lemma shift_len_eq {n : ℕ} (hn : 1 ≤ n) (S : Multiset ℕ) :
    (n - 1) + (S.map (· - 1) + {1}).card = n + S.card := by
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_singleton]
  omega

private lemma wordMultiset_cast {m₁ m₂ : ℕ} (h : m₁ = m₂) (w : Fin m₁ → ℕ) :
    wordMultiset (w ∘ Fin.cast h.symm) = wordMultiset w := by
  subst h; rfl

private lemma icc_one_eq_cons_two {n : ℕ} (hn : 1 ≤ n) :
    (Finset.Icc 1 n).val = 1 ::ₘ (Finset.Icc 2 n).val := by
  have hset : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  rw [hset, Finset.insert_val_of_notMem hnot]

private lemma icc_two_map_sub_one (n : ℕ) :
    (Finset.Icc 2 n).val.map (· - 1) = (Finset.Icc 1 (n - 1)).val := by
  have him : Finset.Icc 1 (n - 1) = (Finset.Icc 2 n).image (· - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨hx1, hxn⟩ ↦ ⟨x + 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨y, ⟨hy2, hyn⟩, hyx⟩ ↦ ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn (· - 1) (Finset.Icc 2 n : Set ℕ) := fun x hx y hy hxy ↦ by
    simp only [Finset.coe_Icc, Set.mem_Icc] at hx hy; dsimp only at hxy; omega
  rw [him, Finset.image_val_of_injOn hinj]

private lemma icc_one_map_add_one (n : ℕ) :
    (Finset.Icc 1 (n - 1)).val.map (· + 1) = (Finset.Icc 2 n).val := by
  have him : Finset.Icc 2 n = (Finset.Icc 1 (n - 1)).image (· + 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_image]
    exact ⟨fun ⟨hx2, hxn⟩ ↦ ⟨x - 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨y, ⟨hy1, hyn⟩, hyx⟩ ↦ ⟨by omega, by omega⟩⟩
  have hinj : Set.InjOn (· + 1) (Finset.Icc 1 (n - 1) : Set ℕ) := fun _ _ _ _ h ↦ by
    dsimp only at h; omega
  rw [him, Finset.image_val_of_injOn hinj]

private def shiftDownWord {n : ℕ} (hn : 1 ≤ n) (S : Multiset ℕ)
    (w : Fin (n + S.card) → ℕ) :
    Fin ((n - 1) + (S.map (· - 1) + {1}).card) → ℕ :=
  fun j ↦
    if j.1 = 0 then w (Fin.cast (shift_len_eq hn S) j)
    else w (Fin.cast (shift_len_eq hn S) j) - 1

private def shiftUpWord {n : ℕ} (hn : 1 ≤ n) (S : Multiset ℕ)
    (w' : Fin ((n - 1) + (S.map (· - 1) + {1}).card) → ℕ) :
    Fin (n + S.card) → ℕ :=
  fun j ↦
    if j.1 = 0 then w' (Fin.cast (shift_len_eq hn S).symm j)
    else w' (Fin.cast (shift_len_eq hn S).symm j) + 1

private lemma shift_src_bounds {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) :
    1 ∈ (Finset.Icc 1 n).val + S ∧ ∀ x ∈ (Finset.Icc 1 n).val + S, 1 ≤ x :=
  ⟨Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩))),
    fun x hx ↦ by
      rcases Multiset.mem_add.mp hx with hI | hS'
      · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hI)).1
      · exact (hS x hS').1.trans' (by omega)⟩

private lemma shift_dst_bounds {n : ℕ} {S : Multiset ℕ} (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) :
    1 ∈ (Finset.Icc 1 (n - 1)).val + (S.map (· - 1) + {1}) ∧
      ∀ x ∈ (Finset.Icc 1 (n - 1)).val + (S.map (· - 1) + {1}), 1 ≤ x :=
  ⟨Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton.mpr rfl)))),
    fun x hx ↦ by
      rcases Multiset.mem_add.mp hx with hI | hS'
      · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hI)).1
      · rcases Multiset.mem_add.mp hS' with hSm | h1
        · obtain ⟨s, hs, hs_eq⟩ := Multiset.mem_map.mp hSm; have := (hS s hs).1; omega
        · rw [Multiset.mem_singleton.mp h1]⟩

private lemma isRunStart_shiftDown_iff {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ flatInsertionPF n S) (i : Fin ((n - 1) + (S.map (· - 1) + {1}).card)) :
    IsRunStart (shiftDownWord hn S w) i ↔ IsRunStart w (Fin.cast (shift_len_eq hn S) i) := by
  let hlen := shift_len_eq hn S
  have hpos : 0 < n + S.card := by omega
  obtain ⟨h1, hge1⟩ := shift_src_bounds hn hS
  have hw0 : w ⟨0, hpos⟩ = 1 := apply_zero_eq_one_of_flatInsertionPF hpos h1 hge1 hw
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
  have hcnt1 : (wordMultiset w).count 1 = 1 := by
    rw [hms, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)),
      Multiset.count_eq_zero.mpr (fun h ↦ by have := (hS 1 h).1; omega)]
  have hge2 : ∀ j : Fin (n + S.card), 0 < j.1 → 2 ≤ w j := fun j hjpos ↦ by
    have hgej : 1 ≤ w j := hge1 _ (hms ▸ mem_wordMultiset.mpr ⟨j, rfl⟩)
    have hne : w j ≠ 1 := fun hwij ↦ by
      have hjne : j ≠ ⟨0, hpos⟩ := fun h ↦ by simp [h] at hjpos
      have h2 : 2 ≤ (wordMultiset w).count 1 := by
        rw [count_wordMultiset]
        exact Finset.one_lt_card.mpr ⟨⟨0, hpos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw0⟩,
          j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwij⟩, hjne.symm⟩
      omega
    omega
  simp only [isRunStart_iff, Fin.val_cast]
  refine or_congr_right ⟨fun ⟨h0, hlt⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hlt⟩ ↦ ⟨h0, ?_⟩⟩
  · have hlt_p : i.1 - 1 < n + S.card := (Nat.sub_lt h0 Nat.one_pos).trans (hlen ▸ i.isLt)
    have hcast_p : Fin.cast hlen ⟨i.1 - 1, (Nat.sub_lt h0 Nat.one_pos).trans i.isLt⟩ =
        ⟨i.1 - 1, hlt_p⟩ := Fin.ext rfl
    dsimp only [shiftDownWord] at hlt
    simp only [Nat.ne_of_gt h0, ↓reduceIte, hcast_p] at hlt
    have h2i : 2 ≤ w (Fin.cast hlen i) := hge2 _ h0
    by_cases hprev : i.1 - 1 = 0
    · simp only [hprev, ↓reduceIte, hw0] at hlt; omega
    · simp only [hprev, ↓reduceIte] at hlt
      have h2p : 2 ≤ w ⟨i.1 - 1, hlt_p⟩ := hge2 _ (Nat.pos_of_ne_zero hprev)
      change w (Fin.cast hlen i) < w ⟨i.1 - 1, hlt_p⟩; omega
  · have hlt_p : i.1 - 1 < n + S.card := (Nat.sub_lt h0 Nat.one_pos).trans (hlen ▸ i.isLt)
    have hcast_p : Fin.cast hlen ⟨i.1 - 1, (Nat.sub_lt h0 Nat.one_pos).trans i.isLt⟩ =
        ⟨i.1 - 1, hlt_p⟩ := Fin.ext rfl
    dsimp only [shiftDownWord]
    simp only [Nat.ne_of_gt h0, ↓reduceIte, hcast_p]
    have h2i : 2 ≤ w (Fin.cast hlen i) := hge2 _ h0
    change w (Fin.cast hlen i) < w ⟨i.1 - 1, hlt_p⟩ at hlt
    by_cases hprev : i.1 - 1 = 0
    · have hp0 : (⟨i.1 - 1, hlt_p⟩ : Fin (n + S.card)) = ⟨0, hpos⟩ := Fin.ext hprev
      rw [hp0, hw0] at hlt; omega
    · simp only [hprev, ↓reduceIte]
      have h2p : 2 ≤ w ⟨i.1 - 1, hlt_p⟩ := hge2 _ (Nat.pos_of_ne_zero hprev)
      omega

private lemma isRunStart_shiftUp_iff {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) {w' : Fin ((n - 1) + (S.map (· - 1) + {1}).card) → ℕ}
    (hw' : w' ∈ flatInsertionPF (n - 1) (S.map (· - 1) + {1})) (i : Fin (n + S.card)) :
    IsRunStart (shiftUpWord hn S w') i ↔
      IsRunStart w' (Fin.cast (shift_len_eq hn S).symm i) := by
  let hlen := shift_len_eq hn S
  have hpos : 0 < (n - 1) + (S.map (· - 1) + {1}).card := by omega
  obtain ⟨h1, hge1⟩ := shift_dst_bounds hS
  have hw0 : w' ⟨0, hpos⟩ = 1 := apply_zero_eq_one_of_flatInsertionPF hpos h1 hge1 hw'
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw').1
  have hge1w' : ∀ j, 1 ≤ w' j := fun j ↦ hge1 _ (hms ▸ mem_wordMultiset.mpr ⟨j, rfl⟩)
  simp only [isRunStart_iff, Fin.val_cast]
  refine or_congr_right ⟨fun ⟨h0, hlt⟩ ↦ ⟨h0, ?_⟩, fun ⟨h0, hlt⟩ ↦ ⟨h0, ?_⟩⟩
  · have hlt_p : i.1 - 1 < (n - 1) + (S.map (· - 1) + {1}).card :=
      (Nat.sub_lt h0 Nat.one_pos).trans (hlen.symm ▸ i.isLt)
    have hcast_p : Fin.cast hlen.symm ⟨i.1 - 1, (Nat.sub_lt h0 Nat.one_pos).trans i.isLt⟩ =
        ⟨i.1 - 1, hlt_p⟩ := Fin.ext rfl
    dsimp only [shiftUpWord] at hlt
    simp only [Nat.ne_of_gt h0, ↓reduceIte, hcast_p] at hlt
    by_cases hprev : i.1 - 1 = 0
    · simp only [hprev, ↓reduceIte, hw0] at hlt; omega
    · simp only [hprev, ↓reduceIte] at hlt
      change w' (Fin.cast hlen.symm i) < w' ⟨i.1 - 1, hlt_p⟩; omega
  · have hlt_p : i.1 - 1 < (n - 1) + (S.map (· - 1) + {1}).card :=
      (Nat.sub_lt h0 Nat.one_pos).trans (hlen.symm ▸ i.isLt)
    have hcast_p : Fin.cast hlen.symm ⟨i.1 - 1, (Nat.sub_lt h0 Nat.one_pos).trans i.isLt⟩ =
        ⟨i.1 - 1, hlt_p⟩ := Fin.ext rfl
    dsimp only [shiftUpWord]
    simp only [Nat.ne_of_gt h0, ↓reduceIte, hcast_p]
    change w' (Fin.cast hlen.symm i) < w' ⟨i.1 - 1, hlt_p⟩ at hlt
    by_cases hprev : i.1 - 1 = 0
    · have hp0 : (⟨i.1 - 1, hlt_p⟩ : Fin ((n - 1) + (S.map (· - 1) + {1}).card)) = ⟨0, hpos⟩ :=
        Fin.ext hprev
      rw [hp0, hw0] at hlt
      have := hge1w' (Fin.cast hlen.symm i); omega
    · simp only [hprev, ↓reduceIte]; omega

private lemma runCount_shiftDownWord {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ flatInsertionPF n S) :
    runCount (shiftDownWord hn S w) = runCount w := by
  let hlen := shift_len_eq hn S
  rw [runCount_def, runCount_def]
  exact Finset.card_bij (fun i _ ↦ Fin.cast hlen i)
    (fun i hi ↦ mem_runStartFinset.mpr
      ((isRunStart_shiftDown_iff hn hS hw i).mp (mem_runStartFinset.mp hi)))
    (fun _ _ _ _ h ↦ Fin.cast_injective hlen h)
    (fun j hj ↦ ⟨Fin.cast hlen.symm j, mem_runStartFinset.mpr
      ((isRunStart_shiftDown_iff hn hS hw _).mpr (by simpa using mem_runStartFinset.mp hj)),
      by simp⟩)

private lemma shiftDownWord_mem_flatInsertionPF {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ flatInsertionPF n S) :
    shiftDownWord hn S w ∈ flatInsertionPF (n - 1) (S.map (· - 1) + {1}) := by
  let hlen := shift_len_eq hn S
  have hpos : 0 < n + S.card := by omega
  obtain ⟨h1, hge1⟩ := shift_src_bounds hn hS
  have hw0 : w ⟨0, hpos⟩ = 1 := apply_zero_eq_one_of_flatInsertionPF hpos h1 hge1 hw
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
  have hflat := (mem_flatInsertionPF.mp hw).2
  have hms' : wordMultiset (shiftDownWord hn S w) =
      (Finset.Icc 1 (n - 1)).val + (S.map (· - 1) + {1}) := by
    let z₀ : Fin (n + S.card) := ⟨0, hpos⟩
    let w0 : Fin (n + S.card) → ℕ := fun j ↦ if j.1 = 0 then w j else w j - 1
    have hmsc : wordMultiset (shiftDownWord hn S w) = wordMultiset w0 :=
      wordMultiset_cast hlen.symm w0
    have hsplit : (Finset.univ : Finset (Fin (n + S.card))).val =
        z₀ ::ₘ (Finset.univ.erase z₀).val :=
      (congrArg Finset.val (Finset.insert_erase (Finset.mem_univ z₀))).symm.trans
        (Finset.insert_val_of_notMem (Finset.notMem_erase z₀ _))
    have hx_tail : (Finset.univ.erase z₀).val.map w = (Finset.Icc 2 n).val + S := by
      have h1ms : w z₀ ::ₘ (Finset.univ.erase z₀).val.map w =
          1 ::ₘ ((Finset.Icc 2 n).val + S) := by
        rw [← Multiset.map_cons, ← hsplit, ← wordMultiset_def, hms, icc_one_eq_cons_two hn,
          Multiset.cons_add]
      rw [hw0] at h1ms
      exact (Multiset.cons_inj_right 1).mp h1ms
    have h0_tail : (Finset.univ.erase z₀).val.map w0 =
        ((Finset.univ.erase z₀).val.map w).map (· - 1) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun j hj ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        False.elim (Finset.ne_of_mem_erase (Finset.mem_val.mp hj) (Fin.ext h))
    rw [hmsc, wordMultiset_def, hsplit, Multiset.map_cons, h0_tail, hx_tail,
      Multiset.map_add, icc_two_map_sub_one, show w0 z₀ = 1 by simp [w0, z₀, hw0],
      ← Multiset.singleton_add]
    ac_rfl
  have hflat' : IsFlattened (shiftDownWord hn S w) := by
    intro a b ha hb hab
    rw [isRunStart_shiftDown_iff hn hS hw] at ha hb
    have hle := hflat ha hb hab
    by_cases ha0 : a.1 = 0
    · have ha_cast : Fin.cast hlen a = ⟨0, hpos⟩ := Fin.ext ha0
      rw [show shiftDownWord hn S w a = 1 by simp [shiftDownWord, ha0, ha_cast, hw0]]
      exact (shift_dst_bounds hS).2 _ (hms' ▸ mem_wordMultiset.mpr ⟨b, rfl⟩)
    · have hb0 : b.1 ≠ 0 := by have := Fin.le_def.mp hab; omega
      simp only [shiftDownWord, ha0, hb0, ↓reduceIte]
      exact Nat.sub_le_sub_right hle 1
  exact mem_flatInsertionPF.mpr ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms', hflat'⟩

private lemma shiftUpWord_mem_flatInsertionPF {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) {w' : Fin ((n - 1) + (S.map (· - 1) + {1}).card) → ℕ}
    (hw' : w' ∈ flatInsertionPF (n - 1) (S.map (· - 1) + {1})) :
    shiftUpWord hn S w' ∈ flatInsertionPF n S := by
  let hlen := shift_len_eq hn S
  have hpos' : 0 < (n - 1) + (S.map (· - 1) + {1}).card := by omega
  obtain ⟨h1, hge1⟩ := shift_dst_bounds hS
  have hw0 : w' ⟨0, hpos'⟩ = 1 := apply_zero_eq_one_of_flatInsertionPF hpos' h1 hge1 hw'
  have hms' := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw').1
  have hflat' := (mem_flatInsertionPF.mp hw').2
  have hms : wordMultiset (shiftUpWord hn S w') = (Finset.Icc 1 n).val + S := by
    let z₀' : Fin ((n - 1) + (S.map (· - 1) + {1}).card) := ⟨0, hpos'⟩
    let w0 : Fin ((n - 1) + (S.map (· - 1) + {1}).card) → ℕ :=
      fun j ↦ if j.1 = 0 then w' j else w' j + 1
    have hmsc : wordMultiset (shiftUpWord hn S w') = wordMultiset w0 :=
      wordMultiset_cast hlen w0
    have hsplit : (Finset.univ : Finset _).val = z₀' ::ₘ (Finset.univ.erase z₀').val :=
      (congrArg Finset.val (Finset.insert_erase (Finset.mem_univ z₀'))).symm.trans
        (Finset.insert_val_of_notMem (Finset.notMem_erase z₀' _))
    have hy_tail : (Finset.univ.erase z₀').val.map w' =
        (Finset.Icc 1 (n - 1)).val + S.map (· - 1) := by
      have h1ms : w' z₀' ::ₘ (Finset.univ.erase z₀').val.map w' =
          1 ::ₘ ((Finset.Icc 1 (n - 1)).val + S.map (· - 1)) := by
        rw [← Multiset.map_cons, ← hsplit, ← wordMultiset_def, hms', ← Multiset.singleton_add]
        ac_rfl
      rw [hw0] at h1ms
      exact (Multiset.cons_inj_right 1).mp h1ms
    have h0_tail : (Finset.univ.erase z₀').val.map w0 =
        ((Finset.univ.erase z₀').val.map w').map (· + 1) := by
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun j hj ↦ ?_
      exact ite_eq_right_iff.mpr fun h ↦
        False.elim (Finset.ne_of_mem_erase (Finset.mem_val.mp hj) (Fin.ext h))
    have hSmap : (S.map (· - 1)).map (· + 1) = S := by
      rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' S]
      refine Multiset.map_congr rfl fun s hs ↦ ?_
      have := (hS s hs).1; dsimp; omega
    rw [hmsc, wordMultiset_def, hsplit, Multiset.map_cons, h0_tail, hy_tail,
      Multiset.map_add, icc_one_map_add_one, hSmap, show w0 z₀' = 1 by simp [w0, z₀', hw0],
      icc_one_eq_cons_two hn, Multiset.cons_add]
  have hflat : IsFlattened (shiftUpWord hn S w') := by
    intro a b ha hb hab
    rw [isRunStart_shiftUp_iff hn hS hw'] at ha hb
    have hle := hflat' ha hb hab
    by_cases ha0 : a.1 = 0
    · have ha_cast : Fin.cast hlen.symm a = ⟨0, hpos'⟩ := Fin.ext ha0
      rw [show shiftUpWord hn S w' a = 1 by simp [shiftUpWord, ha0, ha_cast, hw0]]
      exact (shift_src_bounds hn hS).2 _ (hms ▸ mem_wordMultiset.mpr ⟨b, rfl⟩)
    · have hb0 : b.1 ≠ 0 := by have := Fin.le_def.mp hab; omega
      simp only [shiftUpWord, ha0, hb0, ↓reduceIte]
      exact Nat.add_le_add_right hle 1
  exact mem_flatInsertionPF.mpr ⟨mem_insertionParkingFunctions_iff_wordMultiset.mpr hms, hflat⟩

private lemma shiftUpWord_shiftDownWord {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) {w : Fin (n + S.card) → ℕ}
    (hw : w ∈ flatInsertionPF n S) :
    shiftUpWord hn S (shiftDownWord hn S w) = w := by
  funext i
  have hms := mem_insertionParkingFunctions_iff_wordMultiset.mp (mem_flatInsertionPF.mp hw).1
  have hge_w : 1 ≤ w i := (shift_src_bounds hn hS).2 _ (hms ▸ mem_wordMultiset.mpr ⟨i, rfl⟩)
  dsimp only [shiftUpWord, shiftDownWord]
  by_cases hi : i.1 = 0
  · simp [hi]
  · simp only [Fin.val_cast, hi, ↓reduceIte, Fin.cast_cast, Fin.cast_eq_self]
    omega

private lemma shiftDownWord_shiftUpWord {n : ℕ} (hn : 1 ≤ n) (S : Multiset ℕ)
    (w' : Fin ((n - 1) + (S.map (· - 1) + {1}).card) → ℕ) :
    shiftDownWord hn S (shiftUpWord hn S w') = w' := by
  funext i
  dsimp only [shiftDownWord, shiftUpWord]
  by_cases hi : i.1 = 0
  · simp [hi]
  · simp [hi]

/-- Explicit bijection between `flatInsertionPF n S` and
`flatInsertionPF (n - 1) (S.map (· - 1) + {1})` when `1 ≤ n` and `S ⊆ [n] \ {1}`. -/
def flatInsertionPFShiftEquiv {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) :
    {w // w ∈ flatInsertionPF n S} ≃
      {w // w ∈ flatInsertionPF (n - 1) (S.map (· - 1) + {1})} where
  toFun x := ⟨shiftDownWord hn S x.1, shiftDownWord_mem_flatInsertionPF hn hS x.2⟩
  invFun y := ⟨shiftUpWord hn S y.1, shiftUpWord_mem_flatInsertionPF hn hS y.2⟩
  left_inv x := Subtype.ext (shiftUpWord_shiftDownWord hn hS x.2)
  right_inv y := Subtype.ext (shiftDownWord_shiftUpWord hn S y.1)

/-- Run-preserving shift bijection between `flatInsertionPFOfRuns n S k` and
`flatInsertionPFOfRuns (n - 1) (S.map (· - 1) + {1}) k` when `1 ≤ n` and `S ⊆ [n] \ {1}`. -/
def flatInsertionPFOfRunsShiftEquiv {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) (k : ℕ) :
    {w // w ∈ flatInsertionPFOfRuns n S k} ≃
      {w // w ∈ flatInsertionPFOfRuns (n - 1) (S.map (· - 1) + {1}) k} where
  toFun x := by
    have hflat : x.1 ∈ flatInsertionPF n S :=
      mem_flatInsertionPF.mpr ⟨(mem_flatInsertionPFOfRuns.mp x.2).1,
        (mem_flatInsertionPFOfRuns.mp x.2).2.1⟩
    have hmem := mem_flatInsertionPF.mp (shiftDownWord_mem_flatInsertionPF hn hS hflat)
    exact ⟨shiftDownWord hn S x.1, mem_flatInsertionPFOfRuns.mpr
      ⟨hmem.1, hmem.2, (runCount_shiftDownWord hn hS hflat).trans
        (mem_flatInsertionPFOfRuns.mp x.2).2.2⟩⟩
  invFun y := by
    have hflat' : y.1 ∈ flatInsertionPF (n - 1) (S.map (· - 1) + {1}) :=
      mem_flatInsertionPF.mpr ⟨(mem_flatInsertionPFOfRuns.mp y.2).1,
        (mem_flatInsertionPFOfRuns.mp y.2).2.1⟩
    have hup := shiftUpWord_mem_flatInsertionPF hn hS hflat'
    have hmem := mem_flatInsertionPF.mp hup
    have hrun : runCount (shiftUpWord hn S y.1) = k := by
      have hr := runCount_shiftDownWord hn hS hup
      rw [shiftDownWord_shiftUpWord] at hr
      exact hr.symm.trans (mem_flatInsertionPFOfRuns.mp y.2).2.2
    exact ⟨shiftUpWord hn S y.1, mem_flatInsertionPFOfRuns.mpr ⟨hmem.1, hmem.2, hrun⟩⟩
  left_inv x := Subtype.ext (shiftUpWord_shiftDownWord hn hS
    (mem_flatInsertionPF.mpr ⟨(mem_flatInsertionPFOfRuns.mp x.2).1,
      (mem_flatInsertionPFOfRuns.mp x.2).2.1⟩))
  right_inv y := Subtype.ext (shiftDownWord_shiftUpWord hn S y.1)

/-- Counting corollary of `flatInsertionPFShiftEquiv`:
`flatInsCount S n = flatInsCount (S.map (· - 1) + {1}) (n - 1)` when `1 ≤ n` and
`S ⊆ [n] \ {1}`. -/
theorem flatInsCount_shift {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) :
    flatInsCount S n = flatInsCount (S.map (· - 1) + {1}) (n - 1) := by
  simp only [flatInsCount_def]
  simpa using Fintype.card_congr (flatInsertionPFShiftEquiv hn hS)

/-- Run-refined counting corollary of `flatInsertionPFOfRunsShiftEquiv`:
`flatInsCountRuns S n k = flatInsCountRuns (S.map (· - 1) + {1}) (n - 1) k` when `1 ≤ n` and
`S ⊆ [n] \ {1}`. -/
theorem flatInsCountRuns_shift {n : ℕ} (hn : 1 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s ∧ s ≤ n) (k : ℕ) :
    flatInsCountRuns S n k = flatInsCountRuns (S.map (· - 1) + {1}) (n - 1) k := by
  simp only [flatInsCountRuns_def]
  simpa using Fintype.card_congr (flatInsertionPFOfRunsShiftEquiv hn hS k)

/-! ### Shared three-occurrence swap infrastructure -/

/-- The finset of positions in `w : Fin m → ℕ` whose entries equal `v` or `v + 1`. -/
def threeOccSet {m : ℕ} (w : Fin m → ℕ) (v : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun p : Fin m ↦ w p = v ∨ w p = v + 1

/-- Definitional unfolding of `threeOccSet`. -/
theorem threeOccSet_def {m : ℕ} (w : Fin m → ℕ) (v : ℕ) :
    threeOccSet w v = Finset.univ.filter fun p : Fin m ↦ w p = v ∨ w p = v + 1 := by rfl

/-- The cardinality of `threeOccSet w v` is the sum of the multiplicities of `v` and `v + 1` in
`wordMultiset w`. -/
theorem card_threeOccSet {m : ℕ} (w : Fin m → ℕ) (v : ℕ) :
    (threeOccSet w v).card = (wordMultiset w).count v + (wordMultiset w).count (v + 1) := by
  rw [count_wordMultiset, count_wordMultiset, ← Finset.card_union_of_disjoint]
  · congr 1; ext p; simp only [threeOccSet_def, Finset.mem_filter, Finset.mem_union,
      Finset.mem_univ, true_and]
  · refine Finset.disjoint_left.mpr fun p h1 h2 ↦ ?_
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega

/-- Membership characterization for `threeOccSet`. -/
@[simp, grind =]
theorem mem_threeOccSet_iff {m : ℕ} {w : Fin m → ℕ} {v : ℕ} {p : Fin m} :
    p ∈ threeOccSet w v ↔ w p = v ∨ w p = v + 1 := by
  simp [threeOccSet_def]

/-- When `threeOccSet w v` has size `3`, every member is one of `e 0`, `e 1`, or `e 2` under its
order embedding `e`. -/
theorem threeOcc_mem_eq_of_mem {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (h3 : (threeOccSet w v).card = 3) {p : Fin m} (hp : p ∈ threeOccSet w v) :
    let e := (threeOccSet w v).orderEmbOfFin h3
    p = e 0 ∨ p = e 1 ∨ p = e 2 := by
  have hr : p ∈ Set.range ((threeOccSet w v).orderEmbOfFin h3) := by
    rw [Finset.range_orderEmbOfFin]; exact hp
  obtain ⟨t, rfl⟩ := hr
  fin_cases t <;> simp

private lemma card_filter_orderEmb_eq {m : ℕ} {w : Fin m → ℕ} {v x : ℕ}
    (hx : x = v ∨ x = v + 1) (h3 : (threeOccSet w v).card = 3) :
    (Finset.univ.filter fun t : Fin 3 ↦
      w ((threeOccSet w v).orderEmbOfFin h3 t) = x).card = (wordMultiset w).count x := by
  rw [count_wordMultiset]
  refine Finset.card_bij (fun t _ ↦ (threeOccSet w v).orderEmbOfFin h3 t)
    (fun t ht ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩)
    (fun _ _ _ _ h ↦ ((threeOccSet w v).orderEmbOfFin h3).injective h) (fun p hp ↦ ?_)
  have hp' := Finset.mem_filter.mp hp
  have hpm : p ∈ Set.range ((threeOccSet w v).orderEmbOfFin h3) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_threeOccSet_iff.mpr (hp'.2 ▸ hx)
  obtain ⟨t, rfl⟩ := hpm
  exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp'.2⟩, rfl⟩

/-- Three-case classification of the ordered occurrences of `v` and `v + 1` when `v` occurs twice
and `v + 1` occurs once. -/
theorem orderEmb_threeOcc_cases_21 {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) :
    let e := (threeOccSet w v).orderEmbOfFin h3
    (w (e 0) = v ∧ w (e 1) = v ∧ w (e 2) = v + 1) ∨
    (w (e 0) = v ∧ w (e 1) = v + 1 ∧ w (e 2) = v) ∨
    (w (e 0) = v + 1 ∧ w (e 1) = v ∧ w (e 2) = v) := by
  have c0 := (card_filter_orderEmb_eq (Or.inl rfl) h3).trans hv
  have c1 := (card_filter_orderEmb_eq (Or.inr rfl) h3).trans hv1
  rw [Finset.card_filter, Fin.sum_univ_three] at c0 c1
  dsimp only
  split_ifs at c0 c1 <;> omega

/-- Three-case classification of the ordered occurrences of `v` and `v + 1` when `v` occurs once
and `v + 1` occurs twice. -/
theorem orderEmb_threeOcc_cases_12 {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) :
    let e := (threeOccSet w v).orderEmbOfFin h3
    (w (e 0) = v ∧ w (e 1) = v + 1 ∧ w (e 2) = v + 1) ∨
    (w (e 0) = v + 1 ∧ w (e 1) = v + 1 ∧ w (e 2) = v) ∨
    (w (e 0) = v + 1 ∧ w (e 1) = v ∧ w (e 2) = v + 1) := by
  have c0 := (card_filter_orderEmb_eq (Or.inl rfl) h3).trans hv
  have c1 := (card_filter_orderEmb_eq (Or.inr rfl) h3).trans hv1
  rw [Finset.card_filter, Fin.sum_univ_three] at c0 c1
  dsimp only
  split_ifs at c0 c1 <;> omega

/-- The position selected by the upward swap (`ψ`) among the three occurrences of `v` and `v + 1`.
-/
def swapUpIdx {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) : Fin m :=
  let e := (threeOccSet w v).orderEmbOfFin h3
  if w (e 2) = v + 1 then e 1 else if w (e 1) = v + 1 then e 0 else e 2

/-- Definitional unfolding of `swapUpIdx`. -/
theorem swapUpIdx_def {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) :
    swapUpIdx w v h3 =
      let e := (threeOccSet w v).orderEmbOfFin h3
      if w (e 2) = v + 1 then e 1 else if w (e 1) = v + 1 then e 0 else e 2 := by rfl

/-- The position selected by the downward swap (`ϕ`) among the three occurrences of `v` and
`v + 1`. -/
def swapDownIdx {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) : Fin m :=
  let e := (threeOccSet w v).orderEmbOfFin h3
  if w (e 0) = v then e 1 else if w (e 2) = v then e 0 else e 2

/-- Definitional unfolding of `swapDownIdx`. -/
theorem swapDownIdx_def {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) :
    swapDownIdx w v h3 =
      let e := (threeOccSet w v).orderEmbOfFin h3
      if w (e 0) = v then e 1 else if w (e 2) = v then e 0 else e 2 := by rfl

/-- Replace the chosen `v`-occurrence in `w` with `v + 1` (`ψ`). -/
def swapUp {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) : Fin m → ℕ :=
  Function.update w (swapUpIdx w v h3) (v + 1)

/-- Definitional unfolding of `swapUp`. -/
theorem swapUp_def {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) :
    swapUp w v h3 = Function.update w (swapUpIdx w v h3) (v + 1) := by rfl

/-- Replace the chosen `(v + 1)`-occurrence in `w` with `v` (`ϕ`). -/
def swapDown {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) : Fin m → ℕ :=
  Function.update w (swapDownIdx w v h3) v

/-- Definitional unfolding of `swapDown`. -/
theorem swapDown_def {m : ℕ} (w : Fin m → ℕ) (v : ℕ) (h3 : (threeOccSet w v).card = 3) :
    swapDown w v h3 = Function.update w (swapDownIdx w v h3) v := by rfl

/-- `swapUpIdx w v h3` always belongs to `threeOccSet w v`. -/
theorem swapUpIdx_mem_threeOccSet {m : ℕ} (w : Fin m → ℕ) (v : ℕ)
    (h3 : (threeOccSet w v).card = 3) :
    swapUpIdx w v h3 ∈ threeOccSet w v := by
  dsimp only [swapUpIdx]; split_ifs <;> exact Finset.orderEmbOfFin_mem _ _ _

/-- `swapDownIdx w v h3` always belongs to `threeOccSet w v`. -/
theorem swapDownIdx_mem_threeOccSet {m : ℕ} (w : Fin m → ℕ) (v : ℕ)
    (h3 : (threeOccSet w v).card = 3) :
    swapDownIdx w v h3 ∈ threeOccSet w v := by
  dsimp only [swapDownIdx]; split_ifs <;> exact Finset.orderEmbOfFin_mem _ _ _

/-- When `v` occurs twice and `v + 1` occurs once, `w` takes value `v` at `swapUpIdx w v h3`. -/
theorem apply_swapUpIdx {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) :
    w (swapUpIdx w v h3) = v := by
  rcases orderEmb_threeOcc_cases_21 hv hv1 h3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp [swapUpIdx, h2, h1]
  · simp [swapUpIdx, h2, h1, h0]
  · simp [swapUpIdx, h2, h1]

/-- When `v` occurs once and `v + 1` occurs twice, `w` takes value `v + 1` at
`swapDownIdx w v h3`. -/
theorem apply_swapDownIdx {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) :
    w (swapDownIdx w v h3) = v + 1 := by
  rcases orderEmb_threeOcc_cases_12 hv hv1 h3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · simp [swapDownIdx, h0, h1]
  · simp [swapDownIdx, h0, h2]
  · simp [swapDownIdx, h0, h2]

/-- `swapUp` replaces `{v}` by `{v + 1}` in `wordMultiset w`. -/
theorem wordMultiset_swapUp {m : ℕ} {w : Fin m → ℕ} {v : ℕ} {A : Multiset ℕ}
    (hms : wordMultiset w = A + {v})
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) :
    wordMultiset (swapUp w v h3) = A + {v + 1} := by
  have hup := wordMultiset_update w (swapUpIdx w v h3) (v + 1)
  rw [← swapUp_def, apply_swapUpIdx hv hv1 h3, hms] at hup
  exact add_right_cancel (hup.trans (by ac_rfl))

/-- `swapDown` replaces `{v + 1}` by `{v}` in `wordMultiset w`. -/
theorem wordMultiset_swapDown {m : ℕ} {w : Fin m → ℕ} {v : ℕ} {A : Multiset ℕ}
    (hms : wordMultiset w = A + {v + 1})
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) :
    wordMultiset (swapDown w v h3) = A + {v} := by
  have hdn := wordMultiset_update w (swapDownIdx w v h3) v
  rw [← swapDown_def, apply_swapDownIdx hv hv1 h3, hms] at hdn
  exact add_right_cancel (hdn.trans (by ac_rfl))

/-- Updating a member of `threeOccSet w v` to `v` or `v + 1` leaves `threeOccSet` unchanged. -/
theorem threeOccSet_update_eq {m : ℕ} {w : Fin m → ℕ} {v y : ℕ} {idx : Fin m}
    (hidx : idx ∈ threeOccSet w v) (hy : y = v ∨ y = v + 1) :
    threeOccSet (Function.update w idx y) v = threeOccSet w v := by
  ext p
  simp only [mem_threeOccSet_iff]
  by_cases hp : p = idx
  · subst hp; simp [Function.update_self, hy, mem_threeOccSet_iff.mp hidx]
  · simp [Function.update_of_ne hp]

private lemma orderEmb_congr {m : ℕ} {A B : Finset (Fin m)} (hAB : A = B)
    (hA : A.card = 3) (hB : B.card = 3) :
    A.orderEmbOfFin hA = B.orderEmbOfFin hB := by
  subst hAB; rfl

/-- `swapDown` is a left inverse to `swapUp` on words with two `v`s and one `v + 1`. -/
theorem swapDown_swapUp {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) (h3' : (threeOccSet (swapUp w v h3) v).card = 3) :
    swapDown (swapUp w v h3) v h3' = w := by
  let e := (threeOccSet w v).orderEmbOfFin h3
  have hset : threeOccSet (swapUp w v h3) v = threeOccSet w v :=
    threeOccSet_update_eq (swapUpIdx_mem_threeOccSet w v h3) (Or.inr rfl)
  have he' : (threeOccSet (swapUp w v h3) v).orderEmbOfFin h3' = e := orderEmb_congr hset h3' h3
  rcases orderEmb_threeOcc_cases_21 hv hv1 h3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hidx : swapUpIdx w v h3 = e 1 := by simp [swapUpIdx, e, h2]
    have hidx' : swapDownIdx (swapUp w v h3) v h3' = e 1 := by
      rw [swapDownIdx_def]; dsimp only; rw [he', swapUp_def, hidx]; simp [e, h0]
    rw [swapDown_def, hidx', swapUp_def, hidx, Function.update_idem,
      Function.update_eq_self_iff.mpr h1.symm]
  · have hidx : swapUpIdx w v h3 = e 0 := by simp [swapUpIdx, e, h2, h1]
    have hidx' : swapDownIdx (swapUp w v h3) v h3' = e 0 := by
      rw [swapDownIdx_def]; dsimp only; rw [he', swapUp_def, hidx]; simp [e, h2]
    rw [swapDown_def, hidx', swapUp_def, hidx, Function.update_idem,
      Function.update_eq_self_iff.mpr h0.symm]
  · have hidx : swapUpIdx w v h3 = e 2 := by simp [swapUpIdx, e, h2, h1]
    have hidx' : swapDownIdx (swapUp w v h3) v h3' = e 2 := by
      rw [swapDownIdx_def]; dsimp only; rw [he', swapUp_def, hidx]; simp [e, h0]
    rw [swapDown_def, hidx', swapUp_def, hidx, Function.update_idem,
      Function.update_eq_self_iff.mpr h2.symm]

/-- `swapUp` is a left inverse to `swapDown` on words with one `v` and two `(v + 1)`s. -/
theorem swapUp_swapDown {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) (h3' : (threeOccSet (swapDown w v h3) v).card = 3) :
    swapUp (swapDown w v h3) v h3' = w := by
  let e := (threeOccSet w v).orderEmbOfFin h3
  have hset : threeOccSet (swapDown w v h3) v = threeOccSet w v :=
    threeOccSet_update_eq (swapDownIdx_mem_threeOccSet w v h3) (Or.inl rfl)
  have he' : (threeOccSet (swapDown w v h3) v).orderEmbOfFin h3' = e := orderEmb_congr hset h3' h3
  rcases orderEmb_threeOcc_cases_12 hv hv1 h3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · have hidx : swapDownIdx w v h3 = e 1 := by simp [swapDownIdx, e, h0]
    have hidx' : swapUpIdx (swapDown w v h3) v h3' = e 1 := by
      rw [swapUpIdx_def]; dsimp only; rw [he', swapDown_def, hidx]; simp [e, h2]
    rw [swapUp_def, hidx', swapDown_def, hidx, Function.update_idem,
      Function.update_eq_self_iff.mpr h1.symm]
  · have hidx : swapDownIdx w v h3 = e 0 := by simp [swapDownIdx, e, h0, h2]
    have hidx' : swapUpIdx (swapDown w v h3) v h3' = e 0 := by
      rw [swapUpIdx_def]; dsimp only; rw [he', swapDown_def, hidx]; simp [e, h2, h1]
    rw [swapUp_def, hidx', swapDown_def, hidx, Function.update_idem,
      Function.update_eq_self_iff.mpr h0.symm]
  · have hidx : swapDownIdx w v h3 = e 2 := by simp [swapDownIdx, e, h0, h2]
    have hidx' : swapUpIdx (swapDown w v h3) v h3' = e 2 := by
      rw [swapUpIdx_def]; dsimp only; rw [he', swapDown_def, hidx]; simp [e, h1]
    rw [swapUp_def, hidx', swapDown_def, hidx, Function.update_idem,
      Function.update_eq_self_iff.mpr h2.symm]

/-- Updating position `idx` of `w` to `y` preserves `IsRunStart` at all indices whenever strict
descents immediately before and after `idx` are preserved. -/
theorem isRunStart_update_iff {m : ℕ} (w : Fin m → ℕ) (idx : Fin m) (y : ℕ)
    (hprev : ∀ h : 0 < idx.1,
      let prev : Fin m := ⟨idx.1 - 1, (Nat.sub_lt h Nat.one_pos).trans idx.isLt⟩
      y < w prev ↔ w idx < w prev)
    (hnext : ∀ h : idx.1 + 1 < m,
      let next : Fin m := ⟨idx.1 + 1, h⟩
      w next < y ↔ w next < w idx)
    (t : Fin m) :
    IsRunStart (Function.update w idx y) t ↔ IsRunStart w t := by
  simp only [isRunStart_iff]
  refine or_congr_right ⟨fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩, fun ⟨ht, hlt⟩ ↦ ⟨ht, ?_⟩⟩
  · let t' : Fin m := ⟨t.1 - 1, (Nat.sub_lt ht Nat.one_pos).trans t.isLt⟩
    by_cases hti : t = idx
    · subst hti
      have hne : t' ≠ t := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.sub_lt ht Nat.one_pos))
      rw [Function.update_self, Function.update_of_ne hne] at hlt
      exact (hprev ht).mp hlt
    · by_cases ht'i : t' = idx
      · have hteq : t.1 = idx.1 + 1 := by
          have := Fin.ext_iff.mp ht'i; dsimp only [t'] at this; omega
        have hnext_lt : idx.1 + 1 < m := hteq ▸ t.isLt
        have ht_eq : t = ⟨idx.1 + 1, hnext_lt⟩ := Fin.ext hteq
        subst ht_eq
        have hti' : (⟨idx.1 + 1, hnext_lt⟩ : Fin m) ≠ idx :=
          Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx.1))
        have ht'eq : (⟨(idx.1 + 1) - 1, (Nat.sub_lt ht Nat.one_pos).trans hnext_lt⟩ : Fin m) =
            idx := Fin.ext (by simp)
        rw [Function.update_of_ne hti', ht'eq, Function.update_self] at hlt
        exact (hnext hnext_lt).mp hlt
      · rwa [Function.update_of_ne hti, Function.update_of_ne ht'i] at hlt
  · let t' : Fin m := ⟨t.1 - 1, (Nat.sub_lt ht Nat.one_pos).trans t.isLt⟩
    by_cases hti : t = idx
    · subst hti
      have hne : t' ≠ t := Fin.ne_of_lt (Fin.mk_lt_mk.mpr (Nat.sub_lt ht Nat.one_pos))
      rw [Function.update_self, Function.update_of_ne hne]
      exact (hprev ht).mpr hlt
    · by_cases ht'i : t' = idx
      · have hteq : t.1 = idx.1 + 1 := by
          have := Fin.ext_iff.mp ht'i; dsimp only [t'] at this; omega
        have hnext_lt : idx.1 + 1 < m := hteq ▸ t.isLt
        have ht_eq : t = ⟨idx.1 + 1, hnext_lt⟩ := Fin.ext hteq
        subst ht_eq
        have hti' : (⟨idx.1 + 1, hnext_lt⟩ : Fin m) ≠ idx :=
          Fin.ne_of_gt (Fin.mk_lt_mk.mpr (Nat.lt_succ_self idx.1))
        have ht'eq : (⟨(idx.1 + 1) - 1, (Nat.sub_lt ht Nat.one_pos).trans hnext_lt⟩ : Fin m) =
            idx := Fin.ext (by simp)
        rw [Function.update_of_ne hti', ht'eq, Function.update_self]
        exact (hnext hnext_lt).mpr hlt
      · rwa [Function.update_of_ne hti, Function.update_of_ne ht'i]

/-- Pointwise `IsRunStart` preservation implies equality of `runStartFinset`. -/
theorem runStartFinset_update_eq {m : ℕ} {w : Fin m → ℕ} {idx : Fin m} {y : ℕ}
    (h : ∀ t : Fin m, IsRunStart (Function.update w idx y) t ↔ IsRunStart w t) :
    runStartFinset (Function.update w idx y) = runStartFinset w := by
  ext t; simp [h t]

/-- Updating a non-run-start position while preserving `IsRunStart` everywhere preserves
`IsFlattened`. -/
theorem isFlattened_update_of_not_isRunStart {m : ℕ} {w : Fin m → ℕ} {idx : Fin m}
    {y : ℕ} (hflat : IsFlattened w) (hnrs : ¬ IsRunStart w idx)
    (h : ∀ t : Fin m, IsRunStart (Function.update w idx y) t ↔ IsRunStart w t) :
    IsFlattened (Function.update w idx y) := by
  intro a b ha hb hab
  have ha' := (h a).mp ha
  have hb' := (h b).mp hb
  have hna : a ≠ idx := fun heq ↦ hnrs (heq ▸ ha')
  have hnb : b ≠ idx := fun heq ↦ hnrs (heq ▸ hb')
  rw [Function.update_of_ne hna, Function.update_of_ne hnb]
  exact hflat ha' hb' hab

private lemma prev_swapUpIdx_ne_succ_and_next_ne {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) :
    (∀ h : 0 < (swapUpIdx w v h3).1,
      w ⟨(swapUpIdx w v h3).1 - 1, (Nat.sub_lt h Nat.one_pos).trans (swapUpIdx w v h3).isLt⟩ ≠
        v + 1) ∧
    (∀ h : (swapUpIdx w v h3).1 + 1 < m,
      w ⟨(swapUpIdx w v h3).1 + 1, h⟩ ≠ v) := by
  let e := (threeOccSet w v).orderEmbOfFin h3
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
  have h12 : (e 1).1 < (e 2).1 := e.strictMono (by decide)
  have hmem : ∀ p, (w p = v ∨ w p = v + 1) → p = e 0 ∨ p = e 1 ∨ p = e 2 :=
    fun p hp ↦ threeOcc_mem_eq_of_mem h3 (mem_threeOccSet_iff.mpr hp)
  rcases orderEmb_threeOcc_cases_21 hv hv1 h3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [show swapUpIdx w v h3 = e 1 by simp [swapUpIdx, e, h2]]
    refine ⟨fun h hp ↦ ?_, fun h hn ↦ ?_⟩
    · rcases hmem _ (Or.inr hp) with heq | heq | heq <;>
        first | (rw [heq] at hp; dsimp only [e] at hp; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
    · rcases hmem _ (Or.inl hn) with heq | heq | heq <;>
        first | (rw [heq] at hn; dsimp only [e] at hn; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
  · rw [show swapUpIdx w v h3 = e 0 by simp [swapUpIdx, e, h2, h1]]
    refine ⟨fun h hp ↦ ?_, fun h hn ↦ ?_⟩
    · rcases hmem _ (Or.inr hp) with heq | heq | heq <;>
        first | (rw [heq] at hp; dsimp only [e] at hp; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
    · rcases hmem _ (Or.inl hn) with heq | heq | heq <;>
        first | (rw [heq] at hn; dsimp only [e] at hn; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
  · rw [show swapUpIdx w v h3 = e 2 by simp [swapUpIdx, e, h2, h1]]
    refine ⟨fun h hp ↦ ?_, fun h hn ↦ ?_⟩
    · rcases hmem _ (Or.inr hp) with heq | heq | heq <;>
        first | (rw [heq] at hp; dsimp only [e] at hp; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
    · rcases hmem _ (Or.inl hn) with heq | heq | heq <;>
        first | (rw [heq] at hn; dsimp only [e] at hn; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)

private lemma prev_swapDownIdx_ne_succ_and_next_ne {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) :
    (∀ h : 0 < (swapDownIdx w v h3).1,
      w ⟨(swapDownIdx w v h3).1 - 1, (Nat.sub_lt h Nat.one_pos).trans (swapDownIdx w v h3).isLt⟩ ≠
        v + 1) ∧
    (∀ h : (swapDownIdx w v h3).1 + 1 < m,
      w ⟨(swapDownIdx w v h3).1 + 1, h⟩ ≠ v) := by
  let e := (threeOccSet w v).orderEmbOfFin h3
  have h01 : (e 0).1 < (e 1).1 := e.strictMono (by decide)
  have h12 : (e 1).1 < (e 2).1 := e.strictMono (by decide)
  have hmem : ∀ p, (w p = v ∨ w p = v + 1) → p = e 0 ∨ p = e 1 ∨ p = e 2 :=
    fun p hp ↦ threeOcc_mem_eq_of_mem h3 (mem_threeOccSet_iff.mpr hp)
  rcases orderEmb_threeOcc_cases_12 hv hv1 h3 with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
  · rw [show swapDownIdx w v h3 = e 1 by simp [swapDownIdx, e, h0]]
    refine ⟨fun h hp ↦ ?_, fun h hn ↦ ?_⟩
    · rcases hmem _ (Or.inr hp) with heq | heq | heq <;>
        first | (rw [heq] at hp; dsimp only [e] at hp; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
    · rcases hmem _ (Or.inl hn) with heq | heq | heq <;>
        first | (rw [heq] at hn; dsimp only [e] at hn; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
  · rw [show swapDownIdx w v h3 = e 0 by simp [swapDownIdx, e, h0, h2]]
    refine ⟨fun h hp ↦ ?_, fun h hn ↦ ?_⟩
    · rcases hmem _ (Or.inr hp) with heq | heq | heq <;>
        first | (rw [heq] at hp; dsimp only [e] at hp; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
    · rcases hmem _ (Or.inl hn) with heq | heq | heq <;>
        first | (rw [heq] at hn; dsimp only [e] at hn; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
  · rw [show swapDownIdx w v h3 = e 2 by simp [swapDownIdx, e, h0, h2]]
    refine ⟨fun h hp ↦ ?_, fun h hn ↦ ?_⟩
    · rcases hmem _ (Or.inr hp) with heq | heq | heq <;>
        first | (rw [heq] at hp; dsimp only [e] at hp; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)
    · rcases hmem _ (Or.inl hn) with heq | heq | heq <;>
        first | (rw [heq] at hn; dsimp only [e] at hn; omega) |
          (have := Fin.ext_iff.mp heq; dsimp only at this; omega)

/-- On any word `w` with two `v`s and one `v + 1`, `swapUp w v h3` preserves `IsRunStart` at every
index. -/
theorem isRunStart_swapUp_iff {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) (t : Fin m) :
    IsRunStart (swapUp w v h3) t ↔ IsRunStart w t := by
  obtain ⟨hprev, hnext⟩ := prev_swapUpIdx_ne_succ_and_next_ne hv hv1 h3
  have hval := apply_swapUpIdx hv hv1 h3
  rw [swapUp_def]
  exact isRunStart_update_iff w (swapUpIdx w v h3) (v + 1)
    (fun h ↦ by have := hprev h; rw [hval]; omega)
    (fun h ↦ by have := hnext h; rw [hval]; omega) t

/-- `swapUp` preserves `runCount` on any word with two `v`s and one `v + 1`. -/
theorem runCount_swapUp {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (h3 : (threeOccSet w v).card = 3) :
    runCount (swapUp w v h3) = runCount w := by
  rw [runCount_def, runCount_def, swapUp_def,
    runStartFinset_update_eq (fun t ↦ isRunStart_swapUp_iff hv hv1 h3 t)]

/-- On any word `w` with one `v` and two `(v + 1)`s, `swapDown w v h3` preserves `IsRunStart` at
every index. -/
theorem isRunStart_swapDown_iff {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) (t : Fin m) :
    IsRunStart (swapDown w v h3) t ↔ IsRunStart w t := by
  obtain ⟨hprev, hnext⟩ := prev_swapDownIdx_ne_succ_and_next_ne hv hv1 h3
  have hval := apply_swapDownIdx hv hv1 h3
  rw [swapDown_def]
  exact isRunStart_update_iff w (swapDownIdx w v h3) v
    (fun h ↦ by have := hprev h; rw [hval]; omega)
    (fun h ↦ by have := hnext h; rw [hval]; omega) t

/-- `swapDown` preserves `runCount` on any word with one `v` and two `(v + 1)`s. -/
theorem runCount_swapDown {m : ℕ} {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (h3 : (threeOccSet w v).card = 3) :
    runCount (swapDown w v h3) = runCount w := by
  rw [runCount_def, runCount_def, swapDown_def,
    runStartFinset_update_eq (fun t ↦ isRunStart_swapDown_iff hv hv1 h3 t)]

private lemma not_isRunStart_swapUpIdx_of_max {m : ℕ} (hm : 0 < m) {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 2) (hv1 : (wordMultiset w).count (v + 1) = 1)
    (hz : w ⟨0, hm⟩ < v) (hlt : ∀ p ∉ threeOccSet w v, w p < v)
    (h3 : (threeOccSet w v).card = 3) :
    ¬ IsRunStart w (swapUpIdx w v h3) := by
  have hval := apply_swapUpIdx hv hv1 h3
  have hpos : 0 < (swapUpIdx w v h3).1 := by
    by_contra h0
    have heq : swapUpIdx w v h3 = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at hval; omega
  obtain ⟨hprev, _⟩ := prev_swapUpIdx_ne_succ_and_next_ne hv hv1 h3
  let prev : Fin m :=
    ⟨(swapUpIdx w v h3).1 - 1, (Nat.sub_lt hpos Nat.one_pos).trans (swapUpIdx w v h3).isLt⟩
  have hp_le : w prev ≤ v := by
    by_cases hpm : prev ∈ threeOccSet w v
    · rcases mem_threeOccSet_iff.mp hpm with hpv | hpv1
      · omega
      · exact False.elim (hprev hpos hpv1)
    · exact le_of_lt (hlt prev hpm)
  rw [isRunStart_iff]
  rintro (hz0 | ⟨_, hlt_r⟩)
  · omega
  · change w (swapUpIdx w v h3) < w prev at hlt_r
    omega

private lemma not_isRunStart_swapDownIdx_of_max {m : ℕ} (hm : 0 < m) {w : Fin m → ℕ} {v : ℕ}
    (hv : (wordMultiset w).count v = 1) (hv1 : (wordMultiset w).count (v + 1) = 2)
    (hz : w ⟨0, hm⟩ < v) (hlt : ∀ p ∉ threeOccSet w v, w p < v)
    (h3 : (threeOccSet w v).card = 3) :
    ¬ IsRunStart w (swapDownIdx w v h3) := by
  have hval := apply_swapDownIdx hv hv1 h3
  have hpos : 0 < (swapDownIdx w v h3).1 := by
    by_contra h0
    have heq : swapDownIdx w v h3 = ⟨0, hm⟩ := Fin.ext (by dsimp only; omega)
    rw [heq] at hval; omega
  obtain ⟨hprev, _⟩ := prev_swapDownIdx_ne_succ_and_next_ne hv hv1 h3
  let prev : Fin m :=
    ⟨(swapDownIdx w v h3).1 - 1, (Nat.sub_lt hpos Nat.one_pos).trans (swapDownIdx w v h3).isLt⟩
  have hp_le : w prev ≤ v := by
    by_cases hpm : prev ∈ threeOccSet w v
    · rcases mem_threeOccSet_iff.mp hpm with hpv | hpv1
      · omega
      · exact False.elim (hprev hpos hpv1)
    · exact le_of_lt (hlt prev hpm)
  rw [isRunStart_iff]
  rintro (hz0 | ⟨_, hlt_r⟩)
  · omega
  · change w (swapDownIdx w v h3) < w prev at hlt_r
    omega

/-! ### Extreme-value swap bijection and $n = 2$ boundary erratum -/

/-- At `n = 2` and `S = 0` (where every element of `S` vacuously lies in `[2 - 2]`),
`flatInsCount {2} 2 = 1` whereas `flatInsCount {1} 2 = 2`. -/
theorem flatInsCount_two_singleton_two_and_one :
    flatInsCount ({2} : Multiset ℕ) 2 = 1 ∧ flatInsCount ({1} : Multiset ℕ) 2 = 2 := by
  constructor
  · rw [flatInsCount_eq_card_fin (m := 3) (b := 2) rfl (by decide)]
    decide
  · rw [flatInsCount_eq_card_fin (m := 3) (b := 2) rfl (by decide)]
    decide

/-- Counterexample at `n = 2`, `S = 0`: `flatInsCount {2} 2 ≠ flatInsCount {1} 2`. -/
theorem flatInsCount_two_singleton_two_ne_one :
    flatInsCount ({2} : Multiset ℕ) 2 ≠ flatInsCount ({1} : Multiset ℕ) 2 := by
  rw [flatInsCount_two_singleton_two_and_one.1, flatInsCount_two_singleton_two_and_one.2]
  decide

/-- At `n = 2` and `S = 0`, `flatInsertionPF 2 (0 + {2})` and `flatInsertionPF 2 (0 + {2 - 1})`
are not in bijection despite `∀ s ∈ (0 : Multiset ℕ), 1 ≤ s ∧ s ≤ 2 - 2`. -/
theorem not_nonempty_flatInsertionPF_two_zero_equiv :
    (∀ s ∈ (0 : Multiset ℕ), 1 ≤ s ∧ s ≤ 2 - 2) ∧
      ¬ Nonempty
        ({w // w ∈ flatInsertionPF 2 ((0 : Multiset ℕ) + ({2} : Multiset ℕ))} ≃
          {w // w ∈ flatInsertionPF 2 ((0 : Multiset ℕ) + ({2 - 1} : Multiset ℕ))}) := by
  refine ⟨by simp, fun ⟨e⟩ ↦ ?_⟩
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_coe, zero_add, Nat.reduceSub, ← flatInsCount_def] at hcard
  exact flatInsCount_two_singleton_two_ne_one hcard

private lemma max_swap_bounds {n a : ℕ} (hn : 3 ≤ n) (ha : a = n - 1 ∨ a = n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) {m : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + (S + {a})) :
    (1 ∈ wordMultiset w) ∧
      (∀ x ∈ wordMultiset w, 1 ≤ x) ∧
      (∀ p ∉ threeOccSet w (n - 1), w p < n - 1) := by
  refine ⟨hms ▸ Multiset.mem_add.mpr
      (Or.inl (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))),
    fun x hx ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hms] at hx
    rcases Multiset.mem_add.mp hx with hI | hS'
    · exact (Finset.mem_Icc.mp (Finset.mem_val.mp hI)).1
    · rcases Multiset.mem_add.mp hS' with hs | h1
      · exact (hS x hs).1
      · have := Multiset.mem_singleton.mp h1; omega
  · have hp' := mt mem_threeOccSet_iff.mpr hp
    have hmem : w p ∈ (Finset.Icc 1 n).val + (S + {a}) :=
      hms ▸ mem_wordMultiset.mpr ⟨p, rfl⟩
    rcases Multiset.mem_add.mp hmem with hI | hS'
    · have := (Finset.mem_Icc.mp (Finset.mem_val.mp hI)).2; omega
    · rcases Multiset.mem_add.mp hS' with hs | h1
      · have := (hS _ hs).2; omega
      · have := Multiset.mem_singleton.mp h1; omega

private lemma max_swap_counts_up {n : ℕ} (hn : 3 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) {m : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + (S + {n - 1})) :
    (wordMultiset w).count (n - 1) = 2 ∧ (wordMultiset w).count (n - 1 + 1) = 1 := by
  have hS_not_v : (n - 1) ∉ S := fun h ↦ by have := (hS _ h).2; omega
  have hS_not_n : n ∉ S := fun h ↦ by have := (hS _ h).2; omega
  have hvn : n - 1 + 1 = n := by omega
  refine ⟨?_, ?_⟩
  · rw [hms, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      Multiset.count_eq_zero.mpr hS_not_v, Multiset.count_singleton_self]
  · rw [hvn, hms, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)),
      Multiset.count_eq_zero.mpr hS_not_n, Multiset.count_singleton,
      ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma max_swap_counts_down {n : ℕ} (hn : 3 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) {m : ℕ} {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + (S + {n})) :
    (wordMultiset w).count (n - 1) = 1 ∧ (wordMultiset w).count (n - 1 + 1) = 2 := by
  have hS_not_v : (n - 1) ∉ S := fun h ↦ by have := (hS _ h).2; omega
  have hS_not_n : n ∉ S := fun h ↦ by have := (hS _ h).2; omega
  have hvn : n - 1 + 1 = n := by omega
  refine ⟨?_, ?_⟩
  · rw [hms, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      Multiset.count_eq_zero.mpr hS_not_v, Multiset.count_singleton,
      ite_eq_right_iff.mpr fun h ↦ by omega]
  · rw [hvn, hms, Multiset.count_add, Multiset.count_add,
      Multiset.count_eq_one_of_mem (Finset.Icc 1 n).nodup
        (Finset.mem_val.mpr (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)),
      Multiset.count_eq_zero.mpr hS_not_n, Multiset.count_singleton_self]

private lemma max_swapDown_step {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + (S + {n})) (hflat : IsFlattened w)
    (h3 : (threeOccSet w (n - 1)).card = 3) :
    wordMultiset (swapDown w (n - 1) h3) = (Finset.Icc 1 n).val + (S + {n - 1}) ∧
      IsFlattened (swapDown w (n - 1) h3) ∧
      runCount (swapDown w (n - 1) h3) = runCount w := by
  obtain ⟨hv, hv1⟩ := max_swap_counts_down hn hS hms
  obtain ⟨h1, hge, hlt⟩ := max_swap_bounds hn (Or.inr rfl) hS hms
  have hz : w ⟨0, hm⟩ < n - 1 := by
    have := apply_zero_eq_one_of_wordMultiset hm h1 hge hflat; omega
  have heq : wordMultiset w = ((Finset.Icc 1 n).val + S) + {n - 1 + 1} := by
    rw [hms, show n - 1 + 1 = n by omega, add_assoc]
  refine ⟨by simpa [add_assoc] using wordMultiset_swapDown heq hv hv1 h3, ?_,
    runCount_swapDown hv hv1 h3⟩
  rw [swapDown_def]
  exact isFlattened_update_of_not_isRunStart hflat
    (not_isRunStart_swapDownIdx_of_max hm hv hv1 hz hlt h3)
    (fun t ↦ isRunStart_swapDown_iff hv hv1 h3 t)

private lemma max_swapUp_step {n m : ℕ} (hn : 3 ≤ n) (hm : 0 < m) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) {w : Fin m → ℕ}
    (hms : wordMultiset w = (Finset.Icc 1 n).val + (S + {n - 1})) (hflat : IsFlattened w)
    (h3 : (threeOccSet w (n - 1)).card = 3) :
    wordMultiset (swapUp w (n - 1) h3) = (Finset.Icc 1 n).val + (S + {n}) ∧
      IsFlattened (swapUp w (n - 1) h3) ∧
      runCount (swapUp w (n - 1) h3) = runCount w := by
  obtain ⟨hv, hv1⟩ := max_swap_counts_up hn hS hms
  obtain ⟨h1, hge, hlt⟩ := max_swap_bounds hn (Or.inl rfl) hS hms
  have hz : w ⟨0, hm⟩ < n - 1 := by
    have := apply_zero_eq_one_of_wordMultiset hm h1 hge hflat; omega
  have heq : wordMultiset w = ((Finset.Icc 1 n).val + S) + {n - 1} := by rw [hms, add_assoc]
  refine ⟨by simpa [show n - 1 + 1 = n by omega, add_assoc] using
      wordMultiset_swapUp heq hv hv1 h3, ?_, runCount_swapUp hv hv1 h3⟩
  rw [swapUp_def]
  exact isFlattened_update_of_not_isRunStart hflat
    (not_isRunStart_swapUpIdx_of_max hm hv hv1 hz hlt h3)
    (fun t ↦ isRunStart_swapUp_iff hv hv1 h3 t)

/-- Explicit run-preserving bijection between `flatInsertionPFOfRuns n (S + {n}) k` and
`flatInsertionPFOfRuns n (S + {n - 1}) k` when `3 ≤ n` and every element of `S` lies in
`{1, …, n - 2}`. -/
def flatInsertionPFOfRunsMaxSwapEquiv {n : ℕ} (hn : 3 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) (k : ℕ) :
    {w // w ∈ flatInsertionPFOfRuns n (S + ({n} : Multiset ℕ)) k} ≃
      {w // w ∈ flatInsertionPFOfRuns n (S + ({n - 1} : Multiset ℕ)) k} := by
  let m := n + S.card + 1
  have hm : 0 < m := by omega
  have hm_n : n + (S + ({n} : Multiset ℕ)).card = m := by simp [m]; omega
  have hm_v : n + (S + ({n - 1} : Multiset ℕ)).card = m := by simp [m]; omega
  refine (flatInsertionPFOfRunsWordEquiv hm_n).trans
    (Equiv.trans ?_ (flatInsertionPFOfRunsWordEquiv hm_v).symm)
  refine
    { toFun := fun x ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_down hn hS x.2.1
        have h3 : (threeOccSet x.1 (n - 1)).card = 3 := by rw [card_threeOccSet, hv, hv1]
        obtain ⟨hms', hflat', hrun'⟩ := max_swapDown_step hn hm hS x.2.1 x.2.2.1 h3
        exact ⟨swapDown x.1 (n - 1) h3, hms', hflat', hrun'.trans x.2.2.2⟩
      invFun := fun y ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_up hn hS y.2.1
        have h3 : (threeOccSet y.1 (n - 1)).card = 3 := by rw [card_threeOccSet, hv, hv1]
        obtain ⟨hms', hflat', hrun'⟩ := max_swapUp_step hn hm hS y.2.1 y.2.2.1 h3
        exact ⟨swapUp y.1 (n - 1) h3, hms', hflat', hrun'.trans y.2.2.2⟩
      left_inv := fun x ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_down hn hS x.2.1
        exact Subtype.ext (swapUp_swapDown hv hv1 _ _)
      right_inv := fun y ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_up hn hS y.2.1
        exact Subtype.ext (swapDown_swapUp hv hv1 _ _) }

/-- Explicit bijection between `flatInsertionPF n (S + {n})` and
`flatInsertionPF n (S + {n - 1})` when `3 ≤ n` and every element of `S` lies in
`{1, …, n - 2}`. -/
def flatInsertionPFMaxSwapEquiv {n : ℕ} (hn : 3 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) :
    {w // w ∈ flatInsertionPF n (S + ({n} : Multiset ℕ))} ≃
      {w // w ∈ flatInsertionPF n (S + ({n - 1} : Multiset ℕ))} := by
  let m := n + S.card + 1
  have hm : 0 < m := by omega
  have hm_n : n + (S + ({n} : Multiset ℕ)).card = m := by simp [m]; omega
  have hm_v : n + (S + ({n - 1} : Multiset ℕ)).card = m := by simp [m]; omega
  refine (flatInsertionPFWordEquiv hm_n).trans
    (Equiv.trans ?_ (flatInsertionPFWordEquiv hm_v).symm)
  refine
    { toFun := fun x ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_down hn hS x.2.1
        have h3 : (threeOccSet x.1 (n - 1)).card = 3 := by rw [card_threeOccSet, hv, hv1]
        obtain ⟨hms', hflat', _⟩ := max_swapDown_step hn hm hS x.2.1 x.2.2 h3
        exact ⟨swapDown x.1 (n - 1) h3, hms', hflat'⟩
      invFun := fun y ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_up hn hS y.2.1
        have h3 : (threeOccSet y.1 (n - 1)).card = 3 := by rw [card_threeOccSet, hv, hv1]
        obtain ⟨hms', hflat', _⟩ := max_swapUp_step hn hm hS y.2.1 y.2.2 h3
        exact ⟨swapUp y.1 (n - 1) h3, hms', hflat'⟩
      left_inv := fun x ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_down hn hS x.2.1
        exact Subtype.ext (swapUp_swapDown hv hv1 _ _)
      right_inv := fun y ↦ by
        obtain ⟨hv, hv1⟩ := max_swap_counts_up hn hS y.2.1
        exact Subtype.ext (swapDown_swapUp hv hv1 _ _) }

/-- Counting corollary of `flatInsertionPFMaxSwapEquiv`: when `3 ≤ n` and `S ⊆ [n - 2]`,
`flatInsCount (S + {n}) n = flatInsCount (S + {n - 1}) n`. -/
theorem flatInsCount_add_max_swap {n : ℕ} (hn : 3 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) :
    flatInsCount (S + ({n} : Multiset ℕ)) n = flatInsCount (S + ({n - 1} : Multiset ℕ)) n := by
  simp only [flatInsCount_def]
  simpa using Fintype.card_congr (flatInsertionPFMaxSwapEquiv hn hS)

/-- Run-refined counting corollary of `flatInsertionPFOfRunsMaxSwapEquiv`: when `3 ≤ n` and
`S ⊆ [n - 2]`, `flatInsCountRuns (S + {n}) n k = flatInsCountRuns (S + {n - 1}) n k`. -/
theorem flatInsCountRuns_add_max_swap {n : ℕ} (hn : 3 ≤ n) {S : Multiset ℕ}
    (hS : ∀ s ∈ S, 1 ≤ s ∧ s ≤ n - 2) (k : ℕ) :
    flatInsCountRuns (S + ({n} : Multiset ℕ)) n k =
      flatInsCountRuns (S + ({n - 1} : Multiset ℕ)) n k := by
  simp only [flatInsCountRuns_def]
  simpa using Fintype.card_congr (flatInsertionPFOfRunsMaxSwapEquiv hn hS k)

end

end Papers.arxiv_2210_14206
