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

public import Papers.arxiv_2210_14206.Defs

/-!
# Order-Embedding Standardization and Word Surgery Operations

This module provides reusable order-embedding standardization (`standardizeWord`,
`destandardizePerm`, `standardizePerm`, `permEquivInjWords`), word insertion and deletion
(`insertAt`, `removeAt`), value shifting (`shiftAbove`, `unshiftAbove`), and `Fin.append`
run-splitting APIs on flattened words for Elder, Harris, Markman, Tahir, and Verga,
*On Flattened Parking Functions* (`arXiv:2210.14206`), under standard Lean axioms.

## Main declarations

* **General flattened-word run bounds & intermediate values**:
  * `not_isRunStart_succ_of_isFlattened`, `apply_le_of_isFlattened_of_isRunStart`,
    `exists_runIndex_eq`, `two_mul_runCount_sub_one_le_of_isFlattened`.
* **Order-embedding standardization**:
  * `standardizeWord`, `destandardizePerm`, `standardizePerm`, `permEquivInjWords`, with
    `IsRunStart`, `runStartFinset`, `runCount`, `runIndex`, and `IsFlattened` preservation lemmas.
* **Word insertion, deletion, value shifting, and run splitting**:
  * `insertAt`, `removeAt`, `runCount_insertAt_zero_of_le`, `isFlattened_insertAt_zero_of_le`,
    `isFlattened_insertAt_zero_iff_of_eq`, `runCount_insertAt_succ_of_endRun`,
    `isFlattened_insertAt_succ_of_endRun`.
  * `shiftAbove`, `unshiftAbove`, and `Fin.append` run-splitting lemmas (`runCount_append_of_lt`,
    `isFlattened_append_of_monotone`, `isFlattened_right_of_append_of_lt`).

## Source correspondence

* `main.tex`:
  * Sections 4.1, 4.2, and 6 (lines 537–985, 1306–1365): relative-order standardization onto finite
    subsets, inserting/removing extremal letters, shifting letters above a threshold, and splitting
    off initial runs.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2210_14206

public section

/-! ### General flattened-word properties -/

/-- No two consecutive positions in a flattened word can both be run starts. -/
theorem not_isRunStart_succ_of_isFlattened {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin (n + 1) → α} (hw : IsFlattened w) {j : Fin n} (hj : IsRunStart w j.castSucc) :
    ¬ IsRunStart w j.succ := fun hsucc ↦
  not_lt_of_ge (hw hj hsucc (Fin.castSucc_le_succ j)) ((isRunStart_succ_iff w j).mp hsucc)

/-- Every entry `w j` at or after a run start `s` in a flattened word satisfies `w s ≤ w j`. -/
theorem apply_le_of_isFlattened_of_isRunStart {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} (hw : IsFlattened w) {s j : Fin n} (hs : IsRunStart w s) (hsj : s ≤ j) :
    w s ≤ w j := by
  obtain ⟨a, ha⟩ := s
  obtain ⟨b, hb⟩ := j
  change a ≤ b at hsj
  revert hb
  refine Nat.le_induction (n := b) (fun _ ↦ le_rfl) (fun k hak ih hk ↦ ?_) hsj
  have hk_lt : k < n := Nat.lt_of_succ_lt hk
  by_cases hrs : IsRunStart w ⟨k + 1, hk⟩
  · exact hw hs hrs (Fin.mk_le_mk.mpr (Nat.le_succ_of_le hak))
  · rw [isRunStart_iff, not_or, not_exists] at hrs
    exact (ih hk_lt).trans (not_lt.mp (hrs.2 (Nat.succ_pos k)))

/-- Discrete intermediate value property for `runIndex`: `runIndex w` attains every `r` in
`[1, runCount w]`. -/
theorem exists_runIndex_eq {m : ℕ} {α : Type*} [LinearOrder α] (w : Fin (m + 1) → α)
    {r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ runCount w) :
    ∃ i : Fin (m + 1), runIndex w i = r := by
  by_contra hnone
  have hlt : ∀ k : ℕ, (hk : k < m + 1) → runIndex w ⟨k, hk⟩ < r := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (⟨0, hk⟩ : Fin (m + 1)) = 0 := Fin.ext rfl
      rw [h0, runIndex_zero]
      exact lt_of_le_of_ne hr1 fun h ↦ hnone ⟨0, by rw [runIndex_zero, h]⟩
    | succ k ih =>
      have hstep := runIndex_succ w ⟨k, by omega⟩
      have hk' : (⟨k, by omega⟩ : Fin m).castSucc = ⟨k, by omega⟩ := Fin.ext rfl
      have hks : (⟨k, by omega⟩ : Fin m).succ = ⟨k + 1, hk⟩ := Fin.ext rfl
      have hprev := ih (by omega)
      rw [← hks, hstep, hk']
      split_ifs with hrs
      · exact lt_of_le_of_ne (Nat.succ_le_of_lt hprev) fun h ↦
          hnone ⟨⟨k + 1, hk⟩, by
            rw [← hks, hstep, hk', ite_eq_left_iff.mpr (fun h' ↦ absurd hrs h'), h]⟩
      · exact hprev
  have hlast := hlt m (Nat.lt_succ_self m)
  have hmlast : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) = Fin.last m := Fin.ext rfl
  rw [hmlast, runIndex_last] at hlast
  exact not_lt_of_ge hrk hlast

/-- Every flattened word `w : Fin n → α` satisfies `2 * runCount w - 1 ≤ n`. -/
theorem two_mul_runCount_sub_one_le_of_isFlattened {n : ℕ} {α : Type*} [LinearOrder α]
    {w : Fin n → α} (hw : IsFlattened w) : 2 * runCount w - 1 ≤ n := by
  have step : ∀ {a b : Fin n}, a ∈ runStartFinset w → b ∈ runStartFinset w →
      a.1 / 2 = b.1 / 2 → a.1 < b.1 → False := by
    intro a b ha hb hdiv hlt
    have hba : b.1 = a.1 + 1 := by omega
    have hbpos : 0 < b.1 := by omega
    have hra : IsRunStart w a := mem_runStartFinset.mp ha
    have hrb : IsRunStart w b := mem_runStartFinset.mp hb
    have hle : w a ≤ w b := hw hra hrb (Fin.le_def.mpr (by omega))
    rw [isRunStart_iff] at hrb
    rcases hrb with h0 | ⟨_, hltw⟩
    · omega
    · have hprev : (⟨b.1 - 1, (Nat.sub_lt hbpos Nat.one_pos).trans b.isLt⟩ : Fin n) = a :=
        Fin.ext (by dsimp only; omega)
      rw [hprev] at hltw
      exact not_lt_of_ge hle hltw
  have hle : runCount w ≤ (n + 1) / 2 := by
    rw [runCount_def, ← Finset.card_range ((n + 1) / 2)]
    refine Finset.card_le_card_of_injOn (fun i ↦ i.1 / 2)
      (fun i _ ↦ Finset.mem_range.mpr (by have := i.2; dsimp only; omega)) fun i hi j hj hdiv ↦ ?_
    dsimp only at hdiv
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact False.elim (step (Finset.mem_coe.mp hi) (Finset.mem_coe.mp hj) hdiv hlt)
    · exact Fin.ext heq
    · exact False.elim (step (Finset.mem_coe.mp hj) (Finset.mem_coe.mp hi) hdiv.symm hgt)
  omega

/-! ### Order-embedding standardization API -/

section Standardization

variable {α : Type*} [LinearOrder α]

@[simp]
theorem isRunStart_orderEmbOfFin {t m : ℕ} (A : Finset α) (hA : A.card = t)
    (w : Fin m → Fin t) (i : Fin m) :
    IsRunStart (fun j ↦ A.orderEmbOfFin hA (w j)) i ↔ IsRunStart w i :=
  isRunStart_comp_strictMono (A.orderEmbOfFin hA).strictMono w i

@[simp]
theorem runStartFinset_orderEmbOfFin {t m : ℕ} (A : Finset α) (hA : A.card = t)
    (w : Fin m → Fin t) :
    runStartFinset (fun j ↦ A.orderEmbOfFin hA (w j)) = runStartFinset w :=
  runStartFinset_comp_strictMono (A.orderEmbOfFin hA).strictMono w

@[simp]
theorem runCount_orderEmbOfFin {t m : ℕ} (A : Finset α) (hA : A.card = t)
    (w : Fin m → Fin t) :
    runCount (fun j ↦ A.orderEmbOfFin hA (w j)) = runCount w :=
  runCount_comp_strictMono (A.orderEmbOfFin hA).strictMono w

@[simp]
theorem runIndex_orderEmbOfFin {t m : ℕ} (A : Finset α) (hA : A.card = t)
    (w : Fin m → Fin t) (i : Fin m) :
    runIndex (fun j ↦ A.orderEmbOfFin hA (w j)) i = runIndex w i :=
  runIndex_comp_strictMono (A.orderEmbOfFin hA).strictMono w i

@[simp]
theorem isFlattened_orderEmbOfFin {t m : ℕ} (A : Finset α) (hA : A.card = t)
    (w : Fin m → Fin t) :
    IsFlattened (fun j ↦ A.orderEmbOfFin hA (w j)) ↔ IsFlattened w :=
  isFlattened_comp_strictMono (A.orderEmbOfFin hA).strictMono w

/-- Standardize a word `w : Fin m → α` taking values in `A` (`A.card = t`) onto `Fin t` using
`(A.orderIsoOfFin hA).symm`. -/
def standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) : Fin m → Fin t :=
  fun j ↦ (A.orderIsoOfFin hA).symm ⟨w j, hw j⟩

theorem standardizeWord_def (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) :
    standardizeWord A hA w hw = fun j ↦ (A.orderIsoOfFin hA).symm ⟨w j, hw j⟩ := by rfl

theorem standardizeWord_apply (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) (j : Fin m) :
    standardizeWord A hA w hw j = (A.orderIsoOfFin hA).symm ⟨w j, hw j⟩ := by rfl

@[simp]
theorem orderEmbOfFin_standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) (j : Fin m) :
    A.orderEmbOfFin hA (standardizeWord A hA w hw j) = w j := by
  rw [standardizeWord_apply]
  change ((A.orderIsoOfFin hA ((A.orderIsoOfFin hA).symm ⟨w j, hw j⟩) : A) : α) = w j
  simp

@[simp]
theorem standardizeWord_orderEmbOfFin (A : Finset α) {t m : ℕ} (hA : A.card = t)
    (u : Fin m → Fin t) :
    standardizeWord A hA (fun j ↦ A.orderEmbOfFin hA (u j))
      (fun j ↦ Finset.orderEmbOfFin_mem A hA (u j)) = u := by
  funext j
  rw [standardizeWord_apply]
  apply (A.orderIsoOfFin hA).injective
  ext
  simp

theorem injective_standardizeWord_iff (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) :
    Function.Injective (standardizeWord A hA w hw) ↔ Function.Injective w := by
  refine ⟨fun h a b hab ↦ ?_, fun h a b hab ↦ h ?_⟩
  · have h' : standardizeWord A hA w hw a = standardizeWord A hA w hw b := by
      rw [standardizeWord_apply, standardizeWord_apply]; congr 1; exact Subtype.ext hab
    exact h h'
  · have := congrArg (A.orderEmbOfFin hA) hab
    simpa only [orderEmbOfFin_standardizeWord] using this

@[simp]
theorem isRunStart_standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) (i : Fin m) :
    IsRunStart (standardizeWord A hA w hw) i ↔ IsRunStart w i := by
  have h : (fun j ↦ A.orderEmbOfFin hA (standardizeWord A hA w hw j)) = w :=
    funext (orderEmbOfFin_standardizeWord A hA w hw)
  rw [← isRunStart_orderEmbOfFin A hA (standardizeWord A hA w hw) i, h]

@[simp]
theorem runStartFinset_standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) :
    runStartFinset (standardizeWord A hA w hw) = runStartFinset w := by
  ext i; simp

@[simp]
theorem runCount_standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) :
    runCount (standardizeWord A hA w hw) = runCount w := by
  simp [runCount_def]

@[simp]
theorem runIndex_standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) (i : Fin m) :
    runIndex (standardizeWord A hA w hw) i = runIndex w i := by
  simp [runIndex_def]

@[simp]
theorem isFlattened_standardizeWord (A : Finset α) {t m : ℕ} (hA : A.card = t) (w : Fin m → α)
    (hw : ∀ j, w j ∈ A) :
    IsFlattened (standardizeWord A hA w hw) ↔ IsFlattened w := by
  have h : (fun j ↦ A.orderEmbOfFin hA (standardizeWord A hA w hw j)) = w :=
    funext (orderEmbOfFin_standardizeWord A hA w hw)
  rw [← isFlattened_orderEmbOfFin A hA (standardizeWord A hA w hw), h]

/-- Turn a permutation `π : Equiv.Perm (Fin t)` into a word `Fin t → α` with range `A` by
composing with `A.orderEmbOfFin hA`. -/
def destandardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t) (π : Equiv.Perm (Fin t)) :
    Fin t → α :=
  fun i ↦ A.orderEmbOfFin hA (π i)

theorem destandardizePerm_def (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) :
    destandardizePerm A hA π = fun i ↦ A.orderEmbOfFin hA (π i) := by rfl

@[simp]
theorem destandardizePerm_apply (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) (i : Fin t) :
    destandardizePerm A hA π i = A.orderEmbOfFin hA (π i) := by rfl

theorem destandardizePerm_injective_word (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) : Function.Injective (destandardizePerm A hA π) :=
  (A.orderEmbOfFin hA).injective.comp π.injective

theorem destandardizePerm_mem (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) (i : Fin t) : destandardizePerm A hA π i ∈ A :=
  Finset.orderEmbOfFin_mem A hA (π i)

theorem destandardizePerm_injective (A : Finset α) {t : ℕ} (hA : A.card = t) :
    Function.Injective (destandardizePerm A hA) := fun _ _ h ↦ by
  ext i
  exact congrArg Fin.val ((A.orderEmbOfFin hA).injective (congrFun h i))

@[simp]
theorem isRunStart_destandardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) (i : Fin t) :
    IsRunStart (destandardizePerm A hA π) i ↔ IsRunStart (π : Fin t → Fin t) i := by
  rw [destandardizePerm_def, isRunStart_orderEmbOfFin]

@[simp]
theorem runCount_destandardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) :
    runCount (destandardizePerm A hA π) = runCount (π : Fin t → Fin t) := by
  rw [destandardizePerm_def, runCount_orderEmbOfFin]

@[simp]
theorem runIndex_destandardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) (i : Fin t) :
    runIndex (destandardizePerm A hA π) i = runIndex (π : Fin t → Fin t) i := by
  rw [destandardizePerm_def, runIndex_orderEmbOfFin]

@[simp]
theorem isFlattened_destandardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) :
    IsFlattened (destandardizePerm A hA π) ↔ IsFlattened (π : Fin t → Fin t) := by
  rw [destandardizePerm_def, isFlattened_orderEmbOfFin]

/-- Standardize an injective word `w : Fin t → α` taking values in `A` (`A.card = t`) to a
permutation `Equiv.Perm (Fin t)`. -/
noncomputable def standardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t) (w : Fin t → α)
    (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) : Equiv.Perm (Fin t) :=
  Equiv.ofBijective (standardizeWord A hA w hw)
    (Finite.injective_iff_bijective.mp ((injective_standardizeWord_iff A hA w hw).mpr hinj))

@[simp]
theorem standardizePerm_apply (A : Finset α) {t : ℕ} (hA : A.card = t) (w : Fin t → α)
    (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) (i : Fin t) :
    standardizePerm A hA w hinj hw i = standardizeWord A hA w hw i := by rfl

@[simp]
theorem destandardizePerm_standardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t)
    (w : Fin t → α) (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) :
    destandardizePerm A hA (standardizePerm A hA w hinj hw) = w := by
  funext i
  rw [destandardizePerm_apply, standardizePerm_apply, orderEmbOfFin_standardizeWord]

@[simp]
theorem standardizePerm_destandardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) :
    standardizePerm A hA (destandardizePerm A hA π)
      (destandardizePerm_injective_word A hA π) (destandardizePerm_mem A hA π) = π := by
  ext i
  rw [standardizePerm_apply]
  exact congrArg Fin.val (congrFun (standardizeWord_orderEmbOfFin A hA (π : Fin t → Fin t)) i)

@[simp]
theorem isRunStart_standardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t) (w : Fin t → α)
    (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) (i : Fin t) :
    IsRunStart (standardizePerm A hA w hinj hw : Fin t → Fin t) i ↔ IsRunStart w i := by
  have h : (standardizePerm A hA w hinj hw : Fin t → Fin t) = standardizeWord A hA w hw :=
    funext (standardizePerm_apply A hA w hinj hw)
  rw [h, isRunStart_standardizeWord]

@[simp]
theorem runCount_standardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t) (w : Fin t → α)
    (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) :
    runCount (standardizePerm A hA w hinj hw : Fin t → Fin t) = runCount w := by
  have h : (standardizePerm A hA w hinj hw : Fin t → Fin t) = standardizeWord A hA w hw :=
    funext (standardizePerm_apply A hA w hinj hw)
  rw [h, runCount_standardizeWord]

@[simp]
theorem runIndex_standardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t) (w : Fin t → α)
    (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) (i : Fin t) :
    runIndex (standardizePerm A hA w hinj hw : Fin t → Fin t) i = runIndex w i := by
  have h : (standardizePerm A hA w hinj hw : Fin t → Fin t) = standardizeWord A hA w hw :=
    funext (standardizePerm_apply A hA w hinj hw)
  rw [h, runIndex_standardizeWord]

@[simp]
theorem isFlattened_standardizePerm (A : Finset α) {t : ℕ} (hA : A.card = t) (w : Fin t → α)
    (hinj : Function.Injective w) (hw : ∀ i, w i ∈ A) :
    IsFlattened (standardizePerm A hA w hinj hw : Fin t → Fin t) ↔ IsFlattened w := by
  have h : (standardizePerm A hA w hinj hw : Fin t → Fin t) = standardizeWord A hA w hw :=
    funext (standardizePerm_apply A hA w hinj hw)
  rw [h, isFlattened_standardizeWord]

/-- Canonical bijection between `Equiv.Perm (Fin t)` and injective words `Fin t → α` taking
values in `A` (`A.card = t`). -/
noncomputable def permEquivInjWords (A : Finset α) {t : ℕ} (hA : A.card = t) :
    Equiv.Perm (Fin t) ≃ {w : Fin t → α // Function.Injective w ∧ ∀ i, w i ∈ A} where
  toFun π :=
    ⟨destandardizePerm A hA π, destandardizePerm_injective_word A hA π,
      destandardizePerm_mem A hA π⟩
  invFun w := standardizePerm A hA w.1 w.2.1 w.2.2
  left_inv π := standardizePerm_destandardizePerm A hA π
  right_inv w := Subtype.ext (destandardizePerm_standardizePerm A hA w.1 w.2.1 w.2.2)

@[simp]
theorem permEquivInjWords_apply (A : Finset α) {t : ℕ} (hA : A.card = t)
    (π : Equiv.Perm (Fin t)) :
    (permEquivInjWords A hA π).1 = destandardizePerm A hA π := by rfl

@[simp]
theorem permEquivInjWords_symm_apply (A : Finset α) {t : ℕ} (hA : A.card = t)
    (w : {w : Fin t → α // Function.Injective w ∧ ∀ i, w i ∈ A}) :
    (permEquivInjWords A hA).symm w = standardizePerm A hA w.1 w.2.1 w.2.2 := by rfl

end Standardization

/-! ### Word insertion, deletion, value shifting, and run splitting -/

section WordOps

variable {m : ℕ} {α : Type*}

/-- Insert `x : α` at position `p : Fin (m + 1)` into a word `w : Fin m → α`. -/
def insertAt (p : Fin (m + 1)) (x : α) (w : Fin m → α) : Fin (m + 1) → α :=
  Fin.insertNth p x w

/-- Remove the `p`-th entry from a word `w : Fin (m + 1) → α`. -/
def removeAt (p : Fin (m + 1)) (w : Fin (m + 1) → α) : Fin m → α :=
  Fin.removeNth p w

theorem insertAt_def (p : Fin (m + 1)) (x : α) (w : Fin m → α) :
    insertAt p x w = Fin.insertNth p x w := by rfl

theorem removeAt_def (p : Fin (m + 1)) (w : Fin (m + 1) → α) :
    removeAt p w = Fin.removeNth p w := by rfl

@[simp, grind =]
theorem insertAt_apply_same (p : Fin (m + 1)) (x : α) (w : Fin m → α) :
    insertAt p x w p = x := by
  rw [insertAt_def]; exact @Fin.insertNth_apply_same m (fun _ ↦ α) p x w

@[simp, grind =]
theorem insertAt_apply_succAbove (p : Fin (m + 1)) (x : α) (w : Fin m → α) (j : Fin m) :
    insertAt p x w (p.succAbove j) = w j := by
  rw [insertAt_def]; exact @Fin.insertNth_apply_succAbove m (fun _ ↦ α) p x w j

@[simp, grind =]
theorem removeAt_apply (p : Fin (m + 1)) (w : Fin (m + 1) → α) (j : Fin m) :
    removeAt p w j = w (p.succAbove j) := by rfl

@[simp, grind =]
theorem removeAt_insertAt (p : Fin (m + 1)) (x : α) (w : Fin m → α) :
    removeAt p (insertAt p x w) = w := by
  rw [insertAt_def, removeAt_def]; exact @Fin.removeNth_insertNth m (fun _ ↦ α) p x w

@[simp, grind =]
theorem insertAt_removeAt (p : Fin (m + 1)) (w : Fin (m + 1) → α) :
    insertAt p (w p) (removeAt p w) = w := by
  rw [insertAt_def, removeAt_def]; exact @Fin.insertNth_self_removeNth m (fun _ ↦ α) p w

theorem insertAt_eq_iff {p : Fin (m + 1)} {x : α} {w : Fin m → α} {v : Fin (m + 1) → α} :
    insertAt p x w = v ↔ x = v p ∧ w = removeAt p v := by
  rw [insertAt_def, removeAt_def]; exact @Fin.insertNth_eq_iff m (fun _ ↦ α) p x w v

@[simp]
theorem insertAt_inj {p : Fin (m + 1)} {x y : α} {w₁ w₂ : Fin m → α} :
    insertAt p x w₁ = insertAt p y w₂ ↔ x = y ∧ w₁ = w₂ := by
  rw [insertAt_def, insertAt_def]; exact @Fin.insertNth_inj m (fun _ ↦ α) p w₁ w₂ x y

@[simp, grind =]
theorem insertAt_zero (x : α) (w : Fin m → α) : insertAt 0 x w = Fin.cons x w := by
  rw [insertAt_def]; exact Fin.insertNth_zero' x w

@[simp, grind =]
theorem insertAt_last (x : α) (w : Fin m → α) : insertAt (Fin.last m) x w = Fin.snoc w x := by
  rw [insertAt_def]; exact Fin.insertNth_last' x w

@[simp, grind =]
theorem removeAt_zero (w : Fin (m + 1) → α) : removeAt 0 w = Fin.tail w := by
  rw [removeAt_def]; exact @Fin.removeNth_zero m (fun _ ↦ α) w

@[simp, grind =]
theorem removeAt_last (w : Fin (m + 1) → α) : removeAt (Fin.last m) w = Fin.init w := by
  rw [removeAt_def]; exact Fin.removeNth_last w

theorem insertAt_apply_of_lt {p i : Fin (m + 1)} (hi : i < p) (x : α) (w : Fin m → α) :
    insertAt p x w i = w ⟨i.1, lt_of_lt_of_le hi (Fin.is_le p)⟩ := by
  let j : Fin m := ⟨i.1, lt_of_lt_of_le hi (Fin.is_le p)⟩
  have heq : p.succAbove j = i := by
    rw [Fin.succAbove_of_castSucc_lt p j (Fin.lt_def.mpr hi)]; rfl
  conv_lhs => rw [← heq]
  exact insertAt_apply_succAbove p x w j

theorem insertAt_apply_of_gt {p i : Fin (m + 1)} (hi : p < i) (x : α) (w : Fin m → α) :
    insertAt p x w i = w ⟨i.1 - 1, by have := i.isLt; have := Fin.lt_def.mp hi; omega⟩ := by
  let j : Fin m := ⟨i.1 - 1, by have := i.isLt; have := Fin.lt_def.mp hi; omega⟩
  have heq : p.succAbove j = i := by
    rw [Fin.succAbove_of_le_castSucc p j (Fin.le_def.mpr (by
      simp only [Fin.val_castSucc, j]; have := Fin.lt_def.mp hi; omega))]
    ext; simp [j]; have := Fin.lt_def.mp hi; omega
  conv_lhs => rw [← heq]
  exact insertAt_apply_succAbove p x w j

theorem insertAt_injective (p : Fin (m + 1)) {x : α} {w : Fin m → α}
    (hw : Function.Injective w) (hx : ∀ j, w j ≠ x) :
    Function.Injective (insertAt p x w) := by
  intro a b hab
  rcases Fin.eq_self_or_eq_succAbove p a with ha | ⟨ja, rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove p b with hb | ⟨jb, rfl⟩
  · rw [ha, hb]
  · rw [ha, insertAt_apply_same, insertAt_apply_succAbove] at hab
    exact False.elim (hx jb hab.symm)
  · rw [hb, insertAt_apply_succAbove, insertAt_apply_same] at hab
    exact False.elim (hx ja hab)
  · rw [insertAt_apply_succAbove, insertAt_apply_succAbove] at hab
    rw [hw hab]

theorem removeAt_injective {p : Fin (m + 1)} {w : Fin (m + 1) → α} (hw : Function.Injective w) :
    Function.Injective (removeAt p w) := fun _ _ hab ↦
  (Fin.succAbove_right_injective (p := p)) (hw hab)

theorem comp_insertAt {β : Type*} (f : α → β) (p : Fin (m + 1)) (x : α) (w : Fin m → α) :
    f ∘ insertAt p x w = insertAt p (f x) (f ∘ w) := by
  funext i
  rcases Fin.eq_self_or_eq_succAbove p i with rfl | ⟨j, rfl⟩ <;> simp

theorem comp_removeAt {β : Type*} (f : α → β) (p : Fin (m + 1)) (w : Fin (m + 1) → α) :
    f ∘ removeAt p w = removeAt p (f ∘ w) := by
  funext j; simp

private lemma insertAt_zero_succAbove_one {x : α} (w : Fin (m + 1) → α) (a : Fin (m + 1)) :
    insertAt 0 x w ((1 : Fin (m + 2)).succAbove a) = if a = 0 then x else w a := by
  rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨t, rfl⟩
  · simp only [↓reduceIte]
    have h0 : (1 : Fin (m + 2)).succAbove 0 = 0 := by simp
    rw [h0, insertAt_apply_same]
  · simp only [Fin.succ_ne_zero, ↓reduceIte]
    have hs : (1 : Fin (m + 2)).succAbove t.succ = t.succ.succ := by
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
    rw [hs, insertAt_apply_of_gt (Fin.succ_pos _)]; rfl

section InsertRunOrder

variable [LinearOrder α]

/-- Prepending `x` at index `0` to `w : Fin (m + 1) → α` with `x ≤ w 0` maps `runStartFinset`
via `Fin.succAboveOrderEmb 1`. -/
theorem runStartFinset_insertAt_zero_of_le {x : α} {w : Fin (m + 1) → α} (hx : x ≤ w 0) :
    runStartFinset (insertAt 0 x w) =
      (runStartFinset w).map (Fin.succAboveOrderEmb (1 : Fin (m + 2))).toEmbedding := by
  ext i
  simp only [mem_runStartFinset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Fin.succAboveOrderEmb_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · refine ⟨fun _ ↦ ⟨0, isRunStart_zero w, by simp⟩, fun _ ↦ isRunStart_zero _⟩
  · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨t, rfl⟩
    · constructor
      · intro h
        rw [isRunStart_succ_iff] at h
        have h0 : insertAt 0 x w (0 : Fin (m + 1)).castSucc = x := insertAt_apply_same 0 x w
        have h1 : insertAt 0 x w (0 : Fin (m + 1)).succ = w 0 :=
          insertAt_apply_of_gt (Fin.succ_pos 0) x w
        rw [h0, h1] at h
        exact False.elim (not_lt_of_ge hx h)
      · rintro ⟨a, _, ha⟩
        exact False.elim (Fin.succAbove_ne 1 a ha)
    · rw [isRunStart_succ_iff]
      have hs : insertAt 0 x w t.succ.succ = w t.succ :=
        insertAt_apply_of_gt (Fin.succ_pos _) x w
      have hc : insertAt 0 x w t.succ.castSucc = w t.castSucc :=
        insertAt_apply_of_gt (show (0 : Fin (m + 2)) < t.succ.castSucc by simp [Fin.lt_def]) x w
      rw [hs, hc, ← isRunStart_succ_iff]
      constructor
      · intro h
        refine ⟨t.succ, h, ?_⟩
        rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
      · rintro ⟨a, ha, hea⟩
        have hsucc : (1 : Fin (m + 2)).succAbove t.succ = t.succ.succ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])]
        have hat : a = t.succ := Fin.succAbove_right_injective (hea.trans hsucc.symm)
        rwa [← hat]

theorem runCount_insertAt_zero_of_le {x : α} {w : Fin (m + 1) → α} (hx : x ≤ w 0) :
    runCount (insertAt 0 x w) = runCount w := by
  rw [runCount_def, runStartFinset_insertAt_zero_of_le hx, Finset.card_map, ← runCount_def]

/-- If `w` is flattened and `x ≤ w 0`, then `insertAt 0 x w` is flattened. -/
theorem isFlattened_insertAt_zero_of_le {x : α} {w : Fin (m + 1) → α} (hx : x ≤ w 0)
    (hflat : IsFlattened w) : IsFlattened (insertAt 0 x w) := by
  intro a b ha hb hab
  have hmem_a : a ∈ runStartFinset (insertAt 0 x w) := mem_runStartFinset.mpr ha
  have hmem_b : b ∈ runStartFinset (insertAt 0 x w) := mem_runStartFinset.mpr hb
  rw [runStartFinset_insertAt_zero_of_le hx, Finset.mem_map] at hmem_a hmem_b
  obtain ⟨a', ha', rfl⟩ := hmem_a
  obtain ⟨b', hb', rfl⟩ := hmem_b
  change insertAt 0 x w ((1 : Fin (m + 2)).succAbove a') ≤
    insertAt 0 x w ((1 : Fin (m + 2)).succAbove b')
  have hle' : a' ≤ b' := (Fin.strictMono_succAbove (1 : Fin (m + 2))).le_iff_le.mp hab
  have hwle := hflat (mem_runStartFinset.mp ha') (mem_runStartFinset.mp hb') hle'
  rw [insertAt_zero_succAbove_one w a', insertAt_zero_succAbove_one w b']
  split_ifs with ha0 hb0 hb0
  · exact le_rfl
  · subst ha0; exact hx.trans hwle
  · subst hb0; exact False.elim (ha0 (Fin.le_zero_iff.mp hle'))
  · exact hwle

/-- Prepending a duplicate of the leading entry (`x = w 0`) preserves `IsFlattened` in both
directions. -/
theorem isFlattened_insertAt_zero_iff_of_eq {x : α} {w : Fin (m + 1) → α} (hx : x = w 0) :
    IsFlattened (insertAt 0 x w) ↔ IsFlattened w := by
  refine ⟨fun hflat a b ha hb hab ↦ ?_, isFlattened_insertAt_zero_of_le hx.le⟩
  have hmem_a : (1 : Fin (m + 2)).succAbove a ∈ runStartFinset (insertAt 0 x w) := by
    rw [runStartFinset_insertAt_zero_of_le hx.le]
    exact Finset.mem_map.mpr ⟨a, mem_runStartFinset.mpr ha, rfl⟩
  have hmem_b : (1 : Fin (m + 2)).succAbove b ∈ runStartFinset (insertAt 0 x w) := by
    rw [runStartFinset_insertAt_zero_of_le hx.le]
    exact Finset.mem_map.mpr ⟨b, mem_runStartFinset.mpr hb, rfl⟩
  have hle := hflat (mem_runStartFinset.mp hmem_a) (mem_runStartFinset.mp hmem_b)
    ((Fin.strictMono_succAbove (1 : Fin (m + 2))).monotone hab)
  rw [insertAt_zero_succAbove_one w a, insertAt_zero_succAbove_one w b] at hle
  split_ifs at hle with ha0 hb0 hb0
  · subst ha0 hb0; exact le_rfl
  · subst ha0; rwa [hx] at hle
  · subst hb0; exact False.elim (ha0 (Fin.le_zero_iff.mp hab))
  · exact hle

/-- Inserting a strictly maximal element `x` at position `p > 0` does not create a run start at `p`.
-/
theorem isRunStart_insertAt_of_gt {p : Fin (m + 1)} (hp : 0 < p.1) {x : α} {w : Fin m → α}
    (hx : ∀ j, w j < x) :
    ¬ IsRunStart (insertAt p x w) p := by
  have hp_ne : p ≠ 0 := fun h ↦ by subst h; exact Nat.lt_irrefl 0 hp
  obtain ⟨q, rfl⟩ := Fin.eq_succ_of_ne_zero hp_ne
  rw [isRunStart_succ_iff, insertAt_apply_same]
  rw [insertAt_apply_of_lt Fin.castSucc_lt_succ]
  exact not_lt_of_gt (hx _)

private lemma isRunStart_insertAt_succ_succAbove {q j : Fin m} {x : α} {w : Fin m → α}
    (hx : ∀ t, w t < x)
    (hend : q.1 + 1 = m ∨ ∃ h : q.1 + 1 < m, w ⟨q.1 + 1, h⟩ < w q) :
    IsRunStart (insertAt q.succ x w) (q.succ.succAbove j) ↔ IsRunStart w j := by
  by_cases hj0 : j.1 = 0
  · have hjz : (q.succ.succAbove j).1 = 0 := by
      rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp [hj0]))]
      exact hj0
    simp [isRunStart_iff, hj0, hjz]
  · have hjpos : 0 < j.1 := Nat.pos_of_ne_zero hj0
    by_cases hlt : j.1 ≤ q.1
    · have hsa : q.succ.succAbove j = j.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.mk_lt_mk.mpr (by simp; omega))
      rw [hsa, isRunStart_iff, isRunStart_iff]
      simp only [Fin.val_castSucc, hj0, false_or, hjpos, exists_true_left]
      have h1 : insertAt q.succ x w j.castSucc = w j := by
        rw [← hsa, insertAt_apply_succAbove]
      have h2 : insertAt q.succ x w ⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.castSucc.isLt⟩
          = w ⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.isLt⟩ :=
        insertAt_apply_of_lt (Fin.mk_lt_mk.mpr (by have := q.val_succ; omega)) x w
      rw [h1, h2]
    · have hgt : q.1 < j.1 := not_le.mp hlt
      have hsa : q.succ.succAbove j = j.succ :=
        Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr (by simp; omega))
      rw [hsa, isRunStart_succ_iff, isRunStart_iff]
      simp only [hj0, false_or, hjpos, exists_true_left]
      have h1 : insertAt q.succ x w j.succ = w j := by
        rw [← hsa, insertAt_apply_succAbove]
      rw [h1]
      by_cases heq : j.1 = q.1 + 1
      · have hprev_q : (⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.isLt⟩ : Fin m) = q :=
          Fin.ext (by dsimp only; omega)
        have hcs_q : j.castSucc = q.succ := Fin.ext (by simp; omega)
        rw [hcs_q, insertAt_apply_same, hprev_q]
        rcases hend with hlast | ⟨hqm, hwlt⟩
        · have := j.isLt; omega
        · have hj_eq : j = ⟨q.1 + 1, hqm⟩ := Fin.ext heq
          rw [hj_eq]
          exact ⟨fun _ ↦ hwlt, fun _ ↦ hx _⟩
      · have hgt2 : q.1 + 1 < j.1 := by omega
        have h2 : insertAt q.succ x w j.castSucc =
            w ⟨j.1 - 1, (Nat.sub_lt hjpos Nat.one_pos).trans j.isLt⟩ :=
          insertAt_apply_of_gt
            (Fin.mk_lt_mk.mpr (by have := q.val_succ; have := j.val_castSucc; omega)) x w
        rw [h2]

/-- When a strictly maximal element `x` is inserted right after index `q : Fin m` that ends a run
(either `q = Fin.last` or `w (q + 1) < w q`), `runStartFinset` maps via `q.succ.succAboveOrderEmb`,
preserving `runCount` and `IsFlattened`. -/
theorem runStartFinset_insertAt_succ_of_endRun {q : Fin m} {x : α} {w : Fin m → α}
    (hx : ∀ j, w j < x)
    (hend : q.1 + 1 = m ∨ ∃ h : q.1 + 1 < m, w ⟨q.1 + 1, h⟩ < w q) :
    runStartFinset (insertAt q.succ x w) =
      (runStartFinset w).map (Fin.succAboveOrderEmb q.succ).toEmbedding := by
  ext i
  simp only [mem_runStartFinset, Finset.mem_map, RelEmbedding.coe_toEmbedding,
    Fin.succAboveOrderEmb_apply]
  rcases Fin.eq_self_or_eq_succAbove q.succ i with rfl | ⟨j, rfl⟩
  · refine ⟨fun h ↦ False.elim (isRunStart_insertAt_of_gt (Nat.succ_pos q.1) hx h), ?_⟩
    rintro ⟨j, _, hj⟩
    exact False.elim (Fin.succAbove_ne q.succ j hj)
  · rw [isRunStart_insertAt_succ_succAbove hx hend]
    exact ⟨fun hj ↦ ⟨j, hj, rfl⟩, fun ⟨j', hj', heq⟩ ↦ Fin.succAbove_right_injective heq ▸ hj'⟩

theorem runCount_insertAt_succ_of_endRun {q : Fin m} {x : α} {w : Fin m → α}
    (hx : ∀ j, w j < x)
    (hend : q.1 + 1 = m ∨ ∃ h : q.1 + 1 < m, w ⟨q.1 + 1, h⟩ < w q) :
    runCount (insertAt q.succ x w) = runCount w := by
  rw [runCount_def, runStartFinset_insertAt_succ_of_endRun hx hend, Finset.card_map, ← runCount_def]

theorem isFlattened_insertAt_succ_of_endRun {q : Fin m} {x : α} {w : Fin m → α}
    (hx : ∀ j, w j < x)
    (hend : q.1 + 1 = m ∨ ∃ h : q.1 + 1 < m, w ⟨q.1 + 1, h⟩ < w q) :
    IsFlattened (insertAt q.succ x w) ↔ IsFlattened w := by
  constructor
  · intro hflat a b ha hb hab
    have ha' : q.succ.succAbove a ∈ runStartFinset (insertAt q.succ x w) := by
      rw [runStartFinset_insertAt_succ_of_endRun hx hend]
      exact Finset.mem_map.mpr ⟨a, mem_runStartFinset.mpr ha, rfl⟩
    have hb' : q.succ.succAbove b ∈ runStartFinset (insertAt q.succ x w) := by
      rw [runStartFinset_insertAt_succ_of_endRun hx hend]
      exact Finset.mem_map.mpr ⟨b, mem_runStartFinset.mpr hb, rfl⟩
    have hle := hflat (mem_runStartFinset.mp ha') (mem_runStartFinset.mp hb')
      ((Fin.strictMono_succAbove q.succ).monotone hab)
    simpa only [insertAt_apply_succAbove] using hle
  · intro hflat a b ha hb hab
    have ha' : a ∈ runStartFinset (insertAt q.succ x w) := mem_runStartFinset.mpr ha
    have hb' : b ∈ runStartFinset (insertAt q.succ x w) := mem_runStartFinset.mpr hb
    rw [runStartFinset_insertAt_succ_of_endRun hx hend, Finset.mem_map] at ha' hb'
    obtain ⟨a', ha'', rfl⟩ := ha'
    obtain ⟨b', hb'', rfl⟩ := hb'
    change insertAt q.succ x w (q.succ.succAbove a') ≤ insertAt q.succ x w (q.succ.succAbove b')
    rw [insertAt_apply_succAbove, insertAt_apply_succAbove]
    exact hflat (mem_runStartFinset.mp ha'') (mem_runStartFinset.mp hb'')
      ((Fin.strictMono_succAbove q.succ).le_iff_le.mp hab)

end InsertRunOrder

section ShiftNat

/-- Shift natural numbers strictly above `i` up by `1`, leaving `≤ i` unchanged. -/
def shiftAbove (i x : ℕ) : ℕ := if i < x then x + 1 else x

/-- Shift natural numbers strictly above `b` down by `1`, leaving `≤ b` unchanged. -/
def unshiftAbove (b x : ℕ) : ℕ := if b < x then x - 1 else x

theorem shiftAbove_def (i x : ℕ) : shiftAbove i x = if i < x then x + 1 else x := by rfl

theorem unshiftAbove_def (b x : ℕ) : unshiftAbove b x = if b < x then x - 1 else x := by rfl

@[grind =]
theorem shiftAbove_apply (i x : ℕ) : shiftAbove i x = if i < x then x + 1 else x := by rfl

@[grind =]
theorem unshiftAbove_apply (b x : ℕ) : unshiftAbove b x = if b < x then x - 1 else x := by rfl

theorem shiftAbove_strictMono (i : ℕ) : StrictMono (shiftAbove i) := fun _ _ hab ↦ by
  simp only [shiftAbove_apply]; split_ifs <;> omega

theorem shiftAbove_ne_succ (i x : ℕ) : shiftAbove i x ≠ i + 1 := by
  simp only [shiftAbove_apply]; split_ifs <;> omega

@[simp, grind =]
theorem unshiftAbove_shiftAbove (i x : ℕ) : unshiftAbove (i + 1) (shiftAbove i x) = x := by
  simp only [shiftAbove_apply, unshiftAbove_apply]; split_ifs <;> omega

theorem shiftAbove_unshiftAbove {i y : ℕ} (hy : y ≠ i + 1) :
    shiftAbove i (unshiftAbove (i + 1) y) = y := by
  simp only [shiftAbove_apply, unshiftAbove_apply]; split_ifs <;> omega

theorem unshiftAbove_strictMonoOn (b : ℕ) : StrictMonoOn (unshiftAbove b) {y : ℕ | y ≠ b} := by
  intro a ha c hc hac
  simp only [Set.mem_ofPred_eq] at ha hc
  simp only [unshiftAbove_apply]
  split_ifs <;> omega

@[simp, grind =]
theorem isRunStart_comp_shiftAbove {w : Fin m → ℕ} (i : ℕ) (j : Fin m) :
    IsRunStart (shiftAbove i ∘ w) j ↔ IsRunStart w j :=
  isRunStart_comp_strictMono (shiftAbove_strictMono i) w j

@[simp, grind =]
theorem runStartFinset_comp_shiftAbove {w : Fin m → ℕ} (i : ℕ) :
    runStartFinset (shiftAbove i ∘ w) = runStartFinset w :=
  runStartFinset_comp_strictMono (shiftAbove_strictMono i) w

@[simp, grind =]
theorem runCount_comp_shiftAbove {w : Fin m → ℕ} (i : ℕ) :
    runCount (shiftAbove i ∘ w) = runCount w :=
  runCount_comp_strictMono (shiftAbove_strictMono i) w

@[simp, grind =]
theorem runIndex_comp_shiftAbove {w : Fin m → ℕ} (i : ℕ) (j : Fin m) :
    runIndex (shiftAbove i ∘ w) j = runIndex w j :=
  runIndex_comp_strictMono (shiftAbove_strictMono i) w j

@[simp, grind =]
theorem isFlattened_comp_shiftAbove {w : Fin m → ℕ} (i : ℕ) :
    IsFlattened (shiftAbove i ∘ w) ↔ IsFlattened w :=
  isFlattened_comp_strictMono (shiftAbove_strictMono i) w

theorem isRunStart_comp_unshiftAbove {w : Fin m → ℕ} {b : ℕ} (hw : ∀ j, w j ≠ b) (j : Fin m) :
    IsRunStart (unshiftAbove b ∘ w) j ↔ IsRunStart w j :=
  isRunStart_comp_strictMonoOn ((unshiftAbove_strictMonoOn b).mono fun _ ⟨k, hk⟩ ↦ hk ▸ hw k) j

theorem runStartFinset_comp_unshiftAbove {w : Fin m → ℕ} {b : ℕ} (hw : ∀ j, w j ≠ b) :
    runStartFinset (unshiftAbove b ∘ w) = runStartFinset w :=
  runStartFinset_comp_strictMonoOn ((unshiftAbove_strictMonoOn b).mono fun _ ⟨k, hk⟩ ↦ hk ▸ hw k)

theorem runCount_comp_unshiftAbove {w : Fin m → ℕ} {b : ℕ} (hw : ∀ j, w j ≠ b) :
    runCount (unshiftAbove b ∘ w) = runCount w :=
  runCount_comp_strictMonoOn ((unshiftAbove_strictMonoOn b).mono fun _ ⟨k, hk⟩ ↦ hk ▸ hw k)

theorem runIndex_comp_unshiftAbove {w : Fin m → ℕ} {b : ℕ} (hw : ∀ j, w j ≠ b) (j : Fin m) :
    runIndex (unshiftAbove b ∘ w) j = runIndex w j :=
  runIndex_comp_strictMonoOn ((unshiftAbove_strictMonoOn b).mono fun _ ⟨k, hk⟩ ↦ hk ▸ hw k) j

theorem isFlattened_comp_unshiftAbove {w : Fin m → ℕ} {b : ℕ} (hw : ∀ j, w j ≠ b) :
    IsFlattened (unshiftAbove b ∘ w) ↔ IsFlattened w :=
  isFlattened_comp_strictMonoOn ((unshiftAbove_strictMonoOn b).mono fun _ ⟨k, hk⟩ ↦ hk ▸ hw k)

end ShiftNat

section AppendRuns

variable {a b : ℕ} [LinearOrder α]

theorem isRunStart_append_castAdd (u : Fin (a + 1) → α) (v : Fin (b + 1) → α) (i : Fin (a + 1)) :
    IsRunStart (Fin.append u v) (Fin.castAdd (b + 1) i) ↔ IsRunStart u i := by
  rw [isRunStart_iff, isRunStart_iff]
  refine or_congr Iff.rfl ⟨fun ⟨h, hlt⟩ ↦ ⟨h, ?_⟩, fun ⟨h, hlt⟩ ↦ ⟨h, ?_⟩⟩
  · have hprev : (⟨(Fin.castAdd (b + 1) i).1 - 1,
        (Nat.sub_lt h Nat.one_pos).trans (Fin.castAdd (b + 1) i).isLt⟩ :
        Fin (a + 1 + (b + 1))) = Fin.castAdd (b + 1) ⟨i.1 - 1,
        (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ := Fin.ext rfl
    rw [hprev, Fin.append_left, Fin.append_left] at hlt
    exact hlt
  · have hprev : (⟨(Fin.castAdd (b + 1) i).1 - 1,
        (Nat.sub_lt h Nat.one_pos).trans (Fin.castAdd (b + 1) i).isLt⟩ :
        Fin (a + 1 + (b + 1))) = Fin.castAdd (b + 1) ⟨i.1 - 1,
        (Nat.sub_lt h Nat.one_pos).trans i.isLt⟩ := Fin.ext rfl
    rw [hprev, Fin.append_left, Fin.append_left]
    exact hlt

theorem isRunStart_append_natAdd_zero (u : Fin (a + 1) → α) (v : Fin (b + 1) → α) :
    IsRunStart (Fin.append u v) (Fin.natAdd (a + 1) 0) ↔ v 0 < u (Fin.last a) := by
  let q : Fin (a + 1 + b) := ⟨a, by omega⟩
  have hsucc : Fin.natAdd (a + 1) (0 : Fin (b + 1)) = q.succ := Fin.ext (by simp [q])
  have hcs : q.castSucc = Fin.castAdd (b + 1) (Fin.last a) := Fin.ext (by simp [q])
  rw [hsucc, isRunStart_succ_iff, ← hsucc, hcs, Fin.append_right, Fin.append_left]

theorem isRunStart_append_natAdd_succ (u : Fin (a + 1) → α) (v : Fin (b + 1) → α) (j : Fin b) :
    IsRunStart (Fin.append u v) (Fin.natAdd (a + 1) j.succ) ↔ IsRunStart v j.succ := by
  let q : Fin (a + 1 + b) := ⟨a + 1 + j.1, by have := j.isLt; omega⟩
  have hsucc : Fin.natAdd (a + 1) j.succ = q.succ := Fin.ext (by simp [q]; omega)
  have hcs : q.castSucc = Fin.natAdd (a + 1) j.castSucc := Fin.ext (by simp [q])
  rw [hsucc, isRunStart_succ_iff, isRunStart_succ_iff, ← hsucc, hcs, Fin.append_right,
    Fin.append_right]

theorem runStartFinset_append_of_lt {u : Fin (a + 1) → α} {v : Fin (b + 1) → α}
    (hlt : v 0 < u (Fin.last a)) :
    runStartFinset (Fin.append u v) =
      (runStartFinset u).map (Fin.castAddEmb (b + 1)) ∪
        (runStartFinset v).map (Fin.natAddEmb (a + 1)) := by
  ext i
  simp only [mem_runStartFinset, Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply,
    Fin.natAddEmb_apply]
  cases i using Fin.addCases with
  | left j =>
    constructor
    · intro h
      exact Or.inl ⟨j, (isRunStart_append_castAdd u v j).mp h, rfl⟩
    · rintro (⟨j', hj', heq⟩ | ⟨k, _, heq⟩)
      · have hj'eq : j' = j := Fin.ext (by simpa using congrArg Fin.val heq)
        rw [hj'eq] at hj'
        exact (isRunStart_append_castAdd u v j).mpr hj'
      · exact False.elim (by have := congrArg Fin.val heq; simp at this; omega)
  | right k =>
    constructor
    · intro h
      refine Or.inr ⟨k, ?_, rfl⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨t, rfl⟩
      · exact isRunStart_zero v
      · exact (isRunStart_append_natAdd_succ u v t).mp h
    · rintro (⟨j, _, heq⟩ | ⟨k', hk', heq⟩)
      · exact False.elim (by have := congrArg Fin.val heq; simp at this; omega)
      · have hk'eq : k' = k := Fin.ext (by simpa using congrArg Fin.val heq)
        rw [hk'eq] at hk'
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨t, rfl⟩
        · exact (isRunStart_append_natAdd_zero u v).mpr hlt
        · exact (isRunStart_append_natAdd_succ u v t).mpr hk'

theorem runCount_append_of_lt {u : Fin (a + 1) → α} {v : Fin (b + 1) → α}
    (hlt : v 0 < u (Fin.last a)) :
    runCount (Fin.append u v) = runCount u + runCount v := by
  rw [runCount_def, runStartFinset_append_of_lt hlt, Finset.card_union_of_disjoint]
  · simp [runCount_def]
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx₁
    obtain ⟨k, _, heq⟩ := Finset.mem_map.mp hx₂
    have := congrArg Fin.val heq; simp at this; omega

theorem isFlattened_append_of_monotone {u : Fin (a + 1) → α} {v : Fin (b + 1) → α}
    (hu : Monotone u) (huv : u 0 ≤ v 0) (hlt : v 0 < u (Fin.last a)) (hv : IsFlattened v) :
    IsFlattened (Fin.append u v) := by
  intro i j hi hj hij
  have hi' : i ∈ runStartFinset (Fin.append u v) := mem_runStartFinset.mpr hi
  have hj' : j ∈ runStartFinset (Fin.append u v) := mem_runStartFinset.mpr hj
  rw [runStartFinset_append_of_lt hlt, Finset.mem_union] at hi' hj'
  have hrun_u : runStartFinset u = {0} := by
    rw [← runCount_eq_one_iff_monotone (Nat.succ_pos a)] at hu
    have h0 : (0 : Fin (a + 1)) ∈ runStartFinset u := mem_runStartFinset.mpr (isRunStart_zero u)
    exact (Finset.card_eq_one.mp hu).elim fun x hx ↦ by
      rw [hx] at h0 ⊢; rw [Finset.mem_singleton.mp h0]
  rcases hi' with hi' | hi' <;> rcases hj' with hj' | hj'
  · obtain ⟨i', hi'', rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j', hj'', rfl⟩ := Finset.mem_map.mp hj'
    rw [hrun_u, Finset.mem_singleton] at hi'' hj''
    subst hi'' hj''; exact le_rfl
  · obtain ⟨i', hi'', rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j', hj'', rfl⟩ := Finset.mem_map.mp hj'
    rw [hrun_u, Finset.mem_singleton] at hi''
    subst hi''
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.append_left, Fin.append_right]
    exact huv.trans (hv (isRunStart_zero v) (mem_runStartFinset.mp hj'') (Fin.zero_le _))
  · obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j', _, rfl⟩ := Finset.mem_map.mp hj'
    simp only [Fin.castAddEmb_apply, Fin.natAddEmb_apply, Fin.le_def, Fin.val_natAdd,
      Fin.val_castAdd] at hij
    exact False.elim (by omega)
  · obtain ⟨i', hi'', rfl⟩ := Finset.mem_map.mp hi'
    obtain ⟨j', hj'', rfl⟩ := Finset.mem_map.mp hj'
    simp only [Fin.natAddEmb_apply, Fin.append_right] at hij ⊢
    exact hv (mem_runStartFinset.mp hi'') (mem_runStartFinset.mp hj'')
      (Fin.le_def.mpr (by have := Fin.le_def.mp hij; simp at this; omega))

theorem isFlattened_right_of_append_of_lt {u : Fin (a + 1) → α} {v : Fin (b + 1) → α}
    (hlt : v 0 < u (Fin.last a)) (hflat : IsFlattened (Fin.append u v)) :
    IsFlattened v := by
  intro i j hi hj hij
  have hi' : Fin.natAdd (a + 1) i ∈ runStartFinset (Fin.append u v) := by
    rw [runStartFinset_append_of_lt hlt]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨i, mem_runStartFinset.mpr hi, rfl⟩)
  have hj' : Fin.natAdd (a + 1) j ∈ runStartFinset (Fin.append u v) := by
    rw [runStartFinset_append_of_lt hlt]
    exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨j, mem_runStartFinset.mpr hj, rfl⟩)
  have hle := hflat (mem_runStartFinset.mp hi') (mem_runStartFinset.mp hj')
    (Fin.le_def.mpr (by simp [Fin.le_def.mp hij]))
  simpa only [Fin.append_right] using hle

end AppendRuns

end WordOps

end

end Papers.arxiv_2210_14206
