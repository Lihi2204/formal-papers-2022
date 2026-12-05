module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyang Lu, Yiwei Zhang,
   "t-Deletion-s-Insertion-Burst Correcting Codes", arXiv:2201.10259,
   https://arxiv.org/abs/2201.10259, DOI: https://doi.org/10.1109/tit.2023.3289055. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10259.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Construction 4, Odd/Even Error-Type Classification, and Run-Syndrome Splicing

Formalization of Construction 4 (`c31Code`), odd/even weight parity syndromes `deltaOdd` and
`deltaEven`, Lemma 5 (`lem:oddeven`), and reusable parity-sum, run-count, and
`runSyndrome (prependZero x)` splicing lemmas for `(3, 1)`-burst codes under standard Lean axioms.

* `oddPosSum`, `evenPosSum`, `deltaOdd`, `deltaEven`: bit sums at $1$-indexed odd (`k.1 % 2 = 0`)
  and even (`k.1 % 2 = 1`) coordinates and modulo-$4$ differences.
* `c31Code`, `c31Code_subset_levenshteinTwoBurstCode`: Construction 4 (`C_{3,1}(n; a, b, c, d)`)
  and containment in Levenshtein's 2-burst-deletion code (`2 * n ∣ 4 * n`).
* `ThreeOneErrorKind`, `classifyThreeOneBurst`, `deltaPairSet`,
  `deltaPair_mem_deltaPairSet_of_burstEdit`, `threeOneErrorKind_eq_of_burstEdit_eq`: the five
  `(3, 1)`-burst error kinds and unique identification from `(deltaOdd, deltaEven)` (Lemma 5).
* `burstEdit_three_one_splice`, `even_sub_of_splice_of_pattern`, `runCount_burstEdit_three_one_*`,
  `runCount_ofFn_mod_two`, `prependZeroBit`, `prependZeroRunIdx`,
  `runSyndrome_prependZero_sub_eq`: splicing, parity exclusion, run-count, and alignment lemmas.

Source (`main.tex`, `arXiv:2201.10259`): Section 6
(, `main.tex:688-722`), Construction 4 and Lemma 5.
Errata: none; defining `oddPosSum`/`evenPosSum` by `k.1 % 2` avoids `2 ∣ n` and matches the
paper's sums for even `n`.
-/

public section

namespace Papers.arxiv_2201_10259

open InformationTheory.Coding

/-! ### Internal `(3, 1)`-burst coordinate and interval helpers -/

private lemma be31_lt {n : ℕ} (u : Fin n → ZMod 2) {i k : ℕ} (hi : i + 3 ≤ n) (y : ZMod 2)
    (hk : k < i) : burstEdit (t := 3) u i ![y] ⟨k, by omega⟩ = u ⟨k, by omega⟩ :=
  burstEdit_apply_lt u i ![y] hi (by simpa using hk)

private lemma be31_mid {n : ℕ} (u : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 ≤ n) (y : ZMod 2) :
    burstEdit (t := 3) u i ![y] ⟨i, by omega⟩ = y := by
  rw [burstEdit_apply_mid u i ![y] hi le_rfl (by dsimp; omega),
    Subsingleton.elim (⟨_, _⟩ : Fin 1) 0, Matrix.cons_val_zero]

private lemma be31_ge {n : ℕ} (u : Fin n → ZMod 2) {i k : ℕ} (hi : i + 3 ≤ n) (y : ZMod 2)
    (hik : i + 1 ≤ k) (hk : k < n - 3 + 1) :
    burstEdit (t := 3) u i ![y] ⟨k, hk⟩ = u ⟨k + 2, by omega⟩ := by
  rw [burstEdit_apply_ge u i ![y] hi (by simpa using hik)]; congr 1

private lemma sum_Ico_two {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ k ∈ Finset.Ico a (a + 2), f k = f a + f (a + 1) := by
  rw [show a + 2 = a + 1 + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    Nat.Ico_succ_singleton, Finset.sum_singleton]

private lemma sum_Ico_three {M : Type*} [AddCommMonoid M] (f : ℕ → M) (a : ℕ) :
    ∑ k ∈ Finset.Ico a (a + 3), f k = f a + f (a + 1) + f (a + 2) := by
  rw [show a + 3 = a + 2 + 1 by omega, Finset.sum_Ico_succ_top (by omega), sum_Ico_two]

private lemma sum_Ico_shift {M : Type*} [AddCommMonoid M] (f g : ℕ → M) (a b d : ℕ)
    (h : ∀ k, a ≤ k → k < b → f (k + d) = g k) :
    ∑ k ∈ Finset.Ico (a + d) (b + d), f k = ∑ k ∈ Finset.Ico a b, g k :=
  Finset.sum_bij (fun k _ ↦ k - d) (fun k hk ↦ by simp at hk ⊢; omega)
    (fun k₁ hk₁ k₂ hk₂ _ ↦ by simp at hk₁ hk₂; omega)
    (fun k hk ↦ by simp at hk; exact ⟨k + d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
    fun k hk ↦ by
      simp only [Finset.mem_Ico] at hk
      simpa [Nat.sub_add_cancel (by omega : d ≤ k)] using h (k - d) (by omega) (by omega)

private lemma sum_range_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) {a b n : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) :
    ∑ k ∈ Finset.range n, f k = (∑ k ∈ Finset.range a, f k) +
      (∑ k ∈ Finset.Ico a b, f k) + ∑ k ∈ Finset.Ico b n, f k := by
  rw [← Finset.sum_range_add_sum_Ico _ (hab.trans hbn), ← Finset.sum_Ico_consecutive _ hab hbn]
  ac_rfl

private lemma sum_range_splice31 {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {i j n : ℕ} (hij : i < j) (hj : j + 3 ≤ n) :
    ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range i, f k) + (f i + f (i + 1) + f (i + 2)) +
        (∑ k ∈ Finset.Ico (i + 3) (j + 2), f k) + f (j + 2) +
        ∑ k ∈ Finset.Ico (j + 3) n, f k := by
  rw [sum_range_split f (by omega : i ≤ i + 3) (by omega), sum_Ico_three,
    ← Finset.sum_Ico_consecutive f (by omega : i + 3 ≤ j + 2) (by omega),
    ← Finset.sum_Ico_consecutive f (by omega : j + 2 ≤ j + 3) hj,
    Nat.Ico_succ_singleton, Finset.sum_singleton]; ac_rfl

private lemma sum_range_splice13 {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {i j n : ℕ} (hij : i < j) (hj : j + 3 ≤ n) :
    ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range i, f k) + f i + (∑ k ∈ Finset.Ico (i + 1) j, f k) +
        (f j + f (j + 1) + f (j + 2)) + ∑ k ∈ Finset.Ico (j + 3) n, f k := by
  rw [sum_range_split f (by omega : i ≤ i + 1) (by omega), Nat.Ico_succ_singleton,
    Finset.sum_singleton, ← Finset.sum_Ico_consecutive f (by omega : i + 1 ≤ j) (by omega),
    ← Finset.sum_Ico_consecutive f (by omega : j ≤ j + 3) hj, sum_Ico_three]; ac_rfl

/-! ### Odd and even position weight sums and modulo-4 differences -/

/-- Sum of `(x k).val` over 0-indexed even coordinates (`k.1 % 2 = 0`), corresponding to the
1-indexed odd positions $x_1, x_3, \dots$. -/
def oddPosSum {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ k : Fin n, if k.1 % 2 = 0 then (x k).val else 0

theorem oddPosSum_def {n : ℕ} (x : Fin n → ZMod 2) :
    oddPosSum x = ∑ k : Fin n, if k.1 % 2 = 0 then (x k).val else 0 := by unfold oddPosSum; rfl

/-- Sum of `(x k).val` over 0-indexed odd coordinates (`k.1 % 2 = 1`), corresponding to the
1-indexed even positions $x_2, x_4, \dots$. -/
def evenPosSum {n : ℕ} (x : Fin n → ZMod 2) : ℕ :=
  ∑ k : Fin n, if k.1 % 2 = 1 then (x k).val else 0

theorem evenPosSum_def {n : ℕ} (x : Fin n → ZMod 2) :
    evenPosSum x = ∑ k : Fin n, if k.1 % 2 = 1 then (x k).val else 0 := by
  unfold evenPosSum; rfl

@[simp]
theorem oddPosSum_comp_finCongr {n m : ℕ} (h : m = n) (x : Fin n → ZMod 2) :
    oddPosSum (x ∘ finCongr h) = oddPosSum x := by
  rw [oddPosSum_def, oddPosSum_def]; exact Fintype.sum_equiv (finCongr h) _ _ fun k ↦ by simp

@[simp]
theorem evenPosSum_comp_finCongr {n m : ℕ} (h : m = n) (x : Fin n → ZMod 2) :
    evenPosSum (x ∘ finCongr h) = evenPosSum x := by
  rw [evenPosSum_def, evenPosSum_def]; exact Fintype.sum_equiv (finCongr h) _ _ fun k ↦ by simp

/-- Modulo-4 difference of odd-position (0-indexed even) sums between `u` and `u'`. -/
def deltaOdd {n m : ℕ} (u : Fin n → ZMod 2) (u' : Fin m → ZMod 2) : ZMod 4 :=
  (oddPosSum u : ZMod 4) - (oddPosSum u' : ZMod 4)

theorem deltaOdd_def {n m : ℕ} (u : Fin n → ZMod 2) (u' : Fin m → ZMod 2) :
    deltaOdd u u' = (oddPosSum u : ZMod 4) - (oddPosSum u' : ZMod 4) := by unfold deltaOdd; rfl

/-- Modulo-4 difference of even-position (0-indexed odd) sums between `u` and `u'`. -/
def deltaEven {n m : ℕ} (u : Fin n → ZMod 2) (u' : Fin m → ZMod 2) : ZMod 4 :=
  (evenPosSum u : ZMod 4) - (evenPosSum u' : ZMod 4)

theorem deltaEven_def {n m : ℕ} (u : Fin n → ZMod 2) (u' : Fin m → ZMod 2) :
    deltaEven u u' = (evenPosSum u : ZMod 4) - (evenPosSum u' : ZMod 4) := by
  unfold deltaEven; rfl

@[simp]
theorem deltaOdd_comp_finCongr {n m k : ℕ} (h : k = m)
    (u : Fin n → ZMod 2) (u' : Fin m → ZMod 2) :
    deltaOdd u (u' ∘ finCongr h) = deltaOdd u u' := by
  rw [deltaOdd_def, deltaOdd_def, oddPosSum_comp_finCongr]

@[simp]
theorem deltaEven_comp_finCongr {n m k : ℕ} (h : k = m)
    (u : Fin n → ZMod 2) (u' : Fin m → ZMod 2) :
    deltaEven u (u' ∘ finCongr h) = deltaEven u u' := by
  rw [deltaEven_def, deltaEven_def, evenPosSum_comp_finCongr]

private def predBitVal {n : ℕ} (r : ℕ) (x : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  if hk : k < n then if k % 2 = r then (x ⟨k, hk⟩).val else 0 else 0

private lemma predBitVal_lt {n : ℕ} (r : ℕ) (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    predBitVal r x k = if k % 2 = r then (x ⟨k, hk⟩).val else 0 := by simp [predBitVal, hk]

private lemma sum_pred_eq_range_z4 {n : ℕ} (r : ℕ) (x : Fin n → ZMod 2) :
    ((∑ k : Fin n, if k.1 % 2 = r then (x k).val else 0 : ℕ) : ZMod 4) =
      ∑ k ∈ Finset.range n, (predBitVal r x k : ZMod 4) := by
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (predBitVal r x k : ZMod 4)), ← Nat.cast_sum]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by rw [predBitVal_lt r x k.isLt]

private lemma predBitVal_Ico_eq {n₁ n₂ : ℕ} (r : ℕ) (x₁ : Fin n₁ → ZMod 2)
    (x₂ : Fin n₂ → ZMod 2) {a b : ℕ} (hb₁ : b ≤ n₁) (hb₂ : b ≤ n₂)
    (h : ∀ (k : ℕ) (_ : a ≤ k) (_ : k < b), x₁ ⟨k, by omega⟩ = x₂ ⟨k, by omega⟩) :
    ∑ k ∈ Finset.Ico a b, (predBitVal r x₁ k : ZMod 4) =
      ∑ k ∈ Finset.Ico a b, (predBitVal r x₂ k : ZMod 4) :=
  Finset.sum_congr rfl fun k hk ↦ by
    rcases Finset.mem_Ico.mp hk with ⟨hak, hkb⟩
    rw [predBitVal_lt r x₁ (by omega), predBitVal_lt r x₂ (by omega), h k hak hkb]

private lemma delta_burstEdit_mod4 {n r : ℕ} (hr : r < 2) (u : Fin n → ZMod 2)
    {i : ℕ} (hi : i + 3 ≤ n) (y : ZMod 2) :
    ((∑ k : Fin n, if k.1 % 2 = r then (u k).val else 0 : ℕ) : ZMod 4) -
      ((∑ k : Fin (n - 3 + 1),
        if k.1 % 2 = r then (burstEdit (t := 3) u i ![y] k).val else 0 : ℕ) : ZMod 4) =
      if i % 2 = r then
        ((u ⟨i, by omega⟩).val : ZMod 4) + ((u ⟨i + 2, by omega⟩).val : ZMod 4) - (y.val : ZMod 4)
      else ((u ⟨i + 1, by omega⟩).val : ZMod 4) := by
  rw [sum_pred_eq_range_z4 r u, sum_pred_eq_range_z4 r (burstEdit (t := 3) u i ![y]),
    sum_range_split (fun k ↦ (predBitVal r u k : ZMod 4)) (by omega : i ≤ i + 3) hi,
    sum_Ico_three,
    sum_range_split _ (by omega : i ≤ i + 1) (by omega : i + 1 ≤ n - 3 + 1),
    Nat.Ico_succ_singleton, Finset.sum_singleton, ← Nat.Ico_zero_eq_range,
    predBitVal_Ico_eq r u (burstEdit (t := 3) u i ![y]) (by omega) (by omega)
      (fun k _ hk ↦ (be31_lt u hi y hk).symm),
    congrArg₂ Finset.Ico (by omega : i + 3 = i + 1 + 2) (by omega : n = n - 3 + 1 + 2),
    sum_Ico_shift (fun k ↦ (predBitVal r u k : ZMod 4))
      (fun k ↦ (predBitVal r (burstEdit (t := 3) u i ![y]) k : ZMod 4)) (i + 1) (n - 3 + 1) 2
      (fun k hk1 hk2 ↦ by
        rw [predBitVal_lt r u (by omega), predBitVal_lt r _ (by omega)]
        simp only [Nat.add_mod_right, be31_ge u hi y hk1 hk2]),
    predBitVal_lt r (burstEdit (t := 3) u i ![y]) (by omega), be31_mid u hi y,
    predBitVal_lt r u (by omega), predBitVal_lt r u (by omega), predBitVal_lt r u (by omega)]
  by_cases hir : i % 2 = r <;> simp [hir, show (i + 1) % 2 = r ↔ i % 2 ≠ r by omega]

/-- Modulo-4 change in `oddPosSum` under a `(3, 1)`-burst `u ↦ burstEdit u i ![y]`. -/
theorem deltaOdd_burstEdit_three_one {n : ℕ} (u : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 ≤ n)
    (y : ZMod 2) :
    deltaOdd u (burstEdit (t := 3) u i ![y]) =
      if i % 2 = 0 then
        ((u ⟨i, by omega⟩).val : ZMod 4) + ((u ⟨i + 2, by omega⟩).val : ZMod 4) - (y.val : ZMod 4)
      else ((u ⟨i + 1, by omega⟩).val : ZMod 4) := by
  rw [deltaOdd_def, oddPosSum_def, oddPosSum_def]; exact delta_burstEdit_mod4 (by omega) u hi y

/-- Modulo-4 change in `evenPosSum` under a `(3, 1)`-burst `u ↦ burstEdit u i ![y]`. -/
theorem deltaEven_burstEdit_three_one {n : ℕ} (u : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 ≤ n)
    (y : ZMod 2) :
    deltaEven u (burstEdit (t := 3) u i ![y]) =
      if i % 2 = 1 then
        ((u ⟨i, by omega⟩).val : ZMod 4) + ((u ⟨i + 2, by omega⟩).val : ZMod 4) - (y.val : ZMod 4)
      else ((u ⟨i + 1, by omega⟩).val : ZMod 4) := by
  rw [deltaEven_def, evenPosSum_def, evenPosSum_def]; exact delta_burstEdit_mod4 (by omega) u hi y

private lemma deltaMod4_of_splice {n : ℕ} (r : ℕ) (x y : Fin n → ZMod 2) {i j : ℕ}
    (hij : i < j) (hj : j + 3 ≤ n)
    (hpref : ∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩)
    (hmid : ∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩)
    (hsuf : ∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    ((∑ k : Fin n, if k.1 % 2 = r then (x k).val else 0 : ℕ) : ZMod 4) -
      ((∑ k : Fin n, if k.1 % 2 = r then (y k).val else 0 : ℕ) : ZMod 4) =
      ((if i % 2 = r then ((x ⟨i, by omega⟩).val : ZMod 4) else 0) +
       (if (i + 1) % 2 = r then ((x ⟨i + 1, by omega⟩).val : ZMod 4) else 0) +
       (if (i + 2) % 2 = r then ((x ⟨i + 2, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 2) % 2 = r then ((x ⟨j + 2, by omega⟩).val : ZMod 4) else 0)) -
      ((if i % 2 = r then ((y ⟨i, by omega⟩).val : ZMod 4) else 0) +
       (if j % 2 = r then ((y ⟨j, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 1) % 2 = r then ((y ⟨j + 1, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 2) % 2 = r then ((y ⟨j + 2, by omega⟩).val : ZMod 4) else 0)) := by
  rw [sum_pred_eq_range_z4 r x, sum_pred_eq_range_z4 r y,
    sum_range_splice31 (fun k ↦ (predBitVal r x k : ZMod 4)) hij hj,
    sum_range_splice13 (fun k ↦ (predBitVal r y k : ZMod 4)) hij hj,
    ← Nat.Ico_zero_eq_range,
    predBitVal_Ico_eq r x y (by omega) (by omega) (fun k _ hk ↦ hpref k hk),
    show i + 3 = (i + 1) + 2 by omega,
    sum_Ico_shift (fun k ↦ (predBitVal r x k : ZMod 4))
      (fun k ↦ (predBitVal r y k : ZMod 4)) (i + 1) j 2 (fun k hk1 hk2 ↦ by
        rw [predBitVal_lt r x (by omega), predBitVal_lt r y (by omega)]
        simp only [Nat.add_mod_right, hmid k hk1 hk2]),
    predBitVal_Ico_eq r x y le_rfl le_rfl hsuf,
    predBitVal_lt r x (by omega), predBitVal_lt r x (by omega),
    predBitVal_lt r x (by omega), predBitVal_lt r x (by omega), predBitVal_lt r y (by omega),
    predBitVal_lt r y (by omega), predBitVal_lt r y (by omega), predBitVal_lt r y (by omega)]
  simp only [Nat.cast_ite, Nat.cast_zero]; ring

/-- Modulo-4 difference of `oddPosSum` for two words agreeing outside windows at `i < j`. -/
theorem deltaOdd_of_splice {n : ℕ} (x y : Fin n → ZMod 2) {i j : ℕ}
    (hij : i < j) (hj : j + 3 ≤ n)
    (hpref : ∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩)
    (hmid : ∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩)
    (hsuf : ∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    deltaOdd x y =
      ((if i % 2 = 0 then ((x ⟨i, by omega⟩).val : ZMod 4) else 0) +
       (if (i + 1) % 2 = 0 then ((x ⟨i + 1, by omega⟩).val : ZMod 4) else 0) +
       (if (i + 2) % 2 = 0 then ((x ⟨i + 2, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 2) % 2 = 0 then ((x ⟨j + 2, by omega⟩).val : ZMod 4) else 0)) -
      ((if i % 2 = 0 then ((y ⟨i, by omega⟩).val : ZMod 4) else 0) +
       (if j % 2 = 0 then ((y ⟨j, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 1) % 2 = 0 then ((y ⟨j + 1, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 2) % 2 = 0 then ((y ⟨j + 2, by omega⟩).val : ZMod 4) else 0)) := by
  rw [deltaOdd_def, oddPosSum_def, oddPosSum_def]
  exact deltaMod4_of_splice 0 x y hij hj hpref hmid hsuf

/-- Modulo-4 difference of `evenPosSum` for two words agreeing outside windows at `i < j`. -/
theorem deltaEven_of_splice {n : ℕ} (x y : Fin n → ZMod 2) {i j : ℕ}
    (hij : i < j) (hj : j + 3 ≤ n)
    (hpref : ∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩)
    (hmid : ∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩)
    (hsuf : ∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    deltaEven x y =
      ((if i % 2 = 1 then ((x ⟨i, by omega⟩).val : ZMod 4) else 0) +
       (if (i + 1) % 2 = 1 then ((x ⟨i + 1, by omega⟩).val : ZMod 4) else 0) +
       (if (i + 2) % 2 = 1 then ((x ⟨i + 2, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 2) % 2 = 1 then ((x ⟨j + 2, by omega⟩).val : ZMod 4) else 0)) -
      ((if i % 2 = 1 then ((y ⟨i, by omega⟩).val : ZMod 4) else 0) +
       (if j % 2 = 1 then ((y ⟨j, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 1) % 2 = 1 then ((y ⟨j + 1, by omega⟩).val : ZMod 4) else 0) +
       (if (j + 2) % 2 = 1 then ((y ⟨j + 2, by omega⟩).val : ZMod 4) else 0)) := by
  rw [deltaEven_def, evenPosSum_def, evenPosSum_def]
  exact deltaMod4_of_splice 1 x y hij hj hpref hmid hsuf

/-! ### Construction 4: the `(3, 1)`-burst correcting code `c31Code` -/

/-- Construction 4: the `(3, 1)`-burst correcting code $\mathcal{C}_{3,1}(n; a, b, c, d)$ with
run-syndrome residue `a : ZMod (4 * n)`, odd/even coordinate sum residues `b, c : ZMod 4`, and
run-count residue `d : ZMod 5`. -/
def c31Code (n : ℕ) (a : ZMod (4 * n)) (b c : ZMod 4) (d : ZMod 5) :
    Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun x ↦
    (runSyndrome (prependZero x) : ZMod (4 * n)) = a ∧ (oddPosSum x : ZMod 4) = b ∧
      (evenPosSum x : ZMod 4) = c ∧ ((List.ofFn x).runCount : ZMod 5) = d

theorem c31Code_def (n : ℕ) (a : ZMod (4 * n)) (b c : ZMod 4) (d : ZMod 5) :
    c31Code n a b c d = Finset.univ.filter fun x ↦
      (runSyndrome (prependZero x) : ZMod (4 * n)) = a ∧ (oddPosSum x : ZMod 4) = b ∧
        (evenPosSum x : ZMod 4) = c ∧ ((List.ofFn x).runCount : ZMod 5) = d := by
  unfold c31Code; rfl

@[simp, grind =]
theorem mem_c31Code_iff {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4} {d : ZMod 5}
    {x : Fin n → ZMod 2} :
    x ∈ c31Code n a b c d ↔
      (runSyndrome (prependZero x) : ZMod (4 * n)) = a ∧ (oddPosSum x : ZMod 4) = b ∧
        (evenPosSum x : ZMod 4) = c ∧ ((List.ofFn x).runCount : ZMod 5) = d := by
  rw [c31Code_def, Finset.mem_filter]; simp

/-- Since `2 * n ∣ 4 * n`, every codeword of `c31Code n a b c d` lies in Levenshtein's
2-burst-deletion code `levenshteinTwoBurstCode n (ZMod.cast a)`. -/
theorem c31Code_subset_levenshteinTwoBurstCode {n : ℕ} {a : ZMod (4 * n)}
    {b c : ZMod 4} {d : ZMod 5} {x : Fin n → ZMod 2} (hx : x ∈ c31Code n a b c d) :
    x ∈ levenshteinTwoBurstCode n (ZMod.cast a) := by
  rw [mem_c31Code_iff] at hx; rw [mem_levenshteinTwoBurstCode_iff]
  have hcast := congrArg (ZMod.cast : ZMod (4 * n) → ZMod (2 * n)) hx.1
  rwa [ZMod.cast_natCast ⟨2, by ring⟩] at hcast

/-! ### `(3, 1)`-burst error classification and Lemma 5 -/

/-- The five classes of `(3, 1)`-burst errors: 2-burst deletions (`y = u[i]` or `y = u[i+2]`),
and the four non-deletion patterns `000 → 1`, `010 → 1`, `111 → 0`, `101 → 0`. -/
inductive ThreeOneErrorKind : Type
  | twoBurstDel | p000_1 | p010_1 | p111_0 | p101_0
  deriving DecidableEq, Repr

/-- Classify a local `(3, 1)`-burst replacement `(u₀, u₁, u₂) ↦ y` into one of the five
`ThreeOneErrorKind` classes. -/
def classifyThreeOneBurst (u₀ u₁ u₂ y : ZMod 2) : ThreeOneErrorKind :=
  if y = u₀ ∨ y = u₂ then .twoBurstDel
  else if u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ y = 1 then .p000_1
  else if u₀ = 0 ∧ u₁ = 1 ∧ u₂ = 0 ∧ y = 1 then .p010_1
  else if u₀ = 1 ∧ u₁ = 1 ∧ u₂ = 1 ∧ y = 0 then .p111_0
  else .p101_0

theorem classifyThreeOneBurst_def (u₀ u₁ u₂ y : ZMod 2) :
    classifyThreeOneBurst u₀ u₁ u₂ y =
      if y = u₀ ∨ y = u₂ then .twoBurstDel
      else if u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ y = 1 then .p000_1
      else if u₀ = 0 ∧ u₁ = 1 ∧ u₂ = 0 ∧ y = 1 then .p010_1
      else if u₀ = 1 ∧ u₁ = 1 ∧ u₂ = 1 ∧ y = 0 then .p111_0
      else .p101_0 := by unfold classifyThreeOneBurst; rfl

theorem classifyThreeOneBurst_twoBurstDel_iff (u₀ u₁ u₂ y : ZMod 2) :
    classifyThreeOneBurst u₀ u₁ u₂ y = .twoBurstDel ↔ y = u₀ ∨ y = u₂ := by
  rw [classifyThreeOneBurst_def]; revert u₀ u₁ u₂ y; decide

theorem classifyThreeOneBurst_p000_1_iff (u₀ u₁ u₂ y : ZMod 2) :
    classifyThreeOneBurst u₀ u₁ u₂ y = .p000_1 ↔ u₀ = 0 ∧ u₁ = 0 ∧ u₂ = 0 ∧ y = 1 := by
  rw [classifyThreeOneBurst_def]; revert u₀ u₁ u₂ y; decide

theorem classifyThreeOneBurst_p010_1_iff (u₀ u₁ u₂ y : ZMod 2) :
    classifyThreeOneBurst u₀ u₁ u₂ y = .p010_1 ↔ u₀ = 0 ∧ u₁ = 1 ∧ u₂ = 0 ∧ y = 1 := by
  rw [classifyThreeOneBurst_def]; revert u₀ u₁ u₂ y; decide

theorem classifyThreeOneBurst_p111_0_iff (u₀ u₁ u₂ y : ZMod 2) :
    classifyThreeOneBurst u₀ u₁ u₂ y = .p111_0 ↔ u₀ = 1 ∧ u₁ = 1 ∧ u₂ = 1 ∧ y = 0 := by
  rw [classifyThreeOneBurst_def]; revert u₀ u₁ u₂ y; decide

theorem classifyThreeOneBurst_p101_0_iff (u₀ u₁ u₂ y : ZMod 2) :
    classifyThreeOneBurst u₀ u₁ u₂ y = .p101_0 ↔ u₀ = 1 ∧ u₁ = 0 ∧ u₂ = 1 ∧ y = 0 := by
  rw [classifyThreeOneBurst_def]; revert u₀ u₁ u₂ y; decide

/-- When a `(3, 1)`-burst `burstEdit u i ![y]` has `y = u[i]` or `y = u[i + 2]`, the resulting
word equals a 2-burst deletion `burstDeleteAt u 2 k` (up to `finCongr`). -/
theorem burstEdit_three_one_eq_twoBurstDelete {n : ℕ} (u : Fin n → ZMod 2) {i : ℕ}
    (hi : i + 3 ≤ n) {y : ZMod 2} (hy : y = u ⟨i, by omega⟩ ∨ y = u ⟨i + 2, by omega⟩) :
    ∃ k : ℕ, k + 2 ≤ n ∧
      burstEdit (t := 3) u i ![y] =
        burstDeleteAt u 2 k ∘ finCongr (by omega : n - 3 + 1 = n - 2) := by
  rcases hy with rfl | rfl <;> [refine ⟨i + 1, by omega, ?_⟩; refine ⟨i, by omega, ?_⟩] <;>
  · ext j; simp only [Function.comp_apply, finCongr_apply]
    rcases lt_trichotomy j.1 i with hj | hj | hj
    · rw [burstEdit_apply_lt u i _ hi hj,
        burstDeleteAt_apply_of_lt u (by omega) (by dsimp; omega)]; congr 1
    · have hj' : j = ⟨i, by omega⟩ := Fin.ext hj
      rw [hj', be31_mid u hi]
      first | (rw [burstDeleteAt_apply_of_lt u (by omega) (by dsimp; omega)]; congr 1) |
        (rw [burstDeleteAt_apply_of_ge u (by omega) (by dsimp; omega)]; congr 1)
    · rw [burstEdit_apply_ge u i _ hi hj,
        burstDeleteAt_apply_of_ge u (by omega) (by dsimp; omega)]; congr 1

/-- Exact set of `(deltaOdd, deltaEven)` pairs in `ZMod 4 × ZMod 4` realized by each
`ThreeOneErrorKind`. -/
def deltaPairSet : ThreeOneErrorKind → Finset (ZMod 4 × ZMod 4)
  | .twoBurstDel => {(0, 0), (0, 1), (1, 0), (1, 1)}
  | .p000_1 => {(3, 0), (0, 3)} | .p010_1 => {(3, 1), (1, 3)}
  | .p111_0 => {(2, 1), (1, 2)} | .p101_0 => {(2, 0), (0, 2)}

theorem deltaPairSet_def (k : ThreeOneErrorKind) :
    deltaPairSet k = match k with
      | .twoBurstDel => {(0, 0), (0, 1), (1, 0), (1, 1)} | .p000_1 => {(3, 0), (0, 3)}
      | .p010_1 => {(3, 1), (1, 3)} | .p111_0 => {(2, 1), (1, 2)}
      | .p101_0 => {(2, 0), (0, 2)} := by unfold deltaPairSet; cases k <;> rfl

/-- The `(deltaOdd, deltaEven)` signature sets of the five error kinds are pairwise disjoint. -/
theorem deltaPairSet_pairwise_disjoint {k₁ k₂ : ThreeOneErrorKind} (hne : k₁ ≠ k₂) :
    Disjoint (deltaPairSet k₁) (deltaPairSet k₂) := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl hne |
    (rw [deltaPairSet_def, deltaPairSet_def]; decide)

/-- Lemma 5 (`lem:oddeven`): every `(3, 1)`-burst `u ↦ burstEdit u i ![y]` produces a pair
`(deltaOdd, deltaEven)` in the signature set of its `ThreeOneErrorKind`. -/
theorem deltaPair_mem_deltaPairSet_of_burstEdit {n : ℕ} (u : Fin n → ZMod 2) {i : ℕ}
    (hi : i + 3 ≤ n) (y : ZMod 2) :
    (deltaOdd u (burstEdit (t := 3) u i ![y]), deltaEven u (burstEdit (t := 3) u i ![y])) ∈
      deltaPairSet (classifyThreeOneBurst
        (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) (u ⟨i + 2, by omega⟩) y) := by
  rw [deltaOdd_burstEdit_three_one u hi y, deltaEven_burstEdit_three_one u hi y,
    classifyThreeOneBurst_def, deltaPairSet_def]
  generalize u ⟨i, by omega⟩ = u₀; generalize u ⟨i + 1, by omega⟩ = u₁
  generalize u ⟨i + 2, by omega⟩ = u₂
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> · simp only [h]; revert u₀ u₁ u₂ y; decide

/-- Two `(3, 1)`-bursts producing the same `(deltaOdd, deltaEven)` pair must have the exact same
`ThreeOneErrorKind`. -/
theorem threeOneErrorKind_eq_of_delta_eq {n : ℕ} (u v : Fin n → ZMod 2) {i j : ℕ}
    (hi : i + 3 ≤ n) (hj : j + 3 ≤ n) (y₁ y₂ : ZMod 2)
    (hodd : deltaOdd u (burstEdit (t := 3) u i ![y₁]) =
      deltaOdd v (burstEdit (t := 3) v j ![y₂]))
    (heven : deltaEven u (burstEdit (t := 3) u i ![y₁]) =
      deltaEven v (burstEdit (t := 3) v j ![y₂])) :
    classifyThreeOneBurst (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) (u ⟨i + 2, by omega⟩) y₁ =
      classifyThreeOneBurst
        (v ⟨j, by omega⟩) (v ⟨j + 1, by omega⟩) (v ⟨j + 2, by omega⟩) y₂ := by
  by_contra hne; have h2 := deltaPair_mem_deltaPairSet_of_burstEdit v hj y₂
  rw [← hodd, ← heven] at h2
  exact Finset.disjoint_left.mp (deltaPairSet_pairwise_disjoint hne)
    (deltaPair_mem_deltaPairSet_of_burstEdit u hi y₁) h2

/-- If `u, v ∈ c31Code n a b c d` share a `(3, 1)`-burst
`burstEdit u i ![y₁] = burstEdit v j ![y₂]`, then they undergo the same `ThreeOneErrorKind`. -/
theorem threeOneErrorKind_eq_of_burstEdit_eq {n : ℕ} {a : ZMod (4 * n)} {b c : ZMod 4}
    {d : ZMod 5} {u v : Fin n → ZMod 2}
    (hu : u ∈ c31Code n a b c d) (hv : v ∈ c31Code n a b c d)
    {i j : ℕ} (hi : i + 3 ≤ n) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hburst : burstEdit (t := 3) u i ![y₁] = burstEdit (t := 3) v j ![y₂]) :
    classifyThreeOneBurst (u ⟨i, by omega⟩) (u ⟨i + 1, by omega⟩) (u ⟨i + 2, by omega⟩) y₁ =
      classifyThreeOneBurst
        (v ⟨j, by omega⟩) (v ⟨j + 1, by omega⟩) (v ⟨j + 2, by omega⟩) y₂ := by
  rw [mem_c31Code_iff] at hu hv; refine threeOneErrorKind_eq_of_delta_eq u v hi hj y₁ y₂ ?_ ?_
  · rw [deltaOdd_def, deltaOdd_def, hu.2.1, hv.2.1, hburst]
  · rw [deltaEven_def, deltaEven_def, hu.2.2.1, hv.2.2.1, hburst]

/-! ### Splicing, parity exclusion, and run-count relations for `(3, 1)`-bursts -/

/-- Coordinate-by-coordinate consequences of
`burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]` when `i < j`. -/
theorem burstEdit_three_one_splice {n : ℕ} (x y : Fin n → ZMod 2) {i j : ℕ}
    (hij : i < j) (hj : j + 3 ≤ n) {y₁ y₂ : ZMod 2}
    (hburst : burstEdit (t := 3) x i ![y₁] = burstEdit (t := 3) y j ![y₂]) :
    (∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) ∧
    y ⟨i, by omega⟩ = y₁ ∧
    (∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩) ∧
    x ⟨j + 2, by omega⟩ = y₂ ∧
    (∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) := by
  have hi : i + 3 ≤ n := by omega
  have hzk (k : ℕ) (hk : k < n - 3 + 1) := congrFun hburst ⟨k, hk⟩
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk1 hk2 ↦ ?_, ?_, fun k hk1 hk2 ↦ ?_⟩
  · have hq := hzk k (by omega); rwa [be31_lt x hi y₁ hk, be31_lt y hj y₂ (by omega)] at hq
  · have hq := hzk i (by omega); rw [be31_mid x hi y₁, be31_lt y hj y₂ hij] at hq; exact hq.symm
  · have hq := hzk k (by omega); rwa [be31_ge x hi y₁ hk1 (by omega), be31_lt y hj y₂ hk2] at hq
  · have hq := hzk j (by omega)
    rwa [be31_ge x hi y₁ (by omega) (by omega), be31_mid y hj y₂] at hq
  · have hq := hzk (k - 2) (by omega)
    rw [be31_ge x hi y₁ (by omega) (by omega), be31_ge y hj y₂ (by omega) (by omega)] at hq
    simpa [Nat.sub_add_cancel (by omega : 2 ≤ k)] using hq

/-- Whenever `x, y` agree on `oddPosSum` and `evenPosSum` modulo `4` and satisfy
`x[i] = x[i+2] = a ≠ b = y[i]` at spliced positions `i < j`, `j - i` is even (`i + 2 ≤ j`). -/
theorem even_sub_of_splice_of_pattern {n : ℕ} (x y : Fin n → ZMod 2) {i j : ℕ}
    (hij : i < j) (hj : j + 3 ≤ n)
    (hodd : (oddPosSum x : ZMod 4) = (oddPosSum y : ZMod 4))
    (heven : (evenPosSum x : ZMod 4) = (evenPosSum y : ZMod 4))
    (hpref : ∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩)
    (hmid : ∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩)
    (hsuf : ∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩)
    {a b : ZMod 2} (hab : a ≠ b)
    (hx0 : x ⟨i, by omega⟩ = a) (hx2 : x ⟨i + 2, by omega⟩ = a) (hyi : y ⟨i, by omega⟩ = b) :
    i % 2 = j % 2 ∧ i + 2 ≤ j := by
  suffices hpar : i % 2 = j % 2 from ⟨hpar, by omega⟩
  by_contra hne
  have hd := deltaMod4_of_splice (i % 2) x y hij hj hpref hmid hsuf
  have heq : ((∑ k : Fin n, if k.1 % 2 = i % 2 then (x k).val else 0 : ℕ) : ZMod 4) =
      ((∑ k : Fin n, if k.1 % 2 = i % 2 then (y k).val else 0 : ℕ) : ZMod 4) := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> simp only [hi] <;>
      [rw [← oddPosSum_def, ← oddPosSum_def, hodd];
       rw [← evenPosSum_def, ← evenPosSum_def, heven]]
  rw [heq, sub_self, hx0, hx2, hyi] at hd
  simp only [show ¬ ((i + 1) % 2 = i % 2) by omega, show (i + 2) % 2 = i % 2 by omega,
    show ¬ (j % 2 = i % 2) by omega, show (j + 1) % 2 = i % 2 by omega,
    show ¬ ((j + 2) % 2 = i % 2) by omega, ↓reduceIte, add_zero] at hd
  exact (by decide : ∀ u v w : ZMod 2, u ≠ v →
    ((u.val : ZMod 4) + (u.val : ZMod 4)) - ((v.val : ZMod 4) + (w.val : ZMod 4)) ≠ 0)
    a b (y ⟨j + 1, by omega⟩) hab hd.symm

private def runTrans {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) (k : ℕ) : ℕ :=
  if hk : k + 1 < n then if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then 0 else 1 else 0

private lemma runTrans_lt {n : ℕ} {α : Type*} [DecidableEq α] (x : Fin n → α) {k : ℕ}
    (hk : k + 1 < n) : runTrans x k = if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then 0 else 1 := by
  simp [runTrans, hk]

private lemma runCount_ofFn_aux :
    ∀ {n : ℕ} {α : Type*} [DecidableEq α] (_hn : 0 < n) (x : Fin n → α),
      (List.ofFn x).runCount = 1 + ∑ k ∈ Finset.range (n - 1), runTrans x k
  | 0, _, _, hn, _ => by omega
  | 1, _, _, _, x => by rw [List.ofFn_succ, List.ofFn_zero, List.runCount_singleton]; simp
  | m + 2, α, _, _, x => by
    have ih := runCount_ofFn_aux (n := m + 1) (by omega) (Fin.tail x)
    have hsucc : (List.ofFn x).runCount =
        (List.ofFn (Fin.tail x)).runCount + if x 0 = x 1 then 0 else 1 := by
      have h1 : List.ofFn x = x 0 :: List.ofFn (Fin.tail x) := List.ofFn_succ
      rw [h1, List.ofFn_succ, List.runCount_cons_cons]; rfl
    have hcongr : ∑ k ∈ Finset.range m, runTrans x (k + 1) =
        ∑ k ∈ Finset.range m, runTrans (Fin.tail x) k :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [runTrans_lt x (by omega), runTrans_lt (Fin.tail x) (by omega)]; rfl
    rw [hsucc, ih, show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega,
      Finset.sum_range_succ', ← hcongr, runTrans_lt x (by omega : 0 + 1 < m + 2)]
    change _ + _ = 1 + (_ + if x 0 = x 1 then 0 else 1); omega

/-- Transition-sum formula for `(List.ofFn x).runCount` when `0 < n`. -/
theorem runCount_ofFn_eq_one_add_sum {n : ℕ} {α : Type*} [DecidableEq α]
    (hn : 0 < n) (x : Fin n → α) :
    (List.ofFn x).runCount = 1 + ∑ k ∈ Finset.range (n - 1),
      if hk : k + 1 < n then if x ⟨k, by omega⟩ = x ⟨k + 1, hk⟩ then 0 else 1 else 0 :=
  runCount_ofFn_aux hn x

/-- Relation between `(List.ofFn x).runCount` and `(List.ofFn (prependZero x)).runCount`
when `0 < n`. -/
theorem runCount_prependZero_eq {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    (List.ofFn (prependZero x)).runCount =
      (List.ofFn x).runCount + if x ⟨0, hn⟩ = 0 then 0 else 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 : List.ofFn (prependZero x) = 0 :: List.ofFn x := by
    rw [prependZero_def, List.ofFn_succ, Fin.cons_zero]; congr 1
  rw [h1, List.ofFn_succ, List.runCount_cons_cons]; by_cases h : x 0 = 0 <;> simp [h, eq_comm]

private lemma runTrans_be31_pref {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 ≤ n)
    (y : ZMod 2) :
    ∑ k ∈ Finset.range (i - 1), runTrans x k =
      ∑ k ∈ Finset.range (i - 1), runTrans (burstEdit (t := 3) x i ![y]) k :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [Finset.mem_range] at hk
    rw [runTrans_lt x (by omega), runTrans_lt _ (by omega),
      be31_lt x hi y (by omega), be31_lt x hi y (by omega)]

private lemma runTrans_be31_suf {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 < n)
    (y : ZMod 2) :
    ∑ k ∈ Finset.Ico (i + 3) (n - 1), runTrans x k =
      ∑ k ∈ Finset.Ico (i + 1) (n - 3 + 1 - 1), runTrans (burstEdit (t := 3) x i ![y]) k := by
  rw [congrArg₂ Finset.Ico (by omega : i + 3 = i + 1 + 2)
    (by omega : n - 1 = (n - 3 + 1 - 1) + 2)]
  refine sum_Ico_shift (runTrans x) _ (i + 1) (n - 3 + 1 - 1) 2 fun k hk1 hk2 ↦ ?_
  rw [runTrans_lt x (by omega), runTrans_lt _ (by omega), be31_ge x hi.le y hk1 (by omega),
    be31_ge x hi.le y (by omega) (by omega),
    show (⟨k + 2 + 1, by omega⟩ : Fin n) = ⟨k + 1 + 2, by omega⟩ from
      Fin.ext (by change k + 2 + 1 = k + 1 + 2; omega)]

private lemma runTrans_be31_left {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ}
    (hi0 : 0 < i) (hi : i + 3 ≤ n) (y : ZMod 2) :
    runTrans (burstEdit (t := 3) x i ![y]) (i - 1) =
      if x ⟨i - 1, by omega⟩ = y then 0 else 1 := by
  rw [runTrans_lt _ (by omega), be31_lt x hi y (by omega),
    show (⟨i - 1 + 1, by omega⟩ : Fin (n - 3 + 1)) = ⟨i, by omega⟩ from Fin.ext (by simp; omega),
    be31_mid x hi y]

private lemma runTrans_be31_right {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ} (hi : i + 3 < n)
    (y : ZMod 2) :
    runTrans (burstEdit (t := 3) x i ![y]) i = if y = x ⟨i + 3, by omega⟩ then 0 else 1 := by
  rw [runTrans_lt _ (by omega), be31_mid x hi.le y, be31_ge x hi.le y (by omega) (by omega)]

/-- Run-count change for a `(3, 1)`-burst starting at index `i = 0` (`4 ≤ n`). -/
theorem runCount_burstEdit_three_one_zero {n : ℕ} (hn : 4 ≤ n) (x : Fin n → ZMod 2)
    (y : ZMod 2) :
    (List.ofFn x).runCount + (if y = x ⟨3, by omega⟩ then 0 else 1) =
      (List.ofFn (burstEdit (t := 3) x 0 ![y])).runCount +
        (if x ⟨0, by omega⟩ = x ⟨1, by omega⟩ then 0 else 1) +
        (if x ⟨1, by omega⟩ = x ⟨2, by omega⟩ then 0 else 1) +
        (if x ⟨2, by omega⟩ = x ⟨3, by omega⟩ then 0 else 1) := by
  rw [runCount_ofFn_aux (by omega : 0 < n) x,
    runCount_ofFn_aux (by omega : 0 < n - 3 + 1) (burstEdit (t := 3) x 0 ![y]),
    sum_range_split (runTrans x) (by omega : 0 ≤ 0 + 3) (by omega), sum_Ico_three,
    sum_range_split (runTrans (burstEdit (t := 3) x 0 ![y])) (by omega : 0 ≤ 1) (by omega),
    Nat.Ico_succ_singleton, Finset.sum_singleton, Finset.sum_range_zero, zero_add, zero_add,
    runTrans_be31_right x (by omega : 0 + 3 < n) y,
    runTrans_be31_suf x (i := 0) (by omega) y, runTrans_lt x (by omega : 0 + 1 < n),
    runTrans_lt x (by omega : 1 + 1 < n), runTrans_lt x (by omega : 2 + 1 < n)]
  dsimp; omega

/-- Run-count change for a `(3, 1)`-burst ending at `i + 3 = n` with `0 < i`. -/
theorem runCount_burstEdit_three_one_end {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ}
    (hi0 : 0 < i) (hi : i + 3 = n) (y : ZMod 2) :
    (List.ofFn x).runCount + (if x ⟨i - 1, by omega⟩ = y then 0 else 1) =
      (List.ofFn (burstEdit (t := 3) x i ![y])).runCount +
        (if x ⟨i - 1, by omega⟩ = x ⟨i, by omega⟩ then 0 else 1) +
        (if x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ then 0 else 1) +
        (if x ⟨i + 1, by omega⟩ = x ⟨i + 2, by omega⟩ then 0 else 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have hl := runTrans_be31_left x hi0 (by omega) y; have hp := runTrans_be31_pref x hi.le y
  simp only [Nat.add_sub_cancel, Nat.add_assoc, Nat.reduceAdd] at hl hp ⊢
  rw [runCount_ofFn_aux (by omega : 0 < n) x,
    runCount_ofFn_aux (by omega : 0 < n - 3 + 1) (burstEdit (t := 3) x (p + 1) ![y]),
    sum_range_split (runTrans x) (by omega : p ≤ p + 3) (by omega), sum_Ico_three,
    Finset.Ico_eq_empty_of_le (by omega : n - 1 ≤ p + 3), Finset.sum_empty, add_zero,
    sum_range_split (runTrans (burstEdit (t := 3) x (p + 1) ![y])) (by omega : p ≤ p + 1)
      (by omega), Nat.Ico_succ_singleton, Finset.sum_singleton,
    Finset.Ico_eq_empty_of_le (by omega : n - 3 + 1 - 1 ≤ p + 1), Finset.sum_empty, add_zero,
    hl, hp, runTrans_lt x (by omega : p + 1 < n), runTrans_lt x (by omega : p + 1 + 1 < n),
    runTrans_lt x (by omega : p + 2 + 1 < n)]
  simp only [Nat.add_assoc, Nat.reduceAdd]; omega

/-- Run-count change for an interior `(3, 1)`-burst with `0 < i` and `i + 3 < n`. -/
theorem runCount_burstEdit_three_one_mid {n : ℕ} (x : Fin n → ZMod 2) {i : ℕ}
    (hi0 : 0 < i) (hi : i + 3 < n) (y : ZMod 2) :
    (List.ofFn x).runCount +
        (if x ⟨i - 1, by omega⟩ = y then 0 else 1) +
        (if y = x ⟨i + 3, by omega⟩ then 0 else 1) =
      (List.ofFn (burstEdit (t := 3) x i ![y])).runCount +
        (if x ⟨i - 1, by omega⟩ = x ⟨i, by omega⟩ then 0 else 1) +
        (if x ⟨i, by omega⟩ = x ⟨i + 1, by omega⟩ then 0 else 1) +
        (if x ⟨i + 1, by omega⟩ = x ⟨i + 2, by omega⟩ then 0 else 1) +
        (if x ⟨i + 2, by omega⟩ = x ⟨i + 3, by omega⟩ then 0 else 1) := by
  obtain ⟨p, rfl⟩ : ∃ p, i = p + 1 := ⟨i - 1, by omega⟩
  have hl := runTrans_be31_left x hi0 hi.le y; have hr := runTrans_be31_right x hi y
  have hp := runTrans_be31_pref x hi.le y; have hs := runTrans_be31_suf x hi y
  have h4 : Finset.Ico p (p + 4) = Finset.Ico p (p + 3 + 1) := by congr 1
  simp only [Nat.add_sub_cancel] at hl hp ⊢
  simp only [Nat.add_assoc, Nat.reduceAdd] at hl hr hp hs ⊢
  rw [runCount_ofFn_aux (by omega : 0 < n) x,
    runCount_ofFn_aux (by omega : 0 < n - 3 + 1) (burstEdit (t := 3) x (p + 1) ![y]),
    sum_range_split (runTrans x) (by omega : p ≤ p + 4) (by omega), hs, h4,
    Finset.sum_Ico_succ_top (by omega), sum_Ico_three,
    sum_range_split (runTrans (burstEdit (t := 3) x (p + 1) ![y])) (by omega : p ≤ p + 2)
      (by omega), sum_Ico_two, hl, hr, hp, runTrans_lt x (by omega : p + 1 < n),
    runTrans_lt x (by omega : p + 1 + 1 < n), runTrans_lt x (by omega : p + 2 + 1 < n),
    runTrans_lt x (by omega : p + 3 + 1 < n)]
  simp only [Nat.add_assoc, Nat.reduceAdd]; omega

/-! ### `prependZeroBit`, `prependZeroRunIdx`, and `runSyndrome (prependZero x)` splicing -/

/-- Entry `k` of `prependZero x` as a total `ℕ`-indexed function (`0` at `k = 0`, `x[k - 1]` for
`1 ≤ k ≤ n`). -/
def prependZeroBit {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ZMod 2 :=
  if k = 0 then 0 else if hk : k - 1 < n then x ⟨k - 1, hk⟩ else 0

theorem prependZeroBit_def {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) :
    prependZeroBit x k =
      if k = 0 then 0 else if hk : k - 1 < n then x ⟨k - 1, hk⟩ else 0 := by
  unfold prependZeroBit; rfl

@[simp]
theorem prependZeroBit_zero {n : ℕ} (x : Fin n → ZMod 2) : prependZeroBit x 0 = 0 := by
  rw [prependZeroBit_def]; simp

@[simp]
theorem prependZeroBit_succ {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    prependZeroBit x (k + 1) = x ⟨k, hk⟩ := by rw [prependZeroBit_def]; simp [hk]

/-- Entry `k` of `runIndexList (List.ofFn (prependZero x))` as a total `ℕ`-indexed function. -/
def prependZeroRunIdx {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) : ℕ :=
  if hk : k < n + 1 then
    (runIndexList (List.ofFn (prependZero x)))[k]'(by simp [hk])
  else 0

theorem prependZeroRunIdx_def {n : ℕ} (x : Fin n → ZMod 2) (k : ℕ) :
    prependZeroRunIdx x k =
      if hk : k < n + 1 then
        (runIndexList (List.ofFn (prependZero x)))[k]'(by simp [hk])
      else 0 := by unfold prependZeroRunIdx; rfl

private lemma prependZeroBit_eq_ofFn {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n + 1) :
    (List.ofFn (prependZero x))[k]'(by rw [List.length_ofFn]; exact hk) = prependZeroBit x k := by
  rcases k with _ | k
  · rw [List.getElem_ofFn, prependZeroBit_zero]; exact prependZero_zero x
  · rw [List.getElem_ofFn, prependZeroBit_succ x (by omega)]
    exact prependZero_succ x ⟨k, by omega⟩

@[simp]
theorem prependZeroRunIdx_zero {n : ℕ} (x : Fin n → ZMod 2) : prependZeroRunIdx x 0 = 0 := by
  rw [prependZeroRunIdx_def]; simp [runIndexList_getElem_zero]

theorem prependZeroRunIdx_succ {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k < n) :
    prependZeroRunIdx x (k + 1) =
      prependZeroRunIdx x k + if prependZeroBit x k = prependZeroBit x (k + 1) then 0 else 1 := by
  rw [prependZeroRunIdx_def, prependZeroRunIdx_def]
  simp only [show k + 1 < n + 1 by omega, show k < n + 1 by omega, ↓reduceDIte]
  rw [runIndexList_getElem_succ _ k (by rw [List.length_ofFn]; omega),
    prependZeroBit_eq_ofFn x (by omega), prependZeroBit_eq_ofFn x (by omega)]

theorem prependZeroRunIdx_monotone {n : ℕ} (x : Fin n → ZMod 2) {a b : ℕ}
    (hb : b ≤ n) (hab : a ≤ b) : prependZeroRunIdx x a ≤ prependZeroRunIdx x b := by
  rw [prependZeroRunIdx_def, prependZeroRunIdx_def]
  simp only [show a < n + 1 by omega, show b < n + 1 by omega, ↓reduceDIte]
  exact runIndexList_monotone _ (by rw [List.length_ofFn]; omega) hab

theorem prependZeroRunIdx_le {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k ≤ n) :
    prependZeroRunIdx x k ≤ k := by
  rw [prependZeroRunIdx_def]; simp only [show k < n + 1 by omega, ↓reduceDIte]
  exact runIndexList_getElem_le _ (by rw [List.length_ofFn]; omega)

theorem prependZeroRunIdx_sub_le {n : ℕ} (x : Fin n → ZMod 2) {a b : ℕ}
    (hb : b ≤ n) (hab : a ≤ b) :
    prependZeroRunIdx x b ≤ prependZeroRunIdx x a + (b - a) := by
  rw [prependZeroRunIdx_def, prependZeroRunIdx_def]
  simp only [show a < n + 1 by omega, show b < n + 1 by omega, ↓reduceDIte]
  exact runIndexList_getElem_sub_le _ (by rw [List.length_ofFn]; omega) hab

/-- Parity of `prependZeroRunIdx x k` always equals `(prependZeroBit x k).val` for `k ≤ n`. -/
theorem prependZeroRunIdx_mod_two {n : ℕ} (x : Fin n → ZMod 2) {k : ℕ} (hk : k ≤ n) :
    prependZeroRunIdx x k % 2 = (prependZeroBit x k).val := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prependZeroRunIdx_succ x (by omega)]
    have := ih (by omega); have := ZMod.val_lt (prependZeroBit x k)
    have := ZMod.val_lt (prependZeroBit x (k + 1))
    by_cases heq : prependZeroBit x k = prependZeroBit x (k + 1)
    · simp [*]
    · have hne : (prependZeroBit x k).val ≠ (prependZeroBit x (k + 1)).val :=
        fun h ↦ heq (ZMod.val_injective 2 h)
      simp only [heq, ↓reduceIte]; omega

/-- Adding `1` to `prependZeroRunIdx x n` yields `(List.ofFn (prependZero x)).runCount`. -/
theorem prependZeroRunIdx_last_add_one {n : ℕ} (x : Fin n → ZMod 2) :
    prependZeroRunIdx x n + 1 = (List.ofFn (prependZero x)).runCount := by
  have h1 := runIndexList_getLast_add_one (List.ofFn (prependZero x))
    (by rw [← List.length_pos_iff_ne_nil, List.length_ofFn]; omega)
  rw [List.getLast_eq_getElem] at h1; simpa [prependZeroRunIdx_def] using h1

/-- Parity of `(List.ofFn x).runCount` depends only on the endpoints `x[0]` and `x[n - 1]`. -/
theorem runCount_ofFn_mod_two {n : ℕ} (hn : 0 < n) (x : Fin n → ZMod 2) :
    (List.ofFn x).runCount % 2 = if x ⟨0, hn⟩ = x ⟨n - 1, by omega⟩ then 1 else 0 := by
  have h1 := prependZeroRunIdx_last_add_one x; rw [runCount_prependZero_eq hn x] at h1
  have hmod := prependZeroRunIdx_mod_two x (le_refl n)
  rw [show prependZeroBit x n = x ⟨n - 1, by omega⟩ from by
    rw [← prependZeroBit_succ x (by omega), Nat.sub_add_cancel hn]] at hmod
  have h01 : ∀ b : ZMod 2, b = 0 ∨ b = 1 := fun b ↦ by fin_cases b <;> [left; right] <;> rfl
  rcases h01 (x ⟨0, hn⟩) with h0 | h0 <;> rcases h01 (x ⟨n - 1, by omega⟩) with h1' | h1' <;>
  · simp [h0, h1', ZMod.val_zero, ZMod.val_one] at h1 hmod ⊢; omega

/-- Summation formula for `runSyndrome (prependZero x)` in terms of `prependZeroRunIdx`. -/
theorem runSyndrome_prependZero_eq_sum {n : ℕ} (x : Fin n → ZMod 2) :
    runSyndrome (prependZero x) = ∑ k ∈ Finset.range (n + 1), prependZeroRunIdx x k := by
  rw [runSyndrome_eq_sum, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [prependZeroRunIdx_def]; simp [k.isLt]

/-- Prefix agreement of `prependZeroRunIdx x` and `prependZeroRunIdx y` up to `i`. -/
theorem prependZeroRunIdx_prefix_eq {n : ℕ} (x y : Fin n → ZMod 2) {i : ℕ} (hi : i ≤ n)
    (hpref : ∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    ∀ (k : ℕ) (_ : k ≤ i), prependZeroRunIdx x k = prependZeroRunIdx y k := by
  intro k hk; induction k with
  | zero => simp
  | succ k ih =>
    have hbit0 : prependZeroBit x k = prependZeroBit y k := by
      rcases k with _ | m
      · simp
      · simp [prependZeroBit_succ _ (by omega : m < n), hpref m (by omega)]
    rw [prependZeroRunIdx_succ x (by omega), prependZeroRunIdx_succ y (by omega), ih (by omega),
      hbit0, prependZeroBit_succ x (by omega), prependZeroBit_succ y (by omega),
      hpref k (by omega)]

private lemma prependZeroRunIdx_const_diff {n : ℕ} (x y : Fin n → ZMod 2)
    (a b dx dy : ℕ) (hbx : b + dx ≤ n) (hby : b + dy ≤ n)
    (hbit : ∀ (k : ℕ), a ≤ k → k ≤ b → prependZeroBit x (k + dx) = prependZeroBit y (k + dy)) :
    ∀ (k : ℕ), a ≤ k → k ≤ b →
      (prependZeroRunIdx x (k + dx) : ℤ) - (prependZeroRunIdx y (k + dy) : ℤ) =
        (prependZeroRunIdx x (a + dx) : ℤ) - (prependZeroRunIdx y (a + dy) : ℤ) := by
  intro k hk1 hk2; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk1
  induction m with
  | zero => simp
  | succ m ih =>
    have ihm := ih (by omega)
    rw [show a + (m + 1) + dx = (a + m + dx) + 1 by omega,
      show a + (m + 1) + dy = (a + m + dy) + 1 by omega,
      prependZeroRunIdx_succ x (by omega), prependZeroRunIdx_succ y (by omega),
      show a + m + dx + 1 = a + (m + 1) + dx by omega,
      show a + m + dy + 1 = a + (m + 1) + dy by omega,
      hbit (a + m) (by omega) (by omega), hbit (a + (m + 1)) (by omega) (by omega)]; omega

/-- Constant shift of `prependZeroRunIdx` across the shifted middle `[i + 2, j]` (`y`) vs
`[i + 4, j + 2]` (`x`). -/
theorem prependZeroRunIdx_mid_sub_eq {n : ℕ} (x y : Fin n → ZMod 2) {i j : ℕ}
    (hj : j + 3 ≤ n)
    (hmid : ∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩) :
    ∀ (k : ℕ) (_ : i + 2 ≤ k) (_ : k ≤ j),
      (prependZeroRunIdx x (k + 2) : ℤ) - (prependZeroRunIdx y k : ℤ) =
        (prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ) :=
  prependZeroRunIdx_const_diff x y (i + 2) j 2 0 (by omega) (by omega) fun m hm1 hm2 ↦ by
    rw [show m + 2 = m + 1 + 1 by omega, show m + 0 = m - 1 + 1 by omega,
      prependZeroBit_succ x (by omega), prependZeroBit_succ y (by omega),
      ← hmid (m - 1) (by omega) (by omega)]
    exact congrArg x (Fin.ext (by dsimp; omega))

/-- Constant shift of `prependZeroRunIdx` across the suffix `[j + 4, n]` when `j + 3 < n`. -/
theorem prependZeroRunIdx_suffix_sub_eq {n : ℕ} (x y : Fin n → ZMod 2) {j : ℕ}
    (hsuf : ∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    ∀ (k : ℕ) (_ : j + 4 ≤ k) (_ : k ≤ n),
      (prependZeroRunIdx x k : ℤ) - (prependZeroRunIdx y k : ℤ) =
        (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) := by
  simpa using prependZeroRunIdx_const_diff x y (j + 4) n 0 0 le_rfl le_rfl fun m hm1 hm2 ↦ by
    rw [show m + 0 = m - 1 + 1 by omega, prependZeroBit_succ x (by omega),
      prependZeroBit_succ y (by omega)]; exact hsuf (m - 1) (by omega) (by omega)

private lemma sum_Ico_sub_const_diff (f g : ℕ → ℕ) (a b : ℕ) (c : ℤ)
    (h : ∀ k, a ≤ k → k < b → (f k : ℤ) - (g k : ℤ) = c) :
    (∑ k ∈ Finset.Ico a b, (f k : ℤ)) - (∑ k ∈ Finset.Ico a b, (g k : ℤ)) =
      ((b - a : ℕ) : ℤ) * c := by
  rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k hk ↦ by
    simp only [Finset.mem_Ico] at hk; exact h k hk.1 hk.2,
    Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]

/-- Splicing identity for `(runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ)`
for two words `x, y` agreeing on `< i`, shifted middle `i + 1 ≤ k < j`, and `j + 3 ≤ k < n`
(`i + 2 ≤ j`, `j + 3 ≤ n`). -/
theorem runSyndrome_prependZero_sub_eq {n : ℕ} (x y : Fin n → ZMod 2) {i j : ℕ}
    (hij : i + 2 ≤ j) (hj : j + 3 ≤ n)
    (hpref : ∀ (k : ℕ) (_ : k < i), x ⟨k, by omega⟩ = y ⟨k, by omega⟩)
    (hmid : ∀ (k : ℕ) (_ : i + 1 ≤ k) (_ : k < j), x ⟨k + 2, by omega⟩ = y ⟨k, by omega⟩)
    (hsuf : ∀ (k : ℕ) (_ : j + 3 ≤ k) (_ : k < n), x ⟨k, by omega⟩ = y ⟨k, by omega⟩) :
    (runSyndrome (prependZero x) : ℤ) - (runSyndrome (prependZero y) : ℤ) =
      ((prependZeroRunIdx x (i + 1) : ℤ) + (prependZeroRunIdx x (i + 2) : ℤ) +
        (prependZeroRunIdx x (i + 3) : ℤ) + (prependZeroRunIdx x (j + 3) : ℤ)) -
      ((prependZeroRunIdx y (i + 1) : ℤ) + (prependZeroRunIdx y (j + 1) : ℤ) +
        (prependZeroRunIdx y (j + 2) : ℤ) + (prependZeroRunIdx y (j + 3) : ℤ)) +
      ((j - i - 1 : ℕ) : ℤ) *
        ((prependZeroRunIdx x (i + 4) : ℤ) - (prependZeroRunIdx y (i + 2) : ℤ)) +
      ((n - j - 3 : ℕ) : ℤ) *
        (if j + 3 < n then
          (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) else 0) := by
  rw [runSyndrome_prependZero_eq_sum x, runSyndrome_prependZero_eq_sum y,
    sum_range_splice31 (prependZeroRunIdx x) (by omega : i + 1 < j + 1) (by omega),
    sum_range_splice13 (prependZeroRunIdx y) (by omega : i + 1 < j + 1) (by omega)]
  have hps : (∑ k ∈ Finset.range (i + 1), prependZeroRunIdx x k) =
      ∑ k ∈ Finset.range (i + 1), prependZeroRunIdx y k :=
    Finset.sum_congr rfl fun k hk ↦ prependZeroRunIdx_prefix_eq x y (by omega) hpref k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hmid_eq := sum_Ico_sub_const_diff (fun k ↦ prependZeroRunIdx x (k + 2))
    (prependZeroRunIdx y) (i + 2) (j + 1) _ fun k hk1 hk2 ↦
      prependZeroRunIdx_mid_sub_eq x y hj hmid k hk1 (by omega)
  rw [← sum_Ico_shift (fun k ↦ (prependZeroRunIdx x k : ℤ))
      (fun k ↦ (prependZeroRunIdx x (k + 2) : ℤ)) (i + 2) (j + 1) 2 (fun _ _ _ ↦ rfl),
    show i + 2 + 2 = i + 4 by omega, show j + 1 + 2 = j + 3 by omega,
    show j + 1 - (i + 2) = j - i - 1 by omega] at hmid_eq
  have hsuf_eq :
      (∑ k ∈ Finset.Ico (j + 4) (n + 1), (prependZeroRunIdx x k : ℤ)) -
        (∑ k ∈ Finset.Ico (j + 4) (n + 1), (prependZeroRunIdx y k : ℤ)) =
        ((n - j - 3 : ℕ) : ℤ) * (if j + 3 < n then
          (prependZeroRunIdx x (j + 4) : ℤ) - (prependZeroRunIdx y (j + 4) : ℤ) else 0) := by
    rcases eq_or_lt_of_le hj with hje | hjl
    · simp [show ¬ (j + 3 < n) by omega, Finset.Ico_eq_empty_of_le (by omega : n + 1 ≤ j + 4)]
    · simp only [hjl, ↓reduceIte, show n - j - 3 = n + 1 - (j + 4) by omega]
      exact sum_Ico_sub_const_diff (prependZeroRunIdx x) (prependZeroRunIdx y) (j + 4) (n + 1)
        _ fun k hk1 hk2 ↦ prependZeroRunIdx_suffix_sub_eq x y hsuf k hk1 (by omega)
  rw [hps]; simp only [Nat.add_assoc, Nat.reduceAdd]; push_cast
  linear_combination hmid_eq + hsuf_eq

/-! ### Bounded `ZMod` nonzero helpers -/

/-- An integer strictly between `-m` and `m` vanishes modulo `m` if and only if it is `0`. -/
theorem intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt {m : ℕ} {d : ℤ}
    (hlo : -(m : ℤ) < d) (hhi : d < (m : ℤ)) : (d : ZMod m) = 0 ↔ d = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h; obtain ⟨q, rfl⟩ := h
  rcases lt_trichotomy q 0 with hq | rfl | hq
  · have := Int.mul_le_mul_of_nonneg_left (by omega : q ≤ -1) (by omega : (0 : ℤ) ≤ m); omega
  · simp
  · have := Int.mul_le_mul_of_nonneg_left (by omega : 1 ≤ q) (by omega : (0 : ℤ) ≤ m); omega

/-- A strictly positive integer strictly below `m` is nonzero in `ZMod m`. -/
theorem intCast_zmod_ne_zero_of_pos_lt {m : ℕ} {d : ℤ} (hpos : 0 < d) (hlt : d < (m : ℤ)) :
    (d : ZMod m) ≠ 0 :=
  fun h ↦ by have := (intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt (by omega) hlt).mp h; omega

/-- A strictly negative integer strictly above `-m` is nonzero in `ZMod m`. -/
theorem intCast_zmod_ne_zero_of_neg_lt {m : ℕ} {d : ℤ} (hgt : -(m : ℤ) < d) (hneg : d < 0) :
    (d : ZMod m) ≠ 0 :=
  fun h ↦ by have := (intCast_zmod_eq_zero_iff_eq_zero_of_abs_lt hgt (by omega)).mp h; omega

end Papers.arxiv_2201_10259
