module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wesley Smith, Aidan Goldfarb, Chen Ding,
   "Beyond Time Complexity: Data Movement Complexity Analysis for Matrix Multiplication",
   arXiv:2203.02536, https://arxiv.org/abs/2203.02536. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02536.RmmTemporaries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RMM Input Prefix/Suffix Footprints and Algebraic Recurrences

This module proves the exact inductive prefix/suffix footprints around the first and last accesses
to input entries `A[i, j]` and `B[i, j]` in `rmmTrace k`, together with the exact algebraic
recurrences for `fTemp`, `fABPrime`, `gTemp`, and `gABPrime` (Lemmas 5–8 of `arXiv:2203.02536`,
`main.tex` lines 426–534).

## Main definitions

* `isAddrA`, `isAddrB`, `isAddrT`: decidable address-class predicates on `RmmAddr`.
* `preABCount`, `sufABCount`, `preBACount`, `sufBACount`: exact inductive counts of cross-matrix
  input entries before first / after last access to `A[i, j]` and `B[i, j]`.

## Main results

* `preABCount_add_sufABCount` and `gABPrime_quadrants`: exact algebraic bridges to `fABPrime` and
  `gABPrime`.
* `fTemp_succ`, `fTemp_add_right`, `gTemp_succ`, `gTemp_add_bottom`: exact 1-step recurrences for
  `fTemp` and `gTemp`.
* `rmmTrace_A_footprints` and `rmmTrace_B_footprints`: exact inductive prefix/suffix footprints
  on `rmmTrace k` for all `k : ℕ` and `i, j < 2^k`.
-/

public section

namespace Papers.arxiv_2203_02536

/-! ### Part 1: Address-Class Predicates and Algebraic Recurrences -/

section AlgebraicRecurrences

/-- Predicate selecting input-`A` addresses. -/
@[expose] def isAddrA : RmmAddr → Bool
  | RmmAddr.A _ _ => true
  | _ => false

/-- Predicate selecting input-`B` addresses. -/
@[expose] def isAddrB : RmmAddr → Bool
  | RmmAddr.B _ _ => true
  | _ => false

/-- Predicate selecting temporary addresses. -/
@[expose] def isAddrT : RmmAddr → Bool
  | RmmAddr.T _ _ _ => true
  | _ => false

@[simp] theorem isAddrA_A (i j : ℕ) : isAddrA (RmmAddr.A i j) = true := rfl
@[simp] theorem isAddrA_B (i j : ℕ) : isAddrA (RmmAddr.B i j) = false := rfl
@[simp] theorem isAddrA_T (p : List (Fin 8)) (i j : ℕ) : isAddrA (RmmAddr.T p i j) = false := rfl

@[simp] theorem isAddrB_A (i j : ℕ) : isAddrB (RmmAddr.A i j) = false := rfl
@[simp] theorem isAddrB_B (i j : ℕ) : isAddrB (RmmAddr.B i j) = true := rfl
@[simp] theorem isAddrB_T (p : List (Fin 8)) (i j : ℕ) : isAddrB (RmmAddr.T p i j) = false := rfl

@[simp] theorem isAddrT_A (i j : ℕ) : isAddrT (RmmAddr.A i j) = false := rfl
@[simp] theorem isAddrT_B (i j : ℕ) : isAddrT (RmmAddr.B i j) = false := rfl
@[simp] theorem isAddrT_T (p : List (Fin 8)) (i j : ℕ) : isAddrT (RmmAddr.T p i j) = true := rfl

/-- Number of `B`-entries strictly before the first access to `A[i, j]` in `rmmTrace k`. -/
@[expose] def preABCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, i, j =>
    let h := 2 ^ k
    if i < h then
      if j < h then preABCount k i j
      else h ^ 2 + preABCount k i (j - h)
    else 4 * h ^ 2

/-- Number of `B`-entries strictly after the last access to `A[i, j]` in `rmmTrace k`. -/
@[expose] def sufABCount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, i, j =>
    let h := 2 ^ k
    if i < h then 4 * h ^ 2
    else
      if j < h then h ^ 2 + sufABCount k (i - h) j
      else sufABCount k (i - h) (j - h)

/-- Number of `A`-entries strictly before the first access to `B[i, j]` in `rmmTrace k`. -/
@[expose] def preBACount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | k + 1, i, j =>
    let h := 2 ^ k
    if j < h then
      if i < h then preBACount k i j
      else h ^ 2 + preBACount k (i - h) j
    else 2 * h ^ 2

/-- Number of `A`-entries strictly after the last access to `B[i, j]` in `rmmTrace k`. -/
@[expose] def sufBACount : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, i, j =>
    let h := 2 ^ k
    if j < h then 2 * h ^ 2
    else
      if i < h then h ^ 2 + sufBACount k i (j - h)
      else sufBACount k (i - h) (j - h)

theorem preABCount_zero (i j : ℕ) : preABCount 0 i j = 0 := rfl

theorem preABCount_succ (k i j : ℕ) :
    let h := 2 ^ k
    preABCount (k + 1) i j =
      if i < h then (if j < h then preABCount k i j else h ^ 2 + preABCount k i (j - h))
      else 4 * h ^ 2 := rfl

theorem sufABCount_zero (i j : ℕ) : sufABCount 0 i j = 1 := rfl

theorem sufABCount_succ (k i j : ℕ) :
    let h := 2 ^ k
    sufABCount (k + 1) i j =
      if i < h then 4 * h ^ 2
      else if j < h then h ^ 2 + sufABCount k (i - h) j
      else sufABCount k (i - h) (j - h) := rfl

theorem preBACount_zero (i j : ℕ) : preBACount 0 i j = 1 := rfl

theorem preBACount_succ (k i j : ℕ) :
    let h := 2 ^ k
    preBACount (k + 1) i j =
      if j < h then (if i < h then preBACount k i j else h ^ 2 + preBACount k (i - h) j)
      else 2 * h ^ 2 := rfl

theorem sufBACount_zero (i j : ℕ) : sufBACount 0 i j = 0 := rfl

theorem sufBACount_succ (k i j : ℕ) :
    let h := 2 ^ k
    sufBACount (k + 1) i j =
      if j < h then 2 * h ^ 2
      else if i < h then h ^ 2 + sufBACount k i (j - h)
      else sufBACount k (i - h) (j - h) := rfl

/-- Exact identity relating `preABCount + sufABCount` to `fABPrime` (Lemma 6). -/
theorem preABCount_add_sufABCount (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    preABCount k i j + sufABCount k i j = (2 ^ k) ^ 2 + fABPrime k i j := by
  induction k generalizing i j with
  | zero => simp [preABCount, sufABCount, fABPrime_zero]
  | succ k ih =>
    cases k with
    | zero =>
      have hi2 : i = 0 ∨ i = 1 := by omega
      have hj2 : j = 0 ∨ j = 1 := by omega
      rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> decide
    | succ m =>
      let h := 2 ^ (m + 1)
      let q := 2 ^ m
      have hh : h = 2 * q := by dsimp only [h, q]; ring
      have hN : 2 ^ (m + 2) = 2 * h := by dsimp only [h]; ring
      change preABCount (m + 2) i j + sufABCount (m + 2) i j =
        (2 ^ (m + 2)) ^ 2 + fABPrime (m + 2) i j
      rw [preABCount_succ, sufABCount_succ, fABPrime_add_two]
      change (if i < h then if j < h then preABCount (m + 1) i j
              else h ^ 2 + preABCount (m + 1) i (j - h)
            else 4 * h ^ 2) +
          (if i < h then 4 * h ^ 2
            else if j < h then h ^ 2 + sufABCount (m + 1) (i - h) j
            else sufABCount (m + 1) (i - h) (j - h)) =
        (2 ^ (m + 2)) ^ 2 +
          if i < q then if j < h then fABPrime (m + 1) i j
            else h ^ 2 + fABPrime (m + 1) i (j - h)
          else if i < h then if j < h then h ^ 2 else 2 * h ^ 2
          else if i < h + q then if j < h then 2 * h ^ 2 else h ^ 2
          else if j < h then h ^ 2 + fABPrime (m + 1) (i - h) j
          else fABPrime (m + 1) (i - h) (j - h)
      have hsq : (2 ^ (m + 2)) ^ 2 = 4 * h ^ 2 := by rw [hN]; ring
      rw [hsq]
      by_cases hiq : i < q
      · have hih : i < h := by omega
        by_cases hjh : j < h
        · simp only [hih, hiq, hjh, ↓reduceIte]
          have h1 := ih hih hjh
          have hsuf : sufABCount (m + 1) i j = h ^ 2 := by
            unfold sufABCount; simp only [show i < 2 ^ m by exact hiq, ↓reduceIte]
            rw [hh]; ring
          have hpow : (2 ^ (m + 1)) ^ 2 = h ^ 2 := rfl
          omega
        · simp only [hih, hiq, hjh, ↓reduceIte]
          have hj' : j - h < h := by omega
          have h1 := ih hih hj'
          have hsuf : sufABCount (m + 1) i (j - h) = h ^ 2 := by
            unfold sufABCount; simp only [show i < 2 ^ m by exact hiq, ↓reduceIte]
            rw [hh]; ring
          have hpow : (2 ^ (m + 1)) ^ 2 = h ^ 2 := rfl
          omega
      · by_cases hih : i < h
        · have hpre : ∀ c, preABCount (m + 1) i c = h ^ 2 := fun c ↦ by
            unfold preABCount
            have hnot : ¬ (i < 2 ^ m) := hiq
            simp only [hnot, ↓reduceIte]; rw [hh]; ring
          by_cases hjh : j < h <;> simp only [hih, hiq, hjh, ↓reduceIte, hpre] <;> ring
        · by_cases hihq : i < h + q
          · have hi' : i - h < 2 ^ m := by omega
            have hsuf : ∀ c, sufABCount (m + 1) (i - h) c = h ^ 2 := fun c ↦ by
              unfold sufABCount; simp only [hi', ↓reduceIte]; rw [hh]; ring
            by_cases hjh : j < h <;> simp only [hih, hiq, hihq, hjh, ↓reduceIte, hsuf]; ring
          · have hi' : i - h < h := by omega
            have hi'q : ¬ (i - h < 2 ^ m) := by omega
            have hpre : ∀ c, preABCount (m + 1) (i - h) c = h ^ 2 := fun c ↦ by
              unfold preABCount; simp only [hi'q, ↓reduceIte]; rw [hh]; ring
            by_cases hjh : j < h
            · simp only [hih, hiq, hihq, hjh, ↓reduceIte]
              have h1 := ih hi' hjh; have := hpre j
              have hpow : (2 ^ (m + 1)) ^ 2 = h ^ 2 := rfl; omega
            · simp only [hih, hiq, hihq, hjh, ↓reduceIte]
              have hj' : j - h < h := by omega
              have h1 := ih hi' hj'; have := hpre (j - h)
              have hpow : (2 ^ (m + 1)) ^ 2 = h ^ 2 := rfl; omega

/-- Exact 4-quadrant identity relating `preBACount` and `sufBACount` to `gABPrime` (Lemma 8). -/
theorem gABPrime_quadrants (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    gABPrime k i j = preBACount k i j ∧
    gABPrime k (i + 2 ^ k) j = (2 ^ k) ^ 2 + preBACount k i j ∧
    gABPrime k i (j + 2 ^ k) = (2 ^ k) ^ 2 + sufBACount k i j ∧
    gABPrime k (i + 2 ^ k) (j + 2 ^ k) = sufBACount k i j := by
  induction k generalizing i j with
  | zero =>
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0 hj0
    refine ⟨by decide, by decide, by decide, by decide⟩
  | succ k ih =>
    let N := 2 ^ (k + 1)
    let h := 2 ^ k
    have hiN : i < N := hi
    have hjN : j < N := hj
    have hN : N = 2 * h := by dsimp only [N, h]; ring
    have hN2div2 : N ^ 2 / 2 = 2 * h ^ 2 := by
      rw [hN]; have : (2 * h) ^ 2 = 2 * (2 * h ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    have h3N2div2 : 3 * N ^ 2 / 2 = 6 * h ^ 2 := by
      rw [hN]; have : 3 * (2 * h) ^ 2 = 2 * (6 * h ^ 2) := by ring
      rw [this, Nat.mul_div_right _ (by omega)]
    have hN2 : N ^ 2 = 4 * h ^ 2 := by rw [hN]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [gABPrime_succ, preBACount_succ]
      change (if i < N then
                if j < h then gABPrime k i j
                else if j < N then N ^ 2 / 2
                else if j < N + h then 3 * N ^ 2 / 2
                else N ^ 2 + gABPrime k i (j - N)
              else _) =
            if j < h then if i < h then preBACount k i j else h ^ 2 + preBACount k (i - h) j
            else 2 * h ^ 2
      by_cases hjh : j < h
      · simp only [hiN, hjh, ↓reduceIte]
        by_cases hih : i < h
        · simp only [hih, ↓reduceIte]; exact (ih hih hjh).1
        · simp only [hih, ↓reduceIte]
          have hi' : i - h < h := by omega
          have heq : i - h + 2 ^ k = i := by dsimp only [h] at *; omega
          have h1 := (ih hi' hjh).2.1
          rw [heq] at h1; exact h1
      · simp only [hiN, hjh, hjN, ↓reduceIte, hN2div2]
    · rw [gABPrime_succ, preBACount_succ]
      have hnot : ¬ (i + N < N) := by omega
      have hsub : i + N - N = i := Nat.add_sub_cancel i N
      change (if i + N < N then _
              else if j < h then N ^ 2 + gABPrime k (i + N - N) j
              else if j < N then 3 * N ^ 2 / 2
              else if j < N + h then N ^ 2 / 2
              else gABPrime k (i + N - N) (j - N)) =
            N ^ 2 + if j < h then if i < h then preBACount k i j
              else h ^ 2 + preBACount k (i - h) j
            else 2 * h ^ 2
      by_cases hjh : j < h
      · simp only [hnot, hjh, hsub, ↓reduceIte]
        congr 1
        by_cases hih : i < h
        · simp only [hih, ↓reduceIte]; exact (ih hih hjh).1
        · simp only [hih, ↓reduceIte]
          have hi' : i - h < h := by omega
          have heq : i - h + 2 ^ k = i := by dsimp only [h] at *; omega
          have h1 := (ih hi' hjh).2.1
          rw [heq] at h1; exact h1
      · simp only [hnot, hjh, hjN, ↓reduceIte]; rw [h3N2div2, hN2]; ring
    · rw [gABPrime_succ, sufBACount_succ]
      have hnot1 : ¬ (j + N < h) := by omega
      have hnot2 : ¬ (j + N < N) := by omega
      have hsub : j + N - N = j := Nat.add_sub_cancel j N
      change (if i < N then
                if j + N < h then _
                else if j + N < N then _
                else if j + N < N + h then 3 * N ^ 2 / 2
                else N ^ 2 + gABPrime k i (j + N - N)
              else _) =
            N ^ 2 + if j < h then 2 * h ^ 2
            else if i < h then h ^ 2 + sufBACount k i (j - h) else sufBACount k (i - h) (j - h)
      by_cases hjh : j < h
      · have hlt : j + N < N + h := by omega
        simp only [hiN, hnot1, hnot2, hlt, hjh, ↓reduceIte]; rw [h3N2div2, hN2]; ring
      · have hnot3 : ¬ (j + N < N + h) := by omega
        simp only [hiN, hnot1, hnot2, hnot3, hjh, hsub, ↓reduceIte]
        congr 1
        have hj' : j - h < h := by omega
        have hj_eq : j - h + 2 ^ k = j := by dsimp only [h] at *; omega
        by_cases hih : i < h
        · simp only [hih, ↓reduceIte]
          have h1 := (ih hih hj').2.2.1
          rw [hj_eq] at h1; exact h1
        · simp only [hih, ↓reduceIte]
          have hi' : i - h < h := by omega
          have hi_eq : i - h + 2 ^ k = i := by dsimp only [h] at *; omega
          have h1 := (ih hi' hj').2.2.2
          rw [hi_eq, hj_eq] at h1; exact h1
    · rw [gABPrime_succ, sufBACount_succ]
      have hnotI : ¬ (i + N < N) := by omega
      have hnot1 : ¬ (j + N < h) := by omega
      have hnot2 : ¬ (j + N < N) := by omega
      have hsubI : i + N - N = i := Nat.add_sub_cancel i N
      have hsubJ : j + N - N = j := Nat.add_sub_cancel j N
      change (if i + N < N then _
              else if j + N < h then _
              else if j + N < N then _
              else if j + N < N + h then N ^ 2 / 2
              else gABPrime k (i + N - N) (j + N - N)) =
            if j < h then 2 * h ^ 2
            else if i < h then h ^ 2 + sufBACount k i (j - h) else sufBACount k (i - h) (j - h)
      by_cases hjh : j < h
      · have hlt : j + N < N + h := by omega
        simp only [hnotI, hnot1, hnot2, hlt, hjh, ↓reduceIte, hN2div2]
      · have hnot3 : ¬ (j + N < N + h) := by omega
        simp only [hnotI, hnot1, hnot2, hnot3, hjh, hsubI, hsubJ, ↓reduceIte]
        have hj' : j - h < h := by omega
        have hj_eq : j - h + 2 ^ k = j := by dsimp only [h] at *; omega
        by_cases hih : i < h
        · simp only [hih, ↓reduceIte]
          have h1 := (ih hih hj').2.2.1
          rw [hj_eq] at h1; exact h1
        · simp only [hih, ↓reduceIte]
          have hi' : i - h < h := by omega
          have hi_eq : i - h + 2 ^ k = i := by dsimp only [h] at *; omega
          have h1 := (ih hi' hj').2.2.2
          rw [hi_eq, hj_eq] at h1; exact h1

private theorem sum_tempCount_le (n : ℕ) :
    ∑ r ∈ Finset.range n, 4 * tempCount (2 ^ r) ≤ 4 * tempCount (2 ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [h2, tempCount_two_mul Nat.one_le_two_pow]
    omega

/-- Exact 1-step recurrence for `fTemp (k + 1) i j` when `i, j < 2^(k+1)`. -/
theorem fTemp_succ (k : ℕ) {i j : ℕ} (hi : i < 2 ^ (k + 1)) (hj : j < 2 ^ (k + 1)) :
    let h := 2 ^ k
    fTemp (k + 1) i j =
      fTemp k (i % h) (j % h) + tempCount (2 * h) + 4 * tempCount h + 7 * h ^ 2 +
        (if h ≤ j then h ^ 2 else 0) + (if h ≤ i then 2 * h ^ 2 else 0) := by
  intro h
  have hh1 : 1 ≤ h := Nat.one_le_two_pow
  have h2k1 : 2 ^ (k + 1) = 2 * h := by dsimp only [h]; ring
  have h4k : 4 ^ k = h ^ 2 := by
    dsimp only [h]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  have hi_mod : i % (2 * h) = i := Nat.mod_eq_of_lt (by omega)
  have hj_mod : j % (2 * (2 * h)) = j := Nat.mod_eq_of_lt (by omega)
  have hj_mod_h : (j % h) % (2 * h) = j % h :=
    Nat.mod_eq_of_lt ((Nat.mod_lt j (by omega)).trans (by omega))
  have hi_mod_h : (i % h) % h = i % h := Nat.mod_mod i h
  have hjSum_eq :
      (∑ r ∈ Finset.range (k + 2), if 2 ^ r ≤ j % 2 ^ (r + 1) then 4 ^ r else 0) =
      (∑ r ∈ Finset.range (k + 1), if 2 ^ r ≤ (j % h) % 2 ^ (r + 1) then 4 ^ r else 0) +
        if h ≤ j then h ^ 2 else 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have htop1 : (if 2 ^ (k + 1) ≤ j % 2 ^ (k + 2) then 4 ^ (k + 1) else 0) = 0 := by
      have h2k2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      rw [Nat.mod_eq_of_lt (by omega)]; simp [show ¬ (2 ^ (k + 1) ≤ j) by omega]
    have htop2 : (if 2 ^ k ≤ (j % h) % 2 ^ (k + 1) then 4 ^ k else 0) = 0 := by
      have hlt : j % h < h := Nat.mod_lt j (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]; simp [show ¬ (2 ^ k ≤ j % h) by omega]
    have hmid : (if 2 ^ k ≤ j % 2 ^ (k + 1) then 4 ^ k else 0) =
        if h ≤ j then h ^ 2 else 0 := by rw [Nat.mod_eq_of_lt hj, h4k]
    have hlow :
        ∑ r ∈ Finset.range k, (if 2 ^ r ≤ j % 2 ^ (r + 1) then 4 ^ r else 0) =
        ∑ r ∈ Finset.range k, (if 2 ^ r ≤ (j % h) % 2 ^ (r + 1) then 4 ^ r else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      rw [Nat.mod_mod_of_dvd j (pow_dvd_pow 2 (by omega))]
    rw [htop1, htop2, hmid, hlow, Nat.add_zero, Nat.add_zero]
  have hiSum_eq :
      (∑ r ∈ Finset.range (k + 1), if 2 ^ r ≤ i % 2 ^ (r + 1) then 2 * 4 ^ r else 0) =
      (∑ r ∈ Finset.range k, if 2 ^ r ≤ (i % h) % 2 ^ (r + 1) then 2 * 4 ^ r else 0) +
        if h ≤ i then 2 * h ^ 2 else 0 := by
    rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      rw [Nat.mod_mod_of_dvd i (pow_dvd_pow 2 (by omega))]
    · rw [Nat.mod_eq_of_lt hi, h4k]
  cases k with
  | zero =>
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> decide
  | succ m =>
    rw [fTemp_succ_eq (m + 1), fTemp_succ_eq m]
    have h2k_eq : 2 ^ (m + 1) = h := rfl
    simp only [h2k1, h2k_eq, hi_mod, hj_mod, hj_mod_h, hi_mod_h]
    rw [hjSum_eq, hiSum_eq]
    have hsum_step :
        ∑ r ∈ Finset.range (m + 2), 2 * tempCount (2 ^ r) =
        (∑ r ∈ Finset.range (m + 1), 2 * tempCount (2 ^ r)) + 2 * tempCount h :=
      Finset.sum_range_succ _ (m + 1)
    have hsum_le : ∑ r ∈ Finset.range (m + 1), 2 * tempCount (2 ^ r) ≤ 2 * tempCount h := by
      have h4 : ∑ r ∈ Finset.range (m + 1), 4 * tempCount (2 ^ r) ≤ 4 * tempCount h :=
        sum_tempCount_le (m + 1)
      have h2sum : 2 * (∑ r ∈ Finset.range (m + 1), 2 * tempCount (2 ^ r)) =
          ∑ r ∈ Finset.range (m + 1), 4 * tempCount (2 ^ r) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      omega
    have hTh : tempCount h = 8 * tempCount (2 ^ m) + h ^ 2 := by
      have h1 : h = 2 * 2 ^ m := by dsimp only [h]; ring
      conv_lhs => rw [h1]
      rw [tempCount_two_mul Nat.one_le_two_pow, ← h1]
    have hT2h : tempCount (2 * h) = 8 * tempCount h + (2 * h) ^ 2 := tempCount_two_mul hh1
    rw [hsum_step]
    have hsub1 : ∑ r ∈ Finset.range (m + 1), 2 * tempCount (2 ^ r) ≤
        tempCount h + 2 * h ^ 2 + 8 * tempCount (2 ^ m) := by omega
    have hsub2 : (∑ r ∈ Finset.range (m + 1), 2 * tempCount (2 ^ r)) + 2 * tempCount h ≤
        tempCount (2 * h) + 2 * (2 * h) ^ 2 + 8 * tempCount h := by omega
    zify [hsub1, hsub2]
    have hThZ : (tempCount h : ℤ) = 8 * (tempCount (2 ^ m) : ℤ) + (h : ℤ) ^ 2 := by
      exact_mod_cast hTh
    have hT2hZ : (tempCount (2 * h) : ℤ) = 8 * (tempCount h : ℤ) + (2 * (h : ℤ)) ^ 2 := by
      exact_mod_cast hT2h
    linarith

/-- Right-half column shift for `fTemp`: `fTemp k i (j + 2^k) = fTemp k i j + (2^k)^2`. -/
theorem fTemp_add_right (k : ℕ) {i j : ℕ} (hj : j < 2 ^ k) :
    fTemp k i (j + 2 ^ k) = fTemp k i j + (2 ^ k) ^ 2 := by
  cases k with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    rw [fTemp_zero, fTemp_zero]
    simp
  | succ m =>
    rw [fTemp_succ_eq, fTemp_succ_eq]
    have hmod1 : (j + 2 ^ (m + 1)) % (2 * 2 ^ (m + 1)) = j + 2 ^ (m + 1) :=
      Nat.mod_eq_of_lt (by omega)
    have hmod2 : j % (2 * 2 ^ (m + 1)) = j := Nat.mod_eq_of_lt (by omega)
    rw [hmod1, hmod2]
    have h4k : 4 ^ (m + 1) = (2 ^ (m + 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
    have hjSum :
        (∑ r ∈ Finset.range (m + 2), if 2 ^ r ≤ (j + 2 ^ (m + 1)) % 2 ^ (r + 1) then 4 ^ r else 0) =
        (∑ r ∈ Finset.range (m + 2), if 2 ^ r ≤ j % 2 ^ (r + 1) then 4 ^ r else 0) +
          (2 ^ (m + 1)) ^ 2 := by
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
      have hlow :
          ∑ r ∈ Finset.range (m + 1),
            (if 2 ^ r ≤ (j + 2 ^ (m + 1)) % 2 ^ (r + 1) then 4 ^ r else 0) =
          ∑ r ∈ Finset.range (m + 1), (if 2 ^ r ≤ j % 2 ^ (r + 1) then 4 ^ r else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrk : r < m + 1 := Finset.mem_range.mp hr
        rcases pow_dvd_pow 2 (show r + 1 ≤ m + 1 by omega) with ⟨q, hq⟩
        rw [hq, Nat.add_mul_mod_self_left]
      have htop1 : (j + 2 ^ (m + 1)) % 2 ^ (m + 2) = j + 2 ^ (m + 1) := by
        have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
        exact Nat.mod_eq_of_lt (by omega)
      have htop2 : j % 2 ^ (m + 2) = j := by
        have : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
        exact Nat.mod_eq_of_lt (by omega)
      rw [hlow, htop1, htop2, h4k]
      simp [show 2 ^ (m + 1) ≤ j + 2 ^ (m + 1) by omega, show ¬ (2 ^ (m + 1) ≤ j) by omega]
    rw [hjSum]; omega

/-- Exact 1-step recurrence for `gTemp (k + 1) i j` when `i, j < 2^(k+1)`. -/
theorem gTemp_succ (k : ℕ) {i j : ℕ} (hi : i < 2 ^ (k + 1)) (hj : j < 2 ^ (k + 1)) :
    let h := 2 ^ k
    gTemp (k + 1) i j =
      gTemp k (i % h) (j % h) + 3 * tempCount (2 * h) + 10 * h ^ 2 +
        (if h ≤ i then h ^ 2 else 0) + (if h ≤ j then h ^ 2 else 0) := by
  intro h
  have hh1 : 1 ≤ h := Nat.one_le_two_pow
  have h2k1 : 2 ^ (k + 1) = 2 * h := by dsimp only [h]; ring
  have h4k : 4 ^ k = h ^ 2 := by
    dsimp only [h]; rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
  have hbitSum : ∀ x, x < 2 ^ (k + 1) →
      (∑ r ∈ Finset.range (k + 2), if 2 ^ r ≤ x % 2 ^ (r + 1) then 4 ^ r else 0) =
      (∑ r ∈ Finset.range (k + 1), if 2 ^ r ≤ (x % h) % 2 ^ (r + 1) then 4 ^ r else 0) +
        if h ≤ x then h ^ 2 else 0 := by
    intro x hx
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have htop1 : (if 2 ^ (k + 1) ≤ x % 2 ^ (k + 2) then 4 ^ (k + 1) else 0) = 0 := by
      have : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      rw [Nat.mod_eq_of_lt (by omega)]; simp [show ¬ (2 ^ (k + 1) ≤ x) by omega]
    have htop2 : (if 2 ^ k ≤ (x % h) % 2 ^ (k + 1) then 4 ^ k else 0) = 0 := by
      have hlt : x % h < h := Nat.mod_lt x (by omega)
      rw [Nat.mod_eq_of_lt (by omega)]; simp [show ¬ (2 ^ k ≤ x % h) by omega]
    have hmid : (if 2 ^ k ≤ x % 2 ^ (k + 1) then 4 ^ k else 0) =
        if h ≤ x then h ^ 2 else 0 := by rw [Nat.mod_eq_of_lt hx, h4k]
    have hlow :
        ∑ r ∈ Finset.range k, (if 2 ^ r ≤ x % 2 ^ (r + 1) then 4 ^ r else 0) =
        ∑ r ∈ Finset.range k, (if 2 ^ r ≤ (x % h) % 2 ^ (r + 1) then 4 ^ r else 0) := by
      apply Finset.sum_congr rfl
      intro r hr
      have hrk : r < k := Finset.mem_range.mp hr
      rw [Nat.mod_mod_of_dvd x (pow_dvd_pow 2 (by omega))]
    rw [htop1, htop2, hmid, hlow, Nat.add_zero, Nat.add_zero]
  cases k with
  | zero =>
    have hi2 : i = 0 ∨ i = 1 := by omega
    have hj2 : j = 0 ∨ j = 1 := by omega
    rcases hi2 with rfl | rfl <;> rcases hj2 with rfl | rfl <;> decide
  | succ m =>
    rw [gTemp_succ_eq (m + 1), gTemp_succ_eq m]
    have h2k_eq : 2 ^ (m + 1) = h := rfl
    rw [hbitSum i hi, hbitSum j hj, Finset.sum_range_succ, h2k1, h2k_eq]
    have hsum_le : ∑ r ∈ Finset.range (m + 1), 4 * tempCount (2 ^ r) ≤ 4 * tempCount h :=
      sum_tempCount_le (m + 1)
    have hT2h : tempCount (2 * h) = 8 * tempCount h + (2 * h) ^ 2 := tempCount_two_mul hh1
    have hsub1 : ∑ r ∈ Finset.range (m + 1), 4 * tempCount (2 ^ r) ≤ 4 * tempCount h + 2 * h ^ 2 :=
      by omega
    have hsub2 : (∑ r ∈ Finset.range (m + 1), 4 * tempCount (2 ^ r)) + 4 * tempCount h ≤
        4 * tempCount (2 * h) + 2 * (2 * h) ^ 2 := by omega
    zify [hsub1, hsub2]
    have hT2hZ : (tempCount (2 * h) : ℤ) = 8 * (tempCount h : ℤ) + (2 * (h : ℤ)) ^ 2 := by
      exact_mod_cast hT2h
    linarith

/-- Bottom-half row shift for `gTemp`: `gTemp k (i + 2^k) j = gTemp k i j + (2^k)^2`. -/
theorem gTemp_add_bottom (k : ℕ) {i j : ℕ} (hi : i < 2 ^ k) :
    gTemp k (i + 2 ^ k) j = gTemp k i j + (2 ^ k) ^ 2 := by
  cases k with
  | zero =>
    have hi0 : i = 0 := by omega
    subst hi0
    rw [gTemp_zero, gTemp_zero]
    simp; omega
  | succ m =>
    rw [gTemp_succ_eq, gTemp_succ_eq]
    have h4k : 4 ^ (m + 1) = (2 ^ (m + 1)) ^ 2 := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul]; congr 1; ring
    have hiSum :
        (∑ r ∈ Finset.range (m + 2), if 2 ^ r ≤ (i + 2 ^ (m + 1)) % 2 ^ (r + 1) then 4 ^ r else 0) =
        (∑ r ∈ Finset.range (m + 2), if 2 ^ r ≤ i % 2 ^ (r + 1) then 4 ^ r else 0) +
          (2 ^ (m + 1)) ^ 2 := by
      rw [Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ _ (m + 1)]
      have hlow :
          ∑ r ∈ Finset.range (m + 1),
            (if 2 ^ r ≤ (i + 2 ^ (m + 1)) % 2 ^ (r + 1) then 4 ^ r else 0) =
          ∑ r ∈ Finset.range (m + 1), (if 2 ^ r ≤ i % 2 ^ (r + 1) then 4 ^ r else 0) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hrk : r < m + 1 := Finset.mem_range.mp hr
        rcases pow_dvd_pow 2 (show r + 1 ≤ m + 1 by omega) with ⟨q, hq⟩
        rw [hq, Nat.add_mul_mod_self_left]
      have h2k1 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      have htop1 : (i + 2 ^ (m + 1)) % 2 ^ (m + 2) = i + 2 ^ (m + 1) := Nat.mod_eq_of_lt (by omega)
      have htop2 : i % 2 ^ (m + 2) = i := Nat.mod_eq_of_lt (by omega)
      rw [hlow, htop1, htop2, h4k]
      simp [show 2 ^ (m + 1) ≤ i + 2 ^ (m + 1) by omega, show ¬ (2 ^ (m + 1) ≤ i) by omega]
    rw [hiSum]; omega

end AlgebraicRecurrences

/-! ### Part 2: Exact Prefix/Suffix Footprints of `A[i, j]` and `B[i, j]` in `rmmTrace k` -/

section RmmInputFootprints

theorem filter_isAddrA_call (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    (rmmCall k path ar ac br bc).toFinset.filter (fun x ↦ isAddrA x = true) =
      rmmBlockA ar ac (2 ^ k) := by
  rw [rmmCall_toFinset_eq]
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨(hA | hB) | hT, his⟩
    · exact hA
    · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, rfl⟩; simp [isAddrA] at his
    · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, rfl⟩; simp [isAddrA] at his
  · intro hA
    rcases mem_rmmBlockA.mp hA with ⟨i, hi, j, hj, rfl⟩
    exact ⟨Or.inl (Or.inl (mem_rmmBlockA.mpr ⟨i, hi, j, hj, rfl⟩)), rfl⟩

theorem filter_isAddrB_call (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    (rmmCall k path ar ac br bc).toFinset.filter (fun x ↦ isAddrB x = true) =
      rmmBlockB br bc (2 ^ k) := by
  rw [rmmCall_toFinset_eq]
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨(hA | hB) | hT, his⟩
    · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, rfl⟩; simp [isAddrB] at his
    · exact hB
    · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, rfl⟩; simp [isAddrB] at his
  · intro hB
    rcases mem_rmmBlockB.mp hB with ⟨i, hi, j, hj, rfl⟩
    exact ⟨Or.inl (Or.inr (mem_rmmBlockB.mpr ⟨i, hi, j, hj, rfl⟩)), rfl⟩

theorem filter_isAddrT_call (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) :
    (rmmCall k path ar ac br bc).toFinset.filter (fun x ↦ isAddrT x = true) =
      rmmTempSet k path := by
  rw [rmmCall_toFinset_eq]
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨(hA | hB) | hT, his⟩
    · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, rfl⟩; simp [isAddrT] at his
    · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, rfl⟩; simp [isAddrT] at his
    · exact hT
  · intro hT
    rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩
    exact ⟨Or.inr hT, by rw [hEq]; rfl⟩

theorem filter_isAddrA_addLoop (p1 p2 pC : List (Fin 8)) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).toFinset.filter (fun x ↦ isAddrA x = true) = ∅ := by
  rw [rmmAddLoop_toFinset, Finset.filter_eq_empty_iff]
  intro x hx
  simp only [Finset.mem_union] at hx
  rcases hx with (h1 | h1) | h1
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, rfl⟩; simp [isAddrA]
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, rfl⟩; simp [isAddrA]
  · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; simp [isAddrA]

theorem filter_isAddrB_addLoop (p1 p2 pC : List (Fin 8)) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).toFinset.filter (fun x ↦ isAddrB x = true) = ∅ := by
  rw [rmmAddLoop_toFinset, Finset.filter_eq_empty_iff]
  intro x hx
  simp only [Finset.mem_union] at hx
  rcases hx with (h1 | h1) | h1
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, rfl⟩; simp [isAddrB]
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, rfl⟩; simp [isAddrB]
  · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; simp [isAddrB]

theorem filter_isAddrT_addLoop (p1 p2 pC : List (Fin 8)) (cr cc h : ℕ) :
    (rmmAddLoop p1 p2 pC cr cc h).toFinset.filter (fun x ↦ isAddrT x = true) =
      rmmOutSet p1 h ∪ rmmOutSet p2 h ∪ rmmOutSetOff pC cr cc h := by
  rw [rmmAddLoop_toFinset]
  ext x
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · exact fun h' ↦ h'.1
  · intro hx
    refine ⟨hx, ?_⟩
    rcases hx with (h1 | h1) | h1
    · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, rfl⟩; rfl
    · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, rfl⟩; rfl
    · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, rfl⟩; rfl

private theorem filter_shift_card {path : List (Fin 8)} {ar ac br bc : ℕ} {p : RmmAddr → Bool}
    (hp : ∀ x, p (rmmShift path ar ac br bc x) = p x) (s : Finset RmmAddr) :
    ((s.image (rmmShift path ar ac br bc)).filter (fun x ↦ p x = true)).card =
      (s.filter (fun x ↦ p x = true)).card := by
  have heq : (s.image (rmmShift path ar ac br bc)).filter (fun x ↦ p x = true) =
      (s.filter (fun x ↦ p x = true)).image (rmmShift path ar ac br bc) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hpy⟩; exact ⟨x, ⟨hx, by rwa [hp] at hpy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [hp]⟩
  rw [heq]
  exact Finset.card_image_of_injective _ (rmmShift_injective ..)

theorem isAddrA_shift (path : List (Fin 8)) (ar ac br bc : ℕ) (x : RmmAddr) :
    isAddrA (rmmShift path ar ac br bc x) = isAddrA x := by cases x <;> rfl

theorem isAddrB_shift (path : List (Fin 8)) (ar ac br bc : ℕ) (x : RmmAddr) :
    isAddrB (rmmShift path ar ac br bc x) = isAddrB x := by cases x <;> rfl

theorem isAddrT_shift (path : List (Fin 8)) (ar ac br bc : ℕ) (x : RmmAddr) :
    isAddrT (rmmShift path ar ac br bc x) = isAddrT x := by cases x <;> rfl

theorem rmmOutSet_image_shift (path : List (Fin 8)) (ar ac br bc n : ℕ) :
    (rmmOutSet [] n).image (rmmShift path ar ac br bc) = rmmOutSet path n := by
  ext y
  simp only [Finset.mem_image, mem_rmmOutSet]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩; exact ⟨i, hi, j, hj, by simp⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨RmmAddr.T [] i j, ⟨i, hi, j, hj, rfl⟩, by simp⟩

theorem rmmBlockA_image_shift (path : List (Fin 8)) (ar ac br bc n : ℕ) :
    (rmmBlockA 0 0 n).image (rmmShift path ar ac br bc) = rmmBlockA ar ac n := by
  ext y
  simp only [Finset.mem_image, mem_rmmBlockA]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩; exact ⟨i, hi, j, hj, by simp⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨RmmAddr.A i j, ⟨i, hi, j, hj, by simp⟩, by simp⟩

theorem rmmBlockB_image_shift (path : List (Fin 8)) (ar ac br bc n : ℕ) :
    (rmmBlockB 0 0 n).image (rmmShift path ar ac br bc) = rmmBlockB br bc n := by
  ext y
  simp only [Finset.mem_image, mem_rmmBlockB]
  constructor
  · rintro ⟨_, ⟨i, hi, j, hj, rfl⟩, rfl⟩; exact ⟨i, hi, j, hj, by simp⟩
  · rintro ⟨i, hi, j, hj, rfl⟩; exact ⟨RmmAddr.B i j, ⟨i, hi, j, hj, by simp⟩, by simp⟩

theorem preA_call_T_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    ((prefixBeforeFirst (rmmCall k path ar ac br bc)
        (RmmAddr.A (ar + i) (ac + j))).toFinset.filter (fun x ↦ isAddrT x = true)).card =
      ((prefixBeforeFirst (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar + i) (ac + j) =
      rmmShift path ar ac br bc (RmmAddr.A i j) from rfl,
    prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  exact filter_shift_card (isAddrT_shift path ar ac br bc) _

theorem sufA_call_T_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    (((suffixFromLast (rmmCall k path ar ac br bc)
        (RmmAddr.A (ar + i) (ac + j))).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
        rmmOutSet path (2 ^ k)).card =
      (((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] (2 ^ k)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar + i) (ac + j) =
      rmmShift path ar ac br bc (RmmAddr.A i j) from rfl,
    suffixFromLast_map (rmmShift_injective ..), list_toFinset_map,
      ← rmmOutSet_image_shift path ar ac br bc]
  have hf : ((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.image
      (rmmShift path ar ac br bc)).filter (fun x ↦ isAddrT x = true) =
      ((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)).image (rmmShift path ar ac br bc) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hpy⟩; exact ⟨x, ⟨hx, by rwa [isAddrT_shift] at hpy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [isAddrT_shift]⟩
  rw [hf, ← Finset.image_union]
  exact Finset.card_image_of_injective _ (rmmShift_injective ..)

theorem preA_call_B_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    ((prefixBeforeFirst (rmmCall k path ar ac br bc)
        (RmmAddr.A (ar + i) (ac + j))).toFinset.filter (fun x ↦ isAddrB x = true)).card =
      ((prefixBeforeFirst (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrB x = true)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar + i) (ac + j) =
      rmmShift path ar ac br bc (RmmAddr.A i j) from rfl,
    prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  exact filter_shift_card (isAddrB_shift path ar ac br bc) _

theorem sufA_call_B_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    ((suffixFromLast (rmmCall k path ar ac br bc)
        (RmmAddr.A (ar + i) (ac + j))).toFinset.filter (fun x ↦ isAddrB x = true)).card =
      ((suffixFromLast (rmmTrace k) (RmmAddr.A i j)).toFinset.filter
        (fun x ↦ isAddrB x = true)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.A (ar + i) (ac + j) =
      rmmShift path ar ac br bc (RmmAddr.A i j) from rfl,
    suffixFromLast_map (rmmShift_injective ..), list_toFinset_map]
  exact filter_shift_card (isAddrB_shift path ar ac br bc) _

theorem preB_call_T_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    ((prefixBeforeFirst (rmmCall k path ar ac br bc)
        (RmmAddr.B (br + i) (bc + j))).toFinset.filter (fun x ↦ isAddrT x = true)).card =
      ((prefixBeforeFirst (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br + i) (bc + j) =
      rmmShift path ar ac br bc (RmmAddr.B i j) from rfl,
    prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  exact filter_shift_card (isAddrT_shift path ar ac br bc) _

theorem sufB_call_T_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    (((suffixFromLast (rmmCall k path ar ac br bc)
        (RmmAddr.B (br + i) (bc + j))).toFinset.filter (fun x ↦ isAddrT x = true)) ∪
        rmmOutSet path (2 ^ k)).card =
      (((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)) ∪ rmmOutSet [] (2 ^ k)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br + i) (bc + j) =
      rmmShift path ar ac br bc (RmmAddr.B i j) from rfl,
    suffixFromLast_map (rmmShift_injective ..), list_toFinset_map,
      ← rmmOutSet_image_shift path ar ac br bc]
  have hf : ((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.image
      (rmmShift path ar ac br bc)).filter (fun x ↦ isAddrT x = true) =
      ((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrT x = true)).image (rmmShift path ar ac br bc) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hpy⟩; exact ⟨x, ⟨hx, by rwa [isAddrT_shift] at hpy⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hpx⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by rwa [isAddrT_shift]⟩
  rw [hf, ← Finset.image_union]
  exact Finset.card_image_of_injective _ (rmmShift_injective ..)

theorem preB_call_A_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    ((prefixBeforeFirst (rmmCall k path ar ac br bc)
        (RmmAddr.B (br + i) (bc + j))).toFinset.filter (fun x ↦ isAddrA x = true)).card =
      ((prefixBeforeFirst (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrA x = true)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br + i) (bc + j) =
      rmmShift path ar ac br bc (RmmAddr.B i j) from rfl,
    prefixBeforeFirst_map (rmmShift_injective ..), list_toFinset_map]
  exact filter_shift_card (isAddrA_shift path ar ac br bc) _

theorem sufB_call_A_card (k : ℕ) (path : List (Fin 8)) (ar ac br bc : ℕ) {i j : ℕ} :
    ((suffixFromLast (rmmCall k path ar ac br bc)
        (RmmAddr.B (br + i) (bc + j))).toFinset.filter (fun x ↦ isAddrA x = true)).card =
      ((suffixFromLast (rmmTrace k) (RmmAddr.B i j)).toFinset.filter
        (fun x ↦ isAddrA x = true)).card := by
  rw [rmmCall_eq_map_rmmTrace, show RmmAddr.B (br + i) (bc + j) =
      rmmShift path ar ac br bc (RmmAddr.B i j) from rfl,
    suffixFromLast_map (rmmShift_injective ..), list_toFinset_map]
  exact filter_shift_card (isAddrA_shift path ar ac br bc) _

/-- Helper: every element of `prefixBeforeFirst tr x` or `suffixFromLast tr x` lies in `tr`. -/
theorem prefixBeforeFirst_subset {α : Type} [DecidableEq α] (tr : List α) (x : α) :
    (prefixBeforeFirst tr x).toFinset ⊆ tr.toFinset := fun _ hy ↦
  List.mem_toFinset.mpr (mem_of_mem_prefixBeforeFirst (List.mem_toFinset.mp hy))

theorem suffixFromLast_subset {α : Type} [DecidableEq α] (tr : List α) (x : α) :
    (suffixFromLast tr x).toFinset ⊆ tr.toFinset := fun _ hy ↦
  List.mem_toFinset.mpr (mem_of_mem_suffixFromLast (List.mem_toFinset.mp hy))

theorem child_T_subset_tempSet (k : ℕ) (c : Fin 8) (ar ac br bc : ℕ) (x : RmmAddr) :
    ((prefixBeforeFirst (rmmCall k [c] ar ac br bc) x).toFinset.filter
        (fun y ↦ isAddrT y = true)) ⊆ rmmTempSet k [c] ∧
    (((suffixFromLast (rmmCall k [c] ar ac br bc) x).toFinset.filter
        (fun y ↦ isAddrT y = true)) ∪ rmmOutSet [c] (2 ^ k)) ⊆ rmmTempSet k [c] := by
  constructor
  · intro y hy
    rw [Finset.mem_filter] at hy
    have h1 := prefixBeforeFirst_subset _ x hy.1
    rw [← filter_isAddrT_call k [c] ar ac br bc]
    exact Finset.mem_filter.mpr ⟨h1, hy.2⟩
  · refine Finset.union_subset ?_ (rmmOutSet_subset_rmmTempSet k [c])
    intro y hy
    rw [Finset.mem_filter] at hy
    have h1 := suffixFromLast_subset _ x hy.1
    rw [← filter_isAddrT_call k [c] ar ac br bc]
    exact Finset.mem_filter.mpr ⟨h1, hy.2⟩

theorem child_B_subset_block (k : ℕ) (c : Fin 8) (ar ac br bc : ℕ) (x : RmmAddr) :
    ((prefixBeforeFirst (rmmCall k [c] ar ac br bc) x).toFinset.filter
        (fun y ↦ isAddrB y = true)) ⊆ rmmBlockB br bc (2 ^ k) ∧
    ((suffixFromLast (rmmCall k [c] ar ac br bc) x).toFinset.filter
        (fun y ↦ isAddrB y = true)) ⊆ rmmBlockB br bc (2 ^ k) := by
  constructor <;> intro y hy <;> rw [Finset.mem_filter] at hy <;>
    rw [← filter_isAddrB_call k [c] ar ac br bc]
  · exact Finset.mem_filter.mpr ⟨prefixBeforeFirst_subset _ x hy.1, hy.2⟩
  · exact Finset.mem_filter.mpr ⟨suffixFromLast_subset _ x hy.1, hy.2⟩

theorem child_A_subset_block (k : ℕ) (c : Fin 8) (ar ac br bc : ℕ) (x : RmmAddr) :
    ((prefixBeforeFirst (rmmCall k [c] ar ac br bc) x).toFinset.filter
        (fun y ↦ isAddrA y = true)) ⊆ rmmBlockA ar ac (2 ^ k) ∧
    ((suffixFromLast (rmmCall k [c] ar ac br bc) x).toFinset.filter
        (fun y ↦ isAddrA y = true)) ⊆ rmmBlockA ar ac (2 ^ k) := by
  constructor <;> intro y hy <;> rw [Finset.mem_filter] at hy <;>
    rw [← filter_isAddrA_call k [c] ar ac br bc]
  · exact Finset.mem_filter.mpr ⟨prefixBeforeFirst_subset _ x hy.1, hy.2⟩
  · exact Finset.mem_filter.mpr ⟨suffixFromLast_subset _ x hy.1, hy.2⟩

theorem rmmBlockA_disjoint_of_range {ar1 ac1 ar2 ac2 h : ℕ}
    (hdisj : (ar1 + h ≤ ar2 ∨ ar2 + h ≤ ar1) ∨ (ac1 + h ≤ ac2 ∨ ac2 + h ≤ ac1)) :
    Disjoint (rmmBlockA ar1 ac1 h) (rmmBlockA ar2 ac2 h) :=
  Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases mem_rmmBlockA.mp h1 with ⟨i1, hi1, j1, hj1, rfl⟩
    rcases mem_rmmBlockA.mp h2 with ⟨i2, hi2, j2, hj2, hEq⟩
    simp only [RmmAddr.A.injEq] at hEq; omega

theorem rmmBlockB_disjoint_of_range {br1 bc1 br2 bc2 h : ℕ}
    (hdisj : (br1 + h ≤ br2 ∨ br2 + h ≤ br1) ∨ (bc1 + h ≤ bc2 ∨ bc2 + h ≤ bc1)) :
    Disjoint (rmmBlockB br1 bc1 h) (rmmBlockB br2 bc2 h) :=
  Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    rcases mem_rmmBlockB.mp h1 with ⟨i1, hi1, j1, hj1, rfl⟩
    rcases mem_rmmBlockB.mp h2 with ⟨i2, hi2, j2, hj2, hEq⟩
    simp only [RmmAddr.B.injEq] at hEq; omega

/-- Helper: membership of `A i j` in `rmmCall k path ar ac br bc` iff `ar ≤ i < ar + 2^k` and
`ac ≤ j < ac + 2^k`. -/
theorem mem_rmmCall_A_iff (k : ℕ) (path : List (Fin 8)) (ar ac br bc i j : ℕ) :
    RmmAddr.A i j ∈ rmmCall k path ar ac br bc ↔
      ar ≤ i ∧ i < ar + 2 ^ k ∧ ac ≤ j ∧ j < ac + 2 ^ k := by
  rw [← List.mem_toFinset, rmmCall_toFinset_eq]
  simp only [Finset.mem_union, mem_rmmBlockA]
  constructor
  · rintro ((⟨a, ha, b, hb, hEq⟩ | hB) | hT)
    · simp only [RmmAddr.A.injEq] at hEq; omega
    · rcases mem_rmmBlockB.mp hB with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
    · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · intro h
    exact Or.inl (Or.inl ⟨i - ar, by omega, j - ac, by omega, by congr 1 <;> omega⟩)

/-- Helper: membership of `B i j` in `rmmCall k path ar ac br bc` iff `br ≤ i < br + 2^k` and
`bc ≤ j < bc + 2^k`. -/
theorem mem_rmmCall_B_iff (k : ℕ) (path : List (Fin 8)) (ar ac br bc i j : ℕ) :
    RmmAddr.B i j ∈ rmmCall k path ar ac br bc ↔
      br ≤ i ∧ i < br + 2 ^ k ∧ bc ≤ j ∧ j < bc + 2 ^ k := by
  rw [← List.mem_toFinset, rmmCall_toFinset_eq]
  simp only [Finset.mem_union, mem_rmmBlockB]
  constructor
  · rintro ((hA | ⟨a, ha, b, hb, hEq⟩) | hT)
    · rcases mem_rmmBlockA.mp hA with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
    · simp only [RmmAddr.B.injEq] at hEq; omega
    · rcases mem_rmmTempSet_prefix hT with ⟨_, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · intro h
    exact Or.inl (Or.inr ⟨i - br, by omega, j - bc, by omega, by congr 1 <;> omega⟩)

theorem not_mem_rmmAddLoop_A (p1 p2 pC : List (Fin 8)) (cr cc h i j : ℕ) :
    RmmAddr.A i j ∉ rmmAddLoop p1 p2 pC cr cc h := by
  intro hmem
  rw [← List.mem_toFinset, rmmAddLoop_toFinset] at hmem
  simp only [Finset.mem_union] at hmem
  rcases hmem with (h1 | h1) | h1
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq

theorem not_mem_rmmAddLoop_B (p1 p2 pC : List (Fin 8)) (cr cc h i j : ℕ) :
    RmmAddr.B i j ∉ rmmAddLoop p1 p2 pC cr cc h := by
  intro hmem
  rw [← List.mem_toFinset, rmmAddLoop_toFinset] at hmem
  simp only [Finset.mem_union] at hmem
  rcases hmem with (h1 | h1) | h1
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmOutSet.mp h1 with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq
  · rcases mem_rmmOutSetOff.mp h1 with ⟨_, _, _, _, hEq⟩; exact RmmAddr.noConfusion hEq


end RmmInputFootprints

end Papers.arxiv_2203_02536
