module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tomislav Došlić, Luka Podrug, "Tilings of a Honeycomb Strip and Higher Order Fibonacci Numbers",
arXiv:2203.11761 (v1), https://arxiv.org/abs/2203.11761. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2203_11761.TribonacciTilings

/-!
# Refined Tribonacci Tilings: Recurrences, Convolutions, and Binomial Formulas

Formalization of the refined enumeration results in Section 5 of Došlić and Podrug
(`arXiv:2203.11761v1`), covering the refined arrays $t_{n,k}$ (by trimers), $u_{n,k}$ (by slanted
dimers), $v_{n,k}$ (by monomers, OEIS A104578), and $g_n^{k,l}$ (by both trimers and slanted
dimers).

## Main declarations

* `triTilingTrimerCount_recurrence`, `triTilingDimerCount_recurrence`,
  `triTilingMonomerCount_recurrence`, `table5_initial_values`: recurrences (5.2)–(5.4) and Table 5.
* `triTilingTrimerCount_zero_right`, `triTilingDimerCount_zero_right`,
  `triTilingMonomerCount_zero_right`: $t_{n,0} = F_{n+1}$, $u_{n,0} = N_n$, $v_{n,0} = P_{n+3}$.
* `compTuples`, `posCompTuples`, `triTilingTrimerCount_eq_sum_fib`,
  `tribonacci_add_two_eq_sum_fib`, `triTilingDimerCount_eq_sum_narayanaCow`,
  `triTilingMonomerCount_eq_sum_padovan`: Theorems 9, 10, 11 (convolutions).
* `triTilingExactCount_eq_choose`, `tribonacci_add_two_eq_sum_choose`,
  `triTilingTrimerCount_eq_sum_choose`, `triTilingDimerCount_eq_sum_choose`: Theorem 12 & Cor. 1.

## Source correspondence

Source: Tomislav Došlić, Luka Podrug, *Tilings of a Honeycomb Strip and Higher Order Fibonacci
Numbers*, arXiv:2203.11761v1, Section 5 (lines 1368–1599):
* Lines 1368–1461 & Table 5: recurrences (5.2)–(5.4),
  `table5_initial_values`, and omitted-tile specializations.
* Lines 1462–1528 (Theorems 9–11): `triTilingTrimerCount_eq_sum_fib`,
  `tribonacci_add_two_eq_sum_fib`, `triTilingDimerCount_eq_sum_narayanaCow`,
  `triTilingMonomerCount_eq_sum_padovan`.
* Lines 1536–1598 (Theorem 12 & Corollary 1): `triTilingExactCount_eq_choose`,
  `tribonacci_add_two_eq_sum_choose`, `triTilingTrimerCount_eq_sum_choose`,
  `triTilingDimerCount_eq_sum_choose`.

## Formalization Notes

* Line 1538 (, Theorem 12) of `arXiv:2203.11761v1` prints "$n - 2k - l$
  monomers" (the total tile count) instead of "$n - 3k - 2l$ monomers" (as defined on line 1374
  and used on lines 1544 and 1547). The binomial formula itself requires no modification.
-/

@[expose] public section

namespace Papers.arxiv_2203_11761

open Finset

/-! ### 1. Recurrences (5.2)–(5.4), Table 5, and Omitted-Tile Specializations -/

section Enumerations

private lemma triTilingCount_eq_zero_of_bound {n : ℕ} {P : Finpartition (Finset.Icc 1 n) → Prop}
    [DecidablePred P] (hP : ∀ T ∈ triTilings n, P T → False) :
    #((triTilings n).filter P) = 0 :=
  Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦
    let ⟨hTm, hPT⟩ := Finset.mem_filter.mp hT; hP T hTm hPT)

theorem triTilingTrimerCount_eq_zero_of_lt {n k : ℕ} (h : n < 3 * k) :
    triTilingTrimerCount n k = 0 :=
  triTilingCount_eq_zero_of_bound fun _ hTm _ ↦ by
    have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hTm); omega

theorem triTilingDimerCount_eq_zero_of_lt {n k : ℕ} (h : n < 2 * k) :
    triTilingDimerCount n k = 0 :=
  triTilingCount_eq_zero_of_bound fun _ hTm _ ↦ by
    have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hTm); omega

theorem triTilingMonomerCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    triTilingMonomerCount n k = 0 :=
  triTilingCount_eq_zero_of_bound fun _ hTm _ ↦ by
    have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hTm); omega

theorem triTilingExactCount_eq_zero_of_lt {n k l : ℕ} (h : n < 3 * k + 2 * l) :
    triTilingExactCount n k l = 0 :=
  triTilingCount_eq_zero_of_bound fun _ hTm ⟨_, _⟩ ↦ by
    have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hTm); omega

/-- Recurrence (5.2) in shifted indices: $t_{n+3,k+1} = t_{n+2,k+1} + t_{n+1,k+1} + t_{n,k}$. -/
theorem triTilingTrimerCount_add_three_add_one (n k : ℕ) :
    triTilingTrimerCount (n + 3) (k + 1) =
      triTilingTrimerCount (n + 2) (k + 1) + triTilingTrimerCount (n + 1) (k + 1) +
        triTilingTrimerCount n k := by
  simp only [triTilingTrimerCount_eq_card_triWords]; rw [card_triWords_filter_add_three]
  simp only [List.map_cons, List.sum_cons, TriBlock.trimers_M, TriBlock.trimers_D,
    TriBlock.trimers_T, zero_add, Nat.add_comm 1, add_left_inj]

/-- Recurrence (5.2): $t_{n,k} = t_{n-1,k} + t_{n-2,k} + t_{n-3,k-1}$ for `3 ≤ n`, `1 ≤ k`. -/
theorem triTilingTrimerCount_recurrence {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    triTilingTrimerCount n k =
      triTilingTrimerCount (n - 1) k + triTilingTrimerCount (n - 2) k +
        triTilingTrimerCount (n - 3) (k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using triTilingTrimerCount_add_three_add_one m j

/-- Recurrence (5.3) in shifted indices: $u_{n+3,k+1} = u_{n+2,k+1} + u_{n+1,k} + u_{n,k+1}$. -/
theorem triTilingDimerCount_add_three_add_one (n k : ℕ) :
    triTilingDimerCount (n + 3) (k + 1) =
      triTilingDimerCount (n + 2) (k + 1) + triTilingDimerCount (n + 1) k +
        triTilingDimerCount n (k + 1) := by
  simp only [triTilingDimerCount_eq_card_triWords]; rw [card_triWords_filter_add_three]
  simp only [List.map_cons, List.sum_cons, TriBlock.dimers_M, TriBlock.dimers_D,
    TriBlock.dimers_T, zero_add, Nat.add_comm 1, add_left_inj]

/-- Recurrence (5.3): $u_{n,k} = u_{n-1,k} + u_{n-2,k-1} + u_{n-3,k}$ for `3 ≤ n`, `1 ≤ k`. -/
theorem triTilingDimerCount_recurrence {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    triTilingDimerCount n k =
      triTilingDimerCount (n - 1) k + triTilingDimerCount (n - 2) (k - 1) +
        triTilingDimerCount (n - 3) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using triTilingDimerCount_add_three_add_one m j

/-- Recurrence (5.4) in shifted indices: $v_{n+3,k+1} = v_{n+2,k} + v_{n+1,k+1} + v_{n,k+1}$. -/
theorem triTilingMonomerCount_add_three_add_one (n k : ℕ) :
    triTilingMonomerCount (n + 3) (k + 1) =
      triTilingMonomerCount (n + 2) k + triTilingMonomerCount (n + 1) (k + 1) +
        triTilingMonomerCount n (k + 1) := by
  simp only [triTilingMonomerCount_eq_card_triWords]; rw [card_triWords_filter_add_three]
  simp only [List.map_cons, List.sum_cons, TriBlock.monomers_M, TriBlock.monomers_D,
    TriBlock.monomers_T, zero_add, Nat.add_comm 1, add_left_inj]

/-- Recurrence (5.4): $v_{n,k} = v_{n-1,k-1} + v_{n-2,k} + v_{n-3,k}$ for `3 ≤ n`, `1 ≤ k`. -/
theorem triTilingMonomerCount_recurrence {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) :
    triTilingMonomerCount n k =
      triTilingMonomerCount (n - 1) (k - 1) + triTilingMonomerCount (n - 2) k +
        triTilingMonomerCount (n - 3) k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simpa using triTilingMonomerCount_add_three_add_one m j

private lemma triTilingTrimerCount_add_two_zero (n : ℕ) :
    triTilingTrimerCount (n + 2) 0 =
      triTilingTrimerCount (n + 1) 0 + triTilingTrimerCount n 0 := by
  induction n with
  | zero => simp only [triTilingTrimerCount_eq_card_triWords]; decide
  | succ m ih =>
    simp only [triTilingTrimerCount_eq_card_triWords] at ih ⊢
    rw [show m + 1 + 2 = m + 3 by omega, card_triWords_filter_add_three]
    have hT : #((triWords m).filter fun L ↦ ((TriBlock.T :: L).map TriBlock.trimers).sum = 0) =
        0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
      have := (Finset.mem_filter.mp hL).2; simp at this)
    simp

/-- Omitted trimers: $t_{n,0} = F_{n+1}$. -/
@[simp] theorem triTilingTrimerCount_zero_right (n : ℕ) :
    triTilingTrimerCount n 0 = Nat.fib (n + 1) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => simp only [triTilingTrimerCount_eq_card_triWords]; decide
  | 1 => simp only [triTilingTrimerCount_eq_card_triWords]; decide
  | m + 2 =>
    rw [triTilingTrimerCount_add_two_zero, ih (m + 1) (by omega), ih m (by omega),
      show m + 2 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two (n := m + 1)]; omega

private lemma triTilingDimerCount_add_three_zero (n : ℕ) :
    triTilingDimerCount (n + 3) 0 =
      triTilingDimerCount (n + 2) 0 + triTilingDimerCount n 0 := by
  simp only [triTilingDimerCount_eq_card_triWords]; rw [card_triWords_filter_add_three]
  have hD : #((triWords (n + 1)).filter fun L ↦
      ((TriBlock.D :: L).map TriBlock.dimers).sum = 0) = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
      have := (Finset.mem_filter.mp hL).2; simp at this)
  simp

/-- Omitted slanted dimers: $u_{n,0} = N_n$ (Narayana's cows sequence). -/
@[simp] theorem triTilingDimerCount_zero_right (n : ℕ) :
    triTilingDimerCount n 0 = narayanaCow n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => simp only [triTilingDimerCount_eq_card_triWords]; decide
  | 1 => simp only [triTilingDimerCount_eq_card_triWords]; decide
  | 2 => simp only [triTilingDimerCount_eq_card_triWords]; decide
  | m + 3 =>
    rw [triTilingDimerCount_add_three_zero, ih (m + 2) (by omega), ih m (by omega),
      narayanaCow_add_three]

private lemma triTilingMonomerCount_add_three_zero (n : ℕ) :
    triTilingMonomerCount (n + 3) 0 =
      triTilingMonomerCount (n + 1) 0 + triTilingMonomerCount n 0 := by
  simp only [triTilingMonomerCount_eq_card_triWords]; rw [card_triWords_filter_add_three]
  have hM : #((triWords (n + 2)).filter fun L ↦
      ((TriBlock.M :: L).map TriBlock.monomers).sum = 0) = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun L hL ↦ by
      have := (Finset.mem_filter.mp hL).2; simp at this)
  simp

/-- Omitted monomers: $v_{n,0} = P_{n+3}$ (Padovan sequence). -/
@[simp] theorem triTilingMonomerCount_zero_right (n : ℕ) :
    triTilingMonomerCount n 0 = padovan (n + 3) := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  match n with
  | 0 => simp only [triTilingMonomerCount_eq_card_triWords]; decide
  | 1 => simp only [triTilingMonomerCount_eq_card_triWords]; decide
  | 2 => simp only [triTilingMonomerCount_eq_card_triWords]; decide
  | m + 3 =>
    rw [triTilingMonomerCount_add_three_zero, ih (m + 1) (by omega), ih m (by omega),
      show m + 3 + 3 = (m + 3) + 3 by omega, padovan_add_three]; rfl

/-- Verification of Table 5: initial rows `0 ≤ n ≤ 8` for
`t_{n,k}`, `u_{n,k}`, and `v_{n,k}`. -/
theorem table5_initial_values :
    (List.range 9).map (fun n ↦ (List.range (n / 3 + 1)).map (triTilingTrimerCount n)) =
      [[1], [1], [2], [3, 1], [5, 2], [8, 5], [13, 10, 1], [21, 20, 3], [34, 38, 9]] ∧
    (List.range 9).map (fun n ↦ (List.range (n / 2 + 1)).map (triTilingDimerCount n)) =
      [[1], [1], [1, 1], [2, 2], [3, 3, 1], [4, 6, 3], [6, 11, 6, 1], [9, 18, 13, 4],
        [13, 30, 27, 10, 1]] ∧
    (List.range 9).map (fun n ↦ (List.range (n + 1)).map (triTilingMonomerCount n)) =
      [[1], [0, 1], [1, 0, 1], [1, 2, 0, 1], [1, 2, 3, 0, 1], [2, 3, 3, 4, 0, 1],
        [2, 6, 6, 4, 5, 0, 1], [3, 7, 12, 10, 5, 6, 0, 1], [4, 12, 16, 20, 15, 6, 7, 0, 1]] := by
  have ht : ∀ n, triTilingTrimerCount n =
      fun k ↦ #((triWords n).filter fun L ↦ (L.map TriBlock.trimers).sum = k) :=
    fun n ↦ funext (triTilingTrimerCount_eq_card_triWords n)
  have hu : ∀ n, triTilingDimerCount n =
      fun k ↦ #((triWords n).filter fun L ↦ (L.map TriBlock.dimers).sum = k) :=
    fun n ↦ funext (triTilingDimerCount_eq_card_triWords n)
  have hv : ∀ n, triTilingMonomerCount n =
      fun k ↦ #((triWords n).filter fun L ↦ (L.map TriBlock.monomers).sum = k) :=
    fun n ↦ funext (triTilingMonomerCount_eq_card_triWords n)
  have ht07 : (List.range 8).map (fun n ↦ (List.range (n / 3 + 1)).map (triTilingTrimerCount n)) =
      [[1], [1], [2], [3, 1], [5, 2], [8, 5], [13, 10, 1], [21, 20, 3]] := by
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    simp only [List.map_cons, List.map_nil, Nat.reduceDiv, Nat.reduceAdd, ht]; decide
  have ht8 : (List.range 3).map (triTilingTrimerCount 8) = [34, 38, 9] := by
    rw [show List.range 3 = [0, 1, 2] by decide]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨by rw [triTilingTrimerCount_zero_right]; decide, ?_, ?_⟩ <;>
      · rw [triTilingTrimerCount_recurrence (by omega) (by omega)]; simp only [ht]; decide
  have hu07 : (List.range 8).map (fun n ↦ (List.range (n / 2 + 1)).map (triTilingDimerCount n)) =
      [[1], [1], [1, 1], [2, 2], [3, 3, 1], [4, 6, 3], [6, 11, 6, 1], [9, 18, 13, 4]] := by
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    simp only [List.map_cons, List.map_nil, Nat.reduceDiv, Nat.reduceAdd, hu]; decide
  have hu8 : (List.range 5).map (triTilingDimerCount 8) = [13, 30, 27, 10, 1] := by
    rw [show List.range 5 = [0, 1, 2, 3, 4] by decide]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨by rw [triTilingDimerCount_zero_right]; decide, ?_, ?_, ?_, ?_⟩ <;>
      · rw [triTilingDimerCount_recurrence (by omega) (by omega)]; simp only [hu]; decide
  have hv07 : (List.range 8).map (fun n ↦ (List.range (n + 1)).map (triTilingMonomerCount n)) =
      [[1], [0, 1], [1, 0, 1], [1, 2, 0, 1], [1, 2, 3, 0, 1], [2, 3, 3, 4, 0, 1],
        [2, 6, 6, 4, 5, 0, 1], [3, 7, 12, 10, 5, 6, 0, 1]] := by
    rw [show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] by decide]
    simp only [List.map_cons, List.map_nil, Nat.reduceAdd, hv]; decide
  have hv8 : (List.range 9).map (triTilingMonomerCount 8) = [4, 12, 16, 20, 15, 6, 7, 0, 1] := by
    rw [show List.range 9 = [0, 1, 2, 3, 4, 5, 6, 7, 8] by decide]
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨by rw [triTilingMonomerCount_zero_right]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · rw [triTilingMonomerCount_recurrence (by omega) (by omega)]; simp only [hv]; decide
  rw [show List.range 9 = List.range 8 ++ [8] by decide, List.map_append, List.map_append,
    List.map_append, ht07, hu07, hv07]
  simp only [List.map_cons, List.map_nil, Nat.reduceDiv, Nat.reduceAdd, ht8, hu8, hv8]; decide

end Enumerations

/-! ### 2. Convolution Formulas (Theorems 9, 10, and 11) -/

section Convolutions

/-- The finite set of weak compositions `(i₀, ..., i_k)` of `m` into `k + 1` nonnegative parts. -/
def compTuples (k m : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (m + 1)).filter fun f ↦ ∑ j, f j = m

theorem compTuples_def (k m : ℕ) :
    compTuples k m =
      (Fintype.piFinset fun _ : Fin (k + 1) ↦ Finset.range (m + 1)).filter fun f ↦
        ∑ j, f j = m := rfl

@[simp, grind =] theorem mem_compTuples_iff {k m : ℕ} {f : Fin (k + 1) → ℕ} :
    f ∈ compTuples k m ↔ ∑ j, f j = m := by
  simp only [compTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum j
  have hle : f j ≤ ∑ i, f i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- The finite set of compositions `(i₀, ..., i_k)` of `m` into `k + 1` strictly positive
parts. -/
def posCompTuples (k m : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (compTuples k m).filter fun f ↦ ∀ j, 0 < f j

theorem posCompTuples_def (k m : ℕ) :
    posCompTuples k m = (compTuples k m).filter fun f ↦ ∀ j, 0 < f j := rfl

@[simp, grind =] theorem mem_posCompTuples_iff {k m : ℕ} {f : Fin (k + 1) → ℕ} :
    f ∈ posCompTuples k m ↔ (∀ j, 0 < f j) ∧ ∑ j, f j = m := by
  simp only [posCompTuples, Finset.mem_filter, mem_compTuples_iff, and_comm]

private def convPow (a : ℕ → ℕ) (k m : ℕ) : ℕ :=
  ∑ f ∈ compTuples k m, ∏ j : Fin (k + 1), a (f j)

private lemma convPow_zero (a : ℕ → ℕ) (m : ℕ) : convPow a 0 m = a m := by
  have heq : compTuples 0 m = {fun _ ↦ m} := by
    ext f; simp only [mem_compTuples_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ funext fun j ↦ by fin_cases j; simpa using h, fun h ↦ by subst h; simp⟩
  simp [convPow, heq]

private lemma convPow_succ (a : ℕ → ℕ) (k m : ℕ) :
    convPow a (k + 1) m = ∑ r ∈ Finset.range (m + 1), a r * convPow a k (m - r) := by
  simp only [convPow, Finset.mul_sum]; conv_rhs => rw [Finset.sum_sigma']
  symm; refine Finset.sum_bij (fun (p : Σ _ : ℕ, Fin (k + 1) → ℕ) _ ↦ Fin.cons p.1 p.2)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun f hf ↦ ?_) (fun _ _ ↦ by simp [Fin.prod_univ_succ])
  · simp only [Finset.mem_sigma, Finset.mem_range, mem_compTuples_iff] at hp ⊢
    rw [Fin.sum_univ_succ, Fin.cons_zero]; simp only [Fin.cons_succ, hp.2]; omega
  · have h0 : p₁.1 = p₂.1 := by simpa using congrArg (fun f ↦ f 0) h
    have htail : p₁.2 = p₂.2 := funext fun j ↦ by simpa using congrArg (fun f ↦ f j.succ) h
    rcases p₁ with ⟨x₁, g₁⟩; rcases p₂ with ⟨x₂, g₂⟩; subst h0; subst htail; rfl
  · rw [mem_compTuples_iff, Fin.sum_univ_succ] at hf
    refine ⟨⟨f 0, fun j ↦ f j.succ⟩, ?_, funext fun j ↦ Fin.cases (by simp) (fun _ ↦ by simp) j⟩
    simp only [Finset.mem_sigma, Finset.mem_range, mem_compTuples_iff]; exact ⟨by omega, by omega⟩

private lemma exists_unique_split_at_block (X : TriBlock) :
    ∀ (L : List TriBlock), X ∈ L →
      ∃! p : List TriBlock × List TriBlock, L = p.1 ++ X :: p.2 ∧ X ∉ p.1
  | [], h => by simp at h
  | b :: L, h => by
    by_cases hb : b = X
    · subst hb; refine ⟨([], L), ⟨rfl, by simp⟩, fun ⟨L₁, L₂⟩ ⟨heq, hnot⟩ ↦ ?_⟩
      cases L₁ with
      | nil => simp only [List.nil_append, List.cons.injEq, true_and] at heq; subst heq; rfl
      | cons b₁ L₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, _⟩
        exact absurd (List.mem_cons_self ..) hnot
    · have hL : X ∈ L := (List.mem_cons.mp h).resolve_left (Ne.symm hb)
      rcases exists_unique_split_at_block X L hL with ⟨⟨L₁, L₂⟩, ⟨hsplit, hnot⟩, huniq⟩
      refine ⟨(b :: L₁, L₂), ⟨by simp [hsplit], by simp [Ne.symm hb, hnot]⟩, ?_⟩
      rintro ⟨M₁, M₂⟩ ⟨heq, hnot'⟩
      cases M₁ with
      | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact absurd heq.1 hb
      | cons c M₁' =>
        simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htail⟩
        exact congrArg (fun q : List TriBlock × List TriBlock ↦ (b :: q.1, q.2))
          (huniq (M₁', M₂) ⟨htail, fun hmem ↦ hnot' (List.mem_cons_of_mem _ hmem)⟩)

private lemma count_block_eq_zero_iff (X : TriBlock) (L : List TriBlock) :
    L.count X = 0 ↔ X ∉ L := by simp [List.count_eq_zero]

private lemma length_mul_count_le_sum_length (X : TriBlock) :
    ∀ (L : List TriBlock), X.length * L.count X ≤ (L.map TriBlock.length).sum
  | [] => by simp
  | b :: L => by
    have ih := length_mul_count_le_sum_length X L
    cases X <;> cases b <;> simp at ih ⊢ <;> omega

private lemma card_triWords_count_block_eq_convPow (X : TriBlock) :
    ∀ (k n : ℕ), X.length * k ≤ n →
      #((triWords n).filter fun L ↦ L.count X = k) =
        convPow (fun r ↦ #((triWords r).filter fun L ↦ L.count X = 0)) k (n - X.length * k)
  | 0, n, _ => by rw [convPow_zero]; simp
  | k + 1, n, hkn => by
    have hkn' : X.length * k + X.length ≤ n := by simpa [Nat.mul_succ] using hkn
    rw [show n - X.length * (k + 1) = (n - X.length) - X.length * k by rw [Nat.mul_succ]; omega,
      convPow_succ]
    have hrec_sum :
        ∑ r ∈ Finset.range (n - X.length - X.length * k + 1),
          #((triWords r).filter fun L ↦ L.count X = 0) *
            convPow (fun r ↦ #((triWords r).filter fun L ↦ L.count X = 0)) k
              (n - X.length - X.length * k - r) =
        #((Finset.range (n - X.length - X.length * k + 1)).sigma fun r ↦
          ((triWords r).filter fun L ↦ L.count X = 0) ×ˢ
            ((triWords (n - X.length - r)).filter fun L ↦ L.count X = k)) := by
      rw [Finset.card_sigma]; refine Finset.sum_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
      rw [show n - X.length - X.length * k - r = (n - X.length - r) - X.length * k by omega,
        ← card_triWords_count_block_eq_convPow X k (n - X.length - r) (by omega),
        Finset.card_product]
    rw [hrec_sum]; symm
    refine Finset.card_bij
      (fun (p : Σ _ : ℕ, List TriBlock × List TriBlock) _ ↦ p.2.1 ++ X :: p.2.2)
      (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_) (fun L hL ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
        mem_triWords_iff] at hp ⊢
      rcases hp with ⟨hr, ⟨hl1, hc1⟩, ⟨hl2, hc2⟩⟩
      exact ⟨by simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
        hl1, hl2]; omega, by simp [List.count_append, hc1, hc2]⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
        mem_triWords_iff] at hp₁ hp₂
      have hu := (exists_unique_split_at_block X _ (by simp : X ∈ p₁.2.1 ++ X :: p₁.2.2)).unique
        ⟨rfl, (count_block_eq_zero_iff X p₁.2.1).mp hp₁.2.1.2⟩
        ⟨h, (count_block_eq_zero_iff X p₂.2.1).mp hp₂.2.1.2⟩
      have hfst : p₁.2.1 = p₂.2.1 := congrArg Prod.fst hu
      have hsnd : p₁.2.2 = p₂.2.2 := congrArg Prod.snd hu
      have hr : p₁.1 = p₂.1 := by rw [← hp₁.2.1.1, ← hp₂.2.1.1, hfst]
      rcases p₁ with ⟨r₁, a₁, b₁⟩; rcases p₂ with ⟨r₂, a₂, b₂⟩
      subst hr; subst hfst; subst hsnd; rfl
    · simp only [Finset.mem_filter, mem_triWords_iff] at hL
      rcases (exists_unique_split_at_block X L (List.count_pos_iff.mp (by omega))).exists with
        ⟨⟨L₁, L₂⟩, hsplit, hnot⟩
      dsimp only at hsplit hnot
      have hc0 : L₁.count X = 0 := (count_block_eq_zero_iff X L₁).mpr hnot
      have hcL := hL.2
      rw [hsplit, List.count_append, List.count_cons, beq_self_eq_true, hc0] at hcL
      simp only [↓reduceIte] at hcL
      have hlenL := hL.1
      rw [hsplit, List.map_append, List.map_cons, List.sum_append, List.sum_cons] at hlenL
      have hlen2_ge : X.length * k ≤ (L₂.map TriBlock.length).sum := by
        have hcnt : L₂.count X = k := by omega
        rw [← hcnt]; exact length_mul_count_le_sum_length X L₂
      refine ⟨⟨(L₁.map TriBlock.length).sum, L₁, L₂⟩, ?_, hsplit.symm⟩
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
        mem_triWords_iff]
      exact ⟨by omega, ⟨trivial, hc0⟩, ⟨by omega, by omega⟩⟩

private lemma sum_trimers_eq_count :
    ∀ L : List TriBlock, (L.map TriBlock.trimers).sum = L.count .T
  | [] => rfl | b :: L => by have ih := sum_trimers_eq_count L; cases b <;> simp [ih]; omega

private lemma sum_dimers_eq_count :
    ∀ L : List TriBlock, (L.map TriBlock.dimers).sum = L.count .D
  | [] => rfl | b :: L => by have ih := sum_dimers_eq_count L; cases b <;> simp [ih]; omega

private lemma sum_monomers_eq_count :
    ∀ L : List TriBlock, (L.map TriBlock.monomers).sum = L.count .M
  | [] => rfl | b :: L => by have ih := sum_monomers_eq_count L; cases b <;> simp [ih]; omega

/-- **Theorem 9**: Convolution formula for the number of tribonacci tilings
of $H_n$ with exactly `k` trimers:
$t_{n,k} = \sum_{i_0 + \cdots + i_k = n - 2k + 1} F_{i_0} \cdots F_{i_k}$. -/
theorem triTilingTrimerCount_eq_sum_fib (n k : ℕ) :
    triTilingTrimerCount n k =
      ∑ f ∈ compTuples k (n - 2 * k + 1), ∏ j : Fin (k + 1), Nat.fib (f j) := by
  by_cases hk : 3 * k ≤ n
  · rw [triTilingTrimerCount_eq_card_triWords]; simp only [sum_trimers_eq_count]
    rw [card_triWords_count_block_eq_convPow .T k n (by simpa using hk)]
    have hw0 : ∀ r, #((triWords r).filter fun L ↦ L.count .T = 0) = Nat.fib (r + 1) := fun r ↦ by
      have h := triTilingTrimerCount_zero_right r
      rw [triTilingTrimerCount_eq_card_triWords] at h; simpa only [sum_trimers_eq_count] using h
    simp only [convPow, TriBlock.length_T, hw0]
    have hpart := Finset.sum_filter_add_sum_filter_not (compTuples k (n - 2 * k + 1))
      (fun g ↦ ∀ j, 0 < g j) (fun g ↦ ∏ j : Fin (k + 1), Nat.fib (g j))
    have hzero : ∑ g ∈ (compTuples k (n - 2 * k + 1)).filter (fun g ↦ ¬ ∀ j, 0 < g j),
        ∏ j : Fin (k + 1), Nat.fib (g j) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      have hnot := (Finset.mem_filter.mp hg).2; push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [show g j₀ = 0 by omega])
    rw [hzero, Nat.add_zero] at hpart; refine .trans ?_ hpart
    refine Finset.sum_bij (fun (f : Fin (k + 1) → ℕ) _ (j : Fin (k + 1)) ↦ f j + 1)
      (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ funext fun j ↦ Nat.add_right_cancel (congrFun h j))
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_compTuples_iff] at hf
      simp only [Finset.mem_filter, mem_compTuples_iff, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      exact ⟨by omega, fun _ ↦ Nat.succ_pos _⟩
    · simp only [Finset.mem_filter, mem_compTuples_iff] at hg
      refine ⟨fun j ↦ g j - 1, mem_compTuples_iff.mpr ?_,
        funext fun j ↦ Nat.sub_add_cancel (hg.2 j)⟩
      have hsum : (∑ j : Fin (k + 1), (g j - 1)) + (k + 1) = ∑ j : Fin (k + 1), g j := by
        calc (∑ j : Fin (k + 1), (g j - 1)) + (k + 1)
            = ∑ j : Fin (k + 1), (g j - 1 + 1) := by simp [Finset.sum_add_distrib]
          _ = ∑ j : Fin (k + 1), g j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hg.2 j)
      omega
  · rw [triTilingTrimerCount_eq_zero_of_lt (by omega)]; symm
    refine Finset.sum_eq_zero fun f hf ↦ ?_; rw [mem_compTuples_iff] at hf; by_contra hne
    have hpos : ∀ j : Fin (k + 1), 1 ≤ f j := fun j ↦ by
      by_contra hj
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [show f j = 0 by omega]))
    have hsum_ge : k + 1 ≤ ∑ j : Fin (k + 1), f j :=
      calc k + 1 = ∑ _j : Fin (k + 1), 1 := by simp
        _ ≤ ∑ j : Fin (k + 1), f j := Finset.sum_le_sum fun j _ ↦ hpos j
    omega

/-- Equation (5.6): Double Fibonacci convolution sum for the shifted tribonacci numbers:
$T_{n+2} = \sum_{k=0}^{n} \sum_{i_0 + \cdots + i_k = n - 2k + 1} F_{i_0} \cdots F_{i_k}$. -/
theorem tribonacci_add_two_eq_sum_fib (n : ℕ) :
    tribonacci (n + 2) =
      ∑ k ∈ Finset.range (n + 1),
        ∑ f ∈ compTuples k (n - 2 * k + 1), ∏ j : Fin (k + 1), Nat.fib (f j) := by
  rw [← totalTriTilingCount_eq_tribonacci, totalTriTilingCount_def]
  have hmaps : ∀ T ∈ triTilings n, trimerCount T ∈ Finset.range (n + 1) := fun T hT ↦ by
    have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hT)
    exact Finset.mem_range.mpr (by omega)
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [← triTilingTrimerCount_def, triTilingTrimerCount_eq_sum_fib]

/-- **Theorem 10**: Convolution formula for the number of tribonacci tilings
of $H_n$ with exactly `k` slanted dimers (`2 * k ≤ n`):
$u_{n,k} = \sum_{i_0 + \cdots + i_k = n - 2k} N_{i_0} \cdots N_{i_k}$. -/
theorem triTilingDimerCount_eq_sum_narayanaCow {n k : ℕ} (hk : 2 * k ≤ n) :
    triTilingDimerCount n k =
      ∑ f ∈ compTuples k (n - 2 * k), ∏ j : Fin (k + 1), narayanaCow (f j) := by
  rw [triTilingDimerCount_eq_card_triWords]; simp only [sum_dimers_eq_count]
  rw [card_triWords_count_block_eq_convPow .D k n (by simpa using hk)]
  have hw0 : ∀ r, #((triWords r).filter fun L ↦ L.count .D = 0) = narayanaCow r := fun r ↦ by
    have h := triTilingDimerCount_zero_right r
    rw [triTilingDimerCount_eq_card_triWords] at h; simpa only [sum_dimers_eq_count] using h
  simp only [convPow, TriBlock.length_D, hw0]

/-- **Theorem 11**: Convolution formula for the number of tribonacci tilings
of $H_n$ with exactly `k` monomers:
$v_{n,k} = \sum_{\substack{i_0, \dots, i_k > 0 \\ i_0 + \cdots + i_k = n + 2k + 3}}
P_{i_0} \cdots P_{i_k}$. -/
theorem triTilingMonomerCount_eq_sum_padovan (n k : ℕ) :
    triTilingMonomerCount n k =
      ∑ f ∈ posCompTuples k (n + 2 * k + 3), ∏ j : Fin (k + 1), padovan (f j) := by
  by_cases hk : k ≤ n
  · rw [triTilingMonomerCount_eq_card_triWords]; simp only [sum_monomers_eq_count]
    rw [card_triWords_count_block_eq_convPow .M k n (by simpa using hk)]
    have hw0 : ∀ r, #((triWords r).filter fun L ↦ L.count .M = 0) = padovan (r + 3) := fun r ↦ by
      have h := triTilingMonomerCount_zero_right r
      rw [triTilingMonomerCount_eq_card_triWords] at h; simpa only [sum_monomers_eq_count] using h
    simp only [convPow, TriBlock.length_M, one_mul, hw0]
    have hpart := Finset.sum_filter_add_sum_filter_not (posCompTuples k (n + 2 * k + 3))
      (fun g ↦ ∀ j, 3 ≤ g j) (fun g ↦ ∏ j : Fin (k + 1), padovan (g j))
    have hzero : ∑ g ∈ (posCompTuples k (n + 2 * k + 3)).filter (fun g ↦ ¬ ∀ j, 3 ≤ g j),
        ∏ j : Fin (k + 1), padovan (g j) = 0 := by
      refine Finset.sum_eq_zero fun g hg ↦ ?_
      rcases Finset.mem_filter.mp hg with ⟨hpos, hnot⟩
      have hgt0 := (mem_posCompTuples_iff.mp hpos).1; push Not at hnot
      rcases hnot with ⟨j₀, hj₀⟩; have hpos_j := hgt0 j₀
      exact Finset.prod_eq_zero (Finset.mem_univ j₀) ((padovan_eq_zero_iff (g j₀)).mpr (by omega))
    rw [hzero, Nat.add_zero] at hpart; refine .trans ?_ hpart
    refine Finset.sum_bij (fun (f : Fin (k + 1) → ℕ) _ (j : Fin (k + 1)) ↦ f j + 3)
      (fun f hf ↦ ?_) (fun _ _ _ _ h ↦ funext fun j ↦ Nat.add_right_cancel (congrFun h j))
      (fun g hg ↦ ?_) (fun _ _ ↦ rfl)
    · rw [mem_compTuples_iff] at hf
      simp only [Finset.mem_filter, mem_posCompTuples_iff, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      exact ⟨⟨fun _ ↦ by omega, by omega⟩, fun _ ↦ by omega⟩
    · simp only [Finset.mem_filter, mem_posCompTuples_iff] at hg
      refine ⟨fun j ↦ g j - 3, mem_compTuples_iff.mpr ?_,
        funext fun j ↦ Nat.sub_add_cancel (hg.2 j)⟩
      have hsum : (∑ j : Fin (k + 1), (g j - 3)) + 3 * (k + 1) = ∑ j : Fin (k + 1), g j := by
        calc (∑ j : Fin (k + 1), (g j - 3)) + 3 * (k + 1)
            = ∑ j : Fin (k + 1), (g j - 3 + 3) := by simp [Finset.sum_add_distrib, mul_comm]
          _ = ∑ j : Fin (k + 1), g j := Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (hg.2 j)
      omega
  · rw [triTilingMonomerCount_eq_zero_of_lt (by omega)]; symm
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    rcases mem_posCompTuples_iff.mp hg with ⟨hgt0, hsum⟩; by_contra hne
    have hge3 : ∀ j : Fin (k + 1), 3 ≤ g j := fun j ↦ by
      by_contra hj; have hj0 := hgt0 j
      exact hne (Finset.prod_eq_zero (Finset.mem_univ j)
        ((padovan_eq_zero_iff (g j)).mpr (by omega)))
    have hsum_ge : 3 * (k + 1) ≤ ∑ j : Fin (k + 1), g j :=
      calc 3 * (k + 1) = ∑ _j : Fin (k + 1), 3 := by simp [mul_comm]
        _ ≤ ∑ j : Fin (k + 1), g j := Finset.sum_le_sum fun j _ ↦ hge3 j
    omega

end Convolutions

/-! ### 3. Exact Tile-Count Multinomial/Binomial Formula (Theorem 12 & Corollary 1) -/

section ExactBinomial

private lemma sum_length_eq_counts :
    ∀ (L : List TriBlock),
      (L.map TriBlock.length).sum = L.count .M + 2 * L.count .D + 3 * L.count .T
  | [] => rfl
  | b :: L => by
    have ih := sum_length_eq_counts L
    cases b <;> simp only [List.map_cons, List.sum_cons, List.count_cons,
      TriBlock.length_M, TriBlock.length_D, TriBlock.length_T] at ih ⊢ <;> simp <;> omega

private def multisetWordCount (k l m : ℕ) : ℕ :=
  #((triWords (3 * k + 2 * l + m)).filter fun L ↦
    L.count .T = k ∧ L.count .D = l ∧ L.count .M = m)

private lemma multisetWordCount_eq_filter_of_le {n k l : ℕ} (h : 3 * k + 2 * l ≤ n) :
    triTilingExactCount n k l = multisetWordCount k l (n - 3 * k - 2 * l) := by
  rw [triTilingExactCount_eq_card_triWords, multisetWordCount,
    show 3 * k + 2 * l + (n - 3 * k - 2 * l) = n by omega]
  congr 1; ext L
  simp only [Finset.mem_filter, mem_triWords_iff, sum_trimers_eq_count, sum_dimers_eq_count]
  refine ⟨fun ⟨hlen, hcT, hcD⟩ ↦ ?_, fun ⟨hlen, hcT, hcD, _⟩ ↦ ⟨hlen, hcT, hcD⟩⟩
  have hlen' := sum_length_eq_counts L; exact ⟨hlen, hcT, hcD, by omega⟩

private lemma multisetWordCount_cons_head (k l m : ℕ) (b : TriBlock) :
    #((triWords (3 * k + 2 * l + m + b.length)).filter fun L ↦
      L.head? = some b ∧ L.count .T = k + b.trimers ∧ L.count .D = l + b.dimers ∧
        L.count .M = m + b.monomers) =
      multisetWordCount k l m := by
  simp only [multisetWordCount]
  refine Finset.card_bij (fun L _ ↦ L.tail) (fun L hL ↦ ?_) (fun L₁ hL₁ L₂ hL₂ h ↦ ?_)
    (fun L' hL' ↦ ?_)
  · simp only [Finset.mem_filter, mem_triWords_iff] at hL ⊢
    rcases hL with ⟨hlen, hhead, hcT, hcD, hcM⟩
    cases L with
    | nil => simp at hhead
    | cons c L' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      simp only [List.map_cons, List.sum_cons, List.count_cons, List.tail_cons]
        at hlen hcT hcD hcM ⊢
      cases c <;> simp only [TriBlock.length_M, TriBlock.length_D, TriBlock.length_T,
        TriBlock.trimers_M, TriBlock.trimers_D, TriBlock.trimers_T,
        TriBlock.dimers_M, TriBlock.dimers_D, TriBlock.dimers_T,
        TriBlock.monomers_M, TriBlock.monomers_D, TriBlock.monomers_T,
        beq_iff_eq, reduceCtorEq, ↓reduceIte, BEq.rfl, add_zero] at hlen hcT hcD hcM <;>
        exact ⟨by omega, by omega, by omega, by omega⟩
  · simp only [Finset.mem_filter] at hL₁ hL₂
    cases L₁ with | nil => simp at hL₁ | cons _ _ =>
    cases L₂ with | nil => simp at hL₂ | cons _ _ =>
      simp only [List.tail_cons] at h; rw [Option.some.inj hL₁.2.1, Option.some.inj hL₂.2.1, h]
  · simp only [Finset.mem_filter, mem_triWords_iff] at hL'
    refine ⟨b :: L', ?_, rfl⟩
    simp only [Finset.mem_filter, mem_triWords_iff, List.map_cons, List.sum_cons,
      List.head?_cons, List.count_cons, true_and]
    cases b <;> simp only [TriBlock.length_M, TriBlock.length_D, TriBlock.length_T,
      TriBlock.trimers_M, TriBlock.trimers_D, TriBlock.trimers_T,
      TriBlock.dimers_M, TriBlock.dimers_D, TriBlock.dimers_T,
      TriBlock.monomers_M, TriBlock.monomers_D, TriBlock.monomers_T,
      beq_iff_eq, reduceCtorEq, ↓reduceIte, BEq.rfl, add_zero] at hL' ⊢ <;>
      exact ⟨by omega, by omega, by omega, by omega⟩

private lemma multisetWordCount_step {k l m : ℕ} (hpos : 1 ≤ k + l + m) :
    multisetWordCount k l m =
      (if 1 ≤ k then multisetWordCount (k - 1) l m else 0) +
        (if 1 ≤ l then multisetWordCount k (l - 1) m else 0) +
        (if 1 ≤ m then multisetWordCount k l (m - 1) else 0) := by
  let S := (triWords (3 * k + 2 * l + m)).filter fun L ↦
    L.count .T = k ∧ L.count .D = l ∧ L.count .M = m
  have hmaps : ∀ L ∈ S, L.head? ∈ ({some .T, some .D, some .M} : Finset (Option TriBlock)) := by
    intro L hL; have hlen := (mem_triWords_iff _ L).mp (Finset.mem_filter.mp hL).1
    cases L with | nil => simp at hlen; omega | cons b _ => cases b <;> simp
  have hhead_zero : ∀ (b : TriBlock) (c : ℕ),
      (∀ L ∈ S, L.count b = c) → ¬ (1 ≤ c) → #(S.filter fun L ↦ L.head? = some b) = 0 := by
    intro b c hcnt hc0; rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]; intro L hL
    rcases Finset.mem_filter.mp hL with ⟨hLS, hhead⟩; have hc := hcnt L hLS
    cases hLeq : L with
    | nil => simp [hLeq] at hhead
    | cons a tail =>
      rw [hLeq] at hhead hc; simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
      simp only [List.count_cons, beq_self_eq_true, ↓reduceIte] at hc; omega
  have hbranch : ∀ (b : TriBlock) (c k' l' m' : ℕ),
      (∀ L ∈ S, L.count b = c) →
      (1 ≤ c → 3 * k' + 2 * l' + m' + b.length = 3 * k + 2 * l + m ∧
        k' + b.trimers = k ∧ l' + b.dimers = l ∧ m' + b.monomers = m) →
      #(S.filter fun L ↦ L.head? = some b) = if 1 ≤ c then multisetWordCount k' l' m' else 0 := by
    intro b c k' l' m' hcnt hrel
    split_ifs with hc
    · rcases hrel hc with ⟨hlen, hk', hl', hm'⟩
      rw [← multisetWordCount_cons_head k' l' m' b, hlen, hk', hl', hm']
      dsimp only [S]; rw [Finset.filter_filter]; congr 1; ext L; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hw, h1, h2⟩ ↦ ⟨hw, h2, h1⟩, fun ⟨hw, h2, h1⟩ ↦ ⟨hw, h1, h2⟩⟩
    · exact hhead_zero b c hcnt hc
  change #S = _
  rw [Finset.card_eq_sum_card_fiberwise hmaps,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, ← add_assoc,
    hbranch .T k (k - 1) l m (fun L hL ↦ (Finset.mem_filter.mp hL).2.1) (fun _ ↦ by simp; omega),
    hbranch .D l k (l - 1) m (fun L hL ↦ (Finset.mem_filter.mp hL).2.2.1) (fun _ ↦ by simp; omega),
    hbranch .M m k l (m - 1) (fun L hL ↦ (Finset.mem_filter.mp hL).2.2.2) (fun _ ↦ by simp; omega)]

private def binom3 (k l m : ℕ) : ℕ :=
  (l + m).choose l * (k + l + m).choose k

private lemma binom3_step_lm (a l m : ℕ) (hlm : 1 ≤ l + m) :
    (l + m).choose l * (a + l + m - 1).choose a =
      (if 1 ≤ l then ((l - 1) + m).choose (l - 1) * (a + (l - 1) + m).choose a else 0) +
        (if 1 ≤ m then (l + (m - 1)).choose l * (a + l + (m - 1)).choose a else 0) := by
  cases l with
  | zero =>
    cases m with
    | zero => omega
    | succ m' =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), ite_eq_left_iff.mpr (fun h ↦ by omega),
        zero_add, Nat.add_sub_cancel, show a + 0 + (m' + 1) - 1 = a + 0 + m' by omega]; simp
  | succ l' =>
    rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel]
    cases m with
    | zero =>
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega), Nat.add_zero,
        show a + (l' + 1) + 0 - 1 = a + l' + 0 by omega]; simp
    | succ m' =>
      rw [ite_eq_left_iff.mpr (fun h ↦ by omega), Nat.add_sub_cancel,
        show l' + 1 + (m' + 1) = (l' + m' + 1) + 1 by omega,
        show l' + (m' + 1) = l' + m' + 1 by omega, show l' + 1 + m' = l' + m' + 1 by omega,
        show a + (l' + 1) + (m' + 1) - 1 = a + l' + m' + 1 by omega,
        show a + l' + (m' + 1) = a + l' + m' + 1 by omega,
        show a + (l' + 1) + m' = a + l' + m' + 1 by omega,
        Nat.choose_succ_succ (l' + m' + 1) l', add_mul]

private lemma binom3_step {k l m : ℕ} (hpos : 1 ≤ k + l + m) :
    binom3 k l m =
      (if 1 ≤ k then binom3 (k - 1) l m else 0) +
        (if 1 ≤ l then binom3 k (l - 1) m else 0) +
        (if 1 ≤ m then binom3 k l (m - 1) else 0) := by
  simp only [binom3]
  cases k with
  | zero =>
    rw [ite_eq_right_iff.mpr (fun h ↦ by omega), zero_add]
    simpa only [zero_add, Nat.choose_zero_right, mul_one] using binom3_step_lm 0 l m (by omega)
  | succ k' =>
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel]
    rw [show k' + 1 + l + m = (k' + l + m) + 1 by omega,
      Nat.choose_succ_succ (k' + l + m) k', mul_add]
    simp only [add_assoc]; congr 1
    by_cases hlm : 1 ≤ l + m
    · have hlm_eq := binom3_step_lm (k' + 1) l m hlm
      rwa [show k' + 1 + l + m - 1 = k' + (l + m) by omega,
        show k' + 1 + (l - 1) + m = k' + (1 + (l - 1 + m)) by omega,
        show k' + 1 + l + (m - 1) = k' + (1 + (l + (m - 1))) by omega] at hlm_eq
    · obtain ⟨rfl, rfl⟩ : l = 0 ∧ m = 0 := ⟨by omega, by omega⟩; simp

private lemma multisetWordCount_eq_choose :
    ∀ (s k l m : ℕ), k + l + m = s → multisetWordCount k l m = binom3 k l m
  | 0, k, l, m, hs => by
    obtain ⟨rfl, rfl, rfl⟩ : k = 0 ∧ l = 0 ∧ m = 0 := ⟨by omega, by omega, by omega⟩
    simp only [multisetWordCount, binom3]; decide
  | s + 1, k, l, m, hs => by
    rw [multisetWordCount_step (by omega), binom3_step (by omega)]
    congr 1
    · congr 1 <;> split_ifs <;> first | exact multisetWordCount_eq_choose s _ _ _ (by omega) | rfl
    · split_ifs <;> first | exact multisetWordCount_eq_choose s _ _ _ (by omega) | rfl

/-- **Theorem 12**: Closed binomial formula for the number $g_n^{k,l}$ of
tribonacci tilings of $H_n$ using `k` trimers, `l` slanted dimers, and `n - 3 * k - 2 * l`
monomers (`3 * k + 2 * l ≤ n`):
$g_n^{k,l} = \binom{n - 3k - l}{l} \binom{n - 2k - l}{k}$. -/
theorem triTilingExactCount_eq_choose {n k l : ℕ} (h : 3 * k + 2 * l ≤ n) :
    triTilingExactCount n k l = (n - 3 * k - l).choose l * (n - 2 * k - l).choose k := by
  rw [multisetWordCount_eq_filter_of_le h,
    multisetWordCount_eq_choose (k + l + (n - 3 * k - 2 * l)) k l (n - 3 * k - 2 * l) rfl, binom3,
    show l + (n - 3 * k - 2 * l) = n - 3 * k - l by omega,
    show k + l + (n - 3 * k - 2 * l) = n - 2 * k - l by omega]

/-- Equation (5.10): Double binomial sum identity for the shifted tribonacci numbers:
$T_{n+2} = \sum_{k=0}^{\lfloor n/3 \rfloor} \sum_{l=0}^{\lfloor (n-3k)/2 \rfloor}
\binom{n - 3k - l}{l} \binom{n - 2k - l}{k}$. -/
theorem tribonacci_add_two_eq_sum_choose (n : ℕ) :
    tribonacci (n + 2) =
      ∑ k ∈ Finset.range (n / 3 + 1),
        ∑ l ∈ Finset.range ((n - 3 * k) / 2 + 1),
          (n - 3 * k - l).choose l * (n - 2 * k - l).choose k := by
  rw [← totalTriTilingCount_eq_tribonacci, totalTriTilingCount_def]
  have hmaps : ∀ T ∈ triTilings n, (⟨trimerCount T, slantedDimerCount T⟩ : Σ _ : ℕ, ℕ) ∈
      (Finset.range (n / 3 + 1)).sigma fun k ↦ Finset.range ((n - 3 * k) / 2 + 1) := by
    intro T hT; have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hT)
    simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_sigma]
  refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun l hl ↦ ?_
  rw [Finset.mem_range] at hk hl
  have hfilt : ((triTilings n).filter fun T ↦
      (⟨trimerCount T, slantedDimerCount T⟩ : Σ _ : ℕ, ℕ) = ⟨k, l⟩) =
      (triTilings n).filter fun T ↦ trimerCount T = k ∧ slantedDimerCount T = l := by ext T; simp
  rw [hfilt, ← triTilingExactCount_def, triTilingExactCount_eq_choose (by omega)]

/-- **Corollary 1 (part 1, eq. 5.11)**: Binomial sum for $t_{n,k}$ when `3 * k ≤ n`:
$t_{n,k} = \sum_{l=0}^{\lfloor (n - 3k)/2 \rfloor} \binom{n - 3k - l}{l} \binom{n - 2k - l}{k}$. -/
theorem triTilingTrimerCount_eq_sum_choose {n k : ℕ} (hk : 3 * k ≤ n) :
    triTilingTrimerCount n k =
      ∑ l ∈ Finset.range ((n - 3 * k) / 2 + 1),
        (n - 3 * k - l).choose l * (n - 2 * k - l).choose k := by
  rw [triTilingTrimerCount_def, Finset.card_eq_sum_card_fiberwise (f := slantedDimerCount)
    (t := Finset.range ((n - 3 * k) / 2 + 1)) fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hTm, htk⟩
      have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hTm)
      exact Finset.mem_range.mpr (by omega)]
  refine Finset.sum_congr rfl fun l hl ↦ ?_; rw [Finset.mem_range] at hl
  have hfilt : (((triTilings n).filter fun T ↦ trimerCount T = k).filter
      fun T ↦ slantedDimerCount T = l) =
      (triTilings n).filter fun T ↦ trimerCount T = k ∧ slantedDimerCount T = l := by
    ext T; simp only [Finset.mem_filter]; tauto
  rw [hfilt, ← triTilingExactCount_def, triTilingExactCount_eq_choose (by omega)]

/-- **Corollary 1 (part 2, eq. 5.12)**: Binomial sum for $u_{n,l}$ when `2 * l ≤ n`:
$u_{n,l} = \sum_{k=0}^{\lfloor (n - 2l)/3 \rfloor} \binom{n - 3k - l}{l} \binom{n - 2k - l}{k}$. -/
theorem triTilingDimerCount_eq_sum_choose {n l : ℕ} (hl : 2 * l ≤ n) :
    triTilingDimerCount n l =
      ∑ k ∈ Finset.range ((n - 2 * l) / 3 + 1),
        (n - 3 * k - l).choose l * (n - 2 * k - l).choose k := by
  rw [triTilingDimerCount_def, Finset.card_eq_sum_card_fiberwise (f := trimerCount)
    (t := Finset.range ((n - 2 * l) / 3 + 1)) fun T hT ↦ by
      rcases Finset.mem_filter.mp hT with ⟨hTm, hdl⟩
      have := triMonomerCount_add_two_mul_add_three_mul (mem_triTilings_iff.mp hTm)
      exact Finset.mem_range.mpr (by omega)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
  have hfilt : (((triTilings n).filter fun T ↦ slantedDimerCount T = l).filter
      fun T ↦ trimerCount T = k) =
      (triTilings n).filter fun T ↦ trimerCount T = k ∧ slantedDimerCount T = l := by
    ext T; simp only [Finset.mem_filter]; tauto
  rw [hfilt, ← triTilingExactCount_def, triTilingExactCount_eq_choose (by omega)]

end ExactBinomial

end Papers.arxiv_2203_11761
