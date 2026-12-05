module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin-Hui Fang, Csaba Sándor, "On disjoint
   sets", arXiv:2208.11357, https://arxiv.org/abs/2208.11357. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.DisjointDiffSets

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Mixed-Radix Density Lower Bounds and Super-Exponential Construction

This module formalizes the mixed-radix interval lower bound (`Proposition 3`) and the inverse
construction of disjoint difference sets achieving extremal product density `2` along any
super-exponentially growing sequence (`Theorem 2(ii)`) from Jin-Hui Fang and Csaba Sándor,
*"On disjoint sets"* (`arXiv:2208.11357v1`), all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_11357.proposition3`: disjointness of `Set.mixedRadixEvenSet m` and
  `Set.mixedRadixOddSet m` together with the interval lower bound
  `2 / (1 + 2 / m (2 * k - 1)) ≤ A(y) * B(y) / y` on
  `[Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k),
    2 * Nat.mixedRadixProd m (2 * k - 1) + Nat.mixedRadixProd m (2 * k)]`.
- `Papers.arxiv_2208_11357.theorem2_ii`: existence of infinite disjoint difference sets
  `A, B ⊆ ℕ` with `A(x n) * B(x n) / x n → 2` for every strictly increasing positive sequence
  `x : ℕ → ℕ` satisfying `x (n + 1) / x n → ∞`.
- `Papers.arxiv_2208_11357.theorem2_ii_basic`: existential form without explicit infinitude
  conjuncts.

## Source correspondence

Corresponds to `Theorem 2(ii)` (Section 1, lines 289–290) and `Proposition 3` together with the
proof of `Theorem 2(ii)` (Section 2, lines 468–496) of `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2208_11357

/-! ### 1. Mixed-radix interval lower bound -/

section Proposition3

/-- For any mixed-radix sequence `m : ℕ → ℕ` with `∀ i, 2 ≤ m i`, the even- and odd-indexed
Cantor sets `Set.mixedRadixEvenSet m` and `Set.mixedRadixOddSet m` have disjoint difference sets,
and for every `k ≥ 1` and real `y` in `[Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m
(2 * k), 2 * Nat.mixedRadixProd m (2 * k - 1) + Nat.mixedRadixProd m (2 * k)]`, the normalized
counting product satisfies
`2 / (1 + 2 / (m (2 * k - 1) : ℝ)) ≤ ((Set.mixedRadixEvenSet m).realCount y *
(Set.mixedRadixOddSet m).realCount y : ℝ) / y`. -/
theorem proposition3 {m : ℕ → ℕ} (hm : ∀ i, 2 ≤ m i) {k : ℕ} (hk : 1 ≤ k) {y : ℝ}
    (hy_lo : (Nat.mixedRadixEvenPrefixMax m k + Nat.mixedRadixProd m (2 * k) : ℝ) ≤ y)
    (hy_hi : y ≤ (2 * Nat.mixedRadixProd m (2 * k - 1) + Nat.mixedRadixProd m (2 * k) : ℝ)) :
    (Set.mixedRadixEvenSet m).AreDisjointDiffSets (Set.mixedRadixOddSet m) ∧
      2 / (1 + 2 / (m (2 * k - 1) : ℝ)) ≤
        ((Set.mixedRadixEvenSet m).realCount y * (Set.mixedRadixOddSet m).realCount y : ℝ) /
          y :=
  ⟨Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet hm,
    Set.mixedRadix_prod_div_ge_of_mem_Icc hm hk hy_lo hy_hi⟩

end Proposition3

/-! ### 2. Super-exponential mixed-radix construction -/

section Theorem2ii

private lemma mixedRadixProd_congr {m₁ m₂ : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, m₁ i = m₂ i) :
    Nat.mixedRadixProd m₁ k = Nat.mixedRadixProd m₂ k := by
  simp only [Nat.mixedRadixProd_def]
  exact Finset.prod_congr rfl fun i hi ↦ h i (Finset.mem_range.mp hi)

private lemma mixedRadixEvenPrefixMax_congr {m₁ m₂ : ℕ → ℕ} {s : ℕ}
    (h : ∀ i < 2 * s - 1, m₁ i = m₂ i) :
    Nat.mixedRadixEvenPrefixMax m₁ s = Nat.mixedRadixEvenPrefixMax m₂ s := by
  simp only [Nat.mixedRadixEvenPrefixMax_def]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have his : i < s := Finset.mem_range.mp hi
  have h1 : m₁ (2 * i) = m₂ (2 * i) := h (2 * i) (by omega)
  have h2 : Nat.mixedRadixProd m₁ (2 * i) = Nat.mixedRadixProd m₂ (2 * i) :=
    mixedRadixProd_congr fun j hj ↦ h j (by omega)
  rw [h1, h2]

private lemma mixedRadixEvenPrefixMax_succ (m : ℕ → ℕ) (s : ℕ) :
    Nat.mixedRadixEvenPrefixMax m (s + 1) =
      Nat.mixedRadixEvenPrefixMax m s + (m (2 * s) - 1) * Nat.mixedRadixProd m (2 * s) := by
  simp only [Nat.mixedRadixEvenPrefixMax_def, Finset.sum_range_succ]

private lemma mixedRadixEvenPrefixMax_lt_prod_pred_of_lt {m : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k)
    (hm : ∀ i < 2 * k - 1, 2 ≤ m i) :
    Nat.mixedRadixEvenPrefixMax m k < Nat.mixedRadixProd m (2 * k - 1) := by
  let m' : ℕ → ℕ := fun i ↦ if i < 2 * k - 1 then m i else 2
  have hm' : ∀ i, 2 ≤ m' i := fun i ↦ by
    dsimp only [m']
    split_ifs with hi
    · exact hm i hi
    · exact le_rfl
  have hcongr : ∀ i < 2 * k - 1, m' i = m i := fun i hi ↦ by
    dsimp only [m']
    split_ifs
    rfl
  rw [← mixedRadixEvenPrefixMax_congr hcongr, ← mixedRadixProd_congr hcongr]
  exact Nat.mixedRadixEvenPrefixMax_lt_mixedRadixProd_pred hm' hk

private def buildRadicesStep (x : ℕ → ℕ) (n₀ : ℕ) (j : ℕ) (rec : ∀ i < j, ℕ) : ℕ :=
  if j % 2 = 0 then 2
  else
    let k : ℕ := j / 2
    let prev : ℕ → ℕ := fun i ↦ if hi : i < j then rec i hi else 0
    (x (n₀ + k) - Nat.mixedRadixEvenPrefixMax prev (k + 1)) /
      Nat.mixedRadixProd prev (2 * k + 1)

private def buildRadices (x : ℕ → ℕ) (n₀ : ℕ) : ℕ → ℕ :=
  WellFounded.fix Nat.lt_wfRel.wf (buildRadicesStep x n₀)

private lemma buildRadices_even (x : ℕ → ℕ) (n₀ k : ℕ) :
    buildRadices x n₀ (2 * k) = 2 := by
  rw [buildRadices, WellFounded.fix_eq, buildRadicesStep]
  simp

private lemma buildRadices_odd (x : ℕ → ℕ) (n₀ k : ℕ) :
    buildRadices x n₀ (2 * k + 1) =
      (x (n₀ + k) - Nat.mixedRadixEvenPrefixMax (buildRadices x n₀) (k + 1)) /
        Nat.mixedRadixProd (buildRadices x n₀) (2 * k + 1) := by
  rw [buildRadices, WellFounded.fix_eq, buildRadicesStep]
  split_ifs with h
  · omega
  · have hdiv : (2 * k + 1) / 2 = k := by omega
    have hcongr : ∀ i < 2 * k + 1,
        (if hi : i < 2 * k + 1 then
          WellFounded.fix Nat.lt_wfRel.wf (buildRadicesStep x n₀) i else 0) =
          buildRadices x n₀ i := fun i hi ↦ by
      rw [dite_eq_left_iff.mpr fun hnot ↦ absurd hi hnot]
      rfl
    dsimp only
    rw [hdiv, mixedRadixEvenPrefixMax_congr (s := k + 1) fun i hi ↦ hcongr i (by omega),
      mixedRadixProd_congr hcongr]
    rfl

private lemma exists_start_index {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hratio : Filter.Tendsto (fun n ↦ (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop Filter.atTop) :
    ∃ n₀ : ℕ, 10 ≤ x n₀ ∧ ∀ n ≥ n₀, 8 * x n ≤ x (n + 1) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hratio (Filter.Ici_mem_atTop (8 : ℝ)))
  refine ⟨max N 10, le_trans (le_max_right N 10) (hx_mono.id_le _), fun n hn ↦ ?_⟩
  have hnN : N ≤ n := (le_max_left N 10).trans hn
  have h8 : (8 : ℝ) ≤ (x (n + 1) : ℝ) / (x n : ℝ) := hN n hnN
  have hxn_pos : (0 : ℝ) < (x n : ℝ) := by exact_mod_cast hx_pos n
  have hmul : (8 : ℝ) * (x n : ℝ) ≤ (x (n + 1) : ℝ) := (le_div_iff₀ hxn_pos).mp h8
  exact_mod_cast hmul

private lemma buildRadices_spec {x : ℕ → ℕ} {n₀ : ℕ}
    (hn₀_base : 10 ≤ x n₀) (hn₀_step : ∀ n ≥ n₀, 8 * x n ≤ x (n + 1)) :
    ∀ k : ℕ,
      (∀ i < 2 * (k + 1), 2 ≤ buildRadices x n₀ i) ∧
      Nat.mixedRadixEvenPrefixMax (buildRadices x n₀) (k + 1) +
          Nat.mixedRadixProd (buildRadices x n₀) (2 * (k + 1)) ≤
        x (n₀ + k) ∧
      x (n₀ + k) ≤
        2 * Nat.mixedRadixProd (buildRadices x n₀) (2 * k + 1) +
          Nat.mixedRadixProd (buildRadices x n₀) (2 * (k + 1)) := by
  let m : ℕ → ℕ := buildRadices x n₀
  intro k
  induction k with
  | zero =>
    have hm0 : m 0 = 2 := buildRadices_even x n₀ 0
    have hN1 : Nat.mixedRadixEvenPrefixMax m 1 = 1 := by
      rw [mixedRadixEvenPrefixMax_succ, Nat.mixedRadixEvenPrefixMax_zero,
        Nat.mixedRadixProd_zero, mul_zero, hm0]
    have hP1 : Nat.mixedRadixProd m 1 = 2 := by
      rw [show (1 : ℕ) = 0 + 1 by rfl, Nat.mixedRadixProd_succ, Nat.mixedRadixProd_zero,
        one_mul, hm0]
    have hm1 : m 1 = (x n₀ - 1) / 2 := by
      have h := buildRadices_odd x n₀ 0
      dsimp only [m]
      rw [show 2 * 0 + 1 = 1 by rfl, add_zero] at h
      rw [h, hN1, hP1]
    have hP2 : Nat.mixedRadixProd m 2 = 2 * ((x n₀ - 1) / 2) := by
      rw [show (2 : ℕ) = 1 + 1 by rfl, Nat.mixedRadixProd_succ, hP1, hm1]
    change (∀ i < 2 * (0 + 1), 2 ≤ m i) ∧
      Nat.mixedRadixEvenPrefixMax m 1 + Nat.mixedRadixProd m 2 ≤ x (n₀ + 0) ∧
      x (n₀ + 0) ≤ 2 * Nat.mixedRadixProd m 1 + Nat.mixedRadixProd m 2
    refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
    · have hi01 : i = 0 ∨ i = 1 := by omega
      rcases hi01 with rfl | rfl
      · rw [hm0]
      · rw [hm1]; omega
    · rw [add_zero, hN1, hP2]; omega
    · rw [add_zero, hP1, hP2]; omega
  | succ k ih =>
    rcases ih with ⟨hm_prev, hlo_prev, _⟩
    let N : ℕ := Nat.mixedRadixEvenPrefixMax m (k + 2)
    let P : ℕ := Nat.mixedRadixProd m (2 * k + 3)
    have hm_even : m (2 * k + 2) = 2 := by
      simpa [m, show 2 * (k + 1) = 2 * k + 2 by omega] using buildRadices_even x n₀ (k + 1)
    have hN_eq : N =
        Nat.mixedRadixEvenPrefixMax m (k + 1) + Nat.mixedRadixProd m (2 * k + 2) := by
      dsimp only [N]
      rw [mixedRadixEvenPrefixMax_succ, show 2 * (k + 1) = 2 * k + 2 by omega, hm_even]
      ring
    have hN_le : N ≤ x (n₀ + k) := by
      rw [hN_eq]
      simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hlo_prev
    have hP_eq : P = 2 * Nat.mixedRadixProd m (2 * k + 2) := by
      dsimp only [P]
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.mixedRadixProd_succ, hm_even, mul_comm]
    have hP_le : P ≤ 2 * x (n₀ + k) := by
      rw [hP_eq]
      have hP22 : Nat.mixedRadixProd m (2 * k + 2) ≤ x (n₀ + k) :=
        le_trans (Nat.le_add_left _ _) (by
          simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hlo_prev)
      omega
    have hP_pos : 0 < P := by
      dsimp only [P]
      refine Nat.mixedRadixProd_pos fun i hi ↦ ?_
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
      · exact lt_of_lt_of_le zero_lt_two (hm_prev i (by omega))
      · rw [hm_even]; exact zero_lt_two
    have hstep : 8 * x (n₀ + k) ≤ x (n₀ + (k + 1)) := by
      simpa [add_assoc] using hn₀_step (n₀ + k) (by omega)
    have hm_odd_eq : m (2 * k + 3) = (x (n₀ + (k + 1)) - N) / P := by
      simpa [m, N, P, show 2 * (k + 1) + 1 = 2 * k + 3 by omega,
        show n₀ + (k + 1) = n₀ + k + 1 by omega] using buildRadices_odd x n₀ (k + 1)
    have hm_odd_ge : 2 ≤ m (2 * k + 3) := by
      rw [hm_odd_eq, Nat.le_div_iff_mul_le hP_pos]
      omega
    have hm_next : ∀ i < 2 * (k + 2), 2 ≤ m i := fun i hi ↦ by
      rcases lt_trichotomy i (2 * k + 2) with hi_lt | rfl | hi_gt
      · exact hm_prev i (by omega)
      · rw [hm_even]
      · have hi3 : i = 2 * k + 3 := by omega
        subst hi3
        exact hm_odd_ge
    have hP24_eq : Nat.mixedRadixProd m (2 * (k + 2)) = P * m (2 * k + 3) := by
      rw [show 2 * (k + 2) = (2 * k + 3) + 1 by omega, Nat.mixedRadixProd_succ]
    have hlo_next : N + Nat.mixedRadixProd m (2 * (k + 2)) ≤ x (n₀ + (k + 1)) := by
      rw [hP24_eq, hm_odd_eq]
      have hmul : P * ((x (n₀ + (k + 1)) - N) / P) ≤ x (n₀ + (k + 1)) - N :=
        Nat.mul_div_le (x (n₀ + (k + 1)) - N) P
      omega
    have hN_lt_P : N < P := by
      refine mixedRadixEvenPrefixMax_lt_prod_pred_of_lt (k := k + 2) (by omega) fun i hi ↦ ?_
      exact hm_next i (by omega)
    have hhi_next : x (n₀ + (k + 1)) ≤ 2 * P + Nat.mixedRadixProd m (2 * (k + 2)) := by
      have hlt : x (n₀ + (k + 1)) - N < ((x (n₀ + (k + 1)) - N) / P) * P + P :=
        Nat.lt_div_mul_add hP_pos
      rw [← hm_odd_eq, mul_comm (m (2 * k + 3)) P, ← hP24_eq] at hlt
      omega
    exact ⟨hm_next, hlo_next, hhi_next⟩

private lemma buildRadices_odd_ge_ratio {x : ℕ → ℕ} (hx_pos : ∀ n, 0 < x n) {n₀ : ℕ}
    (hn₀_base : 10 ≤ x n₀) (hn₀_step : ∀ n ≥ n₀, 8 * x n ≤ x (n + 1)) (k : ℕ) :
    (x (n₀ + k + 1) : ℝ) / (2 * (x (n₀ + k) : ℝ)) - 2 ≤
      (buildRadices x n₀ (2 * (k + 1) + 1) : ℝ) := by
  let m : ℕ → ℕ := buildRadices x n₀
  have hspec := buildRadices_spec hn₀_base hn₀_step k
  have hm_prev := hspec.1
  have hlo_prev := hspec.2.1
  let N : ℕ := Nat.mixedRadixEvenPrefixMax m (k + 2)
  let P : ℕ := Nat.mixedRadixProd m (2 * k + 3)
  have hm_even : m (2 * k + 2) = 2 := by
    simpa [m, show 2 * (k + 1) = 2 * k + 2 by omega] using buildRadices_even x n₀ (k + 1)
  have hN_le : N ≤ x (n₀ + k) := by
    have hN_eq : N =
        Nat.mixedRadixEvenPrefixMax m (k + 1) + Nat.mixedRadixProd m (2 * k + 2) := by
      dsimp only [N]
      rw [mixedRadixEvenPrefixMax_succ, show 2 * (k + 1) = 2 * k + 2 by omega, hm_even]
      ring
    rw [hN_eq]
    simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hlo_prev
  have hP_le : P ≤ 2 * x (n₀ + k) := by
    have hP_eq : P = 2 * Nat.mixedRadixProd m (2 * k + 2) := by
      dsimp only [P]
      rw [show 2 * k + 3 = (2 * k + 2) + 1 by omega, Nat.mixedRadixProd_succ, hm_even, mul_comm]
    have hP22 : Nat.mixedRadixProd m (2 * k + 2) ≤ x (n₀ + k) :=
      le_trans (Nat.le_add_left _ _) (by
        simpa [show 2 * (k + 1) = 2 * k + 2 by omega] using hlo_prev)
    omega
  have hP_pos : 0 < P := by
    dsimp only [P]
    refine Nat.mixedRadixProd_pos fun i hi ↦ ?_
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi' | rfl
    · exact lt_of_lt_of_le zero_lt_two (hm_prev i (by omega))
    · rw [hm_even]; exact zero_lt_two
  have hstep : 8 * x (n₀ + k) ≤ x (n₀ + k + 1) := by
    simpa [add_assoc] using hn₀_step (n₀ + k) (by omega)
  have hm_odd_eq : m (2 * (k + 1) + 1) = (x (n₀ + k + 1) - N) / P := by
    simpa [m, N, P, show 2 * (k + 1) + 1 = 2 * k + 3 by omega, add_assoc] using
      buildRadices_odd x n₀ (k + 1)
  have hlt : x (n₀ + k + 1) - N < (m (2 * (k + 1) + 1) + 1) * P := by
    have hlt0 := Nat.lt_div_mul_add hP_pos (a := x (n₀ + k + 1) - N)
    rw [← hm_odd_eq] at hlt0
    linarith
  have hlt' : x (n₀ + k + 1) < (m (2 * (k + 1) + 1) + 1) * P + N := by omega
  have hnat : x (n₀ + k + 1) ≤ (m (2 * (k + 1) + 1) + 2) * (2 * x (n₀ + k)) := by
    have hmul : (m (2 * (k + 1) + 1) + 1) * P ≤
        (m (2 * (k + 1) + 1) + 1) * (2 * x (n₀ + k)) :=
      Nat.mul_le_mul_left _ hP_le
    nlinarith
  have hreal : (x (n₀ + k + 1) : ℝ) ≤
      ((m (2 * (k + 1) + 1) : ℝ) + 2) * (2 * (x (n₀ + k) : ℝ)) := by
    exact_mod_cast hnat
  have h2x_pos : (0 : ℝ) < 2 * (x (n₀ + k) : ℝ) := by
    have : (0 : ℝ) < (x (n₀ + k) : ℝ) := by exact_mod_cast hx_pos (n₀ + k)
    linarith
  have hdiv : (x (n₀ + k + 1) : ℝ) / (2 * (x (n₀ + k) : ℝ)) ≤
      (m (2 * (k + 1) + 1) : ℝ) + 2 := (div_le_iff₀ h2x_pos).mpr hreal
  linarith

/-- For every strictly increasing positive integer sequence `x : ℕ → ℕ` satisfying
`x (n + 1) / x n → ∞`, there exist infinite sets `A, B ⊆ ℕ` with disjoint difference sets such
that `(A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) → 2` as `n → ∞`. -/
theorem theorem2_ii {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hratio : Filter.Tendsto (fun n ↦ (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop Filter.atTop) :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧ A.Infinite ∧ B.Infinite ∧
      Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
        Filter.atTop (nhds 2) := by
  obtain ⟨n₀, hn₀_base, hn₀_step⟩ := exists_start_index hx_mono hx_pos hratio
  let m : ℕ → ℕ := buildRadices x n₀
  have hspec := buildRadices_spec hn₀_base hn₀_step
  have hm : ∀ i, 2 ≤ m i := fun i ↦ (hspec i).1 i (by omega)
  let A : Set ℕ := Set.mixedRadixEvenSet m
  let B : Set ℕ := Set.mixedRadixOddSet m
  have hAB : A.AreDisjointDiffSets B := Set.areDisjointDiffSets_mixedRadixEvenSet_oddSet hm
  have hA_inf : A.Infinite := Set.mixedRadixEvenSet_infinite hm
  have hB_inf : B.Infinite := Set.mixedRadixOddSet_infinite hm
  have hshift_top : Filter.Tendsto (fun k : ℕ ↦ n₀ + k) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    exact fun b ↦ ⟨b, fun k hk ↦ hk.trans (Nat.le_add_left k n₀)⟩
  have hm_odd_top : Filter.Tendsto (fun k : ℕ ↦ (m (2 * k + 1) : ℝ)) Filter.atTop Filter.atTop := by
    have hratio_shift : Filter.Tendsto (fun k : ℕ ↦ (x (n₀ + k + 1) : ℝ) / (x (n₀ + k) : ℝ))
        Filter.atTop Filter.atTop := hratio.comp hshift_top
    have hhalf_top : Filter.Tendsto
        (fun k : ℕ ↦ (x (n₀ + k + 1) : ℝ) / (2 * (x (n₀ + k) : ℝ)) - 2)
        Filter.atTop Filter.atTop := by
      have hscaled : Filter.Tendsto
          (fun k : ℕ ↦ ((x (n₀ + k + 1) : ℝ) / (x (n₀ + k) : ℝ)) * (1 / 2) - 2)
          Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro C
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp
          (hratio_shift (Filter.Ici_mem_atTop (2 * (C + 2))))
        refine ⟨K, fun k hk ↦ ?_⟩
        have hKk : 2 * (C + 2) ≤ (x (n₀ + k + 1) : ℝ) / (x (n₀ + k) : ℝ) := hK k hk
        linarith
      refine hscaled.congr fun k ↦ ?_
      ring
    have hm_succ_top : Filter.Tendsto (fun k : ℕ ↦ (m (2 * (k + 1) + 1) : ℝ))
        Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (buildRadices_odd_ge_ratio hx_pos hn₀_base hn₀_step) hhalf_top
    exact (Filter.tendsto_add_atTop_iff_nat 1).mp hm_succ_top
  have hlow_lim : Filter.Tendsto (fun k : ℕ ↦ 2 / (1 + 2 / (m (2 * k + 1) : ℝ)))
      Filter.atTop (nhds 2) := by
    have hdiv_zero : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) / (m (2 * k + 1) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hm_odd_top
    have hden_lim : Filter.Tendsto (fun k : ℕ ↦ 1 + (2 : ℝ) / (m (2 * k + 1) : ℝ))
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv_zero
    simpa [Pi.div_def] using (tendsto_const_nhds (x := (2 : ℝ))).div hden_lim one_ne_zero
  have hhigh_lim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) + 1 / (x (n₀ + k) : ℝ))
      Filter.atTop (nhds 2) := by
    have hx_top : Filter.Tendsto (fun k : ℕ ↦ (x (n₀ + k) : ℝ)) Filter.atTop Filter.atTop :=
      (tendsto_natCast_atTop_atTop.comp hx_mono.tendsto_atTop).comp hshift_top
    have hinv_zero : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / (x (n₀ + k) : ℝ))
        Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hx_top
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).add hinv_zero
  have hlow_le : ∀ k : ℕ, 2 / (1 + 2 / (m (2 * k + 1) : ℝ)) ≤
      (A.realCount (x (n₀ + k)) * B.realCount (x (n₀ + k)) : ℝ) / (x (n₀ + k) : ℝ) := by
    intro k
    have hk := hspec k
    have hy_lo : (Nat.mixedRadixEvenPrefixMax m (k + 1) +
        Nat.mixedRadixProd m (2 * (k + 1)) : ℝ) ≤ (x (n₀ + k) : ℝ) := by
      exact_mod_cast hk.2.1
    have hy_hi : (x (n₀ + k) : ℝ) ≤
        (2 * Nat.mixedRadixProd m (2 * (k + 1) - 1) +
          Nat.mixedRadixProd m (2 * (k + 1)) : ℝ) := by
      have hhi_nat : x (n₀ + k) ≤
          2 * Nat.mixedRadixProd m (2 * (k + 1) - 1) + Nat.mixedRadixProd m (2 * (k + 1)) := by
        simpa [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hk.2.2
      exact_mod_cast hhi_nat
    have hp := (proposition3 hm (k := k + 1) (by omega) hy_lo hy_hi).2
    simpa [A, B, show 2 * (k + 1) - 1 = 2 * k + 1 by omega] using hp
  have hhigh_le : ∀ k : ℕ,
      (A.realCount (x (n₀ + k)) * B.realCount (x (n₀ + k)) : ℝ) / (x (n₀ + k) : ℝ) ≤
        2 + 1 / (x (n₀ + k) : ℝ) := by
    intro k
    have hxn_pos : (0 : ℝ) < (x (n₀ + k) : ℝ) := by exact_mod_cast hx_pos (n₀ + k)
    have hbd := hAB.realCount_mul_realCount_le (x := (x (n₀ + k) : ℝ)) (Nat.cast_nonneg _)
    rw [div_le_iff₀ hxn_pos]
    calc (A.realCount (x (n₀ + k)) * B.realCount (x (n₀ + k)) : ℝ)
        ≤ 2 * (x (n₀ + k) : ℝ) + 1 := hbd
      _ = (2 + 1 / (x (n₀ + k) : ℝ)) * (x (n₀ + k) : ℝ) := by field_simp
  have hlim_shift : Filter.Tendsto
      (fun k : ℕ ↦ (A.realCount (x (n₀ + k)) * B.realCount (x (n₀ + k)) : ℝ) / (x (n₀ + k) : ℝ))
      Filter.atTop (nhds 2) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim hhigh_lim hlow_le hhigh_le
  have hlim : Filter.Tendsto
      (fun n : ℕ ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
      Filter.atTop (nhds 2) :=
    (Filter.tendsto_add_atTop_iff_nat n₀).mp (hlim_shift.congr fun k ↦ by rw [add_comm k n₀])
  exact ⟨A, B, hAB, hA_inf, hB_inf, hlim⟩

/-- Existential form without explicit infinitude conjuncts: for every strictly increasing positive
integer sequence `x : ℕ → ℕ` satisfying `x (n + 1) / x n → ∞`, there exist disjoint difference
sets `A, B ⊆ ℕ` with `(A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ) → 2` as
`n → ∞`. -/
theorem theorem2_ii_basic {x : ℕ → ℕ} (hx_mono : StrictMono x) (hx_pos : ∀ n, 0 < x n)
    (hratio : Filter.Tendsto (fun n ↦ (x (n + 1) : ℝ) / (x n : ℝ)) Filter.atTop Filter.atTop) :
    ∃ A B : Set ℕ, A.AreDisjointDiffSets B ∧
      Filter.Tendsto (fun n ↦ (A.realCount (x n) * B.realCount (x n) : ℝ) / (x n : ℝ))
        Filter.atTop (nhds 2) := by
  obtain ⟨A, B, hAB, _, _, hlim⟩ := theorem2_ii hx_mono hx_pos hratio
  exact ⟨A, B, hAB, hlim⟩

end Theorem2ii

end Papers.arxiv_2208_11357
