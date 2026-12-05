module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianzhang Wu, Minquan Cheng, Li Chen,
   Congduan Li, Zifan Shi, "Design of Coded Caching Schemes with Linear Subpacketizations Based
   on Injective Arc Coloring of Regular Digraphs", arXiv:2207.09690 (v1),
   https://arxiv.org/abs/2207.09690. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09690.CodedPlacement
public import Papers.arxiv_2207_09690.Schemes

import Mathlib.Tactic

/-!
# Performance Analyses and Benchmark Comparisons (Section VI)

This module formalizes the analytical comparison and exact numerical evaluations of the coded
caching schemes from Section VI and Tables I–IV of Wu, Cheng, Chen, Li, and Shi, *Design of
Coded Caching Schemes with Linear Subpacketizations Based on Injective Arc Coloring of Regular
Digraphs* (`arXiv:2207.09690v1`), under standard Lean axioms.

## Main declarations

* **Table I baselines**: `qBinomOne`, `chittoorParams`, `yanStrongBipartiteParams`,
  `aravindLiftingParams`, `zhongChengWeiParams`.
* **Section VI-C analytical generalization of [50]**: `sum_choose_Icc_eq_sum_range_sub`,
  `two_pow_sub_sum_range_choose`, `sum_choose_Ico_eq_sum_range_sub`,
  `corollary4_binary_eq_zhongChengWei`.
* **Section VI-A & Table II**: `table2_row1_n105`, `table2_row2_n465`, `table2_row3_n1953`,
  `table2_row4_n63` instantiating `theorem4_codedCaching` against [22].
* **Section VI-B & Table III**: `erratum_table3_13_7_disproof`, `table3_row1_repair_12_7`,
  `table3_row2_15_8`, `table3_row3_16_9`, `table3_row4_23_15` instantiating
  `corollary3_codedCaching` against [14] and [80000].
* **Section VI-C & Table IV**: `table4_row1_7_6_6`, `table4_row2_8_7_6`,
  `table4_row3_8_6_4`, `table4_row4_6_4_5` instantiating
  `corollary4_codedCaching_exists_prime` against [14].

## Source correspondence

* `PDA_1_.tex`, Table I (lines 158–194), Section VI-A and
  Table II (lines 1072–1104), Section VI-B and Table III (lines 1105–1143), Section VI-C and
  Table IV (lines 1176–1216).

## Formalization Notes

* Table II row `(1, 5, 6, 2)` of [22] (`PDA_1_.tex:1100`): printed `F = 5249660`; exact `5249664`.
* Table III row 1 (`PDA_1_.tex:1127–1128`): printed `(n₀, w) = (13, 7)` for `Corollary 3` with
  `(4096, 4096, 0.81, 23.2)`, whereas `(13, 7)` yields `(8192, 8192, 1619/2048, 429/32)`;
  the sharp repair `(12, 7)` yields `(4096, 4096, 413/512, 1485/64)`; and `[80000]` at
  `(5, 256, 1)` yields `(8192, 8192, 6661/8192, 1531/32)` vs. printed `(4096, 4096, 0.81, 95.7)`.
* Table III row 4 (`PDA_1_.tex:1138, 1140`): printed `R = 1338.0` for `Corollary 3` at `(23, 15)`
  vs. exact `5594237583 / 4194304` (`1333.77 < R < 1333.78`), and `K = 5311700` for [14]
  at `(26, 16, 12, 5)` vs. exact `5311735`.
* Table IV row 2 (`PDA_1_.tex:1206–1207`): printed `R = 172270.0` for `Corollary 4` at
  `(8, 7, 6)` vs. exact `2239488 / 13` (`≠ 172270`), and `(K, F) = (31625, 2587165)` for [14] at
  `(54, 50, 48, 44)` vs. exact `(316251, 25827165)`.
-/

public section

namespace Papers.arxiv_2207_09690

open scoped BigOperators Finset
open Finset

/-! ### Table I Baseline Parameter Functions -/

/-- The `q`-binomial coefficient `[a choose 1]_q = (q ^ a - 1) / (q - 1)` from Table I. -/
@[expose] def qBinomOne (a q : ℕ) : ℕ := (q ^ a - 1) / (q - 1)

/-- Definitional equation for `qBinomOne`. -/
theorem qBinomOne_def (a q : ℕ) : qBinomOne a q = (q ^ a - 1) / (q - 1) := rfl

/-- Exact Table I parameter tuple `(K, F, M/N, R)` for the projective-geometry scheme of [22]. -/
@[expose] def chittoorParams (n m k q : ℕ) : ℕ × ℕ × ℚ × ℚ :=
  let numK := q ^ (n * (n - 1) / 2) * ∏ i ∈ Finset.range n, qBinomOne (k - i) q
  let numF := q ^ (m * (m - 1) / 2) * ∏ i ∈ Finset.range m, qBinomOne (k - i) q
  let prodMN := (q : ℚ) ^ (m * n) *
    ∏ i ∈ Finset.range n, (qBinomOne (k - m - i) q : ℚ) / (qBinomOne (k - i) q : ℚ)
  let rate := ((Nat.factorial m * q ^ (m * n) * q ^ (n * (n - 1) / 2) *
    ∏ i ∈ Finset.range n, qBinomOne (k - m - i) q : ℕ) : ℚ) / (Nat.factorial (m + n) : ℚ)
  (numK / Nat.factorial n, numF / Nat.factorial m, 1 - prodMN, rate)

/-- Definitional equation for `chittoorParams`. -/
theorem chittoorParams_def (n m k q : ℕ) :
    chittoorParams n m k q =
      (q ^ (n * (n - 1) / 2) * (∏ i ∈ Finset.range n, qBinomOne (k - i) q) / Nat.factorial n,
       q ^ (m * (m - 1) / 2) * (∏ i ∈ Finset.range m, qBinomOne (k - i) q) / Nat.factorial m,
       1 - (q : ℚ) ^ (m * n) *
        ∏ i ∈ Finset.range n, (qBinomOne (k - m - i) q : ℚ) / (qBinomOne (k - i) q : ℚ),
       ((Nat.factorial m * q ^ (m * n) * q ^ (n * (n - 1) / 2) *
        ∏ i ∈ Finset.range n, qBinomOne (k - m - i) q : ℕ) : ℚ) /
        (Nat.factorial (m + n) : ℚ)) := rfl

/-- Exact Table I parameter tuple `(K, F, M/N, R)` for the strong-bipartite scheme of [14]. -/
@[expose] def yanStrongBipartiteParams (m a b lam : ℕ) : ℕ × ℕ × ℚ × ℚ :=
  let F := Nat.choose m b
  (Nat.choose m a, F,
   1 - (Nat.choose a lam * Nat.choose (m - a) (b - lam) : ℚ) / (F : ℚ),
   (Nat.choose m (a + b - 2 * lam) * Nat.choose (a + b - 2 * lam) (a - lam) : ℚ) / (F : ℚ))

/-- Definitional equation for `yanStrongBipartiteParams`. -/
theorem yanStrongBipartiteParams_def (m a b lam : ℕ) :
    yanStrongBipartiteParams m a b lam =
      (Nat.choose m a, Nat.choose m b,
       1 - (Nat.choose a lam * Nat.choose (m - a) (b - lam) : ℚ) / (Nat.choose m b : ℚ),
       (Nat.choose m (a + b - 2 * lam) * Nat.choose (a + b - 2 * lam) (a - lam) : ℚ) /
         (Nat.choose m b : ℚ)) := rfl

/-- Exact Table I parameter tuple `(K, F, M/N, R)` for the lifting scheme of [80000]. -/
@[expose] def aravindLiftingParams (r k z : ℕ) : ℕ × ℕ × ℚ × ℚ :=
  let K := 2 ^ r * k
  (K, K, 1 - (r + 1 : ℚ) / (2 ^ r : ℚ) + (r * z : ℚ) / ((2 ^ r * k : ℕ) : ℚ),
   ((k : ℚ) ^ 2 + (k : ℚ) ^ 2 * (r : ℚ) - (k : ℚ) * (r : ℚ) * (z : ℚ)) /
     ((2 ^ r * k : ℕ) : ℚ))

/-- Definitional equation for `aravindLiftingParams`. -/
theorem aravindLiftingParams_def (r k z : ℕ) :
    aravindLiftingParams r k z =
      (2 ^ r * k, 2 ^ r * k,
       1 - (r + 1 : ℚ) / (2 ^ r : ℚ) + (r * z : ℚ) / ((2 ^ r * k : ℕ) : ℚ),
       ((k : ℚ) ^ 2 + (k : ℚ) ^ 2 * (r : ℚ) - (k : ℚ) * (r : ℚ) * (z : ℚ)) /
         ((2 ^ r * k : ℕ) : ℚ)) := rfl

/-- Exact Table I parameter tuple `(K, F, M/N, R)` for the binary scheme of [50]. -/
@[expose] def zhongChengWeiParams (n w' : ℕ) : ℕ × ℕ × ℚ × ℚ :=
  let F := ∑ i ∈ Finset.range (w' + 1), Nat.choose n i
  (2 ^ n, F, 1 - (Nat.choose n w' : ℚ) / (F : ℚ),
   (Nat.choose n w' * 2 ^ (n - w') : ℚ) / (F : ℚ))

/-- Definitional equation for `zhongChengWeiParams`. -/
theorem zhongChengWeiParams_def (n w' : ℕ) :
    zhongChengWeiParams n w' =
      (2 ^ n, ∑ i ∈ Finset.range (w' + 1), Nat.choose n i,
       1 - (Nat.choose n w' : ℚ) / ((∑ i ∈ Finset.range (w' + 1), Nat.choose n i : ℕ) : ℚ),
       (Nat.choose n w' * 2 ^ (n - w') : ℚ) /
         ((∑ i ∈ Finset.range (w' + 1), Nat.choose n i : ℕ) : ℚ)) := rfl

/-! ### Private Arithmetic Helpers for Binomials, Totients, and Benchmarks -/

private theorem ch4 (n : ℕ) : Nat.choose n 4 = (n - 3) * ((n - 2) * ((n - 1) * n)) / 24 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem ch5 (n : ℕ) :
    Nat.choose n 5 = (n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n))) / 120 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem ch6 (n : ℕ) :
    Nat.choose n 6 = (n - 5) * ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))) / 720 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem ch7 (n : ℕ) :
    Nat.choose n 7 =
      (n - 6) * ((n - 5) * ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n))))) / 5040 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem ch8 (n : ℕ) :
    Nat.choose n 8 =
      (n - 7) * ((n - 6) * ((n - 5) * ((n - 4) *
        ((n - 3) * ((n - 2) * ((n - 1) * n)))))) / 40320 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem ch10 (n : ℕ) :
    Nat.choose n 10 =
      (n - 9) * ((n - 8) * ((n - 7) * ((n - 6) * ((n - 5) *
        ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))))))) / 3628800 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem ch12 (n : ℕ) :
    Nat.choose n 12 =
      (n - 11) * ((n - 10) * ((n - 9) * ((n - 8) * ((n - 7) * ((n - 6) *
        ((n - 5) * ((n - 4) * ((n - 3) * ((n - 2) * ((n - 1) * n)))))))))) / 479001600 := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  simp [Nat.descFactorial_succ, Nat.factorial_succ]

private theorem yanParams_eq (m a b lam K F c1 c2 c3 c4 : ℕ) (mem rate : ℚ)
    (hK : m.choose a = K) (hF : m.choose b = F) (hc1 : a.choose lam = c1)
    (hc2 : (m - a).choose (b - lam) = c2) (hc3 : m.choose (a + b - 2 * lam) = c3)
    (hc4 : (a + b - 2 * lam).choose (a - lam) = c4)
    (hmem : 1 - (c1 * c2 : ℚ) / (F : ℚ) = mem) (hrate : (c3 * c4 : ℚ) / (F : ℚ) = rate) :
    yanStrongBipartiteParams m a b lam = (K, F, mem, rate) := by
  rw [yanStrongBipartiteParams_def, hK, hF, hc1, hc2, hc3, hc4, hmem, hrate]

private theorem yan_m46 (m K F c1 c3 : ℕ) (mem rate : ℚ) (hm : 10 ≤ m)
    (hK : (m - 3) * ((m - 2) * ((m - 1) * m)) / 24 = K)
    (hF : (m - 5) * ((m - 4) * ((m - 3) * ((m - 2) * ((m - 1) * m)))) / 720 = F)
    (hc1 : (m - 9) * ((m - 8) * ((m - 7) * ((m - 6) * ((m - 5) * (m - 4))))) / 720 = c1)
    (hc3 : (m - 9) * ((m - 8) * ((m - 7) * ((m - 6) * ((m - 5) *
      ((m - 4) * ((m - 3) * ((m - 2) * ((m - 1) * m)))))))) / 3628800 = c3)
    (hmem : 1 - (c1 : ℚ) / (F : ℚ) = mem) (hrate : (c3 * 210 : ℚ) / (F : ℚ) = rate) :
    yanStrongBipartiteParams m (m - 4) (m - 6) (m - 10) = (K, F, mem, rate) := by
  have hk1 : m.choose (m - 4) = K := by
    rw [← Nat.choose_symm (by omega), show m - (m - 4) = 4 by omega, ch4, hK]
  have hk2 : m.choose (m - 6) = F := by
    rw [← Nat.choose_symm (by omega), show m - (m - 6) = 6 by omega, ch6, hF]
  have hc1' : (m - 4).choose (m - 10) = c1 := by
    rw [← Nat.choose_symm (by omega), show m - 4 - (m - 10) = 6 by omega, ch6,
      show m - 4 - 5 = m - 9 by omega, show m - 4 - 4 = m - 8 by omega,
      show m - 4 - 3 = m - 7 by omega, show m - 4 - 2 = m - 6 by omega,
      show m - 4 - 1 = m - 5 by omega, hc1]
  have hc2' : (m - (m - 4)).choose (m - 6 - (m - 10)) = 1 := by
    rw [show m - (m - 4) = 4 by omega, show m - 6 - (m - 10) = 4 by omega, Nat.choose_self]
  have hc3' : m.choose (m - 4 + (m - 6) - 2 * (m - 10)) = c3 := by
    rw [show m - 4 + (m - 6) - 2 * (m - 10) = 10 by omega, ch10, hc3]
  have hc4' : (m - 4 + (m - 6) - 2 * (m - 10)).choose (m - 4 - (m - 10)) = 210 := by
    rw [show m - 4 + (m - 6) - 2 * (m - 10) = 10 by omega,
      show m - 4 - (m - 10) = 6 by omega]; decide
  exact yanParams_eq m (m - 4) (m - 6) (m - 10) K F c1 1 c3 210 mem rate
    hk1 hk2 hc1' hc2' hc3' hc4' (by simpa using hmem) (by simpa using hrate)

private theorem table2_three_eval (n p₀ p₁ p₂ e₀ e₁ e₂ φ Z S : ℕ) [NeZero n] (mem rate : ℚ)
    (hp₀ : p₀.Prime) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (h01 : p₀ ≠ p₁) (h02 : p₀ ≠ p₂) (h12 : p₁ ≠ p₂)
    (he₀ : 0 < e₀) (he₁ : 0 < e₁) (he₂ : 0 < e₂)
    (hn : n = p₀ ^ e₀ * p₁ ^ e₁ * p₂ ^ e₂) (hφ : Nat.totient n = φ)
    (hZ : n - φ = Z) (hS : n * φ / 8 = S)
    (hmem : 1 - (φ : ℚ) / (n : ℚ) = mem) (hrate : (φ : ℚ) / 8 = rate)
    (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (ZMod n) (ZMod n) N n Z S α,
      scheme.memoryRatio = mem ∧ scheme.transmissionRate = rate := by
  let p : Fin 3 → ℕ := ![p₀, p₁, p₂]; let exp : Fin 3 → ℕ := ![e₀, e₁, e₂]
  have hp : ∀ i : Fin 3, (p i).Prime := by intro i; fin_cases i <;> assumption
  have hinj : Function.Injective p := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hexp : ∀ i : Fin 3, 0 < exp i := by intro i; fin_cases i <;> assumption
  have hn' : n = ∏ i : Fin 3, p i ^ exp i := by
    rw [hn, Fin.prod_univ_three]; simp [p, exp, mul_assoc]
  obtain ⟨scheme, hm, hr⟩ :=
    theorem4_codedCaching (n := n) (m := 3) (by decide) hp hinj hexp hn' N α
  have hZ' : n - Nat.totient n = Z := by rw [hφ, hZ]
  have hS' : n * Nat.totient n / 2 ^ 3 = S := by rw [hφ]; simpa using hS
  rw [← hZ', ← hS']
  exact ⟨scheme, by rw [hm, hφ, hmem], by rw [hr, hφ]; norm_num at hrate ⊢; exact hrate⟩

private theorem cor3_case_eq (n₀ w K Z S : ℕ) (mem rate : ℚ)
    (hw : 0 < w) (hw_lt : w < n₀) (heq : n₀ = 2 * w - 1)
    (hK : 2 ^ n₀ = K) (hZ : K - Nat.choose n₀ w = Z) (hS : Nat.choose n₀ w * 2 ^ (w - 1) = S)
    (hmem : 1 - (Nat.choose n₀ w : ℚ) / (K : ℚ) = mem)
    (hrate : (Nat.choose n₀ w : ℚ) / (2 ^ (n₀ - w + 1) : ℚ) = rate)
    (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin n₀ → ZMod 2) (Fin n₀ → ZMod 2) N K Z S α,
      scheme.memoryRatio = mem ∧ scheme.transmissionRate = rate := by
  have hS' : (if n₀ = 2 * w - 1 then Nat.choose n₀ w * 2 ^ (w - 1)
      else Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i)) = S := by
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h), hS]
  have hZ' : 2 ^ n₀ - Nat.choose n₀ w = Z := by rw [hK, hZ]
  obtain ⟨scheme, hm, hr⟩ := corollary3_codedCaching hw hw_lt heq.le N α
  rw [← hK, ← hZ', ← hS']
  exact ⟨scheme, by rw [hm, ← hmem, ← hK]; push_cast; rfl,
    by rw [hr, ite_eq_left_iff.mpr (fun h ↦ absurd heq h), hrate]⟩

private theorem cor3_case_lt (n₀ w K Z S : ℕ) (mem rate : ℚ)
    (hw : 0 < w) (hw_lt : w < n₀) (hn : n₀ < 2 * w - 1)
    (hK : 2 ^ n₀ = K) (hZ : K - Nat.choose n₀ w = Z)
    (hS : Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i) = S)
    (hmem : 1 - (Nat.choose n₀ w : ℚ) / (K : ℚ) = mem) (hrate : (S : ℚ) / (K : ℚ) = rate)
    (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin n₀ → ZMod 2) (Fin n₀ → ZMod 2) N K Z S α,
      scheme.memoryRatio = mem ∧ scheme.transmissionRate = rate := by
  have hS' : (if n₀ = 2 * w - 1 then Nat.choose n₀ w * 2 ^ (w - 1)
      else Nat.choose n₀ w * (1 + ∑ i ∈ Finset.Icc 1 (n₀ - w), Nat.choose w i)) = S := by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne), hS]
  have hZ' : 2 ^ n₀ - Nat.choose n₀ w = Z := by rw [hK, hZ]
  obtain ⟨scheme, hm, hr⟩ := corollary3_codedCaching hw hw_lt hn.le N α
  rw [← hK, ← hZ', ← hS']
  exact ⟨scheme, by rw [hm, ← hmem, ← hK]; push_cast; rfl,
    by rw [hr, ite_eq_right_iff.mpr (fun h ↦ absurd h hn.ne), ← hrate, ← hS, ← hK]
       push_cast; rfl⟩

private theorem cor4_prime_eval (n₀ w p₀ F Z S : ℕ) [NeZero p₀] (mem rate : ℚ)
    (hw : 0 < w) (hp₀ : 2 ≤ p₀) (hw_lt : w < n₀)
    (hZ' : ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i = p₀ ^ n₀ - F)
    (hF_le : F ≤ p₀ ^ n₀) (hZ : F - Nat.choose n₀ w * (p₀ - 1) ^ w = Z)
    (hS : Nat.choose n₀ w * p₀ ^ w * (p₀ - 1) ^ w = S)
    (hmem : 1 - (Nat.choose n₀ w : ℚ) * ((p₀ : ℚ) - 1) ^ w / (F : ℚ) = mem)
    (hrate : (S : ℚ) / (F : ℚ) = rate) (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin n₀ → ZMod p₀) (Fin F) N F Z S (ZMod q)),
      scheme.memoryRatio = mem ∧ scheme.transmissionRate = rate := by
  have hF : p₀ ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i = F := by omega
  have hZ_eq : p₀ ^ n₀ - Nat.choose n₀ w * (p₀ - 1) ^ w -
      ∑ i ∈ Finset.range w, Nat.choose n₀ i * (p₀ - 1) ^ i = Z := by omega
  obtain ⟨_, q, hq, scheme, hm, hr, _⟩ := corollary4_codedCaching_exists_prime hw hp₀ hw_lt N
  rw [← hF, ← hZ_eq, ← hS]
  exact ⟨q, hq, scheme, by rw [hm, hF, ← hmem], by rw [hr, hS, hF, hrate]⟩

/-! ### Section VI-C: Analytical Generalization of Zhong–Cheng–Wei [50] -/

/-- Binomial tail symmetry identity: for `w ≤ n₀`,
`∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i = ∑ j ∈ Finset.range (n₀ - w + 1), Nat.choose n₀ j`. -/
theorem sum_choose_Icc_eq_sum_range_sub {n₀ w : ℕ} (hw : w ≤ n₀) :
    ∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i =
      ∑ j ∈ Finset.range (n₀ - w + 1), Nat.choose n₀ j := by
  refine Finset.sum_nbij (fun i ↦ n₀ - i) ?_ ?_ ?_ ?_
  · intro i hi; rw [Finset.mem_Icc] at hi; rw [Finset.mem_range]; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hi₁ hi₂; dsimp only at heq; omega
  · intro j hj; rw [Finset.mem_coe, Finset.mem_range] at hj
    exact ⟨n₀ - j, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp only; omega⟩
  · intro i hi; rw [Finset.mem_Icc] at hi; exact (Nat.choose_symm hi.2).symm

/-- Complement identity for the binary Hamming ball: for `w ≤ n₀`,
`2 ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i = ∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i`. -/
theorem two_pow_sub_sum_range_choose {n₀ w : ℕ} (hw : w ≤ n₀) :
    2 ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i =
      ∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i := by
  have hsum : (∑ i ∈ Finset.range w, Nat.choose n₀ i) +
      ∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i = 2 ^ n₀ := by
    rw [← Finset.Ico_succ_right_eq_Icc w n₀, Order.succ_eq_add_one,
      Finset.sum_range_add_sum_Ico _ (by omega), Nat.sum_range_choose]
  omega

/-- Combined binomial identities for the binary (`p₀ = 2`) specialization of Corollary 4
(Section VI-C, lines 1178–1183). -/
theorem sum_choose_Ico_eq_sum_range_sub {n₀ w : ℕ} (hw : w ≤ n₀) :
    ∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i =
      ∑ j ∈ Finset.range (n₀ - w + 1), Nat.choose n₀ j ∧
    2 ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i =
      ∑ i ∈ Finset.Icc w n₀, Nat.choose n₀ i :=
  ⟨sum_choose_Icc_eq_sum_range_sub hw, two_pow_sub_sum_range_choose hw⟩

/-- **Section VI-C (lines 1177–1183)**: when `p₀ = 2` and `0 < w < n₀`, setting `w' := n₀ - w`
gives `0 < w' < n₀` and shows that the Corollary 4 coded caching scheme matches the Table I
parameters of Zhong–Cheng–Wei [50] (`zhongChengWeiParams n₀ w'`). -/
theorem corollary4_binary_eq_zhongChengWei {n₀ w : ℕ} (hw : 0 < w) (hw_lt : w < n₀) (N : ℕ) :
    let w' := n₀ - w
    let F_cor4 := ∑ i ∈ Finset.range (w' + 1), Nat.choose n₀ i
    (0 < w' ∧ w' < n₀) ∧
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin n₀ → ZMod 2) (Fin F_cor4) N F_cor4
        (F_cor4 - Nat.choose n₀ w') (Nat.choose n₀ w' * 2 ^ (n₀ - w')) (ZMod q)),
      Fintype.card (Fin n₀ → ZMod 2) = 2 ^ n₀ ∧
      scheme.memoryRatio = 1 - (Nat.choose n₀ w' : ℚ) / (F_cor4 : ℚ) ∧
      scheme.transmissionRate = (Nat.choose n₀ w' * 2 ^ (n₀ - w') : ℚ) / (F_cor4 : ℚ) ∧
      (Fintype.card (Fin n₀ → ZMod 2), F_cor4, scheme.memoryRatio, scheme.transmissionRate) =
        zhongChengWeiParams n₀ w' := by
  intro w' F_cor4
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  obtain ⟨_, q, hq, scheme, hmem, hrate, _⟩ :=
    corollary4_codedCaching_exists_prime (p₀ := 2) hw le_rfl hw_lt N
  have hF_eq : 2 ^ n₀ - ∑ i ∈ Finset.range w, Nat.choose n₀ i * (2 - 1) ^ i = F_cor4 := by
    simp only [Nat.reduceSub, one_pow, mul_one]
    rw [two_pow_sub_sum_range_choose hw_lt.le, sum_choose_Icc_eq_sum_range_sub hw_lt.le]
  have hch_eq : Nat.choose n₀ w = Nat.choose n₀ w' := (Nat.choose_symm hw_lt.le).symm
  have hlt := corollary4_sum_add_choose_lt (p₀ := 2) hw le_rfl hw_lt
  simp only [Nat.reduceSub, one_pow, mul_one] at hlt
  have hZ_eq : 2 ^ n₀ - Nat.choose n₀ w * (2 - 1) ^ w -
      ∑ i ∈ Finset.range w, Nat.choose n₀ i * (2 - 1) ^ i = F_cor4 - Nat.choose n₀ w' := by
    simp only [Nat.reduceSub, one_pow, mul_one]
    rw [← hch_eq, ← hF_eq]; simp only [Nat.reduceSub, one_pow, mul_one]; omega
  have hS_eq : Nat.choose n₀ w * 2 ^ w * (2 - 1) ^ w = Nat.choose n₀ w' * 2 ^ (n₀ - w') := by
    simp only [Nat.reduceSub, one_pow, mul_one]; rw [hch_eq, show n₀ - w' = w by omega]
  have hcard : Fintype.card (Fin n₀ → ZMod 2) = 2 ^ n₀ := by simp
  rw [← hZ_eq, ← hF_eq, ← hS_eq]
  refine ⟨q, hq, scheme, hcard, by rw [hmem, hF_eq, hch_eq]; norm_num,
    by rw [hrate, hF_eq, hS_eq]; push_cast; rfl, ?_⟩
  rw [hcard, hmem, hrate, hF_eq, hS_eq, zhongChengWeiParams_def, hch_eq,
    show n₀ - w' = w by omega]
  simp only [Nat.cast_ofNat, show (2 : ℚ) - 1 = 1 by norm_num, one_pow, mul_one,
    Nat.cast_mul, Nat.cast_pow]
  rfl

/-! ### Section VI-A & Table II: Theorem 4 vs. Chittoor–Krishnan [22] -/

/-- **Table II, Row 1 (`n = 105 = 3 * 5 * 7`)**: `M/N = 19/35` and `R = 6 < 8` vs. `[22]`. -/
theorem table2_row1_n105 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (ZMod 105) (ZMod 105) N 105 57 630 α,
      Fintype.card (ZMod 105) = 105 ∧ scheme.memoryRatio = 19 / 35 ∧
      scheme.transmissionRate = 6 ∧
      let c := chittoorParams 2 2 4 2
      c = (105, 105, 19 / 35, 8) ∧ scheme.memoryRatio = c.2.2.1 ∧
      scheme.transmissionRate < c.2.2.2 := by
  have hφ : Nat.totient 105 = 48 := by
    rw [show (105 : ℕ) = 3 * (5 * 7) by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  obtain ⟨scheme, hm, hr⟩ := table2_three_eval 105 3 5 7 1 1 1 48 57 630 (19 / 35) 6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) hφ (by decide) (by norm_num)
    (by norm_num) (by norm_num) N α
  have hc : chittoorParams 2 2 4 2 = (105, 105, 19 / 35, 8) := by
    rw [chittoorParams_def, Finset.prod_range_succ, Finset.prod_range_one]
    simp only [qBinomOne_def]; norm_num
  exact ⟨scheme, ZMod.card 105, hm, hr, hc, by rw [hc, hm], by rw [hc, hr]; norm_num⟩

/-- **Table II, Row 2 (`n = 465 = 3 * 5 * 31`)**: `M/N = 15/31`, `R = 30`, `F = 465 < 4340`. -/
theorem table2_row2_n465 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (ZMod 465) (ZMod 465) N 465 225 13950 α,
      Fintype.card (ZMod 465) = 465 ∧ scheme.memoryRatio = 15 / 31 ∧
      scheme.transmissionRate = 30 ∧
      let c := chittoorParams 2 3 5 2
      c = (465, 4340, 91 / 155, 96 / 5) ∧ (465 : ℕ) < c.2.1 ∧
      scheme.memoryRatio < c.2.2.1 := by
  have hφ : Nat.totient 465 = 240 := by
    rw [show (465 : ℕ) = 3 * (5 * 31) by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime (by norm_num),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  obtain ⟨scheme, hm, hr⟩ := table2_three_eval 465 3 5 31 1 1 1 240 225 13950 (15 / 31) 30
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) hφ (by decide) (by norm_num)
    (by norm_num) (by norm_num) N α
  have hc : chittoorParams 2 3 5 2 = (465, 4340, 91 / 155, 96 / 5) := by
    rw [chittoorParams_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, qBinomOne_def]; norm_num
  exact ⟨scheme, ZMod.card 465, hm, hr, hc, by rw [hc]; norm_num, by rw [hc, hm]; norm_num⟩

/-- **Table II, Row 3 (`n = 1953 = 3^2 * 7 * 31`)**: `M/N = 97/217`, `R = 135`, `F < 546840`. -/
theorem table2_row3_n1953 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (ZMod 1953) (ZMod 1953) N 1953 873 263655 α,
      Fintype.card (ZMod 1953) = 1953 ∧ scheme.memoryRatio = 97 / 217 ∧
      scheme.transmissionRate = 135 ∧
      let c := chittoorParams 2 4 6 2
      c = (1953, 546840, 395 / 651, 256 / 5) ∧ (1953 : ℕ) < c.2.1 ∧
      scheme.memoryRatio < c.2.2.1 := by
  have hφ : Nat.totient 1953 = 1080 := by
    rw [show (1953 : ℕ) = 3 ^ 2 * (7 * 31) by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_mul (by norm_num), Nat.totient_prime_pow (by norm_num) (by decide),
      Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]; norm_num
  obtain ⟨scheme, hm, hr⟩ := table2_three_eval 1953 3 7 31 2 1 1 1080 873 263655 (97 / 217) 135
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by decide) (by decide) (by decide) (by norm_num) hφ (by decide) (by norm_num)
    (by norm_num) (by norm_num) N α
  have hc : chittoorParams 2 4 6 2 = (1953, 546840, 395 / 651, 256 / 5) := by
    rw [chittoorParams_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, qBinomOne_def]; norm_num
  exact ⟨scheme, ZMod.card 1953, hm, hr, hc, by rw [hc]; norm_num, by rw [hc, hm]; norm_num⟩

/-- **Table II, Row 4 (`n = 63 = 3^2 * 7`)**: `M/N = 3/7`, `R = 9`, `F = 63 < 5249664` vs.
`[22]` at `(1, 5, 6, 2)` (note: `PDA_1_.tex:1100` printed `5249660` for `F`). -/
theorem table2_row4_n63 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (ZMod 63) (ZMod 63) N 63 27 567 α,
      Fintype.card (ZMod 63) = 63 ∧ scheme.memoryRatio = 3 / 7 ∧
      scheme.transmissionRate = 9 ∧
      let c := chittoorParams 1 5 6 2
      c = (63, 5249664, 31 / 63, 16 / 3) ∧ (63 : ℕ) < c.2.1 ∧
      scheme.memoryRatio < c.2.2.1 := by
  let p : Fin 2 → ℕ := ![3, 7]; let exp : Fin 2 → ℕ := ![2, 1]
  have hp : ∀ i : Fin 2, (p i).Prime := by intro i; fin_cases i <;> norm_num [p]
  have hinj : Function.Injective p := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all [p]
  have hexp : ∀ i : Fin 2, 0 < exp i := by intro i; fin_cases i <;> decide
  have hn : (63 : ℕ) = ∏ i : Fin 2, p i ^ exp i := by simp [p, exp, Fin.prod_univ_two]
  have hφ : Nat.totient 63 = 36 := by
    rw [show (63 : ℕ) = 3 ^ 2 * 7 by norm_num, Nat.totient_mul (by norm_num),
      Nat.totient_prime_pow (by norm_num) (by decide), Nat.totient_prime (by norm_num)]; norm_num
  have hZ : 63 - Nat.totient 63 = 27 := by omega
  have hS : 63 * Nat.totient 63 / 2 ^ 2 = 567 := by rw [hφ]; norm_num
  obtain ⟨scheme, hm, hr⟩ :=
    theorem4_codedCaching (n := 63) (m := 2) (by decide) hp hinj hexp hn N α
  have hc : chittoorParams 1 5 6 2 = (63, 5249664, 31 / 63, 16 / 3) := by
    rw [chittoorParams_def]
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, qBinomOne_def]; norm_num
  rw [← hZ, ← hS]
  exact ⟨scheme, ZMod.card 63, by rw [hm, hφ]; norm_num, by rw [hr, hφ]; norm_num, hc,
    by rw [hc]; norm_num, by rw [hc, hm, hφ]; norm_num⟩

/-! ### Section VI-B & Table III: Corollary 3 vs. [14] and [80000] + Erratum Disproof & Repair -/

/-- **Erratum disproof for Table III, Row 1 (`PDA_1_.tex:1128`)**: at `(n₀, w) = (13, 7)`,
`corollary3_codedCaching` gives `K = F = 8192 ≠ 4096`, `M/N = 1619/2048 < 4/5`, and
`R = 429/32 = 13.40625 ≠ 23.2`. -/
theorem erratum_table3_13_7_disproof (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin 13 → ZMod 2) (Fin 13 → ZMod 2) N 8192 6476 109824 α,
      Fintype.card (Fin 13 → ZMod 2) = 8192 ∧ (8192 : ℕ) ≠ 4096 ∧
      scheme.memoryRatio = 1619 / 2048 ∧ scheme.memoryRatio < 4 / 5 ∧
      scheme.transmissionRate = 429 / 32 ∧ scheme.transmissionRate ≠ 232 / 10 := by
  have hch : Nat.choose 13 7 = 1716 := by rw [← Nat.choose_symm (by decide), ch6]
  obtain ⟨scheme, hm, hr⟩ := cor3_case_eq 13 7 8192 6476 109824 (1619 / 2048) (429 / 32)
    (by decide) (by decide) rfl (by norm_num) (by rw [hch]) (by rw [hch]; norm_num)
    (by rw [hch]; norm_num) (by rw [hch]; norm_num) N α
  exact ⟨scheme, by simp, by decide, hm, by rw [hm]; norm_num, hr, by rw [hr]; norm_num⟩

/-- **Table III, Row 1 sharp repair (`(n₀, w) = (12, 7)`)**: `K = F = 4096`, `M/N = 413/512`,
`R = 1485/64 = 23.203125`, matching `(4096, 4096, 0.81, 23.2)` and outperforming `[14]` and
the rate of `[80000]`. -/
theorem table3_row1_repair_12_7 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin 12 → ZMod 2) (Fin 12 → ZMod 2) N 4096 3304 95040 α,
      Fintype.card (Fin 12 → ZMod 2) = 4096 ∧ scheme.memoryRatio = 413 / 512 ∧
      (80 / 100 : ℚ) < scheme.memoryRatio ∧ scheme.memoryRatio < 81 / 100 ∧
      scheme.transmissionRate = 1485 / 64 ∧
      (2320 / 100 : ℚ) < scheme.transmissionRate ∧ scheme.transmissionRate < 2321 / 100 ∧
      let y := yanStrongBipartiteParams 16 12 10 6
      let a := aravindLiftingParams 5 256 1
      y = (1820, 8008, 23 / 26, 210) ∧ a = (8192, 8192, 6661 / 8192, 1531 / 32) ∧
      y.1 < (4096 : ℕ) ∧ (4096 : ℕ) < y.2.1 ∧ scheme.memoryRatio < y.2.2.1 ∧
      scheme.transmissionRate < y.2.2.2 ∧ scheme.transmissionRate < a.2.2.2 := by
  have hch : Nat.choose 12 7 = 792 := by rw [← Nat.choose_symm (by decide), ch5]
  have hsum : 1 + ∑ i ∈ Finset.Icc 1 (12 - 7), Nat.choose 7 i = 120 := by decide
  obtain ⟨scheme, hm, hr⟩ := cor3_case_lt 12 7 4096 3304 95040 (413 / 512) (1485 / 64)
    (by decide) (by decide) (by decide) (by norm_num) (by rw [hch]) (by rw [hch, hsum])
    (by rw [hch]; norm_num) (by norm_num) N α
  have hy : yanStrongBipartiteParams 16 12 10 6 = (1820, 8008, 23 / 26, 210) := yanParams_eq
    16 12 10 6 1820 8008 924 1 8008 210 (23 / 26) 210
    (by rw [← Nat.choose_symm (by decide), ch4]) (by rw [← Nat.choose_symm (by decide), ch6])
    (by rw [ch6]) (by decide) (by rw [← Nat.choose_symm (by decide), ch6]) (by decide)
    (by norm_num) (by norm_num)
  have ha : aravindLiftingParams 5 256 1 = (8192, 8192, 6661 / 8192, 1531 / 32) := by
    rw [aravindLiftingParams_def]; norm_num
  exact ⟨scheme, by simp, hm, by rw [hm]; norm_num, by rw [hm]; norm_num, hr,
    by rw [hr]; norm_num, by rw [hr]; norm_num, hy, ha, by rw [hy]; norm_num,
    by rw [hy]; norm_num, by rw [hy, hm]; norm_num, by rw [hy, hr]; norm_num,
    by rw [ha, hr]; norm_num⟩

/-- **Table III, Row 2 (`(n₀, w) = (15, 8)`)**: `K = F = 32768`, `M/N = 26333/32768`, and
`R = 6435/256 = 25.13671875`, vs. `[14]` `(20, 5, 6, 3)` and `[80000]` `(6, 512, 1)`. -/
theorem table3_row2_15_8 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin 15 → ZMod 2) (Fin 15 → ZMod 2) N 32768 26333 823680 α,
      Fintype.card (Fin 15 → ZMod 2) = 32768 ∧ scheme.memoryRatio = 26333 / 32768 ∧
      (80 / 100 : ℚ) < scheme.memoryRatio ∧ scheme.memoryRatio < 81 / 100 ∧
      scheme.transmissionRate = 6435 / 256 ∧
      (251 / 10 : ℚ) < scheme.transmissionRate ∧ scheme.transmissionRate < 252 / 10 ∧
      let y := yanStrongBipartiteParams 20 5 6 3
      let a := aravindLiftingParams 6 512 1
      y = (15504, 38760, 3421 / 3876, 4) ∧ a = (32768, 32768, 14595 / 16384, 1789 / 32) ∧
      y.1 < (32768 : ℕ) ∧ (32768 : ℕ) < y.2.1 ∧ scheme.memoryRatio < y.2.2.1 ∧
      scheme.memoryRatio < a.2.2.1 ∧ scheme.transmissionRate < a.2.2.2 := by
  have hch : Nat.choose 15 8 = 6435 := by rw [← Nat.choose_symm (by decide), ch7]
  obtain ⟨scheme, hm, hr⟩ := cor3_case_eq 15 8 32768 26333 823680 (26333 / 32768) (6435 / 256)
    (by decide) (by decide) rfl (by norm_num) (by rw [hch]) (by rw [hch]; norm_num)
    (by rw [hch]; norm_num) (by rw [hch]; norm_num) N α
  have hy : yanStrongBipartiteParams 20 5 6 3 = (15504, 38760, 3421 / 3876, 4) := yanParams_eq
    20 5 6 3 15504 38760 10 455 15504 10 (3421 / 3876) 4
    (by rw [ch5]) (by rw [ch6]) (by decide)
    (by rw [show 20 - 5 = 15 by rfl, show 6 - 3 = 3 by rfl]; decide)
    (by rw [show 5 + 6 - 2 * 3 = 5 by rfl, ch5]) (by decide) (by norm_num) (by norm_num)
  have ha : aravindLiftingParams 6 512 1 = (32768, 32768, 14595 / 16384, 1789 / 32) := by
    rw [aravindLiftingParams_def]; norm_num
  exact ⟨scheme, by simp, hm, by rw [hm]; norm_num, by rw [hm]; norm_num, hr,
    by rw [hr]; norm_num, by rw [hr]; norm_num, hy, ha, by rw [hy]; norm_num,
    by rw [hy]; norm_num, by rw [hy, hm]; norm_num, by rw [ha, hm]; norm_num,
    by rw [ha, hr]; norm_num⟩

/-- **Table III, Row 3 (`(n₀, w) = (16, 9)`)**: `K = F = 65536`, `M/N = 3381/4096`, and
`R = 179465/2048`, strictly improving on `[14]` `(20, 14, 12, 7)` and `[80000]` `(6, 1024, 1)`. -/
theorem table3_row3_16_9 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin 16 → ZMod 2) (Fin 16 → ZMod 2) N 65536 54096 5742880 α,
      Fintype.card (Fin 16 → ZMod 2) = 65536 ∧ scheme.memoryRatio = 3381 / 4096 ∧
      (82 / 100 : ℚ) < scheme.memoryRatio ∧ scheme.memoryRatio < 83 / 100 ∧
      scheme.transmissionRate = 179465 / 2048 ∧
      (876 / 10 : ℚ) < scheme.transmissionRate ∧ scheme.transmissionRate < 877 / 10 ∧
      let y := yanStrongBipartiteParams 20 14 12 7
      let a := aravindLiftingParams 6 1024 1
      y = (38760, 125970, 1351 / 1615, 792) ∧ a = (65536, 65536, 29187 / 32768, 3581 / 32) ∧
      y.1 < (65536 : ℕ) ∧ (65536 : ℕ) < y.2.1 ∧ scheme.memoryRatio < y.2.2.1 ∧
      scheme.transmissionRate < y.2.2.2 ∧ scheme.memoryRatio < a.2.2.1 ∧
      scheme.transmissionRate < a.2.2.2 := by
  have hch : Nat.choose 16 9 = 11440 := by rw [← Nat.choose_symm (by decide), ch7]
  have hsum : 1 + ∑ i ∈ Finset.Icc 1 (16 - 9), Nat.choose 9 i = 502 := by decide
  obtain ⟨scheme, hm, hr⟩ := cor3_case_lt 16 9 65536 54096 5742880 (3381 / 4096) (179465 / 2048)
    (by decide) (by decide) (by decide) (by norm_num) (by rw [hch]) (by rw [hch, hsum])
    (by rw [hch]; norm_num) (by norm_num) N α
  have hy : yanStrongBipartiteParams 20 14 12 7 = (38760, 125970, 1351 / 1615, 792) :=
    yanParams_eq 20 14 12 7 38760 125970 3432 6 125970 792 (1351 / 1615) 792
      (by rw [← Nat.choose_symm (by decide), ch6]) (by rw [← Nat.choose_symm (by decide), ch8])
      (by rw [ch7]) (by decide) (by rw [← Nat.choose_symm (by decide), ch8])
      (by rw [← Nat.choose_symm (by decide), ch5]) (by norm_num) (by norm_num)
  have ha : aravindLiftingParams 6 1024 1 = (65536, 65536, 29187 / 32768, 3581 / 32) := by
    rw [aravindLiftingParams_def]; norm_num
  exact ⟨scheme, by simp, hm, by rw [hm]; norm_num, by rw [hm]; norm_num, hr,
    by rw [hr]; norm_num, by rw [hr]; norm_num, hy, ha, by rw [hy]; norm_num,
    by rw [hy]; norm_num, by rw [hy, hm]; norm_num, by rw [hy, hr]; norm_num,
    by rw [ha, hm]; norm_num, by rw [ha, hr]; norm_num⟩

/-- **Table III, Row 4 (`(n₀, w) = (23, 15)`)**: `K = F = 8388608`, `M/N = 3949147/4194304`,
and exact rate `5594237583/4194304 = 11188475166/8388608` (`1333.77 < R < 1333.78`, disproving
printed `1338.0` at `PDA_1_.tex:1140`), compared against `[14]` and `[80000]`. -/
theorem table3_row4_23_15 (N : ℕ) (α : Type*) [AddCommGroup α] :
    ∃ scheme : CodedCachingScheme (Fin 23 → ZMod 2) (Fin 23 → ZMod 2) N
        8388608 7898294 11188475166 α,
      Fintype.card (Fin 23 → ZMod 2) = 8388608 ∧ scheme.memoryRatio = 3949147 / 4194304 ∧
      (94 / 100 : ℚ) < scheme.memoryRatio ∧ scheme.memoryRatio < 95 / 100 ∧
      scheme.transmissionRate = 5594237583 / 4194304 ∧
      (133377 / 100 : ℚ) < scheme.transmissionRate ∧ scheme.transmissionRate < 133378 / 100 ∧
      scheme.transmissionRate ≠ 1338 ∧
      let y := yanStrongBipartiteParams 26 16 12 5
      let a := aravindLiftingParams 7 65536 1
      y = (5311735, 9657700, 35129 / 37145, 5148) ∧
      a = (8388608, 8388608, 7864327 / 8388608, 524281 / 128) ∧
      y.1 < (8388608 : ℕ) ∧ (8388608 : ℕ) < y.2.1 ∧ scheme.memoryRatio < y.2.2.1 ∧
      scheme.transmissionRate < y.2.2.2 ∧ scheme.transmissionRate < a.2.2.2 := by
  have hch : Nat.choose 23 15 = 490314 := by rw [← Nat.choose_symm (by decide), ch8]
  have hsum : 1 + ∑ i ∈ Finset.Icc 1 (23 - 15), Nat.choose 15 i = 22819 := by
    have c4 : Nat.choose 15 4 = 1365 := by rw [ch4]
    have c5 : Nat.choose 15 5 = 3003 := by rw [ch5]
    have c6 : Nat.choose 15 6 = 5005 := by rw [ch6]
    have c7 : Nat.choose 15 7 = 6435 := by rw [ch7]
    have c8 : Nat.choose 15 8 = 6435 := by rw [← Nat.choose_symm (by decide)]; exact c7
    rw [show Finset.Icc 1 (23 - 15) = {1, 2, 3, 4, 5, 6, 7, 8} by decide]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
      Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, c4, c5, c6, c7, c8]
    decide
  obtain ⟨scheme, hm, hr⟩ := cor3_case_lt 23 15 8388608 7898294 11188475166
    (3949147 / 4194304) (5594237583 / 4194304) (by decide) (by decide) (by decide) (by norm_num)
    (by rw [hch]) (by rw [hch, hsum]) (by rw [hch]; norm_num) (by norm_num) N α
  have hy : yanStrongBipartiteParams 26 16 12 5 = (5311735, 9657700, 35129 / 37145, 5148) :=
    yanParams_eq 26 16 12 5 5311735 9657700 4368 120 1562275 31824 (35129 / 37145) 5148
      (by rw [← Nat.choose_symm (by decide), ch10]) (by rw [ch12]) (by rw [ch5]) (by decide)
      (by rw [← Nat.choose_symm (by decide), ch8]) (by rw [← Nat.choose_symm (by decide), ch7])
      (by norm_num) (by norm_num)
  have ha : aravindLiftingParams 7 65536 1 =
      (8388608, 8388608, 7864327 / 8388608, 524281 / 128) := by
    rw [aravindLiftingParams_def]; norm_num
  exact ⟨scheme, by simp, hm, by rw [hm]; norm_num, by rw [hm]; norm_num, hr,
    by rw [hr]; norm_num, by rw [hr]; norm_num, by rw [hr]; norm_num, hy, ha,
    by rw [hy]; norm_num, by rw [hy]; norm_num, by rw [hy, hm]; norm_num,
    by rw [hy, hr]; norm_num, by rw [ha, hr]; norm_num⟩

/-! ### Section VI-C & Table IV: Corollary 4 vs. Yan–Tang–Cheng [14] -/

/-- **Table IV, Row 1 (`(7, 6, 6)`)**: `K = 279936`, `F = 187500`, `M/N = 5/12`, `R = 27216`,
strictly outperforming `[14]` at `(40, 36, 34, 30)` on all four metrics. -/
theorem table4_row1_7_6_6 (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin 7 → ZMod 6) (Fin 187500) N
        187500 78125 5103000000 (ZMod q)),
      Fintype.card (Fin 7 → ZMod 6) = 279936 ∧ scheme.memoryRatio = 5 / 12 ∧
      scheme.transmissionRate = 27216 ∧
      let y := yanStrongBipartiteParams 40 36 34 30
      y = (91390, 3838380, 22507 / 45695, 46376) ∧
      y.1 < (279936 : ℕ) ∧ (187500 : ℕ) < y.2.1 ∧
      scheme.memoryRatio < y.2.2.1 ∧ scheme.transmissionRate < y.2.2.2 := by
  have hZ' : ∑ i ∈ Finset.range 6, Nat.choose 7 i * (6 - 1) ^ i = 92436 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; decide
  have hch : Nat.choose 7 6 = 7 := by decide
  obtain ⟨q, hq, scheme, hm, hr⟩ := cor4_prime_eval 7 6 6 187500 78125 5103000000 (5 / 12) 27216
    (by decide) (by decide) (by decide) (by rw [hZ']; norm_num) (by norm_num)
    (by rw [hch]; norm_num) (by rw [hch]; norm_num) (by rw [hch]; norm_num) (by norm_num) N
  have hy : yanStrongBipartiteParams 40 36 34 30 = (91390, 3838380, 22507 / 45695, 46376) :=
    yan_m46 40 91390 3838380 1947792 847660528 (22507 / 45695) 46376 (by decide)
      rfl rfl rfl rfl (by norm_num) (by norm_num)
  exact ⟨q, hq, scheme, by simp, hm, hr, hy, by rw [hy]; norm_num, by rw [hy]; norm_num,
    by rw [hy, hm]; norm_num, by rw [hy, hr]; norm_num⟩

/-- **Table IV, Row 2 (`(8, 7, 6)`)**: `K = 1679616`, `F = 1015625`, `M/N = 5/13`,
`R = 2239488/13`, strictly outperforming `[14]` at `(54, 50, 48, 44)` on all four metrics. -/
theorem table4_row2_8_7_6 (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin 8 → ZMod 6) (Fin 1015625) N
        1015625 390625 174960000000 (ZMod q)),
      Fintype.card (Fin 8 → ZMod 6) = 1679616 ∧ scheme.memoryRatio = 5 / 13 ∧
      scheme.transmissionRate = 2239488 / 13 ∧ scheme.transmissionRate ≠ 172270 ∧
      let y := yanStrongBipartiteParams 54 50 48 44
      y = (316251, 25827165, 13519 / 35139, 194580) ∧
      y.1 < (1679616 : ℕ) ∧ (1015625 : ℕ) < y.2.1 ∧
      scheme.memoryRatio < y.2.2.1 ∧ scheme.transmissionRate < y.2.2.2 := by
  have hZ' : ∑ i ∈ Finset.range 7, Nat.choose 8 i * (6 - 1) ^ i = 663991 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; decide
  have hch : Nat.choose 8 7 = 8 := by decide
  obtain ⟨q, hq, scheme, hm, hr⟩ := cor4_prime_eval 8 7 6 1015625 390625 174960000000
    (5 / 13) (2239488 / 13) (by decide) (by decide) (by decide) (by rw [hZ']; norm_num)
    (by norm_num) (by rw [hch]; norm_num) (by rw [hch]; norm_num)
    (by rw [hch]; norm_num) (by norm_num) N
  have hy : yanStrongBipartiteParams 54 50 48 44 = (316251, 25827165, 13519 / 35139, 194580) :=
    yan_m46 54 316251 25827165 15890700 23930713170 (13519 / 35139) 194580 (by decide)
      rfl rfl rfl rfl (by norm_num) (by norm_num)
  exact ⟨q, hq, scheme, by simp, hm, hr, by rw [hr]; norm_num, hy, by rw [hy]; norm_num,
    by rw [hy]; norm_num, by rw [hy, hm]; norm_num, by rw [hy, hr]; norm_num⟩

/-- **Table IV, Row 3 (`(8, 6, 4)`)**: `K = 65536`, `F = 44469`, `M/N = 33/61`, `R = 114688/61`,
strictly outperforming `[14]` at `(26, 22, 20, 16)` on all four metrics. -/
theorem table4_row3_8_6_4 (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin 8 → ZMod 4) (Fin 44469) N 44469 24057 83607552 (ZMod q)),
      Fintype.card (Fin 8 → ZMod 4) = 65536 ∧ scheme.memoryRatio = 33 / 61 ∧
      scheme.transmissionRate = 114688 / 61 ∧
      let y := yanStrongBipartiteParams 26 22 20 16
      y = (14950, 230230, 2021 / 2990, 4845) ∧
      y.1 < (65536 : ℕ) ∧ (44469 : ℕ) < y.2.1 ∧
      scheme.memoryRatio < y.2.2.1 ∧ scheme.transmissionRate < y.2.2.2 := by
  have hZ' : ∑ i ∈ Finset.range 6, Nat.choose 8 i * (4 - 1) ^ i = 21067 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; decide
  have hch : Nat.choose 8 6 = 28 := by decide
  obtain ⟨q, hq, scheme, hm, hr⟩ := cor4_prime_eval 8 6 4 44469 24057 83607552
    (33 / 61) (114688 / 61) (by decide) (by decide) (by decide) (by rw [hZ']; norm_num)
    (by norm_num) (by rw [hch]; norm_num) (by rw [hch]; norm_num)
    (by rw [hch]; norm_num) (by norm_num) N
  have hy : yanStrongBipartiteParams 26 22 20 16 = (14950, 230230, 2021 / 2990, 4845) :=
    yan_m46 26 14950 230230 74613 5311735 (2021 / 2990) 4845 (by decide)
      rfl rfl rfl rfl (by norm_num) (by norm_num)
  exact ⟨q, hq, scheme, by simp, hm, hr, hy, by rw [hy]; norm_num, by rw [hy]; norm_num,
    by rw [hy, hm]; norm_num, by rw [hy, hr]; norm_num⟩

/-- **Table IV, Row 4 (`(6, 4, 5)`)**: `K = 15625`, `F = 14080`, `M/N = 8/11`, `R = 1875/11`,
strictly outperforming `[14]` at `(20, 16, 14, 10)` on all four metrics. -/
theorem table4_row4_6_4_5 (N : ℕ) :
    ∃ (q : ℕ) (_ : Fact q.Prime)
      (scheme : CodedCachingScheme (Fin 6 → ZMod 5) (Fin 14080) N 14080 10240 2400000 (ZMod q)),
      Fintype.card (Fin 6 → ZMod 5) = 15625 ∧ scheme.memoryRatio = 8 / 11 ∧
      scheme.transmissionRate = 1875 / 11 ∧
      let y := yanStrongBipartiteParams 20 16 14 10
      y = (4845, 38760, 3844 / 4845, 1001) ∧
      y.1 < (15625 : ℕ) ∧ (14080 : ℕ) < y.2.1 ∧
      scheme.memoryRatio < y.2.2.1 ∧ scheme.transmissionRate < y.2.2.2 := by
  have hZ' : ∑ i ∈ Finset.range 4, Nat.choose 6 i * (5 - 1) ^ i = 1545 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; decide
  have hch : Nat.choose 6 4 = 15 := by decide
  obtain ⟨q, hq, scheme, hm, hr⟩ := cor4_prime_eval 6 4 5 14080 10240 2400000
    (8 / 11) (1875 / 11) (by decide) (by decide) (by decide) (by rw [hZ']; norm_num)
    (by norm_num) (by rw [hch]; norm_num) (by rw [hch]; norm_num)
    (by rw [hch]; norm_num) (by norm_num) N
  have hy : yanStrongBipartiteParams 20 16 14 10 = (4845, 38760, 3844 / 4845, 1001) :=
    yan_m46 20 4845 38760 8008 184756 (3844 / 4845) 1001 (by decide)
      rfl rfl rfl rfl (by norm_num) (by norm_num)
  exact ⟨q, hq, scheme, by simp, hm, hr, hy, by rw [hy]; norm_num, by rw [hy]; norm_num,
    by rw [hy, hm]; norm_num, by rw [hy, hr]; norm_num⟩

end Papers.arxiv_2207_09690
