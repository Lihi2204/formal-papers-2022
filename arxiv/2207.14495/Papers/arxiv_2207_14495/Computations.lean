module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Octavio A. Agustín-Aquino, "Wang-Sun
   Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$", arXiv:2207.14495,
   https://arxiv.org/abs/2207.14495, DOI: https://doi.org/10.5281/zenodo.7997988. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14495.WangSunDelta

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum
import TauCeti.Data.ZMod.FinEquiv
import TauCeti.GroupTheory.Perm.Inversion

/-!
# Exact Verification of Tables 1 and 2, OEIS A054785 Divergence, and Concrete Witnesses

Exact, kernel-checked verification of all tabulated numerical evaluations and remarks in
Octavio A. Agustín-Aquino, *Wang-Sun Formula in $\overrightarrow{GL}(\mathbb{Z}/2k\mathbb{Z})$*
(`arXiv:2207.14495`, 2022-07-29; compiled source `sun_sums.tex`),
including:

1. **Table 1**: exact values of `wangSunSumQ k ζ` for
   $k \in \{3, 4, 5, 6, 7, 8, 9, 10, 11, 12\}$ over any field `K` with a primitive $2k$-th root of
   unity $\zeta$, plus the $k = 18$ divergence from OEIS A054785 ($\sigma_1(18) - \sigma_1(9) = 26$
   versus $s_1^*(36) - s_1^*(18) = 20$).
2. **Table 2**: exact rational values of `wangSunSumDelta k ζ` for all
   seven tabulated rows $k \in \{3, 4, 5, 6, 7, 8, 9\}$ (modulus $2k \in \{6, 8, 10, 12, 14, 16,
   18\}$) over any characteristic-zero field `K` with a primitive $2k$-th root of unity $\zeta$,
   together with $k \in \{1, 2\}$.
3. **Section 4 tritone counterexample (errata witness)**: explicit witness that the prose in
   Section 4 swaps the parity condition on $k$ (for even $k = 2$ and $k = 4$, there exist
   tritone-free quasipolarities in $Q_k$, whereas for odd $k$, every $\pi \in Q_k$ admits a
   tritone pair).

## Main declarations

- `Papers.arxiv_2207_14495.wangSunSumQ_three` through
  `Papers.arxiv_2207_14495.wangSunSumQ_twelve`: exact verification of all ten entries of Table 1
  ($k = 3, \dots, 12$).
- `Papers.arxiv_2207_14495.oeis_A054785_divergence_eighteen`: verification that at $k = 18$,
  $s_1^*(36) - s_1^*(18) = 20$ while $\sigma_1(18) - \sigma_1(9) = 26$, matching Section 2 prose.
- `Papers.arxiv_2207_14495.wangSunSumDelta_one`,
  `Papers.arxiv_2207_14495.wangSunSumDelta_two`, and
  `Papers.arxiv_2207_14495.wangSunSumDelta_three` through
  `Papers.arxiv_2207_14495.wangSunSumDelta_nine`: exact rational evaluations of
  `wangSunSumDelta k ζ` for $k = 1, 2$ and all seven rows of Table 2 ($k = 3, \dots, 9$, labeled
  by modulus $2k = 6, 8, 10, 12, 14, 16, 18$ in the source table).
- `Papers.arxiv_2207_14495.tritone_even_counterexample`: concrete witnesses at $k = 2$ and
  $k = 4$ showing that for even $k$ not every quasipolarity has a tritone pair, together with
  the true parity statements for odd $k$ and even $k$.

## Source correspondence

- `sun_sums.tex`:
  - Table 1 (, lines 105–115): `wangSunSumQ_three`–`wangSunSumQ_twelve`
  - Section 2 OEIS A054785 remark (lines 128–130): `oeis_A054785_divergence_eighteen`
  - Table 2 (, lines 255–271): `wangSunSumDelta_three`–
    `wangSunSumDelta_nine`
  - Section 4 (, lines 275–281): `tritone_even_counterexample`
-/

public section

namespace Papers.arxiv_2207_14495

open TauCeti

section Table1AndOEIS

/-- Helper: exact evaluation of `ArithmeticFunction.unitarySigma 1 n` on concrete small `n` by
decidable computation. -/
private lemma unitarySigma_one_eq_sum_filter (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.unitarySigma 1 n =
      ∑ d ∈ (Finset.Icc 1 n).filter (fun d ↦ d ∣ n ∧ Nat.Coprime d (n / d)), d := by
  rw [ArithmeticFunction.unitarySigma_apply]
  have hset : n.unitaryDivisors =
      (Finset.Icc 1 n).filter (fun d ↦ d ∣ n ∧ Nat.Coprime d (n / d)) := by
    ext d
    simp only [Nat.mem_unitaryDivisors, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨hdvd, hcop, _⟩
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hn (zero_dvd_iff.mp (h0 ▸ hdvd))
      have hd_le : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
      exact ⟨⟨hd_pos, hd_le⟩, hdvd, hcop⟩
    · rintro ⟨_, hdvd, hcop⟩
      exact ⟨hdvd, hcop, hn⟩
  rw [hset]
  simp

private lemma unitarySigma_diff_4 :
    ArithmeticFunction.unitarySigma 1 8 - ArithmeticFunction.unitarySigma 1 4 = 4 := by
  rw [unitarySigma_one_eq_sum_filter 8 (by decide),
    unitarySigma_one_eq_sum_filter 4 (by decide)]
  decide

private lemma unitarySigma_diff_6 :
    ArithmeticFunction.unitarySigma 1 12 - ArithmeticFunction.unitarySigma 1 6 = 8 := by
  rw [unitarySigma_one_eq_sum_filter 12 (by decide),
    unitarySigma_one_eq_sum_filter 6 (by decide)]
  decide

private lemma unitarySigma_diff_8 :
    ArithmeticFunction.unitarySigma 1 16 - ArithmeticFunction.unitarySigma 1 8 = 8 := by
  rw [unitarySigma_one_eq_sum_filter 16 (by decide),
    unitarySigma_one_eq_sum_filter 8 (by decide)]
  decide

private lemma unitarySigma_diff_10 :
    ArithmeticFunction.unitarySigma 1 20 - ArithmeticFunction.unitarySigma 1 10 = 12 := by
  rw [unitarySigma_one_eq_sum_filter 20 (by decide),
    unitarySigma_one_eq_sum_filter 10 (by decide)]
  decide

private lemma unitarySigma_diff_12 :
    ArithmeticFunction.unitarySigma 1 24 - ArithmeticFunction.unitarySigma 1 12 = 16 := by
  rw [unitarySigma_one_eq_sum_filter 24 (by decide),
    unitarySigma_one_eq_sum_filter 12 (by decide)]
  decide

private lemma unitarySigma_diff_18 :
    ArithmeticFunction.unitarySigma 1 36 - ArithmeticFunction.unitarySigma 1 18 = 20 := by
  rw [unitarySigma_one_eq_sum_filter 36 (by decide),
    unitarySigma_one_eq_sum_filter 18 (by decide)]
  decide

/-- Table 1, $k = 3$: `wangSunSumQ 3 ζ = 0`. -/
theorem wangSunSumQ_three {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 3)) :
    wangSunSumQ 3 ζ = 0 :=
  wangSunSumQ_of_odd (by decide : Odd 3) hζ

/-- Table 1, $k = 4$: `wangSunSumQ 4 ζ = 4`. -/
theorem wangSunSumQ_four {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 4)) :
    wangSunSumQ 4 ζ = 4 := by
  rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, ite_eq_left (by decide : 2 ∣ 4),
    unitarySigma_diff_4]
  norm_num

/-- Table 1, $k = 5$: `wangSunSumQ 5 ζ = 0`. -/
theorem wangSunSumQ_five {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 5)) :
    wangSunSumQ 5 ζ = 0 :=
  wangSunSumQ_of_odd (by decide : Odd 5) hζ

/-- Table 1, $k = 6$: `wangSunSumQ 6 ζ = 8`. -/
theorem wangSunSumQ_six {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 6)) :
    wangSunSumQ 6 ζ = 8 := by
  rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, ite_eq_left (by decide : 2 ∣ 6),
    unitarySigma_diff_6]
  norm_num

/-- Table 1, $k = 7$: `wangSunSumQ 7 ζ = 0`. -/
theorem wangSunSumQ_seven {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 7)) :
    wangSunSumQ 7 ζ = 0 :=
  wangSunSumQ_of_odd (by decide : Odd 7) hζ

/-- Table 1, $k = 8$: `wangSunSumQ 8 ζ = 8`. -/
theorem wangSunSumQ_eight {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 8)) :
    wangSunSumQ 8 ζ = 8 := by
  rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, ite_eq_left (by decide : 2 ∣ 8),
    unitarySigma_diff_8]
  norm_num

/-- Table 1, $k = 9$: `wangSunSumQ 9 ζ = 0`. -/
theorem wangSunSumQ_nine {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 9)) :
    wangSunSumQ 9 ζ = 0 :=
  wangSunSumQ_of_odd (by decide : Odd 9) hζ

/-- Table 1, $k = 10$: `wangSunSumQ 10 ζ = 12`. -/
theorem wangSunSumQ_ten {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 10)) :
    wangSunSumQ 10 ζ = 12 := by
  rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, ite_eq_left (by decide : 2 ∣ 10),
    unitarySigma_diff_10]
  norm_num

/-- Table 1, $k = 11$: `wangSunSumQ 11 ζ = 0`. -/
theorem wangSunSumQ_eleven {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 11)) :
    wangSunSumQ 11 ζ = 0 :=
  wangSunSumQ_of_odd (by decide : Odd 11) hζ

/-- Table 1, $k = 12$: `wangSunSumQ 12 ζ = 16`. -/
theorem wangSunSumQ_twelve {K : Type*} [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * 12)) :
    wangSunSumQ 12 ζ = 16 := by
  rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, ite_eq_left (by decide : 2 ∣ 12),
    unitarySigma_diff_12]
  norm_num

/-- Section 2 OEIS A054785 remark: for $k = 18$, `wangSunSumQ 18 ζ = 20`, whereas the difference
of ordinary divisor sums $\sigma_1(18) - \sigma_1(9)$ (OEIS A054785 at $n = 9 = k/2$) equals $26$.
-/
theorem oeis_A054785_divergence_eighteen {K : Type*} [Field K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 18)) :
    wangSunSumQ 18 ζ = 20 ∧
      ArithmeticFunction.sigma 1 18 - ArithmeticFunction.sigma 1 9 = 26 := by
  refine ⟨?_, ?_⟩
  · rw [wangSunSumQ_eq_ite_unitarySigma_sub hζ, ite_eq_left (by decide : 2 ∣ 18),
      unitarySigma_diff_18]
    norm_num
  · rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
    decide

end Table1AndOEIS

section Table2ExactEvaluations

private lemma finset_Ioo_zero_eq :
    (Finset.Ioo 0 1 = ∅) ∧ (Finset.Ioo 0 2 = {1}) ∧ (Finset.Ioo 0 3 = {1, 2}) ∧
    (Finset.Ioo 0 4 = {1, 2, 3}) ∧ (Finset.Ioo 0 5 = {1, 2, 3, 4}) ∧
    (Finset.Ioo 0 6 = {1, 2, 3, 4, 5}) ∧ (Finset.Ioo 0 7 = {1, 2, 3, 4, 5, 6}) ∧
    (Finset.Ioo 0 8 = {1, 2, 3, 4, 5, 6, 7}) ∧ (Finset.Ioo 0 9 = {1, 2, 3, 4, 5, 6, 7, 8}) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

private lemma newtonPowerSum_one (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 1 = e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.1]
  simp

private lemma newtonPowerSum_two (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 2 = -2 * e 2 + e 1 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.1]
  simp

private lemma newtonPowerSum_three (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 3 =
      3 * e 3 + e 1 * newtonPowerSum d e 2 - e 2 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.1]
  simp
  ring

private lemma newtonPowerSum_four (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 4 =
      -4 * e 4 + e 1 * newtonPowerSum d e 3 - e 2 * newtonPowerSum d e 2 +
        e 3 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.2.1]
  simp
  ring

private lemma newtonPowerSum_five (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 5 =
      5 * e 5 + e 1 * newtonPowerSum d e 4 - e 2 * newtonPowerSum d e 3 +
        e 3 * newtonPowerSum d e 2 - e 4 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.2.2.1]
  simp
  ring

private lemma newtonPowerSum_six (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 6 =
      -6 * e 6 + e 1 * newtonPowerSum d e 5 - e 2 * newtonPowerSum d e 4 +
        e 3 * newtonPowerSum d e 3 - e 4 * newtonPowerSum d e 2 +
        e 5 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.2.2.2.1]
  simp
  ring

private lemma newtonPowerSum_seven (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 7 =
      7 * e 7 + e 1 * newtonPowerSum d e 6 - e 2 * newtonPowerSum d e 5 +
        e 3 * newtonPowerSum d e 4 - e 4 * newtonPowerSum d e 3 +
        e 5 * newtonPowerSum d e 2 - e 6 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.2.2.2.2.1]
  simp
  ring

private lemma newtonPowerSum_eight (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 8 =
      -8 * e 8 + e 1 * newtonPowerSum d e 7 - e 2 * newtonPowerSum d e 6 +
        e 3 * newtonPowerSum d e 5 - e 4 * newtonPowerSum d e 4 +
        e 5 * newtonPowerSum d e 3 - e 6 * newtonPowerSum d e 2 +
        e 7 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.2.2.2.2.2.1]
  simp
  ring

private lemma newtonPowerSum_nine (d : ℕ) (e : ℕ → ℚ) :
    newtonPowerSum d e 9 =
      9 * e 9 + e 1 * newtonPowerSum d e 8 - e 2 * newtonPowerSum d e 7 +
        e 3 * newtonPowerSum d e 6 - e 4 * newtonPowerSum d e 5 +
        e 5 * newtonPowerSum d e 4 - e 6 * newtonPowerSum d e 3 +
        e 7 * newtonPowerSum d e 2 - e 8 * newtonPowerSum d e 1 := by
  rw [newtonPowerSum_succ, finset_Ioo_zero_eq.2.2.2.2.2.2.2.2]
  simp
  ring

private lemma cayleyEven_val {h j c : ℕ} (hj : j ≤ (h - 1) / 2)
    (hc : Nat.choose h (2 * j + 1) = c) :
    cayleyEvenEsymm h j = (-1 : ℚ) ^ j * (c : ℚ) / (h : ℚ) := by
  rw [cayleyEvenEsymm_def, ite_eq_left hj, hc]

private lemma cayleyEven_zero {h j : ℕ} (hj : ¬ j ≤ (h - 1) / 2) :
    cayleyEvenEsymm h j = 0 := by
  rw [cayleyEvenEsymm_def, ite_eq_right hj]

private lemma cayleyOdd_val {h j c : ℕ} (hj : j ≤ h / 2) (hc : Nat.choose h (2 * j) = c) :
    cayleyOddEsymm h j = (-1 : ℚ) ^ j * (c : ℚ) := by
  rw [cayleyOddEsymm_def, ite_eq_left hj, hc]

private lemma cayleyOdd_zero {h j : ℕ} (hj : ¬ j ≤ h / 2) :
    cayleyOddEsymm h j = 0 := by
  rw [cayleyOddEsymm_def, ite_eq_right hj]

private lemma cotPowerSumRat_one : cotPowerSumRat 1 = 0 := by
  rw [cotPowerSumRat_def, newtonPowerSum_one, newtonPowerSum_one,
    cayleyEven_zero (by decide), cayleyOdd_zero (by decide)]
  norm_num

private lemma cotPowerSumRat_two : cotPowerSumRat 2 = -2 := by
  set fe := cayleyEvenEsymm 2
  set fo := cayleyOddEsymm 2
  have he1 : fe 1 = 0 := cayleyEven_zero (by decide)
  have he2 : fe 2 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -1 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 2 2 = 1)]; norm_num
  have ho2 : fo 2 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 0 fe 1 = 0 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 0 fe 2 = 0 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have po1 : newtonPowerSum 1 fo 1 = -1 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 1 fo 2 = 1 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 0 fe 2 - 2 * newtonPowerSum 1 fo 2 = -2
  rw [pe2, po2]; norm_num

private lemma cotPowerSumRat_three : cotPowerSumRat 3 = 1456 / 27 := by
  set fe := cayleyEvenEsymm 3
  set fo := cayleyOddEsymm 3
  have he1 : fe 1 = -1 / 3 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 3 3 = 1)]; norm_num
  have he2 : fe 2 = 0 := cayleyEven_zero (by decide)
  have he3 : fe 3 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -3 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 3 2 = 3)]; norm_num
  have ho2 : fo 2 = 0 := cayleyOdd_zero (by decide)
  have ho3 : fo 3 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 1 fe 1 = -1 / 3 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 1 fe 2 = 1 / 9 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 1 fe 3 = -1 / 27 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have po1 : newtonPowerSum 1 fo 1 = -3 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 1 fo 2 = 9 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 1 fo 3 = -27 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 1 fe 3 - 2 * newtonPowerSum 1 fo 3 = 1456 / 27
  rw [pe3, po3]; norm_num

private lemma cotPowerSumRat_four : cotPowerSumRat 4 = -2306 := by
  set fe := cayleyEvenEsymm 4
  set fo := cayleyOddEsymm 4
  have he1 : fe 1 = -1 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 4 3 = 4)]; norm_num
  have he2 : fe 2 = 0 := cayleyEven_zero (by decide)
  have he3 : fe 3 = 0 := cayleyEven_zero (by decide)
  have he4 : fe 4 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -6 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 4 2 = 6)]; norm_num
  have ho2 : fo 2 = 1 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 4 4 = 1)]; norm_num
  have ho3 : fo 3 = 0 := cayleyOdd_zero (by decide)
  have ho4 : fo 4 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 1 fe 1 = -1 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 1 fe 2 = 1 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 1 fe 3 = -1 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have pe4 : newtonPowerSum 1 fe 4 = 1 := by
    rw [newtonPowerSum_four, he1, he2, he3, he4, pe1, pe2, pe3]; norm_num
  have po1 : newtonPowerSum 2 fo 1 = -6 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 2 fo 2 = 34 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 2 fo 3 = -198 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  have po4 : newtonPowerSum 2 fo 4 = 1154 := by
    rw [newtonPowerSum_four, ho1, ho2, ho3, ho4, po1, po2, po3]; norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 1 fe 4 - 2 * newtonPowerSum 2 fo 4 = -2306
  rw [pe4, po4]; norm_num

private lemma cotPowerSumRat_five : cotPowerSumRat 5 = 762256 / 5 := by
  set fe := cayleyEvenEsymm 5
  set fo := cayleyOddEsymm 5
  have he1 : fe 1 = -2 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 5 3 = 10)]; norm_num
  have he2 : fe 2 = 1 / 5 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 5 5 = 1)]; norm_num
  have he3 : fe 3 = 0 := cayleyEven_zero (by decide)
  have he4 : fe 4 = 0 := cayleyEven_zero (by decide)
  have he5 : fe 5 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -10 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 5 2 = 10)]; norm_num
  have ho2 : fo 2 = 5 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 5 4 = 5)]; norm_num
  have ho3 : fo 3 = 0 := cayleyOdd_zero (by decide)
  have ho4 : fo 4 = 0 := cayleyOdd_zero (by decide)
  have ho5 : fo 5 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 2 fe 1 = -2 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 2 fe 2 = 18 / 5 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 2 fe 3 = -34 / 5 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have pe4 : newtonPowerSum 2 fe 4 = 322 / 25 := by
    rw [newtonPowerSum_four, he1, he2, he3, he4, pe1, pe2, pe3]; norm_num
  have pe5 : newtonPowerSum 2 fe 5 = -122 / 5 := by
    rw [newtonPowerSum_five, he1, he2, he3, he4, he5, pe1, pe2, pe3, pe4]; norm_num
  have po1 : newtonPowerSum 2 fo 1 = -10 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 2 fo 2 = 90 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 2 fo 3 = -850 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  have po4 : newtonPowerSum 2 fo 4 = 8050 := by
    rw [newtonPowerSum_four, ho1, ho2, ho3, ho4, po1, po2, po3]; norm_num
  have po5 : newtonPowerSum 2 fo 5 = -76250 := by
    rw [newtonPowerSum_five, ho1, ho2, ho3, ho4, ho5, po1, po2, po3, po4]; norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 2 fe 5 - 2 * newtonPowerSum 2 fo 5 = 762256 / 5
  rw [pe5, po5]; norm_num

private lemma cotPowerSumRat_six : cotPowerSumRat 6 = -10643507890 / 729 := by
  set fe := cayleyEvenEsymm 6
  set fo := cayleyOddEsymm 6
  have he1 : fe 1 = -10 / 3 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 6 3 = 20)]; norm_num
  have he2 : fe 2 = 1 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 6 5 = 6)]; norm_num
  have he3 : fe 3 = 0 := cayleyEven_zero (by decide)
  have he4 : fe 4 = 0 := cayleyEven_zero (by decide)
  have he5 : fe 5 = 0 := cayleyEven_zero (by decide)
  have he6 : fe 6 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -15 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 6 2 = 15)]; norm_num
  have ho2 : fo 2 = 15 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 6 4 = 15)]; norm_num
  have ho3 : fo 3 = -1 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 6 6 = 1)]; norm_num
  have ho4 : fo 4 = 0 := cayleyOdd_zero (by decide)
  have ho5 : fo 5 = 0 := cayleyOdd_zero (by decide)
  have ho6 : fo 6 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 2 fe 1 = -10 / 3 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 2 fe 2 = 82 / 9 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 2 fe 3 = -730 / 27 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have pe4 : newtonPowerSum 2 fe 4 = 6562 / 81 := by
    rw [newtonPowerSum_four, he1, he2, he3, he4, pe1, pe2, pe3]; norm_num
  have pe5 : newtonPowerSum 2 fe 5 = -59050 / 243 := by
    rw [newtonPowerSum_five, he1, he2, he3, he4, he5, pe1, pe2, pe3, pe4]; norm_num
  have pe6 : newtonPowerSum 2 fe 6 = 531442 / 729 := by
    rw [newtonPowerSum_six, he1, he2, he3, he4, he5, he6, pe1, pe2, pe3, pe4, pe5]; norm_num
  have po1 : newtonPowerSum 3 fo 1 = -15 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 3 fo 2 = 195 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 3 fo 3 = -2703 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  have po4 : newtonPowerSum 3 fo 4 = 37635 := by
    rw [newtonPowerSum_four, ho1, ho2, ho3, ho4, po1, po2, po3]; norm_num
  have po5 : newtonPowerSum 3 fo 5 = -524175 := by
    rw [newtonPowerSum_five, ho1, ho2, ho3, ho4, ho5, po1, po2, po3, po4]; norm_num
  have po6 : newtonPowerSum 3 fo 6 = 7300803 := by
    rw [newtonPowerSum_six, ho1, ho2, ho3, ho4, ho5, ho6, po1, po2, po3, po4, po5]; norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 2 fe 6 - 2 * newtonPowerSum 3 fo 6 = -10643507890 / 729
  rw [pe6, po6]; norm_num

private lemma cotPowerSumRat_seven : cotPowerSumRat 7 = 13444304416 / 7 := by
  set fe := cayleyEvenEsymm 7
  set fo := cayleyOddEsymm 7
  have he1 : fe 1 = -5 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 7 3 = 35)]; norm_num
  have he2 : fe 2 = 3 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 7 5 = 21)]; norm_num
  have he3 : fe 3 = -1 / 7 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 7 7 = 1)]; norm_num
  have he4 : fe 4 = 0 := cayleyEven_zero (by decide)
  have he5 : fe 5 = 0 := cayleyEven_zero (by decide)
  have he6 : fe 6 = 0 := cayleyEven_zero (by decide)
  have he7 : fe 7 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -21 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 7 2 = 21)]; norm_num
  have ho2 : fo 2 = 35 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 7 4 = 35)]; norm_num
  have ho3 : fo 3 = -7 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 7 6 = 7)]; norm_num
  have ho4 : fo 4 = 0 := cayleyOdd_zero (by decide)
  have ho5 : fo 5 = 0 := cayleyOdd_zero (by decide)
  have ho6 : fo 6 = 0 := cayleyOdd_zero (by decide)
  have ho7 : fo 7 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 3 fe 1 = -5 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 3 fe 2 = 19 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 3 fe 3 = -563 / 7 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have pe4 : newtonPowerSum 3 fe 4 = 2421 / 7 := by
    rw [newtonPowerSum_four, he1, he2, he3, he4, pe1, pe2, pe3]; norm_num
  have pe5 : newtonPowerSum 3 fe 5 = -10435 / 7 := by
    rw [newtonPowerSum_five, he1, he2, he3, he4, he5, pe1, pe2, pe3, pe4]; norm_num
  have pe6 : newtonPowerSum 3 fe 6 = 314947 / 49 := by
    rw [newtonPowerSum_six, he1, he2, he3, he4, he5, he6, pe1, pe2, pe3, pe4, pe5]; norm_num
  have pe7 : newtonPowerSum 3 fe 7 = -194003 / 7 := by
    rw [newtonPowerSum_seven, he1, he2, he3, he4, he5, he6, he7, pe1, pe2, pe3, pe4, pe5, pe6]
    norm_num
  have po1 : newtonPowerSum 3 fo 1 = -21 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 3 fo 2 = 371 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 3 fo 3 = -7077 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  have po4 : newtonPowerSum 3 fo 4 = 135779 := by
    rw [newtonPowerSum_four, ho1, ho2, ho3, ho4, po1, po2, po3]; norm_num
  have po5 : newtonPowerSum 3 fo 5 = -2606261 := by
    rw [newtonPowerSum_five, ho1, ho2, ho3, ho4, ho5, po1, po2, po3, po4]; norm_num
  have po6 : newtonPowerSum 3 fo 6 = 50028755 := by
    rw [newtonPowerSum_six, ho1, ho2, ho3, ho4, ho5, ho6, po1, po2, po3, po4, po5]; norm_num
  have po7 : newtonPowerSum 3 fo 7 = -960335173 := by
    rw [newtonPowerSum_seven, ho1, ho2, ho3, ho4, ho5, ho6, ho7, po1, po2, po3, po4, po5, po6]
    norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 3 fe 7 - 2 * newtonPowerSum 3 fo 7 = 13444304416 / 7
  rw [pe7, po7]; norm_num

private lemma cotPowerSumRat_eight : cotPowerSumRat 8 = -332995177474 := by
  set fe := cayleyEvenEsymm 8
  set fo := cayleyOddEsymm 8
  have he1 : fe 1 = -7 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 8 3 = 56)]; norm_num
  have he2 : fe 2 = 7 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 8 5 = 56)]; norm_num
  have he3 : fe 3 = -1 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 8 7 = 8)]; norm_num
  have he4 : fe 4 = 0 := cayleyEven_zero (by decide)
  have he5 : fe 5 = 0 := cayleyEven_zero (by decide)
  have he6 : fe 6 = 0 := cayleyEven_zero (by decide)
  have he7 : fe 7 = 0 := cayleyEven_zero (by decide)
  have he8 : fe 8 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -28 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 8 2 = 28)]; norm_num
  have ho2 : fo 2 = 70 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 8 4 = 70)]; norm_num
  have ho3 : fo 3 = -28 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 8 6 = 28)]; norm_num
  have ho4 : fo 4 = 1 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 8 8 = 1)]; norm_num
  have ho5 : fo 5 = 0 := cayleyOdd_zero (by decide)
  have ho6 : fo 6 = 0 := cayleyOdd_zero (by decide)
  have ho7 : fo 7 = 0 := cayleyOdd_zero (by decide)
  have ho8 : fo 8 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 3 fe 1 = -7 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 3 fe 2 = 35 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 3 fe 3 = -199 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have pe4 : newtonPowerSum 3 fe 4 = 1155 := by
    rw [newtonPowerSum_four, he1, he2, he3, he4, pe1, pe2, pe3]; norm_num
  have pe5 : newtonPowerSum 3 fe 5 = -6727 := by
    rw [newtonPowerSum_five, he1, he2, he3, he4, he5, pe1, pe2, pe3, pe4]; norm_num
  have pe6 : newtonPowerSum 3 fe 6 = 39203 := by
    rw [newtonPowerSum_six, he1, he2, he3, he4, he5, he6, pe1, pe2, pe3, pe4, pe5]; norm_num
  have pe7 : newtonPowerSum 3 fe 7 = -228487 := by
    rw [newtonPowerSum_seven, he1, he2, he3, he4, he5, he6, he7, pe1, pe2, pe3, pe4, pe5, pe6]
    norm_num
  have pe8 : newtonPowerSum 3 fe 8 = 1331715 := by
    rw [newtonPowerSum_eight, he1, he2, he3, he4, he5, he6, he7, he8, pe1, pe2, pe3, pe4, pe5,
      pe6, pe7]
    norm_num
  have po1 : newtonPowerSum 4 fo 1 = -28 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 4 fo 2 = 644 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 4 fo 3 = -16156 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  have po4 : newtonPowerSum 4 fo 4 = 408068 := by
    rw [newtonPowerSum_four, ho1, ho2, ho3, ho4, po1, po2, po3]; norm_num
  have po5 : newtonPowerSum 4 fo 5 = -10312988 := by
    rw [newtonPowerSum_five, ho1, ho2, ho3, ho4, ho5, po1, po2, po3, po4]; norm_num
  have po6 : newtonPowerSum 4 fo 6 = 260650628 := by
    rw [newtonPowerSum_six, ho1, ho2, ho3, ho4, ho5, ho6, po1, po2, po3, po4, po5]; norm_num
  have po7 : newtonPowerSum 4 fo 7 = -6587718172 := by
    rw [newtonPowerSum_seven, ho1, ho2, ho3, ho4, ho5, ho6, ho7, po1, po2, po3, po4, po5, po6]
    norm_num
  have po8 : newtonPowerSum 4 fo 8 = 166498920452 := by
    rw [newtonPowerSum_eight, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, po1, po2, po3, po4, po5,
      po6, po7]
    norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 3 fe 8 - 2 * newtonPowerSum 4 fo 8 = -332995177474
  rw [pe8, po8]; norm_num

private lemma cotPowerSumRat_nine :
    cotPowerSumRat 9 = 1450048309482021280 / 19683 := by
  set fe := cayleyEvenEsymm 9
  set fo := cayleyOddEsymm 9
  have he1 : fe 1 = -28 / 3 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 9 3 = 84)]; norm_num
  have he2 : fe 2 = 14 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 9 5 = 126)]; norm_num
  have he3 : fe 3 = -4 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 9 7 = 36)]; norm_num
  have he4 : fe 4 = 1 / 9 := by
    dsimp only [fe]
    rw [cayleyEven_val (by decide) (by decide : Nat.choose 9 9 = 1)]; norm_num
  have he5 : fe 5 = 0 := cayleyEven_zero (by decide)
  have he6 : fe 6 = 0 := cayleyEven_zero (by decide)
  have he7 : fe 7 = 0 := cayleyEven_zero (by decide)
  have he8 : fe 8 = 0 := cayleyEven_zero (by decide)
  have he9 : fe 9 = 0 := cayleyEven_zero (by decide)
  have ho1 : fo 1 = -36 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 9 2 = 36)]; norm_num
  have ho2 : fo 2 = 126 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 9 4 = 126)]; norm_num
  have ho3 : fo 3 = -84 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 9 6 = 84)]; norm_num
  have ho4 : fo 4 = 9 := by
    dsimp only [fo]
    rw [cayleyOdd_val (by decide) (by decide : Nat.choose 9 8 = 9)]; norm_num
  have ho5 : fo 5 = 0 := cayleyOdd_zero (by decide)
  have ho6 : fo 6 = 0 := cayleyOdd_zero (by decide)
  have ho7 : fo 7 = 0 := cayleyOdd_zero (by decide)
  have ho8 : fo 8 = 0 := cayleyOdd_zero (by decide)
  have ho9 : fo 9 = 0 := cayleyOdd_zero (by decide)
  have pe1 : newtonPowerSum 4 fe 1 = -28 / 3 := by rw [newtonPowerSum_one, he1]
  have pe2 : newtonPowerSum 4 fe 2 = 532 / 9 := by
    rw [newtonPowerSum_two, he1, he2, pe1]; norm_num
  have pe3 : newtonPowerSum 4 fe 3 = -11692 / 27 := by
    rw [newtonPowerSum_three, he1, he2, he3, pe1, pe2]; norm_num
  have pe4 : newtonPowerSum 4 fe 4 = 263332 / 81 := by
    rw [newtonPowerSum_four, he1, he2, he3, he4, pe1, pe2, pe3]; norm_num
  have pe5 : newtonPowerSum 4 fe 5 = -5957308 / 243 := by
    rw [newtonPowerSum_five, he1, he2, he3, he4, he5, pe1, pe2, pe3, pe4]; norm_num
  have pe6 : newtonPowerSum 4 fe 6 = 134882740 / 729 := by
    rw [newtonPowerSum_six, he1, he2, he3, he4, he5, he6, pe1, pe2, pe3, pe4, pe5]; norm_num
  have pe7 : newtonPowerSum 4 fe 7 = -3054430540 / 2187 := by
    rw [newtonPowerSum_seven, he1, he2, he3, he4, he5, he6, he7, pe1, pe2, pe3, pe4, pe5, pe6]
    norm_num
  have pe8 : newtonPowerSum 4 fe 8 = 69169849156 / 6561 := by
    rw [newtonPowerSum_eight, he1, he2, he3, he4, he5, he6, he7, he8, pe1, pe2, pe3, pe4, pe5,
      pe6, pe7]
    norm_num
  have pe9 : newtonPowerSum 4 fe 9 = -1566411248476 / 19683 := by
    rw [newtonPowerSum_nine, he1, he2, he3, he4, he5, he6, he7, he8, he9, pe1, pe2, pe3, pe4, pe5,
      pe6, pe7, pe8]
    norm_num
  have po1 : newtonPowerSum 4 fo 1 = -36 := by rw [newtonPowerSum_one, ho1]
  have po2 : newtonPowerSum 4 fo 2 = 1044 := by
    rw [newtonPowerSum_two, ho1, ho2, po1]; norm_num
  have po3 : newtonPowerSum 4 fo 3 = -33300 := by
    rw [newtonPowerSum_three, ho1, ho2, ho3, po1, po2]; norm_num
  have po4 : newtonPowerSum 4 fo 4 = 1070244 := by
    rw [newtonPowerSum_four, ho1, ho2, ho3, ho4, po1, po2, po3]; norm_num
  have po5 : newtonPowerSum 4 fo 5 = -34420356 := by
    rw [newtonPowerSum_five, ho1, ho2, ho3, ho4, ho5, po1, po2, po3, po4]; norm_num
  have po6 : newtonPowerSum 4 fo 6 = 1107069876 := by
    rw [newtonPowerSum_six, ho1, ho2, ho3, ho4, ho5, ho6, po1, po2, po3, po4, po5]; norm_num
  have po7 : newtonPowerSum 4 fo 7 = -35607151476 := by
    rw [newtonPowerSum_seven, ho1, ho2, ho3, ho4, ho5, ho6, ho7, po1, po2, po3, po4, po5, po6]
    norm_num
  have po8 : newtonPowerSum 4 fo 8 = 1145248326468 := by
    rw [newtonPowerSum_eight, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, po1, po2, po3, po4, po5,
      po6, po7]
    norm_num
  have po9 : newtonPowerSum 4 fo 9 = -36835122753252 := by
    rw [newtonPowerSum_nine, ho1, ho2, ho3, ho4, ho5, ho6, ho7, ho8, ho9, po1, po2, po3, po4, po5,
      po6, po7, po8]
    norm_num
  rw [cotPowerSumRat_def]
  change 2 * newtonPowerSum 4 fe 9 - 2 * newtonPowerSum 4 fo 9 =
    1450048309482021280 / 19683
  rw [pe9, po9]; norm_num

/-- Helper: count inversions `(i, j)` with `i < m` and `(a * j) % n < (a * i) % n`. -/
private def mulModInvRow (n a j : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => mulModInvRow n a j i + if (a * j) % n < (a * i) % n then 1 else 0

private lemma mulModInvRow_eq_card (n a j m : ℕ) :
    mulModInvRow n a j m =
      ((Finset.range m).filter fun i ↦ (a * j) % n < (a * i) % n).card := by
  induction m with
  | zero => simp [mulModInvRow]
  | succ m ih =>
    rw [mulModInvRow, ih, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp [Finset.mem_filter])]
    · rfl

/-- Helper: count inversions `(i, j)` with `i < j < m` and `(a * j) % n < (a * i) % n`. -/
private def mulModInvRec (n a : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => mulModInvRec n a j + mulModInvRow n a j j

private lemma mulModInvRec_eq_card (n a m : ℕ) :
    mulModInvRec n a m =
      ((Finset.range m ×ˢ Finset.range m).filter
        fun p ↦ p.1 < p.2 ∧ (a * p.2) % n < (a * p.1) % n).card := by
  induction m with
  | zero => simp [mulModInvRec]
  | succ m ih =>
    rw [mulModInvRec, ih, mulModInvRow_eq_card]
    let f : ℕ → ℕ × ℕ := fun i ↦ (i, m)
    have hf_inj : Function.Injective f := fun _ _ h ↦ (Prod.ext_iff.mp h).1
    let A := (Finset.range m ×ˢ Finset.range m).filter
      fun p ↦ p.1 < p.2 ∧ (a * p.2) % n < (a * p.1) % n
    let B := ((Finset.range m).filter fun i ↦ (a * m) % n < (a * i) % n).map ⟨f, hf_inj⟩
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro p hpA hpB
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hpA
      rw [Finset.mem_map] at hpB
      rcases hpB with ⟨i, _, rfl⟩
      exact (Finset.mem_range.mp hpA.1.2).ne rfl
    have hunion :
        ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
          fun p ↦ p.1 < p.2 ∧ (a * p.2) % n < (a * p.1) % n) = A ∪ B := by
      ext ⟨i, j⟩
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_map, Function.Embedding.coeFn_mk, A, B, f]
      constructor
      · rintro ⟨⟨_, hj⟩, hij, hmod⟩
        by_cases hj_lt : j < m
        · left; exact ⟨⟨hij.trans hj_lt, hj_lt⟩, hij, hmod⟩
        · have hjm : j = m := by omega
          subst hjm
          right; exact ⟨i, ⟨hij, hmod⟩, rfl⟩
      · rintro (⟨⟨hi, hj⟩, hij, hmod⟩ | ⟨t, ⟨ht, hmod⟩, heq⟩)
        · exact ⟨⟨Nat.lt_succ_of_lt hi, Nat.lt_succ_of_lt hj⟩, hij, hmod⟩
        · rcases Prod.ext_iff.mp heq with ⟨rfl, rfl⟩
          exact ⟨⟨Nat.lt_succ_of_lt ht, Nat.lt_succ_self _⟩, ht, hmod⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]

/-- Computable inversion count for multiplication by `a : ℕ` modulo `n`. -/
private def mulModInvCount (n a : ℕ) : ℕ :=
  mulModInvRec n a n

/-- Permutation sign of the linear map `e^0 . v` on `ZMod (2 * k)` via `mulModInvCount`. -/
private lemma sign_toPerm_affineElem_zero_eq_invCount {k : ℕ} [NeZero k] (v : (ZMod (2 * k))ˣ) :
    Equiv.Perm.sign
        (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) (affineElem 0 v)) =
      (-1 : ℤˣ) ^ mulModInvCount (2 * k) (v : ZMod (2 * k)).val := by
  let e : ZMod (2 * k) ≃ Fin (2 * k) := (ZMod.finEquiv (2 * k)).toEquiv.symm
  let π : Equiv.Perm (ZMod (2 * k)) :=
    MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k)) (affineElem 0 v)
  let σ : Equiv.Perm (Fin (2 * k)) := e.permCongr π
  change Equiv.Perm.sign π = _
  have hsign_eq : Equiv.Perm.sign π = Equiv.Perm.sign σ := (Equiv.Perm.sign_permCongr e π).symm
  rw [hsign_eq, TauCeti.sign_eq_neg_one_pow_card_inversion σ, Finset.inversions_univ]
  congr 1
  have hσ_val : ∀ x : Fin (2 * k), (σ x).val = ((v : ZMod (2 * k)).val * x.val) % (2 * k) := by
    intro x
    have hx : σ x = e (π (e.symm x)) := Equiv.permCongr_apply e π x
    have hπ : π (e.symm x) = (v : ZMod (2 * k)) * e.symm x := by
      change affineElem (0 : ZMod (2 * k)) v • e.symm x = (v : ZMod (2 * k)) * e.symm x
      rw [affineElem_smul, add_zero]
    rw [hx, hπ]
    change (((ZMod.finEquiv (2 * k)).symm ((v : ZMod (2 * k)) * (ZMod.finEquiv (2 * k)) x) :
      Fin (2 * k)) : ℕ) = _
    rw [ZMod.finEquiv_symm_apply_val, ZMod.val_mul, ZMod.finEquiv_apply,
      ZMod.val_natCast_of_lt x.isLt]
  rw [mulModInvCount, mulModInvRec_eq_card]
  refine Finset.card_bij (fun (p : Fin (2 * k) × Fin (2 * k)) _ ↦ (p.1.val, p.2.val)) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    refine ⟨⟨p.1.isLt, p.2.isLt⟩, hp.2.1, ?_⟩
    simpa only [Fin.lt_def, hσ_val] using hp.2.2
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
  · intro q hq
    rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
    refine ⟨(⟨q.1, hq.1.1⟩, ⟨q.2, hq.1.2⟩), ?_, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, hq.2.1, ?_⟩
    simpa only [Fin.lt_def, hσ_val] using hq.2.2

/-- Decidable lookup table for `cotPowerSumRat h` on `h ≤ 9` (returns `0` outside `{1, ..., 9}`).
-/
private def cotPowerSumRatSmall (h : ℕ) : ℚ :=
  match h with
  | 1 => 0
  | 2 => -2
  | 3 => 1456 / 27
  | 4 => -2306
  | 5 => 762256 / 5
  | 6 => -10643507890 / 729
  | 7 => 13444304416 / 7
  | 8 => -332995177474
  | 9 => 1450048309482021280 / 19683
  | _ => 0

private lemma cotPowerSumRat_eq_small {h : ℕ} (hh1 : 1 ≤ h) (hh9 : h ≤ 9) :
    cotPowerSumRat h = cotPowerSumRatSmall h := by
  interval_cases h
  · exact cotPowerSumRat_one
  · exact cotPowerSumRat_two
  · exact cotPowerSumRat_three
  · exact cotPowerSumRat_four
  · exact cotPowerSumRat_five
  · exact cotPowerSumRat_six
  · exact cotPowerSumRat_seven
  · exact cotPowerSumRat_eight
  · exact cotPowerSumRat_nine

/-- Purely computable rational evaluator for `wangSunSumDelta k ζ` valid for `1 ≤ k ≤ 9`, written
using integer parity on `mulModInvCount`. -/
private def wangSunSumDeltaRatSmall (k : ℕ) : ℚ :=
  ∑ a ∈ (Finset.range (2 * k)).filter (fun a ↦ Nat.Coprime a (2 * k)),
    let s := Nat.gcd ((a + (2 * k - 1)) % (2 * k)) (2 * k)
    let m := (2 * k) / s
    (if mulModInvCount (2 * k) a % 2 = 0 then (1 : ℚ) else -1) *
      if m % 2 = 0 then -(m : ℚ) else (m : ℚ) * cotPowerSumRatSmall (s / 2)

/-- Bridge from `wangSunSumDelta_eq_rat` to `wangSunSumDeltaRatSmall k` for `1 ≤ k ≤ 9`. -/
private lemma wangSunSumDelta_eq_ratSmall {K : Type*} [Field K] [CharZero K] {k : ℕ} [NeZero k]
    (hk9 : k ≤ 9) {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * k)) :
    wangSunSumDelta k ζ = (wangSunSumDeltaRatSmall k : K) := by
  rw [wangSunSumDelta_eq_rat hζ]
  congr 1
  unfold wangSunSumDeltaRatSmall
  refine Finset.sum_bij (fun (v : (ZMod (2 * k))ˣ) _ ↦ (v : ZMod (2 * k)).val) ?_ ?_ ?_ ?_
  · intro v _
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    exact (ZMod.isUnit_iff_coprime (v : ZMod (2 * k)).val (2 * k)).mp
      (by rw [ZMod.natCast_zmod_val]; exact v.isUnit)
  · intro v₁ _ v₂ _ hval
    apply Units.ext
    rw [← ZMod.natCast_zmod_val (v₁ : ZMod (2 * k)),
      ← ZMod.natCast_zmod_val (v₂ : ZMod (2 * k)), hval]
  · intro a ha
    rw [Finset.mem_filter, Finset.mem_range] at ha
    have hu : IsUnit (a : ZMod (2 * k)) := (ZMod.isUnit_iff_coprime a (2 * k)).mpr ha.2
    refine ⟨hu.unit, Finset.mem_univ _, ?_⟩
    simp only [IsUnit.unit_spec]
    exact ZMod.val_natCast_of_lt ha.1
  · intro v _
    have hsign :
        ((Equiv.Perm.sign
            (MulAction.toPermHom (AffineGroup (ZMod (2 * k))) (ZMod (2 * k))
              (affineElem 0 v)) : ℤ) : ℚ) =
          if mulModInvCount (2 * k) (v : ZMod (2 * k)).val % 2 = 0 then (1 : ℚ) else -1 := by
      rw [sign_toPerm_affineElem_zero_eq_invCount v]
      push_cast
      rcases Nat.even_or_odd (mulModInvCount (2 * k) (v : ZMod (2 * k)).val) with hev | hodd
      · rw [hev.neg_one_pow, ite_eq_left (Nat.even_iff.mp hev)]
      · rw [hodd.neg_one_pow, ite_eq_right (by have := Nat.odd_iff.mp hodd; omega)]
    have hsub_val : ((v : ZMod (2 * k)) - 1).val =
        ((v : ZMod (2 * k)).val + (2 * k - 1)) % (2 * k) := by
      have hkpos : 0 < 2 * k := Nat.pos_of_ne_zero NeZero.out
      have hcast : (((v : ZMod (2 * k)).val + (2 * k - 1) : ℕ) : ZMod (2 * k)) =
          (v : ZMod (2 * k)) - 1 := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
        have h2k : ((2 * k - 1 : ℕ) : ZMod (2 * k)) = (-1 : ZMod (2 * k)) := by
          have h0 : ((2 * k - 1 : ℕ) : ZMod (2 * k)) + ((1 : ℕ) : ZMod (2 * k)) = 0 := by
            rw [← Nat.cast_add, Nat.sub_add_cancel hkpos, ZMod.natCast_self]
          rw [Nat.cast_one] at h0
          exact eq_neg_of_add_eq_zero_left h0
        rw [h2k, sub_eq_add_neg]
      rw [← hcast, ZMod.val_natCast]
    have hs_eq : sigmaParam k v =
        Nat.gcd (((v : ZMod (2 * k)).val + (2 * k - 1)) % (2 * k)) (2 * k) := by
      rw [sigmaParam_def, hsub_val]
    have hs_half_ge : 1 ≤ sigmaParam k v / 2 := by
      have h2 := two_dvd_sigmaParam k v
      have hpos := sigmaParam_pos k v
      omega
    have hs_half_le : sigmaParam k v / 2 ≤ 9 := by
      have hdvd : sigmaParam k v ≤ 2 * k :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero NeZero.out) (sigmaParam_dvd k v)
      omega
    rw [hsign, cotPowerSumRat_eq_small hs_half_ge hs_half_le, hs_eq]
    congr 1
    by_cases heven : Even (2 * k /
        Nat.gcd (((v : ZMod (2 * k)).val + (2 * k - 1)) % (2 * k)) (2 * k))
    · rw [ite_eq_left heven, ite_eq_left (Nat.even_iff.mp heven)]
    · rw [ite_eq_right heven, ite_eq_right (fun h ↦ heven (Nat.even_iff.mpr h))]

/-- Exact evaluation of `wangSunSumDelta 1 ζ` ($2k = 2$): equals `0`. -/
theorem wangSunSumDelta_one {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 1)) :
    wangSunSumDelta 1 ζ = 0 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 1 = 0 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 1)).filter (fun a ↦ Nat.Coprime a (2 * 1)) = {1} := by
      decide
    rw [hfilt, Finset.sum_singleton]
    have h1 : mulModInvCount 2 1 % 2 = 0 := by decide
    simp [h1, cotPowerSumRatSmall]
  rw [hq, Rat.cast_zero]

/-- Exact evaluation of `wangSunSumDelta 2 ζ` ($2k = 4$): equals `0`. -/
theorem wangSunSumDelta_two {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 2)) :
    wangSunSumDelta 2 ζ = 0 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 2 = 0 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 2)).filter (fun a ↦ Nat.Coprime a (2 * 2)) = {1, 3} := by
      decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3)]
    have h1 : mulModInvCount 4 1 % 2 = 0 := by decide
    have h3 : mulModInvCount 4 3 % 2 = 1 := by decide
    simp [h1, h3, cotPowerSumRatSmall]
  rw [hq, Rat.cast_zero]

/-- Table 2, row $2k = 6$ ($k = 3$):
`wangSunSumDelta 3 ζ = 1456 / 27`. -/
theorem wangSunSumDelta_three {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 3)) :
    wangSunSumDelta 3 ζ = (1456 : K) / 27 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 3 = 1456 / 27 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 3)).filter (fun a ↦ Nat.Coprime a (2 * 3)) = {1, 5} := by
      decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : ℕ) ≠ 5)]
    have h1 : mulModInvCount 6 1 % 2 = 0 := by decide
    have h5 : mulModInvCount 6 5 % 2 = 0 := by decide
    simp [h1, h5, cotPowerSumRatSmall]
  rw [hq]
  norm_num

/-- Table 2, row $2k = 8$ ($k = 4$):
`wangSunSumDelta 4 ζ = -2300`. -/
theorem wangSunSumDelta_four {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 4)) :
    wangSunSumDelta 4 ζ = -2300 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 4 = -2300 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 4)).filter (fun a ↦ Nat.Coprime a (2 * 4)) =
        {1, 3, 5, 7} := by decide
    rw [hfilt]
    have h1 : mulModInvCount 8 1 % 2 = 0 := by decide
    have h3 : mulModInvCount 8 3 % 2 = 1 := by decide
    have h5 : mulModInvCount 8 5 % 2 = 0 := by decide
    have h7 : mulModInvCount 8 7 % 2 = 1 := by decide
    simp [h1, h3, h5, h7, cotPowerSumRatSmall]
    norm_num
  rw [hq]
  norm_num

/-- Table 2, row $2k = 10$ ($k = 5$):
`wangSunSumDelta 5 ζ = 762256 / 5`. -/
theorem wangSunSumDelta_five {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 5)) :
    wangSunSumDelta 5 ζ = (762256 : K) / 5 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 5 = 762256 / 5 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 5)).filter (fun a ↦ Nat.Coprime a (2 * 5)) =
        {1, 3, 7, 9} := by decide
    rw [hfilt]
    have h1 : mulModInvCount 10 1 % 2 = 0 := by decide
    have h3 : mulModInvCount 10 3 % 2 = 0 := by decide
    have h7 : mulModInvCount 10 7 % 2 = 0 := by decide
    have h9 : mulModInvCount 10 9 % 2 = 0 := by decide
    simp [h1, h3, h7, h9, cotPowerSumRatSmall]
  rw [hq]
  norm_num

/-- Table 2, row $2k = 12$ ($k = 6$):
`wangSunSumDelta 6 ζ = -10643506432 / 729`. -/
theorem wangSunSumDelta_six {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 6)) :
    wangSunSumDelta 6 ζ = -(10643506432 : K) / 729 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 6 = -10643506432 / 729 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 6)).filter (fun a ↦ Nat.Coprime a (2 * 6)) =
        {1, 5, 7, 11} := by decide
    rw [hfilt]
    have h1 : mulModInvCount 12 1 % 2 = 0 := by decide
    have h5 : mulModInvCount 12 5 % 2 = 0 := by decide
    have h7 : mulModInvCount 12 7 % 2 = 1 := by decide
    have h11 : mulModInvCount 12 11 % 2 = 1 := by decide
    simp [h1, h5, h7, h11, cotPowerSumRatSmall]
    norm_num
  rw [hq]
  norm_num

/-- Table 2, row $2k = 14$ ($k = 7$):
`wangSunSumDelta 7 ζ = 13444304416 / 7`. -/
theorem wangSunSumDelta_seven {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 7)) :
    wangSunSumDelta 7 ζ = (13444304416 : K) / 7 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 7 = 13444304416 / 7 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 7)).filter (fun a ↦ Nat.Coprime a (2 * 7)) =
        {1, 3, 5, 9, 11, 13} := by decide
    rw [hfilt]
    have h1 : mulModInvCount 14 1 % 2 = 0 := by decide
    have h3 : mulModInvCount 14 3 % 2 = 0 := by decide
    have h5 : mulModInvCount 14 5 % 2 = 0 := by decide
    have h9 : mulModInvCount 14 9 % 2 = 0 := by decide
    have h11 : mulModInvCount 14 11 % 2 = 0 := by decide
    have h13 : mulModInvCount 14 13 % 2 = 0 := by decide
    simp [h1, h3, h5, h9, h11, h13, cotPowerSumRatSmall]
  rw [hq]
  norm_num

/-- Table 2, row $2k = 16$ ($k = 8$):
`wangSunSumDelta 8 ζ = -332995177452`. -/
theorem wangSunSumDelta_eight {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 8)) :
    wangSunSumDelta 8 ζ = -332995177452 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 8 = -332995177452 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 8)).filter (fun a ↦ Nat.Coprime a (2 * 8)) =
        {1, 3, 5, 7, 9, 11, 13, 15} := by decide
    rw [hfilt]
    have h1 : mulModInvCount 16 1 % 2 = 0 := by decide
    have h3 : mulModInvCount 16 3 % 2 = 1 := by decide
    have h5 : mulModInvCount 16 5 % 2 = 0 := by decide
    have h7 : mulModInvCount 16 7 % 2 = 1 := by decide
    have h9 : mulModInvCount 16 9 % 2 = 0 := by decide
    have h11 : mulModInvCount 16 11 % 2 = 1 := by decide
    have h13 : mulModInvCount 16 13 % 2 = 0 := by decide
    have h15 : mulModInvCount 16 15 % 2 = 1 := by decide
    simp [h1, h3, h5, h7, h9, h11, h13, h15, cotPowerSumRatSmall]
    norm_num
  rw [hq]
  norm_num

/-- Table 2, row $2k = 18$ ($k = 9$):
`wangSunSumDelta 9 ζ = 1450048309488389824 / 19683`. -/
theorem wangSunSumDelta_nine {K : Type*} [Field K] [CharZero K] {ζ : K}
    (hζ : IsPrimitiveRoot ζ (2 * 9)) :
    wangSunSumDelta 9 ζ = (1450048309488389824 : K) / 19683 := by
  rw [wangSunSumDelta_eq_ratSmall (by decide) hζ]
  have hq : wangSunSumDeltaRatSmall 9 = 1450048309488389824 / 19683 := by
    simp only [wangSunSumDeltaRatSmall]
    have hfilt : (Finset.range (2 * 9)).filter (fun a ↦ Nat.Coprime a (2 * 9)) =
        {1, 5, 7, 11, 13, 17} := by decide
    rw [hfilt]
    have h1 : mulModInvCount 18 1 % 2 = 0 := by decide
    have h5 : mulModInvCount 18 5 % 2 = 0 := by decide
    have h7 : mulModInvCount 18 7 % 2 = 0 := by decide
    have h11 : mulModInvCount 18 11 % 2 = 0 := by decide
    have h13 : mulModInvCount 18 13 % 2 = 0 := by decide
    have h17 : mulModInvCount 18 17 % 2 = 0 := by decide
    simp [h1, h5, h7, h11, h13, h17, cotPowerSumRatSmall]
    norm_num
  rw [hq]
  norm_num

end Table2ExactEvaluations

section Section4ErrataWitnesses

/-- Concrete witness for the Section 4 parity swap in `sun_sums.tex` (lines 275–281):
- For even $k = 2$, $e^1 . (-1) \in Q_2$ is tritone-free (`∀ j : ZMod 4, j - π • j ≠ 2`), and for
  even $k = 4$, $e^1 . (-1) \in Q_4$ is also tritone-free (`∀ j : ZMod 8, j - π • j ≠ 4`), whereas
  $e^2 . 1 \in Q_2$ does have a tritone pair (`0 - e^2 . 1 • 0 = 2`).
- In contrast, by `exists_sub_smul_eq_half_of_odd`, for every odd $k$ EVERY quasipolarity in $Q_k$
  has a tritone pair (so `wangSunSumQ k ζ = 0`), while for even $k$ the sum `wangSunSumQ k ζ` is
  strictly positive (it equals the sum of even unitary divisors of $k$, which is at least $2$). -/
theorem tritone_even_counterexample :
    (affineElem (1 : ZMod 4) (-1) ∈ quasipolarities 2 ∧
      ∀ j : ZMod 4, j - affineElem (1 : ZMod 4) (-1) • j ≠ (2 : ZMod 4)) ∧
    (affineElem (1 : ZMod 8) (-1) ∈ quasipolarities 4 ∧
      ∀ j : ZMod 8, j - affineElem (1 : ZMod 8) (-1) • j ≠ (4 : ZMod 8)) ∧
    (affineElem (2 : ZMod 4) 1 ∈ quasipolarities 2 ∧
      ∃ j : ZMod 4, j - affineElem (2 : ZMod 4) 1 • j = (2 : ZMod 4)) := by
  refine ⟨affineElem_one_neg_one_mem_quasipolarities_two_no_tritone, ?_, ?_⟩
  · rw [mem_quasipolarities_iff_coords]
    simp only [affineElem_smul, left_affineElem, right_affineElem, toAdd_ofAdd]
    exact ⟨⟨by decide, by decide, by decide⟩, by decide⟩
  · rw [mem_quasipolarities_iff_coords]
    simp only [affineElem_smul, left_affineElem, right_affineElem, toAdd_ofAdd]
    exact ⟨⟨by decide, by decide, by decide⟩, ⟨0, by decide⟩⟩

/-- For every even positive integer `k`, the sum of even unitary divisors of `k` is strictly
positive (hence `Q_k` contains at least one tritone-free quasipolarity, and for odd `k` there are
none). -/
theorem card_tritoneFree_quasipolarities_pos_iff (k : ℕ) [NeZero k] :
    0 < ((quasipolarities k).filter
        fun π ↦ ∀ j : ZMod (2 * k), j - π • j ≠ (k : ZMod (2 * k))).card ↔ Even k := by
  rw [card_tritoneFree_quasipolarities]
  constructor
  · intro hpos
    by_contra hnot
    have hodd : Odd k := Nat.not_even_iff_odd.mp hnot
    have hzero : (∑ d ∈ k.unitaryDivisors with Even d, d) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [Finset.mem_filter] at hd
      have hd_odd : Odd d := hodd.of_dvd_nat (Nat.mem_unitaryDivisors.mp hd.1).1
      exact False.elim ((Nat.not_odd_iff_even.mpr hd.2) hd_odd)
    omega
  · intro heven
    have hk_mem : k ∈ k.unitaryDivisors.filter Even := by
      rw [Finset.mem_filter, Nat.mem_unitaryDivisors]
      refine ⟨⟨dvd_refl k, ?_, NeZero.ne k⟩, heven⟩
      rw [Nat.div_self (Nat.pos_of_ne_zero NeZero.out)]
      exact Nat.coprime_one_right k
    have hk_pos : 0 < k := Nat.pos_of_ne_zero NeZero.out
    exact lt_of_lt_of_le hk_pos
      (Finset.single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hk_mem)

end Section4ErrataWitnesses

end Papers.arxiv_2207_14495
