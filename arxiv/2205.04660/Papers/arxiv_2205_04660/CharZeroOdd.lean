/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua E. Ducey, Colby J. Sherwood, "A
   representation-theoretic computation of the rank of $1$-intersection incidence matrices:
   $2$-subsets vs. $n$-subsets", arXiv:2205.04660, https://arxiv.org/abs/2205.04660, DOI:
   https://doi.org/10.1080/00927872.2025.2539431. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_04660.ImageFiltration

import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Rank of $W_{2,n}^1(m)$ in Characteristic Zero and Odd Prime Characteristic

This module formalizes the characteristic-zero and odd-characteristic cases of the Main Theorem
of Ducey and Sherwood (arXiv:2205.04660, Sections 4.1, 4.2, and 4.4), computing the rank of the
$1$-intersection incidence matrix $W_{2,n}^1(m)$ via the Specht filtration $P^0 \supseteq P^1
\supseteq P^2 \supseteq 0$ of $\mathrm{im}(\rho_{n,2})$ and its successive quotients
$L^j \le S^{(m-j, j)}$ ($j = 0, 1, 2$):

1. **Section 4.1** ($\mathrm{char}(F) = 0$, $2n < m$): $L^0 = S^{(m)}$, $L^1 = S^{(m-1,1)}$,
   $L^2 = S^{(m-2,2)}$, giving $\mathrm{rank}_F W_{2,n}^1(m) = m(m - 1)/2$.
2. **Section 4.2** ($\mathrm{char}(F) = 0$, $2n = m$): $L^0 = S^{(m)}$, $L^1 = 0$ (since
   $L^1 \le \langle \mathbf{1} \rangle \cap S^{(m-1,1)} = 0$), $L^2 = S^{(m-2,2)}$, giving
   $\mathrm{rank}_F W_{2,n}^1(m) = (m - 1)(m - 2)/2$.
3. **Section 4.4** ($\mathrm{char}(F) = p > 2$): $L^2 = S^{(m-2,2)}$ in all subcases, and the
   four divisibility subcases yield ranks $m(m - 1)/2$, $(m + 1)(m - 2)/2$, $m(m - 3)/2$, and
   $(m - 1)(m - 2)/2$.

All results are proved under standard Lean axioms.

## Source correspondence

Formalizes Sections 4.1, 4.2, and 4.4 of the Main Theorem from
`main.tex` (arXiv:2205.04660).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_04660

open TauCeti SymmetricGroup
open scoped SymmetricGroup

/-! ### Private arithmetic and characteristic helpers -/

section ArithmeticHelpers

private theorem two_mul_choose_two (m : ℕ) : 2 * Nat.choose m 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd

private theorem le_choose_two_of_four_le {m : ℕ} (hm : 4 ≤ m) : m ≤ Nat.choose m 2 := by
  have h1 : 2 * m ≤ m * (m - 1) := by
    calc 2 * m = m * 2 := Nat.mul_comm 2 m
    _ ≤ m * (m - 1) := Nat.mul_le_mul_left m (by omega)
  have h2 := two_mul_choose_two m
  omega

private theorem rank_formula_full {m : ℕ} (hm : 4 ≤ m) :
    1 + (m - 1) + (Nat.choose m 2 - m) = m * (m - 1) / 2 := by
  have hle := le_choose_two_of_four_le hm
  rw [← Nat.choose_two_right]
  omega

private theorem rank_formula_drop_zero {m : ℕ} (hm : 4 ≤ m) :
    0 + (m - 1) + (Nat.choose m 2 - m) = (m + 1) * (m - 2) / 2 := by
  have hle := le_choose_two_of_four_le hm
  have h2c := two_mul_choose_two m
  have halg : (m + 1) * (m - 2) = 2 * (Nat.choose m 2 - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hmul : (k + 2 + 1) * k + 2 = (k + 2) * (k + 1) := by ring
    have hsub : (k + 2) - 1 = k + 1 := by omega
    have hsub2 : (k + 2) - 2 = k := by omega
    rw [hsub] at h2c
    rw [hsub2]
    omega
  rw [halg, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

private theorem rank_formula_drop_zero_one {m : ℕ} (hm : 4 ≤ m) :
    0 + 0 + (Nat.choose m 2 - m) = m * (m - 3) / 2 := by
  have hle := le_choose_two_of_four_le hm
  have h2c := two_mul_choose_two m
  have halg : m * (m - 3) = 2 * (Nat.choose m 2 - m) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    have hmul : (k + 3) * k + 2 * (k + 3) = (k + 3) * (k + 2) := by ring
    have hsub : (k + 3) - 1 = k + 2 := by omega
    have hsub3 : (k + 3) - 3 = k := by omega
    rw [hsub] at h2c
    rw [hsub3]
    omega
  rw [halg, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

private theorem rank_formula_drop_one {m : ℕ} (hm : 4 ≤ m) :
    1 + 0 + (Nat.choose m 2 - m) = (m - 1) * (m - 2) / 2 := by
  have hle := le_choose_two_of_four_le hm
  have h2c := two_mul_choose_two m
  have halg : (m - 1) * (m - 2) = 2 * (Nat.choose m 2 - m + 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    have hmul : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by ring
    have hsub1 : (k + 2) - 1 = k + 1 := by omega
    have hsub2 : (k + 2) - 2 = k := by omega
    rw [hsub1] at h2c ⊢
    rw [hsub2]
    omega
  rw [halg, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  omega

private theorem two_ne_zero_of_two_lt_ringChar (F : Type*) [Field F] (hp : 2 < ringChar F) :
    (2 : F) ≠ 0 := by
  intro h2
  have hdvd : ringChar F ∣ 2 := by
    have h2' : ((2 : ℕ) : F) = 0 := by simpa using h2
    exact (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h2'
  have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

private theorem cast_nat_eq_zero_iff_ringChar_dvd (F : Type*) [Field F] (k : ℕ) :
    (k : F) = 0 ↔ ringChar F ∣ k :=
  CharP.cast_eq_zero_iff F (ringChar F) k

private theorem finrank_specht_zero (F : Type*) [Field F] {m : ℕ} (hm0 : 2 * 0 ≤ m) :
    Module.finrank F (twoRowSpechtSubrep F hm0).toSubmodule = 1 := by
  rw [finrank_twoRowSpechtSubrep]
  simp

private theorem finrank_specht_one (F : Type*) [Field F] {m : ℕ} (hm1 : 2 * 1 ≤ m) :
    Module.finrank F (twoRowSpechtSubrep F hm1).toSubmodule = m - 1 := by
  rw [finrank_twoRowSpechtSubrep]
  simp

private theorem finrank_specht_two (F : Type*) [Field F] {m : ℕ} (hm2 : 2 * 2 ≤ m) :
    Module.finrank F (twoRowSpechtSubrep F hm2).toSubmodule = Nat.choose m 2 - m := by
  rw [finrank_twoRowSpechtSubrep]
  simp

end ArithmeticHelpers

/-! ### Filtration quotient identifications for $L^0$, $L^1$, and $L^2$ -/

section FiltrationIdentifications

/-- When `(2 : F) ≠ 0`, the bottom filtration quotient satisfies $L^2 = S^{(m - 2, 2)}$. -/
theorem imageQuotientSubrep_two_eq_specht_of_two_ne_zero (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (h2 : (2 : F) ≠ 0) :
    imageQuotientSubrep F hn hm2 (by omega : 2 ≤ 2) = twoRowSpechtSubrep F hm2 := by
  refine imageQuotientSubrep_eq_specht_of_coeff_ne_zero F hn2 hn hm2 (by omega : 2 ≤ 2) ?_
  rw [polytabloidCoeff_two_one_two]
  simpa using neg_ne_zero.mpr h2

/-- When `2 < ringChar F`, `(2 : F) ≠ 0` and hence $L^2 = S^{(m - 2, 2)}$. -/
theorem imageQuotientSubrep_two_eq_specht_of_oddChar (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (hp : 2 < ringChar F) :
    imageQuotientSubrep F hn hm2 (by omega : 2 ≤ 2) = twoRowSpechtSubrep F hm2 :=
  imageQuotientSubrep_two_eq_specht_of_two_ne_zero F hn2 hn hm2
    (two_ne_zero_of_two_lt_ringChar F hp)

/-- When `((n * (m - n) : ℕ) : F) ≠ 0`, the top filtration quotient satisfies $L^0 = S^{(m)}$. -/
theorem imageQuotientSubrep_zero_eq_specht_of_cast_ne_zero (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (h0 : ((n * (m - n) : ℕ) : F) ≠ 0) :
    imageQuotientSubrep F hn hm2 (by omega : 0 ≤ 2) =
      twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m) := by
  refine imageQuotientSubrep_eq_specht_of_coeff_ne_zero F hn2 hn hm2 (by omega : 0 ≤ 2) ?_
  rw [polytabloidCoeff_two_one_zero (by omega : n ≤ m)]
  have hcast : (((n : ℤ) * ((m : ℤ) - (n : ℤ)) : ℤ) : F) = ((n * (m - n) : ℕ) : F) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : n ≤ m)]
    push_cast
    rfl
  rwa [hcast]

/-- When `((m - 2 * n : ℕ) : F) ≠ 0`, the middle filtration quotient satisfies
$L^1 = S^{(m - 1, 1)}$. -/
theorem imageQuotientSubrep_one_eq_specht_of_cast_ne_zero (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m) (h1 : ((m - 2 * n : ℕ) : F) ≠ 0) :
    imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) =
      twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) := by
  refine imageQuotientSubrep_eq_specht_of_coeff_ne_zero F hn2 hn hm2 (by omega : 1 ≤ 2) ?_
  rw [polytabloidCoeff_two_one_one (by omega : 1 ≤ n) (by omega : n + 1 ≤ m)]
  have hcast : (((m : ℤ) - 2 * (n : ℤ) : ℤ) : F) = ((m - 2 * n : ℕ) : F) := by
    rw [Nat.cast_sub hn, Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    rfl
  rwa [hcast]

/-- When `((m - 2 * n : ℕ) : F) = 0` and `(m : F) ≠ 0`, we have
$L^1 \le \langle \mathbf{1} \rangle \cap S^{(m - 1, 1)} = 0$, so $L^1 = \bot$. -/
theorem imageQuotientSubrep_one_eq_bot_of_eq_of_cast_ne_zero (F : Type*) [Field F] {m n : ℕ}
    (hn : 2 * n ≤ m) (hm2 : 2 * 2 ≤ m)
    (hmn : ((m - 2 * n : ℕ) : F) = 0) (hm : (m : F) ≠ 0) :
    imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) = ⊥ := by
  have hle_all : imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) ≤
      allOnesSubrep F (by omega : 2 * 1 ≤ m) :=
    imageQuotientSubrep_one_le_allOnes_of_eq F hn hm2 hmn
  have hle_sp : imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) ≤
      twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) :=
    imageQuotientSubrep_le_specht F hn hm2 (by omega : 1 ≤ 2)
  have hcompl := isCompl_allOnesSubrep_spechtSubrep_of_cast_ne_zero F (by omega : 3 ≤ m) hm
  exact le_bot_iff.mp ((le_inf hle_all hle_sp).trans hcompl.disjoint.le_bot)

end FiltrationIdentifications

/-! ### Section 4.1: Characteristic zero and $2n < m$ -/

section CharZeroLt

/-- **Section 4.1 filtration identification**: when `CharZero F` and `2 * n < m`, all three
filtration quotients coincide with the full Specht modules $S^{(m)}$, $S^{(m-1, 1)}$, and
$S^{(m-2, 2)}$. -/
theorem imageQuotientSubrep_charZero_lt (F : Type*) [Field F] [CharZero F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hlt : 2 * n < m) :
    let hm2 : 2 * 2 ≤ m := by omega
    imageQuotientSubrep F hn hm2 (by omega : 0 ≤ 2) =
        twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m) ∧
      imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) =
        twoRowSpechtSubrep F (by omega : 2 * 1 ≤ m) ∧
      imageQuotientSubrep F hn hm2 (by omega : 2 ≤ 2) = twoRowSpechtSubrep F hm2 := by
  intro hm2
  have h0 : ((n * (m - n) : ℕ) : F) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h1 : ((m - 2 * n : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : F) ≠ 0 := by norm_num
  exact ⟨imageQuotientSubrep_zero_eq_specht_of_cast_ne_zero F hn2 hn hm2 h0,
    imageQuotientSubrep_one_eq_specht_of_cast_ne_zero F hn2 hn hm2 h1,
    imageQuotientSubrep_two_eq_specht_of_two_ne_zero F hn2 hn hm2 h2⟩

/-- **Main Theorem, Section 4.1** (`CharZero F`, $2n < m$):
$\mathrm{rank}_F W_{2,n}^1(m) = m(m - 1)/2$. -/
theorem rank_W2n1_charZero_lt (F : Type*) [Field F] [CharZero F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hlt : 2 * n < m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 1) / 2 := by
  have hm2 : 2 * 2 ≤ m := by omega
  obtain ⟨hL0, hL1, hL2⟩ := imageQuotientSubrep_charZero_lt F hn2 hn hlt
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1,
    ← oneIntersectionHom_def, finrank_range_oneIntersectionHom_eq_sum F hn hm2,
    hL0, hL1, hL2, finrank_specht_zero, finrank_specht_one, finrank_specht_two]
  exact rank_formula_full (by omega)

/-- **Main Theorem, Section 4.1** (`ringChar F = 0` variant): when `ringChar F = 0` and
$2n < m$, $\mathrm{rank}_F W_{2,n}^1(m) = m(m - 1)/2$. -/
theorem rank_W2n1_ringChar_zero_lt (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hchar : ringChar F = 0) (hlt : 2 * n < m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 1) / 2 := by
  have : CharP F 0 := hchar ▸ ringChar.charP F
  have : CharZero F := CharP.charP_to_charZero F
  exact rank_W2n1_charZero_lt F hn2 hn hlt

end CharZeroLt

/-! ### Section 4.2: Characteristic zero and $2n = m$ -/

section CharZeroEq

/-- **Section 4.2 filtration identification**: when `CharZero F` and `2 * n = m`, we have
$L^0 = S^{(m)}$, $L^1 = \bot$, and $L^2 = S^{(m-2, 2)}$. -/
theorem imageQuotientSubrep_charZero_eq (F : Type*) [Field F] [CharZero F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (heq : 2 * n = m) :
    let hm2 : 2 * 2 ≤ m := by omega
    imageQuotientSubrep F hn hm2 (by omega : 0 ≤ 2) =
        twoRowSpechtSubrep F (by omega : 2 * 0 ≤ m) ∧
      imageQuotientSubrep F hn hm2 (by omega : 1 ≤ 2) = ⊥ ∧
      imageQuotientSubrep F hn hm2 (by omega : 2 ≤ 2) = twoRowSpechtSubrep F hm2 := by
  intro hm2
  have h0 : ((n * (m - n) : ℕ) : F) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hmn : ((m - 2 * n : ℕ) : F) = 0 := by rw [heq, Nat.sub_self, Nat.cast_zero]
  have hm_ne : (m : F) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 : (2 : F) ≠ 0 := by norm_num
  exact ⟨imageQuotientSubrep_zero_eq_specht_of_cast_ne_zero F hn2 hn hm2 h0,
    imageQuotientSubrep_one_eq_bot_of_eq_of_cast_ne_zero F hn hm2 hmn hm_ne,
    imageQuotientSubrep_two_eq_specht_of_two_ne_zero F hn2 hn hm2 h2⟩

/-- **Main Theorem, Section 4.2** (`CharZero F`, $2n = m$):
$\mathrm{rank}_F W_{2,n}^1(m) = (m - 1)(m - 2)/2$. -/
theorem rank_W2n1_charZero_eq (F : Type*) [Field F] [CharZero F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (heq : 2 * n = m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = (m - 1) * (m - 2) / 2 := by
  have hm2 : 2 * 2 ≤ m := by omega
  obtain ⟨hL0, hL1, hL2⟩ := imageQuotientSubrep_charZero_eq F hn2 hn heq
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1,
    ← oneIntersectionHom_def, finrank_range_oneIntersectionHom_eq_sum F hn hm2,
    hL0, hL1, hL2, finrank_specht_zero, Subrepresentation.toSubmodule_bot, finrank_bot,
    finrank_specht_two]
  exact rank_formula_drop_one (by omega)

/-- **Main Theorem, Section 4.2** (`ringChar F = 0` variant): when `ringChar F = 0` and
$2n = m$, $\mathrm{rank}_F W_{2,n}^1(m) = (m - 1)(m - 2)/2$. -/
theorem rank_W2n1_ringChar_zero_eq (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hchar : ringChar F = 0) (heq : 2 * n = m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = (m - 1) * (m - 2) / 2 := by
  have : CharP F 0 := hchar ▸ ringChar.charP F
  have : CharZero F := CharP.charP_to_charZero F
  exact rank_W2n1_charZero_eq F hn2 hn heq

end CharZeroEq

/-! ### Section 4.4: Odd prime characteristic ($\mathrm{char}(F) = p > 2$) -/

section OddChar

/-- **Main Theorem, Section 4.4.1** ($p > 2$, $p \nmid m - 2n$, $p \nmid n(m - n)$):
$L^0 = S^{(m)}$, $L^1 = S^{(m - 1, 1)}$, $L^2 = S^{(m - 2, 2)}$, and
$\mathrm{rank}_F W_{2,n}^1(m) = m(m - 1)/2$. -/
theorem rank_W2n1_oddChar_not_dvd_not_dvd (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hp : 2 < ringChar F)
    (h1 : ¬ ringChar F ∣ m - 2 * n) (h2 : ¬ ringChar F ∣ n * (m - n)) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 1) / 2 := by
  have hm2 : 2 * 2 ≤ m := by omega
  have hc0 : ((n * (m - n) : ℕ) : F) ≠ 0 :=
    mt (cast_nat_eq_zero_iff_ringChar_dvd F (n * (m - n))).mp h2
  have hc1 : ((m - 2 * n : ℕ) : F) ≠ 0 :=
    mt (cast_nat_eq_zero_iff_ringChar_dvd F (m - 2 * n)).mp h1
  have hL0 := imageQuotientSubrep_zero_eq_specht_of_cast_ne_zero F hn2 hn hm2 hc0
  have hL1 := imageQuotientSubrep_one_eq_specht_of_cast_ne_zero F hn2 hn hm2 hc1
  have hL2 := imageQuotientSubrep_two_eq_specht_of_oddChar F hn2 hn hm2 hp
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1,
    ← oneIntersectionHom_def, finrank_range_oneIntersectionHom_eq_sum F hn hm2,
    hL0, hL1, hL2, finrank_specht_zero, finrank_specht_one, finrank_specht_two]
  exact rank_formula_full (by omega)

/-- **Main Theorem, Section 4.4.2** ($p > 2$, $p \nmid m - 2n$, $p \mid n(m - n)$):
$L^0 = \bot$, $L^1 = S^{(m - 1, 1)}$, $L^2 = S^{(m - 2, 2)}$, and
$\mathrm{rank}_F W_{2,n}^1(m) = (m + 1)(m - 2)/2$. -/
theorem rank_W2n1_oddChar_not_dvd_dvd (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hp : 2 < ringChar F)
    (h1 : ¬ ringChar F ∣ m - 2 * n) (h2 : ringChar F ∣ n * (m - n)) :
    (subsetIntersectionMatrix F m 2 n 1).rank = (m + 1) * (m - 2) / 2 := by
  have hm2 : 2 * 2 ≤ m := by omega
  have hc0 : ((n * (m - n) : ℕ) : F) = 0 :=
    (cast_nat_eq_zero_iff_ringChar_dvd F (n * (m - n))).mpr h2
  have hc1 : ((m - 2 * n : ℕ) : F) ≠ 0 :=
    mt (cast_nat_eq_zero_iff_ringChar_dvd F (m - 2 * n)).mp h1
  have hL0 := imageQuotientSubrep_zero_eq_bot_of_coeff_eq_zero F hn hm2 hc0
  have hL1 := imageQuotientSubrep_one_eq_specht_of_cast_ne_zero F hn2 hn hm2 hc1
  have hL2 := imageQuotientSubrep_two_eq_specht_of_oddChar F hn2 hn hm2 hp
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1,
    ← oneIntersectionHom_def, finrank_range_oneIntersectionHom_eq_sum F hn hm2,
    hL0, hL1, hL2, Subrepresentation.toSubmodule_bot, finrank_bot,
    finrank_specht_one, finrank_specht_two]
  exact rank_formula_drop_zero (by omega)

/-- **Main Theorem, Section 4.4.3.1** ($p > 2$, $p \mid m - 2n$, $p \mid m$):
$p \mid n$, so $L^0 = \bot$, $L^1 = \bot$, $L^2 = S^{(m - 2, 2)}$, and
$\mathrm{rank}_F W_{2,n}^1(m) = m(m - 3)/2$. -/
theorem rank_W2n1_oddChar_dvd_dvd (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hp : 2 < ringChar F)
    (h1 : ringChar F ∣ m - 2 * n) (h2 : ringChar F ∣ m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = m * (m - 3) / 2 := by
  have hm2 : 2 * 2 ≤ m := by omega
  have hmn : ((m - 2 * n : ℕ) : F) = 0 :=
    (cast_nat_eq_zero_iff_ringChar_dvd F (m - 2 * n)).mpr h1
  have hm0 : (m : F) = 0 := (cast_nat_eq_zero_iff_ringChar_dvd F m).mpr h2
  have h2ne : (2 : F) ≠ 0 := two_ne_zero_of_two_lt_ringChar F hp
  have hn0 : (n : F) = 0 := by
    have hsum : (m : F) = ((m - 2 * n : ℕ) : F) + (2 : F) * (n : F) := by
      have hnat : m = (m - 2 * n) + 2 * n := by omega
      conv_lhs => rw [hnat]
      push_cast
      rfl
    rw [hm0, hmn, zero_add] at hsum
    exact (mul_eq_zero.mp hsum.symm).resolve_left h2ne
  have hc0 : ((n * (m - n) : ℕ) : F) = 0 := by
    rw [Nat.cast_mul, hn0, zero_mul]
  have hL0 := imageQuotientSubrep_zero_eq_bot_of_coeff_eq_zero F hn hm2 hc0
  have hL1 := imageQuotientSubrep_one_eq_bot_of_dvd F hn hm2 hm0 hn0
  have hL2 := imageQuotientSubrep_two_eq_specht_of_oddChar F hn2 hn hm2 hp
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1,
    ← oneIntersectionHom_def, finrank_range_oneIntersectionHom_eq_sum F hn hm2,
    hL0, hL1, hL2, finrank_specht_two]
  simp only [Subrepresentation.toSubmodule_bot, finrank_bot]
  exact rank_formula_drop_zero_one (by omega)

/-- **Main Theorem, Section 4.4.3.2** ($p > 2$, $p \mid m - 2n$, $p \nmid m$):
$p \nmid n(m - n)$ so $L^0 = S^{(m)}$, while $L^1 \le \langle \mathbf{1} \rangle \cap
S^{(m - 1, 1)} = \bot$ (since $p \nmid m$), and $L^2 = S^{(m - 2, 2)}$, giving
$\mathrm{rank}_F W_{2,n}^1(m) = (m - 1)(m - 2)/2$. -/
theorem rank_W2n1_oddChar_dvd_not_dvd (F : Type*) [Field F] {m n : ℕ}
    (hn2 : 2 ≤ n) (hn : 2 * n ≤ m) (hp : 2 < ringChar F)
    (h1 : ringChar F ∣ m - 2 * n) (h2 : ¬ ringChar F ∣ m) :
    (subsetIntersectionMatrix F m 2 n 1).rank = (m - 1) * (m - 2) / 2 := by
  have hm2 : 2 * 2 ≤ m := by omega
  have hmn : ((m - 2 * n : ℕ) : F) = 0 :=
    (cast_nat_eq_zero_iff_ringChar_dvd F (m - 2 * n)).mpr h1
  have hm_ne : (m : F) ≠ 0 := mt (cast_nat_eq_zero_iff_ringChar_dvd F m).mp h2
  have hn_ne : (n : F) ≠ 0 := by
    intro hn0
    apply hm_ne
    have hnat : m = (m - 2 * n) + 2 * n := by omega
    rw [hnat]
    push_cast
    rw [hmn, hn0, mul_zero, add_zero]
  have hsub_ne : ((m - n : ℕ) : F) ≠ 0 := by
    have hnat : m - n = (m - 2 * n) + n := by omega
    rw [hnat, Nat.cast_add, hmn, zero_add]
    exact hn_ne
  have hc0 : ((n * (m - n) : ℕ) : F) ≠ 0 := by
    rw [Nat.cast_mul]
    exact mul_ne_zero hn_ne hsub_ne
  have hL0 := imageQuotientSubrep_zero_eq_specht_of_cast_ne_zero F hn2 hn hm2 hc0
  have hL1 := imageQuotientSubrep_one_eq_bot_of_eq_of_cast_ne_zero F hn hm2 hmn hm_ne
  have hL2 := imageQuotientSubrep_two_eq_specht_of_oddChar F hn2 hn hm2 hp
  rw [rank_subsetIntersectionMatrix_eq_finrank_range_hom F hn hm2 1,
    ← oneIntersectionHom_def, finrank_range_oneIntersectionHom_eq_sum F hn hm2,
    hL0, hL1, hL2, finrank_specht_zero, Subrepresentation.toSubmodule_bot, finrank_bot,
    finrank_specht_two]
  exact rank_formula_drop_one (by omega)

end OddChar

end Papers.arxiv_2205_04660
