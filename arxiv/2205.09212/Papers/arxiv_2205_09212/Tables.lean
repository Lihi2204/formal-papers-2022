module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Marrero and Eduardo J. Acuña T.,
   "Primal Conjecture in Matrix E_\phi^9", arXiv:2205.09212 (v1),
   https://arxiv.org/abs/2205.09212 (DOI: 10.5281/zenodo.6595095). Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09212.PrimalAlgebra

import Mathlib.Tactic

/-!
# Arithmetic Primal Tables (Tables 4–9)

This module formalizes Section 12 of Paul Marrero and Eduardo J. Acuña T., *Primal Conjecture in
Matrix $E_\phi^9$* (`main.tex`, `arXiv:2205.09212v1`, lines 642–979),
covering the five arithmetic tables of primal classes (Tables 4–9), modular division solution sets
and reciprocity, nilpotency of multiples of $3$ modulo $9$, and multiplicative orders and period-$6$
cycles of powers in `MacroPrimal`.

## Main declarations

- **Table 4 (Addition, Section 12.1)**: `Papers.arxiv_2205_09212.primal_add_table_formula`,
  `Papers.arxiv_2205_09212.table4_add_entry_eq`, `Papers.arxiv_2205_09212.table4AddGrid`,
  `Papers.arxiv_2205_09212.table4_add_grid_correct`.
- **Table 5 (Positive subtraction, Section 12.2)**:
  `Papers.arxiv_2205_09212.primal_sub_pos_table_formula`,
  `Papers.arxiv_2205_09212.table5_sub_pos_entry_eq`, `Papers.arxiv_2205_09212.table5SubPosGrid`,
  `Papers.arxiv_2205_09212.table5_sub_pos_grid_correct`.
- **Table 6 and Null-Difference Remark (Negative subtraction, Section 12.2)**:
  `Papers.arxiv_2205_09212.primal_sub_neg_table_formula`,
  `Papers.arxiv_2205_09212.table6_sub_neg_entry_eq`, `Papers.arxiv_2205_09212.table6SubNegGrid`,
  `Papers.arxiv_2205_09212.table6_sub_neg_grid_correct`,
  `Papers.arxiv_2205_09212.table6_sub_neg_orientation_erratum`,
  `Papers.arxiv_2205_09212.sub_eq_zero_imp_primalClass_eq`,
  `Papers.arxiv_2205_09212.primalClass_eq_not_imp_sub_eq_zero`,
  `Papers.arxiv_2205_09212.signedDigitalRoot_sub_eq_zero_iff`.
- **Table 7 and Division Reciprocity (Section 12.3)**: `Papers.arxiv_2205_09212.primalDivSet`,
  `Papers.arxiv_2205_09212.primalDivSet_nonempty_iff`,
  `Papers.arxiv_2205_09212.primalDivSet_eq_singleton_of_coprime`,
  `Papers.arxiv_2205_09212.table7CoprimeRow`, `Papers.arxiv_2205_09212.table7CoprimeGrid`,
  `Papers.arxiv_2205_09212.table7_coprime_grid_correct`,
  `Papers.arxiv_2205_09212.table7_row2_col8_erratum`,
  `Papers.arxiv_2205_09212.division_reciprocity_counterexample`,
  `Papers.arxiv_2205_09212.primal_div_reciprocity_of_coprime`,
  `Papers.arxiv_2205_09212.mem_primalDivSet_comm`.
- **Table 8 (Multiplication, Section 12.4)**:
  `Papers.arxiv_2205_09212.primal_mul_table_formula`,
  `Papers.arxiv_2205_09212.table8_mul_entry_eq`, `Papers.arxiv_2205_09212.table8MulGrid`,
  `Papers.arxiv_2205_09212.table8_mul_grid_correct`,
  `Papers.arxiv_2205_09212.macroPrimal_mul_three_three`,
  `Papers.arxiv_2205_09212.macroPrimal_mul_six_three`,
  `Papers.arxiv_2205_09212.macroPrimal_mul_six_six`,
  `Papers.arxiv_2205_09212.macroPrimal_nine_mul`.
- **Table 9 (Powers, Section 12.5)**: `Papers.arxiv_2205_09212.primal_pow_table_formula`,
  `Papers.arxiv_2205_09212.macroPrimal_pow_three_eq_zero`,
  `Papers.arxiv_2205_09212.macroPrimal_pow_six_eq_zero`,
  `Papers.arxiv_2205_09212.macroPrimal_pow_nine_eq_zero`,
  `Papers.arxiv_2205_09212.macroPrimal_pow_six_eq_one_of_coprime`,
  `Papers.arxiv_2205_09212.macroPrimal_pow_add_six`, `Papers.arxiv_2205_09212.table9PowGrid`,
  `Papers.arxiv_2205_09212.table9_pow_grid_correct`.

## Source correspondence

- Section 12.1, Table 4 (`main.tex`, lines 645–702): `primal_add_table_formula`,
  `table4_add_entry_eq`, `table4AddGrid`, `table4_add_grid_correct`.
- Section 12.2, Tables 5–6 and Null-Difference Remark (`main.tex`, lines 704–821):
  `primal_sub_pos_table_formula`, `table5_sub_pos_entry_eq`, `table5SubPosGrid`,
  `table5_sub_pos_grid_correct`, `primal_sub_neg_table_formula`, `table6_sub_neg_entry_eq`,
  `table6SubNegGrid`, `table6_sub_neg_grid_correct`, `table6_sub_neg_orientation_erratum`,
  `sub_eq_zero_imp_primalClass_eq`, `primalClass_eq_not_imp_sub_eq_zero`,
  `signedDigitalRoot_sub_eq_zero_iff`.
- Section 12.3, Table 7 (`main.tex`, lines 823–880): `primalDivSet`, `primalDivSet_def`,
  `mem_primalDivSet_iff`, `primalDivSet_nonempty_iff`, `primalDivSet_eq_singleton_of_coprime`,
  `primalDivSet_three_three`, `primalDivSet_three_six`, `primalDivSet_three_nine`,
  `primalDivSet_three_empty_of_not_dvd`, `primalDivSet_six_three`, `primalDivSet_six_six`,
  `primalDivSet_six_nine`, `primalDivSet_six_empty_of_not_dvd`, `primalDivSet_nine_nine`,
  `primalDivSet_nine_empty_of_not_dvd`, `table7CoprimeRow`, `table7CoprimeGrid`,
  `table7_coprime_grid_correct`, `table7_row2_col8_erratum`,
  `division_reciprocity_counterexample`, `primal_div_reciprocity_of_coprime`,
  `mem_primalDivSet_comm`.
- Section 12.4, Table 8 (`main.tex`, lines 882–938): `primal_mul_table_formula`,
  `table8_mul_entry_eq`, `table8MulGrid`, `table8_mul_grid_correct`,
  `macroPrimal_mul_three_three`, `macroPrimal_mul_six_three`, `macroPrimal_mul_six_six`,
  `macroPrimal_nine_mul`.
- Section 12.5, Table 9 (`main.tex`, lines 939–979): `primal_pow_table_formula`,
  `macroPrimal_pow_three_eq_zero`, `macroPrimal_pow_six_eq_zero`, `macroPrimal_pow_nine_eq_zero`,
  `macroPrimal_pow_six_eq_one_of_coprime`, `macroPrimal_pow_add_six`, `table9PowGrid`,
  `table9_pow_grid_correct`, `macroPrimal_pow_one`, `macroPrimal_pow_eight_two`,
  `macroPrimal_pow_four_three`, `macroPrimal_pow_seven_three`, `macroPrimal_pow_two_six`,
  `macroPrimal_pow_five_six`.

## Formalization notes

- In Table 6 (Section 12.2, lines 767–810 of `arXiv:2205.09212v1`), the cell at row $\phi^a$,
  column $\phi^{-b}$ records $\hat{\mho}_{-9}(b - a)$ rather than $\hat{\mho}_{-9}(a - b)$, so
  row $\phi^1$, column $\phi^{-2}$ prints $-8_\phi$ instead of $-1_\phi$
  (`table6_sub_neg_orientation_erratum`). In lines 815–819, vanishing of the signed digital root
  of a difference characterizes integer equality (`signedDigitalRoot_sub_eq_zero_iff`), whereas
  class equality $\Phi^{10} = \Phi^1$ does not imply $10 - 1 = 0$
  (`primalClass_eq_not_imp_sub_eq_zero`).
- In Table 7 (Section 12.3, line 836 of `arXiv:2205.09212v1`), row $\phi^2$, column $\phi^8$ is
  printed as $7_\phi$ instead of $4_\phi$ (`table7_row2_col8_erratum`). In line 879, division
  reciprocity holds relationally (`mem_primalDivSet_comm`) and uniquely when the quotient class is
  coprime to $9$ (`primal_div_reciprocity_of_coprime`), but fails to uniquely determine the divisor
  when $\gcd(c, 9) > 1$ (`division_reciprocity_counterexample`).
-/

public section

namespace Papers.arxiv_2205_09212

/-! ### Table 4: Primal additive table -/

/-- Addition law in `MacroPrimal`: $\Phi^a + \Phi^b = \Phi^{\Phi_9(a + b)}$. -/
theorem primal_add_table_formula (a b : ℤ) :
    MacroPrimal.ofInt a + MacroPrimal.ofInt b = MacroPrimal.ofInt (novemDigitalRoot (a + b)) := by
  rw [← MacroPrimal.ofInt_add, MacroPrimal.ofInt_eq_iff]
  exact (novemDigitalRoot_modEq_nine (a + b)).symm

/-- Closed-form entry formula for Table 4 on $a, b \in \{1, \dots, 9\}$. -/
theorem table4_add_entry_eq {a b : ℤ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9) (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    novemDigitalRoot (a + b) = if a + b ≤ 9 then a + b else a + b - 9 := by
  rw [novemDigitalRoot_eq_ediv]
  split_ifs <;> omega

/-- Exact $9 \times 9$ grid of Table 4 (`main.tex`, lines 654–697). -/
def table4AddGrid : Fin 9 → Fin 9 → ℤ := ![
  ![2, 3, 4, 5, 6, 7, 8, 9, 1],
  ![3, 4, 5, 6, 7, 8, 9, 1, 2],
  ![4, 5, 6, 7, 8, 9, 1, 2, 3],
  ![5, 6, 7, 8, 9, 1, 2, 3, 4],
  ![6, 7, 8, 9, 1, 2, 3, 4, 5],
  ![7, 8, 9, 1, 2, 3, 4, 5, 6],
  ![8, 9, 1, 2, 3, 4, 5, 6, 7],
  ![9, 1, 2, 3, 4, 5, 6, 7, 8],
  ![1, 2, 3, 4, 5, 6, 7, 8, 9]
]

/-- Every cell $(i, j)$ of `table4AddGrid` equals $\Phi_9((i + 1) + (j + 1))$. -/
theorem table4_add_grid_correct (i j : Fin 9) :
    novemDigitalRoot ((i.val + 1 : ℤ) + (j.val + 1 : ℤ)) = table4AddGrid i j := by
  rw [novemDigitalRoot_eq_ediv]
  fin_cases i <;> fin_cases j <;> decide

/-! ### Table 5: Positive primal subtraction table -/

/-- Positive subtraction law in `MacroPrimal`: $\Phi^b - \Phi^a = \Phi^{\Phi_9(b - a)}$. -/
theorem primal_sub_pos_table_formula (a b : ℤ) :
    MacroPrimal.ofInt b - MacroPrimal.ofInt a = MacroPrimal.ofInt (novemDigitalRoot (b - a)) := by
  rw [← MacroPrimal.ofInt_sub, MacroPrimal.ofInt_eq_iff]
  exact (novemDigitalRoot_modEq_nine (b - a)).symm

/-- Closed-form entry formula for Table 5 on $a, b \in \{1, \dots, 9\}$. -/
theorem table5_sub_pos_entry_eq {a b : ℤ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    novemDigitalRoot (b - a) = if a < b then b - a else b - a + 9 := by
  rw [novemDigitalRoot_eq_ediv]
  split_ifs <;> omega

/-- Exact $9 \times 9$ grid of Table 5 (`main.tex`, lines 715–758). -/
def table5SubPosGrid : Fin 9 → Fin 9 → ℤ := ![
  ![9, 1, 2, 3, 4, 5, 6, 7, 8],
  ![8, 9, 1, 2, 3, 4, 5, 6, 7],
  ![7, 8, 9, 1, 2, 3, 4, 5, 6],
  ![6, 7, 8, 9, 1, 2, 3, 4, 5],
  ![5, 6, 7, 8, 9, 1, 2, 3, 4],
  ![4, 5, 6, 7, 8, 9, 1, 2, 3],
  ![3, 4, 5, 6, 7, 8, 9, 1, 2],
  ![2, 3, 4, 5, 6, 7, 8, 9, 1],
  ![1, 2, 3, 4, 5, 6, 7, 8, 9]
]

/-- Every cell $(i, j)$ of `table5SubPosGrid` equals $\Phi_9((j + 1) - (i + 1))$. -/
theorem table5_sub_pos_grid_correct (i j : Fin 9) :
    novemDigitalRoot ((j.val + 1 : ℤ) - (i.val + 1 : ℤ)) = table5SubPosGrid i j := by
  rw [novemDigitalRoot_eq_ediv]
  fin_cases i <;> fin_cases j <;> decide

/-! ### Table 6 and Null-Difference Remark: Negative primal subtraction table -/

/-- Negative subtraction law in `MacroPrimal`:
$\Phi^a + \Phi^{-b} = \Phi^{\hat{\mho}_{-9}(a - b)}$. -/
theorem primal_sub_neg_table_formula (a b : ℤ) :
    MacroPrimal.ofInt a + MacroPrimal.ofInt (-b) =
      MacroPrimal.ofInt (negNovemFloor (a - b)) := by
  rw [← MacroPrimal.ofInt_add, MacroPrimal.ofInt_eq_iff]
  have hsub : a + -b = a - b := by ring
  rw [hsub]
  exact (negNovemFloor_modEq_nine (a - b)).symm

/-- Closed-form entry formula for the printed cells of Table 6 on $a, b \in \{1, \dots, 9\}$. -/
theorem table6_sub_neg_entry_eq {a b : ℤ} (ha1 : 1 ≤ a) (ha9 : a ≤ 9)
    (hb1 : 1 ≤ b) (hb9 : b ≤ 9) :
    negNovemFloor (b - a) = if b < a then b - a else b - a - 9 := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv]
  split_ifs <;> omega

/-- Exact $9 \times 9$ grid of Table 6 (`main.tex`, lines 767–810). -/
def table6SubNegGrid : Fin 9 → Fin 9 → ℤ := ![
  ![-9, -8, -7, -6, -5, -4, -3, -2, -1],
  ![-1, -9, -8, -7, -6, -5, -4, -3, -2],
  ![-2, -1, -9, -8, -7, -6, -5, -4, -3],
  ![-3, -2, -1, -9, -8, -7, -6, -5, -4],
  ![-4, -3, -2, -1, -9, -8, -7, -6, -5],
  ![-5, -4, -3, -2, -1, -9, -8, -7, -6],
  ![-6, -5, -4, -3, -2, -1, -9, -8, -7],
  ![-7, -6, -5, -4, -3, -2, -1, -9, -8],
  ![-8, -7, -6, -5, -4, -3, -2, -1, -9]
]

/-- Every cell $(i, j)$ of `table6SubNegGrid` equals $\hat{\mho}_{-9}((j + 1) - (i + 1))$. -/
theorem table6_sub_neg_grid_correct (i j : Fin 9) :
    negNovemFloor ((j.val + 1 : ℤ) - (i.val + 1 : ℤ)) = table6SubNegGrid i j := by
  rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv]
  fin_cases i <;> fin_cases j <;> decide

/-- Orientation note for Table 6 (`main.tex`, lines 767–770): at row $\phi^1$, column $\phi^{-2}$,
the table prints $\hat{\mho}_{-9}(2 - 1) = -8$ rather than $\hat{\mho}_{-9}(1 - 2) = -1$. -/
theorem table6_sub_neg_orientation_erratum :
    table6SubNegGrid 0 1 = -8 ∧
      negNovemFloor ((1 : ℤ) - 2) = -1 ∧
      negNovemFloor ((1 : ℤ) - 2) ≠ table6SubNegGrid 0 1 := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv]; decide
  · rw [negNovemFloor_eq_neg_novemDigitalRoot_neg, novemDigitalRoot_eq_ediv]; decide

/-- Equal integer representatives have identical primal classes. -/
theorem sub_eq_zero_imp_primalClass_eq {va vb : ℤ} (h : va - vb = 0) :
    primalClass va = primalClass vb := by
  have heq : va = vb := sub_eq_zero.mp h
  rw [heq]

/-- Equal primal classes do not require equal integer representatives ($\Phi^{10} = \Phi^1$). -/
theorem primalClass_eq_not_imp_sub_eq_zero :
    ¬ ∀ va vb : ℤ, primalClass va = primalClass vb → va - vb = 0 := by
  intro hall
  have hcl : primalClass 10 = primalClass 1 := (primalClass_eq_iff 10 1).mpr (by decide)
  have hzero := hall 10 1 hcl
  omega

/-- The total signed digital root of $v_a - v_b$ vanishes if and only if $v_a = v_b$. -/
theorem signedDigitalRoot_sub_eq_zero_iff (va vb : ℤ) :
    signedDigitalRoot (va - vb) = 0 ↔ va = vb := by
  rw [signedDigitalRoot_eq_zero_iff, sub_eq_zero]

/-! ### Table 7: Primal division table and division reciprocity -/

/-- The set of positive primal quotients $c \in \{1, \dots, 9\}$ satisfying
$\Phi^b \cdot \Phi^c = \Phi^a$, i.e., $b \cdot c \equiv a \pmod 9$. -/
def primalDivSet (b a : ℤ) : Set ℤ :=
  {c : ℤ | 1 ≤ c ∧ c ≤ 9 ∧ b * c ≡ a [ZMOD 9]}

theorem primalDivSet_def (b a : ℤ) :
    primalDivSet b a = {c : ℤ | 1 ≤ c ∧ c ≤ 9 ∧ b * c ≡ a [ZMOD 9]} := by rfl

@[simp, grind =]
theorem mem_primalDivSet_iff (b a c : ℤ) :
    c ∈ primalDivSet b a ↔ 1 ≤ c ∧ c ≤ 9 ∧ b * c ≡ a [ZMOD 9] := Iff.rfl

/-- The modular division set `primalDivSet b a` is nonempty if and only if $\gcd(b, 9) \mid a$. -/
theorem primalDivSet_nonempty_iff (b a : ℤ) :
    (primalDivSet b a).Nonempty ↔ (Int.gcd b 9 : ℤ) ∣ a := by
  constructor
  · rintro ⟨c, _, _, hc⟩
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hc
    have hg1 : (Int.gcd b 9 : ℤ) ∣ b := Int.gcd_dvd_left b 9
    have hg2 : (Int.gcd b 9 : ℤ) ∣ (9 : ℤ) := Int.gcd_dvd_right b 9
    have hsub : (Int.gcd b 9 : ℤ) ∣ b * c - (a - b * c) :=
      dvd_sub (dvd_mul_of_dvd_left hg1 c) (hk ▸ dvd_mul_of_dvd_left hg2 k)
    have heq : b * c - (a - b * c) = 2 * (b * c) - a := by ring
    have ha : (Int.gcd b 9 : ℤ) ∣ 2 * (b * c) - (2 * (b * c) - a) :=
      dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hg1 c) 2) (heq ▸ hsub)
    simpa using ha
  · rintro ⟨q, rfl⟩
    let c := novemDigitalRoot (Int.gcdA b 9 * q)
    refine ⟨c, (novemDigitalRoot_mem_Icc _).1, (novemDigitalRoot_mem_Icc _).2, ?_⟩
    have hc_mod : c ≡ Int.gcdA b 9 * q [ZMOD 9] := novemDigitalRoot_modEq_nine _
    have hbez : (Int.gcd b 9 : ℤ) = b * Int.gcdA b 9 + 9 * Int.gcdB b 9 :=
      Int.gcd_eq_gcd_ab b 9
    calc b * c ≡ b * (Int.gcdA b 9 * q) [ZMOD 9] := (Int.ModEq.refl b).mul hc_mod
      _ ≡ (Int.gcd b 9 : ℤ) * q [ZMOD 9] := by
        rw [Int.modEq_iff_dvd]
        refine ⟨Int.gcdB b 9 * q, ?_⟩
        rw [hbez]
        ring

private lemma primalDivSet_eq_singleton_of_coprime_mem {b a d : ℤ} (hcop : IsCoprime b 9)
    (hd : d ∈ primalDivSet b a) : primalDivSet b a = {d} := by
  ext c
  simp only [mem_primalDivSet_iff, Set.mem_singleton_iff] at hd ⊢
  refine ⟨fun ⟨hc1, hc9, hc⟩ ↦ ?_, fun h ↦ h ▸ hd⟩
  have hcongr : b * c ≡ b * d [ZMOD 9] := hc.trans hd.2.2.symm
  have hz : ((b : ZMod 9) * (c : ZMod 9)) = (b : ZMod 9) * (d : ZMod 9) := by
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (b * c) (b * d) 9).mpr hcongr
  have hu : IsUnit (b : ZMod 9) := (ZMod.isUnit_intCast_iff_isCoprime b 9).mpr hcop.symm
  have hmod : c ≡ d [ZMOD 9] :=
    (ZMod.intCast_eq_intCast_iff c d 9).mp (hu.mul_left_cancel hz)
  rw [Int.modEq_iff_dvd] at hmod
  obtain ⟨k, hk⟩ := hmod
  omega

/-- When $b$ is coprime to $9$, `primalDivSet b a` is a unique singleton for every
$a \in \mathbb{Z}$. -/
theorem primalDivSet_eq_singleton_of_coprime {b : ℤ} (hcop : IsCoprime b 9) (a : ℤ) :
    ∃ c : ℤ, primalDivSet b a = {c} := by
  have hg : Int.gcd b 9 = 1 := Int.isCoprime_iff_gcd_eq_one.mp hcop
  have hdvd : (Int.gcd b 9 : ℤ) ∣ a := by rw [hg]; exact one_dvd a
  obtain ⟨c, hc⟩ := (primalDivSet_nonempty_iff b a).mpr hdvd
  exact ⟨c, primalDivSet_eq_singleton_of_coprime_mem hcop hc⟩

/-- Table 7, row $\phi^3$, column $\phi^3$: $\Phi^3 \div \Phi^3 = \{1_\phi, 4_\phi, 7_\phi\}$. -/
theorem primalDivSet_three_three : primalDivSet 3 3 = {1, 4, 7} := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc1, hc9, k, hk⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, by omega, ⟨0, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-1, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-2, by norm_num⟩⟩

/-- Table 7, row $\phi^3$, column $\phi^6$: $\Phi^6 \div \Phi^3 = \{2_\phi, 5_\phi, 8_\phi\}$. -/
theorem primalDivSet_three_six : primalDivSet 3 6 = {2, 5, 8} := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc1, hc9, k, hk⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, by omega, ⟨0, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-1, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-2, by norm_num⟩⟩

/-- Table 7, row $\phi^3$, column $\phi^9$: $\Phi^9 \div \Phi^3 = \{3_\phi, 6_\phi, 9_\phi\}$. -/
theorem primalDivSet_three_nine : primalDivSet 3 9 = {3, 6, 9} := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc1, hc9, k, hk⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, by omega, ⟨0, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-1, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-2, by norm_num⟩⟩

/-- Table 7, row $\phi^3$: `primalDivSet 3 a` is empty whenever $3 \nmid a$. -/
theorem primalDivSet_three_empty_of_not_dvd {a : ℤ} (ha : ¬ ((3 : ℤ) ∣ a)) :
    primalDivSet 3 a = ∅ := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ _ ⟨k, hk⟩
  exact ha ⟨c + 3 * k, by omega⟩

/-- Table 7, row $\phi^6$, column $\phi^3$: $\Phi^3 \div \Phi^6 = \{2_\phi, 5_\phi, 8_\phi\}$. -/
theorem primalDivSet_six_three : primalDivSet 6 3 = {2, 5, 8} := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc1, hc9, k, hk⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, by omega, ⟨-1, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-3, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-5, by norm_num⟩⟩

/-- Table 7, row $\phi^6$, column $\phi^6$: $\Phi^6 \div \Phi^6 = \{1_\phi, 4_\phi, 7_\phi\}$. -/
theorem primalDivSet_six_six : primalDivSet 6 6 = {1, 4, 7} := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc1, hc9, k, hk⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, by omega, ⟨0, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-2, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-4, by norm_num⟩⟩

/-- Table 7, row $\phi^6$, column $\phi^9$: $\Phi^9 \div \Phi^6 = \{3_\phi, 6_\phi, 9_\phi\}$. -/
theorem primalDivSet_six_nine : primalDivSet 6 9 = {3, 6, 9} := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hc1, hc9, k, hk⟩; omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨by omega, by omega, ⟨-1, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-3, by norm_num⟩⟩
    · exact ⟨by omega, by omega, ⟨-5, by norm_num⟩⟩

/-- Table 7, row $\phi^6$: `primalDivSet 6 a` is empty whenever $3 \nmid a$. -/
theorem primalDivSet_six_empty_of_not_dvd {a : ℤ} (ha : ¬ ((3 : ℤ) ∣ a)) :
    primalDivSet 6 a = ∅ := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ _ ⟨k, hk⟩
  exact ha ⟨2 * c + 3 * k, by omega⟩

/-- Table 7, row $\phi^9$, column $\phi^9$: $\Phi^9 \div \Phi^9 = \{1, \dots, 9\}$. -/
theorem primalDivSet_nine_nine : primalDivSet 9 9 = Set.Icc 1 9 := by
  ext c
  simp only [mem_primalDivSet_iff, Set.mem_Icc]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, Int.modEq_iff_dvd.mpr ⟨1 - c, by ring⟩⟩⟩

/-- Table 7, row $\phi^9$: `primalDivSet 9 a` is empty whenever $9 \nmid a$. -/
theorem primalDivSet_nine_empty_of_not_dvd {a : ℤ} (ha : ¬ ((9 : ℤ) ∣ a)) :
    primalDivSet 9 a = ∅ := by
  ext c
  simp only [mem_primalDivSet_iff, Int.modEq_iff_dvd, Set.mem_empty_iff_false, iff_false, not_and]
  rintro _ _ ⟨k, hk⟩
  exact ha ⟨c + k, by omega⟩

/-- The six unit divisors $\{1, 2, 4, 5, 7, 8\}$ coprime to $9$ in Table 7. -/
def table7CoprimeRow : Fin 6 → ℤ := ![1, 2, 4, 5, 7, 8]

/-- Corrected $6 \times 9$ coprime division table from Table 7 (`main.tex`, lines 830–866), with
entry $4$ at row $\phi^2$ (`r = 1`), column $\phi^8$ (`j = 7`). -/
def table7CoprimeGrid : Fin 6 → Fin 9 → ℤ := ![
  ![1, 2, 3, 4, 5, 6, 7, 8, 9],
  ![5, 1, 6, 2, 7, 3, 8, 4, 9],
  ![7, 5, 3, 1, 8, 6, 4, 2, 9],
  ![2, 4, 6, 8, 1, 3, 5, 7, 9],
  ![4, 8, 3, 7, 2, 6, 1, 5, 9],
  ![8, 7, 6, 5, 4, 3, 2, 1, 9]
]

/-- Every cell $(r, j)$ of `table7CoprimeGrid` is the unique element of
`primalDivSet (table7CoprimeRow r) (j + 1)`. -/
theorem table7_coprime_grid_correct (r : Fin 6) (j : Fin 9) :
    primalDivSet (table7CoprimeRow r) (j.val + 1 : ℤ) = {table7CoprimeGrid r j} := by
  have hcop : IsCoprime (table7CoprimeRow r) 9 := by
    fin_cases r
    · exact ⟨1, 0, by decide⟩
    · exact ⟨5, -1, by decide⟩
    · exact ⟨7, -3, by decide⟩
    · exact ⟨2, -1, by decide⟩
    · exact ⟨4, -3, by decide⟩
    · exact ⟨8, -7, by decide⟩
  apply primalDivSet_eq_singleton_of_coprime_mem hcop
  rw [mem_primalDivSet_iff]
  fin_cases r <;> fin_cases j <;> decide

/-- Table 7 note (`main.tex`, line 836): at row $\phi^2$, column $\phi^8$, the printed entry
$7_\phi$ is not a solution ($2 \cdot 7 = 14 \not\equiv 8 \pmod 9$), whereas $4_\phi$ is the unique
solution ($2 \cdot 4 = 8$). -/
theorem table7_row2_col8_erratum :
    (7 : ℤ) ∉ primalDivSet 2 8 ∧ (4 : ℤ) ∈ primalDivSet 2 8 ∧ primalDivSet 2 8 = {4} := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_primalDivSet_iff]; decide
  · rw [mem_primalDivSet_iff]; decide
  · exact table7_coprime_grid_correct 1 7

/-- Relational division reciprocity (`main.tex`, line 879): if $c \in \Phi^a \div \Phi^b$ and
$b \in \{1, \dots, 9\}$, then $b \in \Phi^a \div \Phi^c$. -/
theorem mem_primalDivSet_comm {b a c : ℤ} (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hc : c ∈ primalDivSet b a) : b ∈ primalDivSet c a := by
  rw [mem_primalDivSet_iff] at hc ⊢
  refine ⟨hb1, hb9, ?_⟩
  rw [mul_comm]
  exact hc.2.2

/-- Coprime division reciprocity (`main.tex`, line 879): when $c \in \Phi^a \div \Phi^b$ is coprime
to $9$, $\Phi^a \div \Phi^c$ is the singleton $\{b\}$ and $\Phi^b \cdot \Phi^c = \Phi^a$. -/
theorem primal_div_reciprocity_of_coprime {b a c : ℤ} (hb1 : 1 ≤ b) (hb9 : b ≤ 9)
    (hc_cop : IsCoprime c 9) (hc : c ∈ primalDivSet b a) :
    primalDivSet c a = {b} ∧ MacroPrimal.ofInt b * MacroPrimal.ofInt c = MacroPrimal.ofInt a := by
  have hb_mem : b ∈ primalDivSet c a := mem_primalDivSet_comm hb1 hb9 hc
  refine ⟨primalDivSet_eq_singleton_of_coprime_mem hc_cop hb_mem, ?_⟩
  rw [← MacroPrimal.ofInt_mul, MacroPrimal.ofInt_eq_iff]
  exact (mem_primalDivSet_iff b a c).mp hc |>.2.2

/-- Counterexample showing that division reciprocity fails to determine $\Phi^b$ uniquely when
$\gcd(c, 9) > 1$: $1 \in \Phi^9 \div \Phi^9$ and $9 \in \Phi^9 \div \Phi^1$, yet $2 \in \Phi^9 \div
\Phi^9$ so $\Phi^9 \div \Phi^9 \neq \{1\}$. -/
theorem division_reciprocity_counterexample :
    (1 : ℤ) ∈ primalDivSet 9 9 ∧ (9 : ℤ) ∈ primalDivSet 1 9 ∧
      (2 : ℤ) ∈ primalDivSet 9 9 ∧ primalDivSet 9 9 ≠ {1} := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_primalDivSet_iff]; decide
  · rw [mem_primalDivSet_iff]; decide
  · rw [mem_primalDivSet_iff]; decide
  · intro h
    have h2 : (2 : ℤ) ∈ ({1} : Set ℤ) := h ▸ (by rw [mem_primalDivSet_iff]; decide)
    simp at h2

/-! ### Table 8: Primal multiplication table -/

/-- Multiplication law in `MacroPrimal`: $\Phi^a \cdot \Phi^b = \Phi^{\Phi_9(a \cdot b)}$. -/
theorem primal_mul_table_formula (a b : ℤ) :
    MacroPrimal.ofInt a * MacroPrimal.ofInt b = MacroPrimal.ofInt (novemDigitalRoot (a * b)) := by
  rw [← MacroPrimal.ofInt_mul, MacroPrimal.ofInt_eq_iff]
  exact (novemDigitalRoot_modEq_nine (a * b)).symm

/-- Entry reduction formula for Table 8: $\Phi_9(a \cdot b) = \Phi_9(\Phi_9(a) \cdot \Phi_9(b))$. -/
theorem table8_mul_entry_eq (a b : ℤ) :
    novemDigitalRoot (a * b) = novemDigitalRoot (novemDigitalRoot a * novemDigitalRoot b) := by
  rw [novemDigitalRoot_eq_iff_modEq]
  exact ((novemDigitalRoot_modEq_nine a).mul (novemDigitalRoot_modEq_nine b)).symm

/-- Exact $9 \times 9$ grid of Table 8 (`main.tex`, lines 892–935). -/
def table8MulGrid : Fin 9 → Fin 9 → ℤ := ![
  ![1, 2, 3, 4, 5, 6, 7, 8, 9],
  ![2, 4, 6, 8, 1, 3, 5, 7, 9],
  ![3, 6, 9, 3, 6, 9, 3, 6, 9],
  ![4, 8, 3, 7, 2, 6, 1, 5, 9],
  ![5, 1, 6, 2, 7, 3, 8, 4, 9],
  ![6, 3, 9, 6, 3, 9, 6, 3, 9],
  ![7, 5, 3, 1, 8, 6, 4, 2, 9],
  ![8, 7, 6, 5, 4, 3, 2, 1, 9],
  ![9, 9, 9, 9, 9, 9, 9, 9, 9]
]

/-- Every cell $(i, j)$ of `table8MulGrid` equals $\Phi_9((i + 1) \cdot (j + 1))$. -/
theorem table8_mul_grid_correct (i j : Fin 9) :
    novemDigitalRoot ((i.val + 1 : ℤ) * (j.val + 1 : ℤ)) = table8MulGrid i j := by
  rw [novemDigitalRoot_eq_ediv]
  fin_cases i <;> fin_cases j <;> decide

/-- Zero-divisor identity $\Phi^3 \cdot \Phi^3 = \Phi^9$ in `MacroPrimal`. -/
theorem macroPrimal_mul_three_three :
    MacroPrimal.ofInt 3 * MacroPrimal.ofInt 3 = MacroPrimal.ofInt 9 := by
  rw [← MacroPrimal.ofInt_mul, MacroPrimal.ofInt_eq_iff]; decide

/-- Zero-divisor identity $\Phi^6 \cdot \Phi^3 = \Phi^9$ in `MacroPrimal`. -/
theorem macroPrimal_mul_six_three :
    MacroPrimal.ofInt 6 * MacroPrimal.ofInt 3 = MacroPrimal.ofInt 9 := by
  rw [← MacroPrimal.ofInt_mul, MacroPrimal.ofInt_eq_iff]; decide

/-- Zero-divisor identity $\Phi^6 \cdot \Phi^6 = \Phi^9$ in `MacroPrimal`. -/
theorem macroPrimal_mul_six_six :
    MacroPrimal.ofInt 6 * MacroPrimal.ofInt 6 = MacroPrimal.ofInt 9 := by
  rw [← MacroPrimal.ofInt_mul, MacroPrimal.ofInt_eq_iff]; decide

/-- Annihilator property $\Phi^9 \cdot x = \Phi^9$ for every $x \in \zeta_\phi$. -/
theorem macroPrimal_nine_mul (x : MacroPrimal) :
    MacroPrimal.ofInt 9 * x = MacroPrimal.ofInt 9 := by
  rw [← macroPrimal_zero_eq_nine, zero_mul]

/-! ### Table 9: Primal power table and multiplicative periods -/

/-- Power law in `MacroPrimal`: $(\Phi^a)^n = \Phi^{\Phi_9(a^n)}$. -/
theorem primal_pow_table_formula (a : ℤ) (n : ℕ) :
    MacroPrimal.ofInt a ^ n = MacroPrimal.ofInt (novemDigitalRoot (a ^ n)) := by
  rw [← MacroPrimal.ofInt_pow, MacroPrimal.ofInt_eq_iff]
  exact (novemDigitalRoot_modEq_nine (a ^ n)).symm

/-- Nilpotency of $\Phi^3$ in `MacroPrimal`: $(\Phi^3)^n = 0$ for all $n \ge 2$. -/
theorem macroPrimal_pow_three_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    MacroPrimal.ofInt 3 ^ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_two, macroPrimal_mul_three_three, ← macroPrimal_zero_eq_nine, zero_mul]

/-- Nilpotency of $\Phi^6$ in `MacroPrimal`: $(\Phi^6)^n = 0$ for all $n \ge 2$. -/
theorem macroPrimal_pow_six_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    MacroPrimal.ofInt 6 ^ n = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add, pow_two, macroPrimal_mul_six_six, ← macroPrimal_zero_eq_nine, zero_mul]

/-- Annihilator powers of $\Phi^9$ in `MacroPrimal`: $(\Phi^9)^n = 0$ for all $n \ge 1$. -/
theorem macroPrimal_pow_nine_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    MacroPrimal.ofInt 9 ^ n = 0 := by
  rw [← macroPrimal_zero_eq_nine, zero_pow (by omega)]

/-- Euler period-$6$ identity in `MacroPrimal`: $(\Phi^a)^6 = 1$ whenever $\gcd(a, 9) = 1$. -/
theorem macroPrimal_pow_six_eq_one_of_coprime {a : ℤ} (hcop : IsCoprime a 9) :
    MacroPrimal.ofInt a ^ 6 = 1 := by
  apply macroPrimalRingEquivZMod.injective
  rw [map_pow, map_one, macroPrimalRingEquivZMod_ofInt]
  have hu : IsUnit (a : ZMod 9) := (ZMod.isUnit_intCast_iff_isCoprime a 9).mpr hcop.symm
  obtain ⟨u, hu_eq⟩ := hu
  rw [← hu_eq]
  have htot : Nat.totient 9 = 6 := by decide
  have hpow : u ^ Nat.totient 9 = 1 := ZMod.pow_totient u
  rw [htot] at hpow
  exact congrArg Units.val hpow

/-- Universal period-$6$ cycle in `MacroPrimal`: $x^{n+6} = x^n$ for all $x \in \zeta_\phi$ and
all $n \ge 2$. -/
theorem macroPrimal_pow_add_six (x : MacroPrimal) {n : ℕ} (hn : 2 ≤ n) :
    x ^ (n + 6) = x ^ n := by
  rcases MacroPrimal.ofInt_surjective x with ⟨a, rfl⟩
  by_cases hdvd : (3 : ℤ) ∣ a
  · obtain ⟨k, rfl⟩ := hdvd
    have hsq : MacroPrimal.ofInt (3 * k) ^ 2 = 0 := by
      rw [← MacroPrimal.ofInt_pow, ← MacroPrimal.ofInt_zero, MacroPrimal.ofInt_eq_iff,
        Int.modEq_iff_dvd]
      exact ⟨-k ^ 2, by ring⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    calc MacroPrimal.ofInt (3 * k) ^ (2 + m + 6)
        = MacroPrimal.ofInt (3 * k) ^ 2 * MacroPrimal.ofInt (3 * k) ^ (m + 6) := by
          rw [show 2 + m + 6 = 2 + (m + 6) by omega, pow_add]
      _ = 0 := by rw [hsq, zero_mul]
      _ = MacroPrimal.ofInt (3 * k) ^ 2 * MacroPrimal.ofInt (3 * k) ^ m := by rw [hsq, zero_mul]
      _ = MacroPrimal.ofInt (3 * k) ^ (2 + m) := (pow_add _ 2 m).symm
  · have ha : a % 3 ≠ 0 := fun h ↦ hdvd (Int.dvd_of_emod_eq_zero h)
    have h3 : IsCoprime a 3 := by
      rcases (by omega : a % 3 = 1 ∨ a % 3 = 2) with h1 | h2
      · exact ⟨1, -(a / 3), by omega⟩
      · exact ⟨2, -(2 * (a / 3) + 1), by omega⟩
    have h9 : IsCoprime a 9 := by
      simpa [show (3 : ℤ) ^ 2 = 9 by norm_num] using h3.pow_right (n := 2)
    rw [pow_add, macroPrimal_pow_six_eq_one_of_coprime h9, mul_one]

/-- Exact $9 \times 14$ grid of Table 9 for bases $1, \dots, 9$ and exponents $2, \dots, 15$
(`main.tex`, lines 945–973). -/
def table9PowGrid : Fin 9 → Fin 14 → ℤ := ![
  ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  ![4, 8, 7, 5, 1, 2, 4, 8, 7, 5, 1, 2, 4, 8],
  ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  ![7, 1, 4, 7, 1, 4, 7, 1, 4, 7, 1, 4, 7, 1],
  ![7, 8, 4, 2, 1, 5, 7, 8, 4, 2, 1, 5, 7, 8],
  ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9],
  ![4, 1, 7, 4, 1, 7, 4, 1, 7, 4, 1, 7, 4, 1],
  ![1, 8, 1, 8, 1, 8, 1, 8, 1, 8, 1, 8, 1, 8],
  ![9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9]
]

/-- Every cell $(i, k)$ of `table9PowGrid` equals $\Phi_9((i + 1)^{k + 2})$. -/
theorem table9_pow_grid_correct (i : Fin 9) (k : Fin 14) :
    novemDigitalRoot (((i.val + 1 : ℤ)) ^ (k.val + 2)) = table9PowGrid i k := by
  rw [novemDigitalRoot_eq_ediv]
  fin_cases i <;> fin_cases k <;> decide

/-- Multiplicative period $1$ of $\Phi^1$ in `MacroPrimal`. -/
theorem macroPrimal_pow_one (n : ℕ) : MacroPrimal.ofInt 1 ^ n = 1 := by
  rw [MacroPrimal.ofInt_one, one_pow]

/-- Multiplicative period $2$ of $\Phi^8$ in `MacroPrimal`. -/
theorem macroPrimal_pow_eight_two : MacroPrimal.ofInt 8 ^ 2 = 1 := by
  rw [← MacroPrimal.ofInt_pow, ← MacroPrimal.ofInt_one, MacroPrimal.ofInt_eq_iff]; decide

/-- Multiplicative period $3$ of $\Phi^4$ in `MacroPrimal`. -/
theorem macroPrimal_pow_four_three : MacroPrimal.ofInt 4 ^ 3 = 1 := by
  rw [← MacroPrimal.ofInt_pow, ← MacroPrimal.ofInt_one, MacroPrimal.ofInt_eq_iff]; decide

/-- Multiplicative period $3$ of $\Phi^7$ in `MacroPrimal`. -/
theorem macroPrimal_pow_seven_three : MacroPrimal.ofInt 7 ^ 3 = 1 := by
  rw [← MacroPrimal.ofInt_pow, ← MacroPrimal.ofInt_one, MacroPrimal.ofInt_eq_iff]; decide

/-- Multiplicative period $6$ of $\Phi^2$ in `MacroPrimal`. -/
theorem macroPrimal_pow_two_six : MacroPrimal.ofInt 2 ^ 6 = 1 := by
  rw [← MacroPrimal.ofInt_pow, ← MacroPrimal.ofInt_one, MacroPrimal.ofInt_eq_iff]; decide

/-- Multiplicative period $6$ of $\Phi^5$ in `MacroPrimal`. -/
theorem macroPrimal_pow_five_six : MacroPrimal.ofInt 5 ^ 6 = 1 := by
  rw [← MacroPrimal.ofInt_pow, ← MacroPrimal.ofInt_one, MacroPrimal.ofInt_eq_iff]; decide

end Papers.arxiv_2205_09212
