module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pramod Kumar Kewat, Nilay Kumar Mondal, "A
   class of few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal
   codes via Gray map", arXiv:2205.06470 (v1), https://arxiv.org/abs/2205.06470. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06470.WeightDistribution

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Repaired Table 3.2 Lee Weight Distribution and Enumerator

This module formalizes Table 3.2 of Pramod Kumar Kewat and Nilay Kumar Mondal, *A class of
few-Lee weight $\mathbb{Z}_2[u]$-linear codes using simplicial complexes and minimal codes via
Gray map* (`arXiv:2205.06470v1`), giving the exact Lee weight distribution and homogeneous Lee
weight enumerator of $C_L$ when $|D| = |E| = |F| = m - 1$ ($m > 1$).

## Main declarations

* `leeWeightDistribution_of_card_eq_sub_one`: exact Lee weight distribution of $C_L$ when
  $|D| = |E| = |F| = m - 1$ ($1 < m$), separating $E \neq F$ (frequencies
  $1, 2^{3m - 1} - 6, 1, 2, 2$) from $E = F$ (frequencies $1, 2^{3m - 1} - 2, 1, 0, 0$).
* `leeWeightEnumerator_of_card_eq_sub_one`: closed-form homogeneous Lee weight enumerator of
  $C_L$ in both cases ($E \neq F$ and $E = F$).

## Source correspondence

* Section 3, Table 3.2: `leeWeightDistribution_of_card_eq_sub_one`,
  `leeWeightEnumerator_of_card_eq_sub_one`.

## Formalization Notes

In Table 3.2 (`arXiv:2205.06470v1`), under $|D| = |E| = |F| = m - 1$, the stated frequencies
$2^{3m - 1} - 6$, $2$, and $2$ at weights $2^{3m - 3}$, $2^{3m - 3} + 2^{3m - 4}$, and
$2^{3m - 4}$ implicitly require $E \neq F$; when $E = F$, those frequencies are instead
$2^{3m - 1} - 2$, $0$, and $0$.
-/

@[expose] public section

namespace Papers.arxiv_2205_06470

open Finset TauCeti

private lemma card_union_inter_of_card_eq_sub_one {m : ℕ} {E F : Finset (Fin m)}
    (hm : 1 < m) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    (E = F → (E ∪ F).card = m - 1 ∧ (E ∩ F).card = m - 1) ∧
      (E ≠ F → (E ∪ F).card = m ∧ (E ∩ F).card = m - 2) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    simp [hE]
  · intro hne
    have hnsub : ¬ E ⊆ F := fun hsub ↦
      hne (Finset.eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨x, hxE, hxF⟩ := Finset.not_subset.mp hnsub
    have hunion_ge : m ≤ (E ∪ F).card := by
      have hssub : F ⊂ insert x F := Finset.ssubset_insert hxF
      have hsub : insert x F ⊆ E ∪ F :=
        Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left F hxE, Finset.subset_union_right⟩
      have hlt : F.card < (E ∪ F).card :=
        lt_of_lt_of_le (Finset.card_lt_card hssub) (Finset.card_le_card hsub)
      omega
    have hunion_le : (E ∪ F).card ≤ m := by simpa using Finset.card_le_univ (E ∪ F)
    have hunion : (E ∪ F).card = m := by omega
    have hinter := Finset.card_union_add_card_inter E F
    omega

private def table32Weight (m : ℕ) (k : Fin 13) : ℕ :=
  match k with
  | 0 => 0
  | 1 => 2 ^ (3 * m - 3)
  | 2 => 2 ^ (3 * m - 2)
  | 3 => 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)
  | 4 => 2 ^ (3 * m - 3)
  | 5 => 2 ^ (3 * m - 4)
  | 6 => 0
  | 7 => 2 ^ (3 * m - 2)
  | 8 => 0
  | 9 => 2 ^ (3 * m - 4)
  | 10 => 2 ^ (3 * m - 3)
  | 11 => 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)
  | 12 => 2 ^ (3 * m - 2)

private lemma tableLeeWeight_eq_table32Weight {m : ℕ} {D E F : Finset (Fin m)}
    (hm : 1 < m) (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1)
    (k : Fin 13) :
    tableLeeWeight m D E F k = (table32Weight m k : ℚ) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have h2m_nat : 2 ^ m = 2 ^ (m - 1) * 2 := by
    conv_lhs => rw [hm_eq, pow_succ]
  have h2m_sub : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by
    rw [h2m_nat]
    have hmul2 : ∀ x : ℕ, x * 2 - x = x := fun x ↦ by omega
    exact hmul2 _
  have hL_nat : (definingSet D E F).card = 2 ^ (3 * m - 3) := by
    rw [card_definingSet, hD, hE, hF, h2m_sub]
    have hexp : 3 * m - 3 = (m - 1) + (m - 1) + (m - 1) := by omega
    rw [hexp, pow_add, pow_add]
  obtain ⟨q, hq_eq⟩ : ∃ q : ℚ, (2 : ℚ) ^ (3 * m - 4) = q := ⟨_, rfl⟩
  have hL : ((definingSet D E F).card : ℚ) = 2 * q := by
    rw [hL_nat]
    have hexp : 3 * m - 3 = (3 * m - 4) + 1 := by omega
    push_cast
    rw [hexp, pow_succ', hq_eq]
  have h2m : (2 : ℚ) ^ m = 2 * (2 : ℚ) ^ (m - 1) := by
    conv_lhs => rw [hm_eq, pow_succ']
  have h33 : ((2 ^ (3 * m - 3) : ℕ) : ℚ) = 2 * q := by
    have hexp : 3 * m - 3 = (3 * m - 4) + 1 := by omega
    push_cast
    rw [hexp, pow_succ', hq_eq]
  have h32 : ((2 ^ (3 * m - 2) : ℕ) : ℚ) = 4 * q := by
    have hexp : 3 * m - 2 = (3 * m - 4) + 2 := by omega
    push_cast
    rw [hexp, pow_add, hq_eq]
    ring
  have h34 : ((2 ^ (3 * m - 4) : ℕ) : ℚ) = q := by
    push_cast
    exact hq_eq
  have hp3 : (2 : ℚ) ^ ((m - 1) * 3) = 2 * q := by
    rw [show (m - 1) * 3 = (3 * m - 4) + 1 by omega, pow_succ', hq_eq]
  rw [tableLeeWeight_def, hL, hD, hE, hF, h2m]
  fin_cases k <;> dsimp only [table32Weight] <;>
    simp only [Nat.cast_add, Nat.cast_zero, h33, h32, h34] <;> ring_nf <;>
    rw [hp3] <;> ring

private lemma tableLeeWeight_eq_nat_iff_table32Weight {m : ℕ} {D E F : Finset (Fin m)}
    (hm : 1 < m) (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1)
    (w : ℕ) (k : Fin 13) :
    tableLeeWeight m D E F k = (w : ℚ) ↔ table32Weight m k = w := by
  rw [tableLeeWeight_eq_table32Weight hm hD hE hF k, Nat.cast_inj]

private lemma filter_tableLeeWeight_eq_of_card_eq_sub_one {m : ℕ} {D E F : Finset (Fin m)}
    (hm : 1 < m) (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) (w : ℕ) :
    (Finset.univ.filter fun k : Fin 13 ↦ tableLeeWeight m D E F k = (w : ℚ)) =
      if w = 0 then {0, 6, 8}
      else if w = 2 ^ (3 * m - 3) then {1, 4, 10}
      else if w = 2 ^ (3 * m - 2) then {2, 7, 12}
      else if w = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) then {3, 11}
      else if w = 2 ^ (3 * m - 4) then {5, 9}
      else ∅ := by
  simp_rw [tableLeeWeight_eq_nat_iff_table32Weight hm hD hE hF w]
  obtain ⟨q, hq_eq⟩ : ∃ q : ℕ, 2 ^ (3 * m - 4) = q := ⟨_, rfl⟩
  have hq : 1 ≤ q := hq_eq ▸ Nat.one_le_two_pow
  have h33 : 2 ^ (3 * m - 3) = 2 * q := by
    have hexp : 3 * m - 3 = (3 * m - 4) + 1 := by omega
    rw [hexp, pow_succ', hq_eq]
  have h32 : 2 ^ (3 * m - 2) = 4 * q := by
    have hexp : 3 * m - 2 = (3 * m - 4) + 2 := by omega
    rw [hexp, pow_add, hq_eq]
    ring
  rw [h33, h32, hq_eq, show 2 * q + q = 3 * q by ring]
  split_ifs with hw0 hw2 hw4 hw3 hw1
  · subst hw0
    ext k
    fin_cases k <;> dsimp only [table32Weight] <;> simp [h33, h32, hq_eq] <;> omega
  · subst hw2
    ext k
    fin_cases k <;> dsimp only [table32Weight] <;> simp [h33, h32, hq_eq] <;> omega
  · subst hw4
    ext k
    fin_cases k <;> dsimp only [table32Weight] <;> simp [h33, h32, hq_eq] <;> omega
  · subst hw3
    ext k
    fin_cases k <;> dsimp only [table32Weight] <;> simp [h33, h32, hq_eq] <;> omega
  · subst hw1
    ext k
    fin_cases k <;> dsimp only [table32Weight] <;> simp [h33, h32, hq_eq] <;> omega
  · ext k
    fin_cases k <;> dsimp only [table32Weight] <;> simp [h33, h32, hq_eq] <;> omega

private lemma fin13_sum_eq (f : Fin 13 → ℤ) :
    (∑ k : Fin 13, f k) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_one]
  simp only [add_assoc]
  rfl

private lemma sum_tablePreimageFreq_of_card_eq_sub_one {m : ℕ} {D E F : Finset (Fin m)}
    (hm : 1 < m) (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    tablePreimageFreq m D E F 0 + tablePreimageFreq m D E F 6 + tablePreimageFreq m D E F 8 = 2 ∧
    tablePreimageFreq m D E F 2 + tablePreimageFreq m D E F 7 + tablePreimageFreq m D E F 12 = 2 ∧
    tablePreimageFreq m D E F 3 + tablePreimageFreq m D E F 11 = (if E = F then 0 else 4) ∧
    tablePreimageFreq m D E F 5 + tablePreimageFreq m D E F 9 = (if E = F then 0 else 4) ∧
    tablePreimageFreq m D E F 1 + tablePreimageFreq m D E F 4 + tablePreimageFreq m D E F 10 =
      (if E = F then (2 : ℤ) ^ (3 * m) - 4 else (2 : ℤ) ^ (3 * m) - 12) := by
  have hmD : m - D.card = 1 := by omega
  have hmE : m - E.card = 1 := by omega
  have hmF : m - F.card = 1 := by omega
  have htot := sum_tablePreimageFreq_eq_pow m D E F
  rw [fin13_sum_eq] at htot
  obtain ⟨hEq, hNe⟩ := card_union_inter_of_card_eq_sub_one hm hE hF
  by_cases hEF : E = F
  · obtain ⟨hu, hi⟩ := hEq hEF
    subst hEF
    have hmU : m - (E ∪ E).card = 1 := by omega
    have hEi : E.card - (E ∩ E).card = 0 := by omega
    have h068 :
        tablePreimageFreq m D E E 0 + tablePreimageFreq m D E E 6 + tablePreimageFreq m D E E 8 =
          2 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE]
      norm_num
    have h2712 :
        tablePreimageFreq m D E E 2 + tablePreimageFreq m D E E 7 + tablePreimageFreq m D E E 12 =
          2 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE]
      norm_num
    have h311 : tablePreimageFreq m D E E 3 + tablePreimageFreq m D E E 11 = 0 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE, hmU, hEi]
      norm_num
    have h59 : tablePreimageFreq m D E E 5 + tablePreimageFreq m D E E 9 = 0 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE, hmU, hEi]
      norm_num
    have h1410 :
        tablePreimageFreq m D E E 1 + tablePreimageFreq m D E E 4 + tablePreimageFreq m D E E 10 =
          (2 : ℤ) ^ (3 * m) - 4 := by
      linarith
    simp only [↓reduceIte]
    exact ⟨h068, h2712, h311, h59, h1410⟩
  · obtain ⟨hu, hi⟩ := hNe hEF
    have hmU : m - (E ∪ F).card = 0 := by omega
    have hEi : E.card - (E ∩ F).card = 1 := by omega
    have h068 :
        tablePreimageFreq m D E F 0 + tablePreimageFreq m D E F 6 + tablePreimageFreq m D E F 8 =
          2 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE]
      norm_num
    have h2712 :
        tablePreimageFreq m D E F 2 + tablePreimageFreq m D E F 7 + tablePreimageFreq m D E F 12 =
          2 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE]
      norm_num
    have h311 : tablePreimageFreq m D E F 3 + tablePreimageFreq m D E F 11 = 4 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE, hmF, hmU, hEi]
      norm_num
    have h59 : tablePreimageFreq m D E F 5 + tablePreimageFreq m D E F 9 = 4 := by
      repeat rw [tablePreimageFreq_def]
      rw [hmD, hmE, hmF, hmU, hEi]
      norm_num
    have h1410 :
        tablePreimageFreq m D E F 1 + tablePreimageFreq m D E F 4 + tablePreimageFreq m D E F 10 =
          (2 : ℤ) ^ (3 * m) - 12 := by
      linarith
    simp only [hEF, ↓reduceIte]
    exact ⟨h068, h2712, h311, h59, h1410⟩

/-- Repaired Table 3.2: exact Lee weight distribution of `C_L` when `|D| = |E| = |F| = m - 1`
(`1 < m`), handling both `E ≠ F` (frequencies `1, 2^(3m-1) - 6, 1, 2, 2`) and `E = F`
(frequencies `1, 2^(3m-1) - 2, 1, 0, 0`). -/
theorem leeWeightDistribution_of_card_eq_sub_one {m : ℕ} {D E F : Finset (Fin m)}
    (hm : 1 < m) (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) (w : ℕ) :
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w =
      if w = 0 then 1
      else if w = 2 ^ (3 * m - 3) then
        if E = F then 2 ^ (3 * m - 1) - 2 else 2 ^ (3 * m - 1) - 6
      else if w = 2 ^ (3 * m - 2) then 1
      else if w = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) then if E = F then 0 else 2
      else if w = 2 ^ (3 * m - 4) then if E = F then 0 else 2
      else 0 := by
  have hD_ne : D ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hE_ne : E ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hF_ne : F ≠ Finset.univ := fun h ↦ by
    have hc := congrArg Finset.card h
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have hker := card_ker_mul_leeWeightDistribution hD_ne hE_ne hF_ne w
  have hDE : D.card = m - 1 ∧ E.card = m - 1 := ⟨hD, hE⟩
  simp only [hDE, and_self, ↓reduceIte,
    filter_tableLeeWeight_eq_of_card_eq_sub_one hm hD hE hF w] at hker
  obtain ⟨h068, h2712, h311, h59, h1410⟩ :=
    sum_tablePreimageFreq_of_card_eq_sub_one hm hD hE hF
  have hsum_068 : (∑ k ∈ ({0, 6, 8} : Finset (Fin 13)), tablePreimageFreq m D E F k) = 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith
  have hsum_2712 : (∑ k ∈ ({2, 7, 12} : Finset (Fin 13)), tablePreimageFreq m D E F k) = 2 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith
  have hsum_311 : (∑ k ∈ ({3, 11} : Finset (Fin 13)), tablePreimageFreq m D E F k) =
      if E = F then 0 else 4 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    exact h311
  have hsum_59 : (∑ k ∈ ({5, 9} : Finset (Fin 13)), tablePreimageFreq m D E F k) =
      if E = F then 0 else 4 := by
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
    exact h59
  have hsum_1410 : (∑ k ∈ ({1, 4, 10} : Finset (Fin 13)), tablePreimageFreq m D E F k) =
      if E = F then (2 : ℤ) ^ (3 * m) - 4 else (2 : ℤ) ^ (3 * m) - 12 := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    linarith
  have hexp3m : (2 : ℤ) ^ (3 * m) = 2 * (2 : ℤ) ^ (3 * m - 1) := by
    have hexp : 3 * m = (3 * m - 1) + 1 := by omega
    conv_lhs => rw [hexp, pow_succ']
  have h2le : 2 ≤ 2 ^ (3 * m - 1) := by
    have hexp : 1 ≤ 3 * m - 1 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 * m - 1) := Nat.pow_le_pow_right (by norm_num) hexp
  have h6le : 6 ≤ 2 ^ (3 * m - 1) := by
    have hexp : 3 ≤ 3 * m - 1 := by omega
    calc
      6 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * m - 1) := Nat.pow_le_pow_right (by norm_num) hexp
  by_cases hw0 : w = 0
  · simp only [hw0, ↓reduceIte, hsum_068] at hker ⊢
    omega
  · simp only [hw0, ↓reduceIte] at hker ⊢
    by_cases hw2 : w = 2 ^ (3 * m - 3)
    · simp only [hw2, ↓reduceIte, hsum_1410, hexp3m] at hker ⊢
      by_cases hEF : E = F
      · simp only [hEF, ↓reduceIte] at hker ⊢
        zify [h2le]
        linarith
      · simp only [hEF, ↓reduceIte] at hker ⊢
        zify [h6le]
        linarith
    · simp only [hw2, ↓reduceIte] at hker ⊢
      by_cases hw4 : w = 2 ^ (3 * m - 2)
      · simp only [hw4, ↓reduceIte, hsum_2712] at hker ⊢
        omega
      · simp only [hw4, ↓reduceIte] at hker ⊢
        by_cases hw3 : w = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)
        · simp only [hw3, ↓reduceIte, hsum_311] at hker ⊢
          by_cases hEF : E = F <;> simp only [hEF, ↓reduceIte] at hker ⊢ <;> omega
        · simp only [hw3, ↓reduceIte] at hker ⊢
          by_cases hw1 : w = 2 ^ (3 * m - 4)
          · simp only [hw1, ↓reduceIte, hsum_59] at hker ⊢
            by_cases hEF : E = F <;> simp only [hEF, ↓reduceIte] at hker ⊢ <;> omega
          · simp only [hw1, ↓reduceIte, Finset.sum_empty] at hker ⊢
            omega

/-- Repaired Table 3.2 closed-form homogeneous Lee weight enumerator of `C_L` when
`|D| = |E| = |F| = m - 1` (`1 < m`). -/
theorem leeWeightEnumerator_of_card_eq_sub_one {m : ℕ} {D E F : Finset (Fin m)}
    (hm : 1 < m) (hD : D.card = m - 1) (hE : E.card = m - 1) (hF : F.card = m - 1) :
    (simplicialMixedCode D E F :
        Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightEnumerator =
      if E = F then
        MvPolynomial.X 0 ^ (2 ^ (3 * m - 2)) +
          MvPolynomial.C ((2 : ℤ) ^ (3 * m - 1) - 2) *
            MvPolynomial.X 0 ^ (2 ^ (3 * m - 3)) * MvPolynomial.X 1 ^ (2 ^ (3 * m - 3)) +
          MvPolynomial.X 1 ^ (2 ^ (3 * m - 2))
      else
        MvPolynomial.X 0 ^ (2 ^ (3 * m - 2)) +
          MvPolynomial.C 2 * MvPolynomial.X 0 ^ (2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)) *
            MvPolynomial.X 1 ^ (2 ^ (3 * m - 4)) +
          MvPolynomial.C ((2 : ℤ) ^ (3 * m - 1) - 6) *
            MvPolynomial.X 0 ^ (2 ^ (3 * m - 3)) * MvPolynomial.X 1 ^ (2 ^ (3 * m - 3)) +
          MvPolynomial.C 2 * MvPolynomial.X 0 ^ (2 ^ (3 * m - 4)) *
            MvPolynomial.X 1 ^ (2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)) +
          MvPolynomial.X 1 ^ (2 ^ (3 * m - 2)) := by
  have hm_eq : m = (m - 1) + 1 := by omega
  have hL : (definingSet D E F).card = 2 ^ (3 * m - 3) := by
    rw [card_definingSet, hD, hE, hF]
    have h2m_pow : 2 ^ m = 2 ^ (m - 1) * 2 := by
      conv_lhs => rw [hm_eq, pow_succ]
    have h2m : 2 ^ m - 2 ^ (m - 1) = 2 ^ (m - 1) := by
      rw [h2m_pow]
      have hmul2 : ∀ x : ℕ, x * 2 - x = x := fun x ↦ by omega
      exact hmul2 _
    rw [h2m]
    have hexp : 3 * m - 3 = (m - 1) + (m - 1) + (m - 1) := by omega
    rw [hexp, pow_add, pow_add]
  set q : ℕ := 2 ^ (3 * m - 4)
  have hq : 1 ≤ q := Nat.one_le_two_pow
  have h33 : 2 ^ (3 * m - 3) = 2 * q := by
    have hexp : 3 * m - 3 = (3 * m - 4) + 1 := by omega
    rw [hexp, pow_succ']
  have h32 : 2 ^ (3 * m - 2) = 4 * q := by
    have hexp : 3 * m - 2 = (3 * m - 4) + 2 := by omega
    rw [hexp, pow_add]
    ring
  have h334 : 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) = 3 * q := by
    rw [h33]
    ring
  have h2N : 2 * (definingSet D E F).card = 2 ^ (3 * m - 2) := by
    rw [hL, h33, h32]
    ring
  rw [Set.leeWeightEnumerator_def, Fintype.card_coe, h2N]
  have hsub1 : 2 ^ (3 * m - 2) - 2 ^ (3 * m - 4) = 2 ^ (3 * m - 3) + 2 ^ (3 * m - 4) := by omega
  have hsub2 : 2 ^ (3 * m - 2) - 2 ^ (3 * m - 3) = 2 ^ (3 * m - 3) := by omega
  have hsub3 : 2 ^ (3 * m - 2) - (2 ^ (3 * m - 3) + 2 ^ (3 * m - 4)) = 2 ^ (3 * m - 4) := by omega
  have h2le : 2 ≤ 2 ^ (3 * m - 1) := by
    have hexp : 1 ≤ 3 * m - 1 := by omega
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (3 * m - 1) := Nat.pow_le_pow_right (by norm_num) hexp
  have h6le : 6 ≤ 2 ^ (3 * m - 1) := by
    have hexp : 3 ≤ 3 * m - 1 := by omega
    calc
      6 ≤ 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (3 * m - 1) := Nat.pow_le_pow_right (by norm_num) hexp
  let term : ℕ → MvPolynomial (Fin 2) ℤ := fun w ↦
    MvPolynomial.C ((simplicialMixedCode D E F :
      Set ({l // l ∈ definingSet D E F} → DualNumber (ZMod 2))).leeWeightDistribution w : ℤ) *
      MvPolynomial.X 0 ^ (2 ^ (3 * m - 2) - w) * MvPolynomial.X 1 ^ w
  change (∑ w ∈ Finset.range (2 ^ (3 * m - 2) + 1), term w) = _
  have hq_def : 2 ^ (3 * m - 4) = q := rfl
  have hsupp : ∀ w ∈ Finset.range (2 ^ (3 * m - 2) + 1),
      w ∉ ({0, q, 2 * q, 3 * q, 4 * q} : Finset ℕ) → term w = 0 := by
    intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    rcases hw with ⟨hw0, hw1, hw2, hw3, hw4⟩
    have hdist := leeWeightDistribution_of_card_eq_sub_one hm hD hE hF w
    rw [h334, h33, h32, hq_def] at hdist
    simp [term, hdist, hw0, hw1, hw2, hw3, hw4]
  rw [← Finset.sum_subset (s₁ := ({0, q, 2 * q, 3 * q, 4 * q} : Finset ℕ))
    (fun w hw ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [Finset.mem_range_succ_iff, h32]
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega)
    hsupp]
  rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
    Finset.sum_singleton]
  have hd0 := leeWeightDistribution_of_card_eq_sub_one hm hD hE hF 0
  have hd1 := leeWeightDistribution_of_card_eq_sub_one hm hD hE hF q
  have hd2 := leeWeightDistribution_of_card_eq_sub_one hm hD hE hF (2 * q)
  have hd3 := leeWeightDistribution_of_card_eq_sub_one hm hD hE hF (3 * q)
  have hd4 := leeWeightDistribution_of_card_eq_sub_one hm hD hE hF (4 * q)
  rw [h334, h33, h32, hq_def] at hd0 hd1 hd2 hd3 hd4
  have hne01 : ¬ q = 0 := by omega
  have hne12 : ¬ q = 2 * q := by omega
  have hne14 : ¬ q = 4 * q := by omega
  have hne13 : ¬ q = 3 * q := by omega
  have hne20 : ¬ 2 * q = 0 := by omega
  have hne30 : ¬ 3 * q = 0 := by omega
  have hne32 : ¬ 3 * q = 2 * q := by omega
  have hne34 : ¬ 3 * q = 4 * q := by omega
  have hne40 : ¬ 4 * q = 0 := by omega
  have hne42 : ¬ 4 * q = 2 * q := by omega
  simp only [↓reduceIte, hne01, hne12, hne14, hne13, hne20, hne30, hne32, hne34, hne40, hne42]
    at hd0 hd1 hd2 hd3 hd4
  dsimp [term]
  rw [hd0, hd1, hd2, hd3, hd4]
  rw [← h33, ← h32, ← h334, ← hq_def]
  by_cases hEF : E = F
  · simp [hEF, hsub2, h2le]
    ring
  · simp [hEF, hsub1, hsub2, hsub3, h6le]
    ring

end Papers.arxiv_2205_06470
