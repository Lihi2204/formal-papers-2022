module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mátyás Domokos, Botond Miklósi, "Symmetric
   polynomials over finite fields", arXiv:2211.08124, https://arxiv.org/abs/2211.08124v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_08124.Defs
public import Papers.arxiv_2211_08124.SeparatingEsymm
public import Papers.arxiv_2211_08124.Minimality
public import Papers.arxiv_2211_08124.SmallFieldWitnesses
public import PaperLib.RingTheory.Invariant.SeparatingSet
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Data.Int.Log
import Mathlib.Data.Nat.Log
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs

/-!
# Minimality for Small Finite Fields (`q = 3, 4, 5, 7`)

This module formalizes Corollary `cor:p=3,5,7` of Domokos and Miklósi, *Symmetric polynomials over
finite fields* (`arXiv:2211.08124v1`):

* `cor_minimality_card_three`, `cor_minimality_card_four`, `cor_minimality_card_five`: for every
  finite field `F` of cardinality `3`, `4`, or `5` and every `n : ℕ`, the separating set
  `{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is minimal with respect to inclusion.
* `cor_minimality_card_seven_nat` and `cor_minimality_card_seven`: for a `7`-element field `F`,
  `{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is minimal whenever `n = 0` or the fractional part of
  `Real.logb 7 n` avoids `[log_7 5, log_7 6)` (equivalently `n / 7 ^ Nat.log 7 n < 5` or
  `6 ≤ n / 7 ^ Nat.log 7 n`).
* `cor_minimality_seven_five`: for `Nat.card F = 7` and `n = 5`, `{s_1^{(5)}, ..., s_4^{(5)}}`
  is a minimal symmetric separating set in `F[x_1, ..., x_5]^{S_5}`.

## Source correspondence

* `main.tex` (`arXiv:2211.08124v1`):
  * Section 4: `cor_minimality_card_three`, `cor_minimality_card_four`,
    `cor_minimality_card_five`, `cor_minimality_card_seven_nat`, `cor_minimality_card_seven`,
    `cor_minimality_seven_five`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_08124

section SmallFieldMinimality

private lemma isSymmMinimalSeparating_image_esymm_of_irreplaceable {F : Type*} [Field F]
    {n : ℕ} {A : Set ℕ} (hA : A ⊆ Set.Icc 1 n)
    (hsep : MvPolynomial.IsSymmSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A))
    (hirr : ∀ m ∈ A, IsIrreplaceable F n m) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' A) := by
  refine MvPolynomial.isSymmMinimalSeparating_iff_sdiff_singleton.mpr ⟨hsep, ?_⟩
  rintro _ ⟨m, hmA, rfl⟩ hsep_sdiff
  have himg : ((fun t ↦ MvPolynomial.esymm (Fin n) F t) '' (A \ {m})) =
      ((fun t ↦ MvPolynomial.esymm (Fin n) F t) '' A) \ {MvPolynomial.esymm (Fin n) F m} := by
    ext p
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨t, ⟨htA, htm⟩, rfl⟩
      refine ⟨⟨t, htA, rfl⟩, fun heq ↦ htm ?_⟩
      have htIcc : t ∈ Set.Icc 0 n := ⟨Nat.zero_le t, (hA htA).2⟩
      have hmIcc : m ∈ Set.Icc 0 n := ⟨Nat.zero_le m, (hA hmA).2⟩
      exact esymm_injOn_Icc (R := F) n htIcc hmIcc heq
    · rintro ⟨⟨t, htA, rfl⟩, hne⟩
      exact ⟨t, ⟨htA, fun htm ↦ hne (congrArg _ htm)⟩, rfl⟩
  rw [← himg] at hsep_sdiff
  have hm_irr := hirr m hmA
  rw [isIrreplaceable_def] at hm_irr
  have hmem := hm_irr.2.2 (A \ {m}) (Set.sdiff_subset.trans hA) hsep_sdiff
  exact hmem.2 rfl

private lemma cardPrime_eq_seven {F : Type*} [Field F] [Finite F] (hcard : Nat.card F = 7) :
    cardPrime F = 7 := by
  have hdvd : cardPrime F ∣ 7 := hcard ▸ cardPrime_dvd_natCard F
  exact ((by decide : Nat.Prime 7).eq_one_or_self_of_dvd _ hdvd).resolve_left
    (one_lt_cardPrime F).ne'

/-- Minimality over any 3-element field (`cor:p=3,5,7`): for every `n : ℕ`,
`{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is a minimal symmetric separating set in
`F[x_1, ..., x_n]^{S_n}`. -/
theorem cor_minimality_card_three (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 3)
    (n : ℕ) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  refine cor_minimality F (fun k hk ↦ ?_) n
  rw [hcard] at hk
  simp only [Set.mem_Icc] at hk
  have hk_cases : k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl
  · exact isIrreplaceable_three_1_1 hcard
  · exact isIrreplaceable_three_2_2 hcard

/-- Minimality over any 4-element field (`cor:p=3,5,7`): for every `n : ℕ`,
`{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is a minimal symmetric separating set in
`F[x_1, ..., x_n]^{S_n}`. -/
theorem cor_minimality_card_four (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 4)
    (n : ℕ) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  refine cor_minimality F (fun k hk ↦ ?_) n
  rw [hcard] at hk
  simp only [Set.mem_Icc] at hk
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · exact isIrreplaceable_of_dvd_card_sub_one (one_dvd _)
  · exact isIrreplaceable_of_factorial_le_card (k := 2) (by decide) (by rw [hcard]; decide)
  · exact isIrreplaceable_three_of_four_le_card hcard.symm.le

/-- Minimality over any 5-element field (`cor:p=3,5,7`): for every `n : ℕ`,
`{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is a minimal symmetric separating set in
`F[x_1, ..., x_n]^{S_n}`. -/
theorem cor_minimality_card_five (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 5)
    (n : ℕ) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  refine cor_minimality F (fun k hk ↦ ?_) n
  rw [hcard] at hk
  simp only [Set.mem_Icc] at hk
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl
  · exact isIrreplaceable_five_1_1 hcard
  · exact isIrreplaceable_five_2_2 hcard
  · exact isIrreplaceable_five_3_3 hcard
  · exact isIrreplaceable_five_4_4 hcard

/-- Minimality over a 7-element field (`cor:p=3,5,7`), arithmetic version: when `n = 0` or the
leading base-7 digit `n / 7 ^ Nat.log 7 n` is not `5` (i.e. `< 5` or `≥ 6`),
`{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is a minimal symmetric separating set in
`F[x_1, ..., x_n]^{S_n}`. -/
theorem cor_minimality_card_seven_nat (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 7)
    {n : ℕ} (hn : n = 0 ∨ n / 7 ^ Nat.log 7 n < 5 ∨ 6 ≤ n / 7 ^ Nat.log 7 n) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  refine isSymmMinimalSeparating_image_esymm_of_irreplaceable
    (sepEsymmIndices_subset_Icc F n) (thm_main F n) (fun m hm ↦ ?_)
  rcases hn with rfl | hn_div
  · exfalso
    have hmIcc := sepEsymmIndices_subset_Icc F 0 hm
    simp only [Set.mem_Icc] at hmIcc
    omega
  · have hn_pos : 0 < n := by
      have hmIcc := sepEsymmIndices_subset_Icc F n hm
      simp only [Set.mem_Icc] at hmIcc
      omega
    have hp_eq : cardPrime F = 7 := cardPrime_eq_seven hcard
    obtain ⟨j, hj, k, rfl, hmn⟩ := (mem_sepEsymmIndices_iff F).mp hm
    rw [hcard, Set.mem_Icc] at hj
    rw [hp_eq] at hmn ⊢
    have hj_cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases hj_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [mul_comm]
      exact hp_eq ▸ lemma_irreplaceable_for_all (isIrreplaceable_seven_1_1 hcard) k
        (by simpa [hp_eq, mul_comm] using hmn)
    · rw [mul_comm]
      exact hp_eq ▸ lemma_irreplaceable_for_all (isIrreplaceable_seven_2_2 hcard) k
        (by simpa [hp_eq, mul_comm] using hmn)
    · rw [mul_comm]
      exact hp_eq ▸ lemma_irreplaceable_for_all (isIrreplaceable_seven_3_3 hcard) k
        (by simpa [hp_eq, mul_comm] using hmn)
    · rw [mul_comm]
      exact hp_eq ▸ lemma_irreplaceable_for_all (isIrreplaceable_seven_4_4 hcard) k
        (by simpa [hp_eq, mul_comm] using hmn)
    · have hk_le : k ≤ Nat.log 7 n := by
        by_contra hlt
        have hk_gt : Nat.log 7 n + 1 ≤ k := by omega
        have hpow_le : 7 ^ (Nat.log 7 n + 1) ≤ 7 ^ k := Nat.pow_le_pow_right (by decide) hk_gt
        have hpow_mul : 7 ^ k ≤ 5 * 7 ^ k := Nat.le_mul_of_pos_left _ (by decide)
        have hlt_pow : n < 7 ^ (Nat.log 7 n + 1) := Nat.lt_pow_succ_log_self (by decide) n
        omega
      have h6_le : 7 ^ k * 6 ≤ n := by
        rcases Nat.lt_or_eq_of_le hk_le with hk_lt | rfl
        · have hk1 : k + 1 ≤ Nat.log 7 n := hk_lt
          calc
            7 ^ k * 6 ≤ 7 ^ k * 7 := Nat.mul_le_mul_left _ (by decide)
            _ = 7 ^ (k + 1) := (pow_succ 7 k).symm
            _ ≤ 7 ^ Nat.log 7 n := Nat.pow_le_pow_right (by decide) hk1
            _ ≤ n := Nat.pow_log_le_self 7 hn_pos.ne'
        · have h7pos : 0 < 7 ^ Nat.log 7 n := pow_pos (by decide) _
          have h5_div : 5 ≤ n / 7 ^ Nat.log 7 n :=
            (Nat.le_div_iff_mul_le h7pos).mpr hmn
          have h6_div : 6 ≤ n / 7 ^ Nat.log 7 n := by
            rcases hn_div with hlt5 | hge6
            · omega
            · exact hge6
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le h7pos).mp h6_div
      rw [mul_comm]
      exact hp_eq ▸ lemma_irreplaceable_for_all (isIrreplaceable_seven_6_5 hcard) k
        (by simpa [hp_eq] using h6_le)
    · rw [mul_comm]
      exact hp_eq ▸ lemma_irreplaceable_for_all (isIrreplaceable_seven_6_6 hcard) k
        (by simpa [hp_eq, mul_comm] using hmn)

/-- Minimality over a 7-element field (`cor:p=3,5,7`), logarithmic version: when
`Real.logb 7 n - ⌊Real.logb 7 n⌋ < Real.logb 7 5` or
`Real.logb 7 6 ≤ Real.logb 7 n - ⌊Real.logb 7 n⌋`, the separating set
`{s_m^{(n)} | m ∈ sepEsymmIndices F n}` is minimal with respect to inclusion. -/
theorem cor_minimality_card_seven (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 7)
    {n : ℕ}
    (hn : Real.logb 7 n - ⌊Real.logb 7 n⌋ < Real.logb 7 5 ∨
      Real.logb 7 6 ≤ Real.logb 7 n - ⌊Real.logb 7 n⌋) :
    MvPolynomial.IsSymmMinimalSeparating (Fin n) F
      ((fun m ↦ MvPolynomial.esymm (Fin n) F m) '' sepEsymmIndices F n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact cor_minimality_card_seven_nat F hcard (Or.inl rfl)
  · refine cor_minimality_card_seven_nat F hcard (Or.inr ?_)
    let k₀ : ℕ := Nat.log 7 n
    have hfloor_int : ⌊Real.logb 7 (n : ℝ)⌋ = (k₀ : ℤ) := by
      have h1 := Real.floor_logb_natCast (b := 7) (r := (n : ℝ)) (Nat.cast_nonneg n)
      rw [Nat.cast_ofNat] at h1
      rw [h1, Int.log_natCast]
    have hfloor : (⌊Real.logb 7 (n : ℝ)⌋ : ℝ) = (k₀ : ℝ) := by
      exact_mod_cast hfloor_int
    have h7_gt : (1 : ℝ) < 7 := by norm_num
    have h7_pow_ne : (7 : ℝ) ^ k₀ ≠ 0 := pow_ne_zero _ (by norm_num)
    have h7_pow_pos : (0 : ℝ) < 7 ^ k₀ := pow_pos (by norm_num) _
    have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have h7_nat_pos : 0 < 7 ^ k₀ := pow_pos (by decide) _
    rcases hn with hlt | hge
    · left
      rw [hfloor, sub_lt_iff_lt_add'] at hlt
      have hrhs : (k₀ : ℝ) + Real.logb 7 5 = Real.logb 7 ((7 : ℝ) ^ k₀ * 5) := by
        rw [Real.logb_mul h7_pow_ne (by norm_num), Real.logb_pow,
          Real.logb_self_eq_one h7_gt, mul_one]
      rw [hrhs, Real.logb_lt_logb_iff h7_gt hn_real_pos (by positivity)] at hlt
      have hnat : n < 5 * 7 ^ k₀ := by
        have hlt' : (n : ℝ) < ((5 * 7 ^ k₀ : ℕ) : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_lt.mp hlt'
      exact (Nat.div_lt_iff_lt_mul h7_nat_pos).mpr hnat
    · right
      rw [hfloor, le_sub_iff_add_le'] at hge
      have hlhs : (k₀ : ℝ) + Real.logb 7 6 = Real.logb 7 ((7 : ℝ) ^ k₀ * 6) := by
        rw [Real.logb_mul h7_pow_ne (by norm_num), Real.logb_pow,
          Real.logb_self_eq_one h7_gt, mul_one]
      rw [hlhs, Real.logb_le_logb h7_gt (by positivity) hn_real_pos] at hge
      have hnat : 6 * 7 ^ k₀ ≤ n := by
        have hge' : ((6 * 7 ^ k₀ : ℕ) : ℝ) ≤ (n : ℝ) := by
          push_cast
          linarith
        exact Nat.cast_le.mp hge'
      exact (Nat.le_div_iff_mul_le h7_nat_pos).mpr hnat

/-- Minimality of `{s_1^{(5)}, s_2^{(5)}, s_3^{(5)}, s_4^{(5)}}` over any 7-element field
(`cor:p=3,5,7`). -/
theorem cor_minimality_seven_five (F : Type*) [Field F] [Finite F] (hcard : Nat.card F = 7) :
    MvPolynomial.IsSymmMinimalSeparating (Fin 5) F
      ((fun m ↦ MvPolynomial.esymm (Fin 5) F m) '' Set.Icc 1 4) := by
  refine isSymmMinimalSeparating_image_esymm_of_irreplaceable
    (fun m hm ↦ ⟨hm.1, hm.2.trans (by decide)⟩) (subsec_p7_separating F hcard) (fun m hm ↦ ?_)
  simp only [Set.mem_Icc] at hm
  have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
  rcases hm_cases with rfl | rfl | rfl | rfl
  · exact cor_overfield (F := F) (K := F) (isIrreplaceable_seven_1_1 hcard) (by decide)
  · exact cor_overfield (F := F) (K := F) (isIrreplaceable_seven_2_2 hcard) (by decide)
  · exact cor_overfield (F := F) (K := F) (isIrreplaceable_seven_3_3 hcard) (by decide)
  · exact cor_overfield (F := F) (K := F) (isIrreplaceable_seven_4_4 hcard) (by decide)

end SmallFieldMinimality

end Papers.arxiv_2211_08124
