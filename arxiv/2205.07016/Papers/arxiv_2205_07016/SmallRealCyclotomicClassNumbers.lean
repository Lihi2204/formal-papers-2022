module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, "A note on class number of
   certain real cyclotomic field", arXiv:2205.07016 (v1), https://arxiv.org/abs/2205.07016.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber

import Papers.arxiv_2205_07016.CyclotomicClassNumberTools
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Small Real Cyclotomic Class Numbers (`m = 12, 28`)

This module proves in Lean with standard Lean axioms the concrete maximal real cyclotomic
class-number computations `h₁₂⁺ = 1` and `h₂₈⁺ = 1` used as counterexamples in Om Prakash,
*"A note on the class number of certain real cyclotomic fields"* (`arXiv:2205.07016v1`):

- `classNumber_realCyclotomic_twelve`: `h₁₂⁺ = 1` via discriminant bound
  `|Δ(ℚ(ζ₁₂)⁺)| ≤ 12 ≤ 15`.
- `classNumber_realCyclotomic_twentyEight`: `h₂₈⁺ = 1` via Minkowski's bound (`≤ 33 / 2`) and
  subfield inertia bounds at levels `7` and `28`.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IsDedekindDomain NumberField TauCeti
open TauCeti.NumberField
  (isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen)
open scoped NumberField

/-- The class number of `ℚ(ζ₁₂)⁺` is `1`. -/
theorem classNumber_realCyclotomic_twelve :
    NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField 12 ℚ)) = 1 := by
  let F := CyclotomicField 12 ℚ
  let K := NumberField.maximalRealSubfield F
  have : IsCyclotomicExtension {12} ℚ F := CyclotomicField.isCyclotomicExtension 12 ℚ
  have hfin : Module.finrank ℚ K = 2 := by
    rw [finrank_maximalReal_cyclotomic 12 (by decide)]
    decide
  have hrc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    nrComplexPlaces_maximalReal_cyclotomic 12
  have hdiscF : (NumberField.discr F).natAbs = 144 := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr 12 F]
    have hpf : (12 : ℕ).primeFactors = {2, 3} := by
      rw [show (12 : ℕ) = 2 ^ 2 * 3 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow _ (by norm_num),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors]
      rfl
    have htot : Nat.totient 12 = 4 := by decide
    rw [hpf, htot, Finset.prod_pair (by decide)]
    norm_num
  have hsq : (NumberField.discr K).natAbs ^ 2 ≤ 12 ^ 2 := by
    have h := natAbs_discr_maximalReal_cyclotomic_sq_le 12 (by decide)
    rw [hdiscF] at h
    exact h.trans (by norm_num)
  have hdiscK : (NumberField.discr K).natAbs ≤ 15 := by
    have hle12 : (NumberField.discr K).natAbs ≤ 12 :=
      le_of_pow_le_pow_left₀ (by decide) (by positivity) hsq
    omega
  have hpid : IsPrincipalIdealRing (𝓞 K) :=
    isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
      hfin hrc hdiscK
  exact NumberField.classNumber_eq_one_iff.mpr hpid

/-- The class number of `ℚ(ζ₂₈)⁺` is `1`. -/
theorem classNumber_realCyclotomic_twentyEight :
    NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField 28 ℚ)) = 1 := by
  let F := CyclotomicField 28 ℚ
  let K := NumberField.maximalRealSubfield F
  have : IsCyclotomicExtension {28} ℚ F := CyclotomicField.isCyclotomicExtension 28 ℚ
  have hfin : Module.finrank ℚ K = 6 := by
    rw [finrank_maximalReal_cyclotomic 28 (by decide)]
    decide
  have hrc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    nrComplexPlaces_maximalReal_cyclotomic 28
  have hdiscF : (NumberField.discr F).natAbs = 1075648 ^ 2 := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr 28 F]
    have hpf : (28 : ℕ).primeFactors = {2, 7} := by
      rw [show (28 : ℕ) = 2 ^ 2 * 7 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow _ (by norm_num),
        Nat.prime_two.primeFactors, (by decide : Nat.Prime 7).primeFactors]
      rfl
    have htot : Nat.totient 28 = 12 := by decide
    rw [hpf, htot, Finset.prod_pair (by decide)]
    norm_num
  have hdiscK : (NumberField.discr K).natAbs ≤ 1075648 := by
    have h := natAbs_discr_maximalReal_cyclotomic_sq_le 28 (by decide)
    rw [hdiscF] at h
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h
  have hB : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |NumberField.discr K|) ≤ 33 / 2 := by
    rw [hfin, hrc, ← Int.cast_abs]
    have hsqrt : Real.sqrt ((|NumberField.discr K| : ℤ) : ℝ) ≤ Real.sqrt (1075648 : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [← Nat.cast_natAbs]
      exact_mod_cast hdiscK
    have hprod : (Nat.factorial 6 : ℝ) / (6 : ℝ) ^ 6 *
        Real.sqrt ((|NumberField.discr K| : ℤ) : ℝ) ≤
        (5 : ℝ) / 324 * Real.sqrt (1075648 : ℝ) := by
      have hfac : (Nat.factorial 6 : ℝ) / (6 : ℝ) ^ 6 = 5 / 324 := by
        norm_num [Nat.factorial]
      rw [hfac]
      exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)
    have hnum : (5 : ℝ) / 324 * Real.sqrt (1075648 : ℝ) ≤ 33 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 324), ← Real.sqrt_mul (by norm_num),
        Real.sqrt_le_left (by norm_num)]
      norm_num
    simpa using hprod.trans hnum
  refine classNumber_eq_one_of_forall_norm_le (L := K) hB fun v hvb ↦ ?_
  have hvn : Ideal.absNorm v.asIdeal ≤ 16 := by
    have hvb' : (Ideal.absNorm v.asIdeal : ℝ) < 17 := lt_of_le_of_lt hvb (by norm_num)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hvb')
  obtain ⟨hp_prime, hover, -, -, hle, -⟩ := prime_under_int_spec v
  set p := Ideal.absNorm (v.asIdeal.under ℤ)
  have hp_le : p ≤ 16 := le_trans hle hvn
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 28 ℚ F) 28 :=
    IsCyclotomicExtension.zeta_spec 28 ℚ F
  let ζ : F := IsCyclotomicExtension.zeta 28 ℚ F
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (by decide)
  have hζ_inv_int : IsIntegral ℤ ζ⁻¹ := by
    have h27 : ζ⁻¹ = ζ ^ 27 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])).symm
    rw [h27]
    exact hζ_int.pow 27
  have hζ14 : ζ ^ 14 = -1 := by
    have hne1 : ζ ^ 14 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hmul : (ζ ^ 14 - 1) * (ζ ^ 14 + 1) = 0 := by
      have : (ζ ^ 14 - 1) * (ζ ^ 14 + 1) = ζ ^ 28 - 1 := by ring
      rw [this, hζ.pow_eq_one, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact eq_neg_of_add_eq_zero_left h
  have hζ7_sum : 1 + ζ ^ 4 + ζ ^ 8 + ζ ^ 12 + ζ ^ 16 + ζ ^ 20 + ζ ^ 24 = 0 := by
    have hne1 : ζ ^ 4 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hmul : (ζ ^ 4 - 1) * (1 + ζ ^ 4 + ζ ^ 8 + ζ ^ 12 + ζ ^ 16 + ζ ^ 20 + ζ ^ 24) = 0 := by
      have : (ζ ^ 4 - 1) * (1 + ζ ^ 4 + ζ ^ 8 + ζ ^ 12 + ζ ^ 16 + ζ ^ 20 + ζ ^ 24) =
          ζ ^ 28 - 1 := by ring
      rw [this, hζ.pow_eq_one, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hζ7_alt : 1 - ζ ^ 2 + ζ ^ 4 - ζ ^ 6 + ζ ^ 8 - ζ ^ 10 + ζ ^ 12 = 0 := by
    have h16 : ζ ^ 16 = - ζ ^ 2 := by rw [show ζ ^ 16 = ζ ^ 14 * ζ ^ 2 by ring, hζ14]; ring
    have h20 : ζ ^ 20 = - ζ ^ 6 := by rw [show ζ ^ 20 = ζ ^ 14 * ζ ^ 6 by ring, hζ14]; ring
    have h24 : ζ ^ 24 = - ζ ^ 10 := by rw [show ζ ^ 24 = ζ ^ 14 * ζ ^ 10 by ring, hζ14]; ring
    rw [h16, h20, h24] at hζ7_sum
    linear_combination hζ7_sum
  have hζ_nz : ζ ≠ 0 := hζ.ne_zero (by decide)
  have hmul_inv : ζ * ζ⁻¹ = 1 := mul_inv_cancel₀ hζ_nz
  have hint_comb : ∀ k : ℕ, IsIntegral ℤ (ζ ^ k + (ζ ^ k)⁻¹) := fun k ↦
    (hζ_int.pow k).add (by rw [← inv_pow]; exact hζ_inv_int.pow k)
  by_cases hp2 : p = 2
  · have hover2 : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [hp2] using hover
    have hnorm8 : 2 ^ 3 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 7) (m := 28) (p := 2) (r := 3)
        (by decide) (by decide) (by decide) Nat.prime_two (by decide) ?_ v hover2
      intro k hk1 hk2
      interval_cases k <;> decide
    let x_val : F := 1 + (ζ + ζ⁻¹) + (ζ ^ 2 + (ζ ^ 2)⁻¹) + (ζ ^ 3 + (ζ ^ 3)⁻¹)
    let u_val : F := 6 + 3 * (ζ + ζ⁻¹) + 2 * (ζ ^ 3 + (ζ ^ 3)⁻¹) + 4 * (ζ ^ 4 + (ζ ^ 4)⁻¹) +
      (ζ ^ 5 + (ζ ^ 5)⁻¹) - 2 * (ζ ^ 6 + (ζ ^ 6)⁻¹)
    let u_inv_val : F := 2 - (ζ + ζ⁻¹)
    have hx_real : x_val ∈ K :=
      add_mem (add_mem (add_mem (one_mem K)
        (by simpa using mem_maximalRealSubfield_add_inv ζ hζ 1))
        (mem_maximalRealSubfield_add_inv ζ hζ 2))
        (mem_maximalRealSubfield_add_inv ζ hζ 3)
    have hu_real : u_val ∈ K :=
      sub_mem (add_mem (add_mem (add_mem (add_mem (natCast_mem K 6)
        (mul_mem (natCast_mem K 3) (by simpa using mem_maximalRealSubfield_add_inv ζ hζ 1)))
        (mul_mem (natCast_mem K 2) (mem_maximalRealSubfield_add_inv ζ hζ 3)))
        (mul_mem (natCast_mem K 4) (mem_maximalRealSubfield_add_inv ζ hζ 4)))
        (mem_maximalRealSubfield_add_inv ζ hζ 5))
        (mul_mem (natCast_mem K 2) (mem_maximalRealSubfield_add_inv ζ hζ 6))
    have hu_inv_real : u_inv_val ∈ K :=
      sub_mem (natCast_mem K 2) (by simpa using mem_maximalRealSubfield_add_inv ζ hζ 1)
    have hx_int : IsIntegral ℤ x_val :=
      ((isIntegral_one.add (by simpa using hint_comb 1)).add (hint_comb 2)).add (hint_comb 3)
    have hu_int : IsIntegral ℤ u_val :=
      ((((IsIntegral.add (isIntegral_natCast 6)
        (IsIntegral.mul (isIntegral_natCast 3) (by simpa using hint_comb 1))).add
        (IsIntegral.mul (isIntegral_natCast 2) (hint_comb 3))).add
        (IsIntegral.mul (isIntegral_natCast 4) (hint_comb 4))).add
        (hint_comb 5)).sub
        (IsIntegral.mul (isIntegral_natCast 2) (hint_comb 6))
    have hu_inv_int : IsIntegral ℤ u_inv_val :=
      IsIntegral.sub (isIntegral_natCast 2) (by simpa using hint_comb 1)
    let x := realCyclotomicElement x_val hx_real hx_int
    let u := realCyclotomicElement u_val hu_real hu_int
    let u_inv := realCyclotomicElement u_inv_val hu_inv_real hu_inv_int
    have hinv_powers :
        (ζ ^ 2)⁻¹ = - ζ ^ 12 ∧ (ζ ^ 3)⁻¹ = - ζ ^ 11 ∧ (ζ ^ 4)⁻¹ = ζ ^ 24 ∧
        (ζ ^ 5)⁻¹ = - ζ ^ 9 ∧ (ζ ^ 6)⁻¹ = - ζ ^ 8 := by
      refine ⟨(eq_inv_of_mul_eq_one_left ?_).symm, (eq_inv_of_mul_eq_one_left ?_).symm,
        (eq_inv_of_mul_eq_one_left ?_).symm, (eq_inv_of_mul_eq_one_left ?_).symm,
        (eq_inv_of_mul_eq_one_left ?_).symm⟩
      · calc (- ζ ^ 12) * ζ ^ 2 = - ζ ^ 14 := by ring
          _ = 1 := by rw [hζ14, neg_neg]
      · calc (- ζ ^ 11) * ζ ^ 3 = - ζ ^ 14 := by ring
          _ = 1 := by rw [hζ14, neg_neg]
      · calc ζ ^ 24 * ζ ^ 4 = ζ ^ 28 := by ring
          _ = 1 := hζ.pow_eq_one
      · calc (- ζ ^ 9) * ζ ^ 5 = - ζ ^ 14 := by ring
          _ = 1 := by rw [hζ14, neg_neg]
      · calc (- ζ ^ 8) * ζ ^ 6 = - ζ ^ 14 := by ring
          _ = 1 := by rw [hζ14, neg_neg]
    have hx_sq_val : x_val ^ 2 = (2 : F) * u_val := by
      have h1 : ζ⁻¹ = - ζ ^ 13 := (eq_inv_of_mul_eq_one_left (by
        calc (- ζ ^ 13) * ζ = - ζ ^ 14 := by ring
          _ = 1 := by rw [hζ14, neg_neg])).symm
      rcases hinv_powers with ⟨h2, h3, h4, h5, h6⟩
      dsimp only [x_val, u_val]
      rw [h1, h2, h3, h4, h5, h6]
      linear_combination (-5) * hζ7_alt +
        (ζ ^ 12 + 2 * ζ ^ 11 - 5 * ζ ^ 10 + 2 * ζ ^ 9 + ζ ^ 8 - 2 * ζ ^ 2 - 4 * ζ - 6) * hζ14
    have hu_inv_val : u_val * u_inv_val = 1 := by
      have htel : (ζ - 1) * x_val = ζ ^ 4 - (ζ ^ 3)⁻¹ := by
        dsimp only [x_val]
        simp_rw [← inv_pow]
        linear_combination (1 + ζ⁻¹ + ζ⁻¹ ^ 2) * hmul_inv
      have hfac : u_inv_val * x_val ^ 2 = 2 := by
        have h7 : ζ ^ 7 + (ζ ^ 7)⁻¹ = 0 := by
          have hinv7 : (ζ ^ 7)⁻¹ = - ζ ^ 7 := (eq_inv_of_mul_eq_one_left (by
            calc (- ζ ^ 7) * ζ ^ 7 = - ζ ^ 14 := by ring
              _ = 1 := by rw [hζ14, neg_neg])).symm
          rw [hinv7, add_neg_cancel]
        have hsub : u_inv_val = - ζ⁻¹ * (ζ - 1) ^ 2 := by
          dsimp only [u_inv_val]
          linear_combination (ζ - 2) * hmul_inv
        rw [hsub, mul_assoc, ← mul_pow, htel]
        have hinv3 : (ζ ^ 3)⁻¹ * ζ ^ 3 = 1 := inv_mul_cancel₀ (pow_ne_zero 3 hζ_nz)
        have hinv7 : ζ⁻¹ * (ζ ^ 3)⁻¹ ^ 2 = (ζ ^ 7)⁻¹ := by
          refine eq_inv_of_mul_eq_one_left ?_
          calc (ζ⁻¹ * ((ζ ^ 3)⁻¹) ^ 2) * ζ ^ 7
              = (ζ * ζ⁻¹) * ((ζ ^ 3)⁻¹ * ζ ^ 3) ^ 2 := by ring
            _ = 1 := by rw [hmul_inv, hinv3, one_pow, mul_one]
        calc - ζ⁻¹ * (ζ ^ 4 - (ζ ^ 3)⁻¹) ^ 2
            = - (ζ⁻¹ * ζ ^ 8) + 2 * (ζ⁻¹ * ζ ^ 4 * (ζ ^ 3)⁻¹) - ζ⁻¹ * ((ζ ^ 3)⁻¹) ^ 2 := by ring
          _ = - ζ ^ 7 + 2 - (ζ ^ 7)⁻¹ := by
              rw [show ζ⁻¹ * ζ ^ 8 = (ζ * ζ⁻¹) * ζ ^ 7 by ring, hmul_inv, one_mul,
                show ζ⁻¹ * ζ ^ 4 * (ζ ^ 3)⁻¹ = (ζ * ζ⁻¹) * ((ζ ^ 3)⁻¹ * ζ ^ 3) by ring,
                hmul_inv, hinv3, mul_one, mul_one, hinv7]
          _ = 2 - (ζ ^ 7 + (ζ ^ 7)⁻¹) := by ring
          _ = 2 := by rw [h7, sub_zero]
      have h2mul : (2 : F) * (u_val * u_inv_val) = (2 : F) * 1 := by
        calc (2 : F) * (u_val * u_inv_val)
            = u_inv_val * ((2 : F) * u_val) := by ring
          _ = u_inv_val * x_val ^ 2 := by rw [hx_sq_val]
          _ = 2 := hfac
          _ = (2 : F) * 1 := by ring
      exact mul_left_cancel₀ two_ne_zero h2mul
    have hx_sq : x ^ 2 = (2 : 𝓞 K) * u := by
      refine realCyclotomicToAmbient_injective F ?_
      dsimp only [x, u]
      simp only [map_pow, map_mul, map_ofNat, realCyclotomicToAmbient_element]
      exact hx_sq_val
    have huv : u * u_inv = 1 := by
      refine realCyclotomicToAmbient_injective F ?_
      dsimp only [u, u_inv]
      simp only [map_mul, map_one, realCyclotomicToAmbient_element]
      exact hu_inv_val
    exact classGroupMk_eq_one_of_pow_eq_natCast_mul_unit
      Nat.prime_two (by decide) (by rw [hfin]) huv hx_sq v hover2 hnorm8
  by_cases hp7 : p = 7
  · have hover7 : v.asIdeal.LiesOver (Ideal.span {(7 : ℤ)}) := by simpa [hp7] using hover
    have hnorm7 : 7 ^ 1 ≤ Ideal.absNorm v.asIdeal := by
      simpa [hp7] using hle
    let x_val : F := ζ + ζ⁻¹
    let u_val : F := 5 + 3 * (ζ ^ 4 + (ζ ^ 4)⁻¹) + 2 * (ζ ^ 8 + (ζ ^ 8)⁻¹)
    let u_inv_val : F := 2 - 4 * (ζ ^ 4 + (ζ ^ 4)⁻¹) - 7 * (ζ ^ 8 + (ζ ^ 8)⁻¹)
    have hx_real : x_val ∈ K := by simpa using mem_maximalRealSubfield_add_inv ζ hζ 1
    have hu_real : u_val ∈ K :=
      add_mem (add_mem (natCast_mem K 5)
        (mul_mem (natCast_mem K 3) (mem_maximalRealSubfield_add_inv ζ hζ 4)))
        (mul_mem (natCast_mem K 2) (mem_maximalRealSubfield_add_inv ζ hζ 8))
    have hu_inv_real : u_inv_val ∈ K :=
      sub_mem (sub_mem (natCast_mem K 2)
        (mul_mem (natCast_mem K 4) (mem_maximalRealSubfield_add_inv ζ hζ 4)))
        (mul_mem (natCast_mem K 7) (mem_maximalRealSubfield_add_inv ζ hζ 8))
    have hx_int : IsIntegral ℤ x_val := by simpa using hint_comb 1
    have hu_int : IsIntegral ℤ u_val :=
      (IsIntegral.add (isIntegral_natCast 5)
        (IsIntegral.mul (isIntegral_natCast 3) (hint_comb 4))).add
        (IsIntegral.mul (isIntegral_natCast 2) (hint_comb 8))
    have hu_inv_int : IsIntegral ℤ u_inv_val :=
      (IsIntegral.sub (isIntegral_natCast 2)
        (IsIntegral.mul (isIntegral_natCast 4) (hint_comb 4))).sub
        (IsIntegral.mul (isIntegral_natCast 7) (hint_comb 8))
    let x := realCyclotomicElement x_val hx_real hx_int
    let u := realCyclotomicElement u_val hu_real hu_int
    let u_inv := realCyclotomicElement u_inv_val hu_inv_real hu_inv_int
    let ω : F := ζ ^ 4
    have hω7 : ω ^ 7 = 1 := by rw [show ω ^ 7 = ζ ^ 28 by dsimp [ω]; ring, hζ.pow_eq_one]
    have hω_sum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 + ω ^ 5 + ω ^ 6 = 0 := by
      dsimp only [ω]
      linear_combination hζ7_sum
    have hω_inv1 : (ζ ^ 4)⁻¹ = ω ^ 6 := (eq_inv_of_mul_eq_one_left (by
      calc ω ^ 6 * ζ ^ 4 = ω ^ 7 := by dsimp [ω]; ring
        _ = 1 := hω7)).symm
    have hω_inv2 : (ζ ^ 8)⁻¹ = ω ^ 5 := (eq_inv_of_mul_eq_one_left (by
      calc ω ^ 5 * ζ ^ 8 = ω ^ 7 := by dsimp [ω]; ring
        _ = 1 := hω7)).symm
    let a : F := ω + ω ^ 6
    let b : F := ω ^ 2 + ω ^ 5
    let c : F := ω ^ 3 + ω ^ 4
    have habc : a + b + c = -1 := by
      dsimp only [a, b, c]
      linear_combination hω_sum
    have ha_sq : a ^ 2 = 2 + b := by
      dsimp only [a, b]
      have hω12 : ω ^ 12 = ω ^ 5 := by rw [show ω ^ 12 = ω ^ 7 * ω ^ 5 by ring, hω7, one_mul]
      linear_combination 2 * hω7 + hω12
    have hb_sq : b ^ 2 = 1 - a - b := by
      have hbc : b ^ 2 = 2 + c := by
        dsimp only [b, c]
        have hω10 : ω ^ 10 = ω ^ 3 := by rw [show ω ^ 10 = ω ^ 7 * ω ^ 3 by ring, hω7, one_mul]
        linear_combination 2 * hω7 + hω10
      linear_combination hbc + habc
    have hab : a * b = -1 - b := by
      have hab' : a * b = a + c := by
        dsimp only [a, b, c]
        have hω8 : ω ^ 8 = ω := by rw [show ω ^ 8 = ω ^ 7 * ω by ring, hω7, one_mul]
        have hω11 : ω ^ 11 = ω ^ 4 := by rw [show ω ^ 11 = ω ^ 7 * ω ^ 4 by ring, hω7, one_mul]
        linear_combination hω8 + hω11
      linear_combination hab' + habc
    have hx_sq_ab : x_val ^ 2 = 3 + a + b := by
      have hinv2 : (ζ ^ 2)⁻¹ = - ω ^ 3 := (eq_inv_of_mul_eq_one_left (by
        calc (- ω ^ 3) * ζ ^ 2 = - ζ ^ 14 := by dsimp [ω]; ring
          _ = 1 := by rw [hζ14, neg_neg])).symm
      have hζ2_eq : ζ ^ 2 = - ω ^ 4 := by
        have h16 : ζ ^ 16 = ω ^ 4 := by dsimp [ω]; ring
        rw [← h16]
        calc ζ ^ 2 = - (ζ ^ 14 * ζ ^ 2) := by rw [hζ14]; ring
          _ = - ζ ^ 16 := by ring
      have hsq : x_val ^ 2 = ζ ^ 2 + 2 + (ζ ^ 2)⁻¹ := by
        dsimp only [x_val]
        have hinv2' : (ζ⁻¹) ^ 2 = (ζ ^ 2)⁻¹ := inv_pow ζ 2
        calc (ζ + ζ⁻¹) ^ 2 = ζ ^ 2 + 2 * (ζ * ζ⁻¹) + (ζ⁻¹) ^ 2 := by ring
          _ = ζ ^ 2 + 2 + (ζ ^ 2)⁻¹ := by rw [hmul_inv, hinv2']; ring
      rw [hsq, hinv2, hζ2_eq]
      have h3c : 2 - ω ^ 4 - ω ^ 3 = 3 + a + b := by
        linear_combination -habc
      linear_combination h3c
    have hu_ab : u_val = 5 + 3 * a + 2 * b := by
      dsimp only [u_val, a, b]
      rw [hω_inv1, hω_inv2]
      dsimp only [ω]
      ring
    have hu_inv_ab : u_inv_val = 2 - 4 * a - 7 * b := by
      dsimp only [u_inv_val, a, b]
      rw [hω_inv1, hω_inv2]
      dsimp only [ω]
      ring
    have hx_pow_val : x_val ^ 6 = (7 : F) * u_val := by
      have hsq2 : (3 + a + b) ^ 2 = 10 + 5 * a + 4 * b := by
        linear_combination ha_sq + 2 * hab + hb_sq
      have hcube : (3 + a + b) ^ 3 = 7 * (5 + 3 * a + 2 * b) := by
        calc (3 + a + b) ^ 3 = (3 + a + b) ^ 2 * (3 + a + b) := by ring
          _ = (10 + 5 * a + 4 * b) * (3 + a + b) := by rw [hsq2]
          _ = 7 * (5 + 3 * a + 2 * b) := by
              linear_combination 5 * ha_sq + 9 * hab + 4 * hb_sq
      calc x_val ^ 6 = (x_val ^ 2) ^ 3 := by ring
        _ = (3 + a + b) ^ 3 := by rw [hx_sq_ab]
        _ = 7 * (5 + 3 * a + 2 * b) := hcube
        _ = (7 : F) * u_val := by rw [hu_ab]
    have hu_inv_val : u_val * u_inv_val = 1 := by
      rw [hu_ab, hu_inv_ab]
      linear_combination (-12) * ha_sq + (-29) * hab + (-14) * hb_sq
    have hx_pow : x ^ 6 = (7 : 𝓞 K) * u := by
      refine realCyclotomicToAmbient_injective F ?_
      dsimp only [x, u]
      simp only [map_pow, map_mul, map_ofNat, realCyclotomicToAmbient_element]
      exact hx_pow_val
    have huv : u * u_inv = 1 := by
      refine realCyclotomicToAmbient_injective F ?_
      dsimp only [u, u_inv]
      simp only [map_mul, map_one, realCyclotomicToAmbient_element]
      exact hu_inv_val
    exact classGroupMk_eq_one_of_pow_eq_natCast_mul_unit
      (by decide) (by decide) (by rw [hfin]) huv hx_pow v hover7 hnorm7
  by_cases hp3 : p = 3
  · exfalso
    have hover3 : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by simpa [hp3] using hover
    have hnorm27 : 3 ^ 3 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 28) (m := 28) (p := 3) (r := 3)
        (by decide) (by decide) dvd_rfl Nat.prime_three (by decide) ?_ v hover3
      intro k hk1 hk2
      interval_cases k <;> decide
    have h27 : 27 ≤ Ideal.absNorm v.asIdeal := by simpa using hnorm27
    omega
  · exfalso
    have hp5 : 5 ≤ p := by
      have := hp_prime.two_le
      have hne4 : p ≠ 4 := fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      omega
    have hcop28 : p.Coprime 28 := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      have hdvd' : p ∣ 2 ^ 2 * 7 := by simpa using hdvd
      rcases hp_prime.dvd_mul.mp hdvd' with h2 | h7
      · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
          (hp_prime.dvd_of_dvd_pow h2))
      · exact hp7 ((Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp h7)
    have hnorm_sq : p ^ 2 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 28) (m := 28) (p := p) (r := 2)
        (by decide) (by decide) dvd_rfl hp_prime hcop28 ?_ v hover
      intro k hk1 hk2
      have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [pow_one]
      constructor
      · intro h1
        have hdvd : ((28 : ℕ) : ℤ) ∣ (p : ℤ) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr h1
        rcases hdvd with ⟨q, hq⟩
        omega
      · intro h1
        have hdvd : ((28 : ℕ) : ℤ) ∣ (p : ℤ) + 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact add_eq_zero_iff_eq_neg.mpr h1
        rcases hdvd with ⟨q, hq⟩
        omega
    have h25 : 25 ≤ Ideal.absNorm v.asIdeal := (by nlinarith : 25 ≤ p ^ 2).trans hnorm_sq
    omega

end Papers.arxiv_2205_07016
