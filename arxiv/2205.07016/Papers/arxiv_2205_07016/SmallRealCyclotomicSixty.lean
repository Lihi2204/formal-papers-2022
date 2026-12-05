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
import TauCeti.RingTheory.ClassGroup.Basic

/-!
# Real Cyclotomic Class Number `h₆₀⁺ = 1`

This module proves in Lean with standard Lean axioms that the maximal real subfield
`ℚ(ζ₆₀)⁺` has class number `1`, used as a counterexample witness in Om Prakash, *"A note on the
class number of certain real cyclotomic fields"* (`arXiv:2205.07016v1`):

## Main declarations

- `Papers.«arxiv-2205.07016».classNumber_realCyclotomic_sixty`: `h₆₀⁺ = 1` via Minkowski's bound
  (`≤ 87 / 2`) and subfield inertia bounds at levels `12`, `15`, `20`, and `60`.

## Source correspondence

- `main.tex` (`arXiv:2205.07016v1`):
  - Provides the `d = 15` witness `h₆₀⁺ = 1` refuting `Theorem 1.1(1)` (`main.tex:95`),
    `Lemma \ref{l2}` (`main.tex:112-114`), and `Theorem \ref{t11}` (`main.tex:118-121`).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07016

open IsDedekindDomain NumberField TauCeti
open scoped NumberField

/-- The class number of `ℚ(ζ₆₀)⁺` is `1`. -/
theorem classNumber_realCyclotomic_sixty :
    NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField 60 ℚ)) = 1 := by
  let F := CyclotomicField 60 ℚ
  let K := NumberField.maximalRealSubfield F
  have : IsCyclotomicExtension {60} ℚ F := CyclotomicField.isCyclotomicExtension 60 ℚ
  have hfin : Module.finrank ℚ K = 8 := by
    rw [finrank_maximalReal_cyclotomic 60 (by decide)]
    decide
  have hrc : NumberField.InfinitePlace.nrComplexPlaces K = 0 :=
    nrComplexPlaces_maximalReal_cyclotomic 60
  have hdiscF : (NumberField.discr F).natAbs = (18000 ^ 2) ^ 2 := by
    rw [IsCyclotomicExtension.Rat.natAbs_discr 60 F]
    have hpf : (60 : ℕ).primeFactors = {2, 3, 5} := by
      rw [show (60 : ℕ) = 2 ^ 2 * 3 * 5 by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_pow _ (by norm_num),
        Nat.prime_two.primeFactors, Nat.prime_three.primeFactors, Nat.prime_five.primeFactors]
      rfl
    have htot : Nat.totient 60 = 16 := by decide
    rw [hpf, htot]
    have hprod : ∏ p ∈ ({2, 3, 5} : Finset ℕ), p ^ (16 / (p - 1)) =
        2 ^ (16 / (2 - 1)) * (3 ^ (16 / (3 - 1)) * 5 ^ (16 / (5 - 1))) := by
      rw [Finset.prod_insert (by decide), Finset.prod_pair (by decide)]
    rw [hprod]
    norm_num
  have hdiscK : (NumberField.discr K).natAbs ≤ 18000 ^ 2 := by
    have h := natAbs_discr_maximalReal_cyclotomic_sq_le 60 (by decide)
    rw [hdiscF] at h
    exact le_of_pow_le_pow_left₀ (by decide) (by positivity) h
  have hB : (4 / Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces K *
      ((Nat.factorial (Module.finrank ℚ K) : ℝ) /
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) *
        Real.sqrt |NumberField.discr K|) ≤ 87 / 2 := by
    rw [hfin, hrc, ← Int.cast_abs]
    have hsqrt : Real.sqrt ((|NumberField.discr K| : ℤ) : ℝ) ≤ 18000 := by
      rw [Real.sqrt_le_left (by norm_num)]
      rw [← Nat.cast_natAbs]
      exact_mod_cast hdiscK
    have hprod : (Nat.factorial 8 : ℝ) / (8 : ℝ) ^ 8 *
        Real.sqrt ((|NumberField.discr K| : ℤ) : ℝ) ≤
        (Nat.factorial 8 : ℝ) / (8 : ℝ) ^ 8 * 18000 :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    rw [pow_zero, one_mul]
    linarith [hprod, show (Nat.factorial 8 : ℝ) / (8 : ℝ) ^ 8 * 18000 ≤ 87 / 2 by
      norm_num [Nat.factorial]]
  refine classNumber_eq_one_of_forall_norm_le (L := K) hB fun v hvb ↦ ?_
  have hvn : Ideal.absNorm v.asIdeal ≤ 43 := by
    have hvb' : (Ideal.absNorm v.asIdeal : ℝ) < 44 := lt_of_le_of_lt hvb (by norm_num)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hvb')
  obtain ⟨hp_prime, hover, -, -, hle, -⟩ := prime_under_int_spec v
  set p := Ideal.absNorm (v.asIdeal.under ℤ)
  have hp_le : p ≤ 43 := le_trans hle hvn
  have hζ : IsPrimitiveRoot (IsCyclotomicExtension.zeta 60 ℚ F) 60 :=
    IsCyclotomicExtension.zeta_spec 60 ℚ F
  let ζ : F := IsCyclotomicExtension.zeta 60 ℚ F
  have hζ_int : IsIntegral ℤ ζ := hζ.isIntegral (by decide)
  have hζ_inv_int : IsIntegral ℤ ζ⁻¹ := by
    have h59 : ζ⁻¹ = ζ ^ 59 := (eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ.pow_eq_one])).symm
    rw [h59]
    exact hζ_int.pow 59
  have hζ30 : ζ ^ 30 = -1 := by
    have hne1 : ζ ^ 30 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hmul : (ζ ^ 30 - 1) * (ζ ^ 30 + 1) = 0 := by
      have : (ζ ^ 30 - 1) * (ζ ^ 30 + 1) = ζ ^ 60 - 1 := by ring
      rw [this, hζ.pow_eq_one, sub_self]
    rcases mul_eq_zero.mp hmul with h | h
    · exact absurd (sub_eq_zero.mp h) hne1
    · exact eq_neg_of_add_eq_zero_left h
  have hζ10_rel : ζ ^ 20 - ζ ^ 10 + 1 = 0 := by
    have hne : ζ ^ 10 + 1 ≠ 0 := by
      intro h0
      have hsq : ζ ^ 20 = 1 := by
        have h10 : ζ ^ 10 = -1 := eq_neg_of_add_eq_zero_left h0
        rw [show ζ ^ 20 = (ζ ^ 10) ^ 2 by ring, h10, neg_one_sq]
      exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide) hsq
    have hmul : (ζ ^ 10 + 1) * (ζ ^ 20 - ζ ^ 10 + 1) = 0 := by
      have : (ζ ^ 10 + 1) * (ζ ^ 20 - ζ ^ 10 + 1) = ζ ^ 30 + 1 := by ring
      rw [this, hζ30, neg_add_cancel]
    exact (mul_eq_zero.mp hmul).resolve_left hne
  have hζ5_sum : 1 + ζ ^ 12 + ζ ^ 24 + ζ ^ 36 + ζ ^ 48 = 0 := by
    have hne1 : ζ ^ 12 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
    have hmul : (ζ ^ 12 - 1) * (1 + ζ ^ 12 + ζ ^ 24 + ζ ^ 36 + ζ ^ 48) = 0 := by
      have : (ζ ^ 12 - 1) * (1 + ζ ^ 12 + ζ ^ 24 + ζ ^ 36 + ζ ^ 48) = ζ ^ 60 - 1 := by ring
      rw [this, hζ.pow_eq_one, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne1)
  have hint_comb : ∀ k : ℕ, IsIntegral ℤ (ζ ^ k + (ζ ^ k)⁻¹) := fun k ↦
    (hζ_int.pow k).add (by rw [← inv_pow]; exact hζ_inv_int.pow k)
  by_cases hp2 : p = 2
  · have hover2 : v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [hp2] using hover
    have hnorm16 : 2 ^ 4 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 15) (m := 60) (p := 2) (r := 4)
        (by decide) (by decide) (by decide) Nat.prime_two (by decide) ?_ v hover2
      intro k hk1 hk2
      interval_cases k <;> decide
    let x_val : F := 1 + (ζ ^ 5 + (ζ ^ 5)⁻¹)
    let u_val : F := 2 + (ζ ^ 5 + (ζ ^ 5)⁻¹)
    let u_inv_val : F := 2 - (ζ ^ 5 + (ζ ^ 5)⁻¹)
    have hx_real : x_val ∈ K := add_mem (one_mem K) (mem_maximalRealSubfield_add_inv ζ hζ 5)
    have hu_real : u_val ∈ K :=
      add_mem (natCast_mem K 2) (mem_maximalRealSubfield_add_inv ζ hζ 5)
    have hu_inv_real : u_inv_val ∈ K :=
      sub_mem (natCast_mem K 2) (mem_maximalRealSubfield_add_inv ζ hζ 5)
    have hx_int : IsIntegral ℤ x_val := isIntegral_one.add (hint_comb 5)
    have hu_int : IsIntegral ℤ u_val := (isIntegral_natCast 2).add (hint_comb 5)
    have hu_inv_int : IsIntegral ℤ u_inv_val := (isIntegral_natCast 2).sub (hint_comb 5)
    let x := realCyclotomicElement x_val hx_real hx_int
    let u := realCyclotomicElement u_val hu_real hu_int
    let u_inv := realCyclotomicElement u_inv_val hu_inv_real hu_inv_int
    let s : F := ζ ^ 5 + (ζ ^ 5)⁻¹
    have hs_sq : s ^ 2 = 3 := by
      have hmul5 : ζ ^ 5 * (ζ ^ 5)⁻¹ = 1 :=
        mul_inv_cancel₀ (pow_ne_zero 5 (hζ.ne_zero (by decide)))
      have hinv10 : ((ζ ^ 5)⁻¹) ^ 2 = - ζ ^ 20 := by
        have h1 : (ζ ^ 10)⁻¹ = - ζ ^ 20 := (eq_inv_of_mul_eq_one_left (by
          calc (- ζ ^ 20) * ζ ^ 10 = - ζ ^ 30 := by ring
            _ = 1 := by rw [hζ30, neg_neg])).symm
        calc ((ζ ^ 5)⁻¹) ^ 2 = ((ζ ^ 5) ^ 2)⁻¹ := inv_pow (ζ ^ 5) 2
          _ = (ζ ^ 10)⁻¹ := by rw [← pow_mul]
          _ = - ζ ^ 20 := h1
      calc s ^ 2 = ζ ^ 10 + 2 * (ζ ^ 5 * (ζ ^ 5)⁻¹) + ((ζ ^ 5)⁻¹) ^ 2 := by dsimp [s]; ring
        _ = ζ ^ 10 + 2 - ζ ^ 20 := by rw [hmul5, hinv10]; ring
        _ = 3 := by linear_combination -hζ10_rel
    have hx_sq_val : x_val ^ 2 = (2 : F) * u_val := by
      change (1 + s) ^ 2 = 2 * (2 + s)
      linear_combination hs_sq
    have hu_inv_val : u_val * u_inv_val = 1 := by
      change (2 + s) * (2 - s) = 1
      linear_combination -hs_sq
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
      Nat.prime_two (by decide) (by rw [hfin]) huv hx_sq v hover2 hnorm16
  by_cases hp5 : p = 5
  · have hover5 : v.asIdeal.LiesOver (Ideal.span {(5 : ℤ)}) := by simpa [hp5] using hover
    have hnorm25 : 5 ^ 2 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 12) (m := 60) (p := 5) (r := 2)
        (by decide) (by decide) (by decide) Nat.prime_five (by decide) ?_ v hover5
      intro k hk1 hk2
      interval_cases k
      decide
    let x_val : F := ζ ^ 27 - ζ ^ 3
    let u_val : F := 2 + (ζ ^ 12 + (ζ ^ 12)⁻¹)
    let u_inv_val : F := 1 - (ζ ^ 12 + (ζ ^ 12)⁻¹)
    have hinv27 : (ζ ^ 27)⁻¹ = - ζ ^ 3 := (eq_inv_of_mul_eq_one_left (by
      calc (- ζ ^ 3) * ζ ^ 27 = - ζ ^ 30 := by ring
        _ = 1 := by rw [hζ30, neg_neg])).symm
    have hx_eq_add : x_val = ζ ^ 27 + (ζ ^ 27)⁻¹ := by
      dsimp only [x_val]
      rw [hinv27, sub_eq_add_neg]
    have hx_real : x_val ∈ K := by
      rw [hx_eq_add]
      exact mem_maximalRealSubfield_add_inv ζ hζ 27
    have hu_real : u_val ∈ K :=
      add_mem (natCast_mem K 2) (mem_maximalRealSubfield_add_inv ζ hζ 12)
    have hu_inv_real : u_inv_val ∈ K :=
      sub_mem (one_mem K) (mem_maximalRealSubfield_add_inv ζ hζ 12)
    have hx_int : IsIntegral ℤ x_val := (hζ_int.pow 27).sub (hζ_int.pow 3)
    have hu_int : IsIntegral ℤ u_val := (isIntegral_natCast 2).add (hint_comb 12)
    have hu_inv_int : IsIntegral ℤ u_inv_val := isIntegral_one.sub (hint_comb 12)
    let x := realCyclotomicElement x_val hx_real hx_int
    let u := realCyclotomicElement u_val hu_real hu_int
    let u_inv := realCyclotomicElement u_inv_val hu_inv_real hu_inv_int
    let ω : F := ζ ^ 12
    have hω5 : ω ^ 5 = 1 := by rw [show ω ^ 5 = ζ ^ 60 by dsimp [ω]; ring, hζ.pow_eq_one]
    have hω_sum : 1 + ω + ω ^ 2 + ω ^ 3 + ω ^ 4 = 0 := by
      dsimp only [ω]
      linear_combination hζ5_sum
    have hinv12 : (ζ ^ 12)⁻¹ = ω ^ 4 := (eq_inv_of_mul_eq_one_left (by
      calc ω ^ 4 * ζ ^ 12 = ω ^ 5 := by dsimp [ω]; ring
        _ = 1 := hω5)).symm
    let s : F := ω + ω ^ 4
    let t : F := ω ^ 2 + ω ^ 3
    have hst : s + t = -1 := by
      dsimp only [s, t]
      linear_combination hω_sum
    have hs_sq : s ^ 2 = 1 - s := by
      have hs_t : s ^ 2 = 2 + t := by
        dsimp only [s, t]
        have hω8 : ω ^ 8 = ω ^ 3 := by rw [show ω ^ 8 = ω ^ 5 * ω ^ 3 by ring, hω5, one_mul]
        linear_combination 2 * hω5 + hω8
      linear_combination hs_t + hst
    have hx_sq_s : x_val ^ 2 = 3 + s := by
      have h54 : ζ ^ 54 = - ω ^ 2 := by
        have h1 : ζ ^ 54 = ζ ^ 30 * ω ^ 2 := by dsimp [ω]; ring
        rw [h1, hζ30]; ring
      have h6 : ζ ^ 6 = - ω ^ 3 := by
        have h1 : ζ ^ 36 = ω ^ 3 := by dsimp [ω]; ring
        rw [← h1]
        calc ζ ^ 6 = - (ζ ^ 30 * ζ ^ 6) := by rw [hζ30]; ring
          _ = - ζ ^ 36 := by ring
      calc x_val ^ 2 = ζ ^ 54 - 2 * ζ ^ 30 + ζ ^ 6 := by dsimp [x_val]; ring
        _ = - ω ^ 2 + 2 - ω ^ 3 := by rw [h54, hζ30, h6]; ring
        _ = 2 - t := by dsimp [t]; ring
        _ = 3 + s := by linear_combination -hst
    have hu_s : u_val = 2 + s := by
      dsimp only [u_val, s]
      rw [hinv12]
    have hu_inv_s : u_inv_val = 1 - s := by
      dsimp only [u_inv_val, s]
      rw [hinv12]
    have hx_pow_val : x_val ^ 4 = (5 : F) * u_val := by
      calc x_val ^ 4 = (x_val ^ 2) ^ 2 := by ring
        _ = (3 + s) ^ 2 := by rw [hx_sq_s]
        _ = 5 * (2 + s) := by linear_combination hs_sq
        _ = (5 : F) * u_val := by rw [hu_s]
    have hu_inv_val : u_val * u_inv_val = 1 := by
      rw [hu_s, hu_inv_s]
      linear_combination -hs_sq
    have hx_pow : x ^ 4 = (5 : 𝓞 K) * u := by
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
      Nat.prime_five (by decide) (by rw [hfin]) huv hx_pow v hover5 hnorm25
  by_cases hp3 : p = 3
  · exfalso
    have hover3 : v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)}) := by simpa [hp3] using hover
    have hnorm81 : 3 ^ 4 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 20) (m := 60) (p := 3) (r := 4)
        (by decide) (by decide) (by decide) Nat.prime_three (by decide) ?_ v hover3
      intro k hk1 hk2
      interval_cases k <;> decide
    have h81 : 81 ≤ Ideal.absNorm v.asIdeal := by simpa using hnorm81
    omega
  · exfalso
    have hp7 : 7 ≤ p := by
      have := hp_prime.two_le
      have hne4 : p ≠ 4 := fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      have hne6 : p ≠ 6 := fun h ↦ by rw [h] at hp_prime; exact absurd hp_prime (by decide)
      omega
    have hcop60 : p.Coprime 60 := by
      rw [hp_prime.coprime_iff_not_dvd]
      intro hdvd
      have hdvd' : p ∣ 2 ^ 2 * 3 * 5 := by simpa using hdvd
      rcases hp_prime.dvd_mul.mp hdvd' with h23 | h5
      · rcases hp_prime.dvd_mul.mp h23 with h2 | h3
        · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp
            (hp_prime.dvd_of_dvd_pow h2))
        · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp h3)
      · exact hp5 ((Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_five).mp h5)
    have hnorm_sq : p ^ 2 ≤ Ideal.absNorm v.asIdeal := by
      refine absNorm_ge_pow_of_cyclotomic_dvd (n := 60) (m := 60) (p := p) (r := 2)
        (by decide) (by decide) dvd_rfl hp_prime hcop60 ?_ v hover
      intro k hk1 hk2
      have hk_eq : k = 1 := by omega
      subst hk_eq
      rw [pow_one]
      constructor
      · intro h1
        have hdvd : ((60 : ℕ) : ℤ) ∣ (p : ℤ) - 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact sub_eq_zero.mpr h1
        rcases hdvd with ⟨q, hq⟩
        omega
      · intro h1
        have hdvd : ((60 : ℕ) : ℤ) ∣ (p : ℤ) + 1 := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          exact add_eq_zero_iff_eq_neg.mpr h1
        rcases hdvd with ⟨q, hq⟩
        omega
    have h49 : 49 ≤ Ideal.absNorm v.asIdeal := (by nlinarith : 49 ≤ p ^ 2).trans hnorm_sq
    omega

end Papers.arxiv_2205_07016
