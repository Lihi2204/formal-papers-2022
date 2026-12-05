module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076,
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2211_01076.ArithmeticDerivatives
public import Papers.arxiv_2211_01076.CarlitzFactorials

import Mathlib.FieldTheory.Finite.Extension

/-!
# Wilson Supercongruence and Second Arithmetic Derivatives

Formalization of Subsection 2.2 (definition of Wilson primes in `K[X]`) and Section 5 (pure and
mixed second-derivative characterizations of Wilson primes, the modulo `℘ ^ (p - 1)`
supercongruence boost, coefficient support characterization, infinitude of Wilson primes, and the
Wieferich characterization of `derivative ℘`) of Dinesh S. Thakur, *Fermat-Wilson Supercongruences,
arithmetic derivatives and strange factorizations*, Journal de Théorie des Nombres de Bordeaux
(2024), `arXiv:2211.01076`.

## Main declarations

* `IsWilsonPrime`, `isWilsonPrime_def`, `isWilsonPrime_iff`:
  Wilson primes `℘ : K[X]` satisfying `℘ ^ 2 ∣ carlitzSmallProd K ℘.natDegree + 1`.
* `wilson_pow_char_sub_one_dvd`, `wilson_pow_char_sub_one_dvd_of_isWilsonPrime`: supercongruence
  boost from `derivative (derivative ℘) = 0` (or `IsWilsonPrime K ℘`) to
  `℘ ^ (ringChar K - 1) ∣ carlitzSmallProd K ℘.natDegree + 1` in characteristic `p > 2`.
* `wilson_tfae`, `isWilsonPrime_iff_derivative_derivative_eq_zero`:
  equivalence of `IsWilsonPrime K ℘` with the vanishing of pure second arithmetic derivatives
  (usual derivative, Fermat quotient iterate, and Teichmüller difference quotient iterate).
* `isWilsonPrime_iff_coeff_eq_zero`, `infinite_wilsonPrimes`:
  coefficient divisibility characterization (`p ∣ i ∨ p ∣ i - 1` on nonzero coefficients) and
  infinitude of monic irreducible Wilson primes over every finite field of characteristic `p > 2`.
* `wilson_mixed_tfae`, `isWilsonPrime_iff_isWieferich_derivative`:
  equivalence of `IsWilsonPrime K ℘` with all mixed second arithmetic derivative conditions and
  with `IsWieferich K ℘ (derivative ℘)`.
* `wilsonSupercongruence_nonvacuity_zmod_three`:
  concrete non-vacuity and separation check over `ZMod 3` (`X ^ 3 - X - 1` is a monic irreducible
  Wilson prime, whereas `X ^ 2 + 1` is not).

## Source correspondence

* `main.tex`:
  * Subsection 2.2 (line 133): `IsWilsonPrime`, `isWilsonPrime_def`, `isWilsonPrime_iff`.
  * Section 5, Theorem 3 (lines 237–252): `wilson_tfae`,
    `isWilsonPrime_iff_derivative_derivative_eq_zero`.
  * Subsection 5.1, Remarks (lines 255–257): `isWilsonPrime_iff_coeff_eq_zero`,
    `wilson_pow_char_sub_one_dvd`, `wilson_pow_char_sub_one_dvd_of_isWilsonPrime`,
    `infinite_wilsonPrimes`.
  * Section 5, Theorem 4 (lines 261–298): `wilson_mixed_tfae`.
  * Subsection 5.2, Remarks (lines 300–301): `isWilsonPrime_iff_isWieferich_derivative`.
  * Concrete non-vacuity and separation benchmark over `ZMod 3`:
    `wilsonSupercongruence_nonvacuity_zmod_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial
open scoped Nat

/-! ### 1. Definition of Wilson Primes -/

section Defs

/-- A polynomial `℘ : K[X]` over a finite field `K` is a Wilson prime when
`℘ ^ 2 ∣ carlitzSmallProd K ℘.natDegree + 1`. -/
def IsWilsonPrime (K : Type*) [Field K] [Finite K] (℘ : K[X]) : Prop :=
  ℘ ^ 2 ∣ carlitzSmallProd K ℘.natDegree + 1

/-- Unfolding identity for `IsWilsonPrime`. -/
theorem isWilsonPrime_def (K : Type*) [Field K] [Finite K] (℘ : K[X]) :
    IsWilsonPrime K ℘ = (℘ ^ 2 ∣ carlitzSmallProd K ℘.natDegree + 1) := rfl

/-- Equivalence characterization of `IsWilsonPrime`. -/
@[simp, grind =]
theorem isWilsonPrime_iff (K : Type*) [Field K] [Finite K] (℘ : K[X]) :
    IsWilsonPrime K ℘ ↔ ℘ ^ 2 ∣ carlitzSmallProd K ℘.natDegree + 1 := Iff.rfl

end Defs

/-! ### 2. Derivative Divisibility Helpers and the Supercongruence Boost -/

section SupercongruenceBoost

private lemma isCoprime_of_isUnit_right {R : Type*} [CommSemiring R] (x : R) {u : R}
    (hu : IsUnit u) : IsCoprime x u :=
  ⟨0, ↑hu.unit⁻¹, by simp⟩

private lemma isCoprime_derivative_of_irreducible {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hirr : Irreducible ℘) : IsCoprime ℘ (derivative ℘) := by
  have hd : 1 ≤ ℘.natDegree := hirr.natDegree_pos
  have hdvd : ℘ ∣ bracketPoly K ℘.natDegree :=
    (dvd_bracketPoly_iff_natDegree_dvd hirr ℘.natDegree).mpr dvd_rfl
  exact (separable_bracketPoly K hd).of_dvd hdvd

private lemma derivative_pow_natCard_pow {K : Type*} [Field K] [Finite K] (a : K[X]) {n : ℕ}
    (hn : 1 ≤ n) : derivative (a ^ (Nat.card K ^ n)) = 0 := by
  let _ := Fintype.ofFinite K
  have hcast : ((Nat.card K ^ n : ℕ) : K) = 0 := by
    rw [Nat.cast_pow, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero,
      zero_pow (by omega : n ≠ 0)]
  rw [derivative_pow, hcast, C_0, zero_mul, zero_mul]

private lemma sq_dvd_iff_dvd_derivative_of_dvd {R : Type*} [CommRing R] {f H : R[X]}
    (hcop : IsCoprime f (derivative f)) (hH : f ∣ H) :
    f ^ 2 ∣ H ↔ f ∣ derivative H := by
  refine ⟨fun h2 ↦ ?_, fun hdH ↦ ?_⟩
  · exact pow_one f ▸ pow_sub_one_dvd_derivative_of_pow_dvd h2
  · rcases hH with ⟨B, rfl⟩
    rw [derivative_mul] at hdH
    have hdvd_prod : f ∣ derivative f * B :=
      (dvd_add_left (dvd_mul_right f (derivative B))).mp hdH
    rcases hcop.dvd_of_dvd_mul_left hdvd_prod with ⟨c, rfl⟩
    exact ⟨c, by ring⟩

private lemma iterate_derivative_mul_of_derivative_derivative_eq_zero {R : Type*} [CommRing R]
    {℘ : R[X]} (hderiv2 : derivative (derivative ℘) = 0) (g : R[X]) (m : ℕ) :
    derivative^[m + 1] (℘ * g) =
      ℘ * derivative^[m + 1] g + (m + 1) • (derivative ℘ * derivative^[m] g) := by
  induction m with
  | zero =>
    change derivative (℘ * g) = ℘ * derivative g + (1 : ℕ) • (derivative ℘ * g)
    rw [one_smul, derivative_mul, add_comm]
  | succ m ih =>
    rw [Function.iterate_succ_apply' derivative (m + 1) (℘ * g),
      Function.iterate_succ_apply' derivative (m + 1) g, ih, map_add, derivative_mul, map_nsmul,
      derivative_mul, hderiv2, zero_mul, zero_add]
    have hstep : derivative (derivative^[m] g) = derivative^[m + 1] g :=
      (Function.iterate_succ_apply' derivative m g).symm
    rw [hstep, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

private lemma iterate_derivative_bracketPoly_eq_zero {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd : 1 ≤ d) {m : ℕ} (hm : 1 ≤ m) :
    derivative^[m + 1] (bracketPoly K d) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h2 : derivative^[2] (bracketPoly K d) = 0 := by
    change derivative (derivative (bracketPoly K d)) = 0
    rw [derivative_bracketPoly K hd, map_neg, derivative_one, neg_zero]
  rw [show k + 1 + 1 = k + 2 from rfl, Function.iterate_add_apply, h2, iterate_derivative_zero]

private lemma ringChar_le_natCard (K : Type*) [Field K] [Finite K] :
    ringChar K ≤ Nat.card K := by
  let _ := Fintype.ofFinite K
  obtain ⟨p, _, k, hp_prime, hcard⟩ := FiniteField.card' K
  have hp_eq : ringChar K = p := ringChar.eq K p
  rw [hp_eq, Nat.card_eq_fintype_card, hcard]
  exact le_trans (Nat.le_refl p) (by simpa using Nat.pow_le_pow_right hp_prime.pos k.pos)

private lemma natCast_ne_zero_of_pos_of_lt_ringChar {K : Type*} [Field K] {k : ℕ}
    (hk0 : 0 < k) (hkp : k < ringChar K) : (k : K) ≠ 0 := by
  intro h0
  exact Nat.not_lt_of_ge (Nat.le_of_dvd hk0 (ringChar.dvd h0)) hkp

private lemma pow_dvd_of_dvd_of_pow_sub_one_dvd_derivative {K : Type*} [Field K] [Finite K]
    {℘ H : K[X]} (hirr : Irreducible ℘) {k : ℕ} (hk1 : 1 ≤ k) (hkp : k < ringChar K)
    (hH : ℘ ∣ H) (hdH : ℘ ^ (k - 1) ∣ derivative H) :
    ℘ ^ k ∣ H := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · rwa [pow_one]
    · rw [Nat.add_sub_cancel] at hdH
      have hdH_prev : ℘ ^ (m - 1) ∣ derivative H :=
        dvd_trans (pow_dvd_pow ℘ (Nat.sub_le m 1)) hdH
      obtain ⟨B, rfl⟩ := ih hm_pos (Nat.lt_of_succ_lt hkp) hdH_prev
      rw [derivative_mul, derivative_pow] at hdH
      have hsub : ℘ ^ m ∣ C (m : K) * ℘ ^ (m - 1) * derivative ℘ * B :=
        (dvd_add_left (dvd_mul_right (℘ ^ m) (derivative B))).mp hdH
      have hpow_split : ℘ ^ m = ℘ ^ (m - 1) * ℘ := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_pos, pow_succ]
      have hrew : C (m : K) * ℘ ^ (m - 1) * derivative ℘ * B =
          ℘ ^ (m - 1) * ((C (m : K) * derivative ℘) * B) := by ring
      rw [hpow_split, hrew, mul_dvd_mul_iff_left (pow_ne_zero (m - 1) hirr.ne_zero)] at hsub
      have hm_ne : (m : K) ≠ 0 :=
        natCast_ne_zero_of_pos_of_lt_ringChar hm_pos (Nat.lt_of_succ_lt hkp)
      have hcop : IsCoprime ℘ (C (m : K) * derivative ℘) :=
        (isCoprime_of_isUnit_right ℘ (isUnit_C.mpr hm_ne.isUnit)).mul_right
          (isCoprime_derivative_of_irreducible hirr)
      rcases hcop.dvd_of_dvd_mul_left hsub with ⟨c, rfl⟩
      exact ⟨c, by rw [pow_succ]; ring⟩

/-- **Wilson supercongruence boost**: over a finite field `K` of characteristic `p > 2`, if a monic
irreducible polynomial `℘ : K[X]` satisfies `derivative (derivative ℘) = 0`, then
`℘ ^ (ringChar K - 1)` divides `carlitzSmallProd K ℘.natDegree + 1`. -/
theorem wilson_pow_char_sub_one_dvd {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hderiv : derivative (derivative ℘) = 0) :
    ℘ ^ (ringChar K - 1) ∣ carlitzSmallProd K ℘.natDegree + 1 := by
  set p := ringChar K
  set q := Nat.card K
  set d := ℘.natDegree
  set Q := fermatQuotient K ℘ X
  have hd : 1 ≤ d := hirr.natDegree_pos
  have hmul : ℘ * Q = bracketPoly K d := by
    rw [bracketPoly_def]
    exact mul_fermatQuotient_eq hmon hirr X
  have hcop_der : IsCoprime ℘ (derivative ℘) := isCoprime_derivative_of_irreducible hirr
  -- Step (a): Downward induction on derivatives of `℘ * Q = [d]` gives `℘ ^ (p - 2) ∣ Q'`.
  have hstep_a : ∀ j : ℕ, j ≤ p - 2 → ℘ ^ j ∣ derivative^[p - 1 - j] Q := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hm_pos : 1 ≤ p - 1 - (j + 1) := by omega
      set m := p - 1 - (j + 1)
      have hm_succ : m + 1 = p - 1 - j := by omega
      have hrel := iterate_derivative_mul_of_derivative_derivative_eq_zero hderiv Q m
      rw [hmul, iterate_derivative_bracketPoly_eq_zero hd hm_pos] at hrel
      rw [nsmul_eq_mul, ← C_eq_natCast] at hrel
      have hrel' : (C ((m + 1 : ℕ) : K) * derivative ℘) * derivative^[m] Q =
          -(℘ * derivative^[p - 1 - j] Q) := by
        rw [← hm_succ]
        linear_combination -hrel
      have hdvd_rhs : ℘ ^ (j + 1) ∣ -(℘ * derivative^[p - 1 - j] Q) := by
        rcases ih (by omega) with ⟨B, hB⟩
        exact ⟨-B, by rw [hB, pow_succ']; ring⟩
      rw [← hrel'] at hdvd_rhs
      have hm1_ne : ((m + 1 : ℕ) : K) ≠ 0 :=
        natCast_ne_zero_of_pos_of_lt_ringChar (by omega) (by omega)
      have hcop_m : IsCoprime (℘ ^ (j + 1)) (C ((m + 1 : ℕ) : K) * derivative ℘) :=
        ((isCoprime_of_isUnit_right ℘ (isUnit_C.mpr hm1_ne.isUnit)).mul_right hcop_der).pow_left
      exact hcop_m.dvd_of_dvd_mul_left hdvd_rhs
  have hdvd_dQ : ℘ ^ (p - 2) ∣ derivative Q := by
    have h := hstep_a (p - 2) le_rfl
    rwa [show p - 1 - (p - 2) = 1 from by omega, Function.iterate_one] at h
  -- Step (b): Differentiate `℘ ^ (p - 1) ∣ Q * D_{d-1}^q - F_d` to get `℘ ^ (p - 2) ∣ D(F_d + 1)`.
  have hpq : p - 1 ≤ q - 1 := Nat.sub_le_sub_right (ringChar_le_natCard K) 1
  have hD_div : carlitzD K d /ₘ ℘ = Q * carlitzD K (d - 1) ^ q := by
    rw [carlitzD_divByMonic_eq hmon hirr, bracketPoly_def, ← fermatQuotient_def]
  have hdvd_diff : ℘ ^ (p - 1) ∣ Q * carlitzD K (d - 1) ^ q - carlitzSmallProd K d := by
    rw [← hD_div]
    exact dvd_trans (pow_dvd_pow ℘ hpq)
      (pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd hmon)
  have hdvd_deriv_diff : ℘ ^ (p - 2) ∣
      derivative (Q * carlitzD K (d - 1) ^ q - carlitzSmallProd K d) := by
    have h := pow_sub_one_dvd_derivative_of_pow_dvd hdvd_diff
    rwa [show p - 1 - 1 = p - 2 from by omega] at h
  have hderiv_Dq : derivative (carlitzD K (d - 1) ^ q) = 0 := by
    have h := derivative_pow_natCard_pow (carlitzD K (d - 1)) le_rfl
    rwa [pow_one] at h
  rw [derivative_sub, derivative_mul, hderiv_Dq, mul_zero, add_zero] at hdvd_deriv_diff
  have hdvd_dF : ℘ ^ (p - 2) ∣ derivative (carlitzSmallProd K d + 1) := by
    rw [derivative_add, derivative_one, add_zero]
    have h1 : ℘ ^ (p - 2) ∣ derivative Q * carlitzD K (d - 1) ^ q :=
      dvd_mul_of_dvd_left hdvd_dQ _
    convert dvd_sub h1 hdvd_deriv_diff using 1
    ring
  -- Step (c): Boost `℘ ∣ F_d + 1` and `℘ ^ (p - 2) ∣ D(F_d + 1)` to `℘ ^ (p - 1) ∣ F_d + 1`.
  refine pow_dvd_of_dvd_of_pow_sub_one_dvd_derivative hirr (by omega) (by omega)
    (wilson_congruence hirr) ?_
  rwa [show p - 1 - 1 = p - 2 from by omega]

end SupercongruenceBoost

/-! ### 3. Pure Second-Derivative Characterizations of Wilson Primes -/

section PureDerivatives

private lemma dvd_iff_aeval_teichmullerRep_eq_zero {K : Type*} [CommRing K] (℘ g : K[X]) :
    ℘ ∣ g ↔ g.aeval (teichmullerRep K ℘) = 0 := by
  rw [aeval_teichmullerRep, Ideal.Quotient.eq_zero_iff_dvd]

private lemma dvd_fermatQuotient_iff_dvd_derivative {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) (a : K[X]) :
    ℘ ∣ fermatQuotient K ℘ a ↔ ℘ ∣ derivative a := by
  rw [← isWieferich_iff_dvd_fermatQuotient hmon hirr a, isWieferich_iff,
    sq_dvd_iff_dvd_derivative_of_dvd (isCoprime_derivative_of_irreducible hirr)
      (dvd_pow_natCard_pow_sub_self hirr a),
    derivative_sub, derivative_pow_natCard_pow a hirr.natDegree_pos, zero_sub, dvd_neg]

private lemma dvd_derivative_fermatQuotient_X_iff_dvd_derivative_derivative
    {K : Type*} [Field K] [Finite K] {℘ : K[X]} (hp : 2 < ringChar K) (hmon : ℘.Monic)
    (hirr : Irreducible ℘) :
    ℘ ∣ derivative (fermatQuotient K ℘ X) ↔ ℘ ∣ derivative (derivative ℘) := by
  set Q := fermatQuotient K ℘ X
  have hd : 1 ≤ ℘.natDegree := hirr.natDegree_pos
  have hmul : ℘ * Q = bracketPoly K ℘.natDegree := by
    rw [bracketPoly_def]; exact mul_fermatQuotient_eq hmon hirr X
  have hd1 : derivative ℘ * Q + ℘ * derivative Q = -1 := by
    have h := congrArg derivative hmul
    rwa [derivative_mul, derivative_bracketPoly K hd] at h
  have hd2 : derivative (derivative ℘) * Q + 2 * derivative ℘ * derivative Q +
      ℘ * derivative (derivative Q) = 0 := by
    have h := congrArg derivative hd1
    rw [derivative_add, derivative_mul, derivative_mul, map_neg, derivative_one, neg_zero] at h
    linear_combination h
  have hcop_Q : IsCoprime ℘ Q := ⟨-derivative Q, -derivative ℘, by linear_combination -hd1⟩
  have h2_ne : (2 : K) ≠ 0 := natCast_ne_zero_of_pos_of_lt_ringChar two_pos hp
  have hcop_2d : IsCoprime ℘ (C (2 : K) * derivative ℘) :=
    (isCoprime_of_isUnit_right ℘ (isUnit_C.mpr h2_ne.isUnit)).mul_right
      (isCoprime_derivative_of_irreducible hirr)
  constructor
  · intro hdQ
    have hrest : ℘ ∣ 2 * derivative ℘ * derivative Q + ℘ * derivative (derivative Q) :=
      dvd_add (dvd_mul_of_dvd_right hdQ _) (dvd_mul_right ℘ _)
    have hddQ : ℘ ∣ derivative (derivative ℘) * Q := by
      have h0 : derivative (derivative ℘) * Q =
          -(2 * derivative ℘ * derivative Q + ℘ * derivative (derivative Q)) := by
        linear_combination hd2
      rw [h0]
      exact dvd_neg.mpr hrest
    exact hcop_Q.dvd_of_dvd_mul_right hddQ
  · intro hdd℘
    have hrest : ℘ ∣ derivative (derivative ℘) * Q + ℘ * derivative (derivative Q) :=
      dvd_add (dvd_mul_of_dvd_left hdd℘ Q) (dvd_mul_right ℘ _)
    have hprod : ℘ ∣ (C (2 : K) * derivative ℘) * derivative Q := by
      have h0 : (C (2 : K) * derivative ℘) * derivative Q =
          -(derivative (derivative ℘) * Q + ℘ * derivative (derivative Q)) := by
        rw [map_ofNat C 2]
        linear_combination hd2
      rw [h0]
      exact dvd_neg.mpr hrest
    exact hcop_2d.dvd_of_dvd_mul_left hprod

private lemma dvd_derivative_derivative_iff_eq_zero {K : Type*} [Field K] {℘ : K[X]}
    (hirr : Irreducible ℘) :
    ℘ ∣ derivative (derivative ℘) ↔ derivative (derivative ℘) = 0 := by
  refine ⟨fun hdvd ↦ ?_, fun h0 ↦ by simp [h0]⟩
  by_contra hne
  have hle := natDegree_le_of_dvd hdvd hne
  have h1 : (derivative (derivative ℘)).natDegree ≤ (derivative ℘).natDegree - 1 :=
    natDegree_derivative_le (derivative ℘)
  have h2 : (derivative ℘).natDegree ≤ ℘.natDegree - 1 := natDegree_derivative_le ℘
  have hd : 1 ≤ ℘.natDegree := hirr.natDegree_pos
  omega

private lemma isWilsonPrime_iff_dvd_derivative_fermatQuotient_X
    {K : Type*} [Field K] [Finite K] {℘ : K[X]} (hp : 2 < ringChar K)
    (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    IsWilsonPrime K ℘ ↔ ℘ ∣ derivative (fermatQuotient K ℘ X) := by
  constructor
  · intro hw
    rw [isWilsonPrime_iff] at hw
    set d := ℘.natDegree
    set q := Nat.card K
    set Q := fermatQuotient K ℘ X
    have h2q : 2 ≤ q - 1 := by
      have hle := ringChar_le_natCard K
      omega
    have hdvd_diff : ℘ ^ 2 ∣ carlitzD K d /ₘ ℘ - carlitzSmallProd K d :=
      dvd_trans (pow_dvd_pow ℘ h2q)
        (pow_card_sub_one_dvd_carlitzD_div_sub_carlitzSmallProd hmon)
    have hdvd_D : ℘ ^ 2 ∣ Q * carlitzD K (d - 1) ^ q + 1 := by
      have hsum := dvd_add hdvd_diff hw
      have hD_div : carlitzD K d /ₘ ℘ = Q * carlitzD K (d - 1) ^ q := by
        rw [carlitzD_divByMonic_eq hmon hirr, bracketPoly_def, ← fermatQuotient_def]
      convert hsum using 1
      rw [hD_div]; ring
    have hdvd_der : ℘ ∣ derivative (Q * carlitzD K (d - 1) ^ q + 1) :=
      pow_one ℘ ▸ pow_sub_one_dvd_derivative_of_pow_dvd hdvd_D
    have hderiv_Dq : derivative (carlitzD K (d - 1) ^ q) = 0 := by
      have h := derivative_pow_natCard_pow (carlitzD K (d - 1)) le_rfl
      rwa [pow_one] at h
    rw [derivative_add, derivative_one, add_zero, derivative_mul, hderiv_Dq, mul_zero,
      add_zero] at hdvd_der
    rcases hirr.prime.dvd_or_dvd hdvd_der with hdQ | hDq
    · exact hdQ
    · exfalso
      have hd_pos : 1 ≤ d := hirr.natDegree_pos
      exact not_dvd_carlitzD_of_natDegree_gt hirr (by omega : d - 1 < d)
        (hirr.prime.dvd_of_dvd_pow hDq)
  · intro hdQ
    have hdd : derivative (derivative ℘) = 0 :=
      (dvd_derivative_derivative_iff_eq_zero hirr).mp
        ((dvd_derivative_fermatQuotient_X_iff_dvd_derivative_derivative hp hmon hirr).mp hdQ)
    rw [isWilsonPrime_iff]
    exact dvd_trans (pow_dvd_pow ℘ (by omega : 2 ≤ ringChar K - 1))
      (wilson_pow_char_sub_one_dvd hp hmon hirr hdd)

/-- Over a finite field `K` of characteristic `p > 2`, a monic irreducible polynomial `℘ : K[X]`
is a Wilson prime if and only if `derivative (derivative ℘) = 0`. -/
theorem isWilsonPrime_iff_derivative_derivative_eq_zero
    {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    IsWilsonPrime K ℘ ↔ derivative (derivative ℘) = 0 :=
  (isWilsonPrime_iff_dvd_derivative_fermatQuotient_X hp hmon hirr).trans
    ((dvd_derivative_fermatQuotient_X_iff_dvd_derivative_derivative hp hmon hirr).trans
      (dvd_derivative_derivative_iff_eq_zero hirr))

/-- **Pure second-derivative characterizations of Wilson primes**: over a finite field `K` of
characteristic `p > 2`, for any monic irreducible `℘ : K[X]` with Teichmüller representative
`θ = teichmullerRep K ℘`, being a Wilson prime is equivalent to the vanishing of the second usual
derivative, the second iterated Fermat quotient of `X` modulo `℘`, and the second iterated
Teichmüller difference quotient of `℘` at `θ`. -/
theorem wilson_tfae {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    [IsWilsonPrime K ℘,
     derivative (derivative ℘) = 0,
     ℘ ∣ derivative (derivative ℘),
     (derivative (derivative ℘)).aeval (teichmullerRep K ℘) = 0,
     ℘ ∣ fermatQuotient K ℘ (fermatQuotient K ℘ X),
     (fermatQuotient K ℘ (fermatQuotient K ℘ X)).aeval (teichmullerRep K ℘) = 0,
     (teichDiffQuotIter (teichmullerRep K ℘) 2
       (℘.map (algebraMap K (ResField K ℘)))).eval (teichmullerRep K ℘) = 0].TFAE := by
  let _ : Field (ResField K ℘) := resFieldField hirr
  set θ := teichmullerRep K ℘
  have h01 : IsWilsonPrime K ℘ ↔ derivative (derivative ℘) = 0 :=
    isWilsonPrime_iff_derivative_derivative_eq_zero hp hmon hirr
  have h21 : ℘ ∣ derivative (derivative ℘) ↔ derivative (derivative ℘) = 0 :=
    dvd_derivative_derivative_iff_eq_zero hirr
  have h31 : (derivative (derivative ℘)).aeval θ = 0 ↔ derivative (derivative ℘) = 0 :=
    (dvd_iff_aeval_teichmullerRep_eq_zero ℘ _).symm.trans h21
  have h41 : ℘ ∣ fermatQuotient K ℘ (fermatQuotient K ℘ X) ↔ derivative (derivative ℘) = 0 :=
    (dvd_fermatQuotient_iff_dvd_derivative hmon hirr _).trans
      ((dvd_derivative_fermatQuotient_X_iff_dvd_derivative_derivative hp hmon hirr).trans h21)
  have h51 : (fermatQuotient K ℘ (fermatQuotient K ℘ X)).aeval θ = 0 ↔
      derivative (derivative ℘) = 0 :=
    (dvd_iff_aeval_teichmullerRep_eq_zero ℘ _).symm.trans h41
  have h61 : (teichDiffQuotIter θ 2 (℘.map (algebraMap K (ResField K ℘)))).eval θ = 0 ↔
      derivative (derivative ℘) = 0 := by
    have hfac := factorial_mul_eval_teichDiffQuotIter θ 2 (℘.map (algebraMap K (ResField K ℘)))
    change ((2 : ℕ) : ResField K ℘) *
        (teichDiffQuotIter θ 2 (℘.map (algebraMap K (ResField K ℘)))).eval θ =
      (derivative (derivative (℘.map (algebraMap K (ResField K ℘))))).eval θ at hfac
    rw [derivative_map, derivative_map, eval_map_algebraMap] at hfac
    have h2_ne_K : (2 : K) ≠ 0 := natCast_ne_zero_of_pos_of_lt_ringChar two_pos hp
    have h2_ne_L : ((2 : ℕ) : ResField K ℘) ≠ 0 := by
      rw [← map_natCast (algebraMap K (ResField K ℘)) 2]
      exact (RingHom.injective (algebraMap K (ResField K ℘))).ne h2_ne_K |>.trans_eq (map_zero _)
    rw [← mul_eq_zero_iff_left h2_ne_L, hfac]
    exact h31
  refine List.tfae_of_forall (b := derivative (derivative ℘) = 0) ?_
  rintro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h01
  · exact Iff.rfl
  · exact h21
  · exact h31
  · exact h41
  · exact h51
  · exact h61

end PureDerivatives

/-! ### 4. Coefficient Characterization, Supercongruence Corollary, and Infinitude -/

section Remarks51

private lemma derivative_derivative_eq_zero_iff_coeff {K : Type*} [Field K] (f : K[X]) :
    derivative (derivative f) = 0 ↔
      ∀ i : ℕ, f.coeff i ≠ 0 → ringChar K ∣ i ∨ ringChar K ∣ i - 1 := by
  rw [show derivative (derivative f) = 0 ↔ ∀ m, (derivative (derivative f)).coeff m = 0 from
    ⟨fun h m ↦ by simp [h], fun h ↦ by ext m; simp [h m]⟩]
  simp only [coeff_derivative]
  constructor
  · intro h i hfi
    rcases i with _ | _ | m
    · exact Or.inl (dvd_zero _)
    · exact Or.inr (dvd_zero _)
    · have hm := h m
      rw [mul_assoc, mul_eq_zero] at hm
      have hprod : (((m + 1 : ℕ) : K) + 1) * ((m : K) + 1) = 0 := hm.resolve_left hfi
      rw [← Nat.cast_succ (m + 1), ← Nat.cast_succ m] at hprod
      rcases mul_eq_zero.mp hprod with hm2 | hm1
      · exact Or.inl (ringChar.dvd hm2)
      · exact Or.inr (ringChar.dvd hm1)
  · intro h m
    by_cases hfm : f.coeff (m + 1 + 1) = 0
    · simp [hfm]
    · have hdvd := h (m + 1 + 1) hfm
      rw [← Nat.cast_succ (m + 1), ← Nat.cast_succ m]
      rcases hdvd with hdvd2 | hdvd1
      · rw [(ringChar.spec K _).mpr hdvd2, mul_zero, zero_mul]
      · rw [Nat.add_sub_cancel] at hdvd1
        rw [(ringChar.spec K _).mpr hdvd1, mul_zero]

/-- **Coefficient characterization of Wilson primes**: over a finite field `K` of characteristic
`p > 2`, a monic irreducible polynomial `℘ : K[X]` is a Wilson prime if and only if every nonzero
coefficient `℘.coeff i ≠ 0` occurs at an exponent `i` with `ringChar K ∣ i` or
`ringChar K ∣ i - 1`. -/
theorem isWilsonPrime_iff_coeff_eq_zero {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    IsWilsonPrime K ℘ ↔ ∀ i : ℕ, ℘.coeff i ≠ 0 → ringChar K ∣ i ∨ ringChar K ∣ i - 1 :=
  (isWilsonPrime_iff_derivative_derivative_eq_zero hp hmon hirr).trans
    (derivative_derivative_eq_zero_iff_coeff ℘)

/-- **Modulo `℘ ^ (p - 1)` supercongruence for Wilson primes**: over a finite field `K` of
characteristic `p > 2`, every monic irreducible Wilson prime `℘ : K[X]` satisfies
`℘ ^ (ringChar K - 1) ∣ carlitzSmallProd K ℘.natDegree + 1`. -/
theorem wilson_pow_char_sub_one_dvd_of_isWilsonPrime {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘) (hw : IsWilsonPrime K ℘) :
    ℘ ^ (ringChar K - 1) ∣ carlitzSmallProd K ℘.natDegree + 1 :=
  wilson_pow_char_sub_one_dvd hp hmon hirr
    ((isWilsonPrime_iff_derivative_derivative_eq_zero hp hmon hirr).mp hw)

private lemma mul_geomSum_add_one {q : ℕ} (hq : 1 ≤ q) (i : ℕ) :
    (q - 1) * (∑ j ∈ Finset.range i, q ^ j) + 1 = q ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ, mul_add, add_right_comm, ih, pow_succ']
    have hpos : 1 ≤ q ^ i := Nat.one_le_pow i q hq
    zify [hq, hpos]
    ring

private lemma irreducible_of_comp_X_pow_irreducible {K : Type*} [Field K] {g : K[X]} {m : ℕ}
    (hm : 1 ≤ m) (hirr : Irreducible (g.comp (X ^ m))) : Irreducible g := by
  have hnot_unit : ¬ IsUnit g := by
    intro hu
    have hgc := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit hu)
    rw [hgc] at hu
    rw [hgc, C_comp] at hirr
    exact hirr.not_isUnit hu
  refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
  rw [hab, mul_comp] at hirr
  rcases hirr.isUnit_or_isUnit rfl with hua | hub
  · left
    have ha_ne : a ≠ 0 := by rintro rfl; simp at hua
    have hdeg0 : (a.comp (X ^ m)).natDegree = 0 := natDegree_eq_zero_of_isUnit hua
    rw [natDegree_comp, natDegree_X_pow] at hdeg0
    have ha0 : a.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right (by omega)
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree ha_ne, ha0]; rfl)
  · right
    have hb_ne : b ≠ 0 := by rintro rfl; simp at hub
    have hdeg0 : (b.comp (X ^ m)).natDegree = 0 := natDegree_eq_zero_of_isUnit hub
    rw [natDegree_comp, natDegree_X_pow] at hdeg0
    have hb0 : b.natDegree = 0 := (mul_eq_zero.mp hdeg0).resolve_right (by omega)
    exact isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hb_ne, hb0]; rfl)

private lemma exists_primitive_minpoly_of_pos (K : Type*) [Field K] [Finite K] {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ f : K[X], f.Monic ∧ Irreducible f ∧ f.natDegree = k ∧ f.coeff 0 ≠ 0 ∧
      ∀ m : ℕ, f ∣ X ^ m - 1 → Nat.card K ^ k - 1 ∣ m := by
  classical
  set p := ringChar K
  have _ : CharP K p := ringChar.of_eq rfl
  have _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have _ : NeZero k := ⟨by omega⟩
  set q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  let L := FiniteField.Extension K p k
  let _ := Fintype.ofFinite L
  obtain ⟨α₀, hα₀⟩ := IsCyclic.exists_generator (α := Lˣ)
  let α : L := (α₀ : L)
  have hα_int : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  set f : K[X] := minpoly K α
  have hf_mon : f.Monic := minpoly.monic hα_int
  have hf_irr : Irreducible f := minpoly.irreducible hα_int
  have hcardL : Nat.card L = q ^ k := FiniteField.natCard_extension K p k
  have hord : orderOf α₀ = q ^ k - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hα₀, Nat.card_units, hcardL]
  have hf_deg : f.natDegree = k := by
    apply le_antisymm
    · have hα_pow : aeval α (X ^ (q ^ k) - X : K[X]) = 0 := by
        rw [map_sub, map_pow, aeval_X, ← hcardL, Nat.card_eq_fintype_card, FiniteField.pow_card,
          sub_self]
      exact Nat.le_of_dvd hk
        (hf_irr.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (minpoly.dvd K α hα_pow))
    · have hdvd_f : f ∣ X ^ (q ^ f.natDegree) - X :=
        hf_irr.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp dvd_rfl
      have hα_pow : α ^ (q ^ f.natDegree) = α := by
        have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hdvd_f (minpoly.aeval K α)
        rwa [map_sub, map_pow, aeval_X, sub_eq_zero] at h0
      have hpos_pow : 1 ≤ q ^ f.natDegree := Nat.one_le_pow _ _ hq.le
      have hα₀_pow : α₀ ^ (q ^ f.natDegree - 1) = 1 := by
        apply Units.ext
        have hmul : (α₀ : L) ^ (q ^ f.natDegree - 1) * (α₀ : L) = 1 * (α₀ : L) := by
          rw [← pow_succ, Nat.sub_add_cancel hpos_pow, one_mul]; exact hα_pow
        exact mul_right_cancel₀ α₀.ne_zero hmul
      have hdvd_ord : q ^ k - 1 ∣ q ^ f.natDegree - 1 := by
        rw [← hord]; exact orderOf_dvd_iff_pow_eq_one.mpr hα₀_pow
      have hgt : 0 < q ^ f.natDegree - 1 := by
        have h1 : q ≤ q ^ f.natDegree := by
          have h := Nat.pow_le_pow_right hq.le hf_irr.natDegree_pos
          rwa [pow_one] at h
        omega
      have hle_pow : q ^ k ≤ q ^ f.natDegree := by
        have hle_sub := Nat.le_of_dvd hgt hdvd_ord
        have hpos_k : 1 ≤ q ^ k := Nat.one_le_pow _ _ hq.le
        omega
      exact (Nat.pow_le_pow_iff_right hq).mp hle_pow
  have hf0_ne : f.coeff 0 ≠ 0 := by
    intro hf0
    have hXdvd : X ∣ f := X_dvd_iff.mpr hf0
    have hfX : X = f := eq_of_monic_of_associated monic_X hf_mon
      (irreducible_X.associated_of_dvd hf_irr hXdvd)
    have hα0 : α = 0 := by
      have h0 : aeval α f = 0 := minpoly.aeval K α
      rwa [← hfX, aeval_X] at h0
    exact α₀.ne_zero hα0
  refine ⟨f, hf_mon, hf_irr, hf_deg, hf0_ne, fun m hfdvd ↦ ?_⟩
  have hα_pow1 : α₀ ^ m = 1 := by
    apply Units.ext
    have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero hfdvd (minpoly.aeval K α)
    rwa [map_sub, map_pow, aeval_X, map_one, sub_eq_zero] at h0
  rw [← hord]
  exact orderOf_dvd_iff_pow_eq_one.mpr hα_pow1

private noncomputable def qLinearizedMap (K : Type*) [Semiring K] (q : ℕ) : K[X] →ₗ[K] K[X] where
  toFun f := f.sum fun i a ↦ C a * X ^ (q ^ i)
  map_add' f g := Polynomial.sum_add_index f g _ (by simp) (by intros; simp [add_mul])
  map_smul' c f := by
    change (c • f).sum (fun i a ↦ C a * X ^ (q ^ i)) =
      c • (f.sum fun i a ↦ C a * X ^ (q ^ i))
    rw [Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.sum_def, Polynomial.sum_def,
      Finset.mul_sum]
    have hsub : (C c * f).support ⊆ f.support := fun i hi ↦ by
      rw [mem_support_iff, coeff_C_mul] at hi
      exact mem_support_iff.mpr fun h ↦ hi (by simp [h])
    rw [Finset.sum_subset hsub (fun i _ hi ↦ by
      rw [notMem_support_iff.mp hi, map_zero, zero_mul])]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coeff_C_mul, map_mul, mul_assoc]

private lemma qLinearizedMap_C_mul_X_pow {K : Type*} [Semiring K] (q i : ℕ) (a : K) :
    qLinearizedMap K q (C a * X ^ i) = C a * X ^ (q ^ i) := by
  change (C a * X ^ i).sum (fun j b ↦ C b * X ^ (q ^ j)) = C a * X ^ (q ^ i)
  rw [C_mul_X_pow_eq_monomial, Polynomial.sum_def]
  by_cases ha : a = 0 <;> simp [ha]

private lemma qLinearizedMap_X_pow {K : Type*} [Semiring K] {q i : ℕ} :
    qLinearizedMap K q (X ^ i) = X ^ (q ^ i) := by
  simpa using qLinearizedMap_C_mul_X_pow (K := K) q i 1

private lemma qLinearizedMap_one {K : Type*} [Semiring K] {q : ℕ} :
    qLinearizedMap K q 1 = X := by
  simpa using qLinearizedMap_C_mul_X_pow (K := K) q 0 1

private lemma coeff_qLinearizedMap {K : Type*} [Semiring K] (q : ℕ) (f : K[X]) (m : ℕ) :
    (qLinearizedMap K q f).coeff m = f.sum fun i a ↦ if m = q ^ i then a else 0 := by
  change (f.sum fun i a ↦ C a * X ^ (q ^ i)).coeff m = _
  rw [Polynomial.sum_def, Polynomial.sum_def, ← Polynomial.lcoeff_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Polynomial.lcoeff_apply, coeff_C_mul_X_pow]

private lemma coeff_qLinearizedMap_pow {K : Type*} [Semiring K] {q : ℕ} (hq : 1 < q)
    (f : K[X]) (i : ℕ) : (qLinearizedMap K q f).coeff (q ^ i) = f.coeff i := by
  rw [coeff_qLinearizedMap, Polynomial.sum_def]
  by_cases hi : i ∈ f.support
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Nat.pow_right_injective hq h.symm) hji
    · exact fun h ↦ absurd hi h
  · rw [notMem_support_iff.mp hi]
    exact Finset.sum_eq_zero fun j hj ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (Nat.pow_right_injective hq h.symm ▸ hj) hi

private lemma coeff_qLinearizedMap_of_forall_ne {K : Type*} [Semiring K] {q : ℕ}
    (f : K[X]) {m : ℕ} (hm : ∀ i : ℕ, m ≠ q ^ i) : (qLinearizedMap K q f).coeff m = 0 := by
  rw [coeff_qLinearizedMap, Polynomial.sum_def]
  exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (hm i)

private lemma coeff_qLinearizedMap_zero {K : Type*} [Semiring K] {q : ℕ} (hq : 1 < q)
    (f : K[X]) : (qLinearizedMap K q f).coeff 0 = 0 :=
  coeff_qLinearizedMap_of_forall_ne f fun i h ↦
    Nat.ne_of_gt (pow_pos (Nat.zero_lt_of_lt hq) i) h.symm

private lemma natDegree_qLinearizedMap {K : Type*} [Semiring K] {q : ℕ} (hq : 1 < q)
    {f : K[X]} (hf : f ≠ 0) : (qLinearizedMap K q f).natDegree = q ^ f.natDegree := by
  apply le_antisymm
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
    by_cases hex : ∃ i, m = q ^ i
    · obtain ⟨i, rfl⟩ := hex
      rw [coeff_qLinearizedMap_pow hq]
      apply coeff_eq_zero_of_natDegree_lt
      by_contra hle
      exact not_lt_of_ge (Nat.pow_le_pow_right (Nat.zero_lt_of_lt hq) (not_lt.mp hle)) hm
    · exact coeff_qLinearizedMap_of_forall_ne f fun i hi ↦ hex ⟨i, hi⟩
  · refine le_natDegree_of_ne_zero ?_
    rw [coeff_qLinearizedMap_pow hq, ← leadingCoeff]
    exact leadingCoeff_ne_zero.mpr hf

private lemma monic_qLinearizedMap_iff {K : Type*} [Semiring K] {q : ℕ} (hq : 1 < q)
    {f : K[X]} : (qLinearizedMap K q f).Monic ↔ f.Monic := by
  by_cases hf : f = 0
  · subst hf
    simp only [map_zero, Monic.def, leadingCoeff_zero]
  · rw [Monic.def, Monic.def, leadingCoeff, leadingCoeff, natDegree_qLinearizedMap hq hf,
      coeff_qLinearizedMap_pow hq]

private lemma qLinearizedMap_pow_card {K : Type*} [Field K] [Finite K] (g : K[X]) :
    (qLinearizedMap K (Nat.card K) g) ^ Nat.card K = qLinearizedMap K (Nat.card K) (X * g) := by
  let _ := Fintype.ofFinite K
  set q := Nat.card K
  have hq : q = Fintype.card K := (Fintype.card_eq_nat_card).symm
  have hadd : ∀ a b : K[X], (a + b) ^ q = a ^ q + b ^ q := by
    obtain ⟨n, -, hn⟩ := FiniteField.card K (ringChar K)
    intro a b
    rw [hq, hn]
    have : Fact (Nat.Prime (ringChar K)) := ⟨CharP.char_is_prime K (ringChar K)⟩
    exact add_pow_char_pow (p := ringChar K) a b (n : ℕ)
  induction g using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, map_add, map_add, hadd, ih₁, ih₂]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, qLinearizedMap_C_mul_X_pow, mul_pow, ← C_pow,
      hq, FiniteField.pow_card, ← hq, ← pow_mul, ← pow_succ,
      show X * (C a * X ^ n) = C a * X ^ (n + 1) by rw [mul_left_comm, ← pow_succ'],
      qLinearizedMap_C_mul_X_pow]

private lemma qLinearizedMap_comp {K : Type*} [Field K] [Finite K] (f g : K[X]) :
    (qLinearizedMap K (Nat.card K) f).comp (qLinearizedMap K (Nat.card K) g) =
      qLinearizedMap K (Nat.card K) (f * g) := by
  set q := Nat.card K
  have hpow : ∀ n : ℕ, (qLinearizedMap K q g) ^ (q ^ n) = qLinearizedMap K q (X ^ n * g) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_mul, ih, qLinearizedMap_pow_card, ← mul_assoc, ← pow_succ']
  induction f using Polynomial.induction_on' with
  | add f₁ f₂ ih₁ ih₂ =>
    rw [map_add, add_comp, ih₁, ih₂, add_mul, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, qLinearizedMap_C_mul_X_pow, mul_comp, C_comp, pow_comp, X_comp,
      hpow n, show C a * X ^ n * g = a • (X ^ n * g) by rw [Polynomial.smul_eq_C_mul, mul_assoc],
      map_smul, Polynomial.smul_eq_C_mul]

private lemma irreducible_qLinearizedMap_divByMonic_X {K : Type*} [Field K] [Finite K]
    {f : K[X]} {k : ℕ} (hk : 1 ≤ k) (hf_mon : f.Monic) (hf_irr : Irreducible f)
    (hf_deg : f.natDegree = k) (hf0_ne : f.coeff 0 ≠ 0)
    (hord : ∀ m : ℕ, f ∣ X ^ m - 1 → Nat.card K ^ k - 1 ∣ m) :
    let P := qLinearizedMap K (Nat.card K) f
    let Q₀ := P /ₘ X
    X * Q₀ = P ∧ Q₀.Monic ∧ Q₀.natDegree = Nat.card K ^ k - 1 ∧ Irreducible Q₀ := by
  intro P Q₀
  set q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  have hP_mon : P.Monic := (monic_qLinearizedMap_iff hq).mpr hf_mon
  have hP_deg : P.natDegree = q ^ k := by
    rw [natDegree_qLinearizedMap hq hf_mon.ne_zero, hf_deg]
  have hX_dvd_P : X ∣ P := X_dvd_iff.mpr (coeff_qLinearizedMap_zero hq f)
  have hXQ₀ : X * Q₀ = P := by
    have hdiv := modByMonic_add_div P (X : K[X])
    rwa [(modByMonic_eq_zero_iff_dvd monic_X).mpr hX_dvd_P, zero_add] at hdiv
  have hQ₀_mon : Q₀.Monic := by
    rw [Monic.def]
    have hlc := congrArg leadingCoeff hXQ₀
    rwa [leadingCoeff_mul, monic_X.leadingCoeff, one_mul, hP_mon.leadingCoeff] at hlc
  have hQ₀_deg : Q₀.natDegree = q ^ k - 1 := by
    have hd := congrArg natDegree hXQ₀
    rw [natDegree_mul X_ne_zero hQ₀_mon.ne_zero, natDegree_X, hP_deg] at hd
    omega
  have hQ₀_coeff0 : Q₀.coeff 0 = f.coeff 0 := by
    have hc1 := congrArg (fun r : K[X] ↦ r.coeff 1) hXQ₀
    rw [coeff_X_mul] at hc1
    have hP1 : P.coeff 1 = f.coeff 0 := by
      have h := coeff_qLinearizedMap_pow hq f 0
      rwa [pow_zero] at h
    exact hc1.trans hP1
  have hQ₀_deg_pos : 0 < Q₀.natDegree := by
    have hqk : 2 ≤ q ^ k := le_trans hq (le_self_pow₀ hq.le (by omega))
    omega
  obtain ⟨r, hr_irr, hr_dvd⟩ := exists_irreducible_of_natDegree_pos hQ₀_deg_pos
  have hrlc : r.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hr_irr.ne_zero
  let r₀ : K[X] := C r.leadingCoeff⁻¹ * r
  have hr₀_mon : r₀.Monic := by
    rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hrlc]
  have hr₀_assoc : Associated r r₀ :=
    (associated_unit_mul_left r _ ((IsUnit.mk0 _ (inv_ne_zero hrlc)).map C)).symm
  have hr₀_irr : Irreducible r₀ := hr₀_assoc.irreducible_iff.mp hr_irr
  have hr₀_dvd : r₀ ∣ Q₀ := hr₀_assoc.dvd_iff_dvd_left.mp hr_dvd
  let E := ResField K r₀
  let _ : Field E := resFieldField hr₀_irr
  have _ : Finite E := finite_resField hr₀_irr.ne_zero
  let _ := Fintype.ofFinite E
  let v : E := teichmullerRep K r₀
  have hv_Q₀ : aeval v Q₀ = 0 := (dvd_iff_aeval_teichmullerRep_eq_zero r₀ Q₀).mp hr₀_dvd
  have hv_P : aeval v P = 0 := by rw [← hXQ₀, map_mul, hv_Q₀, mul_zero]
  have hv_ne : v ≠ 0 := by
    intro hv0
    rw [hv0, aeval_def, eval₂_at_zero, hQ₀_coeff0] at hv_Q₀
    exact hf0_ne ((RingHom.injective (algebraMap K E)).eq_iff.mp
      (hv_Q₀.trans (map_zero _).symm))
  have hv_pow : v ^ (q ^ r₀.natDegree) = v := by
    have hcardE : Fintype.card E = q ^ r₀.natDegree := by
      rw [Fintype.card_eq_nat_card, natCard_resField_eq hr₀_irr.ne_zero]
    rw [← hcardE, FiniteField.pow_card]
  have hf_dvd_pow : f ∣ X ^ r₀.natDegree - 1 := by
    by_contra hndvd
    obtain ⟨a, b, hab⟩ := hf_irr.coprime_iff_not_dvd.mpr hndvd
    have hlin := congrArg (qLinearizedMap K q) hab
    rw [map_add, ← qLinearizedMap_comp, ← qLinearizedMap_comp, qLinearizedMap_one] at hlin
    have hev := congrArg (aeval v) hlin
    have hsub_ev : aeval v (qLinearizedMap K q (X ^ r₀.natDegree - 1)) = 0 := by
      rw [map_sub, qLinearizedMap_X_pow, qLinearizedMap_one, map_sub, map_pow, aeval_X, hv_pow,
        sub_self]
    rw [map_add, aeval_comp, aeval_comp, hv_P, hsub_ev, aeval_def, eval₂_at_zero,
      coeff_qLinearizedMap_zero hq, map_zero, aeval_def, eval₂_at_zero,
      coeff_qLinearizedMap_zero hq, map_zero, add_zero, aeval_X] at hev
    exact hv_ne hev.symm
  have hQ₀_eq : Q₀ = r₀ :=
    eq_of_monic_of_dvd_of_natDegree_le hr₀_mon hQ₀_mon hr₀_dvd
      (hQ₀_deg ▸ Nat.le_of_dvd hr₀_irr.natDegree_pos (hord r₀.natDegree hf_dvd_pow))
  exact ⟨hXQ₀, hQ₀_mon, hQ₀_deg, hQ₀_eq ▸ hr₀_irr⟩

private lemma exists_monic_irreducible_wilsonPrime_of_pos {K : Type*} [Field K] [Finite K]
    (hp : 2 < ringChar K) {k : ℕ} (hk : 1 ≤ k) :
    ∃ g : K[X], g.Monic ∧ Irreducible g ∧ IsWilsonPrime K g ∧
      g.natDegree = ∑ j ∈ Finset.range k, Nat.card K ^ j := by
  let _ := Fintype.ofFinite K
  set q := Nat.card K
  have hq : 1 < q := Finite.one_lt_card
  obtain ⟨f, hf_mon, hf_irr, hf_deg, hf0_ne, hord⟩ := exists_primitive_minpoly_of_pos K hk
  obtain ⟨hXQ₀, hQ₀_mon, hQ₀_deg, hQ₀_irr⟩ :=
    irreducible_qLinearizedMap_divByMonic_X hk hf_mon hf_irr hf_deg hf0_ne hord
  set P : K[X] := qLinearizedMap K q f
  set Q₀ : K[X] := P /ₘ X
  let e : ℕ → ℕ := fun i ↦ ∑ j ∈ Finset.range i, q ^ j
  let g : K[X] := ∑ i ∈ Finset.range (k + 1), C (f.coeff i) * X ^ e i
  have hXg_eq_P : X * g.comp (X ^ (q - 1)) = P := by
    have hf_sum : f = ∑ i ∈ Finset.range (k + 1), C (f.coeff i) * X ^ i := by
      rw [← hf_deg]
      exact f.as_sum_range_C_mul_X_pow
    have hP_sum : P = ∑ i ∈ Finset.range (k + 1), C (f.coeff i) * X ^ (q ^ i) := by
      dsimp only [P]
      conv_lhs => rw [hf_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ qLinearizedMap_C_mul_X_pow q i (f.coeff i)
    rw [hP_sum]
    dsimp only [g]
    rw [sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, mul_left_comm, ← pow_succ',
      mul_geomSum_add_one hq.le i]
  have hg_comp : g.comp (X ^ (q - 1)) = Q₀ :=
    mul_left_cancel₀ X_ne_zero (hXg_eq_P.trans hXQ₀.symm)
  have hq1_pos : 1 ≤ q - 1 := by omega
  have hg_irr : Irreducible g :=
    irreducible_of_comp_X_pow_irreducible hq1_pos (hg_comp.symm ▸ hQ₀_irr)
  have hg_mon : g.Monic := by
    rw [Monic.def]
    have hlc := congrArg leadingCoeff hg_comp
    rw [leadingCoeff_comp (by rw [natDegree_X_pow]; omega), (monic_X_pow (q - 1)).leadingCoeff,
      one_pow, mul_one, hQ₀_mon.leadingCoeff] at hlc
    exact hlc
  have hg_deg : g.natDegree = e k := by
    have hdeg := congrArg natDegree hg_comp
    rw [natDegree_comp, natDegree_X_pow, hQ₀_deg] at hdeg
    have hek : (q - 1) * e k = q ^ k - 1 := by
      have h := mul_geomSum_add_one hq.le k
      change (q - 1) * e k + 1 = q ^ k at h
      omega
    exact Nat.eq_of_mul_eq_mul_left hq1_pos (by rw [mul_comm, hdeg, ← hek])
  have hg_der2 : derivative (derivative g) = 0 := by
    dsimp only [g]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases i with _ | i
    · simp [e]
    · have hei : e (i + 1) = q * e i + 1 := by
        dsimp only [e]
        rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
        exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ pow_succ' q j)
      have hq_cast : ((q : ℕ) : K) = 0 := by
        dsimp only [q]
        rw [Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
      rw [hei, derivative_C_mul_X_pow, Nat.add_sub_cancel, derivative_C_mul_X_pow]
      simp [Nat.cast_mul, hq_cast]
  exact ⟨g, hg_mon, hg_irr,
    (isWilsonPrime_iff_derivative_derivative_eq_zero hp hg_mon hg_irr).mpr hg_der2, hg_deg⟩

/-- **Infinitude of Wilson primes in `K[X]`**: over every finite field `K` of characteristic
`p > 2`, there exist infinitely many monic irreducible Wilson primes in `K[X]`. -/
theorem infinite_wilsonPrimes {K : Type*} [Field K] [Finite K] (hp : 2 < ringChar K) :
    {℘ : K[X] | ℘.Monic ∧ Irreducible ℘ ∧ IsWilsonPrime K ℘}.Infinite := by
  choose g hg_mon hg_irr hg_wil hg_deg using fun n : ℕ ↦
    exists_monic_irreducible_wilsonPrime_of_pos (K := K) hp (Nat.succ_pos n)
  have hq_pos : 0 < Nat.card K := Nat.card_pos
  have he_strict : StrictMono (fun n : ℕ ↦ ∑ j ∈ Finset.range (n + 1), Nat.card K ^ j) :=
    strictMono_nat_of_lt_succ fun n ↦ by
      rw [Finset.sum_range_succ (n := n + 1)]
      exact Nat.lt_add_of_pos_right (pow_pos hq_pos (n + 1))
  have hg_inj : Function.Injective g := fun m n hmn ↦
    he_strict.injective (by rw [← hg_deg m, ← hg_deg n, hmn])
  exact (Set.infinite_range_of_injective hg_inj).mono
    (Set.range_subset_iff.mpr fun n ↦ ⟨hg_mon n, hg_irr n, hg_wil n⟩)

end Remarks51

/-! ### 5. Mixed Second-Derivative Characterizations and Wieferich Form -/

section MixedDerivatives

/-- **Mixed second-derivative characterizations of Wilson primes**: over a finite field `K` of
characteristic `p > 2`, for any monic irreducible `℘ : K[X]` with residue field
`L = ResField K ℘`, Teichmüller representative `θ = teichmullerRep K ℘`, and `℘L = ℘.map
(algebraMap K L)`, being a Wilson prime is equivalent to each of the mixed double-derivative
vanishing conditions combining the usual derivative, Fermat quotient, and Teichmüller difference
quotient. -/
theorem wilson_mixed_tfae {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    let L := ResField K ℘
    let _ : Field L := resFieldField hirr
    let θ := teichmullerRep K ℘
    let ℘L := ℘.map (algebraMap K L)
    [IsWilsonPrime K ℘,
     ℘ ∣ derivative (fermatQuotient K ℘ X),
     (derivative (fermatQuotient K ℘ X)).aeval θ = 0,
     ℘ ∣ fermatQuotient K ℘ (derivative ℘),
     (fermatQuotient K ℘ (derivative ℘)).aeval θ = 0,
     (derivative (teichDiffQuot θ ℘L)).eval θ = 0,
     (teichDiffQuot θ ((derivative ℘).map (algebraMap K L))).eval θ = 0,
     (fermatQuotientExt K L ℘ (teichDiffQuot θ ℘L)).eval θ = 0,
     (teichDiffQuot θ ((fermatQuotient K ℘ X).map (algebraMap K L))).eval θ = 0].TFAE := by
  intro L _ θ ℘L
  have _ : Finite L := finite_resField hirr.ne_zero
  let _ := Fintype.ofFinite L
  have hcard : Nat.card L = Nat.card K ^ ℘.natDegree := natCard_resField_eq hirr.ne_zero
  have h0_der : IsWilsonPrime K ℘ ↔ derivative (derivative ℘) = 0 :=
    isWilsonPrime_iff_derivative_derivative_eq_zero hp hmon hirr
  have h1_der : ℘ ∣ derivative (fermatQuotient K ℘ X) ↔ derivative (derivative ℘) = 0 :=
    (dvd_derivative_fermatQuotient_X_iff_dvd_derivative_derivative hp hmon hirr).trans
      (dvd_derivative_derivative_iff_eq_zero hirr)
  have h2_der : (derivative (fermatQuotient K ℘ X)).aeval θ = 0 ↔
      derivative (derivative ℘) = 0 :=
    (dvd_iff_aeval_teichmullerRep_eq_zero ℘ _).symm.trans h1_der
  have h3_der : ℘ ∣ fermatQuotient K ℘ (derivative ℘) ↔ derivative (derivative ℘) = 0 :=
    (dvd_fermatQuotient_iff_dvd_derivative hmon hirr (derivative ℘)).trans
      (dvd_derivative_derivative_iff_eq_zero hirr)
  have h4_der : (fermatQuotient K ℘ (derivative ℘)).aeval θ = 0 ↔
      derivative (derivative ℘) = 0 :=
    (dvd_iff_aeval_teichmullerRep_eq_zero ℘ _).symm.trans h3_der
  have h5_der : (derivative (teichDiffQuot θ ℘L)).eval θ = 0 ↔
      derivative (derivative ℘) = 0 := by
    have heq : (derivative (teichDiffQuot θ ℘L)).eval θ =
        (teichDiffQuotIter θ 2 ℘L).eval θ := by
      rw [← taylor_coeff_one, taylor_teichDiffQuot, coeff_divX, taylor_coeff,
        ← eval_teichDiffQuotIter_eq_eval_hasseDeriv]
    rw [heq]
    exact (wilson_tfae hp hmon hirr).out 7 2
  have h6_der : (teichDiffQuot θ ((derivative ℘).map (algebraMap K L))).eval θ = 0 ↔
      derivative (derivative ℘) = 0 := by
    rw [eval_teichDiffQuot_eq_eval_derivative, derivative_map, eval_map_algebraMap]
    exact (wilson_tfae hp hmon hirr).out 4 2
  have h7_der : (fermatQuotientExt K L ℘ (teichDiffQuot θ ℘L)).eval θ = 0 ↔
      derivative (derivative ℘) = 0 := by
    set b : L[X] := teichDiffQuot θ ℘L
    have h℘L_θ : ℘L.eval θ = 0 := eval_map_teichmullerRep K ℘
    have h℘L_split : ℘L = (X - C θ) * b := by
      have h := X_sub_C_mul_teichDiffQuot θ ℘L
      rwa [h℘L_θ, map_zero, sub_zero, eq_comm] at h
    have hb_θ_ne : b.eval θ ≠ 0 := by
      rw [eval_teichDiffQuot_eq_eval_derivative]
      dsimp only [℘L]
      rw [derivative_map, eval_map_algebraMap]
      intro h0
      have hdvd : ℘ ∣ derivative ℘ := (dvd_iff_aeval_teichmullerRep_eq_zero ℘ _).mpr h0
      exact hirr.not_isUnit
        ((isCoprime_derivative_of_irreducible hirr).isUnit_of_dvd' dvd_rfl hdvd)
    have hcop_Xb : IsCoprime (X - C θ) b := by
      refine (irreducible_X_sub_C θ).coprime_iff_not_dvd.mpr ?_
      rw [dvd_iff_isRoot, IsRoot.def]
      exact hb_θ_ne
    have hmul_ext := mul_fermatQuotientExt_eq hcard hmon hirr b
    change ℘L * fermatQuotientExt K L ℘ b = b ^ (Nat.card K ^ ℘.natDegree) - b at hmul_ext
    have hb_pow_dvd : X - C θ ∣ b ^ (Nat.card K ^ ℘.natDegree) - b := by
      rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, ← hcard, Nat.card_eq_fintype_card,
        FiniteField.pow_card, sub_self]
    have hcop_Xder : IsCoprime (X - C θ) (derivative (X - C θ)) := by
      rw [derivative_sub, derivative_X, derivative_C, sub_zero]
      exact isCoprime_one_right
    have hderiv_pow : derivative (b ^ (Nat.card K ^ ℘.natDegree)) = 0 := by
      rw [← hcard, derivative_pow, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero,
        C_0, zero_mul, zero_mul]
    have hev_iff : (fermatQuotientExt K L ℘ b).eval θ = 0 ↔ (derivative b).eval θ = 0 := by
      rw [← IsRoot.def, ← dvd_iff_isRoot, ← IsRoot.def, ← dvd_iff_isRoot]
      have hsq : X - C θ ∣ fermatQuotientExt K L ℘ b ↔
          (X - C θ) ^ 2 ∣ b ^ (Nat.card K ^ ℘.natDegree) - b := by
        rw [← hmul_ext, h℘L_split, mul_assoc, sq, mul_dvd_mul_iff_left (X_sub_C_ne_zero θ)]
        exact ⟨fun h ↦ dvd_mul_of_dvd_right h b, hcop_Xb.dvd_of_dvd_mul_left⟩
      rw [hsq, sq_dvd_iff_dvd_derivative_of_dvd hcop_Xder hb_pow_dvd, derivative_sub,
        hderiv_pow, zero_sub, dvd_neg]
    exact hev_iff.trans h5_der
  have h8_der : (teichDiffQuot θ ((fermatQuotient K ℘ X).map (algebraMap K L))).eval θ = 0 ↔
      derivative (derivative ℘) = 0 := by
    rw [eval_teichDiffQuot_eq_eval_derivative, derivative_map, eval_map_algebraMap]
    exact h2_der
  refine List.tfae_of_forall (b := derivative (derivative ℘) = 0) ?_
  rintro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0_der
  · exact h1_der
  · exact h2_der
  · exact h3_der
  · exact h4_der
  · exact h5_der
  · exact h6_der
  · exact h7_der
  · exact h8_der

/-- **Wieferich characterization of Wilson primes**: over a finite field `K` of characteristic
`p > 2`, a monic irreducible polynomial `℘ : K[X]` is a Wilson prime if and only if `℘` is a
Wieferich prime to the base `derivative ℘`. -/
theorem isWilsonPrime_iff_isWieferich_derivative {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hp : 2 < ringChar K) (hmon : ℘.Monic) (hirr : Irreducible ℘) :
    IsWilsonPrime K ℘ ↔ IsWieferich K ℘ (derivative ℘) :=
  ((wilson_mixed_tfae hp hmon hirr).out 1 4).trans
    (isWieferich_iff_dvd_fermatQuotient hmon hirr (derivative ℘)).symm

end MixedDerivatives

/-! ### 6. Concrete Non-Vacuity and Separation Benchmarks over `ZMod 3` -/

section Benchmarks

/-- Concrete non-vacuity and separation check over `ZMod 3` (`ringChar = 3 > 2`): the Artin-Schreier
cubic `℘₁ = X ^ 3 - X - 1` is a monic irreducible Wilson prime, whereas the monic irreducible
quadratic `℘₂ = X ^ 2 + 1` is not a Wilson prime. -/
theorem wilsonSupercongruence_nonvacuity_zmod_three :
    let ℘₁ : (ZMod 3)[X] := X ^ 3 - X - 1
    let ℘₂ : (ZMod 3)[X] := X ^ 2 + 1
    2 < ringChar (ZMod 3) ∧
    ℘₁.Monic ∧ Irreducible ℘₁ ∧ IsWilsonPrime (ZMod 3) ℘₁ ∧
    ℘₂.Monic ∧ Irreducible ℘₂ ∧ ¬ IsWilsonPrime (ZMod 3) ℘₂ := by
  intro ℘₁ ℘₂
  have hp : 2 < ringChar (ZMod 3) := by rw [ringChar.eq (ZMod 3) 3]; decide
  have h℘₁_eq : ℘₁ = X ^ 3 - (X + C 1) := by dsimp only [℘₁]; rw [C_1, sub_sub]
  have hdeg_lt₁ : (X + C 1 : (ZMod 3)[X]).degree < (X ^ 3 : (ZMod 3)[X]).degree := by
    rw [degree_X_pow, degree_X_add_C]; decide
  have hmon₁ : ℘₁.Monic := by rw [h℘₁_eq]; exact (monic_X_pow 3).sub_of_left hdeg_lt₁
  have hdeg₁ : ℘₁.natDegree = 3 := by
    rw [h℘₁_eq, natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hdeg_lt₁),
      natDegree_X_pow]
  have hirr₁ : Irreducible ℘₁ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg₁]; decide) fun x hx ↦ ?_
    simp only [℘₁, IsRoot, eval_sub, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)
  have hwil₁ : IsWilsonPrime (ZMod 3) ℘₁ := by
    rw [isWilsonPrime_iff_derivative_derivative_eq_zero hp hmon₁ hirr₁]
    have h3 : ((3 : ℕ) : ZMod 3) = 0 := rfl
    have hd1 : derivative ℘₁ = -1 := by
      dsimp only [℘₁]
      rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_one,
        h3, C_0, zero_mul, zero_sub, sub_zero]
    rw [hd1, map_neg, derivative_one, neg_zero]
  have hc2 : ℘₂ = X ^ 2 + C 1 := by dsimp only [℘₂]; rw [C_1]
  have hmon₂ : ℘₂.Monic := by rw [hc2]; exact monic_X_pow_add_C 1 (by decide)
  have hdeg₂ : ℘₂.natDegree = 2 := by rw [hc2]; exact natDegree_X_pow_add_C
  have hirr₂ : Irreducible ℘₂ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg₂]; decide) fun x hx ↦ ?_
    simp only [℘₂, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)
  have hnwil₂ : ¬ IsWilsonPrime (ZMod 3) ℘₂ := by
    rw [isWilsonPrime_iff_coeff_eq_zero hp hmon₂ hirr₂]
    intro h
    have h2 := h 2 (by rw [← hdeg₂, ← leadingCoeff, hmon₂.leadingCoeff]; exact one_ne_zero)
    rw [ringChar.eq (ZMod 3) 3] at h2
    omega
  exact ⟨hp, hmon₁, hirr₁, hwil₁, hmon₂, hirr₂, hnwil₂⟩

end Benchmarks

end Papers.arxiv_2211_01076

end
