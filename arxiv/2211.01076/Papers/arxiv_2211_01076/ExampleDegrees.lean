module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh S Thakur, "Fermat-Wilson
   Supercongruences, arithmetic derivatives and strange factorizations", arXiv:2211.01076 (v1),
   https://arxiv.org/abs/2211.01076v1, DOI: https://doi.org/10.5802/jtnb.1285. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2211_01076.Factorizations

import Papers.arxiv_2211_01076.FermatSupercongruence

/-!
# Example Degrees, Irreducible Counts, and Low-Degree Factorizations

Over finite fields `K`, this module formalizes the quantitative examples in Subsection 7.4 of
Dinesh S. Thakur, *Fermat-Wilson Supercongruences, arithmetic derivatives and strange
factorizations*, Journal de Théorie des Nombres de Bordeaux (2024), `arXiv:2211.01076` (v1):

1. **Non-existence of special Wilson primes for `q = 4, d = 4, c = 1`**:
   `no_specialWilson_card_four_derivative`, `no_specialWilson_card_four`, and
   `no_specialWilson_galoisField_two_two`.
2. **Gauss irreducible polynomial counts**:
   `monicIrreducibleCount_zmod_three_six` (`116` monic irreducibles of degree `6` over `ZMod 3`)
   and `monicIrreducibleCount_zmod_two_fourteen` (`1161` monic irreducibles of degree `14` over
   `ZMod 2`).
3. **General and concrete degrees of `carlitzL K n ± C c` and `-derivative (carlitzL (ZMod 3) 5)`**:
   `natDegree_carlitzL_add_C`, `natDegree_carlitzL_sub_C`,
   `natDegree_carlitzL_five_add_C_zmod_three`, `natDegree_carlitzL_five_sub_C_zmod_three`,
   `natDegree_neg_derivative_carlitzL_five_zmod_three` (`360`), and
   `natDegree_carlitzL_thirteen_add_one_zmod_two` (proving degree `16382 ≠ 8192`).
4. **Small-degree multiplicities in `-derivative (carlitzL (ZMod 3) 5)`**:
   exact multiplicity `4` for every linear polynomial `X - C c`
   (`pow_four_dvd_neg_derivative_carlitzL_five_linear`) and exact multiplicity `1` for every monic
   irreducible quadratic `℘` (`dvd_neg_derivative_carlitzL_five_deg_two`).
5. **Joint non-vacuity benchmark**: `exampleDegrees_nonvacuity`.

## Main declarations

* `no_specialWilson_card_four_derivative`, `no_specialWilson_card_four`,
  `no_specialWilson_galoisField_two_two`.
* `monicIrreducibleCount_zmod_three_six`, `monicIrreducibleCount_zmod_two_fourteen`.
* `natDegree_carlitzL_add_C`, `natDegree_carlitzL_sub_C`,
  `natDegree_carlitzL_five_add_C_zmod_three`, `natDegree_carlitzL_five_sub_C_zmod_three`,
  `natDegree_neg_derivative_carlitzL_five_zmod_three`,
  `natDegree_carlitzL_thirteen_add_one_zmod_two`.
* `pow_four_dvd_neg_derivative_carlitzL_five_linear`,
  `dvd_neg_derivative_carlitzL_five_deg_two`, `exampleDegrees_nonvacuity`.

## Source correspondence

* `main.tex`, Subsection 7.4 (`Examples`), `arXiv:2211.01076v1`:
  * Example (0): `no_specialWilson_card_four_derivative`, `no_specialWilson_card_four`,
    `no_specialWilson_galoisField_two_two`.
  * Example (1): `monicIrreducibleCount_zmod_three_six`,
    `natDegree_carlitzL_five_add_C_zmod_three`, `natDegree_carlitzL_five_sub_C_zmod_three`,
    `natDegree_neg_derivative_carlitzL_five_zmod_three`,
    `pow_four_dvd_neg_derivative_carlitzL_five_linear`,
    `dvd_neg_derivative_carlitzL_five_deg_two`.
  * Example (2): `monicIrreducibleCount_zmod_two_fourteen`,
    `natDegree_carlitzL_thirteen_add_one_zmod_two`.
-/

public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Non-Existence of Special Wilson Primes for `q = 4, d = 4, c = 1` -/

section CardFour

private lemma ringChar_eq_two_of_natCard_eq_four {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) : ringChar K = 2 := by
  let _ := Fintype.ofFinite K
  obtain ⟨p, _, k, hp_prime, hk⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card, hcard] at hk
  have hp_dvd : p ∣ 2 * 2 := by
    rw [show (2 * 2 : ℕ) = 4 from rfl, hk]
    exact dvd_pow_self p k.ne_zero
  have hp2 : p ∣ 2 := (hp_prime.dvd_mul.mp hp_dvd).elim id id
  have hp_eq : p = 2 := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp hp2
  subst hp_eq
  exact ringChar.eq K 2

private lemma not_isRoot_of_irreducible_natDegree_four {K : Type*} [Field K] {℘ : K[X]}
    (hirr : Irreducible ℘) (hdeg : ℘.natDegree = 4) (r : K) : ℘.eval r ≠ 0 := fun hroot ↦ by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  rcases hirr.isUnit_or_isUnit hq with hu | hu
  · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
  · have hq0 : q ≠ 0 := hu.ne_zero
    rw [hq, natDegree_mul (X_sub_C_ne_zero r) hq0, natDegree_X_sub_C,
      natDegree_eq_zero_of_isUnit hu, add_zero] at hdeg
    omega

/-- Over any field `K` of cardinality `4`, no monic irreducible polynomial `℘ : K[X]` of degree
`4` has formal derivative `1`. -/
theorem no_specialWilson_card_four_derivative {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hdeg : ℘.natDegree = 4) :
    derivative ℘ ≠ C 1 := by
  intro hder
  have hchar : ringChar K = 2 := ringChar_eq_two_of_natCard_eq_four hcard
  have _ : CharP K 2 := hchar ▸ ringChar.charP K
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have h2KX : (2 : K[X]) = 0 := by rw [← map_ofNat C 2, h2K, C_0]
  obtain ⟨a, ha⟩ := (derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X ℘ 1).mp hder
  rw [hchar, C_1, one_mul] at ha
  have ha2_eq : a ^ 2 = ℘ - X := eq_sub_of_add_eq ha.symm
  have ha2_ne : a ^ 2 ≠ 0 := by
    rw [ha2_eq]
    intro h0
    have h℘X : ℘ = X := sub_eq_zero.mp h0
    rw [h℘X, natDegree_X] at hdeg
    omega
  have ha_ne : a ≠ 0 := fun h0 ↦ ha2_ne (by rw [h0, zero_pow two_ne_zero])
  have hX_lt : (X : K[X]).natDegree < ℘.natDegree := by rw [natDegree_X, hdeg]; decide
  have ha2_deg : (a ^ 2).natDegree = 4 := by
    rw [ha2_eq, natDegree_sub_eq_left_of_natDegree_lt hX_lt, hdeg]
  have ha_deg : a.natDegree = 2 := by
    have hpow := natDegree_pow' (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr ha_ne))
    rw [ha2_deg] at hpow
    omega
  have hdeg_X_lt_a2 : (X : K[X]).degree < (a ^ 2).degree := by
    rw [degree_eq_natDegree X_ne_zero, degree_eq_natDegree ha2_ne, natDegree_X, ha2_deg]
    exact WithBot.coe_lt_coe.mpr (by decide)
  have ha_lc_sq : a.leadingCoeff ^ 2 = 1 := by
    have hlc := congrArg leadingCoeff ha
    rw [hmon.leadingCoeff, leadingCoeff_add_of_degree_lt' hdeg_X_lt_a2,
      leadingCoeff_pow' (pow_ne_zero 2 (leadingCoeff_ne_zero.mpr ha_ne))] at hlc
    exact hlc.symm
  have ha_mon : a.Monic := by
    have hsq0 : (a.leadingCoeff - 1) ^ 2 = 0 := by
      calc (a.leadingCoeff - 1) ^ 2
        _ = a.leadingCoeff ^ 2 - 1 - 2 * a.leadingCoeff + 2 := by ring
        _ = 1 - 1 - 0 * a.leadingCoeff + 0 := by rw [ha_lc_sq, h2K]
        _ = 0 := by ring
    exact sub_eq_zero.mp (mul_self_eq_zero.mp (by rwa [← sq]))
  set u : K := a.coeff 1
  set v : K := a.coeff 0
  have ha_form : a = X ^ 2 + C u * X + C v := by
    have hsum := a.as_sum_range_C_mul_X_pow
    rw [ha_deg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hsum
    have hlc2 : a.coeff 2 = 1 := by rw [← ha_deg]; exact ha_mon.coeff_natDegree
    rw [hlc2, C_1, one_mul, pow_zero, mul_one, pow_one] at hsum
    rw [hsum]
    ring
  have h℘_form : ℘ = X ^ 4 + C (u ^ 2) * X ^ 2 + X + C (v ^ 2) := by
    have hsq : (X ^ 2 + C u * X + C v) ^ 2 =
        X ^ 4 + C (u ^ 2) * X ^ 2 + C (v ^ 2) +
          2 * (C u * X ^ 3 + C v * X ^ 2 + C (u * v) * X) := by
      simp only [C_pow, C_mul]
      ring
    rw [ha, ha_form, hsq, h2KX, zero_mul, add_zero]
    ring
  let _ := Fintype.ofFinite K
  have hcard_fin : Fintype.card K = 4 := (Nat.card_eq_fintype_card.symm.trans hcard)
  have hpow4 : ∀ x : K, x ^ 4 = x := fun x ↦ by
    simpa only [hcard_fin] using FiniteField.pow_card x
  have hadd_self : ∀ x : K, x + x = 0 := fun x ↦ by
    calc x + x = 2 * x := by ring
      _ = 0 := by rw [h2K, zero_mul]
  by_cases hu0 : u = 0
  · by_cases hv0 : v = 0
    · refine not_isRoot_of_irreducible_natDegree_four hirr hdeg 0 ?_
      rw [h℘_form, hu0, hv0]
      simp
    · obtain ⟨y, hy0, hy1⟩ : ∃ y : K, y ≠ 0 ∧ y ≠ 1 := by
        classical
        have hsub : 2 ≤ (Finset.univ \ ({0, 1} : Finset K)).card := by
          have hle : ({0, 1} : Finset K).card ≤ 2 := Finset.card_le_two
          have hs := Finset.card_sdiff_add_card_inter (Finset.univ : Finset K) ({0, 1} : Finset K)
          rw [Finset.card_univ, hcard_fin, Finset.inter_comm, Finset.inter_univ] at hs
          omega
        obtain ⟨y, hy⟩ :=
          Finset.card_pos.mp (by omega : 0 < (Finset.univ \ ({0, 1} : Finset K)).card)
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
        exact ⟨y, hy.2.1, hy.2.2⟩
      have hy_rel : y ^ 2 + y = 1 := by
        have hfac : y * (y - 1) * (y ^ 2 + y + 1) = y ^ 4 - y := by ring
        rw [hpow4 y, sub_self] at hfac
        have h0 : y ^ 2 + y + 1 = 0 :=
          ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hy0 (sub_ne_zero.mpr hy1)))
        calc y ^ 2 + y = (y ^ 2 + y + 1) - 1 := by ring
          _ = 0 - 1 := by rw [h0]
          _ = 1 := by
            calc (0 : K) - 1 = 1 - (1 + 1) := by ring
              _ = 1 := by rw [hadd_self 1, sub_zero]
      set b : K := v ^ 2
      set c : K := b ^ 2 * y
      have hv3 : v ^ 3 = 1 := by
        simpa only [hcard_fin] using FiniteField.pow_card_sub_one_eq_one v hv0
      have hb3 : b ^ 3 = 1 := by
        calc b ^ 3 = (v ^ 3) ^ 2 := by dsimp only [b]; ring
          _ = 1 := by rw [hv3, one_pow]
      have hb4 : b ^ 4 = b := hpow4 b
      have hc_rel : c ^ 2 + b ^ 2 * c = v ^ 2 := by
        calc c ^ 2 + b ^ 2 * c
          _ = b ^ 4 * (y ^ 2 + y) := by dsimp only [c]; ring
          _ = b * 1 := by rw [hb4, hy_rel]
          _ = v ^ 2 := by rw [mul_one]
      let P : K[X] := X ^ 2 + C b * X + C c
      let Q : K[X] := X ^ 2 + C b * X + C (c + b ^ 2)
      have hPQ : P * Q = ℘ := by
        have hid : P * Q - (X ^ 4 + X + C (v ^ 2)) =
            C (b ^ 3 - 1) * X + C (c ^ 2 + b ^ 2 * c - v ^ 2) +
              2 * (C b * X ^ 3 + C (c + b ^ 2) * X ^ 2 + C (b * c) * X) := by
          dsimp only [P, Q]
          simp only [C_add, C_sub, C_pow, C_mul, C_1]
          ring
        rw [hb3, sub_self, hc_rel, sub_self, C_0, zero_mul, zero_add, zero_add, h2KX, zero_mul,
          sub_eq_zero] at hid
        rw [hid, h℘_form, hu0, zero_pow two_ne_zero, C_0, zero_mul, add_zero]
      have hP_deg : P.natDegree = 2 := by
        have hlt : (C b * X + C c : K[X]).degree < (X ^ 2 : K[X]).degree := by
          rw [degree_X_pow]
          exact lt_of_le_of_lt (degree_add_le _ _)
            (max_lt ((degree_C_mul_X_le b).trans_lt (WithBot.coe_lt_coe.mpr (by decide)))
              ((degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr (by decide))))
        have hP_eq : P = X ^ 2 + (C b * X + C c) := by dsimp only [P]; ring
        rw [hP_eq, natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]
      have hQ_deg : Q.natDegree = 2 := by
        have hlt : (C b * X + C (c + b ^ 2) : K[X]).degree < (X ^ 2 : K[X]).degree := by
          rw [degree_X_pow]
          exact lt_of_le_of_lt (degree_add_le _ _)
            (max_lt ((degree_C_mul_X_le b).trans_lt (WithBot.coe_lt_coe.mpr (by decide)))
              ((degree_C_le).trans_lt (WithBot.coe_lt_coe.mpr (by decide))))
        have hQ_eq : Q = X ^ 2 + (C b * X + C (c + b ^ 2)) := by dsimp only [Q]; ring
        rw [hQ_eq, natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]
      rcases hirr.isUnit_or_isUnit hPQ.symm with hu | hu
      · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [hP_deg]; exact two_ne_zero)
      · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [hQ_deg]; exact two_ne_zero)
  · refine not_isRoot_of_irreducible_natDegree_four hirr hdeg (v * u⁻¹) ?_
    rw [h℘_form, eval_add, eval_add, eval_add, eval_pow, eval_mul, eval_C, eval_pow, eval_X,
      eval_C, hpow4 (v * u⁻¹)]
    have huv : u ^ 2 * (v * u⁻¹) ^ 2 = v ^ 2 := by
      calc u ^ 2 * (v * u⁻¹) ^ 2 = (u * u⁻¹) ^ 2 * v ^ 2 := by ring
        _ = 1 ^ 2 * v ^ 2 := by rw [mul_inv_cancel₀ hu0]
        _ = v ^ 2 := by ring
    calc v * u⁻¹ + u ^ 2 * (v * u⁻¹) ^ 2 + v * u⁻¹ + v ^ 2
      _ = (v * u⁻¹ + v * u⁻¹) + (v ^ 2 + v ^ 2) := by rw [huv]; ring
      _ = 0 := by rw [hadd_self, hadd_self, add_zero]

/-- **Example 7.4(0) (`q = 4, d = 4, c = 1`)**: over any field `K` of cardinality `4`, no monic
irreducible polynomial `℘ : K[X]` of degree `4` divides `carlitzL K 3 - C 1`. -/
theorem no_specialWilson_card_four {K : Type*} [Field K] [Finite K]
    (hcard : Nat.card K = 4) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hdeg : ℘.natDegree = 4) :
    ¬ (℘ ∣ carlitzL K 3 - C 1) := by
  intro hdvd
  have hchar : ringChar K = 2 := ringChar_eq_two_of_natCard_eq_four hcard
  have _ : CharP K 2 := hchar ▸ ringChar.charP K
  have h2K : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hneg1 : (-1 : K) = 1 := by
    calc (-1 : K) = 1 - 2 := by ring
      _ = 1 := by rw [h2K, sub_zero]
  have hder : derivative ℘ = (-1 : K[X]) ^ (4 - 1) * C (1 : K) :=
    ((specialWilson_tfae (by decide : 1 < 4) one_ne_zero hmon hirr hdeg).out 1 3).mp hdvd
  have hder1 : derivative ℘ = C (1 : K) := by
    rw [hder, ← C_1, ← C_neg, hneg1, C_1, one_pow, one_mul]
  exact no_specialWilson_card_four_derivative hcard hmon hirr hdeg hder1

/-- Explicit `GaloisField 2 2` instantiation of `no_specialWilson_card_four`. -/
theorem no_specialWilson_galoisField_two_two {℘ : (GaloisField 2 2)[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘) (hdeg : ℘.natDegree = 4) :
    ¬ (℘ ∣ carlitzL (GaloisField 2 2) 3 - C 1) :=
  no_specialWilson_card_four (by rw [GaloisField.card 2 2 (by decide)]; norm_num) hmon hirr hdeg

end CardFour

/-! ### 2. Gauss Irreducible Counts in Examples 7.4(1)–(2) -/

section IrreducibleCounts

/-- **Example 7.4(1)**: over `ZMod 3`, there are `116` monic irreducible polynomials of degree
`6`. -/
theorem monicIrreducibleCount_zmod_three_six : monicIrreducibleCount (ZMod 3) 6 = 116 := by
  have hsum := sum_divisors_mul_monicIrreducibleCount (ZMod 3) (by decide : 0 < 6)
  have hdiv : (6 : ℕ).divisors = {1, 2, 3, 6} := by decide
  rw [hdiv] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at hsum
  have h1 : monicIrreducibleCount (ZMod 3) 1 = 3 := by
    rw [monicIrreducibleCount_one, Nat.card_zmod]
  have h2 : 2 * monicIrreducibleCount (ZMod 3) 2 = 6 := by
    rw [two_mul_monicIrreducibleCount_two, Nat.card_zmod]; norm_num
  have h3 : 3 * monicIrreducibleCount (ZMod 3) 3 = 24 := by
    rw [prime_mul_monicIrreducibleCount (ZMod 3) Nat.prime_three, Nat.card_zmod]; norm_num
  rw [one_mul, h1, h2, h3, Nat.card_zmod] at hsum
  omega

/-- **Example 7.4(2)**: over `ZMod 2`, there are `1161` monic irreducible polynomials of degree
`14`. -/
theorem monicIrreducibleCount_zmod_two_fourteen : monicIrreducibleCount (ZMod 2) 14 = 1161 := by
  have hsum := sum_divisors_mul_monicIrreducibleCount (ZMod 2) (by decide : 0 < 14)
  have hdiv : (14 : ℕ).divisors = {1, 2, 7, 14} := by decide
  rw [hdiv] at hsum
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at hsum
  have h1 : monicIrreducibleCount (ZMod 2) 1 = 2 := by
    rw [monicIrreducibleCount_one, Nat.card_zmod]
  have h2 : 2 * monicIrreducibleCount (ZMod 2) 2 = 2 := by
    rw [two_mul_monicIrreducibleCount_two, Nat.card_zmod]; norm_num
  have h7 : 7 * monicIrreducibleCount (ZMod 2) 7 = 126 := by
    rw [prime_mul_monicIrreducibleCount (ZMod 2) (by decide : Nat.Prime 7), Nat.card_zmod]
    norm_num
  rw [one_mul, h1, h2, h7, Nat.card_zmod] at hsum
  omega

end IrreducibleCounts

/-! ### 3. General and Concrete Polynomial Degrees -/

section Degrees

/-- Over any finite field `K`, for `1 ≤ n` and any `c : K`, `carlitzL K n + C c` has degree
`∑ i ∈ Finset.range n, Nat.card K ^ (i + 1)`. -/
theorem natDegree_carlitzL_add_C {K : Type*} [Field K] [Finite K] {n : ℕ} (hn : 1 ≤ n)
    (c : K) :
    (carlitzL K n + C c).natDegree = ∑ i ∈ Finset.range n, Nat.card K ^ (i + 1) := by
  have hpos : 0 < (carlitzL K n).natDegree := by
    rw [natDegree_carlitzL]
    have hle : Nat.card K ^ (0 + 1) ≤ ∑ i ∈ Finset.range n, Nat.card K ^ (i + 1) :=
      Finset.single_le_sum (f := fun i ↦ Nat.card K ^ (i + 1)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr hn)
    rw [zero_add, pow_one] at hle
    have hq : 1 < Nat.card K := Finite.one_lt_card
    omega
  rw [← natDegree_carlitzL K n]
  exact natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_C]; exact hpos)

/-- Over any finite field `K`, for `1 ≤ n` and any `c : K`, `carlitzL K n - C c` has degree
`∑ i ∈ Finset.range n, Nat.card K ^ (i + 1)`. -/
theorem natDegree_carlitzL_sub_C {K : Type*} [Field K] [Finite K] {n : ℕ} (hn : 1 ≤ n)
    (c : K) :
    (carlitzL K n - C c).natDegree = ∑ i ∈ Finset.range n, Nat.card K ^ (i + 1) := by
  rw [sub_eq_add_neg, ← C_neg]
  exact natDegree_carlitzL_add_C hn (-c)

/-- **Example 7.4(1)**: over `ZMod 3`, `carlitzL (ZMod 3) 5 + C c` has degree `363`. -/
theorem natDegree_carlitzL_five_add_C_zmod_three (c : ZMod 3) :
    (carlitzL (ZMod 3) 5 + C c).natDegree = 363 := by
  rw [natDegree_carlitzL_add_C (by decide : 1 ≤ 5) c, Nat.card_zmod]
  decide

/-- **Example 7.4(1)**: over `ZMod 3`, `carlitzL (ZMod 3) 5 - C c` has degree `363`. -/
theorem natDegree_carlitzL_five_sub_C_zmod_three (c : ZMod 3) :
    (carlitzL (ZMod 3) 5 - C c).natDegree = 363 := by
  rw [natDegree_carlitzL_sub_C (by decide : 1 ≤ 5) c, Nat.card_zmod]
  decide

private lemma degree_mul_X_pow_sub_X_sub_le {R : Type*} [CommRing R] {r : R[X]}
    {m n d : ℕ} (hn : 1 ≤ n) (hr : r.degree ≤ (d : WithBot ℕ)) :
    ((X ^ m + r) * (X ^ n - X) - X ^ (m + n)).degree ≤
      ((max (d + n) (m + 1) : ℕ) : WithBot ℕ) := by
  have hid : (X ^ m + r) * (X ^ n - X) - X ^ (m + n) = r * (X ^ n - X) - X ^ (m + 1) := by
    rw [pow_add, pow_succ]
    ring
  rw [hid]
  refine le_trans (degree_sub_le _ _) (max_le ?_ ?_)
  · have hXn : (X ^ n - X : R[X]).degree ≤ (n : WithBot ℕ) :=
      le_trans (degree_sub_le _ _)
        (max_le (degree_X_pow_le n) (degree_X_le.trans (WithBot.coe_le_coe.mpr hn)))
    calc (r * (X ^ n - X)).degree
      _ ≤ r.degree + (X ^ n - X : R[X]).degree := degree_mul_le r _
      _ ≤ (d : WithBot ℕ) + (n : WithBot ℕ) := add_le_add hr hXn
      _ ≤ ((max (d + n) (m + 1) : ℕ) : WithBot ℕ) := by
        rw [← Nat.cast_add]
        exact WithBot.coe_le_coe.mpr (le_max_left _ _)
  · exact (degree_X_pow_le (m + 1)).trans (WithBot.coe_le_coe.mpr (le_max_right _ _))

/-- **Example 7.4(1)**: over `ZMod 3`, `-derivative (carlitzL (ZMod 3) 5)` has degree `360`. -/
theorem natDegree_neg_derivative_carlitzL_five_zmod_three :
    (-derivative (carlitzL (ZMod 3) 5)).natDegree = 360 := by
  have hbr : ∀ k : ℕ, bracketPoly (ZMod 3) k = X ^ (3 ^ k) - X := fun k ↦ by
    rw [bracketPoly_def, Nat.card_zmod]
  set b2 := bracketPoly (ZMod 3) 2
  set b3 := bracketPoly (ZMod 3) 3
  set b4 := bracketPoly (ZMod 3) 4
  set b5 := bracketPoly (ZMod 3) 5
  have hb2 : (b2 - X ^ 9).degree ≤ (1 : WithBot ℕ) := by
    rw [show b2 - X ^ 9 = -X from by dsimp only [b2]; rw [hbr 2]; ring, degree_neg]
    exact degree_X_le
  have hb3 : (b2 * b3 - X ^ 36).degree ≤ (28 : WithBot ℕ) := by
    have heq : b2 = X ^ 9 + (b2 - X ^ 9) := by ring
    have hb3_eq : b3 = X ^ 27 - X := by dsimp only [b3]; rw [hbr 3]; norm_num
    rw [heq, hb3_eq]
    exact degree_mul_X_pow_sub_X_sub_le (m := 9) (n := 27) (d := 1) (by decide) hb2
  have hb4 : (b2 * b3 * b4 - X ^ 117).degree ≤ (109 : WithBot ℕ) := by
    have heq : b2 * b3 = X ^ 36 + (b2 * b3 - X ^ 36) := by ring
    have hb4_eq : b4 = X ^ 81 - X := by dsimp only [b4]; rw [hbr 4]; norm_num
    rw [heq, hb4_eq]
    exact degree_mul_X_pow_sub_X_sub_le (m := 36) (n := 81) (d := 28) (by decide) hb3
  have hb5 : (b2 * b3 * b4 * b5 - X ^ 360).degree ≤ (352 : WithBot ℕ) := by
    have heq : b2 * b3 * b4 = X ^ 117 + (b2 * b3 * b4 - X ^ 117) := by ring
    have hb5_eq : b5 = X ^ 243 - X := by dsimp only [b5]; rw [hbr 5]; norm_num
    rw [heq, hb5_eq]
    exact degree_mul_X_pow_sub_X_sub_le (m := 117) (n := 243) (d := 109) (by decide) hb4
  set E := (b2 * b3 * b4 * b5 - X ^ 360) * (X ^ 3 - X)
  have hL5 : carlitzL (ZMod 3) 5 = (X ^ 363 - X ^ 361) + E := by
    have hprod : carlitzL (ZMod 3) 5 = bracketPoly (ZMod 3) 1 * (b2 * b3 * b4 * b5) := by
      simp only [carlitzL_succ, carlitzL_zero, mul_one, b2, b3, b4, b5]
      ring
    rw [hprod, hbr 1]
    dsimp only [E]
    ring
  have hE_deg : E.degree ≤ (355 : WithBot ℕ) := by
    have hX3 : (X ^ 3 - X : (ZMod 3)[X]).degree ≤ (3 : WithBot ℕ) :=
      le_trans (degree_sub_le _ _)
        (max_le (degree_X_pow_le 3) (degree_X_le.trans (WithBot.coe_le_coe.mpr (by decide))))
    calc E.degree
      _ ≤ (b2 * b3 * b4 * b5 - X ^ 360).degree + (X ^ 3 - X : (ZMod 3)[X]).degree :=
        degree_mul_le _ _
      _ ≤ (352 : WithBot ℕ) + (3 : WithBot ℕ) := add_le_add hb5 hX3
      _ = (355 : WithBot ℕ) := by norm_cast
  have hder_lead : -derivative (X ^ 363 - X ^ 361 : (ZMod 3)[X]) = X ^ 360 := by
    rw [derivative_sub, derivative_X_pow, derivative_X_pow]
    have h363 : (363 : ZMod 3) = 0 := by decide
    have h361 : (361 : ZMod 3) = 1 := by decide
    simp only [Nat.cast_ofNat, h363, h361, C_0, C_1, zero_mul, one_mul, zero_sub, neg_neg]
  have hder_E : (-derivative E).degree < (X ^ 360 : (ZMod 3)[X]).degree := by
    rw [degree_neg, degree_X_pow]
    exact lt_of_le_of_lt (degree_derivative_le.trans hE_deg) (WithBot.coe_lt_coe.mpr (by decide))
  have hsplit : -derivative (carlitzL (ZMod 3) 5) = X ^ 360 + (-derivative E) := by
    rw [hL5, derivative_add, neg_add, hder_lead]
  rw [hsplit, natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hder_E), natDegree_X_pow]

/-- **Example 7.4(2) degree refutation**: over `ZMod 2`, `carlitzL (ZMod 2) 13 + 1` has degree
`16382` (and not `8192`). -/
theorem natDegree_carlitzL_thirteen_add_one_zmod_two :
    (carlitzL (ZMod 2) 13 + 1).natDegree = 16382 ∧
      (carlitzL (ZMod 2) 13 + 1).natDegree ≠ 8192 := by
  have hdeg : (carlitzL (ZMod 2) 13 + 1).natDegree = 16382 := by
    rw [← C_1, natDegree_carlitzL_add_C (by decide : 1 ≤ 13) 1, Nat.card_zmod]
    decide
  exact ⟨hdeg, by omega⟩

end Degrees

/-! ### 4. Small-Degree Multiplicities in `-derivative (carlitzL (ZMod 3) 5)` -/

section Multiplicities

private lemma neg_derivative_carlitzL_five_eq (K : Type*) [Field K] [Finite K] :
    -derivative (carlitzL K 5) =
      bracketPoly K 2 * bracketPoly K 3 * bracketPoly K 4 * bracketPoly K 5 +
      bracketPoly K 1 * bracketPoly K 3 * bracketPoly K 4 * bracketPoly K 5 +
      bracketPoly K 1 * bracketPoly K 2 * bracketPoly K 4 * bracketPoly K 5 +
      bracketPoly K 1 * bracketPoly K 2 * bracketPoly K 3 * bracketPoly K 5 +
      bracketPoly K 1 * bracketPoly K 2 * bracketPoly K 3 * bracketPoly K 4 := by
  have hL5 : carlitzL K 5 =
      bracketPoly K 5 * (bracketPoly K 4 * (bracketPoly K 3 *
        (bracketPoly K 2 * bracketPoly K 1))) := by
    simp only [carlitzL_succ, carlitzL_zero, mul_one]
  rw [hL5, derivative_mul, derivative_mul, derivative_mul, derivative_mul,
    derivative_bracketPoly K (by decide : 1 ≤ 5),
    derivative_bracketPoly K (by decide : 1 ≤ 4),
    derivative_bracketPoly K (by decide : 1 ≤ 3),
    derivative_bracketPoly K (by decide : 1 ≤ 2),
    derivative_bracketPoly K (by decide : 1 ≤ 1)]
  ring

private lemma neg_derivative_carlitzL_five_comp_X_add_C (c : ZMod 3) :
    (-derivative (carlitzL (ZMod 3) 5)).comp (X + C c) = -derivative (carlitzL (ZMod 3) 5) := by
  have hcomp := carlitzL_comp_X_add_C (ZMod 3) 5 c
  have hder : (derivative (carlitzL (ZMod 3) 5)).comp (X + C c) =
      derivative (carlitzL (ZMod 3) 5) := by
    calc (derivative (carlitzL (ZMod 3) 5)).comp (X + C c)
      _ = derivative (X + C c) * (derivative (carlitzL (ZMod 3) 5)).comp (X + C c) := by
        rw [derivative_add, derivative_X, derivative_C, add_zero, one_mul]
      _ = derivative ((carlitzL (ZMod 3) 5).comp (X + C c)) := (derivative_comp _ _).symm
      _ = derivative (carlitzL (ZMod 3) 5) := by rw [hcomp]
  rw [neg_comp, hder]

/-- **Example 7.4(1)**: over `ZMod 3`, every linear polynomial `X - C c` divides
`-derivative (carlitzL (ZMod 3) 5)` with exact multiplicity `4`. -/
theorem pow_four_dvd_neg_derivative_carlitzL_five_linear (c : ZMod 3) :
    (X - C c) ^ 4 ∣ -derivative (carlitzL (ZMod 3) 5) ∧
      ¬ ((X - C c) ^ 5 ∣ -derivative (carlitzL (ZMod 3) 5)) := by
  have htrans : ∀ m : ℕ, (X - C c) ^ m ∣ -derivative (carlitzL (ZMod 3) 5) ↔
      X ^ m ∣ -derivative (carlitzL (ZMod 3) 5) := fun m ↦ by
    have hX : taylorEquiv c ((X - C c) ^ m) = X ^ m := by
      change ((X - C c) ^ m).comp (X + C c) = X ^ m
      rw [pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    have hf : taylorEquiv c (-derivative (carlitzL (ZMod 3) 5)) =
        -derivative (carlitzL (ZMod 3) 5) := neg_derivative_carlitzL_five_comp_X_add_C c
    rw [← map_dvd_iff (taylorEquiv c), hX, hf]
  rw [htrans 4, htrans 5]
  have hX_dvd_br : ∀ k : ℕ, 1 ≤ k → (X : (ZMod 3)[X]) ∣ bracketPoly (ZMod 3) k := fun k hk ↦ by
    rw [bracketPoly_def, Nat.card_zmod]
    have hpow : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by decide)
    rw [← Nat.sub_add_cancel hpow, pow_succ]
    exact dvd_sub (dvd_mul_left X _) dvd_rfl
  have hsum := neg_derivative_carlitzL_five_eq (ZMod 3)
  have hdvd4 : (X : (ZMod 3)[X]) ^ 4 ∣ -derivative (carlitzL (ZMod 3) 5) := by
    rw [hsum]
    have h1 := hX_dvd_br 1 (by decide)
    have h2 := hX_dvd_br 2 (by decide)
    have h3 := hX_dvd_br 3 (by decide)
    have h4 := hX_dvd_br 4 (by decide)
    have h5 := hX_dvd_br 5 (by decide)
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h2 h3) h4) h5
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h3) h4) h5
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h4) h5
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h3) h5
    · rw [show (4 : ℕ) = 1 + 1 + 1 + 1 from rfl, pow_add, pow_add, pow_add, pow_one]
      exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h1 h2) h3) h4
  refine ⟨hdvd4, fun hdvd5 ↦ ?_⟩
  let I : Ideal (ZMod 3)[X] := Ideal.span {(X : (ZMod 3)[X]) ^ 5}
  let mk : (ZMod 3)[X] →+* (ZMod 3)[X] ⧸ I := Ideal.Quotient.mk I
  have hx5 : mk X ^ 5 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hmk_br_ge : ∀ k : ℕ, 2 ≤ k → mk (bracketPoly (ZMod 3) k) = -mk X := fun k hk ↦ by
    rw [bracketPoly_def, Nat.card_zmod, map_sub, map_pow]
    have hpow : 5 ≤ 3 ^ k := by
      calc 5 ≤ 3 ^ 2 := by decide
        _ ≤ 3 ^ k := Nat.pow_le_pow_right (by decide) hk
    rw [← Nat.add_sub_cancel' hpow, pow_add, hx5, zero_mul, zero_sub]
  have hmk_br1 : mk (bracketPoly (ZMod 3) 1) = mk X ^ 3 - mk X := by
    rw [bracketPoly_def, Nat.card_zmod, pow_one, map_sub, map_pow]
  have hterm_ge : (mk X ^ 3 - mk X) * (-mk X) * (-mk X) * (-mk X) = mk X ^ 4 := by
    have hx6 : mk X ^ 6 = 0 := by rw [pow_succ, hx5, zero_mul]
    calc (mk X ^ 3 - mk X) * (-mk X) * (-mk X) * (-mk X)
      _ = -(mk X ^ 6) + mk X ^ 4 := by ring
      _ = mk X ^ 4 := by rw [hx6, neg_zero, zero_add]
  have hmk_lhs : mk (-derivative (carlitzL (ZMod 3) 5)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hdvd5)
  have hmk_rhs : mk (-derivative (carlitzL (ZMod 3) 5)) = 5 * mk X ^ 4 := by
    rw [hsum, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul,
      map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
      hmk_br1, hmk_br_ge 2 (by decide), hmk_br_ge 3 (by decide), hmk_br_ge 4 (by decide),
      hmk_br_ge 5 (by decide), hterm_ge]
    ring
  rw [hmk_rhs] at hmk_lhs
  have h5_eq : (5 : (ZMod 3)[X]) = C (2 : ZMod 3) := by
    rw [← map_ofNat C 5, show (5 : ZMod 3) = 2 from by decide]
  have h5X : (X : (ZMod 3)[X]) ^ 5 ∣ C (2 : ZMod 3) * X ^ 4 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
    change mk (C (2 : ZMod 3) * X ^ 4) = 0
    rw [map_mul, map_pow, ← h5_eq, map_ofNat]
    exact hmk_lhs
  have hne : C (2 : ZMod 3) * (X : (ZMod 3)[X]) ^ 4 ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr (by decide)) (pow_ne_zero 4 X_ne_zero)
  have hle := natDegree_le_of_dvd h5X hne
  rw [natDegree_X_pow, natDegree_C_mul (by decide : (2 : ZMod 3) ≠ 0), natDegree_X_pow] at hle
  omega

/-- **Example 7.4(1)**: over `ZMod 3`, every monic irreducible quadratic `℘ : (ZMod 3)[X]` divides
`-derivative (carlitzL (ZMod 3) 5)` with exact multiplicity `1`. -/
theorem dvd_neg_derivative_carlitzL_five_deg_two {℘ : (ZMod 3)[X]} (_hmon : ℘.Monic)
    (hirr : Irreducible ℘) (hdeg : ℘.natDegree = 2) :
    ℘ ∣ -derivative (carlitzL (ZMod 3) 5) ∧ ¬ (℘ ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5)) := by
  have hdvd_br : ∀ k : ℕ, ℘ ∣ bracketPoly (ZMod 3) k ↔ 2 ∣ k := fun k ↦ by
    rw [dvd_bracketPoly_iff_natDegree_dvd hirr k, hdeg]
  have hd2 : ℘ ∣ bracketPoly (ZMod 3) 2 := (hdvd_br 2).mpr (by decide)
  have hd4 : ℘ ∣ bracketPoly (ZMod 3) 4 := (hdvd_br 4).mpr (by decide)
  have hnd1 : ¬ (℘ ∣ bracketPoly (ZMod 3) 1) := fun h ↦ by
    have := (hdvd_br 1).mp h; omega
  have hnd3 : ¬ (℘ ∣ bracketPoly (ZMod 3) 3) := fun h ↦ by
    have := (hdvd_br 3).mp h; omega
  have hnd5 : ¬ (℘ ∣ bracketPoly (ZMod 3) 5) := fun h ↦ by
    have := (hdvd_br 5).mp h; omega
  have hsum := neg_derivative_carlitzL_five_eq (ZMod 3)
  have hdvd1 : ℘ ∣ -derivative (carlitzL (ZMod 3) 5) := by
    rw [hsum]
    refine dvd_add (dvd_add (dvd_add (dvd_add ?_ ?_) ?_) ?_) ?_
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd2 _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd4 _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _) _
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd2 _) _) _
  refine ⟨hdvd1, fun hdvd2 ↦ ?_⟩
  have hterm1 : ℘ ^ 2 ∣ bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 3 *
      bracketPoly (ZMod 3) 4 * bracketPoly (ZMod 3) 5 := by
    rw [sq, show bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 3 *
        bracketPoly (ZMod 3) 4 * bracketPoly (ZMod 3) 5 =
      (bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 4) *
        (bracketPoly (ZMod 3) 3 * bracketPoly (ZMod 3) 5) from by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hd2 hd4) _
  have hterm3 : ℘ ^ 2 ∣ bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 *
      bracketPoly (ZMod 3) 4 * bracketPoly (ZMod 3) 5 := by
    rw [sq, show bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 *
        bracketPoly (ZMod 3) 4 * bracketPoly (ZMod 3) 5 =
      (bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 4) *
        (bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 5) from by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hd2 hd4) _
  have hterm5 : ℘ ^ 2 ∣ bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 *
      bracketPoly (ZMod 3) 3 * bracketPoly (ZMod 3) 4 := by
    rw [sq, show bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 2 *
        bracketPoly (ZMod 3) 3 * bracketPoly (ZMod 3) 4 =
      (bracketPoly (ZMod 3) 2 * bracketPoly (ZMod 3) 4) *
        (bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 3) from by ring]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hd2 hd4) _
  have hrem : ℘ ^ 2 ∣ bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 3 *
      bracketPoly (ZMod 3) 5 * (bracketPoly (ZMod 3) 4 + bracketPoly (ZMod 3) 2) := by
    have hsub := dvd_sub hdvd2 (dvd_add (dvd_add hterm1 hterm3) hterm5)
    convert hsub using 1
    rw [hsum]
    ring
  obtain ⟨Q₂, hQ₂⟩ := hd2
  have hnd_Q₂ : ¬ (℘ ∣ Q₂) := fun hQ ↦
    hirr.not_isUnit (squarefree_bracketPoly (ZMod 3) (by decide : 1 ≤ 2) ℘
      (by rcases hQ with ⟨R, rfl⟩; exact ⟨R, by rw [hQ₂]; ring⟩))
  have hbr2 : bracketPoly (ZMod 3) 2 = X ^ 9 - X := by rw [bracketPoly_def, Nat.card_zmod]; norm_num
  have hbr4 : bracketPoly (ZMod 3) 4 = X ^ 81 - X := by
    rw [bracketPoly_def, Nat.card_zmod]; norm_num
  have hdiff : bracketPoly (ZMod 3) 4 - bracketPoly (ZMod 3) 2 = (℘ * Q₂) ^ 9 := by
    have hX9 : (X : (ZMod 3)[X]) ^ 9 = X + ℘ * Q₂ := by rw [← hQ₂, hbr2]; ring
    have h81 : (X : (ZMod 3)[X]) ^ 81 = (X + ℘ * Q₂) ^ (3 ^ 2) := by
      rw [show (3 ^ 2 : ℕ) = 9 from rfl, ← hX9, ← pow_mul]
    rw [hbr4, hbr2, h81, add_pow_char_pow, show (3 ^ 2 : ℕ) = 9 from rfl]
    ring
  have hsum24 : bracketPoly (ZMod 3) 4 + bracketPoly (ZMod 3) 2 =
      2 * (℘ * Q₂) + ℘ ^ 2 * (℘ ^ 7 * Q₂ ^ 9) := by
    calc bracketPoly (ZMod 3) 4 + bracketPoly (ZMod 3) 2
      _ = 2 * bracketPoly (ZMod 3) 2 + (bracketPoly (ZMod 3) 4 - bracketPoly (ZMod 3) 2) := by
        ring
      _ = 2 * bracketPoly (ZMod 3) 2 + (℘ * Q₂) ^ 9 := by rw [hdiff]
      _ = 2 * (℘ * Q₂) + ℘ ^ 2 * (℘ ^ 7 * Q₂ ^ 9) := by rw [hQ₂]; ring
  rw [hsum24, mul_add] at hrem
  have hlead : ℘ ^ 2 ∣ bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 3 *
      bracketPoly (ZMod 3) 5 * (2 * (℘ * Q₂)) :=
    (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_right (℘ ^ 2) _) _)).mp hrem
  have hrew : bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 3 *
      bracketPoly (ZMod 3) 5 * (2 * (℘ * Q₂)) =
      ℘ * (C (2 : ZMod 3) * bracketPoly (ZMod 3) 1 * bracketPoly (ZMod 3) 3 *
        bracketPoly (ZMod 3) 5 * Q₂) := by
    rw [map_ofNat C 2]
    ring
  rw [sq, hrew, mul_dvd_mul_iff_left hirr.ne_zero] at hlead
  rcases hirr.prime.dvd_mul.mp hlead with h123 | hQ
  · rcases hirr.prime.dvd_mul.mp h123 with h12 | h5
    · rcases hirr.prime.dvd_mul.mp h12 with h1 | h3
      · rcases hirr.prime.dvd_mul.mp h1 with h2 | h1'
        · exact hirr.not_isUnit (isUnit_of_dvd_unit h2 (isUnit_C.mpr (by decide : (2 : ZMod 3) ≠
          0).isUnit))
        · exact hnd1 h1'
      · exact hnd3 h3
    · exact hnd5 h5
  · exact hnd_Q₂ hQ

end Multiplicities

/-! ### 5. Joint Non-Vacuity Benchmark -/

section Benchmarks

/-- Joint non-vacuity benchmark for Subsection 7.4 (`Examples`), witnessing:
- non-existence of special Wilson primes of degree `4` for `c = 1` over `GaloisField 2 2` (with an
  inhabited monic irreducible degree-`4` polynomial),
- the Gauss irreducible counts `116` (`ZMod 3`, degree `6`) and `1161` (`ZMod 2`, degree `14`),
- the degrees `363` for `carlitzL (ZMod 3) 5 + C 0`, `360` for `-derivative (carlitzL (ZMod 3) 5)`,
  and `16382 ≠ 8192` for `carlitzL (ZMod 2) 13 + 1`,
- exact multiplicity `4` of `X - C 0` and exact multiplicity `1` of `X ^ 2 + 1` in
  `-derivative (carlitzL (ZMod 3) 5)`. -/
theorem exampleDegrees_nonvacuity :
    let ℘₂ : (ZMod 3)[X] := X ^ 2 + 1
    (∃ ℘₄ : (GaloisField 2 2)[X],
      ℘₄.Monic ∧ Irreducible ℘₄ ∧ ℘₄.natDegree = 4 ∧
        ¬ (℘₄ ∣ carlitzL (GaloisField 2 2) 3 - C 1)) ∧
    monicIrreducibleCount (ZMod 3) 6 = 116 ∧
    (carlitzL (ZMod 3) 5 + C (0 : ZMod 3)).natDegree = 363 ∧
    (-derivative (carlitzL (ZMod 3) 5)).natDegree = 360 ∧
    monicIrreducibleCount (ZMod 2) 14 = 1161 ∧
    ((carlitzL (ZMod 2) 13 + 1).natDegree = 16382 ∧
      (carlitzL (ZMod 2) 13 + 1).natDegree ≠ 8192) ∧
    ((X - C (0 : ZMod 3)) ^ 4 ∣ -derivative (carlitzL (ZMod 3) 5) ∧
      ¬ ((X - C (0 : ZMod 3)) ^ 5 ∣ -derivative (carlitzL (ZMod 3) 5))) ∧
    (℘₂.Monic ∧ Irreducible ℘₂ ∧ ℘₂.natDegree = 2 ∧
      ℘₂ ∣ -derivative (carlitzL (ZMod 3) 5) ∧
      ¬ (℘₂ ^ 2 ∣ -derivative (carlitzL (ZMod 3) 5))) := by
  intro ℘₂
  obtain ⟨℘₄, h℘₄_mem⟩ := Finset.card_pos.mp (by
    rw [card_monicIrreduciblesFinset (GaloisField 2 2) 4]
    exact monicIrreducibleCount_pos (GaloisField 2 2) (by decide : 0 < 4))
  obtain ⟨h℘₄_mon, h℘₄_irr, h℘₄_deg⟩ := mem_monicIrreduciblesFinset.mp h℘₄_mem
  have hc1 : (℘₂ : (ZMod 3)[X]) = X ^ 2 + C 1 := by dsimp only [℘₂]; rw [C_1]
  have h℘₂_mon : ℘₂.Monic := by rw [hc1]; exact monic_X_pow_add_C 1 (by decide)
  have h℘₂_deg : ℘₂.natDegree = 2 := by rw [hc1]; exact natDegree_X_pow_add_C
  have h℘₂_irr : Irreducible ℘₂ := by
    refine irreducible_of_degree_le_three_of_not_isRoot (by rw [h℘₂_deg]; decide) fun x hx ↦ ?_
    simp only [℘₂, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
    fin_cases x <;> exact absurd hx (by decide)
  have h℘₂_dvd := dvd_neg_derivative_carlitzL_five_deg_two h℘₂_mon h℘₂_irr h℘₂_deg
  exact ⟨⟨℘₄, h℘₄_mon, h℘₄_irr, h℘₄_deg,
      no_specialWilson_galoisField_two_two h℘₄_mon h℘₄_irr h℘₄_deg⟩,
    monicIrreducibleCount_zmod_three_six,
    natDegree_carlitzL_five_add_C_zmod_three 0,
    natDegree_neg_derivative_carlitzL_five_zmod_three,
    monicIrreducibleCount_zmod_two_fourteen,
    natDegree_carlitzL_thirteen_add_one_zmod_two,
    pow_four_dvd_neg_derivative_carlitzL_five_linear 0,
    ⟨h℘₂_mon, h℘₂_irr, h℘₂_deg, h℘₂_dvd.1, h℘₂_dvd.2⟩⟩

end Benchmarks

end Papers.arxiv_2211_01076

end
