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

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2211_01076.WilsonSupercongruence

import Mathlib.FieldTheory.Finite.Extension
import Mathlib.LinearAlgebra.Lagrange
import Papers.arxiv_2211_01076.FermatSupercongruence
import TauCeti.FieldTheory.ArtinSchreier.Basic
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Harmonic-Type Carlitz Sums, Borisov's Criterion, and Special Wilson Primes

Over a finite field `K` of cardinality `q = Nat.card K`, this module formalizes Section 7 of
Dinesh S. Thakur, *Fermat-Wilson Supercongruences, arithmetic derivatives and strange
factorizations*, Journal de Théorie des Nombres de Bordeaux (2024), `arXiv:2211.01076`:

1. **Carlitz harmonic-type sums and Wilson primes**: the rational function
   `carlitzHarmonicSum K d = ∑ j ∈ Finset.Ico 1 d, [j]⁻¹`, its identification with
   `-derivative (carlitzL K (d - 1)) / carlitzL K (d - 1)`, the characterization of degree-`d`
   irreducible divisors of its numerator (and of `-derivative (carlitzL K (d - 1))`) as Wilson
   primes in characteristic `p > 2`, degree congruence `p ∣ d ∨ p ∣ d - 1`, and multiplicity
   lower bound `p - 2`.
2. **Borisov's gcd criterion**: for `1 < d` and `c ≠ 0`, any common factor of
   `carlitzL K (d - 1) + C c` and `bracketPoly K d` forces `ringChar K ∣ d`.
3. **Special Wilson primes**: for `1 < d` and `c ≠ 0`, the four-way equivalence between
   `℘ ∣ carlitzL K (d - 1) - C c`, `℘ ∣ carlitzD K (d - 1) + (-1) ^ d * C c`,
   `derivative ℘ = (-1) ^ (d - 1) * C c`, and `℘ = a ^ ringChar K + (-1) ^ (d - 1) * C c * X`,
   together with `ringChar K ∣ d`, multiplicity at least `ringChar K - 1` in `L_{d-1} - C c`,
   and multiplicity at most `1` in `D_{d-1} + (-1) ^ d * C c`.
4. **Non-Wieferich degree dichotomy and full equivalence, translation orbits, Artin–Schreier
   classification, and joint witness**: degree dichotomy and six-way characterization for prime
   bases admitting no Wieferich primes, linear `d = 1` non-Wieferich characterization,
   non-divisibility by primes of degree `< d`, invariance of `[i]`, `L_i`, `D_i` and orbit
   divisibility under translations `X ↦ X + C c`, the Artin–Schreier family and converse
   degree-`p` classification over `ZMod p`, and a concrete `ZMod 3` benchmark witnessing all main
   theorems simultaneously.

## Main declarations

* `carlitzHarmonicSum`, `carlitzHarmonicSum_def`, `bracketPoly_dvd_carlitzL_pred`,
  `neg_derivative_carlitzL_pred_eq_sum`, `carlitzHarmonicSum_eq`,
  `dvd_num_carlitzHarmonicSum_iff`.
* `wilson_tfae_carlitzHarmonic`, `char_dvd_or_sub_one_dvd_of_wilson`,
  `pow_char_sub_two_dvd_neg_derivative_carlitzL_pred`,
  `pow_char_sub_two_dvd_carlitzHarmonicSum_num`.
* `borisov_char_dvd_of_not_isCoprime`.
* `specialWilson_tfae`, `char_dvd_of_specialWilson`, `pow_char_sub_one_dvd_carlitzL_sub_C`,
  `carlitzD_add_C_multiplicity_one`.
* `no_wieferich_prime_deg_dvd`, `no_wieferich_prime_tfae`, `no_wieferich_prime_deg_one`,
  `not_dvd_carlitzL_sub_C_of_natDegree_lt`, `not_dvd_carlitzD_add_C_of_natDegree_lt`,
  `bracketPoly_comp_X_add_C`, `carlitzL_comp_X_add_C`, `carlitzD_comp_X_add_C`,
  `dvd_carlitzL_sub_C_comp_X_add_C_iff`, `dvd_carlitzD_add_C_comp_X_add_C_iff`.
* `carlitzL_zero_pow_sub_one`, `monic_natDegree_one_derivative_and_pow_char`,
  `artinSchreier_dvd_carlitzL_pred_add_one`, `artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one`,
  `eq_artinSchreier_of_monic_irreducible_natDegree_eq_char`,
  `eq_artinSchreier_of_dvd_carlitzL_pred_sub_C`, `factorizations_nonvacuity_zmod_three`.

## Source correspondence

* `main.tex` (Section 7, lines 342–450):
  * Subsection 7.1, Theorem 5 (lines 354–370): `carlitzHarmonicSum`,
    `neg_derivative_carlitzL_pred_eq_sum`, `carlitzHarmonicSum_eq`,
    `dvd_num_carlitzHarmonicSum_iff`, `wilson_tfae_carlitzHarmonic`,
    `char_dvd_or_sub_one_dvd_of_wilson`,
    `pow_char_sub_two_dvd_neg_derivative_carlitzL_pred`,
    `pow_char_sub_two_dvd_carlitzHarmonicSum_num`.
  * Subsection 7.1, Theorem 6 (lines 379–388): `borisov_char_dvd_of_not_isCoprime`.
  * Subsection 7.2, Theorem 7 (lines 399–422): `specialWilson_tfae`, `char_dvd_of_specialWilson`,
    `pow_char_sub_one_dvd_carlitzL_sub_C`, `carlitzD_add_C_multiplicity_one`.
  * Subsection 7.3, Remark (i) (line 429): `no_wieferich_prime_deg_dvd`,
    `no_wieferich_prime_tfae`, `no_wieferich_prime_deg_one`.
  * Subsection 7.3, Remark (ii) (lines 431–432): `not_dvd_carlitzL_sub_C_of_natDegree_lt`,
    `not_dvd_carlitzD_add_C_of_natDegree_lt`, `bracketPoly_comp_X_add_C`, `carlitzL_comp_X_add_C`,
    `carlitzD_comp_X_add_C`, `dvd_carlitzL_sub_C_comp_X_add_C_iff`,
    `dvd_carlitzD_add_C_comp_X_add_C_iff`.
  * Subsection 7.4, Example (0) (lines 437–438): `carlitzL_zero_pow_sub_one`,
    `monic_natDegree_one_derivative_and_pow_char`, `artinSchreier_dvd_carlitzL_pred_add_one`,
    `artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one`,
    `eq_artinSchreier_of_monic_irreducible_natDegree_eq_char`,
    `eq_artinSchreier_of_dvd_carlitzL_pred_sub_C`.
  * Concrete joint non-vacuity benchmark over `ZMod 3`: `factorizations_nonvacuity_zmod_three`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_01076

open Polynomial

/-! ### 1. Carlitz Harmonic-Type Sums and Wilson Primes -/

section SharedHelpers

private lemma isCoprime_of_isUnit_right {R : Type*} [CommSemiring R] (x : R) {u : R}
    (hu : IsUnit u) : IsCoprime x u :=
  ⟨0, ↑hu.unit⁻¹, by simp⟩

private lemma pow_natCard_add {K : Type*} [Field K] [Finite K] (a b : K[X]) :
    (a + b) ^ Nat.card K = a ^ Nat.card K + b ^ Nat.card K := by
  let _ := Fintype.ofFinite K
  simpa only [FiniteField.coe_frobeniusAlgHom, Nat.card_eq_fintype_card] using
    map_add (FiniteField.frobeniusAlgHom K K[X]) a b

private lemma C_pow_natCard {K : Type*} [Field K] [Finite K] (c : K) :
    (C c) ^ Nat.card K = C c := by
  let _ := Fintype.ofFinite K
  rw [← C_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

private lemma derivative_pow_natCard {K : Type*} [Field K] [Finite K] (a : K[X]) :
    derivative (a ^ Nat.card K) = 0 := by
  let _ := Fintype.ofFinite K
  have hcast : ((Nat.card K : ℕ) : K) = 0 := by
    rw [Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero]
  rw [derivative_pow, hcast, C_0, zero_mul, zero_mul]

private lemma sq_dvd_iff_dvd_derivative_of_dvd {R : Type*} [CommRing R] {f H : R[X]}
    (hcop : IsCoprime f (derivative f)) (hH : f ∣ H) :
    f ^ 2 ∣ H ↔ f ∣ derivative H := by
  refine ⟨fun h2 ↦ pow_one f ▸ pow_sub_one_dvd_derivative_of_pow_dvd h2, fun hdH ↦ ?_⟩
  rcases hH with ⟨B, rfl⟩
  rw [derivative_mul] at hdH
  have hdvd_prod : f ∣ derivative f * B := (dvd_add_left (dvd_mul_right f (derivative B))).mp hdH
  rcases hcop.dvd_of_dvd_mul_left hdvd_prod with ⟨c, rfl⟩
  exact ⟨c, by ring⟩

private lemma natCast_ne_zero_of_pos_of_lt_ringChar {K : Type*} [Field K] {k : ℕ}
    (hk0 : 0 < k) (hkp : k < ringChar K) : (k : K) ≠ 0 := fun h0 ↦
  Nat.not_lt_of_ge (Nat.le_of_dvd hk0 (ringChar.dvd h0)) hkp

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
      obtain ⟨B, rfl⟩ := ih hm_pos (Nat.lt_of_succ_lt hkp)
        (dvd_trans (pow_dvd_pow ℘ (Nat.sub_le m 1)) hdH)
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
          (PerfectField.separable_of_irreducible hirr)
      rcases hcop.dvd_of_dvd_mul_left hsub with ⟨c, rfl⟩
      exact ⟨c, by rw [pow_succ]; ring⟩

end SharedHelpers

section CarlitzHarmonic

/-- The Carlitz harmonic-type sum `∑_{j=1}^{d-1} 1 / [j]` in `RatFunc K`. -/
noncomputable def carlitzHarmonicSum (K : Type*) [Field K] (d : ℕ) : RatFunc K :=
  ∑ j ∈ Finset.Ico 1 d, (algebraMap K[X] (RatFunc K) (bracketPoly K j))⁻¹

/-- Definitional unfolding of `carlitzHarmonicSum`. -/
theorem carlitzHarmonicSum_def (K : Type*) [Field K] (d : ℕ) :
    carlitzHarmonicSum K d =
      ∑ j ∈ Finset.Ico 1 d, (algebraMap K[X] (RatFunc K) (bracketPoly K j))⁻¹ := rfl

/-- Base value `carlitzHarmonicSum K 0 = 0`. -/
@[simp, grind =]
theorem carlitzHarmonicSum_zero (K : Type*) [Field K] : carlitzHarmonicSum K 0 = 0 := by
  simp [carlitzHarmonicSum_def]

/-- Base value `carlitzHarmonicSum K 1 = 0`. -/
@[simp, grind =]
theorem carlitzHarmonicSum_one (K : Type*) [Field K] : carlitzHarmonicSum K 1 = 0 := by
  simp [carlitzHarmonicSum_def]

/-- Step recursion for `carlitzHarmonicSum`: for `1 ≤ d`,
`carlitzHarmonicSum K (d + 1) = carlitzHarmonicSum K d + (algebraMap K[X] (RatFunc K) [d])⁻¹`. -/
theorem carlitzHarmonicSum_succ (K : Type*) [Field K] {d : ℕ} (hd : 1 ≤ d) :
    carlitzHarmonicSum K (d + 1) =
      carlitzHarmonicSum K d + (algebraMap K[X] (RatFunc K) (bracketPoly K d))⁻¹ := by
  rw [carlitzHarmonicSum_def, carlitzHarmonicSum_def, Nat.Ico_succ_right_eq_insert_Ico hd,
    Finset.sum_insert Finset.right_notMem_Ico, add_comm]

/-- For every `j ∈ Finset.Ico 1 d`, `bracketPoly K j` divides `carlitzL K (d - 1)`. -/
theorem bracketPoly_dvd_carlitzL_pred (K : Type*) [Field K] {d j : ℕ} (hj : j ∈ Finset.Ico 1 d) :
    bracketPoly K j ∣ carlitzL K (d - 1) := by
  rw [Finset.mem_Ico] at hj
  rw [carlitzL_eq_prod]
  simpa [Nat.sub_add_cancel hj.1] using
    Finset.dvd_prod_of_mem (fun i ↦ bracketPoly K (i + 1))
      (Finset.mem_range.mpr (by omega : j - 1 < d - 1))

/-- For `1 ≤ d`, `-derivative (carlitzL K (d - 1))` expands as the polynomial sum
`∑ j ∈ Finset.Ico 1 d, carlitzL K (d - 1) /ₘ bracketPoly K j`. -/
theorem neg_derivative_carlitzL_pred_eq_sum (K : Type*) [Field K] [Finite K] {d : ℕ}
    (hd : 1 ≤ d) :
    -derivative (carlitzL K (d - 1)) =
      ∑ j ∈ Finset.Ico 1 d, carlitzL K (d - 1) /ₘ bracketPoly K j := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Nat.add_sub_cancel, carlitzL_eq_prod, derivative_prod_finset, ← Finset.sum_neg_distrib]
  have hterm : ∀ i ∈ Finset.range k,
      -((∏ m ∈ (Finset.range k).erase i, bracketPoly K (m + 1)) *
          derivative (bracketPoly K (i + 1))) =
        (∏ m ∈ Finset.range k, bracketPoly K (m + 1)) /ₘ bracketPoly K (i + 1) := by
    intro i hi
    rw [derivative_bracketPoly K (Nat.succ_pos i), mul_neg, mul_one, neg_neg,
      ← Finset.mul_prod_erase (Finset.range k) _ hi,
      mul_divByMonic_cancel_left _ (monic_bracketPoly K (Nat.succ_pos i))]
  rw [Finset.sum_congr rfl hterm]
  refine Finset.sum_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Ico]; exact ⟨Nat.succ_pos i, Nat.add_lt_add_right (Finset.mem_range.mp hi) 1⟩
  · rw [Finset.mem_Ico] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), Nat.sub_add_cancel hj.1⟩

/-- For `1 ≤ d`, `carlitzHarmonicSum K d` equals `-derivative (carlitzL K (d - 1))` divided by
`carlitzL K (d - 1)` in `RatFunc K`. -/
theorem carlitzHarmonicSum_eq (K : Type*) [Field K] [Finite K] {d : ℕ} (hd : 1 ≤ d) :
    carlitzHarmonicSum K d =
      algebraMap K[X] (RatFunc K) (-derivative (carlitzL K (d - 1))) /
        algebraMap K[X] (RatFunc K) (carlitzL K (d - 1)) := by
  have hL0 : algebraMap K[X] (RatFunc K) (carlitzL K (d - 1)) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (carlitzL_ne_zero K (d - 1))
  rw [carlitzHarmonicSum_def, neg_derivative_carlitzL_pred_eq_sum K hd, map_sum, div_eq_mul_inv,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hj0 : algebraMap K[X] (RatFunc K) (bracketPoly K j) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (bracketPoly_ne_zero K hj1)
  have hdiv : bracketPoly K j * (carlitzL K (d - 1) /ₘ bracketPoly K j) = carlitzL K (d - 1) := by
    have hmod := modByMonic_add_div (carlitzL K (d - 1)) (bracketPoly K j)
    rwa [(modByMonic_eq_zero_iff_dvd (monic_bracketPoly K hj1)).mpr
      (bracketPoly_dvd_carlitzL_pred K hj), zero_add] at hmod
  rw [eq_comm, mul_inv_eq_iff_eq_mul₀ hL0, eq_inv_mul_iff_mul_eq₀ hj0, ← map_mul, hdiv]

/-- For an irreducible `℘ : K[X]` of degree `d` and any `m : ℕ`, `℘ ^ m` divides the reduced
numerator `(carlitzHarmonicSum K d).num` if and only if `℘ ^ m` divides
`-derivative (carlitzL K (d - 1))`. -/
theorem dvd_num_carlitzHarmonicSum_iff {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hirr : Irreducible ℘) {d : ℕ} (hdeg : ℘.natDegree = d) (m : ℕ) :
    ℘ ^ m ∣ (carlitzHarmonicSum K d).num ↔ ℘ ^ m ∣ -derivative (carlitzL K (d - 1)) := by
  set H := carlitzHarmonicSum K d
  set N := -derivative (carlitzL K (d - 1))
  set L := carlitzL K (d - 1)
  have hd : 1 ≤ d := hdeg ▸ hirr.natDegree_pos
  have heq := carlitzHarmonicSum_eq K hd
  have hmul : H.num * L = N * H.denom :=
    (RatFunc.num_mul_eq_mul_denom_iff (carlitzL_ne_zero K (d - 1))).mpr heq
  have hnot_L : ¬ ℘ ∣ L := not_dvd_carlitzL_of_natDegree_gt hirr (by omega)
  have hden_dvd : H.denom ∣ L := by
    dsimp only [H]
    rw [heq]
    exact RatFunc.denom_div_dvd N L
  have hnot_den : ¬ ℘ ∣ H.denom := fun h ↦ hnot_L (h.trans hden_dvd)
  have hcop_L : IsCoprime (℘ ^ m) L := (hirr.coprime_iff_not_dvd.mpr hnot_L).pow_left
  have hcop_den : IsCoprime (℘ ^ m) H.denom := (hirr.coprime_iff_not_dvd.mpr hnot_den).pow_left
  exact ⟨fun h ↦ hcop_den.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_of_dvd_left h L),
    fun h ↦ hcop_L.dvd_of_dvd_mul_right (hmul.symm ▸ dvd_mul_of_dvd_left h H.denom)⟩

private lemma pow_dvd_neg_derivative_carlitzL_pred_iff {K : Type*} [Field K] [Finite K]
    {℘ : K[X]} (hirr : Irreducible ℘) {d : ℕ} (hdeg : ℘.natDegree = d) (m : ℕ) :
    ℘ ^ m ∣ -derivative (carlitzL K (d - 1)) ↔ ℘ ^ m ∣ derivative (carlitzSmallProd K d) := by
  set F := carlitzSmallProd K d
  set L := carlitzL K (d - 1)
  have hd : 1 ≤ d := hdeg ▸ hirr.natDegree_pos
  have hid := carlitzSmallProd_mul_carlitzL_pred K hd
  have hder := congrArg derivative hid
  have hder_rhs : derivative ((-1 : K[X]) ^ d * carlitzD K (d - 1) ^ Nat.card K) = 0 := by
    rw [derivative_mul, show derivative ((-1 : K[X]) ^ d) = 0 from by
        rw [← C_1, ← C_neg, ← C_pow, derivative_C],
      zero_mul, zero_add, derivative_pow_natCard, mul_zero]
  rw [derivative_mul, hder_rhs] at hder
  have hmul : F * (-derivative L) = derivative F * L := by linear_combination -hder
  have hnot_L : ¬ ℘ ∣ L := not_dvd_carlitzL_of_natDegree_gt hirr (by omega)
  have hcop_L : IsCoprime (℘ ^ m) L := (hirr.coprime_iff_not_dvd.mpr hnot_L).pow_left
  have hcop_F : IsCoprime (℘ ^ m) F := by
    obtain ⟨q, hq⟩ := hdeg ▸ wilson_congruence hirr
    exact IsCoprime.pow_left ⟨q, -1, by linear_combination -hq⟩
  exact ⟨fun h ↦ hcop_L.dvd_of_dvd_mul_right (hmul ▸ dvd_mul_of_dvd_right h F),
    fun h ↦ hcop_F.dvd_of_dvd_mul_left (hmul.symm ▸ dvd_mul_of_dvd_left h L)⟩

/-- Over a finite field `K` of characteristic `p > 2`, for any monic irreducible `℘ : K[X]` of
degree `d`, being a Wilson prime is equivalent to `derivative (derivative ℘) = 0`, to
`℘ ∣ -derivative (carlitzL K (d - 1))`, and to `℘ ∣ (carlitzHarmonicSum K d).num`. -/
theorem wilson_tfae_carlitzHarmonic {K : Type*} [Field K] [Finite K] (hp : 2 < ringChar K)
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) {d : ℕ} (hdeg : ℘.natDegree = d) :
    [IsWilsonPrime K ℘,
     derivative (derivative ℘) = 0,
     ℘ ∣ -derivative (carlitzL K (d - 1)),
     ℘ ∣ (carlitzHarmonicSum K d).num].TFAE := by
  have h01 : IsWilsonPrime K ℘ ↔ derivative (derivative ℘) = 0 :=
    isWilsonPrime_iff_derivative_derivative_eq_zero hp hmon hirr
  have h02 : IsWilsonPrime K ℘ ↔ ℘ ∣ -derivative (carlitzL K (d - 1)) := by
    rw [isWilsonPrime_iff, hdeg,
      sq_dvd_iff_dvd_derivative_of_dvd (PerfectField.separable_of_irreducible hirr)
        (hdeg ▸ wilson_congruence hirr),
      derivative_add, derivative_one, add_zero,
      ← pow_one ℘, ← pow_dvd_neg_derivative_carlitzL_pred_iff hirr hdeg 1, pow_one]
  have h32 : ℘ ∣ (carlitzHarmonicSum K d).num ↔ ℘ ∣ -derivative (carlitzL K (d - 1)) := by
    simpa only [pow_one] using dvd_num_carlitzHarmonicSum_iff hirr hdeg 1
  refine List.tfae_of_forall (b := IsWilsonPrime K ℘) ?_
  rintro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h01.symm
  · exact h02.symm
  · exact h32.trans h02.symm

/-- Over a finite field `K` of characteristic `p > 2`, every monic irreducible Wilson prime
`℘ : K[X]` satisfies `ringChar K ∣ ℘.natDegree ∨ ringChar K ∣ ℘.natDegree - 1`. -/
theorem char_dvd_or_sub_one_dvd_of_wilson {K : Type*} [Field K] [Finite K] (hp : 2 < ringChar K)
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (hw : IsWilsonPrime K ℘) :
    ringChar K ∣ ℘.natDegree ∨ ringChar K ∣ ℘.natDegree - 1 :=
  (isWilsonPrime_iff_coeff_eq_zero hp hmon hirr).mp hw ℘.natDegree
    (by rw [← leadingCoeff, hmon.leadingCoeff]; exact one_ne_zero)

/-- Over a finite field `K` of characteristic `p > 2`, if `℘ : K[X]` is a monic irreducible Wilson
prime of degree `d`, then `℘ ^ (ringChar K - 2)` divides `-derivative (carlitzL K (d - 1))`. -/
theorem pow_char_sub_two_dvd_neg_derivative_carlitzL_pred {K : Type*} [Field K] [Finite K]
    (hp : 2 < ringChar K) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) {d : ℕ}
    (hdeg : ℘.natDegree = d) (hw : IsWilsonPrime K ℘) :
    ℘ ^ (ringChar K - 2) ∣ -derivative (carlitzL K (d - 1)) := by
  have hsuper : ℘ ^ (ringChar K - 1) ∣ carlitzSmallProd K d + 1 := by
    simpa only [hdeg] using wilson_pow_char_sub_one_dvd_of_isWilsonPrime hp hmon hirr hw
  have hder := pow_sub_one_dvd_derivative_of_pow_dvd hsuper
  rw [derivative_add, derivative_one, add_zero,
    show ringChar K - 1 - 1 = ringChar K - 2 by omega] at hder
  exact (pow_dvd_neg_derivative_carlitzL_pred_iff hirr hdeg _).mpr hder

/-- Over a finite field `K` of characteristic `p > 2`, if `℘ : K[X]` is a monic irreducible Wilson
prime of degree `d`, then `℘ ^ (ringChar K - 2)` divides `(carlitzHarmonicSum K d).num`. -/
theorem pow_char_sub_two_dvd_carlitzHarmonicSum_num {K : Type*} [Field K] [Finite K]
    (hp : 2 < ringChar K) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) {d : ℕ}
    (hdeg : ℘.natDegree = d) (hw : IsWilsonPrime K ℘) :
    ℘ ^ (ringChar K - 2) ∣ (carlitzHarmonicSum K d).num :=
  (dvd_num_carlitzHarmonicSum_iff hirr hdeg (ringChar K - 2)).mpr
    (pow_char_sub_two_dvd_neg_derivative_carlitzL_pred hp hmon hirr hdeg hw)

end CarlitzHarmonic

/-! ### 2. Borisov's Criterion for `carlitzL K (d - 1) + C c` and `bracketPoly K d` -/

section Borisov

private lemma pow_natCard_pow_mod {L : Type*} [Monoid L] (q : ℕ)
    {d : ℕ} (hd : 0 < d) {w : L} (hw : w ^ (q ^ d) = w) :
    ∀ m : ℕ, w ^ (q ^ m) = w ^ (q ^ (m % d)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases lt_or_ge m d with hlt | hge
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : m - d < m := Nat.sub_lt (hd.trans_le hge) hd
      have hpow : w ^ (q ^ m) = w ^ (q ^ (m - d)) := by
        conv_lhs => rw [← Nat.add_sub_cancel' hge, pow_add, pow_mul, hw]
      rw [hpow, ih (m - d) hsub, Nat.mod_eq_sub_mod hge]

private lemma sub_pow_natCard_pow {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    (i : ℕ) (x y : L) :
    (x - y) ^ (Nat.card K ^ i) = x ^ (Nat.card K ^ i) - y ^ (Nat.card K ^ i) := by
  induction i generalizing x y with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', pow_mul, pow_mul, pow_mul, TauCeti.FiniteField.sub_pow_natCard K L, ih]

private lemma algebraMap_pow_natCard_pow {K L : Type*} [Field K] [Finite K] [Field L] [Algebra K L]
    (a : K) (i : ℕ) : (algebraMap K L a) ^ (Nat.card K ^ i) = algebraMap K L a := by
  let _ := Fintype.ofFinite K
  rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

/-- **Borisov's criterion**: over a finite field `K`, if `1 < d` and `c ≠ 0` are such that
`carlitzL K (d - 1) + C c` and `bracketPoly K d` are not coprime in `K[X]`, then `ringChar K`
divides `d`. -/
theorem borisov_char_dvd_of_not_isCoprime {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 < d)
    {c : K} (hc : c ≠ 0)
    (hnot : ¬ IsCoprime (carlitzL K (d - 1) + C c) (bracketPoly K d)) :
    ringChar K ∣ d := by
  classical
  set p := ringChar K
  have _ : CharP K p := ringChar.charP K
  have _ : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  have hd_pos : 0 < d := by omega
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  rw [← isRelPrime_iff_isCoprime] at hnot
  simp only [IsRelPrime, not_forall] at hnot
  obtain ⟨r, hr_L, hr_br, hr_nu⟩ := hnot
  have hr0 : r ≠ 0 :=
    fun h0 ↦ bracketPoly_ne_zero K hd.le (by rw [h0, zero_dvd_iff] at hr_br; exact hr_br)
  obtain ⟨℘, hirr, h℘r⟩ := WfDvdMonoid.exists_irreducible_factor hr_nu hr0
  have h℘_L : ℘ ∣ carlitzL K (d - 1) + C c := h℘r.trans hr_L
  have h℘_br : ℘ ∣ bracketPoly K d := h℘r.trans hr_br
  let L := FiniteField.Extension K p d
  let _ := Fintype.ofFinite L
  have _ : CharP L p := charP_of_injective_algebraMap' K p
  have hspl_br : ((bracketPoly K d).map (algebraMap K L)).Splits := by
    rw [bracketPoly_def]
    exact IsSplittingField.splits L (X ^ Nat.card K ^ d - X : K[X])
  have hspl_℘ : (℘.map (algebraMap K L)).Splits :=
    hspl_br.of_dvd (Polynomial.map_ne_zero (bracketPoly_ne_zero K hd.le))
      (Polynomial.map_dvd _ h℘_br)
  have hcard_roots : 0 < (℘.map (algebraMap K L)).roots.card := by
    rw [← hspl_℘.natDegree_eq_card_roots, natDegree_map]
    exact hirr.natDegree_pos
  obtain ⟨w, hw_root⟩ := Multiset.card_pos_iff_exists_mem.mp hcard_roots
  rw [mem_roots (Polynomial.map_ne_zero hirr.ne_zero), IsRoot.def, eval_map_algebraMap] at hw_root
  have hw_br : w ^ (Nat.card K ^ d) = w := by
    have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero h℘_br hw_root
    rwa [bracketPoly_def, map_sub, map_pow, aeval_X, sub_eq_zero] at h0
  have hw_L : aeval w (carlitzL K (d - 1)) = -algebraMap K L c := by
    have h0 := aeval_eq_zero_of_dvd_aeval_eq_zero h℘_L hw_root
    rw [map_add, aeval_C] at h0
    exact eq_neg_of_add_eq_zero_left h0
  set q := Nat.card K
  let v : Fin d → L := fun i ↦ w ^ (q ^ (i : ℕ))
  have hprod0 : ∏ k ∈ Finset.range (d - 1), (w - w ^ (q ^ (k + 1))) =
      (-1 : L) ^ d * algebraMap K L c := by
    have hL : ∏ k ∈ Finset.range (d - 1), (w ^ (q ^ (k + 1)) - w) = -algebraMap K L c := by
      simpa [carlitzL_eq_prod, bracketPoly_def, map_prod] using hw_L
    have hneg : ∏ k ∈ Finset.range (d - 1), (w - w ^ (q ^ (k + 1))) =
        (-1 : L) ^ (d - 1) * ∏ k ∈ Finset.range (d - 1), (w ^ (q ^ (k + 1)) - w) := by
      rw [Finset.prod_congr rfl fun k _ ↦
          (show w - w ^ (q ^ (k + 1)) = (-1 : L) * (w ^ (q ^ (k + 1)) - w) from by ring),
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    rw [hneg, hL, show (-1 : L) ^ (d - 1) * -algebraMap K L c =
        ((-1 : L) ^ (d - 1) * (-1 : L)) * algebraMap K L c by ring,
      ← pow_succ, Nat.sub_add_cancel hd_pos]
  have hprod_i : ∀ i : Fin d, ∏ j ∈ Finset.univ.erase i, (v i - v j) =
      (-1 : L) ^ d * algebraMap K L c := by
    intro i
    have hpow := congrArg (· ^ (q ^ (i : ℕ))) hprod0
    have h_rhs : ((-1 : L) ^ d * algebraMap K L c) ^ (q ^ (i : ℕ)) =
        (-1 : L) ^ d * algebraMap K L c := by
      have hcast : (-1 : L) ^ d * algebraMap K L c = algebraMap K L ((-1 : K) ^ d * c) := by
        simp only [map_mul, map_pow, map_neg, map_one]
      rw [hcast, algebraMap_pow_natCard_pow]
    have h_lhs : (∏ k ∈ Finset.range (d - 1), (w - w ^ (q ^ (k + 1)))) ^ (q ^ (i : ℕ)) =
        ∏ j ∈ Finset.univ.erase i, (v i - v j) := by
      rw [← Finset.prod_pow]
      have hfactor : ∀ k ∈ Finset.range (d - 1),
          (w - w ^ (q ^ (k + 1))) ^ (q ^ (i : ℕ)) =
            v i - w ^ (q ^ (((i : ℕ) + k + 1) % d)) := fun k _ ↦ by
        rw [sub_pow_natCard_pow, ← pow_mul, ← pow_add, add_comm (k + 1), ← add_assoc,
          pow_natCard_pow_mod q hd_pos hw_br ((i : ℕ) + k + 1)]
      rw [Finset.prod_congr rfl hfactor]
      refine Finset.prod_bij (fun k _ ↦ ⟨((i : ℕ) + k + 1) % d, Nat.mod_lt _ hd_pos⟩)
        (fun k hk ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_val_ne ?_, Finset.mem_univ _⟩)
        (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_) (fun j hj ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_range] at hk
        intro heq
        have hmod : (((i : ℕ) + k + 1 : ℕ) : ZMod d) = ((i : ℕ) : ZMod d) :=
          (ZMod.natCast_eq_natCast_iff' _ _ d).mpr (heq.trans (Nat.mod_eq_of_lt i.isLt).symm)
        have hk1 : ((k + 1 : ℕ) : ZMod d) = 0 := by
          push_cast at hmod ⊢; linear_combination hmod
        have hval := congrArg ZMod.val hk1
        rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_zero] at hval
        omega
      · rw [Finset.mem_range] at hk₁ hk₂
        have hmod : (((i : ℕ) + k₁ + 1 : ℕ) : ZMod d) = (((i : ℕ) + k₂ + 1 : ℕ) : ZMod d) :=
          (ZMod.natCast_eq_natCast_iff' _ _ d).mpr (congrArg Fin.val heq)
        have hkeq : (k₁ : ZMod d) = (k₂ : ZMod d) := by push_cast at hmod; linear_combination hmod
        have hval := congrArg ZMod.val hkeq
        rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
      · have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        by_cases hlt : (i : ℕ) < (j : ℕ)
        · refine ⟨(j : ℕ) - (i : ℕ) - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
          change ((i : ℕ) + ((j : ℕ) - (i : ℕ) - 1) + 1) % d = (j : ℕ)
          rw [show (i : ℕ) + ((j : ℕ) - (i : ℕ) - 1) + 1 = (j : ℕ) by omega]
          exact Nat.mod_eq_of_lt j.isLt
        · have hij_gt : (j : ℕ) < (i : ℕ) :=
            lt_of_le_of_ne (le_of_not_gt hlt) (Fin.val_injective.ne hjne)
          refine ⟨(j : ℕ) + d - (i : ℕ) - 1, Finset.mem_range.mpr (by omega), Fin.ext ?_⟩
          change ((i : ℕ) + ((j : ℕ) + d - (i : ℕ) - 1) + 1) % d = (j : ℕ)
          rw [show (i : ℕ) + ((j : ℕ) + d - (i : ℕ) - 1) + 1 = (j : ℕ) + d by omega,
            Nat.add_mod_right]
          exact Nat.mod_eq_of_lt j.isLt
    exact h_lhs.symm.trans (hpow.trans h_rhs)
  have hconst_ne : (-1 : L) ^ d * algebraMap K L c ≠ 0 :=
    mul_ne_zero (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero))
      ((RingHom.injective (algebraMap K L)).ne hc |>.trans_eq (map_zero _))
  have hinj : Set.InjOn v (Finset.univ : Finset (Fin d)) := fun i _ j _ hij ↦ by
    by_contra hne
    have hprod_eq := hprod_i i
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)
      (sub_eq_zero.mpr hij)] at hprod_eq
    exact hconst_ne hprod_eq.symm
  have hlag := Lagrange.coeff_eq_sum hinj (P := (1 : L[X]))
    (by simp only [Finset.card_univ, Fintype.card_fin, degree_one, Nat.cast_pos]; omega)
  simp only [Finset.card_univ, Fintype.card_fin, coeff_one,
    show d - 1 ≠ 0 by omega, ↓reduceIte, eval_one] at hlag
  have hsum : ∑ i : Fin d, 1 / ∏ j ∈ Finset.univ.erase i, (v i - v j) =
      (d : L) * ((-1 : L) ^ d * algebraMap K L c)⁻¹ := by
    simp_rw [hprod_i, one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hlag
  have hd_zero : (d : L) = 0 := by
    have h := mul_eq_zero.mp hlag.symm
    exact h.resolve_right (inv_ne_zero hconst_ne)
  exact (CharP.cast_eq_zero_iff L p d).mp hd_zero

end Borisov

/-! ### 3. Special Wilson Primes -/

section SpecialWilson

private lemma dvd_carlitzL_add_neg_one_pow_mul_carlitzD_pow {K : Type*} [Field K] [Finite K]
    {d : ℕ} (hd : 1 ≤ d) {℘ : K[X]} (hirr : Irreducible ℘) (hdeg : ℘.natDegree = d) :
    ℘ ∣ carlitzL K (d - 1) + (-1 : K[X]) ^ d * carlitzD K (d - 1) ^ Nat.card K := by
  have hprod := carlitzSmallProd_mul_carlitzL_pred K hd
  have hwil := hdeg ▸ wilson_congruence hirr
  have heq : carlitzL K (d - 1) + (-1 : K[X]) ^ d * carlitzD K (d - 1) ^ Nat.card K =
      (carlitzSmallProd K d + 1) * carlitzL K (d - 1) := by
    rw [add_mul, one_mul, hprod, add_comm]
  rw [heq]
  exact dvd_mul_of_dvd_left hwil _

/-- **Characterization of special Wilson primes**: over a finite field `K`, for `1 < d`, nonzero
`c : K`, and monic irreducible `℘ : K[X]` of degree `d`, divisibility of `carlitzL K (d - 1) - C c`
by `℘` is equivalent to divisibility of `carlitzD K (d - 1) + (-1) ^ d * C c`, to
`derivative ℘ = (-1) ^ (d - 1) * C c`, and to `℘` having the form
`a ^ ringChar K + (-1) ^ (d - 1) * C c * X`. -/
theorem specialWilson_tfae {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 < d)
    {c : K} (hc : c ≠ 0) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hdeg : ℘.natDegree = d) :
    [℘ ∣ carlitzL K (d - 1) - C c,
     ℘ ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c,
     derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c,
     ∃ a : K[X], ℘ = a ^ ringChar K + (-1 : K[X]) ^ (d - 1) * C c * X].TFAE := by
  set F := carlitzL K (d - 1)
  set D' := carlitzD K (d - 1)
  set Q := fermatQuotient K ℘ X
  set qInv : K := (-1 : K) ^ d / c
  have h1d : 1 ≤ d := hd.le
  have hLD : ℘ ∣ F + (-1 : K[X]) ^ d * D' ^ Nat.card K :=
    dvd_carlitzL_add_neg_one_pow_mul_carlitzD_pow h1d hirr hdeg
  have h01 : ℘ ∣ F - C c ↔ ℘ ∣ D' + (-1 : K[X]) ^ d * C c := by
    have hpow : (D' + (-1 : K[X]) ^ d * C c) ^ Nat.card K =
        D' ^ Nat.card K + (-1 : K[X]) ^ d * C c := by
      rw [pow_natCard_add, show (-1 : K[X]) ^ d * C c = C ((-1 : K) ^ d * c) by simp,
        C_pow_natCard]
    have hsum : (F - C c) + (-1 : K[X]) ^ d * (D' + (-1 : K[X]) ^ d * C c) ^ Nat.card K =
        F + (-1 : K[X]) ^ d * D' ^ Nat.card K := by
      rw [hpow, mul_add, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      ring
    have hiff : ℘ ∣ F - C c ↔ ℘ ∣ (D' + (-1 : K[X]) ^ d * C c) ^ Nat.card K := by
      have hneg1 : IsUnit ((-1 : K[X]) ^ d) := (isUnit_one.neg).pow d
      constructor
      · intro h
        have hdvd := dvd_sub hLD h
        rw [← hsum, add_sub_cancel_left] at hdvd
        exact (IsUnit.dvd_mul_left hneg1).mp hdvd
      · intro h
        have hdvd := dvd_sub hLD (dvd_mul_of_dvd_right h ((-1 : K[X]) ^ d))
        rwa [← hsum, add_sub_cancel_right] at hdvd
    exact hiff.trans ⟨fun h ↦ hirr.prime.dvd_of_dvd_pow h, fun h ↦ dvd_pow h Nat.card_pos.ne'⟩
  have hQD : ℘ ∣ Q * D' ^ Nat.card K + 1 := by
    have h1 := dvd_carlitzD_divByMonic_add_one hmon hirr
    rw [carlitzD_divByMonic_eq hmon hirr, bracketPoly_def, ← fermatQuotient_def, hdeg] at h1
    exact h1
  have hQL : ℘ ∣ Q * F - (-1 : K[X]) ^ d := by
    have hsub := dvd_sub (dvd_mul_of_dvd_right hLD Q) (dvd_mul_of_dvd_right hQD ((-1 : K[X]) ^ d))
    convert hsub using 1
    ring
  have hCqInv : C c * C qInv = (-1 : K[X]) ^ d := by
    rw [← C_mul, show c * qInv = (-1 : K) ^ d by dsimp only [qInv]; exact mul_div_cancel₀ _ hc]
    simp
  have h0Q : ℘ ∣ F - C c ↔ ℘ ∣ Q - C qInv := by
    have hid : Q * F - (-1 : K[X]) ^ d = Q * (F - C c) + C c * (Q - C qInv) := by
      rw [← hCqInv]; ring
    have hcop_Q : IsCoprime ℘ Q := hirr.coprime_iff_not_dvd.mpr (not_dvd_fermatQuotient_X hmon hirr)
    have huc : IsUnit (C c) := isUnit_C.mpr hc.isUnit
    constructor
    · intro h
      have hdvd := dvd_sub hQL (dvd_mul_of_dvd_right h Q)
      rw [hid, add_sub_cancel_left] at hdvd
      exact (IsUnit.dvd_mul_left huc).mp hdvd
    · intro h
      have hdvd := dvd_sub hQL (dvd_mul_of_dvd_right h (C c))
      rw [hid, add_sub_cancel_right] at hdvd
      exact hcop_Q.dvd_of_dvd_mul_left hdvd
  have hQ2 : ℘ ∣ Q - C qInv ↔ ℘ ∣ derivative ℘ - (-1 : K[X]) ^ (d - 1) * C c := by
    have hrec := derivative_mul_fermatQuotient_X_modEq hmon hirr
    have hqinv_mul : C qInv * ((-1 : K[X]) ^ (d - 1) * C c) = -1 := by
      calc C qInv * ((-1 : K[X]) ^ (d - 1) * C c)
        _ = (C c * C qInv) * (-1 : K[X]) ^ (d - 1) := by ring
        _ = (-1 : K[X]) ^ d * (-1 : K[X]) ^ (d - 1) := by rw [hCqInv]
        _ = (-1 : K[X]) ^ ((d - 1) + 1) * (-1 : K[X]) ^ (d - 1) := by
            rw [Nat.sub_add_cancel h1d]
        _ = ((-1 : K[X]) ^ (d - 1)) ^ 2 * (-1 : K[X]) := by ring
        _ = -1 := by
            rw [pow_right_comm, neg_one_sq, one_pow, one_mul]
    have hid : C qInv * (derivative ℘ - (-1 : K[X]) ^ (d - 1) * C c) +
        derivative ℘ * (Q - C qInv) = derivative ℘ * Q + 1 := by
      calc C qInv * (derivative ℘ - (-1 : K[X]) ^ (d - 1) * C c) + derivative ℘ * (Q - C qInv)
        _ = derivative ℘ * Q - C qInv * ((-1 : K[X]) ^ (d - 1) * C c) := by ring
        _ = derivative ℘ * Q + 1 := by rw [hqinv_mul, sub_neg_eq_add]
    have hqInv_ne : qInv ≠ 0 := div_ne_zero (pow_ne_zero d (neg_ne_zero.mpr one_ne_zero)) hc
    have huq : IsUnit (C qInv) := isUnit_C.mpr hqInv_ne.isUnit
    have hcop_der : IsCoprime ℘ (derivative ℘) := PerfectField.separable_of_irreducible hirr
    constructor
    · intro h
      have hdvd := dvd_sub hrec (dvd_mul_of_dvd_right h (derivative ℘))
      rw [← hid, add_sub_cancel_right] at hdvd
      exact (IsUnit.dvd_mul_left huq).mp hdvd
    · intro h
      have hdvd := dvd_sub hrec (dvd_mul_of_dvd_right h (C qInv))
      rw [← hid, add_sub_cancel_left] at hdvd
      exact hcop_der.dvd_of_dvd_mul_left hdvd
  have h2_eq : ℘ ∣ derivative ℘ - (-1 : K[X]) ^ (d - 1) * C c ↔
      derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c := by
    refine ⟨fun hdvd ↦ ?_, fun heq ↦ by rw [heq, sub_self]; exact dvd_zero ℘⟩
    by_contra hne
    have hsub0 : derivative ℘ - (-1 : K[X]) ^ (d - 1) * C c ≠ 0 := sub_ne_zero.mpr hne
    have hle := natDegree_le_of_dvd hdvd hsub0
    have hder_lt : (derivative ℘).natDegree < d := by
      have h1 := natDegree_derivative_le ℘
      omega
    have hc_lt : ((-1 : K[X]) ^ (d - 1) * C c).natDegree < d := by
      rw [show (-1 : K[X]) ^ (d - 1) * C c = C ((-1 : K) ^ (d - 1) * c) by simp, natDegree_C]
      omega
    have hlt := (natDegree_sub_le _ _).trans_lt (max_lt hder_lt hc_lt)
    omega
  have h23 : derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c ↔
      ∃ a : K[X], ℘ = a ^ ringChar K + (-1 : K[X]) ^ (d - 1) * C c * X := by
    rw [show (-1 : K[X]) ^ (d - 1) * C c = C ((-1 : K) ^ (d - 1) * c) by simp,
      derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X]
  refine List.tfae_of_forall (b := ℘ ∣ F - C c) ?_
  rintro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact h01.symm
  · exact (h0Q.trans (hQ2.trans h2_eq)).symm
  · exact (h0Q.trans (hQ2.trans (h2_eq.trans h23))).symm

/-- Over a finite field `K`, if `1 < d`, `c ≠ 0`, and a monic irreducible `℘ : K[X]` of degree `d`
divides `carlitzL K (d - 1) - C c`, then `ringChar K ∣ d`. -/
theorem char_dvd_of_specialWilson {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 < d)
    {c : K} (hc : c ≠ 0) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hdeg : ℘.natDegree = d) (hdvd : ℘ ∣ carlitzL K (d - 1) - C c) :
    ringChar K ∣ d := by
  have hder : derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c :=
    ((specialWilson_tfae hd hc hmon hirr hdeg).out 1 3).mp hdvd
  rw [← hdeg]
  refine (degree_derivative_lt_iff_char_dvd hirr.natDegree_pos).mp ?_
  rw [hder, show (-1 : K[X]) ^ (d - 1) * C c = C ((-1 : K) ^ (d - 1) * c) by simp, natDegree_C]
  exact Or.inr (by omega)

/-- Over a finite field `K`, if `1 < d`, `c ≠ 0`, and a monic irreducible `℘ : K[X]` of degree `d`
divides `carlitzL K (d - 1) - C c`, then `℘ ^ (ringChar K - 1)` divides
`carlitzL K (d - 1) - C c`. -/
theorem pow_char_sub_one_dvd_carlitzL_sub_C {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 < d)
    {c : K} (hc : c ≠ 0) {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hdeg : ℘.natDegree = d) (hdvd : ℘ ∣ carlitzL K (d - 1) - C c) :
    ℘ ^ (ringChar K - 1) ∣ carlitzL K (d - 1) - C c := by
  set p := ringChar K
  have hp_prime : p.Prime := CharP.char_is_prime K p
  rcases hp_prime.eq_two_or_odd with hp2 | hp_odd
  · rw [hp2, show 2 - 1 = 1 from rfl, pow_one]
    exact hdvd
  · have hp_gt : 2 < p := by have := hp_prime.two_le; omega
    have hder : derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c :=
      ((specialWilson_tfae hd hc hmon hirr hdeg).out 1 3).mp hdvd
    have hder2 : derivative (derivative ℘) = 0 := by
      rw [hder, show (-1 : K[X]) ^ (d - 1) * C c = C ((-1 : K) ^ (d - 1) * c) by simp,
        derivative_C]
    have hwil : IsWilsonPrime K ℘ :=
      ((wilson_tfae_carlitzHarmonic hp_gt hmon hirr hdeg).out 2 1).mp hder2
    have hderL : ℘ ^ (p - 2) ∣ derivative (carlitzL K (d - 1) - C c) := by
      have h := pow_char_sub_two_dvd_neg_derivative_carlitzL_pred hp_gt hmon hirr hdeg hwil
      rwa [dvd_neg, show derivative (carlitzL K (d - 1)) = derivative (carlitzL K (d - 1) - C c)
        from by rw [derivative_sub, derivative_C, sub_zero]] at h
    refine pow_dvd_of_dvd_of_pow_sub_one_dvd_derivative hirr (by omega) (by omega) hdvd ?_
    rwa [show p - 1 - 1 = p - 2 from by omega]

/-- Over a finite field `K`, for `1 < d` and any `c : K`, no irreducible `℘ : K[X]` of degree `d`
divides `carlitzD K (d - 1) + (-1) ^ d * C c` with multiplicity greater than `1`. -/
theorem carlitzD_add_C_multiplicity_one {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 < d)
    (c : K) {℘ : K[X]} (hirr : Irreducible ℘) (hdeg : ℘.natDegree = d) :
    ¬ (℘ ^ 2 ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c) := by
  intro h2
  have hder := pow_one ℘ ▸ pow_sub_one_dvd_derivative_of_pow_dvd h2
  obtain ⟨k, hk⟩ : ∃ k : ℕ, d - 1 = k + 1 := ⟨d - 2, by omega⟩
  rw [derivative_add, show (-1 : K[X]) ^ d * C c = C ((-1 : K) ^ d * c) by simp, derivative_C,
    add_zero, hk, carlitzD_succ, derivative_mul, derivative_bracketPoly K (Nat.succ_pos k),
    derivative_pow_natCard, mul_zero, add_zero, neg_one_mul, dvd_neg] at hder
  exact not_dvd_carlitzD_of_natDegree_gt hirr (by omega) (hirr.prime.dvd_of_dvd_pow hder)

end SpecialWilson

/-! ### 4. Non-Wieferich Prime Bases, Translation Orbits, and Artin–Schreier Classification -/

section RemarksAndExamples

/-- Over a finite field `K`, if a monic irreducible `℘ : K[X]` admits no `℘`-Wieferich monic
irreducible primes, then either `ringChar K ∣ ℘.natDegree` or `℘.natDegree = 1`. -/
theorem no_wieferich_prime_deg_dvd {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hirr : Irreducible ℘)
    (hno : ∀ q_pr : K[X], q_pr.Monic → Irreducible q_pr → ¬ IsWieferich K q_pr ℘) :
    ringChar K ∣ ℘.natDegree ∨ ℘.natDegree = 1 := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hirr.natDegree_pos) with h1 | hd1
  · exact Or.inr h1.symm
  · left
    obtain ⟨b, c, hc, h℘⟩ := (no_wieferich_iff ℘).mp hno
    set d := ℘.natDegree
    set c' : K := (-1 : K) ^ (d - 1) * c
    have hc' : c' ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc
    have hder : derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c' := by
      have _ : CharP K (ringChar K) := ringChar.charP K
      have hder_eq : derivative ℘ = C c := by
        rw [h℘, derivative_add, derivative_pow_char, zero_add, derivative_C_mul, derivative_X,
          mul_one]
      have hc_eq : (-1 : K[X]) ^ (d - 1) * C c' = C c := by
        dsimp only [c']
        rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
          neg_one_sq, one_pow, one_mul]
      exact hder_eq.trans hc_eq.symm
    have hdvd : ℘ ∣ carlitzL K (d - 1) - C c' :=
      ((specialWilson_tfae hd1 hc' hmon hirr rfl).out 3 1).mp hder
    exact char_dvd_of_specialWilson hd1 hc' hmon hirr rfl hdvd

private lemma X_pow_card_sub_one_eq_prod_units (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    (X : K[X]) ^ (Nat.card K - 1) - 1 = ∏ u : Kˣ, (X - C (u : K)) := by
  have h1q : 1 < Nat.card K := Finite.one_lt_card
  have hm : ((X : K[X]) ^ (Nat.card K - 1) - 1).Monic := monic_X_pow_sub_C 1 (by omega)
  have hp : (∏ u : Kˣ, (X - C (u : K))).Monic :=
    monic_prod_of_monic _ _ fun u _ ↦ monic_X_sub_C (u : K)
  have hdvd : (∏ u : Kˣ, (X - C (u : K))) ∣ (X : K[X]) ^ (Nat.card K - 1) - 1 := by
    refine Finset.prod_dvd_of_coprime (fun u _ v _ huv ↦ ?_) (fun u _ ↦ ?_)
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (Units.val_injective.ne huv)).isUnit
    · rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
        Nat.card_eq_fintype_card, FiniteField.pow_card_sub_one_eq_one (u : K) u.ne_zero, sub_self]
  have hdeg : ((X : K[X]) ^ (Nat.card K - 1) - 1).natDegree ≤
      (∏ u : Kˣ, (X - C (u : K))).natDegree := by
    rw [← C_1, natDegree_X_pow_sub_C,
      natDegree_prod_of_monic Finset.univ (fun u : Kˣ ↦ X - C (u : K))
        fun u _ ↦ monic_X_sub_C (u : K)]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_units,
      Nat.card_eq_fintype_card, smul_eq_mul, mul_one, le_rfl]
  exact eq_of_monic_of_dvd_of_natDegree_le hp hm hdvd hdeg

/-- **Full equivalence for prime bases admitting no Wieferich primes (Remark 7.3(i))**: over a
finite field `K`, for `1 < d` and any monic irreducible `℘ : K[X]` of degree `d`, having no
`℘`-Wieferich monic irreducible primes is equivalent to `℘ ∣ carlitzL K (d - 1) ^ (|K| - 1) - 1`,
and to the existence of `c ≠ 0` satisfying any of the four special Wilson prime conditions. -/
theorem no_wieferich_prime_tfae {K : Type*} [Field K] [Finite K] {d : ℕ} (hd : 1 < d)
    {℘ : K[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (hdeg : ℘.natDegree = d) :
    [(∀ q_pr : K[X], q_pr.Monic → Irreducible q_pr → ¬ IsWieferich K q_pr ℘),
     ℘ ∣ carlitzL K (d - 1) ^ (Nat.card K - 1) - 1,
     ∃ c : K, c ≠ 0 ∧ ℘ ∣ carlitzL K (d - 1) - C c,
     ∃ c : K, c ≠ 0 ∧ ℘ ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c,
     ∃ c : K, c ≠ 0 ∧ derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c,
     ∃ c : K, c ≠ 0 ∧ ∃ a : K[X], ℘ = a ^ ringChar K + (-1 : K[X]) ^ (d - 1) * C c * X].TFAE := by
  classical
  let _ := Fintype.ofFinite K
  set L := carlitzL K (d - 1)
  have h23 : ℘ ∣ L ^ (Nat.card K - 1) - 1 ↔ ∃ c : K, c ≠ 0 ∧ ℘ ∣ L - C c := by
    have hcomp : L ^ (Nat.card K - 1) - 1 = ∏ u : Kˣ, (L - C (u : K)) := by
      calc L ^ (Nat.card K - 1) - 1
        _ = ((X : K[X]) ^ (Nat.card K - 1) - 1).comp L := by
            rw [sub_comp, pow_comp, X_comp, one_comp]
        _ = (∏ u : Kˣ, (X - C (u : K))).comp L := by
            rw [X_pow_card_sub_one_eq_prod_units K]
        _ = ∏ u : Kˣ, (L - C (u : K)) := by
            rw [prod_comp]
            refine Finset.prod_congr rfl fun u _ ↦ ?_
            rw [sub_comp, X_comp, C_comp]
    rw [hcomp]
    constructor
    · intro hdvd
      have hu : ∃ u : Kˣ, ℘ ∣ L - C (u : K) := by
        refine Finset.prod_induction (fun u : Kˣ ↦ L - C (u : K))
          (fun P ↦ ℘ ∣ P → ∃ u : Kˣ, ℘ ∣ L - C (u : K)) (fun a b ha hb hab ↦ ?_)
          (fun h1 ↦ absurd h1 hirr.prime.not_dvd_one) (fun u _ hu ↦ ⟨u, hu⟩) hdvd
        rcases hirr.prime.dvd_mul.mp hab with h | h
        · exact ha h
        · exact hb h
      rcases hu with ⟨u, hu⟩
      exact ⟨u, u.ne_zero, hu⟩
    · rintro ⟨c, hc, hdvd⟩
      exact hdvd.trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ (Units.mk0 c hc)))
  have h34 : (∃ c : K, c ≠ 0 ∧ ℘ ∣ L - C c) ↔
      ∃ c : K, c ≠ 0 ∧ ℘ ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c :=
    exists_congr fun c ↦ and_congr_right fun hc ↦
      (specialWilson_tfae hd hc hmon hirr hdeg).out 1 2
  have h35 : (∃ c : K, c ≠ 0 ∧ ℘ ∣ L - C c) ↔
      ∃ c : K, c ≠ 0 ∧ derivative ℘ = (-1 : K[X]) ^ (d - 1) * C c :=
    exists_congr fun c ↦ and_congr_right fun hc ↦
      (specialWilson_tfae hd hc hmon hirr hdeg).out 1 3
  have h36 : (∃ c : K, c ≠ 0 ∧ ℘ ∣ L - C c) ↔
      ∃ c : K, c ≠ 0 ∧ ∃ a : K[X], ℘ = a ^ ringChar K + (-1 : K[X]) ^ (d - 1) * C c * X :=
    exists_congr fun c ↦ and_congr_right fun hc ↦
      (specialWilson_tfae hd hc hmon hirr hdeg).out 1 4
  have h16 : (∀ q_pr : K[X], q_pr.Monic → Irreducible q_pr → ¬ IsWieferich K q_pr ℘) ↔
      ∃ c : K, c ≠ 0 ∧ ∃ a : K[X], ℘ = a ^ ringChar K + (-1 : K[X]) ^ (d - 1) * C c * X := by
    rw [no_wieferich_iff ℘]
    constructor
    · rintro ⟨a, c, hc, h℘⟩
      refine ⟨(-1 : K) ^ (d - 1) * c,
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc, a, ?_⟩
      have hsign : (-1 : K[X]) ^ (d - 1) * C ((-1 : K) ^ (d - 1) * c) = C c := by
        rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
          neg_one_sq, one_pow, one_mul]
      rw [hsign]
      exact h℘
    · rintro ⟨c, hc, a, h℘⟩
      refine ⟨a, (-1 : K) ^ (d - 1) * c,
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hc, ?_⟩
      have hsign : C ((-1 : K) ^ (d - 1) * c) = (-1 : K[X]) ^ (d - 1) * C c := by
        rw [map_mul, map_pow, map_neg, map_one]
      rw [hsign]
      exact h℘
  refine List.tfae_of_forall (b := ∃ c : K, c ≠ 0 ∧ ℘ ∣ L - C c) ?_
  rintro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h16.trans h36.symm
  · exact h23
  · exact Iff.rfl
  · exact h34.symm
  · exact h35.symm
  · exact h36.symm

/-- Base degree `d = 1` identity: `carlitzL K 0 ^ (Nat.card K - 1) - 1 = 0`. -/
theorem carlitzL_zero_pow_sub_one (K : Type*) [Field K] :
    carlitzL K 0 ^ (Nat.card K - 1) - 1 = 0 := by simp

/-- Over a finite field `K`, every monic polynomial `℘ : K[X]` of degree `1` has formal
derivative `1` and takes the form `a ^ ringChar K + X` for some `a : K[X]`. -/
theorem monic_natDegree_one_derivative_and_pow_char {K : Type*} [Field K] [Finite K]
    {℘ : K[X]} (hmon : ℘.Monic) (hdeg : ℘.natDegree = 1) :
    derivative ℘ = 1 ∧ ∃ a : K[X], ℘ = a ^ ringChar K + X := by
  have hder : derivative ℘ = 1 := by
    rw [hmon.eq_X_add_C hdeg, derivative_add, derivative_X, derivative_C, add_zero]
  obtain ⟨a, ha⟩ :=
    (derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X ℘ 1).mp (hder.trans C_1.symm)
  rw [C_1, one_mul] at ha
  exact ⟨hder, a, ha⟩

/-- **Degree `d = 1` non-Wieferich characterization (Remark 7.3(i))**: over a finite field `K`,
every monic polynomial `℘ : K[X]` of degree `1` admits no `℘`-Wieferich monic irreducible primes
and divides `carlitzL K 0 ^ (Nat.card K - 1) - 1 = 0`. -/
theorem no_wieferich_prime_deg_one {K : Type*} [Field K] [Finite K] {℘ : K[X]}
    (hmon : ℘.Monic) (hdeg : ℘.natDegree = 1) :
    (∀ q_pr : K[X], q_pr.Monic → Irreducible q_pr → ¬ IsWieferich K q_pr ℘) ∧
      (℘ ∣ carlitzL K 0 ^ (Nat.card K - 1) - 1) := by
  obtain ⟨_, a, ha⟩ := monic_natDegree_one_derivative_and_pow_char hmon hdeg
  refine ⟨(no_wieferich_iff ℘).mpr ⟨a, 1, one_ne_zero, by rw [ha, C_1, one_mul]⟩, ?_⟩
  rw [carlitzL_zero_pow_sub_one]
  exact dvd_zero ℘

private lemma carlitzL_dvd_carlitzD (K : Type*) [Field K] [Finite K] (n : ℕ) :
    carlitzL K n ∣ carlitzD K n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [carlitzL_succ, carlitzD_succ]
    exact mul_dvd_mul_left _ (dvd_pow ih Nat.card_pos.ne')

private lemma dvd_carlitzL_pred_of_natDegree_lt {K : Type*} [Field K] [Finite K] {d : ℕ}
    {℘ : K[X]} (hirr : Irreducible ℘) (hlt : ℘.natDegree < d) :
    ℘ ∣ carlitzL K (d - 1) :=
  ((dvd_bracketPoly_iff_natDegree_dvd hirr _).mpr dvd_rfl).trans
    (bracketPoly_dvd_carlitzL_pred K (Finset.mem_Ico.mpr ⟨hirr.natDegree_pos, hlt⟩))

/-- Over a finite field `K`, for `c ≠ 0`, no irreducible polynomial `℘ : K[X]` with
`℘.natDegree < d` divides `carlitzL K (d - 1) - C c`. -/
theorem not_dvd_carlitzL_sub_C_of_natDegree_lt {K : Type*} [Field K] [Finite K] {d : ℕ}
    {c : K} (hc : c ≠ 0) {℘ : K[X]} (hirr : Irreducible ℘) (hlt : ℘.natDegree < d) :
    ¬ (℘ ∣ carlitzL K (d - 1) - C c) := fun hdvd ↦ by
  have hc_dvd : ℘ ∣ C c := by
    simpa only [sub_sub_cancel] using dvd_sub (dvd_carlitzL_pred_of_natDegree_lt hirr hlt) hdvd
  exact hirr.not_isUnit (isUnit_of_dvd_unit hc_dvd (isUnit_C.mpr hc.isUnit))

/-- Over a finite field `K`, for `c ≠ 0`, no irreducible polynomial `℘ : K[X]` with
`℘.natDegree < d` divides `carlitzD K (d - 1) + (-1) ^ d * C c`. -/
theorem not_dvd_carlitzD_add_C_of_natDegree_lt {K : Type*} [Field K] [Finite K] {d : ℕ}
    {c : K} (hc : c ≠ 0) {℘ : K[X]} (hirr : Irreducible ℘) (hlt : ℘.natDegree < d) :
    ¬ (℘ ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c) := fun hdvd ↦ by
  have hD : ℘ ∣ carlitzD K (d - 1) :=
    (dvd_carlitzL_pred_of_natDegree_lt hirr hlt).trans (carlitzL_dvd_carlitzD K (d - 1))
  have hu_dvd : ℘ ∣ (-1 : K[X]) ^ d * C c := by
    simpa only [add_sub_cancel_left] using dvd_sub hdvd hD
  exact hirr.not_isUnit
    (isUnit_of_dvd_unit hu_dvd (((isUnit_one.neg).pow d).mul (isUnit_C.mpr hc.isUnit)))

/-- Over a finite field `K`, every Carlitz bracket polynomial `bracketPoly K i` is invariant under
translation `X ↦ X + C c` for `c : K`. -/
theorem bracketPoly_comp_X_add_C (K : Type*) [Field K] [Finite K] (i : ℕ) (c : K) :
    (bracketPoly K i).comp (X + C c) = bracketPoly K i := by
  let _ := Fintype.ofFinite K
  have hpow : (X + C c : K[X]) ^ (Nat.card K ^ i) = X ^ (Nat.card K ^ i) + C c := by
    rw [← TauCeti.FiniteField.frobeniusAlgHom_pow_apply K K[X] i, map_add,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply K K[X] i X,
      TauCeti.FiniteField.frobeniusAlgHom_pow_apply K K[X] i (C c), ← C_pow,
      Nat.card_eq_fintype_card, FiniteField.pow_card_pow]
  rw [bracketPoly_def, sub_comp, X_pow_comp, X_comp, hpow, add_sub_add_right_eq_sub]

/-- Over a finite field `K`, `carlitzL K i` is invariant under translation `X ↦ X + C c` for
`c : K`. -/
theorem carlitzL_comp_X_add_C (K : Type*) [Field K] [Finite K] (i : ℕ) (c : K) :
    (carlitzL K i).comp (X + C c) = carlitzL K i := by
  induction i with
  | zero => rw [carlitzL_zero, one_comp]
  | succ k ih => rw [carlitzL_succ, mul_comp, bracketPoly_comp_X_add_C, ih]

/-- Over a finite field `K`, `carlitzD K i` is invariant under translation `X ↦ X + C c` for
`c : K`. -/
theorem carlitzD_comp_X_add_C (K : Type*) [Field K] [Finite K] (i : ℕ) (c : K) :
    (carlitzD K i).comp (X + C c) = carlitzD K i := by
  induction i with
  | zero => rw [carlitzD_zero, one_comp]
  | succ k ih => rw [carlitzD_succ, mul_comp, pow_comp, bracketPoly_comp_X_add_C, ih]

private lemma dvd_of_comp_X_add_C_eq_self_iff {R : Type*} [CommRing R] {f g : R[X]} (r : R)
    (hg : g.comp (X + C r) = g) : f.comp (X + C r) ∣ g ↔ f ∣ g := by
  have hf : taylorEquiv r f = f.comp (X + C r) := rfl
  have hg' : taylorEquiv r g = g := hg
  conv_lhs => rw [← hf, ← hg']
  exact map_dvd_iff (taylorEquiv r)

/-- Over a finite field `K`, for any `r : K`, `℘.comp (X + C r)` divides
`carlitzL K (d - 1) - C c` if and only if `℘` divides `carlitzL K (d - 1) - C c`. -/
theorem dvd_carlitzL_sub_C_comp_X_add_C_iff {K : Type*} [Field K] [Finite K] {d : ℕ}
    {c : K} {℘ : K[X]} (r : K) :
    ℘.comp (X + C r) ∣ carlitzL K (d - 1) - C c ↔ ℘ ∣ carlitzL K (d - 1) - C c :=
  dvd_of_comp_X_add_C_eq_self_iff r (by rw [sub_comp, carlitzL_comp_X_add_C, C_comp])

/-- Over a finite field `K`, for any `r : K`, `℘.comp (X + C r)` divides
`carlitzD K (d - 1) + (-1) ^ d * C c` if and only if `℘` divides
`carlitzD K (d - 1) + (-1) ^ d * C c`. -/
theorem dvd_carlitzD_add_C_comp_X_add_C_iff {K : Type*} [Field K] [Finite K] {d : ℕ}
    {c : K} {℘ : K[X]} (r : K) :
    ℘.comp (X + C r) ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c ↔
      ℘ ∣ carlitzD K (d - 1) + (-1 : K[X]) ^ d * C c :=
  dvd_of_comp_X_add_C_eq_self_iff r (by
    rw [add_comp, carlitzD_comp_X_add_C,
      show (-1 : K[X]) ^ d * C c = C ((-1 : K) ^ d * c) by simp, C_comp])

private lemma neg_one_pow_pred_zmod (p : ℕ) [Fact p.Prime] :
    (-1 : (ZMod p)[X]) ^ (p - 1) = 1 := by
  have hp : p.Prime := Fact.out
  rcases hp.eq_two_or_odd with rfl | _
  · rw [show 2 - 1 = 1 from rfl, pow_one, ← C_1, ← C_neg]
    exact congrArg C rfl
  · exact (hp.even_sub_one (by omega)).neg_one_pow

private lemma artinSchreier_spec {p : ℕ} [Fact p.Prime] {m : ZMod p} (hm : m ≠ 0) :
    let ℘ : (ZMod p)[X] := X ^ p - X - C m
    ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = p ∧
      derivative ℘ = (-1 : (ZMod p)[X]) ^ (p - 1) * C (-1 : ZMod p) := by
  intro ℘
  have hp_prime : p.Prime := Fact.out
  have hdeg_lt : (X + C m : (ZMod p)[X]).degree < p := by
    rw [degree_X_add_C]; exact_mod_cast hp_prime.one_lt
  have hmon : ℘.Monic := by convert monic_X_pow_sub hdeg_lt using 1; ring
  have hirr : Irreducible ℘ := by
    refine TauCeti.ArtinSchreier.irreducible_X_pow_sub_X_sub_C p fun w hw ↦ hm ?_
    let _ := Fintype.ofFinite (ZMod p)
    have hcard : Nat.card (ZMod p) = p := Nat.card_zmod p
    have hw' : w ^ p = w := by
      simpa only [← Nat.card_eq_fintype_card, hcard] using FiniteField.pow_card w
    rw [hw', sub_self] at hw; exact hw.symm
  have hdeg : ℘.natDegree = p := by
    dsimp only [℘]; rw [natDegree_sub_C, natDegree_X_pow_sub_X hp_prime.one_lt]
  have hder : derivative ℘ = (-1 : (ZMod p)[X]) ^ (p - 1) * C (-1 : ZMod p) := by
    have hp0 : ((p : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
    have hder1 : derivative ℘ = -1 := by
      dsimp only [℘]
      rw [derivative_sub, derivative_sub, derivative_X_pow, derivative_X, derivative_C, hp0, C_0,
        zero_mul, zero_sub, sub_zero]
    rw [hder1, neg_one_pow_pred_zmod, one_mul, C_neg, C_1]
  exact ⟨hmon, hirr, hdeg, hder⟩

/-- Over `ZMod p` for prime `p` and nonzero `m : ZMod p`, the Artin–Schreier polynomial
`X ^ p - X - C m` divides `carlitzL (ZMod p) (p - 1) + 1`. -/
theorem artinSchreier_dvd_carlitzL_pred_add_one {p : ℕ} [Fact p.Prime] {m : ZMod p}
    (hm : m ≠ 0) :
    (X ^ p - X - C m : (ZMod p)[X]) ∣ carlitzL (ZMod p) (p - 1) + 1 := by
  obtain ⟨hmon, hirr, hdeg, hder⟩ := artinSchreier_spec hm
  have hc : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hdvd :=
    ((specialWilson_tfae (Fact.out : p.Prime).one_lt hc hmon hirr hdeg).out 3 1).mp hder
  simpa only [C_neg, C_1, sub_neg_eq_add] using hdvd

/-- Over `ZMod p` for prime `p` and nonzero `m : ZMod p`, `(X ^ p - X - C m) ^ (p - 1)` divides
`carlitzL (ZMod p) (p - 1) + 1`. -/
theorem artinSchreier_pow_sub_one_dvd_carlitzL_pred_add_one {p : ℕ} [Fact p.Prime] {m : ZMod p}
    (hm : m ≠ 0) :
    (X ^ p - X - C m : (ZMod p)[X]) ^ (p - 1) ∣ carlitzL (ZMod p) (p - 1) + 1 := by
  obtain ⟨hmon, hirr, hdeg, hder⟩ := artinSchreier_spec hm
  have hc : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have hdvd :=
    ((specialWilson_tfae (Fact.out : p.Prime).one_lt hc hmon hirr hdeg).out 3 1).mp hder
  have hpow :=
    pow_char_sub_one_dvd_carlitzL_sub_C (Fact.out : p.Prime).one_lt hc hmon hirr hdeg hdvd
  rwa [ZMod.ringChar_zmod_n, C_neg, C_1, sub_neg_eq_add] at hpow

/-- Over `ZMod p` for prime `p`, every monic irreducible polynomial `℘ : (ZMod p)[X]` of degree `p`
with nonzero constant formal derivative `derivative ℘ = C c` (`c ≠ 0`) satisfies `c = -1`, is an
Artin–Schreier polynomial `X ^ p - X - C m` with `m ≠ 0`, and divides
`carlitzL (ZMod p) (p - 1) + 1`. -/
theorem eq_artinSchreier_of_monic_irreducible_natDegree_eq_char {p : ℕ} [Fact p.Prime]
    {℘ : (ZMod p)[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (hdeg : ℘.natDegree = p)
    {c : ZMod p} (hc : c ≠ 0) (hder : derivative ℘ = C c) :
    c = -1 ∧ (∃ m : ZMod p, m ≠ 0 ∧ ℘ = X ^ p - X - C m) ∧
      (℘ ∣ carlitzL (ZMod p) (p - 1) + 1) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a, ha⟩ := (derivative_eq_C_iff_exists_eq_pow_char_add_C_mul_X ℘ c).mp hder
  rw [ZMod.ringChar_zmod_n] at ha
  have hcx_lt : (C c * X).natDegree < ℘.natDegree := by
    rw [natDegree_C_mul_X c hc, hdeg]; exact hp.one_lt
  have hap : a ^ p = ℘ - C c * X := eq_sub_of_add_eq ha.symm
  have ha_deg : a.natDegree = 1 := by
    have hdeg_ap := congrArg natDegree hap
    rw [natDegree_pow, natDegree_sub_eq_left_of_natDegree_lt hcx_lt, hdeg] at hdeg_ap
    exact Nat.eq_of_mul_eq_mul_left hp.pos (hdeg_ap.trans (mul_one p).symm)
  have ha_mon : a.Monic := by
    have hdeg_lt : (C c * X).degree < (a ^ p).degree :=
      degree_lt_degree (by
        rw [natDegree_C_mul_X c hc, natDegree_pow, ha_deg, mul_one]; exact hp.one_lt)
    have hlc := congrArg leadingCoeff ha
    rw [hmon.leadingCoeff, leadingCoeff_add_of_degree_lt' hdeg_lt, leadingCoeff_pow,
      ZMod.pow_card] at hlc
    exact hlc.symm
  set m : ZMod p := -a.coeff 0
  have ha_eq : a = X - C m := by
    rw [ha_mon.eq_X_add_C ha_deg]; dsimp only [m]; rw [C_neg, sub_neg_eq_add]
  have h℘_form : ℘ = X ^ p + C c * X - C m := by
    rw [ha, ha_eq, sub_pow_char, ← C_pow, ZMod.pow_card]; ring
  have hno_root : ∀ x : ZMod p, ℘.eval x ≠ 0 := fun x hx ↦ by
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hx
    rcases hirr.isUnit_or_isUnit hq with hu | hu
    · exact absurd (natDegree_eq_zero_of_isUnit hu) (by rw [natDegree_X_sub_C]; exact one_ne_zero)
    · rw [hq, natDegree_mul (X_sub_C_ne_zero x) hu.ne_zero, natDegree_X_sub_C,
        natDegree_eq_zero_of_isUnit hu, add_zero] at hdeg
      exact hp.ne_one hdeg.symm
  have hc_eq : c = -1 := by
    by_contra hc1
    have hc_add : c + 1 ≠ 0 := fun h ↦ hc1 (eq_neg_of_add_eq_zero_left h)
    refine hno_root ((c + 1)⁻¹ * m) ?_
    rw [h℘_form, eval_sub, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_C, ZMod.pow_card]
    calc (c + 1)⁻¹ * m + c * ((c + 1)⁻¹ * m) - m
      _ = (c + 1) * ((c + 1)⁻¹ * m) - m := by ring
      _ = 0 := by rw [mul_inv_cancel_left₀ hc_add, sub_self]
  have h℘_as : ℘ = X ^ p - X - C m := by rw [h℘_form, hc_eq, C_neg, C_1]; ring
  have hm : m ≠ 0 := fun hm0 ↦ hno_root 0 (by
    rw [h℘_as, hm0, C_0, sub_zero, eval_sub, eval_pow, eval_X, zero_pow hp.ne_zero, sub_zero])
  exact ⟨hc_eq, ⟨m, hm, h℘_as⟩, h℘_as ▸ artinSchreier_dvd_carlitzL_pred_add_one hm⟩

/-- Over `ZMod p` for prime `p`, every monic irreducible polynomial `℘ : (ZMod p)[X]` of degree `p`
dividing `carlitzL (ZMod p) (p - 1) - C c` for `c ≠ 0` satisfies `c = -1`, `derivative ℘ = -1`,
and `℘ = X ^ p - X - C m` for some nonzero `m : ZMod p`. -/
theorem eq_artinSchreier_of_dvd_carlitzL_pred_sub_C {p : ℕ} [Fact p.Prime]
    {℘ : (ZMod p)[X]} (hmon : ℘.Monic) (hirr : Irreducible ℘) (hdeg : ℘.natDegree = p)
    {c : ZMod p} (hc : c ≠ 0) (hdvd : ℘ ∣ carlitzL (ZMod p) (p - 1) - C c) :
    c = -1 ∧ derivative ℘ = -1 ∧ ∃ m : ZMod p, m ≠ 0 ∧ ℘ = X ^ p - X - C m := by
  have hder : derivative ℘ = C c := by
    have h := ((specialWilson_tfae (Fact.out : p.Prime).one_lt hc hmon hirr hdeg).out 1 3).mp hdvd
    rwa [neg_one_pow_pred_zmod, one_mul] at h
  obtain ⟨hc_eq, ⟨m, hm, h℘⟩, -⟩ :=
    eq_artinSchreier_of_monic_irreducible_natDegree_eq_char hmon hirr hdeg hc hder
  exact ⟨hc_eq, by rw [hder, hc_eq, C_neg, C_1], m, hm, h℘⟩

/-- Intended-domain joint non-vacuity and separation check over `ZMod 3` with `d = 3 > 1`,
`c = 1 : ZMod 3`, `c' = (-1 : ZMod 3)`, and `℘ = X ^ 3 - X - 1`: simultaneously verifies
the pure and mixed Wilson second-derivative characterizations, the Carlitz harmonic-sum
characterization and `p - 2` multiplicity, Borisov's gcd criterion, all four special Wilson
prime equivalences (with multiplicity `p - 1` in `L_2 + 1` and `1` in `D_2 + 1`), the Remark
7.3(i) non-Wieferich equivalences for `d > 1` (`℘`) and `d = 1` (`X`), translation-orbit
divisibility, non-divisibility by primes of degree `< d`, the `d = 1` linear characterization, and
converse Artin–Schreier classification (yielding negative separation for `L_2 - 1`). -/
theorem factorizations_nonvacuity_zmod_three :
    let ℘ : (ZMod 3)[X] := X ^ 3 - X - 1
    let d : ℕ := 3
    let c : ZMod 3 := 1
    let c' : ZMod 3 := -1
    1 < d ∧ 2 < ringChar (ZMod 3) ∧
    ℘.Monic ∧ Irreducible ℘ ∧ ℘.natDegree = d ∧
    IsWilsonPrime (ZMod 3) ℘ ∧ derivative (derivative ℘) = 0 ∧
    IsWieferich (ZMod 3) ℘ (derivative ℘) ∧
    (℘ ∣ -derivative (carlitzL (ZMod 3) (d - 1))) ∧
    (℘ ∣ (carlitzHarmonicSum (ZMod 3) d).num) ∧
    (℘ ^ (ringChar (ZMod 3) - 2) ∣ (carlitzHarmonicSum (ZMod 3) d).num) ∧
    (ringChar (ZMod 3) ∣ d ∨ ringChar (ZMod 3) ∣ d - 1) ∧
    ¬ IsCoprime (carlitzL (ZMod 3) (d - 1) + C c) (bracketPoly (ZMod 3) d) ∧
    ringChar (ZMod 3) ∣ d ∧
    (℘ ∣ carlitzL (ZMod 3) (d - 1) - C c') ∧
    (℘.comp (X + C c) ∣ carlitzL (ZMod 3) (d - 1) - C c') ∧
    (℘ ^ (ringChar (ZMod 3) - 1) ∣ carlitzL (ZMod 3) (d - 1) - C c') ∧
    (℘ ∣ carlitzD (ZMod 3) (d - 1) + (-1 : (ZMod 3)[X]) ^ d * C c') ∧
    ¬ (℘ ^ 2 ∣ carlitzD (ZMod 3) (d - 1) + (-1 : (ZMod 3)[X]) ^ d * C c') ∧
    ¬ ((X : (ZMod 3)[X]) ∣ carlitzL (ZMod 3) (d - 1) - C c') ∧
    ¬ ((X : (ZMod 3)[X]) ∣ carlitzD (ZMod 3) (d - 1) + (-1 : (ZMod 3)[X]) ^ d * C c') ∧
    (derivative (X : (ZMod 3)[X]) = 1 ∧
      ∃ a : (ZMod 3)[X], (X : (ZMod 3)[X]) = a ^ ringChar (ZMod 3) + X) ∧
    derivative ℘ = (-1 : (ZMod 3)[X]) ^ (d - 1) * C c' ∧
    (∃ a : (ZMod 3)[X], ℘ = a ^ ringChar (ZMod 3) + (-1 : (ZMod 3)[X]) ^ (d - 1) * C c' * X) ∧
    (∀ q_pr : (ZMod 3)[X], q_pr.Monic → Irreducible q_pr → ¬ IsWieferich (ZMod 3) q_pr ℘) ∧
    (℘ ∣ carlitzL (ZMod 3) (d - 1) ^ (Nat.card (ZMod 3) - 1) - 1) ∧
    ((∀ q_pr : (ZMod 3)[X], q_pr.Monic → Irreducible q_pr → ¬ IsWieferich (ZMod 3) q_pr X) ∧
      ((X : (ZMod 3)[X]) ∣ carlitzL (ZMod 3) 0 ^ (Nat.card (ZMod 3) - 1) - 1)) ∧
    ¬ (℘ ∣ carlitzL (ZMod 3) (d - 1) - C c) := by
  intro ℘ d c c'
  have h℘_eq : ℘ = X ^ 3 - X - C (1 : ZMod 3) := by dsimp only [℘]; rw [C_1]
  have ⟨hmon, hirr, hdeg, hder⟩ := h℘_eq ▸ artinSchreier_spec (p := 3) (m := 1) (by decide)
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hp : 2 < ringChar (ZMod 3) := by rw [hchar]; decide
  have hd : 1 < d := by decide
  have hder2 : derivative (derivative ℘) = 0 := by
    rw [hder, show (-1 : (ZMod 3)[X]) ^ (3 - 1) * C (-1 : ZMod 3) = C (-1 : ZMod 3) by
        rw [show (3 - 1 : ℕ) = 2 from rfl, neg_one_sq, one_mul, C_neg, C_1], derivative_C]
  have htfae3 := wilson_tfae hp hmon hirr
  have hwil : IsWilsonPrime (ZMod 3) ℘ := (htfae3.out 2 1).mp hder2
  have hwie : IsWieferich (ZMod 3) ℘ (derivative ℘) :=
    (isWilsonPrime_iff_isWieferich_derivative hp hmon hirr).mp hwil
  have htfae5 := wilson_tfae_carlitzHarmonic hp hmon hirr hdeg
  have hc' : c' ≠ 0 := by decide
  have hc : c ≠ 0 := by decide
  have htfae7 := specialWilson_tfae hd hc' hmon hirr hdeg
  have htfae_nowie := no_wieferich_prime_tfae hd hmon hirr hdeg
  have hL_dvd : ℘ ∣ carlitzL (ZMod 3) (d - 1) - C c' := by
    rw [show c' = -1 from rfl, C_neg, C_1, sub_neg_eq_add, h℘_eq]
    exact artinSchreier_dvd_carlitzL_pred_add_one (p := 3) (m := 1) (by decide)
  have hnot_cop : ¬ IsCoprime (carlitzL (ZMod 3) (d - 1) + C c) (bracketPoly (ZMod 3) d) := by
    intro hcop
    have hbr : ℘ ∣ bracketPoly (ZMod 3) d :=
      (dvd_bracketPoly_iff_natDegree_dvd hirr d).mpr (hdeg.symm ▸ dvd_rfl)
    have hL_add : ℘ ∣ carlitzL (ZMod 3) (d - 1) + C c := by
      simpa only [c', c, C_neg, C_1, sub_neg_eq_add] using hL_dvd
    exact hirr.not_isUnit (hcop.isUnit_of_dvd' hL_add hbr)
  have hnot_c : ¬ (℘ ∣ carlitzL (ZMod 3) (d - 1) - C c) := fun hdvd_c ↦
    absurd (eq_artinSchreier_of_dvd_carlitzL_pred_sub_C hmon hirr hdeg hc hdvd_c).1 (by decide)
  exact ⟨hd, hp, hmon, hirr, hdeg, hwil, hder2, hwie,
    (htfae5.out 1 3).mp hwil, (htfae5.out 1 4).mp hwil,
    pow_char_sub_two_dvd_carlitzHarmonicSum_num hp hmon hirr hdeg hwil,
    (by simpa only [hdeg] using char_dvd_or_sub_one_dvd_of_wilson hp hmon hirr hwil),
    hnot_cop, borisov_char_dvd_of_not_isCoprime hd hc hnot_cop,
    hL_dvd, (dvd_carlitzL_sub_C_comp_X_add_C_iff c).mpr hL_dvd,
    pow_char_sub_one_dvd_carlitzL_sub_C hd hc' hmon hirr hdeg hL_dvd,
    (htfae7.out 1 2).mp hL_dvd, carlitzD_add_C_multiplicity_one hd c' hirr hdeg,
    not_dvd_carlitzL_sub_C_of_natDegree_lt hc' irreducible_X (by rw [natDegree_X]; decide),
    not_dvd_carlitzD_add_C_of_natDegree_lt hc' irreducible_X (by rw [natDegree_X]; decide),
    monic_natDegree_one_derivative_and_pow_char monic_X natDegree_X,
    hder, ⟨X - 1, by
      rw [h℘_eq, hchar, sub_pow_char, one_pow]
      simp only [d, c', Nat.add_one_sub_one, neg_one_sq, one_mul, C_neg, C_1]
      ring⟩,
    (htfae_nowie.out 1 3
      (b := ∃ c : ZMod 3, c ≠ 0 ∧ ℘ ∣ carlitzL (ZMod 3) (d - 1) - C c)).mpr ⟨c', hc', hL_dvd⟩,
    (htfae_nowie.out 2 3
      (b := ∃ c : ZMod 3, c ≠ 0 ∧ ℘ ∣ carlitzL (ZMod 3) (d - 1) - C c)).mpr ⟨c', hc', hL_dvd⟩,
    no_wieferich_prime_deg_one monic_X natDegree_X,
    hnot_c⟩

end RemarksAndExamples

end Papers.arxiv_2211_01076

end
