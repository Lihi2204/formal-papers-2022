module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Chen, Chang Xu, Xiaoxia Wang, "Some
   new results about 𝑞-trinomial coefficients", arXiv:2202.09781,
   https://arxiv.org/abs/2202.09781, DOI: https://doi.org/10.1090/proc/16375. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.CyclotomicQBinom
public import PaperLib.NumberTheory.QSeries.QTrinomial
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Papers.arxiv_2202_09781.CentralSums
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# Contiguous Cyclotomic Congruences for Andrews–Baxter $q$-Trinomial Coefficients

This module formalizes the contiguous modulo-$\Phi_n(q)$ congruences for Andrews–Baxter
$q$-trinomial coefficients (Theorems 1.4, 1.5, and 1.6, both Section 1 compatibility remarks, and
all intermediate identities and congruences in Sections 3–5) from Yifan Chen, Chang Xu, and
Xiaoxia Wang, *"Some new results about $q$-trinomial coefficients"* (`arXiv:2202.09781v1`), proved
under standard Lean axioms.

## Main declarations
- `thm4_qTrinom_contiguous_one`, `thm4_qTrinom_contiguous_one_ring`: first contiguous congruence.
- `eq32_qTrinom_three_part_split`, `eq33_first_two_parts_mod_cyclotomic`,
  `eq34_third_part_mod_cyclotomic`, `eq35_reindexed_sum_mod_cyclotomic`,
  `thm5_qTrinom_contiguous_two`, `thm5_qTrinom_contiguous_two_ring`,
  `remark_thm4_zero_congr_thm5_n`: second contiguous congruence and Section 4 split.
- `thm6_qTrinom_mod_cyclotomic_poly`, `thm6_qTrinom_mod_cyclotomic_poly_ring`,
  `thm6_qTrinom_mod_cyclotomic`, `thm6_qTrinom_mod_cyclotomic_eq_add_two_poly`,
  `thm6_qTrinom_mod_cyclotomic_eq_add_two_laurent`, `thm6_qTrinom_mod_cyclotomic_repaired`,
  `thm6_counterexample_eq_add_two`, `thm6_counterexample_eq_add_two_laurent`,
  `remark_thm5_thm6_compatibility`: block-shifted congruences and $a = b + 2$ boundary analysis.

## Source correspondence
`main.tex` (`arXiv:2202.09781v1`): Theorem 1.4 / Eq. (1.8)
(lines 167–173, 355–374) → `thm4_*`; Theorem 1.5 / Eq. (1.9), Eqs. (4.1)–(4.4)
(lines 174–181, 376–410) → `eq32_*`–`eq35_*`, `thm5_*`, `remark_thm4_zero_congr_thm5_n`;
Theorem 1.6 / Eq. (1.10) (lines 182–192, 412–429) → `thm6_*`, `remark_thm5_thm6_compatibility`.
-/

public section

namespace Papers.arxiv_2202_09781

open QAnalogue
open Polynomial (cyclotomic X aeval)
open LaurentPolynomial (T)
open TauCeti (laurentEval laurentEval_T laurentEval_T_one)
open scoped Polynomial

private lemma cyclotomic_int_dvd_iff_aeval_zero {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K]
    [CharZero K] {ζ : K} (hζ : IsPrimitiveRoot ζ n) (F : ℤ[X]) :
    cyclotomic n ℤ ∣ F ↔ aeval ζ F = 0 := by
  have hcast : aeval ζ (F.map (Int.castRingHom ℚ)) = aeval ζ F :=
    Polynomial.aeval_map_algebraMap ℚ ζ F
  rw [cyclotomic_int_dvd_iff_aeval_of_isPrimitiveRoot hn hζ, hcast]

private lemma laurentEval_eq_of_dvd {n : ℕ} (hn : 1 ≤ n) {K : Type*} [Field K] [CharZero K]
    (ζ : Kˣ) (hζ : IsPrimitiveRoot (ζ : K) n) {A B : LaurentPolynomial ℤ}
    (h : (cyclotomic n ℤ).toLaurent ∣ A - B) :
    laurentEval (R := ℤ) ζ A = laurentEval (R := ℤ) ζ B := by
  have h0 := (cyclotomic_toLaurent_int_dvd_iff_laurentEval hn ζ hζ (A - B)).mp h
  rwa [map_sub, sub_eq_zero] at h0

private lemma zpow_zeta_eq_of_two_mul_eq {K : Type*} [Field K] {n : ℕ} {ζ : Kˣ}
    (hζ : IsPrimitiveRoot (ζ : K) n) {e₁ e₂ q : ℤ} (h : 2 * e₁ = 2 * (q * (n : ℤ) + e₂)) :
    ((ζ ^ e₁ : Kˣ) : K) = ((ζ ^ e₂ : Kˣ) : K) := by
  have hζn : (ζ ^ (n : ℤ) : Kˣ) = 1 := Units.ext (by simpa [zpow_natCast] using hζ.pow_eq_one)
  exact congrArg Units.val (by rw [show e₁ = q * (n : ℤ) + e₂ by omega, zpow_add,
    mul_comm q (n : ℤ), zpow_mul, hζn, one_zpow, one_mul])

private lemma neg_one_pow_mul_self {R : Type*} [CommRing R] (m : ℕ) :
    (-1 : R) ^ m * (-1 : R) ^ m = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

private lemma two_mul_ediv_two_poly (x y : ℤ) :
    2 * (((2 * x + y + 1) * y) / 2) = (2 * x + y + 1) * y := by
  obtain ⟨t, ht⟩ := two_dvd_sq_add_self y
  have ⟨m, hm⟩ : (2 : ℤ) ∣ (2 * x + y + 1) * y := ⟨x * y + t, by linear_combination ht⟩
  rw [hm]; omega

private lemma two_mul_ediv_two_consec (y : ℤ) : 2 * ((y * (y + 1)) / 2) = y * (y + 1) := by
  obtain ⟨t, ht⟩ := two_dvd_sq_add_self y
  rw [show y * (y + 1) = 2 * t by linear_combination ht]; omega

private lemma two_mul_ediv_two_sq_add (y : ℤ) : 2 * ((y ^ 2 + y) / 2) = y ^ 2 + y := by
  obtain ⟨t, ht⟩ := two_dvd_sq_add_self y; rw [ht]; omega

private lemma shifted_summand_eval_eq {K : Type*} [Field K] [CharZero K] {a m n k j : ℕ}
    {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) n) (hn : 1 ≤ n) (ha : 1 ≤ a) (hk : k ≤ n - 1)
    (c : LaurentPolynomial ℤ) (hd3 : (cyclotomic n ℤ).toLaurent ∣
      qBinom (T 1 : LaurentPolynomial ℤ) (a * n - 1 - k) (k + (m * n + j)) -
        c * (-1 : LaurentPolynomial ℤ) ^ (k + j) *
          T (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) *
          qBinom (T 1) (2 * k + j) k) :
    laurentEval (R := ℤ) ζ ((T 1 : LaurentPolynomial ℤ) ^ (k * (k + (m * n + j))) *
        qBinom (T 1) (a * n - 1) k * qBinom (T 1) (a * n - 1 - k) (k + (m * n + j))) =
      laurentEval (R := ℤ) ζ c * (-1 : K) ^ j * ((ζ ^ (-(((j : ℤ) ^ 2 + (j : ℤ)) / 2)) : Kˣ) : K) *
        (((ζ ^ (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) : Kˣ) : K) *
          qBinom (ζ : K) (2 * k + j) k) := by
  rw [map_mul, map_mul, laurentEval_eq_of_dvd hn ζ hζ
      (eq23_qBinom_mul_sub_one_mod_cyclotomic (a := a) (n := n) (k := k) ha hn hk),
    laurentEval_eq_of_dvd hn ζ hζ hd3]
  simp only [map_pow, map_mul, map_neg, map_one, laurentEval_T, zpow_one, laurentEval_qBinom_T_one]
  rw [show (ζ : K) ^ (k * (k + (m * n + j))) = (ζ : K) ^ (k * (k + j)) by
    rw [show k * (k + (m * n + j)) = n * (k * m) + k * (k + j) by ring,
      pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ (k + j) = (-1 : K) ^ j := by
    rw [pow_add, ← mul_assoc, neg_one_pow_mul_self, one_mul]
  have hzpow : (ζ : K) ^ (k * (k + j)) * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) *
      ((ζ ^ (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) : Kˣ) : K) =
      ((ζ ^ (-(((j : ℤ) ^ 2 + (j : ℤ)) / 2)) : Kˣ) : K) *
        ((ζ ^ (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) : Kˣ) : K) := by
    simp only [← zpow_natCast, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_add]
    refine zpow_zeta_eq_of_two_mul_eq hζ (q := 0) ?_
    have hc := two_mul_ediv_two_consec (k : ℤ); have hs := two_mul_ediv_two_sq_add (j : ℤ)
    have hE2 := two_mul_ediv_two_poly (k : ℤ) ((k : ℤ) + (j : ℤ))
    rw [show 2 * (k : ℤ) + ((k : ℤ) + (j : ℤ)) + 1 = 3 * (k : ℤ) + (j : ℤ) + 1 by ring] at hE2
    rw [show ((k * (k + j) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + (j : ℤ)) by push_cast; rfl]
    linear_combination -hc - hE2 + hs
  trans laurentEval (R := ℤ) ζ c * ((-1 : K) ^ k * (-1 : K) ^ (k + j)) *
      ((ζ : K) ^ (k * (k + j)) * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) *
        ((ζ ^ (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) : Kˣ) : K)) *
      qBinom (ζ : K) (2 * k + j) k
  · ring
  · rw [hsign, hzpow]; ring

/-- First contiguous $q$-trinomial congruence modulo $\Phi_n(q)$ in `LaurentPolynomial ℤ` for
$a \ge 1$, odd $n$, and $0 \le j \le n - 1$. -/
theorem thm4_qTrinom_contiguous_one {a n : ℕ} {j : ℤ} (ha : 1 ≤ a) (hn : Odd n) (hj0 : 0 ≤ j)
    (hjn : j ≤ (n : ℤ) - 1) :
    (cyclotomic n ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) (a * n - 1)
      ((a : ℤ) * (n : ℤ) - (n : ℤ) + j) - (legendreSym 3 ((n : ℤ) - j) : LaurentPolynomial ℤ) *
        T ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6 - (j ^ 2 + j) / 2) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  let jn : ℕ := j.toNat; have hjn_cast : (jn : ℤ) = j := Int.toNat_of_nonneg hj0
  have hjn_le : jn ≤ n - 1 := by omega
  have han : n ≤ a * n := Nat.le_mul_of_pos_left n ha
  have hmul_a : (a - 1) * n = a * n - n := by rw [Nat.sub_mul, one_mul]
  let qL : LaurentPolynomial ℤ := T 1
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, show (a : ℤ) * (n : ℤ) - (n : ℤ) + j =
      (((a - 1) * n + jn : ℕ) : ℤ) by
        rw [Nat.cast_add, Nat.cast_mul, Int.natCast_sub ha, Nat.cast_one, hjn_cast]; ring,
    qTrinom_natCast_eq_sum_div_two _ (by omega),
    show a * n - 1 - ((a - 1) * n + jn) = n - 1 - jn by omega, map_sum]
  trans ((-1 : K) ^ jn * ((ζ ^ (-(((jn : ℤ) ^ 2 + (jn : ℤ)) / 2)) : Kˣ) : K)) *
      laurentEval (R := ℤ) ζ (∑ k ∈ Finset.range ((n - 1 - jn) / 2 + 1),
        T (-((k : ℤ) * ((k : ℤ) + 1 + (jn : ℤ)))) * qBinom qL (2 * k + jn) k)
  · rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; have hd3 : (cyclotomic n ℤ).toLaurent ∣
        qBinom qL (a * n - 1 - k) (k + ((a - 1) * n + jn)) - (1 : LaurentPolynomial ℤ) *
          (-1 : LaurentPolynomial ℤ) ^ (k + jn) *
          T (-(((3 * (k : ℤ) + (jn : ℤ) + 1) * ((k : ℤ) + (jn : ℤ))) / 2)) *
          qBinom qL (2 * k + jn) k := by
      rw [one_mul, show a * n - 1 - k = a * n - k - 1 by omega,
        show k + ((a - 1) * n + jn) = a * n - n + k + jn by omega]
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · simpa only [Nat.choose_self, Nat.cast_one, one_mul] using
          qBinom_shifted_mod_cyclotomic_of_le_sub (k := 0) ha le_rfl hn1 hjn_le (Nat.zero_le _)
      · exact eq24_qBinom_an_sub_n_mod_cyclotomic ha hn1 hjn_le hkpos (by omega)
    simpa only [qL, map_one, one_mul, map_mul, laurentEval_T, laurentEval_qBinom_T_one] using
      shifted_summand_eval_eq hζ hn1 ha (by omega) 1 hd3
  · rw [laurentEval_eq_of_dvd hn1 ζ hζ (thm7_sum_half_range_shifted_central_qBinom hn hjn_le)]
    simp only [map_mul, map_pow, map_neg, map_one, map_intCast, laurentEval_T, hjn_cast]
    trans ((-1 : K) ^ jn * (-1 : K) ^ jn) * (legendreSym 3 ((n : ℤ) - j) : K) *
        (((ζ ^ (-((j ^ 2 + j) / 2)) : Kˣ) : K) *
          ((ζ ^ ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6) : Kˣ) : K))
    · ring
    · rw [neg_one_pow_mul_self, one_mul, ← Units.val_mul, ← zpow_add, show -((j ^ 2 + j) / 2) +
        ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6) =
        ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6) - (j ^ 2 + j) / 2 by ring]

/-- Commutative-ring form of the first contiguous $q$-trinomial congruence modulo $\Phi_n(q)$
in `LaurentPolynomial R` for $a \ge 1$, odd $n$, and $0 \le j \le n - 1$. -/
theorem thm4_qTrinom_contiguous_one_ring (R : Type*) [CommRing R] {a n : ℕ} {j : ℤ} (ha : 1 ≤ a)
    (hn : Odd n) (hj0 : 0 ≤ j) (hjn : j ≤ (n : ℤ) - 1) :
    (cyclotomic n R).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial R) (a * n - 1)
      ((a : ℤ) * (n : ℤ) - (n : ℤ) + j) - (legendreSym 3 ((n : ℤ) - j) : LaurentPolynomial R) *
        T ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6 - (j ^ 2 + j) / 2) := by
  simpa only [map_sub, map_mul, map_intCast, mapRingHom_T, mapRingHom_qTrinom_T_one] using
    cyclotomic_toLaurent_dvd_of_int R (thm4_qTrinom_contiguous_one ha hn hj0 hjn)

/-- Three-part summation split of $\left(\binom{a n - 1}{a n - 2 n + j}\right)_q$ over any
commutative ring `A` for $a \ge 2$, $n \ge 1$, and $1 \le j \le n - 1$. -/
theorem eq32_qTrinom_three_part_split {A : Type*} [CommRing A] (q : A) {a n j : ℕ} (ha : 2 ≤ a)
    (hn : 1 ≤ n) (hj1 : 1 ≤ j) (hj : j ≤ n - 1) :
    qTrinom q (a * n - 1) ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + (j : ℤ)) =
      qBinom q (a * n - 1) (a * n - 2 * n + j) + (∑ k ∈ Finset.Icc 1 (n - j - 1),
        q ^ (k * (k + (a * n - 2 * n + j))) * qBinom q (a * n - 1) k *
          qBinom q (a * n - 1 - k) (k + (a * n - 2 * n + j))) +
        ∑ k ∈ Finset.Icc (n - j) ((2 * n - j - 1) / 2), q ^ (k * (k + (a * n - 2 * n + j))) *
          qBinom q (a * n - 1) k * qBinom q (a * n - 1 - k) (k + (a * n - 2 * n + j)) := by
  have han2 : 2 * n ≤ a * n := Nat.mul_le_mul_right n ha; let J : ℕ := a * n - 2 * n + j
  rw [show (a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + (j : ℤ) = (J : ℤ) by
      dsimp [J]; rw [Int.natCast_sub han2, Nat.cast_mul, Nat.cast_mul]; rfl,
    qTrinom_natCast_eq_sum_div_two q (by omega), show a * n - 1 - J = 2 * n - j - 1 by omega]
  let g : ℕ → A := fun k ↦
    q ^ (k * (k + J)) * qBinom q (a * n - 1) k * qBinom q (a * n - 1 - k) (k + J)
  have hdisj : Disjoint (Finset.range (n - j)) (Finset.Icc (n - j) ((2 * n - j - 1) / 2)) :=
    Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ by simp at hk1 hk2; omega
  change ∑ k ∈ Finset.range ((2 * n - j - 1) / 2 + 1), g k = qBinom q (a * n - 1) J +
    (∑ k ∈ Finset.Icc 1 (n - j - 1), g k) + ∑ k ∈ Finset.Icc (n - j) ((2 * n - j - 1) / 2), g k
  rw [show Finset.range ((2 * n - j - 1) / 2 + 1) =
      Finset.range (n - j) ∪ Finset.Icc (n - j) ((2 * n - j - 1) / 2) by ext; simp; omega,
    Finset.sum_union hdisj, show Finset.range (n - j) = insert 0 (Finset.Icc 1 (n - j - 1)) by
      ext; simp; omega, Finset.sum_insert (by simp)]; simp [g, qBinom_zero_right]

/-- Congruence modulo $\Phi_n(q)$ for the first two parts ($0 \le k \le n - j - 1$) of
$\left(\binom{a n - 1}{a n - 2 n + j}\right)_q$ for $a \ge 2$, odd $n$, and $0 \le j \le n - 1$. -/
theorem eq33_first_two_parts_mod_cyclotomic {a n j : ℕ} (ha : 2 ≤ a) (hn : Odd n) (hj : j ≤ n - 1) :
    (cyclotomic n ℤ).toLaurent ∣ (qBinom (T 1 : LaurentPolynomial ℤ) (a * n - 1)
      (a * n - 2 * n + j) + ∑ k ∈ Finset.Icc 1 (n - j - 1), (T 1 : LaurentPolynomial ℤ) ^
        (k * (k + (a * n - 2 * n + j))) * qBinom (T 1) (a * n - 1) k *
        qBinom (T 1) (a * n - 1 - k) (k + (a * n - 2 * n + j))) -
      (((a : ℤ) - 1 : LaurentPolynomial ℤ) *
        (legendreSym 3 ((n : ℤ) - (j : ℤ)) : LaurentPolynomial ℤ) *
        T ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6 -
          ((j : ℤ) ^ 2 + (j : ℤ)) / 2)) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  have han2 : 2 * n ≤ a * n := Nat.mul_le_mul_right n ha
  have hmul_a : (a - 2) * n = a * n - 2 * n := Nat.sub_mul a 2 n
  let qL : LaurentPolynomial ℤ := T 1
  let g : ℕ → LaurentPolynomial ℤ := fun k ↦ qL ^ (k * (k + ((a - 2) * n + j))) *
    qBinom qL (a * n - 1) k * qBinom qL (a * n - 1 - k) (k + ((a - 2) * n + j))
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, show qBinom qL (a * n - 1) (a * n - 2 * n + j) +
      (∑ k ∈ Finset.Icc 1 (n - j - 1), qL ^ (k * (k + (a * n - 2 * n + j))) *
        qBinom qL (a * n - 1) k * qBinom qL (a * n - 1 - k) (k + (a * n - 2 * n + j))) =
      ∑ k ∈ Finset.range (n - j), g k by
    rw [show Finset.range (n - j) = insert 0 (Finset.Icc 1 (n - j - 1)) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]; simp [g, hmul_a, qBinom_zero_right], map_sum]
  let c : LaurentPolynomial ℤ := (((a : ℤ) - 1 : ℤ) : LaurentPolynomial ℤ)
  trans (laurentEval (R := ℤ) ζ c * (-1 : K) ^ j *
      ((ζ ^ (-(((j : ℤ) ^ 2 + (j : ℤ)) / 2)) : Kˣ) : K)) *
      laurentEval (R := ℤ) ζ (∑ k ∈ Finset.range (n - j),
        T (-((k : ℤ) * ((k : ℤ) + 1 + (j : ℤ)))) * qBinom qL (2 * k + j) k)
  · rw [map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; have hd3 : (cyclotomic n ℤ).toLaurent ∣
        qBinom qL (a * n - 1 - k) (k + ((a - 2) * n + j)) - c * (-1 : LaurentPolynomial ℤ) ^
          (k + j) * T (-(((3 * (k : ℤ) + (j : ℤ) + 1) * ((k : ℤ) + (j : ℤ))) / 2)) *
          qBinom qL (2 * k + j) k := by
      rw [show a * n - 1 - k = a * n - k - 1 by omega,
        show k + ((a - 2) * n + j) = a * n - 2 * n + k + j by omega]
      exact eq24_qBinom_an_sub_two_n_mod_cyclotomic (k := k) ha hn1 hj (by omega)
    simpa only [g, qL, map_mul, laurentEval_T, laurentEval_qBinom_T_one] using
      shifted_summand_eval_eq hζ hn1 (by omega) (by omega) c hd3
  · rw [laurentEval_eq_of_dvd hn1 ζ hζ (thm7_sum_shifted_central_qBinom_nat hn hj)]
    simp only [c, map_sub, map_mul, map_pow, map_neg, map_one, map_intCast, map_natCast,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, laurentEval_T]
    trans ((a : K) - 1) * ((-1 : K) ^ j * (-1 : K) ^ j) *
        (legendreSym 3 ((n : ℤ) - (j : ℤ)) : K) *
        (((ζ ^ (-(((j : ℤ) ^ 2 + (j : ℤ)) / 2)) : Kˣ) : K) *
          ((ζ ^ ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6) : Kˣ) : K))
    · ring
    · rw [neg_one_pow_mul_self, mul_one, ← Units.val_mul, ← zpow_add, show -(((j : ℤ) ^ 2 +
        (j : ℤ)) / 2) + ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6) =
        ((((n : ℤ) - (j : ℤ) - 1) * ((n : ℤ) - (j : ℤ) - 2)) / 6) -
          ((j : ℤ) ^ 2 + (j : ℤ)) / 2 by ring]

/-- Congruence modulo $\Phi_n(q)$ reducing the third part of
$\left(\binom{a n - 1}{a n - 2 n + j}\right)_q$ for $a \ge 2$, odd $n$, and $1 \le j \le n - 1$. -/
theorem eq34_third_part_mod_cyclotomic {a n j : ℕ} (ha : 2 ≤ a) (hn : Odd n) (hj1 : 1 ≤ j)
    (hj : j ≤ n - 1) :
    (cyclotomic n ℤ).toLaurent ∣ (∑ k ∈ Finset.Icc (n - j) ((2 * n - j - 1) / 2),
      (T 1 : LaurentPolynomial ℤ) ^ (k * (k + (a * n - 2 * n + j))) * qBinom (T 1) (a * n - 1) k *
        qBinom (T 1) (a * n - 1 - k) (k + (a * n - 2 * n + j))) -
      (-((-1 : LaurentPolynomial ℤ) ^ j * T (-(((j : ℤ) ^ 2 + (j : ℤ)) / 2)) *
        ∑ k ∈ Finset.Icc (n - j) ((2 * n - j - 1) / 2),
          T (-((k : ℤ) ^ 2 + (k : ℤ) * (j : ℤ) + (k : ℤ))) * qBinom (T 1) (2 * k + j) k)) := by
  obtain ⟨d, hd⟩ := hn; have hn1 : 1 ≤ n := by omega
  have han2 : 2 * n ≤ a * n := Nat.mul_le_mul_right n ha
  have hmul1 : (a - 1) * n = a * n - n := by rw [Nat.sub_mul, one_mul]
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, map_sum, map_neg, map_mul, map_mul, map_pow, map_neg, map_one,
    laurentEval_T, map_sum, ← neg_mul, ← neg_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk; let s : ℕ := k + j - n
  rw [map_mul, map_mul, map_pow, laurentEval_T_one, laurentEval_qBinom_T_one,
    laurentEval_qBinom_T_one, map_mul, laurentEval_T, laurentEval_qBinom_T_one,
    show (ζ : K) ^ (k * (k + (a * n - 2 * n + j))) = (ζ : K) ^ (k * (k + j)) by
      rw [← Nat.sub_mul a 2 n, show k * (k + ((a - 2) * n + j)) =
        n * (k * (a - 2)) + k * (k + j) by ring, pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul],
    show qBinom (ζ : K) (a * n - 1) k =
        (-1 : K) ^ k * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) by
      simpa only [laurentEval_qBinom_T_one, map_mul, map_pow, map_neg, map_one, laurentEval_T] using
        laurentEval_eq_of_dvd hn1 ζ hζ
          (eq23_qBinom_mul_sub_one_mod_cyclotomic (a := a) (by omega) hn1 (by omega)),
    show qBinom (ζ : K) (a * n - 1 - k) (k + (a * n - 2 * n + j)) = (-1 : K) ^ s *
        ((ζ ^ (-(((2 * (k : ℤ) + (s : ℤ) + 1) * (s : ℤ)) / 2)) : Kˣ) : K) *
          qBinom (ζ : K) (2 * k + j) k by
      rw [show a * n - 1 - k = (a - 1) * n + (n - 1 - k) by omega,
        show k + (a * n - 2 * n + j) = (a - 1) * n + s by omega,
        qBinom_isPrimitiveRoot_add_mul hn1 hζ (a - 1) (a - 1) (by omega) (by omega),
        Nat.choose_self, Nat.cast_one, one_mul,
        qBinom_isPrimitiveRoot_sub_one_sub hζ hn1 (r := k) (s := s) (by omega),
        show qBinom (ζ : K) (k + s) s = qBinom (ζ : K) (k + s) k by
          simpa [Nat.add_sub_cancel_left] using
            qBinom_sub_self (ζ : K) (n := k + s) (k := k) (by omega),
        ← show qBinom (ζ : K) (2 * k + j) k = qBinom (ζ : K) (k + s) k by
          rw [show 2 * k + j = 1 * n + (k + s) by omega, show k = 0 * n + k by simp,
            qBinom_isPrimitiveRoot_add_mul hn1 hζ 1 0 (by omega) (by omega)]; simp]]
  have hsign : (-1 : K) ^ k * (-1 : K) ^ s = -((-1 : K) ^ j) := by
    have hodd := neg_one_pow_mul_self (R := K) (2 * d + 1)
    rw [show (-1 : K) ^ k * (-1 : K) ^ s =
      (-1 : K) ^ (k + s + (2 * d + 1)) * (-1 : K) ^ (2 * d + 1) by
        rw [pow_add (a := (-1 : K)) (k + s), pow_add (a := (-1 : K)) k s]
        linear_combination ((-1 : K) ^ k * (-1 : K) ^ s) * hodd.symm,
      show k + s + (2 * d + 1) = 2 * k + j by omega, pow_add, pow_mul, neg_one_sq,
      one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul, mul_neg_one]
  have hzpow : (ζ : K) ^ (k * (k + j)) * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) *
      ((ζ ^ (-(((2 * (k : ℤ) + (s : ℤ) + 1) * (s : ℤ)) / 2)) : Kˣ) : K) =
      ((ζ ^ (-(((j : ℤ) ^ 2 + (j : ℤ)) / 2)) : Kˣ) : K) *
        ((ζ ^ (-((k : ℤ) ^ 2 + (k : ℤ) * (j : ℤ) + (k : ℤ))) : Kˣ) : K) := by
    simp only [← zpow_natCast, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_add]
    refine zpow_zeta_eq_of_two_mul_eq hζ (q := 2 * (k : ℤ) + (j : ℤ) - (d : ℤ)) ?_
    have hc := two_mul_ediv_two_consec (k : ℤ); have hs2 := two_mul_ediv_two_sq_add (j : ℤ)
    have hs_int : (s : ℤ) = (k : ℤ) + (j : ℤ) - (n : ℤ) := by omega
    have hn_int : (n : ℤ) = 2 * (d : ℤ) + 1 := by omega
    have hp : 2 * (((2 * (k : ℤ) + (s : ℤ) + 1) * (s : ℤ)) / 2) =
        (2 * (k : ℤ) + ((k : ℤ) + (j : ℤ) - (2 * (d : ℤ) + 1)) + 1) *
          ((k : ℤ) + (j : ℤ) - (2 * (d : ℤ) + 1)) := by rw [two_mul_ediv_two_poly, hs_int, hn_int]
    rw [show ((k * (k + j) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) + (j : ℤ)) by push_cast; rfl, hn_int]
    linear_combination -hc - hp + hs2
  trans ((-1 : K) ^ k * (-1 : K) ^ s) *
      ((ζ : K) ^ (k * (k + j)) * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) *
        ((ζ ^ (-(((2 * (k : ℤ) + (s : ℤ) + 1) * (s : ℤ)) / 2)) : Kˣ) : K)) *
      qBinom (ζ : K) (2 * k + j) k
  · ring
  · rw [hsign, hzpow]; ring

/-- Reindexed congruence modulo $\Phi_n(q)$ for the upper-interval central $q$-binomial sum
($n - j \le k \le \lfloor (2 n - j - 1) / 2 \rfloor$) for odd $n$ and $1 \le j \le n - 1$. -/
theorem eq35_reindexed_sum_mod_cyclotomic {n j : ℕ} (hn : Odd n) (hj1 : 1 ≤ j) (hj : j ≤ n - 1) :
    (cyclotomic n ℤ).toLaurent ∣ (∑ k ∈ Finset.Icc (n - j) ((2 * n - j - 1) / 2),
      T (-((k : ℤ) ^ 2 + (k : ℤ) * (j : ℤ) + (k : ℤ))) * qBinom (T 1 : LaurentPolynomial ℤ)
        (2 * k + j) k) - ((-1 : LaurentPolynomial ℤ) ^ (n - j) *
      (legendreSym 3 (j : ℤ) : LaurentPolynomial ℤ) *
        T ((((j : ℤ) - 1) * ((j : ℤ) - 2)) / 6 + (j : ℤ))) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  let qL : LaurentPolynomial ℤ := T 1
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero, map_sum]
  trans ((ζ ^ (j : ℤ) : Kˣ) : K) * laurentEval (R := ℤ) ζ
      (∑ m ∈ Finset.range ((n - 1 - (n - j)) / 2 + 1),
        T (-((m : ℤ) * ((m : ℤ) + 1 + ((n - j : ℕ) : ℤ)))) * qBinom qL (2 * m + (n - j)) m)
  · rw [map_sum, show n - 1 - (n - j) = j - 1 by omega, Finset.mul_sum,
      show Finset.Icc (n - j) ((2 * n - j - 1) / 2) =
        Finset.image (fun m ↦ (n - j) + m) (Finset.range ((j - 1) / 2 + 1)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun hk ↦ ⟨k - (n - j), by omega, by omega⟩, by rintro ⟨m, hm, rfl⟩; omega⟩,
      Finset.sum_image (fun x _ y _ hxy ↦ by omega)]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_range] at hm
    simp only [qL, map_mul, laurentEval_T, laurentEval_qBinom_T_one, ← mul_assoc]
    rw [show qBinom (ζ : K) (2 * (n - j + m) + j) (n - j + m) =
        qBinom (ζ : K) (2 * m + (n - j)) m by
      rw [show qBinom (ζ : K) (2 * (n - j + m) + j) (n - j + m) =
          qBinom (ζ : K) (2 * (n - j + m) + j) (n + m) by
        simpa [show 2 * (n - j + m) + j - (n - j + m) = n + m by omega] using
          (qBinom_sub_self (ζ : K) (n := 2 * (n - j + m) + j) (k := n - j + m) (by omega)).symm,
        show 2 * (n - j + m) + j = 1 * n + (2 * m + (n - j)) by omega,
        show n + m = 1 * n + m by omega,
        qBinom_isPrimitiveRoot_add_mul hn1 hζ 1 1 (by omega) (by omega),
        Nat.choose_self, Nat.cast_one, one_mul]]
    congr 1; rw [← Units.val_mul, ← zpow_add]
    refine zpow_zeta_eq_of_two_mul_eq hζ (q := -((n : ℤ) - (j : ℤ) + (m : ℤ) + 1)) ?_
    rw [show ((n - j + m : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) + (m : ℤ) by omega,
      show ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) by omega]; ring
  · rw [laurentEval_eq_of_dvd hn1 ζ hζ
      (thm7_sum_half_range_shifted_central_qBinom hn (j := n - j) (by omega))]
    simp only [map_mul, map_pow, map_neg, map_one, map_intCast, laurentEval_T,
      show (n : ℤ) - ((n - j : ℕ) : ℤ) = (j : ℤ) by omega]
    rw [show ((ζ ^ ((((j : ℤ) - 1) * ((j : ℤ) - 2)) / 6 + (j : ℤ)) : Kˣ) : K) =
        ((ζ ^ (j : ℤ) : Kˣ) : K) * ((ζ ^ ((((j : ℤ) - 1) * ((j : ℤ) - 2)) / 6) : Kˣ) : K) by
      rw [zpow_add, Units.val_mul, mul_comm]]; ring

/-- Compatibility modulo $\Phi_n(q)$ between the right-hand side of the first contiguous
congruence at $j = 0$ and the right-hand side of the second at $j = n$ for odd $n$. -/
theorem remark_thm4_zero_congr_thm5_n (a : ℤ) {n : ℕ} (hn : Odd n) :
    (cyclotomic n ℤ).toLaurent ∣ (legendreSym 3 (n : ℤ) : LaurentPolynomial ℤ) *
        T ((((n : ℤ) - 1) * ((n : ℤ) - 2)) / 6) - (((a - 1 : ℤ) : LaurentPolynomial ℤ) *
          (legendreSym 3 ((n : ℤ) - (n : ℤ)) : LaurentPolynomial ℤ) *
          T ((((n : ℤ) - (n : ℤ) - 1) * ((n : ℤ) - (n : ℤ) - 2)) / 6 -
            ((n : ℤ) ^ 2 + (n : ℤ)) / 2) +
        (legendreSym 3 (n : ℤ) : LaurentPolynomial ℤ) * T ((1 - (n : ℤ) ^ 2) / 3)) := by
  obtain ⟨d, hd⟩ := hn; have hn1 : 1 ≤ n := by omega
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [sub_self, legendreSym.at_zero, Int.cast_zero, mul_zero, zero_mul, zero_add,
    map_sub, sub_eq_zero, map_mul, map_mul, laurentEval_T, laurentEval_T]
  by_cases hleg : legendreSym 3 (n : ℤ) = 0
  · simp [hleg]
  · congr 1; obtain ⟨t6, ht6⟩ := six_dvd_sub_one_mul_sub_two_of_legendreSym_ne_zero hleg
    obtain ⟨t3, ht3⟩ := three_dvd_one_sub_sq_of_legendreSym_ne_zero hleg
    refine zpow_zeta_eq_of_two_mul_eq hζ (q := (d : ℤ)) ?_
    have hlin : 6 * ((((n : ℤ) - 1) * ((n : ℤ) - 2)) / 6) =
        6 * ((d : ℤ) * (n : ℤ) + (1 - (n : ℤ) ^ 2) / 3) := by
      rw [mul_add, show 6 * ((((n : ℤ) - 1) * ((n : ℤ) - 2)) / 6) =
        ((n : ℤ) - 1) * ((n : ℤ) - 2) by omega,
        show 6 * ((1 - (n : ℤ) ^ 2) / 3) = 2 * (1 - (n : ℤ) ^ 2) by omega,
        show (n : ℤ) = 2 * (d : ℤ) + 1 by omega]; ring
    omega

/-- Second contiguous $q$-trinomial congruence modulo $\Phi_n(q)$ in `LaurentPolynomial ℤ` for
$a \ge 2$, odd $n$, and $0 \le j \le n$. -/
theorem thm5_qTrinom_contiguous_two {a n : ℕ} {j : ℤ} (ha : 2 ≤ a) (hn : Odd n) (hj0 : 0 ≤ j)
    (hjn : j ≤ (n : ℤ)) :
    (cyclotomic n ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) (a * n - 1)
      ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + j) - (((a : ℤ) - 1 : LaurentPolynomial ℤ) *
        (legendreSym 3 ((n : ℤ) - j) : LaurentPolynomial ℤ) *
          T ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6 - (j ^ 2 + j) / 2) +
        (legendreSym 3 j : LaurentPolynomial ℤ) * T ((1 - j ^ 2) / 3)) := by
  obtain ⟨d, hd⟩ := hn; have hn1 : 1 ≤ n := by omega
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero]; rcases eq_or_lt_of_le hjn with rfl | hjlt
  · rw [show (a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + (n : ℤ) = (a : ℤ) * (n : ℤ) - (n : ℤ) + 0 by ring,
      laurentEval_eq_of_dvd hn1 ζ hζ
        (thm4_qTrinom_contiguous_one (a := a) (j := 0) (by omega) ⟨d, hd⟩ le_rfl (by omega))]
    simp only [sub_zero, sq, zero_mul, add_zero, EuclideanDomain.zero_div]
    simpa only [Int.cast_sub, Int.cast_natCast, Int.cast_one, sq] using
      laurentEval_eq_of_dvd hn1 ζ hζ (remark_thm4_zero_congr_thm5_n (a : ℤ) ⟨d, hd⟩)
  · let jn : ℕ := j.toNat; have hjn_cast : (jn : ℤ) = j := Int.toNat_of_nonneg hj0
    have hjn_le : jn ≤ n - 1 := by omega
    rcases Nat.eq_zero_or_pos jn with hjn0 | hjn_pos
    · obtain rfl : j = 0 := by rw [← hjn_cast, hjn0, Nat.cast_zero]
      have han2 : 2 * n ≤ a * n := Nat.mul_le_mul_right n ha
      rw [show (a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + 0 = ((a * n - 2 * n : ℕ) : ℤ) by
          rw [add_zero, Int.natCast_sub han2, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat],
        qTrinom_natCast_eq_sum_div_two _ (by omega),
        show (a * n - 1 - (a * n - 2 * n)) / 2 = n - 1 by omega,
        show Finset.range (n - 1 + 1) = insert 0 (Finset.Icc 1 (n - 0 - 1)) by
          ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
        Finset.sum_insert (by simp)]
      simpa [qBinom_zero_right, legendreSym.at_zero] using laurentEval_eq_of_dvd hn1 ζ hζ
        (eq33_first_two_parts_mod_cyclotomic (a := a) (n := n) (j := 0) ha ⟨d, hd⟩ (by omega))
    · rw [← hjn_cast, eq32_qTrinom_three_part_split _ ha hn1 hjn_pos hjn_le, map_add,
        laurentEval_eq_of_dvd hn1 ζ hζ (eq33_first_two_parts_mod_cyclotomic ha ⟨d, hd⟩ hjn_le),
        map_add]; congr 1
      rw [laurentEval_eq_of_dvd hn1 ζ hζ
          (eq34_third_part_mod_cyclotomic ha ⟨d, hd⟩ hjn_pos hjn_le), map_neg, map_mul,
        laurentEval_eq_of_dvd hn1 ζ hζ (eq35_reindexed_sum_mod_cyclotomic ⟨d, hd⟩ hjn_pos hjn_le)]
      simp only [map_mul, map_pow, map_neg, map_one, map_intCast, laurentEval_T]
      have hsign : -((-1 : K) ^ jn * (-1 : K) ^ (n - jn)) = 1 := by
        rw [← pow_add, show jn + (n - jn) = 2 * d + 1 by omega, pow_succ, pow_mul, neg_one_sq,
          one_pow, one_mul, neg_neg]
      by_cases hleg : legendreSym 3 (jn : ℤ) = 0
      · simp [hleg]
      · obtain ⟨t6, ht6⟩ := six_dvd_sub_one_mul_sub_two_of_legendreSym_ne_zero hleg
        obtain ⟨t3, ht3⟩ := three_dvd_one_sub_sq_of_legendreSym_ne_zero hleg
        have h2 := two_mul_ediv_two_sq_add (jn : ℤ)
        have h6 : 6 * ((((jn : ℤ) - 1) * ((jn : ℤ) - 2)) / 6) =
            ((jn : ℤ) - 1) * ((jn : ℤ) - 2) := by omega
        have h3 : 3 * ((1 - (jn : ℤ) ^ 2) / 3) = 1 - (jn : ℤ) ^ 2 := by omega
        have hexp : -(((jn : ℤ) ^ 2 + (jn : ℤ)) / 2) +
            ((((jn : ℤ) - 1) * ((jn : ℤ) - 2)) / 6 + (jn : ℤ)) = (1 - (jn : ℤ) ^ 2) / 3 := by
          have hlin : 6 * (-(((jn : ℤ) ^ 2 + (jn : ℤ)) / 2) +
              ((((jn : ℤ) - 1) * ((jn : ℤ) - 2)) / 6 + (jn : ℤ))) =
              6 * ((1 - (jn : ℤ) ^ 2) / 3) := by linear_combination -3 * h2 + h6 - 2 * h3
          omega
        trans (-((-1 : K) ^ jn * (-1 : K) ^ (n - jn))) * (legendreSym 3 (jn : ℤ) : K) *
            (((ζ ^ (-(((jn : ℤ) ^ 2 + (jn : ℤ)) / 2)) : Kˣ) : K) *
              ((ζ ^ ((((jn : ℤ) - 1) * ((jn : ℤ) - 2)) / 6 + (jn : ℤ)) : Kˣ) : K))
        · ring
        · rw [hsign, one_mul, ← Units.val_mul, ← zpow_add, hexp]

/-- Commutative-ring form of the second contiguous $q$-trinomial congruence modulo $\Phi_n(q)$
in `LaurentPolynomial R` for $a \ge 2$, odd $n$, and $0 \le j \le n$. -/
theorem thm5_qTrinom_contiguous_two_ring (R : Type*) [CommRing R] {a n : ℕ} {j : ℤ}
    (ha : 2 ≤ a) (hn : Odd n) (hj0 : 0 ≤ j) (hjn : j ≤ (n : ℤ)) :
    (cyclotomic n R).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial R) (a * n - 1)
      ((a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + j) - (((a : ℤ) - 1 : LaurentPolynomial R) *
        (legendreSym 3 ((n : ℤ) - j) : LaurentPolynomial R) *
          T ((((n : ℤ) - j - 1) * ((n : ℤ) - j - 2)) / 6 - (j ^ 2 + j) / 2) +
        (legendreSym 3 j : LaurentPolynomial R) * T ((1 - j ^ 2) / 3)) := by
  simpa only [map_sub, map_add, map_mul, map_one, map_intCast, mapRingHom_T,
    mapRingHom_qTrinom_T_one] using
      cyclotomic_toLaurent_dvd_of_int R (thm5_qTrinom_contiguous_two ha hn hj0 hjn)

private lemma thm6_sum_range_half_isPrimitiveRoot {K : Type*} [Field K] [CharZero K]
    {a b n : ℕ} {ζ : Kˣ} (hζ : IsPrimitiveRoot (ζ : K) n) (hn : Odd n) (hb : 1 ≤ b) (hba : b < a) :
    (∑ k ∈ Finset.range (n / 2 + 1), (ζ : K) ^ (k * (k + (b * n - 1))) *
        qBinom (ζ : K) (a * n - 1) k * qBinom (ζ : K) (a * n - 1 - k) (k + (b * n - 1))) =
      (Nat.choose a b : K) + (Nat.choose (a - 1) b : K) * (legendreSym 3 ((n : ℤ) + 1) : K) *
        (ζ : K) ^ (n * (n - 1) / 6) := by
  obtain ⟨d, hd⟩ := hn; have ⟨hn1, ha1⟩ : 1 ≤ n ∧ 1 ≤ a := by omega
  have han : n ≤ a * n := Nat.le_mul_of_pos_left n ha1
  have hbn : n ≤ b * n := Nat.le_mul_of_pos_left n hb
  have hmul_a : (a - 1) * n = a * n - n := by rw [Nat.sub_mul, one_mul]
  have hmul_b : (b - 1) * n = b * n - n := by rw [Nat.sub_mul, one_mul]
  have h0 : (ζ : K) ^ (0 * (0 + (b * n - 1))) * qBinom (ζ : K) (a * n - 1) 0 *
      qBinom (ζ : K) (a * n - 1 - 0) (0 + (b * n - 1)) = (Nat.choose (a - 1) (b - 1) : K) := by
    simp only [zero_mul, pow_zero, qBinom_zero_right, mul_one, one_mul, Nat.sub_zero, zero_add]
    rw [show a * n - 1 = (a - 1) * n + (n - 1) by omega,
      show b * n - 1 = (b - 1) * n + (n - 1) by omega,
      qBinom_isPrimitiveRoot_add_mul hn1 hζ (a - 1) (b - 1) (by omega) (by omega),
      qBinom_self, mul_one]
  have hpos : (∑ m ∈ Finset.range (n / 2), (ζ : K) ^ ((m + 1) * ((m + 1) + (b * n - 1))) *
      qBinom (ζ : K) (a * n - 1) (m + 1) * qBinom (ζ : K) (a * n - 1 - (m + 1))
        ((m + 1) + (b * n - 1))) = (Nat.choose (a - 1) b : K) *
      (-∑ m ∈ Finset.range (n / 2), (-1 : K) ^ (m + 1) * (ζ : K) ^ ((m + 1) * m / 2) *
        qBinom (ζ : K) (n - (m + 1)) (m + 1)) := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm; set k : ℕ := m + 1
    have hsymm : qBinom (ζ : K) (2 * k - 1) m = qBinom (ζ : K) (2 * k - 1) k := by
      simpa only [show 2 * k - 1 - k = m by omega] using
        qBinom_sub_self (ζ : K) (n := 2 * k - 1) (k := k) (by omega)
    have hq1 : qBinom (ζ : K) (a * n - 1) k =
        (-1 : K) ^ k * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) := by
      simpa only [laurentEval_qBinom_T_one, map_mul, map_pow, map_neg, map_one, laurentEval_T]
        using laurentEval_eq_of_dvd hn1 ζ hζ
          (eq23_qBinom_mul_sub_one_mod_cyclotomic (a := a) (n := n) (k := k) ha1 hn1 (by omega))
    have hq2 : qBinom (ζ : K) (a * n - 1 - k) (k + (b * n - 1)) = (Nat.choose (a - 1) b : K) *
        ((-1 : K) ^ m * ((ζ ^ (-(((2 * (k : ℤ) + (m : ℤ) + 1) * (m : ℤ)) / 2)) : Kˣ) : K) *
          qBinom (ζ : K) (2 * k - 1) k) := by
      rw [show a * n - 1 - k = (a - 1) * n + (n - 1 - k) by omega,
        show k + (b * n - 1) = b * n + m by omega,
        qBinom_isPrimitiveRoot_add_mul hn1 hζ (a - 1) b (by omega) (by omega),
        qBinom_isPrimitiveRoot_sub_one_sub hζ hn1 (r := k) (s := m) (by omega),
        show k + m = 2 * k - 1 by omega, hsymm]
    have hq3 : qBinom (ζ : K) (n - k) k = (-1 : K) ^ k *
        ((ζ ^ (-(((2 * (m : ℤ) + (k : ℤ) + 1) * (k : ℤ)) / 2)) : Kˣ) : K) *
        qBinom (ζ : K) (2 * k - 1) k := by
      simpa only [show n - 1 - m = n - k by omega, show m + k = 2 * k - 1 by omega] using
        qBinom_isPrimitiveRoot_sub_one_sub hζ hn1 (r := m) (s := k) (by omega)
    rw [show (ζ : K) ^ (k * (k + (b * n - 1))) = (ζ : K) ^ (k * m) by
      rw [show k * (k + (b * n - 1)) = n * (k * b) + k * m by
        rw [show k + (b * n - 1) = b * n + m by omega]; ring,
        pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul], hq1, hq2, hq3]
    have hsign1 : (-1 : K) ^ k * (-1 : K) ^ m = -1 := by
      change (-1 : K) ^ (m + 1) * (-1 : K) ^ m = -1
      rw [pow_succ]; linear_combination -(neg_one_pow_mul_self (R := K) m)
    have hzpow : (ζ : K) ^ (k * m) * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) *
        ((ζ ^ (-(((2 * (k : ℤ) + (m : ℤ) + 1) * (m : ℤ)) / 2)) : Kˣ) : K) =
        (ζ : K) ^ (k * m / 2) *
          ((ζ ^ (-(((2 * (m : ℤ) + (k : ℤ) + 1) * (k : ℤ)) / 2)) : Kˣ) : K) := by
      simp only [← zpow_natCast, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul, ← zpow_add]
      refine zpow_zeta_eq_of_two_mul_eq hζ (q := 0) ?_
      have hkm : 2 * ((k * m / 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) := by
        rw [Int.natCast_ediv, show ((2 : ℕ) : ℤ) = 2 by rfl,
          show ((k * m : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) + 1) by dsimp [k]; ring,
          two_mul_ediv_two_consec]
      have hc : 2 * (((k : ℤ) * ((k : ℤ) + 1)) / 2) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
        rw [two_mul_ediv_two_consec]; dsimp [k]; ring
      have hp1 : 2 * (((2 * (k : ℤ) + (m : ℤ) + 1) * (m : ℤ)) / 2) =
          (3 * (m : ℤ) + 3) * (m : ℤ) := by rw [two_mul_ediv_two_poly]; dsimp [k]; ring
      have hp2 : 2 * (((2 * (m : ℤ) + (k : ℤ) + 1) * (k : ℤ)) / 2) =
          (3 * (m : ℤ) + 2) * ((m : ℤ) + 1) := by rw [two_mul_ediv_two_poly]; dsimp [k]; ring
      rw [show ((k * m : ℕ) : ℤ) = ((m : ℤ) + 1) * (m : ℤ) by dsimp [k]]
      linear_combination -hc - hp1 - hkm + hp2
    trans (Nat.choose (a - 1) b : K) * ((-1 : K) ^ k * (-1 : K) ^ m) *
        ((ζ : K) ^ (k * m) * ((ζ ^ (-(((k : ℤ) * ((k : ℤ) + 1)) / 2)) : Kˣ) : K) *
          ((ζ ^ (-(((2 * (k : ℤ) + (m : ℤ) + 1) * (m : ℤ)) / 2)) : Kˣ) : K)) *
        qBinom (ζ : K) (2 * k - 1) k
    · ring
    · rw [hsign1, hzpow]; linear_combination ((Nat.choose (a - 1) b : K) * (ζ : K) ^ (k * m / 2) *
        ((ζ ^ (-(((2 * (m : ℤ) + (k : ℤ) + 1) * (k : ℤ)) / 2)) : Kˣ) : K) *
        qBinom (ζ : K) (2 * k - 1) k) * neg_one_pow_mul_self (R := K) k
  rw [Finset.sum_range_succ', add_comm, h0, hpos]
  have hez := sum_neg_one_pow_mul_qBinom_sub_div_two (ζ : K) n
  rw [Finset.sum_range_succ', show (-1 : K) ^ n = -1 by
    rw [hd, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]] at hez
  simp only [pow_zero, zero_mul, Nat.zero_div, one_mul, Nat.sub_zero, qBinom_zero_right,
    Nat.add_sub_cancel, neg_one_mul] at hez
  have hp : (Nat.choose (a - 1) (b - 1) : K) + (Nat.choose (a - 1) b : K) =
      (Nat.choose a b : K) := by
    obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
    obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    exact_mod_cast (Nat.choose_succ_succ a' b').symm
  rw [show -(∑ m ∈ Finset.range (n / 2), (-1 : K) ^ (m + 1) * (ζ : K) ^ ((m + 1) * m / 2) *
      qBinom (ζ : K) (n - (m + 1)) (m + 1)) =
      1 + (legendreSym 3 ((n : ℤ) + 1) : K) * (ζ : K) ^ (n * (n - 1) / 6) by
    linear_combination -hez, mul_add, mul_one, ← add_assoc, hp, mul_assoc]

private lemma natCast_mul_pred_div_six {n : ℕ} (hn1 : 1 ≤ n) :
    ((n * (n - 1) / 6 : ℕ) : ℤ) = (((n : ℤ) * ((n : ℤ) - 1)) / 6) := by
  rw [Int.natCast_ediv, Int.natCast_mul, Int.natCast_sub hn1]; rfl

/-- Sharp polynomial congruence modulo $\Phi_n(X)$ for $\left(\binom{a n - 1}{b n - 1}\right)_X$
in `ℤ[X]` when $a \ge 2$, $b \ge 1$, $a \le b + 1$, and $n$ is odd. -/
theorem thm6_qTrinom_mod_cyclotomic_poly {a b n : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b + 1)
    (hn : Odd n) :
    cyclotomic n ℤ ∣ polyQTrinom ℤ (a * n - 1) ((b : ℤ) * (n : ℤ) - 1) - ((Nat.choose a b : ℤ[X]) +
      (Nat.choose (a - 1) b : ℤ[X]) * (legendreSym 3 ((n : ℤ) + 1) : ℤ[X]) *
        X ^ (n * (n - 1) / 6)) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  have han1 : 1 ≤ a * n := Nat.mul_pos (by omega) hn1; have hbn1 : 1 ≤ b * n := Nat.mul_pos hb hn1
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_cyclotomicField hn1
  let ζ : (CyclotomicField n ℚ)ˣ := Units.mk0 ω (hω.ne_zero (by omega))
  rw [cyclotomic_int_dvd_iff_aeval_zero hn1 hω]
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_intCast, Polynomial.aeval_X,
    aeval_polyQTrinom, sub_eq_zero, show (b : ℤ) * (n : ℤ) - 1 = ((b * n - 1 : ℕ) : ℤ) by
      rw [Int.natCast_sub hbn1, Nat.cast_mul, Nat.cast_one]]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hle : (a + 1) * n ≤ b * n := Nat.mul_le_mul_right n hlt; rw [Nat.add_mul, one_mul] at hle
    have hlt_abs : ((a * n - 1 : ℕ) : ℤ) < |((b * n - 1 : ℕ) : ℤ)| := by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast (show a * n - 1 < b * n - 1 by omega)
    rw [qTrinom_eq_zero_of_lt ω hlt_abs, Nat.choose_eq_zero_of_lt hlt,
      Nat.choose_eq_zero_of_lt (by omega)]; simp
  · rw [qTrinom_self, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : a - 1 < a)]; simp
  · obtain rfl : a = b + 1 := by omega
    have hle_ab : b * n - 1 ≤ (b + 1) * n - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [qTrinom_natCast_eq_sum_div_two ω hle_ab, show ((b + 1) * n - 1 - (b * n - 1)) / 2 =
      n / 2 by rw [show (b + 1) * n - 1 - (b * n - 1) = n by rw [Nat.add_mul, one_mul]; omega]]
    exact thm6_sum_range_half_isPrimitiveRoot (a := b + 1) (ζ := ζ) hω hn hb (by omega)

/-- Commutative-ring polynomial congruence modulo $\Phi_n(X)$ in `R[X]` for
$\left(\binom{a n - 1}{b n - 1}\right)_X$ when $2 \le a \le b + 1$, $b \ge 1$, and $n$ is odd. -/
theorem thm6_qTrinom_mod_cyclotomic_poly_ring (R : Type*) [CommRing R] {a b n : ℕ} (ha : 2 ≤ a)
    (hb : 1 ≤ b) (hab : a ≤ b + 1) (hn : Odd n) :
    cyclotomic n R ∣ polyQTrinom R (a * n - 1) ((b : ℤ) * (n : ℤ) - 1) - ((Nat.choose a b : R[X]) +
      (Nat.choose (a - 1) b : R[X]) * (legendreSym 3 ((n : ℤ) + 1) : R[X]) *
        X ^ (n * (n - 1) / 6)) := by
  simpa only [Polynomial.map_cyclotomic_int, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_natCast, Polynomial.map_intCast,
    Polynomial.map_X, map_polyQTrinom] using
      Polynomial.map_dvd (Int.castRingHom R) (thm6_qTrinom_mod_cyclotomic_poly ha hb hab hn)

/-- Laurent-polynomial congruence modulo $\Phi_n(q)$ for $\left(\binom{a n - 1}{b n - 1}\right)_q$
in `LaurentPolynomial ℤ` when $a \ge 2$, $b \ge 1$, $a \le b + 1$, and $n$ is odd. -/
theorem thm6_qTrinom_mod_cyclotomic {a b n : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hab : a ≤ b + 1)
    (hn : Odd n) :
    (cyclotomic n ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) (a * n - 1)
      ((b : ℤ) * (n : ℤ) - 1) - ((Nat.choose a b : LaurentPolynomial ℤ) +
        (Nat.choose (a - 1) b : LaurentPolynomial ℤ) *
          (legendreSym 3 ((n : ℤ) + 1) : LaurentPolynomial ℤ) *
          T ((((n : ℤ) * ((n : ℤ) - 1)) / 6))) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  simpa only [toLaurent_polyQTrinom, map_add, map_mul, map_natCast, map_intCast,
    Polynomial.toLaurent_X_pow, natCast_mul_pred_div_six hn1] using
      cyclotomic_toLaurent_dvd_of_dvd (thm6_qTrinom_mod_cyclotomic_poly ha hb hab hn)

/-- Exact boundary polynomial congruence modulo $\Phi_n(X)$ in `ℤ[X]` at $a = b + 2$: for
$a \ge 2$, $b \ge 1$, $a = b + 2$, and odd $n$, the top summand $k = n$ contributes $+ (a - 1)$. -/
theorem thm6_qTrinom_mod_cyclotomic_eq_add_two_poly {a b n : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hab : a = b + 2) (hn : Odd n) :
    cyclotomic n ℤ ∣ polyQTrinom ℤ (a * n - 1) ((b : ℤ) * (n : ℤ) - 1) -
      ((Nat.choose a b : ℤ[X]) + ((a - 1 : ℕ) : ℤ[X]) + (Nat.choose (a - 1) b : ℤ[X]) *
        (legendreSym 3 ((n : ℤ) + 1) : ℤ[X]) * X ^ (n * (n - 1) / 6)) := by
  obtain ⟨d, hd⟩ := hn; have hn1 : 1 ≤ n := by omega
  have han : n ≤ a * n := Nat.le_mul_of_pos_left n (Nat.one_le_of_lt ha)
  have hbn : n ≤ b * n := Nat.le_mul_of_pos_left n hb
  have habn : a * n = b * n + 2 * n := by rw [hab, Nat.add_mul]
  have hmul_a : (a - 1) * n = a * n - n := by rw [Nat.sub_mul, one_mul]
  obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_cyclotomicField hn1
  let ζ : (CyclotomicField n ℚ)ˣ := Units.mk0 ω (hω.ne_zero (by omega))
  rw [cyclotomic_int_dvd_iff_aeval_zero hn1 hω]
  simp only [map_sub, map_add, map_mul, map_pow, map_natCast, map_intCast, Polynomial.aeval_X,
    aeval_polyQTrinom, sub_eq_zero, show (b : ℤ) * (n : ℤ) - 1 = ((b * n - 1 : ℕ) : ℤ) by
      rw [Int.natCast_sub (by omega), Nat.cast_mul, Nat.cast_one]]
  rw [qTrinom_natCast_eq_sum_div_two ω (by omega), show (a * n - 1 - (b * n - 1)) / 2 = n by
      rw [show a * n - 1 - (b * n - 1) = 2 * n by omega, Nat.mul_div_right _ (by decide)],
    Finset.sum_range_succ]
  have hdisj : Disjoint (Finset.range (n / 2 + 1)) (Finset.Icc (n / 2 + 1) (n - 1)) :=
    Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ by simp at hk1 hk2; omega
  have hhalf := thm6_sum_range_half_isPrimitiveRoot (a := a) (ζ := ζ) hω ⟨d, hd⟩ hb (by omega)
  dsimp [ζ] at hhalf; rw [show Finset.range n = Finset.range (n / 2 + 1) ∪
      Finset.Icc (n / 2 + 1) (n - 1) by ext; simp; omega, Finset.sum_union hdisj, hhalf,
    show (∑ k ∈ Finset.Icc (n / 2 + 1) (n - 1), ω ^ (k * (k + (b * n - 1))) *
        qBinom ω (a * n - 1) k * qBinom ω (a * n - 1 - k) (k + (b * n - 1))) = 0 by
      refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
      rw [show a * n - 1 - k = (a - 1) * n + (n - 1 - k) by omega,
        show k + (b * n - 1) = b * n + (k - 1) by omega,
        qBinom_isPrimitiveRoot_add_mul hn1 hω (a - 1) b (by omega) (by omega),
        qBinom_eq_zero_of_lt ω (n := n - 1 - k) (k := k - 1) (by omega), mul_zero, mul_zero],
    add_zero]
  have hqn := qBinom_isPrimitiveRoot_add_mul hn1 hω (a - 1) 1 (r := n - 1) (s := 0)
    (by omega) (by omega)
  simp only [one_mul, add_zero, Nat.choose_one_right, qBinom_zero_right, mul_one] at hqn
  rw [pow_mul, hω.pow_eq_one, one_pow, one_mul, show a * n - 1 - n = n + (b * n - 1) by omega,
    qBinom_self, mul_one, show a * n - 1 = (a - 1) * n + (n - 1) by omega, hqn]; ring

/-- Exact boundary Laurent-polynomial congruence modulo $\Phi_n(q)$ at $a = b + 2$ for $a \ge 2$,
$b \ge 1$, and odd $n$. -/
theorem thm6_qTrinom_mod_cyclotomic_eq_add_two_laurent {a b n : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hab : a = b + 2) (hn : Odd n) :
    (cyclotomic n ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) (a * n - 1)
      ((b : ℤ) * (n : ℤ) - 1) - ((Nat.choose a b : LaurentPolynomial ℤ) +
        ((a - 1 : ℕ) : LaurentPolynomial ℤ) + (Nat.choose (a - 1) b : LaurentPolynomial ℤ) *
          (legendreSym 3 ((n : ℤ) + 1) : LaurentPolynomial ℤ) *
          T ((((n : ℤ) * ((n : ℤ) - 1)) / 6))) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  simpa only [toLaurent_polyQTrinom, map_add, map_mul, map_natCast, map_intCast,
    Polynomial.toLaurent_X_pow, natCast_mul_pred_div_six hn1] using
      cyclotomic_toLaurent_dvd_of_dvd (thm6_qTrinom_mod_cyclotomic_eq_add_two_poly ha hb hab hn)

/-- Unified repaired polynomial congruence modulo $\Phi_n(X)$ in `ℤ[X]` for
$\left(\binom{a n - 1}{b n - 1}\right)_X$ when $2 \le a \le b + 2$, $b \ge 1$, and $n$ is odd. -/
theorem thm6_qTrinom_mod_cyclotomic_repaired {a b n : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b)
    (hab : a ≤ b + 2) (hn : Odd n) :
    cyclotomic n ℤ ∣ polyQTrinom ℤ (a * n - 1) ((b : ℤ) * (n : ℤ) - 1) -
      ((Nat.choose a b : ℤ[X]) + (if a = b + 2 then ((a - 1 : ℕ) : ℤ[X]) else 0) +
        (Nat.choose (a - 1) b : ℤ[X]) * (legendreSym 3 ((n : ℤ) + 1) : ℤ[X]) *
          X ^ (n * (n - 1) / 6)) := by
  split_ifs with h
  · exact thm6_qTrinom_mod_cyclotomic_eq_add_two_poly ha hb h hn
  · rw [add_zero]; exact thm6_qTrinom_mod_cyclotomic_poly ha hb (by omega) hn

/-- Counterexample in `LaurentPolynomial ℤ` at $(a, b, n) = (3, 1, 3)$ showing that the
uncorrected congruence for $\left(\binom{a n - 1}{b n - 1}\right)_q$ fails at $a = b + 2$. -/
theorem thm6_counterexample_eq_add_two_laurent :
    ¬ (cyclotomic 3 ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) (3 * 3 - 1)
      ((1 * 3 - 1 : ℕ) : ℤ) - ((Nat.choose 3 1 : LaurentPolynomial ℤ) +
        (Nat.choose (3 - 1) 1 : LaurentPolynomial ℤ) * (legendreSym 3 (3 + 1 : ℤ) :
          LaurentPolynomial ℤ) * T (((3 : ℤ) * ((3 : ℤ) - 1)) / 6)) := by
  intro hbad; obtain ⟨ω, hω⟩ := exists_isPrimitiveRoot_cyclotomicField (n := 3) (by decide)
  let ζ : (CyclotomicField 3 ℚ)ˣ := Units.mk0 ω (hω.ne_zero (by decide))
  have h1 := (cyclotomic_toLaurent_int_dvd_iff_laurentEval (by decide) ζ hω _).mp hbad
  have h2 := (cyclotomic_toLaurent_int_dvd_iff_laurentEval (by decide) ζ hω _).mp
    (thm6_qTrinom_mod_cyclotomic_eq_add_two_laurent (a := 3) (b := 1) (n := 3)
      (by decide) (by decide) rfl ⟨1, rfl⟩)
  simp only [map_sub, map_add, map_mul, map_natCast, map_intCast, laurentEval_qTrinom_T_one,
    laurentEval_T, show ((3 - 1 : ℕ) : CyclotomicField 3 ℚ) = 2 by norm_num] at h1 h2
  rw [show ((1 * 3 - 1 : ℕ) : ℤ) = 2 by norm_num] at h1
  rw [show ((1 : ℕ) : ℤ) * ((3 : ℕ) : ℤ) - 1 = 2 by norm_num,
    show ((3 : ℕ) : ℤ) + 1 = (3 + 1 : ℤ) by norm_num,
    show ((3 : ℕ) : ℤ) * (((3 : ℕ) : ℤ) - 1) / 6 = ((3 : ℤ) * ((3 : ℤ) - 1)) / 6 by norm_num] at h2
  exact two_ne_zero (show (2 : CyclotomicField 3 ℚ) = 0 by linear_combination h1 - h2)

/-- Counterexample in `ℤ[X]` at $(a, b, n) = (3, 1, 3)$ showing that the uncorrected congruence
for $\left(\binom{a n - 1}{b n - 1}\right)_X$ modulo $\Phi_n(X)$ fails at $a = b + 2$. -/
theorem thm6_counterexample_eq_add_two :
    ¬ cyclotomic 3 ℤ ∣ polyQTrinom ℤ (3 * 3 - 1) ((1 * 3 - 1 : ℕ) : ℤ) -
      ((Nat.choose 3 1 : ℤ[X]) + (Nat.choose (3 - 1) 1 : ℤ[X]) *
        (legendreSym 3 (3 + 1 : ℤ) : ℤ[X]) * X ^ (3 * (3 - 1) / 6)) := fun hbad ↦
  thm6_counterexample_eq_add_two_laurent <| by
    simpa only [toLaurent_polyQTrinom, map_add, map_mul, map_natCast, map_intCast,
      Polynomial.toLaurent_X_pow, natCast_mul_pred_div_six (by decide : 1 ≤ 3),
      Nat.cast_ofNat] using cyclotomic_toLaurent_dvd_of_dvd hbad

/-- Cyclotomic congruence modulo $\Phi_n(q)$ deduced by equating the second contiguous congruence
at $j = n - 1$ with the block-shifted congruence at $b = a - 1$ for $a \ge 2$ and odd $n$. -/
theorem remark_thm5_thm6_compatibility {a n : ℕ} (ha : 2 ≤ a) (hn : Odd n) :
    (cyclotomic n ℤ).toLaurent ∣ ((a : LaurentPolynomial ℤ) +
      (legendreSym 3 ((n : ℤ) + 1) : LaurentPolynomial ℤ) * T ((((n : ℤ) * ((n : ℤ) - 1)) / 6))) -
      ((((a : ℤ) - 1 : LaurentPolynomial ℤ) * T (-(((n : ℤ) * ((n : ℤ) - 1)) / 2))) +
        (legendreSym 3 ((n : ℤ) - 1) : LaurentPolynomial ℤ) *
          T (-(((n : ℤ) * ((n : ℤ) - 2)) / 3))) := by
  have hn1 : 1 ≤ n := by obtain ⟨d, rfl⟩ := hn; omega
  refine cyclotomic_toLaurent_int_dvd_of_laurentEval_eq_zero hn1 fun {K} _ _ ζ hζ ↦ ?_
  rw [map_sub, sub_eq_zero]; have h5 := laurentEval_eq_of_dvd hn1 ζ hζ
    (thm5_qTrinom_contiguous_two (a := a) (n := n) (j := (n : ℤ) - 1) ha hn (by omega) (by omega))
  rw [show (a : ℤ) * (n : ℤ) - 2 * (n : ℤ) + ((n : ℤ) - 1) = ((a - 1 : ℕ) : ℤ) * (n : ℤ) - 1 by
    rw [show ((a - 1 : ℕ) : ℤ) = (a : ℤ) - 1 by omega]; ring, laurentEval_eq_of_dvd hn1 ζ hζ
      (thm6_qTrinom_mod_cyclotomic (b := a - 1) ha (by omega) (by omega) hn)] at h5
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ha
  have hchoose_a : Nat.choose (2 + m) (2 + m - 1) = 2 + m := by
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m = (m + 1) + 1 by omega,
      Nat.choose_succ_self_right]
  rw [map_add, map_add, show laurentEval (R := ℤ) ζ
      ((legendreSym 3 ((n : ℤ) - 1) : LaurentPolynomial ℤ) * T ((1 - ((n : ℤ) - 1) ^ 2) / 3)) =
    laurentEval (R := ℤ) ζ ((legendreSym 3 ((n : ℤ) - 1) : LaurentPolynomial ℤ) *
      T (-(((n : ℤ) * ((n : ℤ) - 2)) / 3))) by
      by_cases hleg : legendreSym 3 ((n : ℤ) - 1) = 0
      · simp [hleg]
      · obtain ⟨t, ht⟩ := three_dvd_one_sub_sq_of_legendreSym_ne_zero hleg
        have : (n : ℤ) * ((n : ℤ) - 2) = -3 * t := by linear_combination -ht
        rw [show (1 - ((n : ℤ) - 1) ^ 2) / 3 = -(((n : ℤ) * ((n : ℤ) - 2)) / 3) by omega]] at h5
  simpa only [hchoose_a, Nat.choose_self, Nat.cast_one, one_mul, map_add, map_sub, map_mul,
    map_one, map_natCast, map_intCast, laurentEval_T, show (n : ℤ) - ((n : ℤ) - 1) = 1 by ring,
    legendreSym.at_one, Int.cast_one, mul_one, sub_self, zero_mul, EuclideanDomain.zero_div,
    zero_sub, show ((n : ℤ) - 1) ^ 2 + ((n : ℤ) - 1) = (n : ℤ) * ((n : ℤ) - 1) by ring] using h5

/-- Joint concrete instantiation of all three contiguous $q$-trinomial congruences on the
non-degenerate parameter tuple $(a, b, n, j) = (3, 2, 7, 2)$ with nonzero Legendre factors. -/
theorem contiguous_congruences_joint_witness :
    (cyclotomic 7 ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) 20 16 -
        (legendreSym 3 5 : LaurentPolynomial ℤ) * T (-1) ∧
      (cyclotomic 7 ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) 20 9 -
        (2 * (legendreSym 3 5 : LaurentPolynomial ℤ) * T (-1) +
          (legendreSym 3 2 : LaurentPolynomial ℤ) * T (-1)) ∧
      (cyclotomic 7 ℤ).toLaurent ∣ qTrinom (T 1 : LaurentPolynomial ℤ) 20 13 -
        (3 + (legendreSym 3 8 : LaurentPolynomial ℤ) * T 7) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := thm4_qTrinom_contiguous_one (a := 3) (n := 7) (j := 2) (by decide) ⟨3, rfl⟩
      (by decide) (by decide); norm_num at h; exact h
  · have h := thm5_qTrinom_contiguous_two (a := 3) (n := 7) (j := 2) (by decide) ⟨3, rfl⟩
      (by decide) (by decide); norm_num at h; exact h
  · have h := thm6_qTrinom_mod_cyclotomic (a := 3) (b := 2) (n := 7) (by decide) (by decide)
      (by decide) ⟨3, rfl⟩; norm_num at h; exact h

end Papers.arxiv_2202_09781
