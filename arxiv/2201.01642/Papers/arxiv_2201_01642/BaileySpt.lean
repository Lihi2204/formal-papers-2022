module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dazhao Tang, "A conjecture of Baruah and
   Begum on the smallest parts function of restricted overpartitions", arXiv:2201.01642,
   https://arxiv.org/abs/2201.01642, DOI: https://doi.org/10.1007/s11139-022-00600-5. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LSeries.LambertSeries.Basic
public import PaperLib.NumberTheory.QSeries.JacobiTripleProduct

import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Bailey-Pair Reduction and Parity Dissection for the ADSY Smallest-Parts Series

Algebraic $q$-series machinery underlying L. Wang's generating-function evaluation of the
Andrews–Dixit–Schultz–Yee restricted-overpartition smallest-parts function
$\overline{\mathrm{spt}}_\omega(n)$ over arbitrary commutative rings:

1. **Denominator-free Slater/Bailey pair identity**: specialized from the symmetric finite Jacobi
   product over $\mathbb{Z}[i][Y]$ at $a = i Y$, $b = -i Y$ ($a b = Y^2$) and pulled back along
   the injective $2$-expanded polynomial map $\mathbb{Z}[X] \hookrightarrow \mathbb{Z}[i][Y]$,
   yielding for every commutative ring $R$, $q \in R$, and $n \in \mathbb{N}$:
   $$\prod_{i = 0}^{n - 1} (1 + q^{2 i + 1}) = \binom{2 n}{n}_q +
     \sum_{k = 1}^{\lfloor n / 2 \rfloor} 2 (-1)^k q^{2 k^2} \binom{2 n}{n - 2 k}_q,$$
   together with finite $q$-Pochhammer parity factorizations reducing the finite factor of the
   Andrews–Dixit–Schultz–Yee summand.
2. **Finite Andrews `spt` telescoping identity**: for finite $q$-factorials
   `qFact R m` $= \prod_{i = 0}^{m - 1} (1 - X^{i + 1}) \in R\llbracket X \rrbracket$, the
   diagonal $r = 0$ simplification to `invOneSubXPow R n ^ 2` and the exact finite telescoping
   evaluation of $\sum_{n = r}^N X^n (X; X)_{n - 1}^2 / ((X; X)_{n - r} (X; X)_{n + r})$ to
   `baileyTelescope R r N` for all $r \ge 1$.
3. **Infinite limit and odd $2$-dissection**: combining the finite Bailey identity with the
   finite telescoping sum, passing to $N \to \infty$ modulo $X^{d + 1}$ to decompose
   `baileySptSeries R` into the divisor-sum Lambert series
   `PowerSeries.lambertSeries (fun m ↦ (m : R))` plus the purely even series
   `evenCorrectionSeries R`, and extracting the odd $2$-dissection
   `PowerSeries.dissect 2 1 (baileySptSeries R) = mk fun n ↦ ∑ d ∈ (2 * n + 1).divisors, (d : R)`.

## Main declarations

* `prod_one_add_odd_pow_eq_qBinom_add_sum`, `qPochhammer_neg_sq_eq_prod_odd`,
  `qPochhammer_mul_neg_eq_sq`, `qPochhammer_odd_mul_even_neg_eq_two_mul`.
* `qFact`, `isUnit_qFact`, `qFact_pred_sq_mul_ringInverse_qFact_sq`, `baileyTelescope`,
  `baileyTelescope_self`, `baileyTelescope_sub_pred`, `sum_Icc_qFact_pred_sq_mul_ringInverse`.
* `qBinom_X_mul_ringInverse_qFact`, `baileySptTerm`, `adsyFiniteFactor_eq_baileySptTerm`,
  `sum_Icc_baileySptTerm`, `baileySptSeries`, `hasSum_baileySptSeries`, `tsum_baileySptSeries`.
* `hasSum_X_pow_mul_invOneSubXPow_sq`, `tsum_X_pow_mul_invOneSubXPow_sq`, `evenCorrectionTerm`,
  `evenCorrectionSeries`, `hasSum_evenCorrectionSeries`, `tsum_evenCorrectionSeries`,
  `coeff_four_evenCorrectionSeries`, `baileySptSeries_eq_lambertSeries_add_evenCorrectionSeries`,
  `dissect_two_one_evenCorrectionSeries`, `dissect_two_one_baileySptSeries`.

## Source correspondence

Corresponds to the introductory generating-function reduction in Section 1 of Dazhao Tang,
*A conjecture of Baruah and Begum on the smallest parts function of restricted overpartitions*,
`arXiv:2201.01642v1` (`main.tex`, lines 118–130), providing the
algebraic Bailey-pair and $2$-dissection engine for L. Wang's odd-index generating-function
evaluation of the Andrews–Dixit–Schultz–Yee series.

## Formalization Notes

In `main.tex` (line 129), the unnumbered display citing Wang writes
$\sum_{n=0}^\infty \overline{\mathrm{spt}}_\omega(n) q^n = E(q^2)^9 / E(q)^6$ in place of Wang's
odd-index generating function $\sum_{n=0}^\infty \overline{\mathrm{spt}}_\omega(2n+1) q^n =
E(q^2)^9 / E(q)^6$ (as used immediately in line 134 for $10 n + 5 = 2 (5 n + 2) + 1$). In full
series form, `baileySptSeries R` carries a nontrivial even-exponent component
`evenCorrectionSeries R` (`coeff 4 (evenCorrectionSeries ℤ) = -2`), which vanishes identically
under `PowerSeries.dissect 2 1`.
-/

@[expose] public section

namespace Papers.arxiv_2201_01642

open QAnalogue

section BaileyPairIdentity

private lemma sum_Icc_neg_to_pos {M : Type*} [AddCommMonoid M] (f : ℤ → M) (n : ℕ) :
    ∑ j ∈ Finset.Icc (-(n : ℤ)) n, f j =
      f 0 + ∑ m ∈ Finset.Icc 1 n, (f m + f (-m)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hset : Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert ((n + 1 : ℕ) : ℤ) (insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : ((n + 1 : ℕ) : ℤ) ∉ insert (-((n + 1 : ℕ) : ℤ)) (Finset.Icc (-(n : ℤ)) n) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hmem2 : (-((n + 1 : ℕ) : ℤ)) ∉ Finset.Icc (-(n : ℤ)) n := by
      simp only [Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
      Finset.sum_Icc_succ_top (Nat.succ_pos n)]
    abel

private lemma add_two_mul_tri_pred (m : ℕ) : m + 2 * (m * (m - 1) / 2) = m ^ 2 := by
  rcases m with _ | k
  · rfl
  · obtain ⟨t, ht⟩ := Nat.even_mul_succ_self k
    rw [Nat.add_sub_cancel, show (k + 1) * k = 2 * t by linarith,
      Nat.mul_div_cancel_left t two_pos]
    linarith [sq (k + 1)]

private lemma zsqrtd_neg_one_unit_mul : (⟨0, 1⟩ : Zsqrtd (-1)) * ⟨0, -1⟩ = 1 := by ext <;> decide
private lemma zsqrtd_neg_one_unit_sq_pos : (⟨0, 1⟩ : Zsqrtd (-1)) ^ 2 = -1 := by ext <;> decide
private lemma zsqrtd_neg_one_unit_sq_neg : (⟨0, -1⟩ : Zsqrtd (-1)) ^ 2 = -1 := by ext <;> decide

private lemma zsqrtd_neg_one_pow_add_odd (k : ℕ) :
    (⟨0, 1⟩ : Zsqrtd (-1)) ^ (2 * k + 1) + (⟨0, -1⟩ : Zsqrtd (-1)) ^ (2 * k + 1) = 0 := by
  rw [pow_succ, pow_succ, pow_mul, pow_mul, zsqrtd_neg_one_unit_sq_pos,
    zsqrtd_neg_one_unit_sq_neg, ← mul_add]
  have hsum : (⟨0, 1⟩ : Zsqrtd (-1)) + ⟨0, -1⟩ = 0 := by ext <;> decide
  rw [hsum, mul_zero]

private lemma zsqrtd_neg_one_pow_add_even (k : ℕ) :
    (⟨0, 1⟩ : Zsqrtd (-1)) ^ (2 * k) + (⟨0, -1⟩ : Zsqrtd (-1)) ^ (2 * k) =
      (((2 : ℤ) * (-1 : ℤ) ^ k : ℤ) : Zsqrtd (-1)) := by
  rw [pow_mul, pow_mul, zsqrtd_neg_one_unit_sq_pos, zsqrtd_neg_one_unit_sq_neg, Int.cast_mul,
    Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one, two_mul]

private lemma prod_one_add_odd_pow_poly_int (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * i + 1)) =
      qBinom (Polynomial.X : Polynomial ℤ) (2 * n) n +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (2 : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k *
            (Polynomial.X : Polynomial ℤ) ^ (2 * k ^ 2) *
            qBinom (Polynomial.X : Polynomial ℤ) (2 * n) (n - 2 * k) := by
  let ι : Zsqrtd (-1) := ⟨0, 1⟩
  let negι : Zsqrtd (-1) := ⟨0, -1⟩
  let φ : Polynomial ℤ →+* Polynomial (Zsqrtd (-1)) :=
    (Polynomial.mapRingHom (Int.castRingHom (Zsqrtd (-1)))).comp
      (Polynomial.expand ℤ 2).toRingHom
  have hcast_inj : Function.Injective (Int.castRingHom (Zsqrtd (-1))) := fun x y h ↦ by
    simpa using congrArg Zsqrtd.re h
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective _ hcast_inj).comp (Polynomial.expand_injective two_pos)
  have hφX : φ Polynomial.X = (Polynomial.X : Polynomial (Zsqrtd (-1))) ^ 2 := by simp [φ]
  set Y : Polynomial (Zsqrtd (-1)) := Polynomial.X
  set a : Polynomial (Zsqrtd (-1)) := Polynomial.C ι * Y
  set b : Polynomial (Zsqrtd (-1)) := Polynomial.C negι * Y
  have hab : a * b = Y ^ 2 := by
    calc a * b = Polynomial.C (ι * negι) * Y ^ 2 := by rw [map_mul]; ring
      _ = Y ^ 2 := by rw [zsqrtd_neg_one_unit_mul, map_one, one_mul]
  have hab_add : ι + negι = 0 := by ext <;> decide
  have hlhs :
      φ (∏ i ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * i + 1))) =
        ∏ i ∈ Finset.range n, (1 + a * (a * b) ^ i) * (1 + b * (a * b) ^ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [map_add, map_one, map_pow, hφX, hab]
    have hlin : (a + b) * (Y ^ 2) ^ i = 0 := by
      have hab0 : a + b = 0 := by
        dsimp only [a, b]; rw [← add_mul, ← map_add, hab_add, map_zero, zero_mul]
      rw [hab0, zero_mul]
    calc
      1 + (Y ^ 2) ^ (2 * i + 1) = 1 + Y ^ 2 * ((Y ^ 2) ^ i) ^ 2 := by
        rw [pow_succ', ← pow_mul (Y ^ 2) i 2, mul_comm i 2]
      _ = 1 + (a + b) * (Y ^ 2) ^ i + (a * b) * ((Y ^ 2) ^ i) ^ 2 := by rw [hab, hlin, add_zero]
      _ = (1 + a * (Y ^ 2) ^ i) * (1 + b * (Y ^ 2) ^ i) := by ring
  have hjac : ∀ m : ℕ,
      jacobiTerm a b (m : ℤ) + jacobiTerm a b (-(m : ℤ)) =
        Polynomial.C (ι ^ m + negι ^ m) * Y ^ (m ^ 2) := fun m ↦ by
    have hm1 : jacobiTerm a b (m : ℤ) = Polynomial.C (ι ^ m) * Y ^ (m ^ 2) := by
      simp only [jacobiTerm_eq_mul_pow, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast, hab, a]
      rw [mul_pow, ← map_pow, mul_assoc, ← pow_mul, ← pow_add, add_two_mul_tri_pred]
    have hm2 : jacobiTerm a b (-(m : ℤ)) = Polynomial.C (negι ^ m) * Y ^ (m ^ 2) := by
      rw [jacobiTerm_neg]
      simp only [jacobiTerm_eq_mul_pow, Nat.cast_nonneg, ↓reduceIte, Int.toNat_natCast,
        mul_comm b a, hab, b]
      rw [mul_pow, ← map_pow, mul_assoc, ← pow_mul, ← pow_add, add_two_mul_tri_pred]
    rw [hm1, hm2, ← add_mul, map_add]
  have hrhs_jacobi :
      ∑ j ∈ Finset.Icc (-(n : ℤ)) n,
          qBinom (a * b) (2 * n) (n + j).toNat * jacobiTerm a b j =
        φ (qBinom (Polynomial.X : Polynomial ℤ) (2 * n) n +
          ∑ k ∈ Finset.Icc 1 (n / 2),
            (2 : Polynomial ℤ) * (-1 : Polynomial ℤ) ^ k *
              (Polynomial.X : Polynomial ℤ) ^ (2 * k ^ 2) *
              qBinom (Polynomial.X : Polynomial ℤ) (2 * n) (n - 2 * k)) := by
    rw [hab, sum_Icc_neg_to_pos, add_zero, Int.toNat_natCast, jacobiTerm_zero, mul_one,
      map_add, map_qBinom, hφX, map_sum]
    congr 1
    have hpair :
        ∑ m ∈ Finset.Icc 1 n,
            (qBinom (Y ^ 2) (2 * n) ((n : ℤ) + (m : ℤ)).toNat * jacobiTerm a b (m : ℤ) +
              qBinom (Y ^ 2) (2 * n) ((n : ℤ) + -(m : ℤ)).toNat * jacobiTerm a b (-(m : ℤ))) =
          ∑ m ∈ Finset.Icc 1 n,
            Polynomial.C (ι ^ m + negι ^ m) * Y ^ (m ^ 2) * qBinom (Y ^ 2) (2 * n) (n - m) := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmn : m ≤ n := (Finset.mem_Icc.mp hm).2
      rw [show ((n : ℤ) + (m : ℤ)).toNat = 2 * n - (n - m) by omega,
        qBinom_sub_self (Y ^ 2) (by omega : n - m ≤ 2 * n),
        show ((n : ℤ) + -(m : ℤ)).toNat = n - m by omega, ← mul_add, hjac m, mul_comm]
    rw [hpair, ← Finset.sum_filter_of_ne (p := Even) fun m _ hne ↦ by
      by_contra hnot_even
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hnot_even
      exact hne (by rw [zsqrtd_neg_one_pow_add_odd k, map_zero, zero_mul, zero_mul])]
    symm
    refine Finset.sum_nbij' (fun k ↦ 2 * k) (fun m ↦ m / 2)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, even_two_mul k⟩)
      (fun m hm ↦ by
        rcases Finset.mem_filter.mp hm with ⟨hm_icc, ⟨k, rfl⟩⟩
        rw [Finset.mem_Icc] at hm_icc ⊢; omega)
      (fun _ _ ↦ by omega)
      (fun m hm ↦ by rcases (Finset.mem_filter.mp hm).2 with ⟨k, rfl⟩; omega)
      fun k _ ↦ ?_
    rw [map_mul, map_mul, map_mul, map_ofNat, map_pow, map_neg, map_one, map_pow,
      map_qBinom, hφX, zsqrtd_neg_one_pow_add_even k]
    have hC :
        Polynomial.C ((((2 : ℤ) * (-1 : ℤ) ^ k : ℤ) : Zsqrtd (-1))) =
          (2 : Polynomial (Zsqrtd (-1))) * (-1 : Polynomial (Zsqrtd (-1))) ^ k := by
      rw [Int.cast_mul, Int.cast_ofNat, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul,
        map_ofNat, map_pow, map_neg, map_one]
    have hpow : (Y ^ 2) ^ (2 * k ^ 2) = Y ^ ((2 * k) ^ 2) := by
      rw [← pow_mul]; congr 1; ring
    rw [hC, hpow]
  exact hφ_inj (hlhs.trans ((prod_one_add_mul_one_add_eq_sum_Icc a b n).trans hrhs_jacobi))

/-- Denominator-free Slater/Bailey pair identity over any commutative ring `R`:
$$\prod_{i = 0}^{n - 1} (1 + q^{2 i + 1}) = \binom{2 n}{n}_q +
  \sum_{k = 1}^{\lfloor n / 2 \rfloor} 2 (-1)^k q^{2 k^2} \binom{2 n}{n - 2 k}_q.$$ -/
theorem prod_one_add_odd_pow_eq_qBinom_add_sum {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    ∏ i ∈ Finset.range n, (1 + q ^ (2 * i + 1)) =
      qBinom q (2 * n) n +
        ∑ k ∈ Finset.Icc 1 (n / 2),
          (2 : R) * (-1 : R) ^ k * q ^ (2 * k ^ 2) * qBinom q (2 * n) (n - 2 * k) := by
  let ev : Polynomial ℤ →+* R := Polynomial.eval₂RingHom (Int.castRingHom R) q
  have h := congrArg ev (prod_one_add_odd_pow_poly_int n)
  have hevX : ev Polynomial.X = q := Polynomial.eval₂_X _ q
  simp only [map_prod, map_add, map_one, map_pow, map_sum, map_mul, map_ofNat, map_neg,
    map_qBinom, hevX] at h
  exact h

/-- Finite odd $q$-Pochhammer product $(-q; q^2)_n = \prod_{i = 0}^{n - 1} (1 + q^{2 i + 1})$ over
any commutative ring `R`. -/
theorem qPochhammer_neg_sq_eq_prod_odd {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer (-q) (q ^ 2) n = ∏ i ∈ Finset.range n, (1 + q ^ (2 * i + 1)) := by
  rw [qPochhammer_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, neg_mul, sub_neg_eq_add, ← pow_succ']

/-- Difference-of-squares factorization $(q; q)_n (-q; q)_n = (q^2; q^2)_n$ over any commutative
ring `R`. -/
theorem qPochhammer_mul_neg_eq_sq {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer q q n * qPochhammer (-q) q n = qPochhammer (q ^ 2) (q ^ 2) n := by
  rw [qPochhammer_def, qPochhammer_def, qPochhammer_def, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add, ← pow_succ', ← pow_mul, ← pow_add,
    show 2 + 2 * i = (i + 1) + (i + 1) by omega, pow_add]
  ring

/-- Parity splitting $(-q; q^2)_n (-q^2; q^2)_n = (-q; q)_{2 n}$ over any commutative ring `R`. -/
theorem qPochhammer_odd_mul_even_neg_eq_two_mul {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qPochhammer (-q) (q ^ 2) n * qPochhammer (-(q ^ 2)) (q ^ 2) n = qPochhammer (-q) q (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [qPochhammer_succ_right, qPochhammer_succ_right,
      show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qPochhammer_succ_right, qPochhammer_succ_right,
      ← ih, ← pow_mul, pow_succ' q (2 * n)]
    ring

end BaileyPairIdentity

open PowerSeries PaperLib.PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Finite $q$-Factorials and Andrews's `spt` Telescoping Identity -/

section FiniteTelescoping

/-- The finite $q$-factorial $(X; X)_m = \prod_{i = 0}^{m - 1} (1 - X^{i + 1})$ in
$R\llbracket X \rrbracket$. -/
noncomputable def qFact (R : Type*) [CommRing R] (m : ℕ) : R⟦X⟧ :=
  ∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1))

lemma qFact_def (R : Type*) [CommRing R] (m : ℕ) :
    qFact R m = ∏ i ∈ Finset.range m, (1 - (X : R⟦X⟧) ^ (i + 1)) :=
  rfl

@[simp, grind =] lemma qFact_zero (R : Type*) [CommRing R] : qFact R 0 = 1 := by simp [qFact_def]

lemma qFact_succ (R : Type*) [CommRing R] (m : ℕ) :
    qFact R (m + 1) = qFact R m * (1 - (X : R⟦X⟧) ^ (m + 1)) :=
  Finset.prod_range_succ (fun i ↦ 1 - (X : R⟦X⟧) ^ (i + 1)) m

/-- Identification of `qFact R m` with `QAnalogue.qPochhammer X X m`. -/
lemma qFact_eq_qPochhammer (R : Type*) [CommRing R] (m : ℕ) :
    qFact R m = qPochhammer (X : R⟦X⟧) X m :=
  (qPochhammer_self_eq_prod_range (X : R⟦X⟧) m).symm

@[simp, grind =] lemma constantCoeff_qFact (R : Type*) [CommRing R] (m : ℕ) :
    constantCoeff (qFact R m) = 1 := by
  rw [qFact_def, map_prod]; exact Finset.prod_eq_one fun i _ ↦ by simp

/-- Every finite $q$-factorial `qFact R m` is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_qFact (R : Type*) [CommRing R] (m : ℕ) : IsUnit (qFact R m) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_qFact]; exact isUnit_one

lemma mul_ringInverse_qFact (R : Type*) [CommRing R] (m : ℕ) :
    qFact R m * Ring.inverse (qFact R m) = 1 := Ring.mul_inverse_cancel _ (isUnit_qFact R m)

lemma ringInverse_qFact_mul (R : Type*) [CommRing R] (m : ℕ) :
    Ring.inverse (qFact R m) * qFact R m = 1 := Ring.inverse_mul_cancel _ (isUnit_qFact R m)

private lemma qFact_pred_mul_ringInverse_qFact {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    qFact R (n - 1) * Ring.inverse (qFact R n) = invOneSubXPow R n := by
  have hn0 : n ≠ 0 := by omega
  refine (isUnit_qFact R n).mul_right_cancel ?_
  calc
    qFact R (n - 1) * Ring.inverse (qFact R n) * qFact R n
      = qFact R (n - 1) * (Ring.inverse (qFact R n) * qFact R n) := by ring
    _ = qFact R (n - 1) * ((1 - (X : R⟦X⟧) ^ n) * invOneSubXPow R n) := by
      rw [ringInverse_qFact_mul, one_sub_X_pow_mul_invOneSubXPow hn0]
    _ = invOneSubXPow R n * qFact R n := by
      conv_rhs => rw [show n = n - 1 + 1 by omega, qFact_succ, show n - 1 + 1 = n by omega]
      ring

/-- Diagonal ($r = 0$) ratio identity: for $n \ge 1$,
$$(X; X)_{n - 1}^2 \cdot ((X; X)_n)^{-2} = (1 - X^n)^{-2}.$$ -/
theorem qFact_pred_sq_mul_ringInverse_qFact_sq {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    qFact R (n - 1) ^ 2 * Ring.inverse (qFact R n) ^ 2 = invOneSubXPow R n ^ 2 := by
  rw [← mul_pow, qFact_pred_mul_ringInverse_qFact hn]

/-- The finite Andrews `spt` telescoping expression
`X ^ r * (1 - X ^ r)⁻² * (X; X)_N² / ((X; X)_{N - r} * (X; X)_{N + r})` for $r \le N$, and $0$
for $N < r$. -/
noncomputable def baileyTelescope (R : Type*) [CommRing R] (r N : ℕ) : R⟦X⟧ :=
  if r ≤ N then
    X ^ r * invOneSubXPow R r ^ 2 * qFact R N ^ 2 *
      Ring.inverse (qFact R (N - r) * qFact R (N + r))
  else 0

lemma baileyTelescope_def (R : Type*) [CommRing R] (r N : ℕ) :
    baileyTelescope R r N =
      if r ≤ N then
        X ^ r * invOneSubXPow R r ^ 2 * qFact R N ^ 2 *
          Ring.inverse (qFact R (N - r) * qFact R (N + r))
      else 0 := rfl

lemma baileyTelescope_of_lt {R : Type*} [CommRing R] {r N : ℕ} (h : N < r) :
    baileyTelescope R r N = 0 := by simp only [baileyTelescope_def, not_le.mpr h, ↓reduceIte]

lemma baileyTelescope_of_le {R : Type*} [CommRing R] {r N : ℕ} (h : r ≤ N) :
    baileyTelescope R r N =
      X ^ r * invOneSubXPow R r ^ 2 * qFact R N ^ 2 *
        Ring.inverse (qFact R (N - r) * qFact R (N + r)) := by
  simp only [baileyTelescope_def, h, ↓reduceIte]

/-- Base value of `baileyTelescope` at $N = r \ge 1$. -/
theorem baileyTelescope_self {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r) :
    baileyTelescope R r r = X ^ r * qFact R (r - 1) ^ 2 * Ring.inverse (qFact R (2 * r)) := by
  have hr0 : r ≠ 0 := by omega
  rw [baileyTelescope_of_le le_rfl, Nat.sub_self, qFact_zero, one_mul, ← two_mul]
  have hcancel : invOneSubXPow R r ^ 2 * qFact R r ^ 2 = qFact R (r - 1) ^ 2 := by
    conv_lhs => rw [show r = r - 1 + 1 by omega, qFact_succ, show r - 1 + 1 = r by omega]
    calc
      invOneSubXPow R r ^ 2 * (qFact R (r - 1) * (1 - (X : R⟦X⟧) ^ r)) ^ 2
        = qFact R (r - 1) ^ 2 * (invOneSubXPow R r * (1 - (X : R⟦X⟧) ^ r)) ^ 2 := by ring
      _ = qFact R (r - 1) ^ 2 := by rw [mul_one_sub_X_pow_invOneSubXPow hr0, one_pow, mul_one]
  congr 1
  rw [mul_assoc (X ^ r), hcancel]

/-- Backward-difference identity for `baileyTelescope` when $1 \le r < N$. -/
theorem baileyTelescope_sub_pred {R : Type*} [CommRing R] {r N : ℕ} (hr : 1 ≤ r) (hN : r < N) :
    baileyTelescope R r N - baileyTelescope R r (N - 1) =
      X ^ N * qFact R (N - 1) ^ 2 * Ring.inverse (qFact R (N - r) * qFact R (N + r)) := by
  have hr0 : r ≠ 0 := by omega
  set U : R⟦X⟧ := qFact R (N - r) * qFact R (N + r)
  set U0 : R⟦X⟧ := qFact R (N - 1 - r) * qFact R (N - 1 + r)
  have hU : IsUnit U := (isUnit_qFact R _).mul (isUnit_qFact R _)
  have hU0 : IsUnit U0 := (isUnit_qFact R _).mul (isUnit_qFact R _)
  refine hU.mul_right_cancel ?_
  have hU_step : U = U0 * ((1 - (X : R⟦X⟧) ^ (N - r)) * (1 - (X : R⟦X⟧) ^ (N + r))) := by
    dsimp only [U, U0]
    rw [show N - r = (N - 1 - r) + 1 by omega, show N + r = (N - 1 + r) + 1 by omega,
      qFact_succ, qFact_succ]
    ring
  have hqN : qFact R N = qFact R (N - 1) * (1 - (X : R⟦X⟧) ^ N) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, qFact_succ, show N - 1 + 1 = N by omega]
  have hdiff_pow :
      (1 - (X : R⟦X⟧) ^ N) ^ 2 - (1 - (X : R⟦X⟧) ^ (N - r)) * (1 - (X : R⟦X⟧) ^ (N + r)) =
        (X : R⟦X⟧) ^ (N - r) * (1 - (X : R⟦X⟧) ^ r) ^ 2 := by
    set m : ℕ := N - r
    rw [show N + r = m + (r + r) by omega, show N = m + r by omega,
      pow_add (X : R⟦X⟧) m r, pow_add (X : R⟦X⟧) m (r + r), pow_add (X : R⟦X⟧) r r]
    ring
  rw [baileyTelescope_of_le hN.le, baileyTelescope_of_le (by omega : r ≤ N - 1), sub_mul]
  have ht1 :
      X ^ r * invOneSubXPow R r ^ 2 * qFact R N ^ 2 * Ring.inverse U * U =
        X ^ r * invOneSubXPow R r ^ 2 * qFact R (N - 1) ^ 2 * (1 - (X : R⟦X⟧) ^ N) ^ 2 := by
    rw [mul_assoc _ (Ring.inverse U) U, Ring.inverse_mul_cancel U hU, mul_one, hqN]; ring
  have ht2 :
      X ^ r * invOneSubXPow R r ^ 2 * qFact R (N - 1) ^ 2 * Ring.inverse U0 * U =
        X ^ r * invOneSubXPow R r ^ 2 * qFact R (N - 1) ^ 2 *
          ((1 - (X : R⟦X⟧) ^ (N - r)) * (1 - (X : R⟦X⟧) ^ (N + r))) := by
    rw [hU_step, ← mul_assoc _ U0, mul_assoc _ (Ring.inverse U0) U0,
      Ring.inverse_mul_cancel U0 hU0, mul_one]
  rw [ht1, ht2, ← mul_sub, hdiff_pow, mul_assoc (X ^ N * qFact R (N - 1) ^ 2) (Ring.inverse U) U,
    Ring.inverse_mul_cancel U hU, mul_one]
  calc
    X ^ r * invOneSubXPow R r ^ 2 * qFact R (N - 1) ^ 2 *
        ((X : R⟦X⟧) ^ (N - r) * (1 - (X : R⟦X⟧) ^ r) ^ 2)
      = (X ^ r * X ^ (N - r)) * qFact R (N - 1) ^ 2 *
          (invOneSubXPow R r * (1 - (X : R⟦X⟧) ^ r)) ^ 2 := by ring
    _ = X ^ N * qFact R (N - 1) ^ 2 := by
      rw [← pow_add, show r + (N - r) = N by omega, mul_one_sub_X_pow_invOneSubXPow hr0, one_pow,
        mul_one]

/-- Finite Andrews `spt` telescoping sum: for every commutative ring `R`, $r \ge 1$, and
$N \in \mathbb{N}$,
$$\sum_{n = r}^N \frac{X^n (X; X)_{n - 1}^2}{(X; X)_{n - r} (X; X)_{n + r}} =
  \mathrm{baileyTelescope}(R, r, N).$$ -/
theorem sum_Icc_qFact_pred_sq_mul_ringInverse {R : Type*} [CommRing R] {r : ℕ} (hr : 1 ≤ r)
    (N : ℕ) :
    ∑ n ∈ Finset.Icc r N,
        X ^ n * qFact R (n - 1) ^ 2 * Ring.inverse (qFact R (n - r) * qFact R (n + r)) =
      baileyTelescope R r N := by
  induction N with
  | zero =>
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, baileyTelescope_of_lt (by omega)]
  | succ N ih =>
    rcases lt_trichotomy (N + 1) r with hlt | rfl | hgt
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, baileyTelescope_of_lt hlt]
    · rw [Finset.Icc_self, Finset.sum_singleton, baileyTelescope_self hr, Nat.sub_self, qFact_zero,
        one_mul, ← two_mul]
    · rw [Finset.sum_Icc_succ_top hgt.le, ih]
      have hstep := baileyTelescope_sub_pred (R := R) hr hgt
      rw [Nat.add_sub_cancel] at hstep ⊢
      rw [← hstep, add_sub_cancel]

end FiniteTelescoping

/-! ### Partial-Sum Decomposition, Infinite Limit, and Parity Dissection -/

section BaileySptReduction

private lemma sum_range_succ_eq_sum_Icc {M : Type*} [AddCommMonoid M] (f : ℕ → M) (d : ℕ) :
    ∑ m ∈ Finset.range d, f (m + 1) = ∑ n ∈ Finset.Icc 1 d, f n := by
  induction d with
  | zero => simp
  | succ d ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.succ_pos d)]

/-- Gaussian $q$-binomial quotient identity in $R\llbracket X \rrbracket$: for $j \le m$,
$\binom{m}{j}_X \cdot (X; X)_m^{-1} = ((X; X)_j (X; X)_{m - j})^{-1}$. -/
theorem qBinom_X_mul_ringInverse_qFact {R : Type*} [CommRing R] {j m : ℕ} (hj : j ≤ m) :
    qBinom (X : R⟦X⟧) m j * Ring.inverse (qFact R m) =
      Ring.inverse (qFact R j * qFact R (m - j)) := by
  set D : R⟦X⟧ := qFact R j * qFact R (m - j)
  have hD : IsUnit D := (isUnit_qFact R j).mul (isUnit_qFact R (m - j))
  refine hD.mul_right_cancel ?_
  have hbinom : qBinom (X : R⟦X⟧) m j * D = qFact R m := by
    dsimp only [D]
    rw [← mul_assoc, qFact_eq_qPochhammer, qFact_eq_qPochhammer, qFact_eq_qPochhammer]
    exact qBinom_mul_qPochhammer_mul_qPochhammer (X : R⟦X⟧) hj
  calc
    qBinom (X : R⟦X⟧) m j * Ring.inverse (qFact R m) * D
      = (qBinom (X : R⟦X⟧) m j * D) * Ring.inverse (qFact R m) := by ring
    _ = 1 := by rw [hbinom, mul_ringInverse_qFact]
    _ = Ring.inverse D * D := (Ring.inverse_mul_cancel D hD).symm

/-- The $n$-th Bailey-reduced ADSY summand
$$X^n (X; X)_{n - 1}^2 \left(\prod_{i = 0}^{n - 1} (1 + X^{2 i + 1})\right) (X; X)_{2 n}^{-1}$$
in $R\llbracket X \rrbracket$. -/
noncomputable def baileySptTerm (R : Type*) [CommRing R] (n : ℕ) : R⟦X⟧ :=
  X ^ n * qFact R (n - 1) ^ 2 * (∏ i ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (2 * i + 1))) *
    Ring.inverse (qFact R (2 * n))

lemma baileySptTerm_def (R : Type*) [CommRing R] (n : ℕ) :
    baileySptTerm R n =
      X ^ n * qFact R (n - 1) ^ 2 * (∏ i ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (2 * i + 1))) *
        Ring.inverse (qFact R (2 * n)) :=
  rfl

@[simp, grind =]
lemma coeff_baileySptTerm_of_lt {R : Type*} [CommRing R] {d n : ℕ} (h : d < n) :
    coeff d (baileySptTerm R n) = 0 := by
  have hdvd : (X : R⟦X⟧) ^ (d + 1) ∣ baileySptTerm R n := by
    rw [baileySptTerm_def, mul_assoc (X ^ n), mul_assoc (X ^ n)]
    exact dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) h) _
  exact X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)

/-- Finite $q$-Pochhammer reduction of the $n$-th Andrews–Dixit–Schultz–Yee summand ($n \ge 1$):
after factoring out $(-X^2; X^2)_\infty / (X^2; X^2)_\infty$, the remaining finite factor
$$X^n (1 - X^n)^{-2} (-X^{n + 1}; X)_n (X^2; X^2)_n (X^{n + 1}; X)_n^{-1} (-X^2; X^2)_n^{-1}$$
equals `baileySptTerm R n`. -/
theorem adsyFiniteFactor_eq_baileySptTerm {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) :
    X ^ n * invOneSubXPow R n ^ 2 * qPochhammer (-(X : R⟦X⟧) ^ (n + 1)) X n *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
        Ring.inverse (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) *
        Ring.inverse (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) =
      baileySptTerm R n := by
  have hu1 : IsUnit (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) := by
    rw [isUnit_iff_constantCoeff, qPochhammer_def, map_prod]
    rw [Finset.prod_eq_one fun i _ ↦ by simp]; exact isUnit_one
  have hu2 : IsUnit (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) := by
    rw [isUnit_iff_constantCoeff, qPochhammer_def, map_prod]
    rw [Finset.prod_eq_one fun i _ ↦ by simp]; exact isUnit_one
  refine ((hu1.mul hu2).mul (isUnit_qFact R (2 * n))).mul_right_cancel ?_
  have hadd_pos : qFact R n * qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n = qFact R (2 * n) := by
    rw [qFact_eq_qPochhammer, qFact_eq_qPochhammer, show 2 * n = n + n by omega,
      qPochhammer_add, pow_succ']
  have hadd_neg :
      qPochhammer (-X : R⟦X⟧) X n * qPochhammer (-(X : R⟦X⟧) ^ (n + 1)) X n =
        qPochhammer (-X : R⟦X⟧) X (2 * n) := by
    rw [show 2 * n = n + n by omega, qPochhammer_add, neg_mul, pow_succ']
  have hq_inv_sq : invOneSubXPow R n ^ 2 * qFact R n ^ 2 = qFact R (n - 1) ^ 2 := by
    rw [← qFact_pred_sq_mul_ringInverse_qFact_sq hn, mul_assoc, ← mul_pow, ringInverse_qFact_mul,
      one_pow, mul_one]
  calc
    X ^ n * invOneSubXPow R n ^ 2 * qPochhammer (-(X : R⟦X⟧) ^ (n + 1)) X n *
        qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n *
        Ring.inverse (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) *
        Ring.inverse (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) *
        (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n *
          qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n * qFact R (2 * n))
      = X ^ n * invOneSubXPow R n ^ 2 * qPochhammer (-(X : R⟦X⟧) ^ (n + 1)) X n *
          qPochhammer ((X : R⟦X⟧) ^ 2) (X ^ 2) n * qFact R (2 * n) *
          (Ring.inverse (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) *
            qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n) *
          (Ring.inverse (qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) *
            qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) := by ring
    _ = X ^ n * invOneSubXPow R n ^ 2 * qPochhammer (-(X : R⟦X⟧) ^ (n + 1)) X n *
          (qPochhammer (X : R⟦X⟧) X n * qPochhammer (-X : R⟦X⟧) X n) * qFact R (2 * n) := by
      rw [Ring.inverse_mul_cancel _ hu1, Ring.inverse_mul_cancel _ hu2, mul_one, mul_one,
        qPochhammer_mul_neg_eq_sq]
    _ = X ^ n * (invOneSubXPow R n ^ 2 * qFact R n ^ 2) *
          (qPochhammer (-X : R⟦X⟧) X n * qPochhammer (-(X : R⟦X⟧) ^ (n + 1)) X n) *
          qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n := by
      rw [← qFact_eq_qPochhammer, ← hadd_pos]; ring
    _ = X ^ n * qFact R (n - 1) ^ 2 *
          (qPochhammer (-X : R⟦X⟧) (X ^ 2) n * qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n) *
          qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n *
          (Ring.inverse (qFact R (2 * n)) * qFact R (2 * n)) := by
      rw [hq_inv_sq, hadd_neg, ← qPochhammer_odd_mul_even_neg_eq_two_mul, ringInverse_qFact_mul,
        mul_one]
    _ = baileySptTerm R n *
          (qPochhammer ((X : R⟦X⟧) ^ (n + 1)) X n *
            qPochhammer (-(X : R⟦X⟧) ^ 2) (X ^ 2) n * qFact R (2 * n)) := by
      rw [qPochhammer_neg_sq_eq_prod_odd, baileySptTerm_def]; ring

/-- Exact finite partial-sum decomposition combining `prod_one_add_odd_pow_eq_qBinom_add_sum`
with `sum_Icc_qFact_pred_sq_mul_ringInverse` in $R\llbracket X \rrbracket$. -/
theorem sum_Icc_baileySptTerm {R : Type*} [CommRing R] (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, baileySptTerm R n =
      (∑ n ∈ Finset.Icc 1 N, X ^ n * invOneSubXPow R n ^ 2) +
        ∑ k ∈ Finset.Icc 1 (N / 2),
          (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) * baileyTelescope R (2 * k) N := by
  have hterm : ∀ n ∈ Finset.Icc 1 N,
      baileySptTerm R n =
        X ^ n * invOneSubXPow R n ^ 2 +
          ∑ k ∈ Finset.Icc 1 (n / 2),
            (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) *
              (X ^ n * qFact R (n - 1) ^ 2 *
                Ring.inverse (qFact R (n - 2 * k) * qFact R (n + 2 * k))) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [baileySptTerm_def, prod_one_add_odd_pow_eq_qBinom_add_sum (X : R⟦X⟧) n, mul_add, add_mul,
      Finset.mul_sum, Finset.sum_mul]
    congr 1
    · have h0 := qBinom_X_mul_ringInverse_qFact (R := R) (by omega : n ≤ 2 * n)
      rw [show 2 * n - n = n by omega, Ring.inverse_mul (Or.inl (isUnit_qFact R n)), ← sq] at h0
      calc
        X ^ n * qFact R (n - 1) ^ 2 * qBinom (X : R⟦X⟧) (2 * n) n * Ring.inverse (qFact R (2 * n))
          = X ^ n * (qFact R (n - 1) ^ 2 *
              (qBinom (X : R⟦X⟧) (2 * n) n * Ring.inverse (qFact R (2 * n)))) := by ring
        _ = X ^ n * invOneSubXPow R n ^ 2 := by
          rw [h0, qFact_pred_sq_mul_ringInverse_qFact_sq hn1]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : 2 * k ≤ n := by have := (Finset.mem_Icc.mp hk).2; omega
      have hbin := qBinom_X_mul_ringInverse_qFact (R := R) (by omega : n - 2 * k ≤ 2 * n)
      rw [show 2 * n - (n - 2 * k) = n + 2 * k by omega] at hbin
      calc
        X ^ n * qFact R (n - 1) ^ 2 *
            ((2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) *
              qBinom (X : R⟦X⟧) (2 * n) (n - 2 * k)) *
            Ring.inverse (qFact R (2 * n))
          = (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) *
              (X ^ n * qFact R (n - 1) ^ 2 *
                (qBinom (X : R⟦X⟧) (2 * n) (n - 2 * k) * Ring.inverse (qFact R (2 * n)))) := by
            ring
        _ = _ := by rw [hbin]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_sigma']
  symm
  have htel :
      ∑ k ∈ Finset.Icc 1 (N / 2),
          (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) * baileyTelescope R (2 * k) N =
        ∑ k ∈ Finset.Icc 1 (N / 2),
          ∑ n ∈ Finset.Icc (2 * k) N,
            (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) *
              (X ^ n * qFact R (n - 1) ^ 2 *
                Ring.inverse (qFact R (n - 2 * k) * qFact R (n + 2 * k))) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ 2 * k := by have := (Finset.mem_Icc.mp hk).1; omega
    rw [← Finset.mul_sum, sum_Icc_qFact_pred_sq_mul_ringInverse hk1 N]
  rw [htel, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun q ↦ ⟨q.2, q.1⟩)
    (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
    (fun q hq ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hq ⊢; omega)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Expanded form of `sum_Icc_baileySptTerm` for every $N \in \mathbb{N}$. -/
theorem sum_Icc_X_pow_mul_qFact_sq_mul_prod_odd {R : Type*} [CommRing R] (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N,
        X ^ n * qFact R (n - 1) ^ 2 * (∏ i ∈ Finset.range n, (1 + (X : R⟦X⟧) ^ (2 * i + 1))) *
          Ring.inverse (qFact R (2 * n)) =
      (∑ n ∈ Finset.Icc 1 N, X ^ n * invOneSubXPow R n ^ 2) +
        ∑ k ∈ Finset.Icc 1 (N / 2),
          (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) * baileyTelescope R (2 * k) N :=
  sum_Icc_baileySptTerm N

/-- The formal Bailey–ADSY series
$$\sum_{m = 0}^\infty X^{m + 1} (X; X)_m^2
  \left(\prod_{i = 0}^m (1 + X^{2 i + 1})\right) (X; X)_{2 (m + 1)}^{-1}$$
in $R\llbracket X \rrbracket$, defined coefficientwise by finite partial sums. -/
noncomputable def baileySptSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ m ∈ Finset.range d, baileySptTerm R (m + 1))

lemma baileySptSeries_def (R : Type*) [CommRing R] :
    baileySptSeries R = mk fun d ↦ coeff d (∑ m ∈ Finset.range d, baileySptTerm R (m + 1)) := rfl

@[simp, grind =] lemma constantCoeff_baileySptSeries (R : Type*) [CommRing R] :
    constantCoeff (baileySptSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, baileySptSeries_def, coeff_mk]; simp

/-- Stabilization of the $d$-th coefficient of `baileySptSeries R` at any cutoff
$N \ge d$. -/
theorem coeff_baileySptSeries_eq_coeff_sum_Icc {R : Type*} [CommRing R] {d N : ℕ} (hN : d ≤ N) :
    coeff d (baileySptSeries R) = coeff d (∑ n ∈ Finset.Icc 1 N, baileySptTerm R n) := by
  rw [baileySptSeries_def, coeff_mk, map_sum, map_sum,
    sum_range_succ_eq_sum_Icc (fun n ↦ coeff d (baileySptTerm R n)) d]
  exact Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hnN hnot ↦
    coeff_baileySptTerm_of_lt (by rw [Finset.mem_Icc] at hnN hnot; omega)

/-- Convergence of the Bailey–ADSY series in `PowerSeries.WithPiTopology` over any commutative ring
`R` equipped with a topology. -/
theorem hasSum_baileySptSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum
      (fun m : ℕ ↦
        X ^ (m + 1) * qFact R m ^ 2 * (∏ i ∈ Finset.range (m + 1), (1 + (X : R⟦X⟧) ^ (2 * i + 1))) *
          Ring.inverse (qFact R (2 * (m + 1))))
      (baileySptSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff R]
  intro d
  rw [baileySptSeries_def, coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun m hm ↦
    coeff_baileySptTerm_of_lt (by rw [Finset.mem_range] at hm; omega)

/-- `tsum` evaluation of `baileySptSeries R` over any Hausdorff topological commutative
ring `R`. -/
theorem tsum_baileySptSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' m : ℕ,
        X ^ (m + 1) * qFact R m ^ 2 * (∏ i ∈ Finset.range (m + 1), (1 + (X : R⟦X⟧) ^ (2 * i + 1))) *
          Ring.inverse (qFact R (2 * (m + 1)))) =
      baileySptSeries R :=
  (hasSum_baileySptSeries R).tsum_eq

private lemma coeff_X_mul_mk_one_sq {R : Type*} [CommRing R] (q : ℕ) :
    coeff q ((X : R⟦X⟧) * (mk (1 : ℕ → R)) ^ 2) = (q : R) := by
  rcases q with _ | r
  · simp
  · rw [coeff_succ_X_mul, sq, coeff_mul]; simp [Finset.Nat.card_antidiagonal]

private lemma X_pow_mul_invOneSubXPow_sq_eq_expand {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0) :
    (X : R⟦X⟧) ^ m * invOneSubXPow R m ^ 2 =
      expand m hm ((X : R⟦X⟧) * (mk (1 : ℕ → R)) ^ 2) := by
  rw [map_mul, expand_X, map_pow, invOneSubXPow_eq_expand_mk_one hm]

private lemma coeff_X_pow_mul_invOneSubXPow_sq {R : Type*} [CommRing R] {m : ℕ} (hm : m ≠ 0)
    (d : ℕ) :
    coeff d ((X : R⟦X⟧) ^ m * invOneSubXPow R m ^ 2) =
      if m ∣ d then ((d / m : ℕ) : R) else 0 := by
  rw [X_pow_mul_invOneSubXPow_sq_eq_expand hm, coeff_expand]
  split_ifs with hdvd
  · exact coeff_X_mul_mk_one_sq (d / m)
  · rfl

private lemma coeff_sum_Icc_X_pow_mul_invOneSubXPow_sq {R : Type*} [CommRing R] {d N : ℕ}
    (hN : d ≤ N) :
    coeff d (∑ m ∈ Finset.Icc 1 N, (X : R⟦X⟧) ^ m * invOneSubXPow R m ^ 2) =
      coeff d (lambertSeries fun m ↦ (m : R)) := by
  rw [map_sum, coeff_lambertSeries]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp only [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
    rw [coeff_X_pow_mul_invOneSubXPow_sq hm0]; simp
  · have hcongr :
        ∑ m ∈ Finset.Icc 1 N, coeff d ((X : R⟦X⟧) ^ m * invOneSubXPow R m ^ 2) =
          ∑ m ∈ Finset.Icc 1 N, if m ∣ d then ((d / m : ℕ) : R) else 0 :=
      Finset.sum_congr rfl fun m hm ↦
        coeff_X_pow_mul_invOneSubXPow_sq (by have := (Finset.mem_Icc.mp hm).1; omega) d
    rw [hcongr, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 N).filter (· ∣ d) = d.divisors := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨fun ⟨_, hdvd⟩ ↦ ⟨hdvd, hd0⟩, fun ⟨hdvd, _⟩ ↦ ?_⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hd0),
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hdvd).trans hN⟩, hdvd⟩
    rw [hfilt]
    refine Finset.sum_nbij' (fun m ↦ d / m) (fun k ↦ d / k)
      (fun m hm ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hm).1, hd0⟩)
      (fun k hk ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hk).1, hd0⟩)
      (fun m hm ↦ Nat.div_div_self (Nat.mem_divisors.mp hm).1 hd0)
      (fun k hk ↦ Nat.div_div_self (Nat.mem_divisors.mp hk).1 hd0)
      fun _ _ ↦ rfl

/-- Divisor-sum Lambert series identity in `PowerSeries.WithPiTopology`:
$$\sum_{m = 0}^\infty \frac{X^{m + 1}}{(1 - X^{m + 1})^2} =
  \sum_{m = 1}^\infty \frac{m X^m}{1 - X^m}.$$ -/
theorem hasSum_X_pow_mul_invOneSubXPow_sq (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun m : ℕ ↦ (X : R⟦X⟧) ^ (m + 1) * invOneSubXPow R (m + 1) ^ 2)
      (lambertSeries fun m ↦ (m : R)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff R]; intro d
  rw [← coeff_sum_Icc_X_pow_mul_invOneSubXPow_sq le_rfl, map_sum,
    ← sum_range_succ_eq_sum_Icc (fun m ↦ coeff d ((X : R⟦X⟧) ^ m * invOneSubXPow R m ^ 2)) d]
  refine hasSum_sum_of_ne_finset_zero fun m hm ↦ ?_
  rw [coeff_X_pow_mul_invOneSubXPow_sq (Nat.succ_ne_zero m)]
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hndvd : ¬ (m + 1 ∣ d) :=
      Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hd0) (by rw [Finset.mem_range] at hm; omega)
    simp [hndvd]

/-- `tsum` form of `hasSum_X_pow_mul_invOneSubXPow_sq` over a Hausdorff topological
commutative ring `R`. -/
theorem tsum_X_pow_mul_invOneSubXPow_sq (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' m : ℕ, (X : R⟦X⟧) ^ (m + 1) * invOneSubXPow R (m + 1) ^ 2) =
      lambertSeries fun m ↦ (m : R) :=
  (hasSum_X_pow_mul_invOneSubXPow_sq R).tsum_eq

/-- The $k$-th limiting summand $2 (-1)^k X^{2 k^2 + 2 k} (1 - X^{2 k})^{-2}$ of the bilateral
Bailey correction series in $R\llbracket X \rrbracket$. -/
noncomputable def evenCorrectionTerm (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2 + 2 * k) * invOneSubXPow R (2 * k) ^ 2

lemma evenCorrectionTerm_def (R : Type*) [CommRing R] (k : ℕ) :
    evenCorrectionTerm R k =
      (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2 + 2 * k) * invOneSubXPow R (2 * k) ^ 2 :=
  rfl

private lemma coeff_evenCorrectionTerm_of_lt {R : Type*} [CommRing R] {d k : ℕ} (hk : d < k) :
    coeff d (evenCorrectionTerm R k) = 0 := by
  have hpow : d + 1 ≤ 2 * k ^ 2 + 2 * k := by nlinarith
  have hdvd : (X : R⟦X⟧) ^ (d + 1) ∣ evenCorrectionTerm R k := by
    rw [evenCorrectionTerm_def, mul_assoc _ (X ^ _)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hpow) _) _
  exact X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)

private lemma expand_two_invOneSubXPow {R : Type*} [CommRing R] (k : ℕ) :
    expand 2 (NeZero.ne 2) (invOneSubXPow R k) = invOneSubXPow R (2 * k) := by
  ext n
  rw [coeff_invOneSubXPow, coeff_expand]
  by_cases hdvd : 2 ∣ n
  · obtain ⟨q, rfl⟩ := hdvd
    simp [coeff_invOneSubXPow, Nat.mul_div_cancel_left q two_pos,
      Nat.mul_dvd_mul_iff_left two_pos]
  · have hndvd2k : ¬ (2 * k ∣ n) := fun ⟨q, hq⟩ ↦ hdvd ⟨k * q, by linarith⟩
    simp [hdvd, hndvd2k]

private lemma evenCorrectionTerm_eq_expand_two {R : Type*} [CommRing R] (k : ℕ) :
    evenCorrectionTerm R k =
      expand 2 (NeZero.ne 2)
        ((2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (k ^ 2 + k) * invOneSubXPow R k ^ 2) := by
  rw [evenCorrectionTerm_def, map_mul, map_mul, map_mul, map_ofNat, map_pow, map_neg, map_one,
    map_pow, expand_X, map_pow, expand_two_invOneSubXPow, ← pow_mul, mul_add]

/-- The even-exponent Bailey correction series
$$\sum_{j = 0}^\infty 2 (-1)^{j + 1} X^{2 (j + 1)^2 + 2 (j + 1)} (1 - X^{2 (j + 1)})^{-2}$$
in $R\llbracket X \rrbracket$. -/
noncomputable def evenCorrectionSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  mk fun d ↦ coeff d (∑ j ∈ Finset.range d, evenCorrectionTerm R (j + 1))

lemma evenCorrectionSeries_def (R : Type*) [CommRing R] :
    evenCorrectionSeries R =
      mk fun d ↦ coeff d (∑ j ∈ Finset.range d, evenCorrectionTerm R (j + 1)) := rfl

@[simp, grind =] lemma constantCoeff_evenCorrectionSeries (R : Type*) [CommRing R] :
    constantCoeff (evenCorrectionSeries R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, evenCorrectionSeries_def, coeff_mk]; simp

/-- Convergence of `evenCorrectionSeries R` in `PowerSeries.WithPiTopology` over any
commutative ring `R` equipped with a topology. -/
theorem hasSum_evenCorrectionSeries (R : Type*) [CommRing R] [TopologicalSpace R] :
    HasSum (fun j : ℕ ↦ evenCorrectionTerm R (j + 1)) (evenCorrectionSeries R) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff R]; intro d
  rw [evenCorrectionSeries_def, coeff_mk, map_sum]
  exact hasSum_sum_of_ne_finset_zero fun j hj ↦
    coeff_evenCorrectionTerm_of_lt (by rw [Finset.mem_range] at hj; omega)

/-- `tsum` evaluation of `evenCorrectionSeries R` over any Hausdorff topological
commutative ring `R`. -/
theorem tsum_evenCorrectionSeries (R : Type*) [CommRing R] [TopologicalSpace R] [T2Space R] :
    (∑' j : ℕ, evenCorrectionTerm R (j + 1)) = evenCorrectionSeries R :=
  (hasSum_evenCorrectionSeries R).tsum_eq

private lemma dvd_qPochhammer_sub_one_aux {R : Type*} [CommRing R] (a q : R) (t : ℕ) :
    a ∣ qPochhammer a q t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [qPochhammer_succ_right,
      show qPochhammer a q t * (1 - a * q ^ t) - 1 =
        (qPochhammer a q t - 1) - a * (qPochhammer a q t * q ^ t) by ring]
    exact dvd_sub ih (dvd_mul_right a _)

private lemma X_pow_dvd_qFact_sub {R : Type*} [CommRing R] {d M : ℕ} (hM : d ≤ M) :
    (X : R⟦X⟧) ^ (d + 1) ∣ qFact R M - qFact R d := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [qFact_eq_qPochhammer, qFact_eq_qPochhammer, qPochhammer_add, ← mul_sub_one, ← pow_succ']
  exact dvd_mul_of_dvd_right (dvd_qPochhammer_sub_one_aux ((X : R⟦X⟧) ^ (d + 1)) X t) _

private lemma X_pow_dvd_baileyTelescope_sub {R : Type*} [CommRing R] {d r N : ℕ}
    (hrN : r ≤ N) (hd : d ≤ N - r) :
    (X : R⟦X⟧) ^ (d + 1) ∣ baileyTelescope R r N - X ^ r * invOneSubXPow R r ^ 2 := by
  rw [baileyTelescope_of_le hrN]
  set P : R⟦X⟧ := qFact R d
  have h1 := X_pow_dvd_qFact_sub (R := R) (by omega : d ≤ N)
  have h2 := X_pow_dvd_qFact_sub (R := R) hd
  have h3 := X_pow_dvd_qFact_sub (R := R) (by omega : d ≤ N + r)
  have hnum : (X : R⟦X⟧) ^ (d + 1) ∣ qFact R N ^ 2 - qFact R (N - r) * qFact R (N + r) := by
    rw [show qFact R N ^ 2 - qFact R (N - r) * qFact R (N + r) =
      (qFact R N - P) * (qFact R N + P) -
        (qFact R (N - r) - P) * qFact R (N + r) - P * (qFact R (N + r) - P) by ring]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _))
      (dvd_mul_of_dvd_right h3 _)
  set U : R⟦X⟧ := qFact R (N - r) * qFact R (N + r)
  have hU : IsUnit U := (isUnit_qFact R _).mul (isUnit_qFact R _)
  have hquot : (X : R⟦X⟧) ^ (d + 1) ∣ qFact R N ^ 2 * Ring.inverse U - 1 := by
    rw [show qFact R N ^ 2 * Ring.inverse U - 1 = (qFact R N ^ 2 - U) * Ring.inverse U by
      rw [sub_mul, Ring.mul_inverse_cancel U hU]]
    exact dvd_mul_of_dvd_left hnum _
  rw [mul_assoc (X ^ r * invOneSubXPow R r ^ 2), ← mul_sub_one]
  exact dvd_mul_of_dvd_right hquot _

/-- Decomposition of `baileySptSeries R` into the divisor-sum Lambert series
$\sum_{m = 1}^\infty m X^m / (1 - X^m)$ plus the purely even correction series
`evenCorrectionSeries R` over any commutative ring `R`. -/
theorem baileySptSeries_eq_lambertSeries_add_evenCorrectionSeries (R : Type*) [CommRing R] :
    baileySptSeries R = lambertSeries (fun m ↦ (m : R)) + evenCorrectionSeries R := by
  ext d
  set N : ℕ := 3 * d
  have hdN : d ≤ N := by omega
  rw [coeff_baileySptSeries_eq_coeff_sum_Icc hdN, sum_Icc_baileySptTerm N, map_add, map_add,
    coeff_sum_Icc_X_pow_mul_invOneSubXPow_sq hdN]
  congr 1
  rw [evenCorrectionSeries_def, coeff_mk, map_sum, map_sum,
    sum_range_succ_eq_sum_Icc (fun k ↦ coeff d (evenCorrectionTerm R k)) d]
  have htrim :
      ∑ k ∈ Finset.Icc 1 (N / 2),
          coeff d ((2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) * baileyTelescope R (2 * k) N) =
        ∑ k ∈ Finset.Icc 1 d,
          coeff d ((2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) *
            baileyTelescope R (2 * k) N) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : d ≤ N / 2))
      fun k hk hnot ↦ ?_).symm
    have hgt : d < k := by rw [Finset.mem_Icc] at hk hnot; omega
    have hpow : d + 1 ≤ 2 * k ^ 2 := by nlinarith
    have hdvd : (X : R⟦X⟧) ^ (d + 1) ∣
        (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) * baileyTelescope R (2 * k) N := by
      rw [mul_assoc ((2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k)]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hpow) _) _
    exact X_pow_dvd_iff.mp hdvd d (Nat.lt_succ_self d)
  rw [htrim]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ d := (Finset.mem_Icc.mp hk).2
  have hdvd_diff :
      (X : R⟦X⟧) ^ (d + 1) ∣
        (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) * baileyTelescope R (2 * k) N -
          evenCorrectionTerm R k := by
    rw [show evenCorrectionTerm R k =
        (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ k * X ^ (2 * k ^ 2) *
          (X ^ (2 * k) * invOneSubXPow R (2 * k) ^ 2) by
      rw [evenCorrectionTerm_def, pow_add]; ring, ← mul_sub]
    exact dvd_mul_of_dvd_right
      (X_pow_dvd_baileyTelescope_sub (by omega : 2 * k ≤ N) (by omega : d ≤ N - 2 * k)) _
  have h0 := X_pow_dvd_iff.mp hdvd_diff d (Nat.lt_succ_self d)
  rwa [map_sub, sub_eq_zero] at h0

/-- Non-vacuity benchmark: the coefficient of $X^4$ in `evenCorrectionSeries R` equals
$-2$, confirming that the even correction series is nonzero whenever $2 \ne 0$ in `R`. -/
@[simp, grind =]
theorem coeff_four_evenCorrectionSeries (R : Type*) [CommRing R] :
    coeff 4 (evenCorrectionSeries R) = -2 := by
  rw [evenCorrectionSeries_def, coeff_mk, map_sum, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, zero_add]
  have hv : ∀ k : ℕ, 2 ≤ k → coeff 4 (evenCorrectionTerm R k) = 0 := fun k hk ↦ by
    have hpow : 5 ≤ 2 * k ^ 2 + 2 * k := by nlinarith
    have hdvd : (X : R⟦X⟧) ^ 5 ∣ evenCorrectionTerm R k := by
      rw [evenCorrectionTerm_def, mul_assoc _ (X ^ _)]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow (X : R⟦X⟧) hpow) _) _
    exact X_pow_dvd_iff.mp hdvd 4 (by decide)
  rw [hv 2 (by decide), hv 3 (by decide), hv 4 (by decide), add_zero, add_zero, add_zero,
    evenCorrectionTerm_def]
  have h1 : (2 : R⟦X⟧) * (-1 : R⟦X⟧) ^ 1 * X ^ (2 * 1 ^ 2 + 2 * 1) * invOneSubXPow R (2 * 1) ^ 2 =
      C (-2 : R) * (X ^ 2 * (X ^ 2 * invOneSubXPow R 2 ^ 2)) := by
    rw [pow_one, map_neg, map_ofNat]
    change (2 : R⟦X⟧) * (-1) * X ^ 4 * invOneSubXPow R 2 ^ 2 = _; ring
  rw [h1, coeff_C_mul, coeff_X_pow_mul']
  simp [coeff_X_pow_mul_invOneSubXPow_sq two_ne_zero]

/-- Every odd-indexed coefficient of `evenCorrectionSeries R` vanishes. -/
@[simp, grind =]
theorem coeff_odd_evenCorrectionSeries (R : Type*) [CommRing R] (n : ℕ) :
    coeff (2 * n + 1) (evenCorrectionSeries R) = 0 := by
  rw [evenCorrectionSeries_def, coeff_mk, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [evenCorrectionTerm_eq_expand_two]
  exact coeff_expand_of_not_dvd 2 (NeZero.ne 2) _ (by omega)

/-- The odd $2$-dissection `dissect 2 1 (evenCorrectionSeries R)` vanishes identically over any
commutative ring `R`. -/
@[simp, grind =]
theorem dissect_two_one_evenCorrectionSeries (R : Type*) [CommRing R] :
    dissect 2 1 (evenCorrectionSeries R) = 0 := by
  ext n; rw [coeff_dissect, coeff_odd_evenCorrectionSeries, map_zero]

/-- **Odd $2$-dissection of the Bailey–ADSY series**: over any commutative ring `R`,
$$\mathrm{dissect}_{2, 1}(\mathrm{baileySptSeries}(R)) =
  \sum_{n = 0}^\infty \left(\sum_{d \mid (2 n + 1)} d\right) X^n.$$ -/
theorem dissect_two_one_baileySptSeries (R : Type*) [CommRing R] :
    dissect 2 1 (baileySptSeries R) =
      mk fun n ↦ ∑ d ∈ (2 * n + 1).divisors, (d : R) := by
  rw [baileySptSeries_eq_lambertSeries_add_evenCorrectionSeries, dissect_add,
    dissect_two_one_evenCorrectionSeries, add_zero]
  ext n; rw [coeff_dissect, coeff_mk, coeff_lambertSeries]

end BaileySptReduction

end Papers.arxiv_2201_01642
