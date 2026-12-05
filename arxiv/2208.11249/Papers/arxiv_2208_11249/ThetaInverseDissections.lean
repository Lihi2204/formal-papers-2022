module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva, James A. Sellers,
   "Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions",
   arXiv:2208.11249, https://arxiv.org/abs/2208.11249, DOI:
   https://doi.org/10.1007/s11139-022-00660-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11249.CubicNorms

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Three-Dissections of Theta Reciprocals (Lemmas 2, 3, and 4)

Formal power series proofs of the three reciprocal $3$-dissection identities used in da Silva and
Sellers (`arXiv:2208.11249`, Section 1, Lemmas 2--4), proved over an arbitrary commutative ring `R`
from the denominator-free identities in `CubicNorms`:

* `ringInverse_rescale_neg_one_ramanujanPhi_eq_three_dissect` (Lemma 3):
  $1 / \varphi(-q) = f_6^4 f_9^6 / (f_3^8 f_{18}^3) + 2 q f_6^3 f_9^3 / f_3^7 +
  4 q^2 f_6^2 f_{18}^3 / f_3^6$.
* `ringInverse_ramanujanPsi_eq_three_dissect` (Lemma 4):
  $1 / \psi(q) = f_3^2 f_9^3 / f_6^6 - q f_3^3 f_{18}^3 / f_6^7 +
  q^2 f_3^4 f_{18}^6 / (f_6^8 f_9^3)$.
* `ringInverse_rescale_neg_one_ramanujanPsi_eq_three_dissect` (Lemma 2):
  $1 / \psi(-q) = f_{18}^9 / (f_3^2 f_9^3 f_{12}^2 f_{36}^3) + q f_6^2 f_{18}^3 / (f_3^3 f_{12}^3) +
  q^2 f_6^4 f_9^3 f_{36}^3 / (f_3^4 f_{12}^4 f_{18}^3)$.

## Main declarations

* `ringInverse_rescale_neg_one_ramanujanPhi_eq_three_dissect` (Lemma 3),
  `dissect_three_zero_inv_rescale_neg_one_ramanujanPhi`,
  `dissect_three_one_inv_rescale_neg_one_ramanujanPhi`,
  `dissect_three_two_inv_rescale_neg_one_ramanujanPhi`.
* `ringInverse_ramanujanPsi_eq_three_dissect` (Lemma 4),
  `dissect_three_zero_inv_ramanujanPsi`,
  `dissect_three_one_inv_ramanujanPsi`,
  `dissect_three_two_inv_ramanujanPsi`.
* `ringInverse_rescale_neg_one_ramanujanPsi_eq_three_dissect` (Lemma 2),
  `dissect_three_zero_inv_rescale_neg_one_ramanujanPsi`,
  `dissect_three_one_inv_rescale_neg_one_ramanujanPsi`,
  `dissect_three_two_inv_rescale_neg_one_ramanujanPsi`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249`), lines 164--201:
Lemma 2, Lemma 3, and Lemma 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries

private lemma expand_mul_eq' {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

section LemmaThree

/-- Quotient $3$-dissection of $1 / \varphi(-q)$ over any commutative ring `R`:
$\frac{1}{\varphi(-q)} = \frac{f_6^4 f_9^6}{f_3^8 f_{18}^3} + 2 q \frac{f_6^3 f_9^3}{f_3^7} +
4 q^2 \frac{f_6^2 f_{18}^3}{f_3^6}$. -/
theorem ringInverse_rescale_neg_one_ramanujanPhi_eq_three_dissect (R : Type*) [CommRing R] :
    Ring.inverse (rescale (-1) (ramanujanPhi R)) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 8 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3) +
        2 * X * (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 7)) +
        4 * X ^ 2 * (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6)) := by
  set P := pentagonalSeries R
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E18 := expand 18 (NeZero.ne 18) P
  have hu3 := isUnit_expand_pentagonalSeries R (NeZero.ne 3)
  have hu18 := isUnit_expand_pentagonalSeries R (NeZero.ne 18)
  have hu38 := (hu3.pow 8).mul (hu18.pow 3)
  have hu := (isUnit_rescale_neg_one_ramanujanPhi R).mul hu38
  refine hu.mul_left_cancel ?_
  have hrhs : E3 ^ 8 * E18 ^ 3 *
      (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) +
        2 * X * (E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) +
        4 * X ^ 2 * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) =
      E6 ^ 4 * E9 ^ 6 + 2 * X * E3 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 +
        4 * X ^ 2 * E3 ^ 2 * E6 ^ 2 * E18 ^ 6 := by
    have h0 : E3 ^ 8 * E18 ^ 3 * (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3)) =
        E6 ^ 4 * E9 ^ 6 := by
      calc E3 ^ 8 * E18 ^ 3 * (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3))
          = E6 ^ 4 * E9 ^ 6 * (E3 ^ 8 * E18 ^ 3 * Ring.inverse (E3 ^ 8 * E18 ^ 3)) := by ring
        _ = E6 ^ 4 * E9 ^ 6 := by rw [Ring.mul_inverse_cancel _ hu38, mul_one]
    have h1 : E3 ^ 8 * E18 ^ 3 * (2 * X * (E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7))) =
        2 * X * E3 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 := by
      calc E3 ^ 8 * E18 ^ 3 * (2 * X * (E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)))
          = 2 * X * E3 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 * (E3 ^ 7 * Ring.inverse (E3 ^ 7)) := by ring
        _ = 2 * X * E3 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 := by
            rw [Ring.mul_inverse_cancel _ (hu3.pow 7), mul_one]
    have h2 : E3 ^ 8 * E18 ^ 3 * (4 * X ^ 2 * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) =
        4 * X ^ 2 * E3 ^ 2 * E6 ^ 2 * E18 ^ 6 := by
      calc E3 ^ 8 * E18 ^ 3 * (4 * X ^ 2 * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6)))
          = 4 * X ^ 2 * E3 ^ 2 * E6 ^ 2 * E18 ^ 6 * (E3 ^ 6 * Ring.inverse (E3 ^ 6)) := by ring
        _ = 4 * X ^ 2 * E3 ^ 2 * E6 ^ 2 * E18 ^ 6 := by
            rw [Ring.mul_inverse_cancel _ (hu3.pow 6), mul_one]
    rw [mul_add, mul_add, h0, h1, h2]
  calc rescale (-1) (ramanujanPhi R) * (E3 ^ 8 * E18 ^ 3) *
          Ring.inverse (rescale (-1) (ramanujanPhi R))
      = rescale (-1) (ramanujanPhi R) * Ring.inverse (rescale (-1) (ramanujanPhi R)) *
          (E3 ^ 8 * E18 ^ 3) := by ring
    _ = E3 ^ 8 * E18 ^ 3 := by
        rw [Ring.mul_inverse_cancel _ (isUnit_rescale_neg_one_ramanujanPhi R), one_mul]
    _ = rescale (-1) (ramanujanPhi R) *
          (E6 ^ 4 * E9 ^ 6 + 2 * X * E3 * E6 ^ 3 * E9 ^ 3 * E18 ^ 3 +
            4 * X ^ 2 * E3 ^ 2 * E6 ^ 2 * E18 ^ 6) :=
        (rescale_neg_one_ramanujanPhi_mul_inv_dissect_three R).symm
    _ = rescale (-1) (ramanujanPhi R) * (E3 ^ 8 * E18 ^ 3) *
          (E6 ^ 4 * E9 ^ 6 * Ring.inverse (E3 ^ 8 * E18 ^ 3) +
            2 * X * (E6 ^ 3 * E9 ^ 3 * Ring.inverse (E3 ^ 7)) +
            4 * X ^ 2 * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 6))) := by
        rw [← hrhs]; ring

private lemma ringInverse_rescale_neg_one_ramanujanPhi_eq_expand_three (R : Type*) [CommRing R] :
    Ring.inverse (rescale (-1) (ramanujanPhi R)) =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
          Ring.inverse (pentagonalSeries R ^ 8 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3)) +
        X * expand 3 (NeZero.ne 3) (2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 7))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 6))) := by
  have hu1 := isUnit_pentagonalSeries R
  have hu6 := isUnit_expand_pentagonalSeries R (NeZero.ne 6)
  simp only [map_mul, map_pow, map_ofNat]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 3) ((hu1.pow 8).mul (hu6.pow 3)),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (hu1.pow 7),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (hu1.pow 6),
    map_mul, map_pow, map_pow, map_pow, map_pow,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl,
    ringInverse_rescale_neg_one_ramanujanPhi_eq_three_dissect]
  ring

/-- The $0 \bmod 3$ dissection component of $1 / \varphi(-q)$. -/
theorem dissect_three_zero_inv_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 0 (Ring.inverse (rescale (-1) (ramanujanPhi R))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 6 *
        Ring.inverse (pentagonalSeries R ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3) :=
  dissect_three_zero_of_eq (ringInverse_rescale_neg_one_ramanujanPhi_eq_expand_three R)

/-- The $1 \bmod 3$ dissection component of $1 / \varphi(-q)$. -/
theorem dissect_three_one_inv_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 1 (Ring.inverse (rescale (-1) (ramanujanPhi R))) =
      2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 7)) :=
  dissect_three_one_of_eq (ringInverse_rescale_neg_one_ramanujanPhi_eq_expand_three R)

/-- The $2 \bmod 3$ dissection component of $1 / \varphi(-q)$. -/
theorem dissect_three_two_inv_rescale_neg_one_ramanujanPhi (R : Type*) [CommRing R] :
    dissect 3 2 (Ring.inverse (rescale (-1) (ramanujanPhi R))) =
      4 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 6)) :=
  dissect_three_two_of_eq (ringInverse_rescale_neg_one_ramanujanPhi_eq_expand_three R)

end LemmaThree

section LemmaFour

/-- Quotient $3$-dissection of $1 / \psi(q)$ over any commutative ring `R`:
$\frac{1}{\psi(q)} = \frac{f_3^2 f_9^3}{f_6^6} - q \frac{f_3^3 f_{18}^3}{f_6^7} +
q^2 \frac{f_3^4 f_{18}^6}{f_6^8 f_9^3}$. -/
theorem ringInverse_ramanujanPsi_eq_three_dissect (R : Type*) [CommRing R] :
    Ring.inverse (ramanujanPsi R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6) -
        X * (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 7)) +
        X ^ 2 * (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 8 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3)) := by
  set P := pentagonalSeries R
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E18 := expand 18 (NeZero.ne 18) P
  have hu6 := isUnit_expand_pentagonalSeries R (NeZero.ne 6)
  have hu9 := isUnit_expand_pentagonalSeries R (NeZero.ne 9)
  have hu68 := (hu6.pow 8).mul (hu9.pow 3)
  have hu := (isUnit_ramanujanPsi R).mul hu68
  refine hu.mul_left_cancel ?_
  have hrhs : E6 ^ 8 * E9 ^ 3 *
      (E3 ^ 2 * E9 ^ 3 * Ring.inverse (E6 ^ 6) -
        X * (E3 ^ 3 * E18 ^ 3 * Ring.inverse (E6 ^ 7)) +
        X ^ 2 * (E3 ^ 4 * E18 ^ 6 * Ring.inverse (E6 ^ 8 * E9 ^ 3))) =
      E3 ^ 2 * E6 ^ 2 * E9 ^ 6 - X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 +
        X ^ 2 * E3 ^ 4 * E18 ^ 6 := by
    have h0 : E6 ^ 8 * E9 ^ 3 * (E3 ^ 2 * E9 ^ 3 * Ring.inverse (E6 ^ 6)) =
        E3 ^ 2 * E6 ^ 2 * E9 ^ 6 := by
      calc E6 ^ 8 * E9 ^ 3 * (E3 ^ 2 * E9 ^ 3 * Ring.inverse (E6 ^ 6))
          = E3 ^ 2 * E6 ^ 2 * E9 ^ 6 * (E6 ^ 6 * Ring.inverse (E6 ^ 6)) := by ring
        _ = E3 ^ 2 * E6 ^ 2 * E9 ^ 6 := by rw [Ring.mul_inverse_cancel _ (hu6.pow 6), mul_one]
    have h1 : E6 ^ 8 * E9 ^ 3 * (X * (E3 ^ 3 * E18 ^ 3 * Ring.inverse (E6 ^ 7))) =
        X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 := by
      calc E6 ^ 8 * E9 ^ 3 * (X * (E3 ^ 3 * E18 ^ 3 * Ring.inverse (E6 ^ 7)))
          = X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 * (E6 ^ 7 * Ring.inverse (E6 ^ 7)) := by ring
        _ = X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 := by
            rw [Ring.mul_inverse_cancel _ (hu6.pow 7), mul_one]
    have h2 : E6 ^ 8 * E9 ^ 3 * (X ^ 2 * (E3 ^ 4 * E18 ^ 6 * Ring.inverse (E6 ^ 8 * E9 ^ 3))) =
        X ^ 2 * E3 ^ 4 * E18 ^ 6 := by
      calc E6 ^ 8 * E9 ^ 3 * (X ^ 2 * (E3 ^ 4 * E18 ^ 6 * Ring.inverse (E6 ^ 8 * E9 ^ 3)))
          = X ^ 2 * E3 ^ 4 * E18 ^ 6 * (E6 ^ 8 * E9 ^ 3 * Ring.inverse (E6 ^ 8 * E9 ^ 3)) := by
              ring
        _ = X ^ 2 * E3 ^ 4 * E18 ^ 6 := by rw [Ring.mul_inverse_cancel _ hu68, mul_one]
    rw [mul_add, mul_sub, h0, h1, h2]
  calc ramanujanPsi R * (E6 ^ 8 * E9 ^ 3) * Ring.inverse (ramanujanPsi R)
      = ramanujanPsi R * Ring.inverse (ramanujanPsi R) * (E6 ^ 8 * E9 ^ 3) := by ring
    _ = E6 ^ 8 * E9 ^ 3 := by rw [Ring.mul_inverse_cancel _ (isUnit_ramanujanPsi R), one_mul]
    _ = ramanujanPsi R *
          (E3 ^ 2 * E6 ^ 2 * E9 ^ 6 - X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 +
            X ^ 2 * E3 ^ 4 * E18 ^ 6) :=
        (ramanujanPsi_mul_inv_dissect_three R).symm
    _ = ramanujanPsi R * (E6 ^ 8 * E9 ^ 3) *
          (E3 ^ 2 * E9 ^ 3 * Ring.inverse (E6 ^ 6) -
            X * (E3 ^ 3 * E18 ^ 3 * Ring.inverse (E6 ^ 7)) +
            X ^ 2 * (E3 ^ 4 * E18 ^ 6 * Ring.inverse (E6 ^ 8 * E9 ^ 3))) := by
        rw [← hrhs]; ring

private lemma ringInverse_ramanujanPsi_eq_expand_three (R : Type*) [CommRing R] :
    Ring.inverse (ramanujanPsi R) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6)) +
        X * expand 3 (NeZero.ne 3) (-(pentagonalSeries R ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7))) +
        X ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3)) := by
  have hu2 := isUnit_expand_pentagonalSeries R (NeZero.ne 2)
  have hu3 := isUnit_expand_pentagonalSeries R (NeZero.ne 3)
  simp only [map_neg, map_mul, map_pow]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 3) (hu2.pow 6),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (hu2.pow 7),
    expand_ringInverse_of_isUnit (NeZero.ne 3) ((hu2.pow 8).mul (hu3.pow 3)),
    map_mul, map_pow, map_pow, map_pow, map_pow,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl,
    ringInverse_ramanujanPsi_eq_three_dissect]
  ring

/-- The $0 \bmod 3$ dissection component of $1 / \psi(q)$. -/
theorem dissect_three_zero_inv_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 0 (Ring.inverse (ramanujanPsi R)) =
      pentagonalSeries R ^ 2 * expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 6) :=
  dissect_three_zero_of_eq (ringInverse_ramanujanPsi_eq_expand_three R)

/-- The $1 \bmod 3$ dissection component of $1 / \psi(q)$. -/
theorem dissect_three_one_inv_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 1 (Ring.inverse (ramanujanPsi R)) =
      -(pentagonalSeries R ^ 3 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 7)) :=
  dissect_three_one_of_eq (ringInverse_ramanujanPsi_eq_expand_three R)

/-- The $2 \bmod 3$ dissection component of $1 / \psi(q)$. -/
theorem dissect_three_two_inv_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 2 (Ring.inverse (ramanujanPsi R)) =
      pentagonalSeries R ^ 4 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 6 *
        Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 8 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3) :=
  dissect_three_two_of_eq (ringInverse_ramanujanPsi_eq_expand_three R)

end LemmaFour

section LemmaTwo

private lemma rescale_neg_one_expand_odd_pentagonal (R : Type*) [CommRing R]
    {m : ℕ} (hm : m ≠ 0) (hodd : Odd m) :
    rescale (-1) (expand m hm (pentagonalSeries R)) *
        expand m hm (pentagonalSeries R) *
        expand (4 * m) (mul_ne_zero (NeZero.ne 4) hm) (pentagonalSeries R) =
      expand (2 * m) (mul_ne_zero (NeZero.ne 2) hm) (pentagonalSeries R) ^ 3 := by
  have h := congrArg (expand m hm) (rescale_neg_one_pentagonalSeries_mul_expand_one_four R)
  rw [map_mul, map_mul, map_pow,
    expand_mul_eq' hm (NeZero.ne 4) (mul_ne_zero (NeZero.ne 4) hm) (mul_comm m 4),
    expand_mul_eq' hm (NeZero.ne 2) (mul_ne_zero (NeZero.ne 2) hm) (mul_comm m 2)] at h
  rw [rescale_expand, hodd.neg_one_pow]
  exact h

private lemma rescale_neg_one_ramanujanPsi_mul_inv_dissect_three (R : Type*) [CommRing R] :
    rescale (-1) (ramanujanPsi R) *
        (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 12 +
          X * expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 6 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3 +
          X ^ 2 * expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 6 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 6) =
      expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
        expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
        expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
        expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3 := by
  set P := pentagonalSeries R
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E12 := expand 12 (NeZero.ne 12) P
  set E18 := expand 18 (NeZero.ne 18) P
  set E36 := expand 36 (NeZero.ne 36) P
  set N3 := rescale (-1) E3
  set N9 := rescale (-1) E9
  have hN3 : N3 * E3 * E12 = E6 ^ 3 :=
    rescale_neg_one_expand_odd_pentagonal R (NeZero.ne 3) ⟨1, rfl⟩
  have hN9 : N9 * E9 * E36 = E18 ^ 3 :=
    rescale_neg_one_expand_odd_pentagonal R (NeZero.ne 9) ⟨4, rfl⟩
  have h6 : rescale (-1) E6 = E6 := by
    rw [rescale_expand, (show Even 6 from ⟨3, rfl⟩).neg_one_pow, rescale_one]; rfl
  have h18 : rescale (-1) E18 = E18 := by
    rw [rescale_expand, (show Even 18 from ⟨9, rfl⟩).neg_one_pow, rescale_one]; rfl
  have hbase : ramanujanPsi R *
      (E3 ^ 2 * E6 ^ 2 * E9 ^ 6 - X * E3 ^ 3 * E6 * E9 ^ 3 * E18 ^ 3 +
        X ^ 2 * E3 ^ 4 * E18 ^ 6) = E6 ^ 8 * E9 ^ 3 :=
    ramanujanPsi_mul_inv_dissect_three R
  have hres := congrArg (rescale (-1)) hbase
  simp only [map_mul, map_add, map_sub, map_pow, rescale_X, map_neg, map_one, neg_one_mul,
    h6, h18] at hres
  have hu : IsUnit (E6 ^ 8 * E18 ^ 6) :=
    ((isUnit_expand_pentagonalSeries R (NeZero.ne 6)).pow 8).mul
      ((isUnit_expand_pentagonalSeries R (NeZero.ne 18)).pow 6)
  refine hu.mul_right_cancel ?_
  calc rescale (-1) (ramanujanPsi R) *
          (E3 ^ 2 * E12 ^ 2 * E18 ^ 12 +
            X * E3 * E6 ^ 2 * E9 ^ 3 * E12 * E18 ^ 6 * E36 ^ 3 +
            X ^ 2 * E6 ^ 4 * E9 ^ 6 * E36 ^ 6) * (E6 ^ 8 * E18 ^ 6)
      = rescale (-1) (ramanujanPsi R) *
          ((E6 ^ 3) ^ 2 * E6 ^ 2 * (E18 ^ 3) ^ 6 * E3 ^ 2 * E12 ^ 2 +
            X * (E6 ^ 3) ^ 3 * E6 * (E18 ^ 3) ^ 3 * E3 * E12 * E9 ^ 3 * E18 ^ 3 * E36 ^ 3 +
            X ^ 2 * (E6 ^ 3) ^ 4 * E18 ^ 6 * E9 ^ 6 * E36 ^ 6) := by ring
    _ = rescale (-1) (ramanujanPsi R) *
          (N3 ^ 2 * E6 ^ 2 * N9 ^ 6 - (-X) * N3 ^ 3 * E6 * N9 ^ 3 * E18 ^ 3 +
            (-X) ^ 2 * N3 ^ 4 * E18 ^ 6) * (E3 ^ 4 * E12 ^ 4 * E9 ^ 6 * E36 ^ 6) := by
        rw [← hN3, ← hN9]; ring
    _ = E6 ^ 8 * N9 ^ 3 * (E3 ^ 4 * E12 ^ 4 * E9 ^ 6 * E36 ^ 6) := by rw [hres]
    _ = E6 ^ 8 * (N9 * E9 * E36) ^ 3 * (E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E36 ^ 3) := by ring
    _ = E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 * (E6 ^ 8 * E18 ^ 6) := by
        rw [hN9]; ring

/-- Quotient $3$-dissection of $1 / \psi(-q)$ over any commutative ring `R`:
$\frac{1}{\psi(-q)} = \frac{f_{18}^9}{f_3^2 f_9^3 f_{12}^2 f_{36}^3} +
q \frac{f_6^2 f_{18}^3}{f_3^3 f_{12}^3} + q^2 \frac{f_6^4 f_9^3 f_{36}^3}{f_3^4 f_{12}^4 f_{18}^3}$.
-/
theorem ringInverse_rescale_neg_one_ramanujanPsi_eq_three_dissect (R : Type*) [CommRing R] :
    Ring.inverse (rescale (-1) (ramanujanPsi R)) =
      expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 9 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
            expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 2 *
            expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3) +
        X * (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3)) +
        X ^ 2 * (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4 *
          expand 9 (NeZero.ne 9) (pentagonalSeries R) ^ 3 *
          expand 36 (NeZero.ne 36) (pentagonalSeries R) ^ 3 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 4 *
            expand 18 (NeZero.ne 18) (pentagonalSeries R) ^ 3)) := by
  set P := pentagonalSeries R
  set E3 := expand 3 (NeZero.ne 3) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E9 := expand 9 (NeZero.ne 9) P
  set E12 := expand 12 (NeZero.ne 12) P
  set E18 := expand 18 (NeZero.ne 18) P
  set E36 := expand 36 (NeZero.ne 36) P
  have hu3 := isUnit_expand_pentagonalSeries R (NeZero.ne 3)
  have hu9 := isUnit_expand_pentagonalSeries R (NeZero.ne 9)
  have hu12 := isUnit_expand_pentagonalSeries R (NeZero.ne 12)
  have hu18 := isUnit_expand_pentagonalSeries R (NeZero.ne 18)
  have hu36 := isUnit_expand_pentagonalSeries R (NeZero.ne 36)
  have hd0 : IsUnit (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3) :=
    (((hu3.pow 2).mul (hu9.pow 3)).mul (hu12.pow 2)).mul (hu36.pow 3)
  have hd1 : IsUnit (E3 ^ 3 * E12 ^ 3) := (hu3.pow 3).mul (hu12.pow 3)
  have hd2 : IsUnit (E3 ^ 4 * E12 ^ 4 * E18 ^ 3) := ((hu3.pow 4).mul (hu12.pow 4)).mul (hu18.pow 3)
  have hD : IsUnit (E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3) :=
    ((((hu3.pow 4).mul (hu9.pow 3)).mul (hu12.pow 4)).mul (hu18.pow 3)).mul (hu36.pow 3)
  have hu := (isUnit_rescale_neg_one_ramanujanPsi R).mul hD
  refine hu.mul_left_cancel ?_
  have hrhs : E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
      (E18 ^ 9 * Ring.inverse (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3) +
        X * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 3 * E12 ^ 3)) +
        X ^ 2 * (E6 ^ 4 * E9 ^ 3 * E36 ^ 3 * Ring.inverse (E3 ^ 4 * E12 ^ 4 * E18 ^ 3))) =
      E3 ^ 2 * E12 ^ 2 * E18 ^ 12 +
        X * E3 * E6 ^ 2 * E9 ^ 3 * E12 * E18 ^ 6 * E36 ^ 3 +
        X ^ 2 * E6 ^ 4 * E9 ^ 6 * E36 ^ 6 := by
    have h0 : E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
        (E18 ^ 9 * Ring.inverse (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3)) =
        E3 ^ 2 * E12 ^ 2 * E18 ^ 12 := by
      calc E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
            (E18 ^ 9 * Ring.inverse (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3))
          = E3 ^ 2 * E12 ^ 2 * E18 ^ 12 *
              (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3 *
                Ring.inverse (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3)) := by ring
        _ = E3 ^ 2 * E12 ^ 2 * E18 ^ 12 := by rw [Ring.mul_inverse_cancel _ hd0, mul_one]
    have h1 : E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
        (X * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 3 * E12 ^ 3))) =
        X * E3 * E6 ^ 2 * E9 ^ 3 * E12 * E18 ^ 6 * E36 ^ 3 := by
      calc E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
            (X * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 3 * E12 ^ 3)))
          = X * E3 * E6 ^ 2 * E9 ^ 3 * E12 * E18 ^ 6 * E36 ^ 3 *
              (E3 ^ 3 * E12 ^ 3 * Ring.inverse (E3 ^ 3 * E12 ^ 3)) := by ring
        _ = X * E3 * E6 ^ 2 * E9 ^ 3 * E12 * E18 ^ 6 * E36 ^ 3 := by
            rw [Ring.mul_inverse_cancel _ hd1, mul_one]
    have h2 : E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
        (X ^ 2 * (E6 ^ 4 * E9 ^ 3 * E36 ^ 3 * Ring.inverse (E3 ^ 4 * E12 ^ 4 * E18 ^ 3))) =
        X ^ 2 * E6 ^ 4 * E9 ^ 6 * E36 ^ 6 := by
      calc E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 *
            (X ^ 2 * (E6 ^ 4 * E9 ^ 3 * E36 ^ 3 * Ring.inverse (E3 ^ 4 * E12 ^ 4 * E18 ^ 3)))
          = X ^ 2 * E6 ^ 4 * E9 ^ 6 * E36 ^ 6 *
              (E3 ^ 4 * E12 ^ 4 * E18 ^ 3 * Ring.inverse (E3 ^ 4 * E12 ^ 4 * E18 ^ 3)) := by ring
        _ = X ^ 2 * E6 ^ 4 * E9 ^ 6 * E36 ^ 6 := by rw [Ring.mul_inverse_cancel _ hd2, mul_one]
    rw [mul_add, mul_add, h0, h1, h2]
  calc rescale (-1) (ramanujanPsi R) * (E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3) *
          Ring.inverse (rescale (-1) (ramanujanPsi R))
      = rescale (-1) (ramanujanPsi R) * Ring.inverse (rescale (-1) (ramanujanPsi R)) *
          (E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3) := by ring
    _ = E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3 := by
        rw [Ring.mul_inverse_cancel _ (isUnit_rescale_neg_one_ramanujanPsi R), one_mul]
    _ = rescale (-1) (ramanujanPsi R) *
          (E3 ^ 2 * E12 ^ 2 * E18 ^ 12 +
            X * E3 * E6 ^ 2 * E9 ^ 3 * E12 * E18 ^ 6 * E36 ^ 3 +
            X ^ 2 * E6 ^ 4 * E9 ^ 6 * E36 ^ 6) :=
        (rescale_neg_one_ramanujanPsi_mul_inv_dissect_three R).symm
    _ = rescale (-1) (ramanujanPsi R) * (E3 ^ 4 * E9 ^ 3 * E12 ^ 4 * E18 ^ 3 * E36 ^ 3) *
          (E18 ^ 9 * Ring.inverse (E3 ^ 2 * E9 ^ 3 * E12 ^ 2 * E36 ^ 3) +
            X * (E6 ^ 2 * E18 ^ 3 * Ring.inverse (E3 ^ 3 * E12 ^ 3)) +
            X ^ 2 * (E6 ^ 4 * E9 ^ 3 * E36 ^ 3 * Ring.inverse (E3 ^ 4 * E12 ^ 4 * E18 ^ 3))) := by
        rw [← hrhs]; ring

private lemma ringInverse_rescale_neg_one_ramanujanPsi_eq_expand_three (R : Type*) [CommRing R] :
    Ring.inverse (rescale (-1) (ramanujanPsi R)) =
      expand 3 (NeZero.ne 3) (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3)) +
        X * expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 3 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3)) +
        X ^ 2 * expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3)) := by
  have hu1 := isUnit_pentagonalSeries R
  have hu3 := isUnit_expand_pentagonalSeries R (NeZero.ne 3)
  have hu4 := isUnit_expand_pentagonalSeries R (NeZero.ne 4)
  have hu6 := isUnit_expand_pentagonalSeries R (NeZero.ne 6)
  have hu12 := isUnit_expand_pentagonalSeries R (NeZero.ne 12)
  simp only [map_mul, map_pow]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 3)
        ((((hu1.pow 2).mul (hu3.pow 3)).mul (hu4.pow 2)).mul (hu12.pow 3)),
    expand_ringInverse_of_isUnit (NeZero.ne 3) ((hu1.pow 3).mul (hu4.pow 3)),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 3)),
    map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
    map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow, map_pow,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 3) (NeZero.ne 9) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 6) (NeZero.ne 18) rfl,
    expand_mul_eq' (NeZero.ne 3) (NeZero.ne 12) (NeZero.ne 36) rfl,
    ringInverse_rescale_neg_one_ramanujanPsi_eq_three_dissect]

/-- The $0 \bmod 3$ dissection component of $1 / \psi(-q)$. -/
theorem dissect_three_zero_inv_rescale_neg_one_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 0 (Ring.inverse (rescale (-1) (ramanujanPsi R))) =
      expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 9 *
        Ring.inverse (pentagonalSeries R ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3) :=
  dissect_three_zero_of_eq (ringInverse_rescale_neg_one_ramanujanPsi_eq_expand_three R)

/-- The $1 \bmod 3$ dissection component of $1 / \psi(-q)$. -/
theorem dissect_three_one_inv_rescale_neg_one_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 1 (Ring.inverse (rescale (-1) (ramanujanPsi R))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3) :=
  dissect_three_one_of_eq (ringInverse_rescale_neg_one_ramanujanPsi_eq_expand_three R)

/-- The $2 \bmod 3$ dissection component of $1 / \psi(-q)$. -/
theorem dissect_three_two_inv_rescale_neg_one_ramanujanPsi (R : Type*) [CommRing R] :
    dissect 3 2 (Ring.inverse (rescale (-1) (ramanujanPsi R))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
        expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
        Ring.inverse (pentagonalSeries R ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 3) :=
  dissect_three_two_of_eq (ringInverse_rescale_neg_one_ramanujanPsi_eq_expand_three R)

end LemmaTwo

end Papers.arxiv_2208_11249
