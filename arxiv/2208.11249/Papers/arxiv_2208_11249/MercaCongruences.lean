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

public import Papers.arxiv_2208_11249.ThetaInverseDissections

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Elementary Proofs of Merca's Congruences Modulo 3 (Section 2)

Formal power series proofs of Theorem 1.1 (`\label{Merca1}` / `\label{T1}`), following Section 2
of da Silva and Sellers (`arXiv:2208.11249`):

* `dissect_three_two_cubicPartitionAltSeries`: exact generating function for $A(3n+2)$ over an
  arbitrary commutative ring `R`.
* `dissect_three_two_cubicPartitionAltSeries_zmod3`: modulo-$3$ generating function.
* `dissect_nine_five_cubicPartitionAltSeries_zmod3` and
  `cubicPartitionAltCount_nine_mul_add_five_modEq_zero`:
  $A(9n+5) \equiv 0 \pmod 3$.
* `dissect_nine_eight_cubicPartitionAltSeries_zmod3_eq` and
  `dissect_nine_eight_cubicPartitionAltSeries_zmod3`: modulo-$3$ generating function for
  $A(9n+8)$.
* `dissect_twenty_seven_twenty_six_cubicPartitionAltSeries_zmod3` and
  `cubicPartitionAltCount_twenty_seven_mul_add_twenty_six_modEq_zero`:
  $A(27n+26) \equiv 0 \pmod 3$.
* `merca_congruences_mod_three`: combined statement of Theorem 1.1 (`\label{Merca1}`/`\label{T1}`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249`), Theorem 1.1
(lines 92--100) and Section 2 (lines 205--245), including `\label{eq2.1}`, and `\label{m2}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries

section DissectionHelpers

private lemma mul_ringInverse_eq {R : Type*} [CommRing R] {a b c d : R}
    (hb : IsUnit b) (hd : IsUnit d) (h : a * d = c * b) :
    a * Ring.inverse b = c * Ring.inverse d := by
  refine (hb.mul hd).mul_right_cancel ?_
  calc a * Ring.inverse b * (b * d)
      = a * d * (Ring.inverse b * b) := by ring
    _ = a * d := by rw [Ring.inverse_mul_cancel _ hb, mul_one]
    _ = c * b := h
    _ = c * b * (Ring.inverse d * d) := by rw [Ring.inverse_mul_cancel _ hd, mul_one]
    _ = c * Ring.inverse d * (b * d) := by ring

private lemma ringInverse_mul_ringInverse {R : Type*} [CommRing R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse a * Ring.inverse b = Ring.inverse (a * b) := by
  refine (ha.mul hb).mul_right_cancel ?_
  calc Ring.inverse a * Ring.inverse b * (a * b)
      = (Ring.inverse a * a) * (Ring.inverse b * b) := by ring
    _ = 1 := by rw [Ring.inverse_mul_cancel _ ha, Ring.inverse_mul_cancel _ hb, mul_one]
    _ = Ring.inverse (a * b) * (a * b) := (Ring.inverse_mul_cancel _ (ha.mul hb)).symm

private lemma expand_mul_eq'' {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

private lemma dissect_three_mul_of_two_eq_zero {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf2 : dissect 3 2 f = 0) :
    f * g =
      expand 3 (NeZero.ne 3) (dissect 3 0 f * dissect 3 0 g + X * (dissect 3 1 f * dissect 3 2 g)) +
        X * expand 3 (NeZero.ne 3) (dissect 3 0 f * dissect 3 1 g + dissect 3 1 f * dissect 3 0 g) +
        X ^ 2 * expand 3 (NeZero.ne 3)
          (dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g) := by
  have hf := eq_expand_three_dissect_add f
  rw [hf2, map_zero, mul_zero, add_zero] at hf
  have hg := eq_expand_three_dissect_add g
  conv_lhs => rw [hf, hg]
  simp only [map_add, map_mul, expand_X]
  ring

private lemma dissect_three_two_mul_of_two_eq_zero {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf2 : dissect 3 2 f = 0) :
    dissect 3 2 (f * g) = dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g :=
  dissect_three_two_of_eq (dissect_three_mul_of_two_eq_zero hf2)

private lemma coeff_cubicPartitionAltSeries_zmod3 (n : ℕ) :
    coeff n (cubicPartitionAltSeries (ZMod 3)) = (cubicPartitionAltCount n : ZMod 3) := by
  rw [coeff_cubicPartitionAltSeries]

end DissectionHelpers

section ExactThreeNPlusTwo

private lemma exact_three_two_algebra {R : Type*} [CommRing R] {P E2 E3 E4 E6 E12 : R}
    (hu1 : IsUnit P) (hu2 : IsUnit E2) (hu3 : IsUnit E3) (hu4 : IsUnit E4) (hu6 : IsUnit E6) :
    E3 ^ 2 * Ring.inverse E6 *
        (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) +
      -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3))) *
        (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
      E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4) -
        2 * (E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3)) := by
  have ht1 : E3 ^ 2 * Ring.inverse E6 *
      (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) =
      E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4) := by
    have hd1 : IsUnit (P ^ 4 * E4 ^ 4 * E6 ^ 3) := ((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 3)
    have hd2 : IsUnit (P ^ 4 * E4 ^ 4 * E6 ^ 4) := ((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 4)
    calc E3 ^ 2 * Ring.inverse E6 *
            (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3))
        = (E3 ^ 2 * (E2 ^ 4 * E3 ^ 3 * E12 ^ 3)) *
            (Ring.inverse E6 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) := by ring
      _ = (E3 ^ 2 * (E2 ^ 4 * E3 ^ 3 * E12 ^ 3)) *
            Ring.inverse (E6 * (P ^ 4 * E4 ^ 4 * E6 ^ 3)) := by
          rw [ringInverse_mul_ringInverse hu6 hd1]
      _ = E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4) :=
          mul_ringInverse_eq (hu6.mul hd1) hd2 (by ring)
  have ht2 : -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3))) *
      (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
      -(2 * (E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3))) := by
    have hd1 : IsUnit (E2 * E3) := hu2.mul hu3
    have hd2 : IsUnit (P ^ 3 * E4 ^ 3) := (hu1.pow 3).mul (hu4.pow 3)
    have hd3 : IsUnit (P ^ 2 * E3 * E4 ^ 3) := ((hu1.pow 2).mul hu3).mul (hu4.pow 3)
    have hpos : (P * E6 ^ 2 * Ring.inverse (E2 * E3)) *
        (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
        E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3) := by
      calc (P * E6 ^ 2 * Ring.inverse (E2 * E3)) *
              (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3))
          = (P * E6 ^ 2 * (E2 ^ 2 * E6 ^ 3)) *
              (Ring.inverse (E2 * E3) * Ring.inverse (P ^ 3 * E4 ^ 3)) := by ring
        _ = (P * E6 ^ 2 * (E2 ^ 2 * E6 ^ 3)) *
              Ring.inverse ((E2 * E3) * (P ^ 3 * E4 ^ 3)) := by
            rw [ringInverse_mul_ringInverse hd1 hd2]
        _ = E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3) :=
            mul_ringInverse_eq (hd1.mul hd2) hd3 (by ring)
    calc -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3))) *
            (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3))
        = -(2 * ((P * E6 ^ 2 * Ring.inverse (E2 * E3)) *
            (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)))) := by ring
      _ = -(2 * (E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3))) := by rw [hpos]
  rw [ht1, ht2, sub_eq_add_neg]

/-- Exact generating function for $A(3n+2)$ over any commutative ring `R`:
$\sum_{n=0}^{\infty} A(3n+2) q^n = \frac{f_2^4 f_3^5 f_{12}^3}{f_1^4 f_4^4 f_6^4} -
2 \frac{f_2 f_6^5}{f_1^2 f_3 f_4^3}$. -/
theorem dissect_three_two_cubicPartitionAltSeries (R : Type*) [CommRing R] :
    dissect 3 2 (cubicPartitionAltSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 4 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 5 *
          expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3 *
          Ring.inverse (pentagonalSeries R ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 4 *
            expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 4) -
        2 * (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 5 *
          Ring.inverse (pentagonalSeries R ^ 2 *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3)) := by
  rw [cubicPartitionAltSeries_eq_phi_mul_inv_psi,
    dissect_three_two_mul_of_two_eq_zero (dissect_three_two_rescale_neg_one_ramanujanPhi R),
    dissect_three_zero_rescale_neg_one_ramanujanPhi,
    dissect_three_one_rescale_neg_one_ramanujanPhi,
    dissect_three_one_inv_rescale_neg_one_ramanujanPsi,
    dissect_three_two_inv_rescale_neg_one_ramanujanPsi]
  exact exact_three_two_algebra (isUnit_pentagonalSeries R)
    (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 3))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 6))

end ExactThreeNPlusTwo

section MercaFirstCongruence

private lemma three_two_zmod3_algebra {R : Type*} [CommRing R] {P E2 E3 E4 E6 E12 : R}
    (hE3 : E3 = P ^ 3) (hE6 : E6 = E2 ^ 3) (hE12 : E12 = E4 ^ 3)
    (hu1 : IsUnit P) (hu3 : IsUnit E3) (hu4 : IsUnit E4) (hu6 : IsUnit E6) (hu12 : IsUnit E12) :
    E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4) -
        2 * (E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3)) =
      (E2 * Ring.inverse (P * E4)) * (E3 ^ 4 * E12 ^ 2 * Ring.inverse (E6 ^ 3)) -
        2 * ((E2 * Ring.inverse (P ^ 2)) * (E6 ^ 5 * Ring.inverse (E3 * E12))) := by
  have ht1 : E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4) =
      (E2 * Ring.inverse (P * E4)) * (E3 ^ 4 * E12 ^ 2 * Ring.inverse (E6 ^ 3)) := by
    have hd1 : IsUnit (P ^ 4 * E4 ^ 4 * E6 ^ 4) := ((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 4)
    have hd2 : IsUnit (P * E4) := hu1.mul hu4
    have hd3 : IsUnit (E6 ^ 3) := hu6.pow 3
    calc E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4)
        = E2 * (E3 ^ 4 * E12 ^ 2) * Ring.inverse ((P * E4) * E6 ^ 3) :=
          mul_ringInverse_eq hd1 (hd2.mul hd3) (by
            calc E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * (P * E4 * E6 ^ 3)
                = E2 * E3 ^ 4 * E12 ^ 2 * P * E4 * E6 ^ 3 * (E2 ^ 3 * E3 * E12) := by ring
              _ = E2 * E3 ^ 4 * E12 ^ 2 * P * E4 * E6 ^ 3 * (E6 * P ^ 3 * E4 ^ 3) := by
                  rw [hE3, hE6, hE12]
              _ = E2 * (E3 ^ 4 * E12 ^ 2) * (P ^ 4 * E4 ^ 4 * E6 ^ 4) := by ring)
      _ = (E2 * Ring.inverse (P * E4)) * (E3 ^ 4 * E12 ^ 2 * Ring.inverse (E6 ^ 3)) := by
          rw [← ringInverse_mul_ringInverse hd2 hd3]; ring
  have ht2 : E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3) =
      (E2 * Ring.inverse (P ^ 2)) * (E6 ^ 5 * Ring.inverse (E3 * E12)) := by
    have hd1 : IsUnit (P ^ 2 * E3 * E4 ^ 3) := ((hu1.pow 2).mul hu3).mul (hu4.pow 3)
    have hd2 : IsUnit (P ^ 2) := hu1.pow 2
    have hd3 : IsUnit (E3 * E12) := hu3.mul hu12
    calc E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3)
        = E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * (E3 * E12)) :=
          mul_ringInverse_eq hd1 (hd2.mul hd3) (by rw [hE12]; ring)
      _ = (E2 * Ring.inverse (P ^ 2)) * (E6 ^ 5 * Ring.inverse (E3 * E12)) := by
          rw [← ringInverse_mul_ringInverse hd2 hd3]; ring
  rw [ht1, ht2]

/-- Modulo-$3$ generating function for $A(3n+2)$ in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(3n+2) q^n \equiv \frac{f_2}{f_1 f_4} \frac{f_3^4 f_{12}^2}{f_6^3} -
2 \frac{f_2}{f_1^2} \frac{f_6^5}{f_3 f_{12}} \pmod 3$. -/
theorem dissect_three_two_cubicPartitionAltSeries_zmod3 :
    dissect 3 2 (cubicPartitionAltSeries (ZMod 3)) =
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          Ring.inverse (pentagonalSeries (ZMod 3) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)))) *
        (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 4 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 2 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3)) -
      2 * ((expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          Ring.inverse (pentagonalSeries (ZMod 3) ^ 2)) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 5 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3))))) := by
  rw [dissect_three_two_cubicPartitionAltSeries]
  exact three_two_zmod3_algebra
    (expand_three_eq_pow_three_zmod3 (pentagonalSeries (ZMod 3)))
    (expand_three_mul_pentagonal_zmod3 (NeZero.ne 2))
    (expand_three_mul_pentagonal_zmod3 (NeZero.ne 4))
    (isUnit_pentagonalSeries (ZMod 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 6))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 12))

private lemma dissect_three_two_cubicPartitionAltSeries_zmod3_expand :
    dissect 3 2 (cubicPartitionAltSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3) ^ 4 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 2 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3)) *
        Ring.inverse (rescale (-1) (ramanujanPsi (ZMod 3))) +
      expand 3 (NeZero.ne 3) (-(2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
          Ring.inverse (pentagonalSeries (ZMod 3) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)))))) *
        Ring.inverse (rescale (-1) (ramanujanPhi (ZMod 3))) := by
  have hu1 := isUnit_pentagonalSeries (ZMod 3)
  have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
  have hu4 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4)
  rw [dissect_three_two_cubicPartitionAltSeries_zmod3,
    ← ringInverse_rescale_neg_one_ramanujanPsi_eq,
    ← ringInverse_rescale_neg_one_ramanujanPhi_eq]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 3) (hu2.pow 3),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (hu1.mul hu4),
    map_mul, map_pow,
    expand_mul_eq'' (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq'' (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl]
  ring

/-- Vanishing of the $9n+5$ generating function in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(9n+5) q^n \equiv 0 \pmod 3$. -/
theorem dissect_nine_five_cubicPartitionAltSeries_zmod3 :
    dissect 9 5 (cubicPartitionAltSeries (ZMod 3)) = 0 := by
  have hcomp : dissect 9 5 (cubicPartitionAltSeries (ZMod 3)) =
      dissect 3 1 (dissect 3 2 (cubicPartitionAltSeries (ZMod 3))) := by
    rw [dissect_comp]
  rw [hcomp, dissect_three_two_cubicPartitionAltSeries_zmod3_expand, dissect_add,
    dissect_expand_mul (NeZero.ne 3) (by decide : 1 < 3),
    dissect_expand_mul (NeZero.ne 3) (by decide : 1 < 3),
    dissect_three_one_inv_rescale_neg_one_ramanujanPsi,
    dissect_three_one_inv_rescale_neg_one_ramanujanPhi]
  set P := pentagonalSeries (ZMod 3)
  set E2 := expand 2 (NeZero.ne 2) P
  set E3 := expand 3 (NeZero.ne 3) P
  set E4 := expand 4 (NeZero.ne 4) P
  set E6 := expand 6 (NeZero.ne 6) P
  have hE3 : E3 = P ^ 3 := expand_three_eq_pow_three_zmod3 P
  have hE6 : E6 = E2 ^ 3 := expand_three_mul_pentagonal_zmod3 (NeZero.ne 2)
  have hu1 := isUnit_pentagonalSeries (ZMod 3)
  have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
  have hu4 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4)
  have ht1 : P ^ 4 * E4 ^ 2 * Ring.inverse (E2 ^ 3) *
      (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
      P * E6 ^ 3 * Ring.inverse (E2 * E4) := by
    have hd1 : IsUnit (E2 ^ 3) := hu2.pow 3
    have hd2 : IsUnit (P ^ 3 * E4 ^ 3) := (hu1.pow 3).mul (hu4.pow 3)
    have hd3 : IsUnit (E2 * E4) := hu2.mul hu4
    calc P ^ 4 * E4 ^ 2 * Ring.inverse (E2 ^ 3) *
            (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3))
        = (P ^ 4 * E4 ^ 2 * (E2 ^ 2 * E6 ^ 3)) *
            (Ring.inverse (E2 ^ 3) * Ring.inverse (P ^ 3 * E4 ^ 3)) := by ring
      _ = (P ^ 4 * E4 ^ 2 * (E2 ^ 2 * E6 ^ 3)) *
            Ring.inverse (E2 ^ 3 * (P ^ 3 * E4 ^ 3)) := by
          rw [ringInverse_mul_ringInverse hd1 hd2]
      _ = P * E6 ^ 3 * Ring.inverse (E2 * E4) :=
          mul_ringInverse_eq (hd1.mul hd2) hd3 (by ring)
  have ht2 : -(2 * (E2 ^ 5 * Ring.inverse (P * E4))) *
      (2 * (E2 ^ 3 * E3 ^ 3 * Ring.inverse (P ^ 7))) =
      -(4 * (P * E6 ^ 3 * Ring.inverse (E2 * E4))) := by
    have hd1 : IsUnit (P * E4) := hu1.mul hu4
    have hd2 : IsUnit (P ^ 7) := hu1.pow 7
    have hd3 : IsUnit (E2 * E4) := hu2.mul hu4
    have hpos : E2 ^ 5 * Ring.inverse (P * E4) * (E2 ^ 3 * E3 ^ 3 * Ring.inverse (P ^ 7)) =
        P * E6 ^ 3 * Ring.inverse (E2 * E4) := by
      calc E2 ^ 5 * Ring.inverse (P * E4) * (E2 ^ 3 * E3 ^ 3 * Ring.inverse (P ^ 7))
          = (E2 ^ 5 * (E2 ^ 3 * E3 ^ 3)) *
              (Ring.inverse (P * E4) * Ring.inverse (P ^ 7)) := by ring
        _ = (E2 ^ 5 * (E2 ^ 3 * E3 ^ 3)) * Ring.inverse ((P * E4) * P ^ 7) := by
            rw [ringInverse_mul_ringInverse hd1 hd2]
        _ = P * E6 ^ 3 * Ring.inverse (E2 * E4) :=
            mul_ringInverse_eq (hd1.mul hd2) hd3 (by rw [hE3, hE6]; ring)
    calc -(2 * (E2 ^ 5 * Ring.inverse (P * E4))) *
            (2 * (E2 ^ 3 * E3 ^ 3 * Ring.inverse (P ^ 7)))
        = -(4 * (E2 ^ 5 * Ring.inverse (P * E4) *
            (E2 ^ 3 * E3 ^ 3 * Ring.inverse (P ^ 7)))) := by ring
      _ = -(4 * (P * E6 ^ 3 * Ring.inverse (E2 * E4))) := by rw [hpos]
  rw [ht1, ht2]
  have h3 : (3 : (ZMod 3)⟦X⟧) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  calc P * E6 ^ 3 * Ring.inverse (E2 * E4) + -(4 * (P * E6 ^ 3 * Ring.inverse (E2 * E4)))
      = -(3 * (P * E6 ^ 3 * Ring.inverse (E2 * E4))) := by ring
    _ = 0 := by rw [h3, zero_mul, neg_zero]

/-- Merca's first congruence modulo $3$: $A(9n+5) \equiv 0 \pmod 3$ for all $n \ge 0$. -/
theorem cubicPartitionAltCount_nine_mul_add_five_modEq_zero (n : ℕ) :
    cubicPartitionAltCount (9 * n + 5) ≡ 0 [ZMOD 3] := by
  rw [← zmod3_intCast_eq_iff_modEq, Int.cast_zero, ← coeff_cubicPartitionAltSeries_zmod3,
    ← coeff_dissect 9 5, dissect_nine_five_cubicPartitionAltSeries_zmod3, map_zero]

end MercaFirstCongruence

section MercaSecondCongruence

private lemma nine_eight_zmod3_eq_algebra {R : Type*} [CommRing R] {P E2 E3 E4 E6 E12 : R}
    (hu1 : IsUnit P) (hu2 : IsUnit E2) (hu4 : IsUnit E4) (hu6 : IsUnit E6) :
    P ^ 4 * E4 ^ 2 * Ring.inverse (E2 ^ 3) *
        (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) +
      -(2 * (E2 ^ 5 * Ring.inverse (P * E4))) *
        (4 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 6))) =
      E2 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 2 * E6 ^ 3) -
        8 * (E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4)) := by
  have ht1 : P ^ 4 * E4 ^ 2 * Ring.inverse (E2 ^ 3) *
      (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) =
      E2 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 2 * E6 ^ 3) := by
    have hd1 : IsUnit (E2 ^ 3) := hu2.pow 3
    have hd2 : IsUnit (P ^ 4 * E4 ^ 4 * E6 ^ 3) := ((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 3)
    have hd3 : IsUnit (E4 ^ 2 * E6 ^ 3) := (hu4.pow 2).mul (hu6.pow 3)
    calc P ^ 4 * E4 ^ 2 * Ring.inverse (E2 ^ 3) *
            (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3))
        = (P ^ 4 * E4 ^ 2 * (E2 ^ 4 * E3 ^ 3 * E12 ^ 3)) *
            (Ring.inverse (E2 ^ 3) * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) := by ring
      _ = (P ^ 4 * E4 ^ 2 * (E2 ^ 4 * E3 ^ 3 * E12 ^ 3)) *
            Ring.inverse (E2 ^ 3 * (P ^ 4 * E4 ^ 4 * E6 ^ 3)) := by
          rw [ringInverse_mul_ringInverse hd1 hd2]
      _ = E2 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 2 * E6 ^ 3) :=
          mul_ringInverse_eq (hd1.mul hd2) hd3 (by ring)
  have ht2 : -(2 * (E2 ^ 5 * Ring.inverse (P * E4))) *
      (4 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 6))) =
      -(8 * (E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4))) := by
    have hd1 : IsUnit (P * E4) := hu1.mul hu4
    have hd2 : IsUnit (P ^ 6) := hu1.pow 6
    have hd3 : IsUnit (P ^ 7 * E4) := (hu1.pow 7).mul hu4
    have hpos : E2 ^ 5 * Ring.inverse (P * E4) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 6)) =
        E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4) := by
      calc E2 ^ 5 * Ring.inverse (P * E4) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 6))
          = (E2 ^ 5 * (E2 ^ 2 * E6 ^ 3)) *
              (Ring.inverse (P * E4) * Ring.inverse (P ^ 6)) := by ring
        _ = (E2 ^ 5 * (E2 ^ 2 * E6 ^ 3)) * Ring.inverse ((P * E4) * P ^ 6) := by
            rw [ringInverse_mul_ringInverse hd1 hd2]
        _ = E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4) :=
            mul_ringInverse_eq (hd1.mul hd2) hd3 (by ring)
    calc -(2 * (E2 ^ 5 * Ring.inverse (P * E4))) *
            (4 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 6)))
        = -(8 * (E2 ^ 5 * Ring.inverse (P * E4) *
            (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 6)))) := by ring
      _ = -(8 * (E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4))) := by rw [hpos]
  rw [ht1, ht2, sub_eq_add_neg]

/-- Unfactored modulo-$3$ generating function for $A(9n+8)$ in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(9n+8) q^n \equiv \frac{f_2 f_3^3 f_{12}^3}{f_4^2 f_6^3} -
8 \frac{f_2^7 f_6^3}{f_1^7 f_4} \pmod 3$. -/
theorem dissect_nine_eight_cubicPartitionAltSeries_zmod3_eq :
    dissect 9 8 (cubicPartitionAltSeries (ZMod 3)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 2 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3) -
        8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 7 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (pentagonalSeries (ZMod 3) ^ 7 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)))) := by
  have hcomp : dissect 9 8 (cubicPartitionAltSeries (ZMod 3)) =
      dissect 3 2 (dissect 3 2 (cubicPartitionAltSeries (ZMod 3))) := by
    rw [dissect_comp]
  rw [hcomp, dissect_three_two_cubicPartitionAltSeries_zmod3_expand, dissect_add,
    dissect_expand_mul (NeZero.ne 3) (by decide : 2 < 3),
    dissect_expand_mul (NeZero.ne 3) (by decide : 2 < 3),
    dissect_three_two_inv_rescale_neg_one_ramanujanPsi,
    dissect_three_two_inv_rescale_neg_one_ramanujanPhi]
  exact nine_eight_zmod3_eq_algebra
    (isUnit_pentagonalSeries (ZMod 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 6))

private lemma nine_eight_zmod3_algebra {R : Type*} [CommRing R] {P E2 E3 E4 E6 E12 : R}
    (hE3 : E3 = P ^ 3) (hE6 : E6 = E2 ^ 3)
    (hu1 : IsUnit P) (hu3 : IsUnit E3) (hu4 : IsUnit E4) (hu6 : IsUnit E6) :
    E2 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 2 * E6 ^ 3) -
        8 * (E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4)) =
      (E2 * Ring.inverse (E4 ^ 2)) * (E3 ^ 3 * E12 ^ 3 * Ring.inverse (E6 ^ 3)) -
        8 * ((E2 * Ring.inverse (P * E4)) * (E6 ^ 5 * Ring.inverse (E3 ^ 2))) := by
  have ht1 : E2 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 2 * E6 ^ 3) =
      (E2 * Ring.inverse (E4 ^ 2)) * (E3 ^ 3 * E12 ^ 3 * Ring.inverse (E6 ^ 3)) := by
    rw [← ringInverse_mul_ringInverse (hu4.pow 2) (hu6.pow 3)]; ring
  have ht2 : E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4) =
      (E2 * Ring.inverse (P * E4)) * (E6 ^ 5 * Ring.inverse (E3 ^ 2)) := by
    have hd1 : IsUnit (P ^ 7 * E4) := (hu1.pow 7).mul hu4
    have hd2 : IsUnit (P * E4) := hu1.mul hu4
    have hd3 : IsUnit (E3 ^ 2) := hu3.pow 2
    calc E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 7 * E4)
        = E2 * E6 ^ 5 * Ring.inverse ((P * E4) * E3 ^ 2) :=
          mul_ringInverse_eq hd1 (hd2.mul hd3) (by
            calc E2 ^ 7 * E6 ^ 3 * (P * E4 * E3 ^ 2)
                = E2 * E6 ^ 3 * P * E4 * ((E2 ^ 3) ^ 2 * E3 ^ 2) := by ring
              _ = E2 * E6 ^ 3 * P * E4 * (E6 ^ 2 * (P ^ 3) ^ 2) := by rw [← hE6, hE3]
              _ = E2 * E6 ^ 5 * (P ^ 7 * E4) := by ring)
      _ = (E2 * Ring.inverse (P * E4)) * (E6 ^ 5 * Ring.inverse (E3 ^ 2)) := by
          rw [← ringInverse_mul_ringInverse hd2 hd3]; ring
  rw [ht1, ht2]

/-- Factored modulo-$3$ generating function for $A(9n+8)$ in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(9n+8) q^n \equiv \frac{f_2}{f_4^2} \frac{f_3^3 f_{12}^3}{f_6^3} -
8 \frac{f_2}{f_1 f_4} \frac{f_6^5}{f_3^2} \pmod 3$. -/
theorem dissect_nine_eight_cubicPartitionAltSeries_zmod3 :
    dissect 9 8 (cubicPartitionAltSeries (ZMod 3)) =
      (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 2)) *
        (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 3 *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3)) -
      8 * ((expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          Ring.inverse (pentagonalSeries (ZMod 3) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)))) *
        (expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 5 *
          Ring.inverse (expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 2))) := by
  rw [dissect_nine_eight_cubicPartitionAltSeries_zmod3_eq]
  exact nine_eight_zmod3_algebra
    (expand_three_eq_pow_three_zmod3 (pentagonalSeries (ZMod 3)))
    (expand_three_mul_pentagonal_zmod3 (NeZero.ne 2))
    (isUnit_pentagonalSeries (ZMod 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 6))

/-- `expand 3`-factored representation of the $A(9n+8)$ generating function in `(ZMod 3)⟦X⟧`,
suitable for extracting its $q^{3n}$, $q^{3n+1}$, and $q^{3n+2}$ dissections. -/
theorem dissect_nine_eight_cubicPartitionAltSeries_zmod3_expand :
    dissect 9 8 (cubicPartitionAltSeries (ZMod 3)) =
      expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3) ^ 3 *
          expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3)) *
        expand 2 (NeZero.ne 2) (Ring.inverse (ramanujanPsi (ZMod 3))) +
      expand 3 (NeZero.ne 3) (-(8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
          Ring.inverse (pentagonalSeries (ZMod 3) ^ 2)))) *
        Ring.inverse (rescale (-1) (ramanujanPsi (ZMod 3))) := by
  have hu1 := isUnit_pentagonalSeries (ZMod 3)
  have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
  have hpsi2 : expand 2 (NeZero.ne 2) (Ring.inverse (ramanujanPsi (ZMod 3))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 2) := by
    rw [ringInverse_ramanujanPsi_eq, map_mul,
      expand_ringInverse_of_isUnit (NeZero.ne 2) (hu2.pow 2), map_pow,
      expand_mul_eq'' (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]
  rw [dissect_nine_eight_cubicPartitionAltSeries_zmod3, ← hpsi2,
    ← ringInverse_rescale_neg_one_ramanujanPsi_eq]
  simp only [map_neg, map_mul, map_pow, map_ofNat]
  rw [expand_ringInverse_of_isUnit (NeZero.ne 3) (hu2.pow 3),
    expand_ringInverse_of_isUnit (NeZero.ne 3) (hu1.pow 2),
    map_pow, map_pow,
    expand_mul_eq'' (NeZero.ne 3) (NeZero.ne 2) (NeZero.ne 6) rfl,
    expand_mul_eq'' (NeZero.ne 3) (NeZero.ne 4) (NeZero.ne 12) rfl]
  ring

/-- Vanishing of the $27n+26$ generating function in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(27n+26) q^n \equiv 0 \pmod 3$. -/
theorem dissect_twenty_seven_twenty_six_cubicPartitionAltSeries_zmod3 :
    dissect 27 26 (cubicPartitionAltSeries (ZMod 3)) = 0 := by
  have hcomp : dissect 27 26 (cubicPartitionAltSeries (ZMod 3)) =
      dissect 3 2 (dissect 9 8 (cubicPartitionAltSeries (ZMod 3))) := by
    rw [dissect_comp]
  have hpsi2 : dissect 3 2 (expand 2 (NeZero.ne 2) (Ring.inverse (ramanujanPsi (ZMod 3)))) =
      -(expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 3 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 3 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 7)) := by
    have h := dissect_three_two_expand_two_of_eq
      (eq_expand_three_dissect_add (Ring.inverse (ramanujanPsi (ZMod 3))))
    rw [h, dissect_three_one_inv_ramanujanPsi]
    have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
    simp only [map_neg, map_mul, map_pow]
    rw [expand_ringInverse_of_isUnit (NeZero.ne 2) (hu2.pow 7), map_pow,
      expand_mul_eq'' (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_mul_eq'' (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]
  rw [hcomp, dissect_nine_eight_cubicPartitionAltSeries_zmod3_expand, dissect_add,
    dissect_expand_mul (NeZero.ne 3) (by decide : 2 < 3),
    dissect_expand_mul (NeZero.ne 3) (by decide : 2 < 3),
    hpsi2, dissect_three_two_inv_rescale_neg_one_ramanujanPsi]
  set P := pentagonalSeries (ZMod 3)
  set E2 := expand 2 (NeZero.ne 2) P
  set E3 := expand 3 (NeZero.ne 3) P
  set E4 := expand 4 (NeZero.ne 4) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E12 := expand 12 (NeZero.ne 12) P
  have hE3 : E3 = P ^ 3 := expand_three_eq_pow_three_zmod3 P
  have hE6 : E6 = E2 ^ 3 := expand_three_mul_pentagonal_zmod3 (NeZero.ne 2)
  have hu1 := isUnit_pentagonalSeries (ZMod 3)
  have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
  have hu4 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4)
  have hu6 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 6)
  have ht1 : P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
      -(E2 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 7)) =
      -(P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4)) := by
    have hd1 : IsUnit (E2 ^ 3) := hu2.pow 3
    have hd2 : IsUnit (E4 ^ 7) := hu4.pow 7
    have hd3 : IsUnit (E4 ^ 4) := hu4.pow 4
    have hpos : P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
        (E2 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 7)) =
        P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4) := by
      calc P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) * (E2 ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 7))
          = (P ^ 3 * E4 ^ 3 * (E2 ^ 3 * E12 ^ 3)) *
              (Ring.inverse (E2 ^ 3) * Ring.inverse (E4 ^ 7)) := by ring
        _ = (P ^ 3 * E4 ^ 3 * (E2 ^ 3 * E12 ^ 3)) * Ring.inverse (E2 ^ 3 * E4 ^ 7) := by
            rw [ringInverse_mul_ringInverse hd1 hd2]
        _ = P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4) :=
            mul_ringInverse_eq (hd1.mul hd2) hd3 (by ring)
    rw [mul_neg, hpos]
  have ht2 : -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
      (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) =
      -(8 * (P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4))) := by
    have hd1 : IsUnit (P ^ 2) := hu1.pow 2
    have hd2 : IsUnit (P ^ 4 * E4 ^ 4 * E6 ^ 3) := ((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 3)
    have hd3 : IsUnit (E4 ^ 4) := hu4.pow 4
    have hpos : E2 ^ 5 * Ring.inverse (P ^ 2) *
        (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) =
        P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4) := by
      calc E2 ^ 5 * Ring.inverse (P ^ 2) *
              (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3))
          = (E2 ^ 5 * (E2 ^ 4 * E3 ^ 3 * E12 ^ 3)) *
              (Ring.inverse (P ^ 2) * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)) := by ring
        _ = (E2 ^ 5 * (E2 ^ 4 * E3 ^ 3 * E12 ^ 3)) *
              Ring.inverse (P ^ 2 * (P ^ 4 * E4 ^ 4 * E6 ^ 3)) := by
            rw [ringInverse_mul_ringInverse hd1 hd2]
        _ = P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4) :=
            mul_ringInverse_eq (hd1.mul hd2) hd3 (by rw [hE3, hE6]; ring)
    calc -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
            (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3))
        = -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2) *
            (E2 ^ 4 * E3 ^ 3 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 3)))) := by ring
      _ = -(8 * (P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4))) := by rw [hpos]
  rw [ht1, ht2]
  have h9 : (9 : (ZMod 3)⟦X⟧) = 0 := by
    rw [← map_ofNat C 9, show (9 : ZMod 3) = 0 from rfl, map_zero]
  calc -(P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4)) + -(8 * (P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4)))
      = -(9 * (P ^ 3 * E12 ^ 3 * Ring.inverse (E4 ^ 4))) := by ring
    _ = 0 := by rw [h9, zero_mul, neg_zero]

/-- Merca's second congruence modulo $3$: $A(27n+26) \equiv 0 \pmod 3$ for all $n \ge 0$. -/
theorem cubicPartitionAltCount_twenty_seven_mul_add_twenty_six_modEq_zero (n : ℕ) :
    cubicPartitionAltCount (27 * n + 26) ≡ 0 [ZMOD 3] := by
  rw [← zmod3_intCast_eq_iff_modEq, Int.cast_zero, ← coeff_cubicPartitionAltSeries_zmod3,
    ← coeff_dissect 27 26, dissect_twenty_seven_twenty_six_cubicPartitionAltSeries_zmod3, map_zero]

/-- Merca's two Ramanujan-like congruences modulo $3$ for $A(n)$, proved elementarily via
$3$-dissections: $A(9n+5) \equiv 0 \pmod 3$ and $A(27n+26) \equiv 0 \pmod 3$ for all $n \ge 0$. -/
theorem merca_congruences_mod_three (n : ℕ) :
    cubicPartitionAltCount (9 * n + 5) ≡ 0 [ZMOD 3] ∧
      cubicPartitionAltCount (27 * n + 26) ≡ 0 [ZMOD 3] :=
  ⟨cubicPartitionAltCount_nine_mul_add_five_modEq_zero n,
    cubicPartitionAltCount_twenty_seven_mul_add_twenty_six_modEq_zero n⟩

end MercaSecondCongruence

end Papers.arxiv_2208_11249
