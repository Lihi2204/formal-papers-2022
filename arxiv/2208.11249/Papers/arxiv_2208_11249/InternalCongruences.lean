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

public import Papers.arxiv_2208_11249.JacobiQuartic
public import Papers.arxiv_2208_11249.MercaCongruences

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Internal Congruences Modulo 3 (Section 3, Part 1)

Formal proofs of Theorem 3.1 and the companion internal congruence
$A(27n+17) \equiv -A(3n+2) \pmod 3$, proved via $3$-dissections and Jacobi's quartic identity
(`jacobi_quartic_pentagonal` from `JacobiQuartic`).

## Main declarations

* `dissect_twenty_seven_eight_cubicPartitionAltSeries_zmod3`,
  `dissect_three_one_cubicPartitionAltSeries`,
  `dissect_three_one_cubicPartitionAltSeries_zmod3`,
  `dissect_twenty_seven_eight_eq_dissect_three_one_zmod3`,
  `cubicPartitionAltCount_twenty_seven_mul_add_eight_modEq`: Theorem 3.1,
  $A(27n+8) \equiv A(3n+1) \pmod 3$.
* `dissect_twenty_seven_seventeen_cubicPartitionAltSeries_zmod3`,
  `dissect_twenty_seven_seventeen_eq_neg_dissect_three_two_zmod3`,
  `cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq`: companion internal congruence
  $A(27n+17) \equiv -A(3n+2) \pmod 3$ used to prove Theorems 3.2 and 3.3.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249`), Theorem 3.1
(`\label{m4}`, lines 254--288, including `\label{eq2.3}`), together with the companion internal
congruence $A(27n+17) \equiv -A(3n+2) \pmod 3$ repairing the induction steps of Theorems 3.2 and
3.3 (see `README.md#formalization-notes`).

## Formalization Notes

See `README.md#formalization-notes` regarding the proof steps of Theorems 3.2 and 3.3.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries

section AlgebraHelpers

private lemma mul_ringInverse_eq' {R : Type*} [CommRing R] {a b c d : R}
    (hb : IsUnit b) (hd : IsUnit d) (h : a * d = c * b) :
    a * Ring.inverse b = c * Ring.inverse d := by
  refine (hb.mul hd).mul_right_cancel ?_
  calc a * Ring.inverse b * (b * d)
      = a * d * (Ring.inverse b * b) := by ring
    _ = a * d := by rw [Ring.inverse_mul_cancel _ hb, mul_one]
    _ = c * b := h
    _ = c * b * (Ring.inverse d * d) := by rw [Ring.inverse_mul_cancel _ hd, mul_one]
    _ = c * Ring.inverse d * (b * d) := by ring

private lemma ringInverse_mul_ringInverse' {R : Type*} [CommRing R] {a b : R}
    (ha : IsUnit a) (hb : IsUnit b) :
    Ring.inverse a * Ring.inverse b = Ring.inverse (a * b) := by
  refine (ha.mul hb).mul_right_cancel ?_
  calc Ring.inverse a * Ring.inverse b * (a * b)
      = (Ring.inverse a * a) * (Ring.inverse b * b) := by ring
    _ = 1 := by rw [Ring.inverse_mul_cancel _ ha, Ring.inverse_mul_cancel _ hb, mul_one]
    _ = Ring.inverse (a * b) * (a * b) := (Ring.inverse_mul_cancel _ (ha.mul hb)).symm

private lemma expand_mul_eq3 {R : Type*} [CommRing R] {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b = c) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand c hc f := by
  subst h; exact (expand_mul a ha b hb f).symm

private lemma dissect_three_one_mul_of_two_eq_zero {R : Type*} [CommRing R] {f g : R⟦X⟧}
    (hf2 : dissect 3 2 f = 0) :
    dissect 3 1 (f * g) = dissect 3 0 f * dissect 3 1 g + dissect 3 1 f * dissect 3 0 g := by
  apply dissect_three_one_of_eq (g₀ := dissect 3 0 f * dissect 3 0 g +
      X * (dissect 3 1 f * dissect 3 2 g))
    (g₂ := dissect 3 0 f * dissect 3 2 g + dissect 3 1 f * dissect 3 1 g)
  have hf := eq_expand_three_dissect_add f
  rw [hf2, map_zero, mul_zero, add_zero] at hf
  have hg := eq_expand_three_dissect_add g
  conv_lhs => rw [hf, hg]
  simp only [map_add, map_mul, expand_X]
  ring

private lemma coeff_cubicPartitionAltSeries_zmod3' (n : ℕ) :
    coeff n (cubicPartitionAltSeries (ZMod 3)) = (cubicPartitionAltCount n : ZMod 3) := by
  rw [coeff_cubicPartitionAltSeries]

end AlgebraHelpers

section TheoremThreeOne

private lemma twenty_seven_eight_zmod3_algebra {P E2 E3 E4 E6 E12 : (ZMod 3)⟦X⟧}
    (hu1 : IsUnit P) (hu2 : IsUnit E2) (hu3 : IsUnit E3) (hu4 : IsUnit E4) (hu12 : IsUnit E12) :
    P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (E4 ^ 6)) +
      -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
        (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) =
      P ^ 3 * E6 ^ 3 * Ring.inverse (E2 * E4 ^ 3) -
        2 * (E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) := by
  have ht1 : P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (E4 ^ 6)) =
      P ^ 3 * E6 ^ 3 * Ring.inverse (E2 * E4 ^ 3) := by
    have hd1 : IsUnit (E2 ^ 3) := hu2.pow 3
    have hd2 : IsUnit (E4 ^ 6) := hu4.pow 6
    have hd3 : IsUnit (E2 * E4 ^ 3) := hu2.mul (hu4.pow 3)
    calc P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (E4 ^ 6))
        = (P ^ 3 * E4 ^ 3 * (E2 ^ 2 * E6 ^ 3)) *
            (Ring.inverse (E2 ^ 3) * Ring.inverse (E4 ^ 6)) := by ring
      _ = (P ^ 3 * E4 ^ 3 * (E2 ^ 2 * E6 ^ 3)) * Ring.inverse (E2 ^ 3 * E4 ^ 6) := by
          rw [ringInverse_mul_ringInverse' hd1 hd2]
      _ = P ^ 3 * E6 ^ 3 * Ring.inverse (E2 * E4 ^ 3) :=
          mul_ringInverse_eq' (hd1.mul hd2) hd3 (by ring)
  have ht2 : -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
      (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) =
      -(2 * (E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3))) := by
    have hd1 : IsUnit (P ^ 2) := hu1.pow 2
    have hd2 : IsUnit (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3) :=
      (((hu1.pow 2).mul (hu3.pow 3)).mul (hu4.pow 2)).mul (hu12.pow 3)
    have hd3 : IsUnit (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3) :=
      (((hu1.pow 4).mul (hu3.pow 3)).mul (hu4.pow 2)).mul (hu12.pow 3)
    have hpos : E2 ^ 5 * Ring.inverse (P ^ 2) *
        (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) =
        E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3) := by
      calc E2 ^ 5 * Ring.inverse (P ^ 2) *
              (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3))
          = (E2 ^ 5 * E6 ^ 9) *
              (Ring.inverse (P ^ 2) * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) := by ring
        _ = (E2 ^ 5 * E6 ^ 9) *
              Ring.inverse (P ^ 2 * (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) := by
            rw [ringInverse_mul_ringInverse' hd1 hd2]
        _ = E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3) :=
            mul_ringInverse_eq' (hd1.mul hd2) hd3 (by ring)
    have h82 : (8 : (ZMod 3)⟦X⟧) = 2 := by
      rw [← map_ofNat C 8, ← map_ofNat C 2, show (8 : ZMod 3) = 2 from rfl]
    calc -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
            (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3))
        = -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2) *
            (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)))) := by ring
      _ = -(2 * (E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3))) := by
          rw [hpos, h82]
  rw [ht1, ht2, sub_eq_add_neg]

/-- Generating function for $A(27n+8)$ in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(27n+8) q^n \equiv \frac{f_1^3 f_6^3}{f_2 f_4^3} -
2 \frac{f_2^5 f_6^9}{f_1^4 f_3^3 f_4^2 f_{12}^3} \pmod 3$. -/
theorem dissect_twenty_seven_eight_cubicPartitionAltSeries_zmod3 :
    dissect 27 8 (cubicPartitionAltSeries (ZMod 3)) =
      pentagonalSeries (ZMod 3) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 3) -
        2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 9 *
          Ring.inverse (pentagonalSeries (ZMod 3) ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 3 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 3)) := by
  have hcomp : dissect 27 8 (cubicPartitionAltSeries (ZMod 3)) =
      dissect 3 0 (dissect 9 8 (cubicPartitionAltSeries (ZMod 3))) := by
    rw [dissect_comp]
  have hpsi0 : dissect 3 0 (expand 2 (NeZero.ne 2) (Ring.inverse (ramanujanPsi (ZMod 3)))) =
      expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 2 *
        expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 6) := by
    have h := dissect_three_zero_expand_two_of_eq
      (eq_expand_three_dissect_add (Ring.inverse (ramanujanPsi (ZMod 3))))
    rw [h, dissect_three_zero_inv_ramanujanPsi]
    have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
    simp only [map_mul, map_pow]
    rw [expand_ringInverse_of_isUnit (NeZero.ne 2) (hu2.pow 6), map_pow,
      expand_mul_eq3 (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl,
      expand_mul_eq3 (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl]
  rw [hcomp, dissect_nine_eight_cubicPartitionAltSeries_zmod3_expand, dissect_add,
    dissect_expand_mul (NeZero.ne 3) (by decide : 0 < 3),
    dissect_expand_mul (NeZero.ne 3) (by decide : 0 < 3),
    hpsi0, dissect_three_zero_inv_rescale_neg_one_ramanujanPsi]
  exact twenty_seven_eight_zmod3_algebra
    (isUnit_pentagonalSeries (ZMod 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 12))

private lemma exact_three_one_algebra {R : Type*} [CommRing R] {P E2 E3 E4 E6 E12 : R}
    (hu1 : IsUnit P) (hu2 : IsUnit E2) (hu3 : IsUnit E3) (hu4 : IsUnit E4) (hu6 : IsUnit E6)
    (hu12 : IsUnit E12) :
    E3 ^ 2 * Ring.inverse E6 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) +
      -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3))) *
        (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) =
      E2 ^ 2 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (P ^ 3 * E4 ^ 3) -
        2 * (E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3)) := by
  have ht1 : E3 ^ 2 * Ring.inverse E6 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
      E2 ^ 2 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (P ^ 3 * E4 ^ 3) := by
    have hd1 : IsUnit (P ^ 3 * E4 ^ 3) := (hu1.pow 3).mul (hu4.pow 3)
    calc E3 ^ 2 * Ring.inverse E6 * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3))
        = (E3 ^ 2 * (E2 ^ 2 * E6 ^ 3)) * (Ring.inverse E6 * Ring.inverse (P ^ 3 * E4 ^ 3)) := by
            ring
      _ = (E3 ^ 2 * (E2 ^ 2 * E6 ^ 3)) * Ring.inverse (E6 * (P ^ 3 * E4 ^ 3)) := by
          rw [ringInverse_mul_ringInverse' hu6 hd1]
      _ = E2 ^ 2 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (P ^ 3 * E4 ^ 3) :=
          mul_ringInverse_eq' (hu6.mul hd1) hd1 (by ring)
  have ht2 : -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3))) *
      (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) =
      -(2 * (E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3))) := by
    have hd1 : IsUnit (E2 * E3) := hu2.mul hu3
    have hd2 : IsUnit (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3) :=
      (((hu1.pow 2).mul (hu3.pow 3)).mul (hu4.pow 2)).mul (hu12.pow 3)
    have hd3 : IsUnit (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3) :=
      ((((hu1.mul hu2).mul (hu3.pow 4)).mul (hu4.pow 2)).mul (hu12.pow 3))
    have hpos : P * E6 ^ 2 * Ring.inverse (E2 * E3) *
        (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) =
        E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3) := by
      calc P * E6 ^ 2 * Ring.inverse (E2 * E3) *
              (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3))
          = (P * E6 ^ 2 * E6 ^ 9) *
              (Ring.inverse (E2 * E3) * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) := by ring
        _ = (P * E6 ^ 2 * E6 ^ 9) *
              Ring.inverse ((E2 * E3) * (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) := by
            rw [ringInverse_mul_ringInverse' hd1 hd2]
        _ = E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3) :=
            mul_ringInverse_eq' (hd1.mul hd2) hd3 (by ring)
    calc -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3))) *
            (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3))
        = -(2 * (P * E6 ^ 2 * Ring.inverse (E2 * E3) *
            (E6 ^ 9 * Ring.inverse (P ^ 2 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)))) := by ring
      _ = -(2 * (E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3))) := by rw [hpos]
  rw [ht1, ht2, sub_eq_add_neg]

/-- Exact generating function for $A(3n+1)$ over any commutative ring `R`:
$\sum_{n=0}^{\infty} A(3n+1) q^n = \frac{f_2^2 f_3^2 f_6^2}{f_1^3 f_4^3} -
2 \frac{f_6^{11}}{f_1 f_2 f_3^4 f_4^2 f_{12}^3}$. -/
theorem dissect_three_one_cubicPartitionAltSeries (R : Type*) [CommRing R] :
    dissect 3 1 (cubicPartitionAltSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 2 *
          expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 2 *
          Ring.inverse (pentagonalSeries R ^ 3 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 3) -
        2 * (expand 6 (NeZero.ne 6) (pentagonalSeries R) ^ 11 *
          Ring.inverse (pentagonalSeries R *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 3 (NeZero.ne 3) (pentagonalSeries R) ^ 4 *
            expand 4 (NeZero.ne 4) (pentagonalSeries R) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries R) ^ 3)) := by
  rw [cubicPartitionAltSeries_eq_phi_mul_inv_psi,
    dissect_three_one_mul_of_two_eq_zero (dissect_three_two_rescale_neg_one_ramanujanPhi R),
    dissect_three_zero_rescale_neg_one_ramanujanPhi,
    dissect_three_one_rescale_neg_one_ramanujanPhi,
    dissect_three_zero_inv_rescale_neg_one_ramanujanPsi,
    dissect_three_one_inv_rescale_neg_one_ramanujanPsi]
  exact exact_three_one_algebra
    (isUnit_pentagonalSeries R)
    (isUnit_expand_pentagonalSeries R (NeZero.ne 2))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 3))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 6))
    (isUnit_expand_pentagonalSeries R (NeZero.ne 12))

private lemma three_one_zmod3_algebra {R : Type*} [CommRing R] {P E2 E3 E4 E6 E12 : R}
    (hE3 : E3 = P ^ 3) (hE6 : E6 = E2 ^ 3)
    (hu1 : IsUnit P) (hu2 : IsUnit E2) (hu3 : IsUnit E3) (hu4 : IsUnit E4) (hu12 : IsUnit E12) :
    E2 ^ 2 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (P ^ 3 * E4 ^ 3) -
        2 * (E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3)) =
      P ^ 3 * E6 ^ 3 * Ring.inverse (E2 * E4 ^ 3) -
        2 * (E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3)) := by
  have ht1 : E2 ^ 2 * E3 ^ 2 * E6 ^ 2 * Ring.inverse (P ^ 3 * E4 ^ 3) =
      P ^ 3 * E6 ^ 3 * Ring.inverse (E2 * E4 ^ 3) :=
    mul_ringInverse_eq' ((hu1.pow 3).mul (hu4.pow 3)) (hu2.mul (hu4.pow 3)) (by
      rw [hE3, hE6]; ring)
  have ht2 : E6 ^ 11 * Ring.inverse (P * E2 * E3 ^ 4 * E4 ^ 2 * E12 ^ 3) =
      E2 ^ 5 * E6 ^ 9 * Ring.inverse (P ^ 4 * E3 ^ 3 * E4 ^ 2 * E12 ^ 3) :=
    mul_ringInverse_eq'
      ((((hu1.mul hu2).mul (hu3.pow 4)).mul (hu4.pow 2)).mul (hu12.pow 3))
      ((((hu1.pow 4).mul (hu3.pow 3)).mul (hu4.pow 2)).mul (hu12.pow 3))
      (by rw [hE3, hE6]; ring)
  rw [ht1, ht2]

/-- Modulo-$3$ generating function for $A(3n+1)$ in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(3n+1) q^n \equiv \frac{f_1^3 f_6^3}{f_2 f_4^3} -
2 \frac{f_2^5 f_6^9}{f_1^4 f_3^3 f_4^2 f_{12}^3} \pmod 3$. -/
theorem dissect_three_one_cubicPartitionAltSeries_zmod3 :
    dissect 3 1 (cubicPartitionAltSeries (ZMod 3)) =
      pentagonalSeries (ZMod 3) ^ 3 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 3) -
        2 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 5 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 9 *
          Ring.inverse (pentagonalSeries (ZMod 3) ^ 4 *
            expand 3 (NeZero.ne 3) (pentagonalSeries (ZMod 3)) ^ 3 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 2 *
            expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 3)) := by
  rw [dissect_three_one_cubicPartitionAltSeries]
  exact three_one_zmod3_algebra
    (expand_three_eq_pow_three_zmod3 (pentagonalSeries (ZMod 3)))
    (expand_three_mul_pentagonal_zmod3 (NeZero.ne 2))
    (isUnit_pentagonalSeries (ZMod 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4))
    (isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 12))

/-- Generating-function equality in `(ZMod 3)⟦X⟧`:
$\sum_{n=0}^{\infty} A(27n+8) q^n \equiv \sum_{n=0}^{\infty} A(3n+1) q^n \pmod 3$. -/
theorem dissect_twenty_seven_eight_eq_dissect_three_one_zmod3 :
    dissect 27 8 (cubicPartitionAltSeries (ZMod 3)) =
      dissect 3 1 (cubicPartitionAltSeries (ZMod 3)) := by
  rw [dissect_twenty_seven_eight_cubicPartitionAltSeries_zmod3,
    dissect_three_one_cubicPartitionAltSeries_zmod3]

/-- Internal congruence modulo $3$ for Merca's alternating cubic partition function:
$A(27n+8) \equiv A(3n+1) \pmod 3$ for all $n \ge 0$. -/
theorem cubicPartitionAltCount_twenty_seven_mul_add_eight_modEq (n : ℕ) :
    cubicPartitionAltCount (27 * n + 8) ≡ cubicPartitionAltCount (3 * n + 1) [ZMOD 3] := by
  rw [← zmod3_intCast_eq_iff_modEq, ← coeff_cubicPartitionAltSeries_zmod3',
    ← coeff_cubicPartitionAltSeries_zmod3', ← coeff_dissect 27 8, ← coeff_dissect 3 1,
    dissect_twenty_seven_eight_eq_dissect_three_one_zmod3]

end TheoremThreeOne

section CompanionInternalCongruence

/-- Generating function for $A(27n+17)$ modulo $3$:
$\sum_{n=0}^{\infty} A(27n+17) q^n \equiv q \frac{f_1^3 f_2 f_{12}^6}{f_4^5 f_6^3} -
8 \frac{f_2^7 f_6^3}{f_1^5 f_4^3} \pmod 3$. -/
theorem dissect_twenty_seven_seventeen_cubicPartitionAltSeries_zmod3 :
    dissect 27 17 (cubicPartitionAltSeries (ZMod 3)) =
      X * (pentagonalSeries (ZMod 3) ^ 3 *
          expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) *
          expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 6 *
          Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 5 *
            expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3)) -
        8 * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 7 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3 *
          Ring.inverse (pentagonalSeries (ZMod 3) ^ 5 *
            expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 3)) := by
  have hcomp : dissect 27 17 (cubicPartitionAltSeries (ZMod 3)) =
      dissect 3 1 (dissect 9 8 (cubicPartitionAltSeries (ZMod 3))) := by
    rw [dissect_comp]
  have hpsi1 : dissect 3 1 (expand 2 (NeZero.ne 2) (Ring.inverse (ramanujanPsi (ZMod 3)))) =
      X * (expand 2 (NeZero.ne 2) (pentagonalSeries (ZMod 3)) ^ 4 *
        expand 12 (NeZero.ne 12) (pentagonalSeries (ZMod 3)) ^ 6 *
        Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries (ZMod 3)) ^ 8 *
          expand 6 (NeZero.ne 6) (pentagonalSeries (ZMod 3)) ^ 3)) := by
    have h := dissect_three_one_expand_two_of_eq
      (eq_expand_three_dissect_add (Ring.inverse (ramanujanPsi (ZMod 3))))
    rw [h, dissect_three_two_inv_ramanujanPsi]
    have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
    have hu3 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3)
    simp only [map_mul, map_pow]
    rw [expand_ringInverse_of_isUnit (NeZero.ne 2) ((hu2.pow 8).mul (hu3.pow 3)),
      map_mul, map_pow, map_pow,
      expand_mul_eq3 (NeZero.ne 2) (NeZero.ne 6) (NeZero.ne 12) rfl,
      expand_mul_eq3 (NeZero.ne 2) (NeZero.ne 2) (NeZero.ne 4) rfl,
      expand_mul_eq3 (NeZero.ne 2) (NeZero.ne 3) (NeZero.ne 6) rfl]
  rw [hcomp, dissect_nine_eight_cubicPartitionAltSeries_zmod3_expand, dissect_add,
    dissect_expand_mul (NeZero.ne 3) (by decide : 1 < 3),
    dissect_expand_mul (NeZero.ne 3) (by decide : 1 < 3),
    hpsi1, dissect_three_one_inv_rescale_neg_one_ramanujanPsi]
  set P := pentagonalSeries (ZMod 3)
  set E2 := expand 2 (NeZero.ne 2) P
  set E4 := expand 4 (NeZero.ne 4) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E12 := expand 12 (NeZero.ne 12) P
  have hu1 := isUnit_pentagonalSeries (ZMod 3)
  have hu2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
  have hu4 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4)
  have hu6 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 6)
  have ht1 : P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
      (X * (E2 ^ 4 * E12 ^ 6 * Ring.inverse (E4 ^ 8 * E6 ^ 3))) =
      X * (P ^ 3 * E2 * E12 ^ 6 * Ring.inverse (E4 ^ 5 * E6 ^ 3)) := by
    have hd1 : IsUnit (E2 ^ 3) := hu2.pow 3
    have hd2 : IsUnit (E4 ^ 8 * E6 ^ 3) := (hu4.pow 8).mul (hu6.pow 3)
    have hd3 : IsUnit (E4 ^ 5 * E6 ^ 3) := (hu4.pow 5).mul (hu6.pow 3)
    have hpos : P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
        (E2 ^ 4 * E12 ^ 6 * Ring.inverse (E4 ^ 8 * E6 ^ 3)) =
        P ^ 3 * E2 * E12 ^ 6 * Ring.inverse (E4 ^ 5 * E6 ^ 3) := by
      calc P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
              (E2 ^ 4 * E12 ^ 6 * Ring.inverse (E4 ^ 8 * E6 ^ 3))
          = (P ^ 3 * E4 ^ 3 * (E2 ^ 4 * E12 ^ 6)) *
              (Ring.inverse (E2 ^ 3) * Ring.inverse (E4 ^ 8 * E6 ^ 3)) := by ring
        _ = (P ^ 3 * E4 ^ 3 * (E2 ^ 4 * E12 ^ 6)) *
              Ring.inverse (E2 ^ 3 * (E4 ^ 8 * E6 ^ 3)) := by
            rw [ringInverse_mul_ringInverse' hd1 hd2]
        _ = P ^ 3 * E2 * E12 ^ 6 * Ring.inverse (E4 ^ 5 * E6 ^ 3) :=
            mul_ringInverse_eq' (hd1.mul hd2) hd3 (by ring)
    calc P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
            (X * (E2 ^ 4 * E12 ^ 6 * Ring.inverse (E4 ^ 8 * E6 ^ 3)))
        = X * (P ^ 3 * E4 ^ 3 * Ring.inverse (E2 ^ 3) *
            (E2 ^ 4 * E12 ^ 6 * Ring.inverse (E4 ^ 8 * E6 ^ 3))) := by ring
      _ = X * (P ^ 3 * E2 * E12 ^ 6 * Ring.inverse (E4 ^ 5 * E6 ^ 3)) := by rw [hpos]
  have ht2 : -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
      (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
      -(8 * (E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 5 * E4 ^ 3))) := by
    have hd1 : IsUnit (P ^ 2) := hu1.pow 2
    have hd2 : IsUnit (P ^ 3 * E4 ^ 3) := (hu1.pow 3).mul (hu4.pow 3)
    have hd3 : IsUnit (P ^ 5 * E4 ^ 3) := (hu1.pow 5).mul (hu4.pow 3)
    have hpos : E2 ^ 5 * Ring.inverse (P ^ 2) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)) =
        E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 5 * E4 ^ 3) := by
      calc E2 ^ 5 * Ring.inverse (P ^ 2) * (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3))
          = (E2 ^ 5 * (E2 ^ 2 * E6 ^ 3)) *
              (Ring.inverse (P ^ 2) * Ring.inverse (P ^ 3 * E4 ^ 3)) := by ring
        _ = (E2 ^ 5 * (E2 ^ 2 * E6 ^ 3)) * Ring.inverse (P ^ 2 * (P ^ 3 * E4 ^ 3)) := by
            rw [ringInverse_mul_ringInverse' hd1 hd2]
        _ = E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 5 * E4 ^ 3) :=
            mul_ringInverse_eq' (hd1.mul hd2) hd3 (by ring)
    calc -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2))) *
            (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3))
        = -(8 * (E2 ^ 5 * Ring.inverse (P ^ 2) *
            (E2 ^ 2 * E6 ^ 3 * Ring.inverse (P ^ 3 * E4 ^ 3)))) := by ring
      _ = -(8 * (E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 5 * E4 ^ 3))) := by rw [hpos]
  rw [ht1, ht2, sub_eq_add_neg]

/-- Companion generating-function identity modulo $3$:
$\sum_{n=0}^{\infty} A(27n+17) q^n \equiv -\sum_{n=0}^{\infty} A(3n+2) q^n \pmod 3$,
proved from Jacobi's quartic identity $f_2^{24} = f_1^{16} f_4^8 + 16 q f_1^8 f_4^{16}$. -/
theorem dissect_twenty_seven_seventeen_eq_neg_dissect_three_two_zmod3 :
    dissect 27 17 (cubicPartitionAltSeries (ZMod 3)) =
      -dissect 3 2 (cubicPartitionAltSeries (ZMod 3)) := by
  rw [eq_neg_iff_add_eq_zero, dissect_twenty_seven_seventeen_cubicPartitionAltSeries_zmod3,
    dissect_three_two_cubicPartitionAltSeries]
  set P := pentagonalSeries (ZMod 3)
  set E2 := expand 2 (NeZero.ne 2) P
  set E3 := expand 3 (NeZero.ne 3) P
  set E4 := expand 4 (NeZero.ne 4) P
  set E6 := expand 6 (NeZero.ne 6) P
  set E12 := expand 12 (NeZero.ne 12) P
  have hE3 : E3 = P ^ 3 := expand_three_eq_pow_three_zmod3 P
  have hE6 : E6 = E2 ^ 3 := expand_three_mul_pentagonal_zmod3 (NeZero.ne 2)
  have hE12 : E12 = E4 ^ 3 := expand_three_mul_pentagonal_zmod3 (NeZero.ne 4)
  have hu1 : IsUnit P := isUnit_pentagonalSeries (ZMod 3)
  have hu2 : IsUnit E2 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 2)
  have hu3 : IsUnit E3 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 3)
  have hu4 : IsUnit E4 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 4)
  have hu6 : IsUnit E6 := isUnit_expand_pentagonalSeries (ZMod 3) (NeZero.ne 6)
  have hD : IsUnit (P ^ 5 * E2 ^ 8 * E4 ^ 3) := ((hu1.pow 5).mul (hu2.pow 8)).mul (hu4.pow 3)
  have h1 : X * (P ^ 3 * E2 * E12 ^ 6 * Ring.inverse (E4 ^ 5 * E6 ^ 3)) =
      X * P ^ 8 * E4 ^ 16 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) := by
    have hq := mul_ringInverse_eq' ((hu4.pow 5).mul (hu6.pow 3)) hD (a := P ^ 3 * E2 * E12 ^ 6)
      (c := P ^ 8 * E4 ^ 16) (by rw [hE6, hE12]; ring)
    calc X * (P ^ 3 * E2 * E12 ^ 6 * Ring.inverse (E4 ^ 5 * E6 ^ 3))
        = X * (P ^ 8 * E4 ^ 16 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3)) := by rw [hq]
      _ = X * P ^ 8 * E4 ^ 16 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) := by ring
  have h2 : E2 ^ 7 * E6 ^ 3 * Ring.inverse (P ^ 5 * E4 ^ 3) =
      E2 ^ 24 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) :=
    mul_ringInverse_eq' ((hu1.pow 5).mul (hu4.pow 3)) hD (by rw [hE6]; ring)
  have h3 : E2 ^ 4 * E3 ^ 5 * E12 ^ 3 * Ring.inverse (P ^ 4 * E4 ^ 4 * E6 ^ 4) =
      P ^ 16 * E4 ^ 8 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) :=
    mul_ringInverse_eq' (((hu1.pow 4).mul (hu4.pow 4)).mul (hu6.pow 4)) hD
      (by rw [hE3, hE6, hE12]; ring)
  have h4 : E2 * E6 ^ 5 * Ring.inverse (P ^ 2 * E3 * E4 ^ 3) =
      E2 ^ 24 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) :=
    mul_ringInverse_eq' (((hu1.pow 2).mul hu3).mul (hu4.pow 3)) hD
      (by rw [hE3, hE6]; ring)
  rw [h1, h2, h3, h4]
  have hjac : E2 ^ 24 = P ^ 16 * E4 ^ 8 + 16 * X * P ^ 8 * E4 ^ 16 :=
    jacobi_quartic_pentagonal (ZMod 3)
  have hc3 : (3 : (ZMod 3)⟦X⟧) = 0 := by
    rw [← map_ofNat C 3, show (3 : ZMod 3) = 0 from rfl, map_zero]
  have hnum : X * P ^ 8 * E4 ^ 16 - 8 * E2 ^ 24 + (P ^ 16 * E4 ^ 8 - 2 * E2 ^ 24) = 0 := by
    calc X * P ^ 8 * E4 ^ 16 - 8 * E2 ^ 24 + (P ^ 16 * E4 ^ 8 - 2 * E2 ^ 24)
        = X * P ^ 8 * E4 ^ 16 + P ^ 16 * E4 ^ 8 - 10 * E2 ^ 24 := by ring
      _ = X * P ^ 8 * E4 ^ 16 + P ^ 16 * E4 ^ 8 -
            10 * (P ^ 16 * E4 ^ 8 + 16 * X * P ^ 8 * E4 ^ 16) := by rw [hjac]
      _ = -(3 * (3 * P ^ 16 * E4 ^ 8 + 53 * X * P ^ 8 * E4 ^ 16)) := by ring
      _ = 0 := by rw [hc3, zero_mul, neg_zero]
  calc X * P ^ 8 * E4 ^ 16 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) -
          8 * (E2 ^ 24 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3)) +
          (P ^ 16 * E4 ^ 8 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) -
            2 * (E2 ^ 24 * Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3)))
      = (X * P ^ 8 * E4 ^ 16 - 8 * E2 ^ 24 + (P ^ 16 * E4 ^ 8 - 2 * E2 ^ 24)) *
          Ring.inverse (P ^ 5 * E2 ^ 8 * E4 ^ 3) := by ring
    _ = 0 := by rw [hnum, zero_mul]

/-- Companion internal congruence modulo $3$:
$A(27n+17) \equiv -A(3n+2) \pmod 3$ for all $n \ge 0$. -/
theorem cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq (n : ℕ) :
    cubicPartitionAltCount (27 * n + 17) ≡ -cubicPartitionAltCount (3 * n + 2) [ZMOD 3] := by
  rw [← zmod3_intCast_eq_iff_modEq, Int.cast_neg, ← coeff_cubicPartitionAltSeries_zmod3',
    ← coeff_cubicPartitionAltSeries_zmod3', ← coeff_dissect 27 17, ← coeff_dissect 3 2,
    dissect_twenty_seven_seventeen_eq_neg_dissect_three_two_zmod3, map_neg]

end CompanionInternalCongruence

end Papers.arxiv_2208_11249
