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

public import PaperLib.NumberTheory.QSeries.RamanujanTheta
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2208_11249.CubicPartitions

import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Theta Quotient Representations (`gf1`), Dissection Calculus, and Mod-3 Frobenius

Formal power series proofs of the theta-quotient representation for Merca's
alternating cubic partition generating function, general $3$-dissection uniqueness and $X \mapsto
X^2$ reindexing lemmas, iterated dissection composition, and the characteristic-$3$ Frobenius
expansion identity `expand 3 f = f ^ 3` in `(ZMod 3)⟦X⟧`.

## Main declarations

* `isUnit_rescale_neg_one_ramanujanPhi`, `isUnit_rescale_neg_one_ramanujanPsi`,
  `rescale_neg_one_ramanujanPhi_mul_expand_two`,
  `rescale_neg_one_pentagonalSeries_mul_expand_one_four`,
  `rescale_neg_one_ramanujanPsi_mul_expand_two`,
  `cubicPartitionAltSeries_mul_rescale_neg_one_ramanujanPsi`,
  `cubicPartitionAltSeries_eq_pentagonalSeries_mul_inverse`,
  `cubicPartitionAltSeries_eq_phi_mul_inv_psi`: theta-quotient representation `\label{gf1}`.
* `ringInverse_rescale_neg_one_ramanujanPhi_eq`, `ringInverse_ramanujanPsi_eq`,
  `ringInverse_rescale_neg_one_ramanujanPsi_eq`: inverse theta quotient identities.
* `expand_ringInverse_of_isUnit`, `dissect_comp`, `eq_expand_three_dissect_add`,
  `dissect_three_zero_of_eq`, `dissect_three_one_of_eq`, `dissect_three_two_of_eq`,
  `dissect_three_zero_expand_two_of_eq`, `dissect_three_one_expand_two_of_eq`,
  `dissect_three_two_expand_two_of_eq`: general $3$-dissection and `expand` calculus.
* `expand_three_eq_pow_three_zmod3`, `expand_three_mul_pentagonal_zmod3`,
  `zmod3_intCast_eq_iff_modEq`: characteristic-$3$ Frobenius and congruence bridges.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249`), lines 133--148 and the $3$-dissection and
modulo-$3$ Frobenius manipulations used throughout
Sections 2 and 3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_11249

open PowerSeries
open scoped PowerSeries.WithPiTopology

section ThetaQuotients

variable (R : Type*) [CommRing R]

/-- `rescale (-1) (ramanujanPhi R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_rescale_neg_one_ramanujanPhi : IsUnit (rescale (-1) (ramanujanPhi R)) :=
  (rescale (-1)).isUnit_map (isUnit_ramanujanPhi R)

/-- `rescale (-1) (ramanujanPsi R)` is a unit in `R⟦X⟧`. -/
theorem isUnit_rescale_neg_one_ramanujanPsi : IsUnit (rescale (-1) (ramanujanPsi R)) :=
  (rescale (-1)).isUnit_map (isUnit_ramanujanPsi R)

/-- Denominator-free representation $\varphi(-q) f_2 = f_1^2$. -/
theorem rescale_neg_one_ramanujanPhi_mul_expand_two :
    rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R ^ 2 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [rescale_neg_one_ramanujanPhi_eq_tprod]
  have hsq : (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
      (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) =
      ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := by ring
  calc (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
        expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        expand 2 (NeZero.ne 2) (pentagonalSeries R)
      = (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) ^ 2 *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by ring
    _ = ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) ^ 2 := hsq
    _ = pentagonalSeries R ^ 2 := by rw [tprod_one_sub_odd_mul_expand_two]

/-- Sign-flip pentagonal identity $f_1(-q) f_1(q) f_4(q) = f_2(q)^3$. -/
theorem rescale_neg_one_pentagonalSeries_mul_expand_one_four :
    rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  calc rescale (-1) (pentagonalSeries R) * pentagonalSeries R *
        expand 4 (NeZero.ne 4) (pentagonalSeries R)
      = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          ((∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
        rw [tprod_one_add_odd_mul_expand_two, tprod_one_sub_odd_mul_expand_two]
    _ = ((∏' n : ℕ, (1 + (X : R⟦X⟧) ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 - (X : R⟦X⟧) ^ (2 * n + 1))) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
        rw [tprod_one_add_odd_mul_tprod_one_sub_odd, tprod_one_sub_four_add_two_mul_expand_four]
        ring

/-- Denominator-free representation $\psi(-q) f_2 = f_1 f_4$. -/
theorem rescale_neg_one_ramanujanPsi_mul_expand_two :
    rescale (-1) (ramanujanPsi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R) =
      pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
  have hpsi := congrArg (rescale (-1)) (pentagonalSeries_mul_ramanujanPsi (R := R))
  rw [map_mul, map_pow, rescale_expand, show (-1 : R) ^ 2 = 1 by ring, rescale_one] at hpsi
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
      rescale (-1) (pentagonalSeries R)) :=
    ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2).mul
      (isUnit_rescale_pentagonalSeries R (-1))
  refine hu.mul_right_cancel ?_
  calc (rescale (-1) (ramanujanPsi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 * rescale (-1) (pentagonalSeries R))
      = (rescale (-1) (pentagonalSeries R) * rescale (-1) (ramanujanPsi R)) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 3 := by
        rw [RingHom.id_apply] at hpsi; rw [hpsi]
    _ = (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 *
            rescale (-1) (pentagonalSeries R)) := by
        rw [← rescale_neg_one_pentagonalSeries_mul_expand_one_four]; ring

/-- Denominator-free theta-product identity:
`cubicPartitionAltSeries R * rescale (-1) (ramanujanPsi R) = rescale (-1) (ramanujanPhi R)`. -/
theorem cubicPartitionAltSeries_mul_rescale_neg_one_ramanujanPsi :
    cubicPartitionAltSeries R * rescale (-1) (ramanujanPsi R) =
      rescale (-1) (ramanujanPhi R) := by
  have hu : IsUnit (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
      expand 4 (NeZero.ne 4) (pentagonalSeries R)) :=
    (isUnit_expand_pentagonalSeries R (NeZero.ne 2)).mul
      (isUnit_expand_pentagonalSeries R (NeZero.ne 4))
  refine hu.mul_right_cancel ?_
  calc (cubicPartitionAltSeries R * rescale (-1) (ramanujanPsi R)) *
        (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          expand 4 (NeZero.ne 4) (pentagonalSeries R))
      = (cubicPartitionAltSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          (rescale (-1) (ramanujanPsi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)) := by ring
    _ = pentagonalSeries R *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
        rw [cubicPartitionAltSeries_mul_expand_four, rescale_neg_one_ramanujanPsi_mul_expand_two]
    _ = pentagonalSeries R ^ 2 * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by ring
    _ = rescale (-1) (ramanujanPhi R) *
          (expand 2 (NeZero.ne 2) (pentagonalSeries R) *
            expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
        rw [← rescale_neg_one_ramanujanPhi_mul_expand_two]; ring

/-- Pentagonal quotient representation $\sum_{n=0}^{\infty} A(n) q^n = f_1 / f_4$ over any
commutative ring `R`. -/
theorem cubicPartitionAltSeries_eq_pentagonalSeries_mul_inverse :
    cubicPartitionAltSeries R =
      pentagonalSeries R * Ring.inverse (expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  refine (isUnit_expand_pentagonalSeries R (NeZero.ne 4)).mul_right_cancel ?_
  rw [cubicPartitionAltSeries_mul_expand_four, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_expand_pentagonalSeries R (NeZero.ne 4)), mul_one]

/-- Ramanujan theta quotient representation $\sum_{n=0}^{\infty} A(n) q^n = \varphi(-q) / \psi(-q)$
over any commutative ring `R`. -/
theorem cubicPartitionAltSeries_eq_phi_mul_inv_psi :
    cubicPartitionAltSeries R =
      rescale (-1) (ramanujanPhi R) * Ring.inverse (rescale (-1) (ramanujanPsi R)) := by
  refine (isUnit_rescale_neg_one_ramanujanPsi R).mul_right_cancel ?_
  rw [cubicPartitionAltSeries_mul_rescale_neg_one_ramanujanPsi, mul_assoc,
    Ring.inverse_mul_cancel _ (isUnit_rescale_neg_one_ramanujanPsi R), mul_one]

/-- Inverse theta identity $\frac{1}{\varphi(-q)} = \frac{f_2}{f_1^2}$. -/
theorem ringInverse_rescale_neg_one_ramanujanPhi_eq :
    Ring.inverse (rescale (-1) (ramanujanPhi R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R ^ 2) := by
  have hu := (isUnit_rescale_neg_one_ramanujanPhi R).mul ((isUnit_pentagonalSeries R).pow 2)
  refine hu.mul_right_cancel ?_
  calc Ring.inverse (rescale (-1) (ramanujanPhi R)) *
        (rescale (-1) (ramanujanPhi R) * pentagonalSeries R ^ 2)
      = (Ring.inverse (rescale (-1) (ramanujanPhi R)) * rescale (-1) (ramanujanPhi R)) *
          pentagonalSeries R ^ 2 := by ring
    _ = pentagonalSeries R ^ 2 := by
        rw [Ring.inverse_mul_cancel _ (isUnit_rescale_neg_one_ramanujanPhi R), one_mul]
    _ = (rescale (-1) (ramanujanPhi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          (Ring.inverse (pentagonalSeries R ^ 2) * pentagonalSeries R ^ 2) := by
        rw [rescale_neg_one_ramanujanPhi_mul_expand_two,
          Ring.inverse_mul_cancel _ ((isUnit_pentagonalSeries R).pow 2), mul_one]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) * Ring.inverse (pentagonalSeries R ^ 2) *
          (rescale (-1) (ramanujanPhi R) * pentagonalSeries R ^ 2) := by ring

/-- Inverse theta identity $\frac{1}{\psi(q)} = \frac{f_1}{f_2^2}$. -/
theorem ringInverse_ramanujanPsi_eq :
    Ring.inverse (ramanujanPsi R) =
      pentagonalSeries R * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) := by
  have hu := (isUnit_ramanujanPsi R).mul ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2)
  refine hu.mul_right_cancel ?_
  calc Ring.inverse (ramanujanPsi R) *
        (ramanujanPsi R * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2)
      = (Ring.inverse (ramanujanPsi R) * ramanujanPsi R) *
          expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by ring
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2 := by
        rw [Ring.inverse_mul_cancel _ (isUnit_ramanujanPsi R), one_mul]
    _ = (pentagonalSeries R * ramanujanPsi R) *
          (Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) *
            expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) := by
        rw [pentagonalSeries_mul_ramanujanPsi,
          Ring.inverse_mul_cancel _ ((isUnit_expand_pentagonalSeries R (NeZero.ne 2)).pow 2),
          mul_one]
    _ = pentagonalSeries R * Ring.inverse (expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) *
          (ramanujanPsi R * expand 2 (NeZero.ne 2) (pentagonalSeries R) ^ 2) := by ring

/-- Inverse theta identity $\frac{1}{\psi(-q)} = \frac{f_2}{f_1 f_4}$. -/
theorem ringInverse_rescale_neg_one_ramanujanPsi_eq :
    Ring.inverse (rescale (-1) (ramanujanPsi R)) =
      expand 2 (NeZero.ne 2) (pentagonalSeries R) *
        Ring.inverse (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by
  have hu14 := (isUnit_pentagonalSeries R).mul (isUnit_expand_pentagonalSeries R (NeZero.ne 4))
  have hu := (isUnit_rescale_neg_one_ramanujanPsi R).mul hu14
  refine hu.mul_right_cancel ?_
  calc Ring.inverse (rescale (-1) (ramanujanPsi R)) *
        (rescale (-1) (ramanujanPsi R) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)))
      = (Ring.inverse (rescale (-1) (ramanujanPsi R)) * rescale (-1) (ramanujanPsi R)) *
          (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) := by ring
    _ = pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R) := by
        rw [Ring.inverse_mul_cancel _ (isUnit_rescale_neg_one_ramanujanPsi R), one_mul]
    _ = (rescale (-1) (ramanujanPsi R) * expand 2 (NeZero.ne 2) (pentagonalSeries R)) *
          (Ring.inverse (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
            (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R))) := by
        rw [rescale_neg_one_ramanujanPsi_mul_expand_two, Ring.inverse_mul_cancel _ hu14, mul_one]
    _ = expand 2 (NeZero.ne 2) (pentagonalSeries R) *
          Ring.inverse (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R)) *
          (rescale (-1) (ramanujanPsi R) *
            (pentagonalSeries R * expand 4 (NeZero.ne 4) (pentagonalSeries R))) := by ring

end ThetaQuotients

section DissectionCalculus

variable {R : Type*} [CommRing R]

/-- `expand m hm` commutes with `Ring.inverse` on units. -/
theorem expand_ringInverse_of_isUnit {m : ℕ} (hm : m ≠ 0) {u : R⟦X⟧} (hu : IsUnit u) :
    expand m hm (Ring.inverse u) = Ring.inverse (expand m hm u) := by
  have hu' : IsUnit (expand m hm u) := (expand m hm).isUnit_map hu
  refine hu'.mul_left_cancel ?_
  rw [Ring.mul_inverse_cancel _ hu', ← map_mul, Ring.mul_inverse_cancel _ hu, map_one]

/-- Iterated dissection composition:
`dissect m₂ r₂ (dissect m₁ r₁ f) = dissect (m₁ * m₂) (m₁ * r₂ + r₁) f`. -/
theorem dissect_comp (m₁ m₂ r₁ r₂ : ℕ) (f : R⟦X⟧) :
    dissect m₂ r₂ (dissect m₁ r₁ f) = dissect (m₁ * m₂) (m₁ * r₂ + r₁) f := by
  ext n
  rw [coeff_dissect, coeff_dissect, coeff_dissect]
  congr 1
  ring

private lemma dissect_three_X_pow_mul_expand (r s : ℕ) (hr : r < 3) (hs : s < 3) (f : R⟦X⟧) :
    dissect 3 r (X ^ s * expand 3 (NeZero.ne 3) f) = if r = s then f else 0 := by
  rw [mul_comm, dissect_expand_mul (NeZero.ne 3) hr]
  suffices hX : dissect 3 r (X ^ s : R⟦X⟧) = if r = s then 1 else 0 by
    rw [hX]; split_ifs <;> simp
  ext n
  rw [coeff_dissect, coeff_X_pow]
  split_ifs with h1 h2 h3
  · rw [coeff_one]; exact (ite_eq_left (by omega : n = 0)).symm
  · exfalso; omega
  · rw [coeff_one, ite_eq_right (by omega : n ≠ 0)]
  · simp

private lemma expand_comm {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (f : R⟦X⟧) :
    expand a ha (expand b hb f) = expand b hb (expand a ha f) := by
  ext n
  by_cases h : a * b ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [← expand_mul a ha b hb, coeff_expand_mul, mul_comm a b,
      ← expand_mul b hb a ha, coeff_expand_mul]
  · rw [← expand_mul a ha b hb, coeff_expand_of_not_dvd _ _ _ h,
      ← expand_mul b hb a ha, coeff_expand_of_not_dvd _ _ _ (by rwa [mul_comm b a])]

/-- Complete $3$-dissection identity $f(X) = f_0(X^3) + X f_1(X^3) + X^2 f_2(X^3)$. -/
theorem eq_expand_three_dissect_add (f : R⟦X⟧) :
    f = expand 3 (NeZero.ne 3) (dissect 3 0 f) + X * expand 3 (NeZero.ne 3) (dissect 3 1 f) +
      X ^ 2 * expand 3 (NeZero.ne 3) (dissect 3 2 f) := by
  have h := eq_sum_expand_dissect (NeZero.ne 3) f
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa using h

/-- Extract the $0 \bmod 3$ component from $f = g_0(X^3) + X g_1(X^3) + X^2 g_2(X^3)$. -/
theorem dissect_three_zero_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) : dissect 3 0 f = g₀ := by
  rw [heq, dissect_add, dissect_add, dissect_expand_zero]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_three_X_pow_mul_expand 0 1 (by decide) (by decide),
    dissect_three_X_pow_mul_expand 0 2 (by decide) (by decide)]
  simp

/-- Extract the $1 \bmod 3$ component from $f = g_0(X^3) + X g_1(X^3) + X^2 g_2(X^3)$. -/
theorem dissect_three_one_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) : dissect 3 1 f = g₁ := by
  rw [heq, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide)]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_three_X_pow_mul_expand 1 1 (by decide) (by decide),
    dissect_three_X_pow_mul_expand 1 2 (by decide) (by decide)]
  simp

/-- Extract the $2 \bmod 3$ component from $f = g_0(X^3) + X g_1(X^3) + X^2 g_2(X^3)$. -/
theorem dissect_three_two_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) : dissect 3 2 f = g₂ := by
  rw [heq, dissect_add, dissect_add,
    dissect_expand_of_pos_of_lt (NeZero.ne 3) (by decide) (by decide)]
  nth_rw 1 [← pow_one (X : R⟦X⟧)]
  rw [dissect_three_X_pow_mul_expand 2 1 (by decide) (by decide),
    dissect_three_X_pow_mul_expand 2 2 (by decide) (by decide)]
  simp

private lemma expand_two_three_dissect {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    expand 2 (NeZero.ne 2) f =
      expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) g₀) +
        X * expand 3 (NeZero.ne 3) (X * expand 2 (NeZero.ne 2) g₂) +
        X ^ 2 * expand 3 (NeZero.ne 3) (expand 2 (NeZero.ne 2) g₁) := by
  rw [heq, map_add, map_add, map_mul, map_mul, map_pow, expand_X,
    expand_comm (NeZero.ne 2) (NeZero.ne 3) g₀,
    expand_comm (NeZero.ne 2) (NeZero.ne 3) g₁,
    expand_comm (NeZero.ne 2) (NeZero.ne 3) g₂,
    map_mul, expand_X, show ((X : R⟦X⟧) ^ 2) ^ 2 = X * X ^ 3 from by ring]
  ring

/-- Extract the $0 \bmod 3$ component of $f(X^2)$ from a $3$-dissection of $f$. -/
theorem dissect_three_zero_expand_two_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 0 (expand 2 (NeZero.ne 2) f) = expand 2 (NeZero.ne 2) g₀ :=
  dissect_three_zero_of_eq (expand_two_three_dissect heq)

/-- Extract the $1 \bmod 3$ component of $f(X^2)$ from a $3$-dissection of $f$. -/
theorem dissect_three_one_expand_two_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 1 (expand 2 (NeZero.ne 2) f) = X * expand 2 (NeZero.ne 2) g₂ :=
  dissect_three_one_of_eq (expand_two_three_dissect heq)

/-- Extract the $2 \bmod 3$ component of $f(X^2)$ from a $3$-dissection of $f$. -/
theorem dissect_three_two_expand_two_of_eq {f g₀ g₁ g₂ : R⟦X⟧}
    (heq : f = expand 3 (NeZero.ne 3) g₀ + X * expand 3 (NeZero.ne 3) g₁ +
      X ^ 2 * expand 3 (NeZero.ne 3) g₂) :
    dissect 3 2 (expand 2 (NeZero.ne 2) f) = expand 2 (NeZero.ne 2) g₁ :=
  dissect_three_two_of_eq (expand_two_three_dissect heq)

end DissectionCalculus

section ZModThreeFrobenius

/-- Characteristic-$3$ Frobenius expansion identity `expand 3 f = f ^ 3` in `(ZMod 3)⟦X⟧`. -/
theorem expand_three_eq_pow_three_zmod3 (f : (ZMod 3)⟦X⟧) :
    expand 3 (NeZero.ne 3) f = f ^ 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  simpa [ZMod.card] using FiniteField.PowerSeries.expand_card_pow_apply (K := ZMod 3) 1 f

/-- Characteristic-$3$ pentagonal Frobenius identity $f_{3m} = f_m^3$ in `(ZMod 3)⟦X⟧`. -/
theorem expand_three_mul_pentagonal_zmod3 {m : ℕ} (hm : m ≠ 0) :
    expand (3 * m) (mul_ne_zero (NeZero.ne 3) hm) (pentagonalSeries (ZMod 3)) =
      expand m hm (pentagonalSeries (ZMod 3)) ^ 3 := by
  rw [expand_mul 3 (NeZero.ne 3) m hm, expand_three_eq_pow_three_zmod3]

/-- Bridge between equality in `ZMod 3` and integer congruence modulo `3`. -/
theorem zmod3_intCast_eq_iff_modEq (a b : ℤ) :
    (a : ZMod 3) = (b : ZMod 3) ↔ a ≡ b [ZMOD 3] :=
  ZMod.intCast_eq_intCast_iff a b 3

end ZModThreeFrobenius

end Papers.arxiv_2208_11249
