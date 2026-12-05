module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Deepest nodes in marked
   ordered trees", arXiv:2202.05455 (v1), https://arxiv.org/abs/2202.05455. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.ImplicitTreeSeries
public import PaperLib.RingTheory.PowerSeries.Sqrt
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import TauCeti.RingTheory.PowerSeries.Order
public import TauCeti.RingTheory.PowerSeries.Substitution
public import TauCeti.RingTheory.PowerSeries.Trunc

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Univariate and Height-Bounded Generating Functions for Marked Ordered Trees

This module formalizes the univariate generating series $A(z)$, the height-bounded series $A_h(z)$,
their linear recurrence $A_h = f_h / g_h$, characteristic roots $\lambda, \mu$, and the
compositional $v$-substitution $z = \frac{v}{1 + 3v + v^2}$ from Helmut Prodinger's paper
*"Deepest nodes in marked ordered trees"* (`arXiv:2202.05455v1`, Sections 1–2).

## Main declarations

- **Univariate and height-bounded series**:
  - `Papers.arxiv_2202_05455.vSeriesOfX`: the compositional inverse series
    $v(z) \in R\llbracket z \rrbracket$ with $v(0) = 0$ and $v(z) = z(1 + 3v(z) + v(z)^2)$.
  - `Papers.arxiv_2202_05455.univariateTreeSeries`: the ordinary generating series
    $A(z) = z(1 + v(z))$ of marked ordered trees, uniquely characterized by $A(0) = 0$ and
    $A^2 - (1 - z)A + z(1 - z) = 0$, with closed form
    $A(z) = \frac{1 - z - \sqrt{1 - 6z + 5z^2}}{2}$ and initial coefficients
    $0, 1, 1, 3, 10, 36, 137, 543, 2219$.
  - `Papers.arxiv_2202_05455.heightBoundedSeries`: the height-bounded generating series $A_h(z)$
    defined recursively by $A_1(z) = z$ and $A_{h+1}(z) = -z + \frac{z(2 - z)}{1 - A_h(z)}$.
- **Linear recurrence and characteristic roots**:
  - `Papers.arxiv_2202_05455.linRecF`, `Papers.arxiv_2202_05455.linRecG`: numerator and
    denominator recurrences $f_h, g_h$ with $A_h g_h = f_h$ and
    $g_{h+2} - (1 + z) g_{h+1} + z(2 - z) g_h = 0$.
  - `Papers.arxiv_2202_05455.charPoly_factor_invertible`,
    `Papers.arxiv_2202_05455.charPoly_factor_field`: factorization of
    $Y^2 - (1 + z)Y + z(2 - z)$ via $\lambda, \mu = \frac{1 + z \pm \sqrt{1 - 6z + 5z^2}}{2}$.
- **The $v$-substitution $z = \frac{v}{1 + 3v + v^2}$**:
  - `Papers.arxiv_2202_05455.zSubV`, `Papers.arxiv_2202_05455.lambdaSubV`,
    `Papers.arxiv_2202_05455.muSubV`, `Papers.arxiv_2202_05455.qSubV`,
    `Papers.arxiv_2202_05455.deltaSubV`: rational and formal-power-series identities for
    $\lambda$, $\mu$, $q = \mu / \lambda$, $\delta$, $A(z(v)) = z(1 + v)$, $A_h(z(v))$, and
    mutual compositional inversion between `zSubV` and `vSeriesOfX`.

## Source correspondence

- Section 1 (`Introduction`) & Section 2 (`Enumeration`, first half): `vSeriesOfX`,
  `univariateTreeSeries`, `coeff_univariateTreeSeries_rat_small`, `heightBoundedSeries`,
  `X_pow_succ_dvd_univariateTreeSeries_sub_heightBoundedSeries`, `linRecF`, `linRecG`,
  `heightBoundedSeries_mul_linRecG`, `linRecG_second_order_rec`, `charPoly_factor_field`, `zSubV`,
  `heightBoundedSeries_subst_zSubV`, `zSubV_subst_vSeriesOfX`, `vSeriesOfX_subst_zSubV`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset PowerSeries

namespace Papers.arxiv_2202_05455

section Helpers

private lemma inverse_eq_of_mul_eq_one {A : Type*} [CommRing A] {u v : A} (h : u * v = 1) :
    Ring.inverse u = v := by
  have hu : IsUnit u := IsUnit.of_mul_eq_one (a := u) (b := v) h
  rw [← one_mul v, ← Ring.inverse_mul_cancel u hu, mul_assoc, h, mul_one]

private lemma isUnit_powerSeries_of_constantCoeff_eq_one {R : Type*} [CommRing R] {u : R⟦X⟧}
    (hu : PowerSeries.constantCoeff u = 1) : IsUnit u :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hu]; exact isUnit_one)

private lemma subst_inverse_of_constantCoeff_eq_one {R : Type*} [CommRing R] {a u : R⟦X⟧}
    (ha : PowerSeries.HasSubst a) (hu : PowerSeries.constantCoeff u = 1) :
    (Ring.inverse u).subst a = Ring.inverse (u.subst a) := by
  have hunit : IsUnit u := isUnit_powerSeries_of_constantCoeff_eq_one hu
  refine (inverse_eq_of_mul_eq_one ?_).symm
  rw [← PowerSeries.subst_mul ha, Ring.mul_inverse_cancel u hunit, PowerSeries.subst_one]

private lemma inverse_mul_inverse_of_isUnit {A : Type*} [CommRing A] {u v : A}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u * Ring.inverse v = Ring.inverse (u * v) := by
  refine (inverse_eq_of_mul_eq_one ?_).symm
  calc
    (u * v) * (Ring.inverse u * Ring.inverse v)
        = (u * Ring.inverse u) * (v * Ring.inverse v) := by ring
    _ = 1 * 1 := by rw [Ring.mul_inverse_cancel u hu, Ring.mul_inverse_cancel v hv]
    _ = 1 := one_mul 1

private lemma inverse_sub_inverse_of_isUnit {A : Type*} [CommRing A] {u v : A}
    (hu : IsUnit u) (hv : IsUnit v) :
    Ring.inverse u - Ring.inverse v = (v - u) * Ring.inverse u * Ring.inverse v := by
  calc
    Ring.inverse u - Ring.inverse v
        = Ring.inverse u * (v * Ring.inverse v) - (u * Ring.inverse u) * Ring.inverse v := by
          rw [Ring.mul_inverse_cancel v hv, mul_one, Ring.mul_inverse_cancel u hu, one_mul]
    _ = (v - u) * Ring.inverse u * Ring.inverse v := by ring

private lemma powerSeries_field_inverse_eq_inv {K : Type*} [Field K] {u : K⟦X⟧}
    (hu : PowerSeries.constantCoeff u ≠ 0) : Ring.inverse u = u⁻¹ :=
  inverse_eq_of_mul_eq_one (PowerSeries.mul_inv_cancel u hu)

end Helpers

/-! ### Section 1: Univariate and Height-Bounded Generating Series -/

section UnivariateAndHeightBounded

/-- The formal power series $v(z) \in R\llbracket z \rrbracket$ with $v(0) = 0$ satisfying
$v(z) = z(1 + 3v(z) + v(z)^2)$, constructed via `PowerSeries.implicitTreeSeries`. -/
noncomputable def vSeriesOfX (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.implicitTreeSeries (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)

/-- Definitional unfolding of `vSeriesOfX`. -/
theorem vSeriesOfX_def (R : Type*) [CommRing R] :
    vSeriesOfX R = PowerSeries.implicitTreeSeries (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) :=
  rfl

/-- The constant coefficient of `vSeriesOfX R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_vSeriesOfX (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (vSeriesOfX R) = 0 :=
  PowerSeries.constantCoeff_implicitTreeSeries _

/-- Functional equation $v(z) = z(1 + 3v(z) + v(z)^2)$ for `vSeriesOfX R`. -/
theorem vSeriesOfX_eq (R : Type*) [CommRing R] :
    vSeriesOfX R =
      PowerSeries.X * (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) := by
  have h := PowerSeries.implicitTreeSeries_eq_X_mul_subst
    (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧)
  have hs : PowerSeries.HasSubst (vSeriesOfX R) :=
    .of_constantCoeff_zero' (constantCoeff_vSeriesOfX R)
  rw [vSeriesOfX_def]
  nth_rw 1 [h]
  congr 1
  rw [← vSeriesOfX_def, PowerSeries.subst_add hs, PowerSeries.subst_add hs, PowerSeries.subst_one,
    PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
    show (3 : R⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.subst_C]
  rfl

/-- Uniqueness of the zero-constant-term solution to $v = z(1 + 3v + v^2)$. -/
theorem eq_vSeriesOfX_of_eq {R : Type*} [CommRing R] {V : R⟦X⟧}
    (hV0 : PowerSeries.constantCoeff V = 0)
    (hV : V = PowerSeries.X * (1 + 3 * V + V ^ 2)) :
    V = vSeriesOfX R := by
  rw [vSeriesOfX_def, PowerSeries.eq_implicitTreeSeries_iff]
  refine ⟨hV0, ?_⟩
  have hs : PowerSeries.HasSubst V := .of_constantCoeff_zero' hV0
  rw [PowerSeries.subst_add hs, PowerSeries.subst_add hs, PowerSeries.subst_one,
    PowerSeries.subst_mul hs, PowerSeries.subst_pow hs, PowerSeries.subst_X hs,
    show (3 : R⟦X⟧) = PowerSeries.C 3 from rfl, PowerSeries.subst_C]
  exact hV

/-- Closed form $2 z v(z) = 1 - 3z - \sqrt{1 - 6z + 5z^2}$ whenever `2` is invertible in `R`. -/
theorem two_mul_X_mul_vSeriesOfX_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * PowerSeries.X * vSeriesOfX R =
      1 - 3 * PowerSeries.X -
        PowerSeries.posSqrt (1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2) := by
  have hsq : (1 - 3 * PowerSeries.X - 2 * PowerSeries.X * vSeriesOfX R) ^ 2 =
      1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2 := by
    have hv := vSeriesOfX_eq R
    linear_combination -4 * PowerSeries.X * hv
  have h0 : PowerSeries.constantCoeff
      (1 - 3 * PowerSeries.X - 2 * PowerSeries.X * vSeriesOfX R) = 1 := by
    simp
  have hpos := PowerSeries.eq_posSqrt_of_sq_eq h0 hsq
  linear_combination -hpos

/-- The ordinary generating series $A(z) = \sum_{n \ge 1} a_n z^n \in R\llbracket z \rrbracket$
of marked ordered trees, defined as $z(1 + v(z))$. -/
noncomputable def univariateTreeSeries (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * (1 + vSeriesOfX R)

/-- Definitional unfolding of `univariateTreeSeries`. -/
theorem univariateTreeSeries_def (R : Type*) [CommRing R] :
    univariateTreeSeries R = PowerSeries.X * (1 + vSeriesOfX R) :=
  rfl

/-- The constant coefficient of `univariateTreeSeries R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_univariateTreeSeries (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (univariateTreeSeries R) = 0 := by
  simp [univariateTreeSeries_def]

/-- Quadratic functional equation $A^2 - (1 - z)A + z(1 - z) = 0$ satisfied by
`univariateTreeSeries R`. -/
theorem univariateTreeSeries_sq_eq (R : Type*) [CommRing R] :
    univariateTreeSeries R ^ 2 - (1 - PowerSeries.X) * univariateTreeSeries R +
      PowerSeries.X * (1 - PowerSeries.X) = 0 := by
  have hv := vSeriesOfX_eq R
  rw [univariateTreeSeries_def]
  linear_combination -PowerSeries.X * hv

/-- Multiplicative form $(1 - A)A = z + z(A - z)$ of the symbolic equation for marked ordered
trees. -/
theorem one_sub_univariateTreeSeries_mul_eq (R : Type*) [CommRing R] :
    (1 - univariateTreeSeries R) * univariateTreeSeries R =
      PowerSeries.X + PowerSeries.X * (univariateTreeSeries R - PowerSeries.X) := by
  linear_combination -univariateTreeSeries_sq_eq R

/-- Rational-inverse form $A = -z + \frac{z(2 - z)}{1 - A}$ of the symbolic equation for
marked ordered trees. -/
theorem univariateTreeSeries_eq_neg_X_add_inv (R : Type*) [CommRing R] :
    univariateTreeSeries R =
      -PowerSeries.X +
        PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - univariateTreeSeries R) := by
  have hu : IsUnit (1 - univariateTreeSeries R) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hmul : (-PowerSeries.X * (1 - univariateTreeSeries R) +
      PowerSeries.X * (2 - PowerSeries.X)) =
      univariateTreeSeries R * (1 - univariateTreeSeries R) := by
    linear_combination univariateTreeSeries_sq_eq R
  calc
    univariateTreeSeries R
        = univariateTreeSeries R * (1 - univariateTreeSeries R) *
            Ring.inverse (1 - univariateTreeSeries R) := by
          rw [mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
    _ = (-PowerSeries.X * (1 - univariateTreeSeries R) + PowerSeries.X * (2 - PowerSeries.X)) *
          Ring.inverse (1 - univariateTreeSeries R) := by rw [hmul]
    _ = -PowerSeries.X * ((1 - univariateTreeSeries R) *
          Ring.inverse (1 - univariateTreeSeries R)) +
          PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - univariateTreeSeries R) := by
          ring
    _ = -PowerSeries.X +
          PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - univariateTreeSeries R) := by
          rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- General uniqueness for the quadratic tree equation $Y^2 - (1 - z)Y + z(1 - z) = 0$ when
`constantCoeff z = 0` and `constantCoeff Y = 0`. -/
theorem eq_of_treeQuad_eq {A : Type*} [CommRing A] {z Y₁ Y₂ : A⟦X⟧}
    (hz : PowerSeries.constantCoeff z = 0)
    (hY₁0 : PowerSeries.constantCoeff Y₁ = 0)
    (hY₂0 : PowerSeries.constantCoeff Y₂ = 0)
    (hY₁ : Y₁ ^ 2 - (1 - z) * Y₁ + z * (1 - z) = 0)
    (hY₂ : Y₂ ^ 2 - (1 - z) * Y₂ + z * (1 - z) = 0) :
    Y₁ = Y₂ := by
  have hdiff : Y₁ - Y₂ = (Y₁ + Y₂ + z) * (Y₁ - Y₂) := by
    linear_combination -(hY₁ - hY₂)
  have hg0 : PowerSeries.constantCoeff (Y₁ + Y₂ + z) = 0 := by
    simp [hY₁0, hY₂0, hz]
  exact sub_eq_zero.mp (PowerSeries.eq_zero_of_self_eq_mul_self hg0 hdiff)

/-- Any series $A \in R\llbracket z \rrbracket$ with $A(0) = 0$ and
$A^2 - (1 - z)A + z(1 - z) = 0$ equals `univariateTreeSeries R`. -/
theorem eq_univariateTreeSeries_of_sq_eq {R : Type*} [CommRing R] {A : R⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hA : A ^ 2 - (1 - PowerSeries.X) * A + PowerSeries.X * (1 - PowerSeries.X) = 0) :
    A = univariateTreeSeries R :=
  eq_of_treeQuad_eq PowerSeries.constantCoeff_X hA0 (constantCoeff_univariateTreeSeries R)
    hA (univariateTreeSeries_sq_eq R)

/-- Existence and uniqueness of the zero-constant-term solution to
$A^2 - (1 - z)A + z(1 - z) = 0$. -/
theorem existsUnique_univariateTreeSeries (R : Type*) [CommRing R] :
    ∃! A : R⟦X⟧, PowerSeries.constantCoeff A = 0 ∧
      A ^ 2 - (1 - PowerSeries.X) * A + PowerSeries.X * (1 - PowerSeries.X) = 0 :=
  ⟨univariateTreeSeries R,
    ⟨constantCoeff_univariateTreeSeries R, univariateTreeSeries_sq_eq R⟩,
    fun _ ⟨h0, hsq⟩ ↦ eq_univariateTreeSeries_of_sq_eq h0 hsq⟩

/-- Any series $A \in R\llbracket z \rrbracket$ with $A(0) = 0$ and $(1 - A)A = z + z(A - z)$
equals `univariateTreeSeries R`. -/
theorem eq_univariateTreeSeries_of_mul_eq {R : Type*} [CommRing R] {A : R⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hA : (1 - A) * A = PowerSeries.X + PowerSeries.X * (A - PowerSeries.X)) :
    A = univariateTreeSeries R :=
  eq_univariateTreeSeries_of_sq_eq hA0 (by linear_combination -hA)

/-- Any series $A \in R\llbracket z \rrbracket$ with $A(0) = 0$ and
$A = -z + z(2 - z)\mathrm{Ring.inverse}(1 - A)$ equals `univariateTreeSeries R`. -/
theorem eq_univariateTreeSeries_of_inv_eq {R : Type*} [CommRing R] {A : R⟦X⟧}
    (hA0 : PowerSeries.constantCoeff A = 0)
    (hA : A = -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - A)) :
    A = univariateTreeSeries R := by
  have hu : IsUnit (1 - A) := isUnit_powerSeries_of_constantCoeff_eq_one (by simp [hA0])
  have hmul : A * (1 - A) =
      (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) * Ring.inverse (1 - A)) * (1 - A) :=
    congrArg (· * (1 - A)) hA
  rw [add_mul, mul_assoc _ (Ring.inverse (1 - A)), Ring.inverse_mul_cancel _ hu, mul_one] at hmul
  exact eq_univariateTreeSeries_of_sq_eq hA0 (by linear_combination -hmul)

/-- Closed form $2A(z) = 1 - z - \sqrt{1 - 6z + 5z^2}$ over any commutative ring where `2` is
invertible. -/
theorem two_mul_univariateTreeSeries_eq (R : Type*) [CommRing R] [Invertible (2 : R)] :
    2 * univariateTreeSeries R =
      1 - PowerSeries.X - PowerSeries.posSqrt (1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2) := by
  rw [univariateTreeSeries_def]
  linear_combination two_mul_X_mul_vSeriesOfX_eq R

/-- Closed form $A(z) = \frac{1 - z - \sqrt{1 - 6z + 5z^2}}{2}$ over any field of characteristic
zero. -/
theorem univariateTreeSeries_eq_div_two (K : Type*) [Field K] [CharZero K] :
    univariateTreeSeries K =
      (1 - PowerSeries.X -
        PowerSeries.posSqrt (1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2)) *
        (2 : K⟦X⟧)⁻¹ := by
  have hmul : (2 : K⟦X⟧)⁻¹ * (2 : K⟦X⟧) = 1 := by
    refine PowerSeries.inv_mul_cancel (2 : K⟦X⟧) ?_
    rw [show (2 : K⟦X⟧) = PowerSeries.C 2 from rfl, PowerSeries.constantCoeff_C]
    exact two_ne_zero
  calc
    univariateTreeSeries K
        = 1 * univariateTreeSeries K := (one_mul _).symm
    _ = ((2 : K⟦X⟧)⁻¹ * (2 : K⟦X⟧)) * univariateTreeSeries K := by rw [hmul]
    _ = (2 : K⟦X⟧)⁻¹ * (2 * univariateTreeSeries K) := mul_assoc _ _ _
    _ = (2 : K⟦X⟧)⁻¹ * (1 - PowerSeries.X -
          PowerSeries.posSqrt (1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2)) := by
        rw [two_mul_univariateTreeSeries_eq K]
    _ = (1 - PowerSeries.X -
          PowerSeries.posSqrt (1 - 6 * PowerSeries.X + 5 * PowerSeries.X ^ 2)) *
          (2 : K⟦X⟧)⁻¹ := mul_comm _ _

private lemma coeff_univariateTreeSeries_two (R : Type*) [CommRing R] :
    PowerSeries.coeff 2 (univariateTreeSeries R) = 1 := by
  have hrec : univariateTreeSeries R =
      PowerSeries.X - PowerSeries.X ^ 2 +
        PowerSeries.X * univariateTreeSeries R + univariateTreeSeries R ^ 2 := by
    linear_combination -univariateTreeSeries_sq_eq R
  have hc := congrArg (PowerSeries.coeff 2) hrec
  have hX : PowerSeries.coeff 2 (PowerSeries.X : R⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X]; simp
  have hX2 : PowerSeries.coeff 2 ((PowerSeries.X : R⟦X⟧) ^ 2) = 1 := by
    rw [PowerSeries.coeff_X_pow]; simp
  have hXA : PowerSeries.coeff 2 (PowerSeries.X * univariateTreeSeries R) = 1 := by
    rw [PowerSeries.coeff_succ_X_mul, univariateTreeSeries_def, PowerSeries.coeff_succ_X_mul]
    simp
  have hA2 : PowerSeries.coeff 2 (univariateTreeSeries R ^ 2) = 1 := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have c0 : PowerSeries.coeff 0 (univariateTreeSeries R) = 0 :=
      by rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_univariateTreeSeries]
    have c1 : PowerSeries.coeff 1 (univariateTreeSeries R) = 1 := by
      rw [univariateTreeSeries_def, PowerSeries.coeff_succ_X_mul]
      simp
    simp [c0, c1]
  rw [map_add, map_add, map_sub, hX, hX2, hXA, hA2] at hc
  simpa using hc

private lemma coeff_univariateTreeSeries_add_three (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff (n + 3) (univariateTreeSeries R) =
      PowerSeries.coeff (n + 2) (univariateTreeSeries R) +
        ∑ i ∈ Finset.Ico 1 (n + 3),
          PowerSeries.coeff i (univariateTreeSeries R) *
            PowerSeries.coeff (n + 3 - i) (univariateTreeSeries R) := by
  have hrec : univariateTreeSeries R =
      PowerSeries.X - PowerSeries.X ^ 2 +
        PowerSeries.X * univariateTreeSeries R + univariateTreeSeries R ^ 2 := by
    linear_combination -univariateTreeSeries_sq_eq R
  have hc := congrArg (PowerSeries.coeff (n + 3)) hrec
  have hX : PowerSeries.coeff (n + 3) (PowerSeries.X : R⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_X, ite_eq_right (by omega)]
  have hX2 : PowerSeries.coeff (n + 3) ((PowerSeries.X : R⟦X⟧) ^ 2) = 0 := by
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by omega)]
  have hXA : PowerSeries.coeff (n + 3) (PowerSeries.X * univariateTreeSeries R) =
      PowerSeries.coeff (n + 2) (univariateTreeSeries R) :=
    PowerSeries.coeff_succ_X_mul _ _
  have hA2 : PowerSeries.coeff (n + 3) (univariateTreeSeries R ^ 2) =
      ∑ i ∈ Finset.Ico 1 (n + 3),
        PowerSeries.coeff i (univariateTreeSeries R) *
          PowerSeries.coeff (n + 3 - i) (univariateTreeSeries R) := by
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_univariateTreeSeries, mul_zero, add_zero, ← Nat.Ico_zero_eq_range,
      Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos (n + 2)), Nat.sub_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_univariateTreeSeries,
      zero_mul, zero_add]
  rw [map_add, map_add, map_sub, hX, hX2, sub_zero, zero_add, hXA, hA2] at hc
  exact hc

/-- Exact Taylor coefficients $[z^n] A(z)$ for $n = 0, \dots, 8$:
$0, 1, 1, 3, 10, 36, 137, 543, 2219$ (OEIS A002212 shifted). -/
theorem coeff_univariateTreeSeries_rat_small :
    PowerSeries.coeff 0 (univariateTreeSeries ℚ) = 0 ∧
    PowerSeries.coeff 1 (univariateTreeSeries ℚ) = 1 ∧
    PowerSeries.coeff 2 (univariateTreeSeries ℚ) = 1 ∧
    PowerSeries.coeff 3 (univariateTreeSeries ℚ) = 3 ∧
    PowerSeries.coeff 4 (univariateTreeSeries ℚ) = 10 ∧
    PowerSeries.coeff 5 (univariateTreeSeries ℚ) = 36 ∧
    PowerSeries.coeff 6 (univariateTreeSeries ℚ) = 137 ∧
    PowerSeries.coeff 7 (univariateTreeSeries ℚ) = 543 ∧
    PowerSeries.coeff 8 (univariateTreeSeries ℚ) = 2219 := by
  have c0 : PowerSeries.coeff 0 (univariateTreeSeries ℚ) = 0 := by
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have c1 : PowerSeries.coeff 1 (univariateTreeSeries ℚ) = 1 := by
    simp [univariateTreeSeries_def, PowerSeries.coeff_succ_X_mul]
  have c2 : PowerSeries.coeff 2 (univariateTreeSeries ℚ) = 1 :=
    coeff_univariateTreeSeries_two ℚ
  have c3 : PowerSeries.coeff 3 (univariateTreeSeries ℚ) = 3 := by
    rw [coeff_univariateTreeSeries_add_three ℚ 0, Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [c1, c2]; norm_num
  have c4 : PowerSeries.coeff 4 (univariateTreeSeries ℚ) = 10 := by
    rw [coeff_univariateTreeSeries_add_three ℚ 1, Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [c1, c2, c3]; norm_num
  have c5 : PowerSeries.coeff 5 (univariateTreeSeries ℚ) = 36 := by
    rw [coeff_univariateTreeSeries_add_three ℚ 2, Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [c1, c2, c3, c4]; norm_num
  have c6 : PowerSeries.coeff 6 (univariateTreeSeries ℚ) = 137 := by
    rw [coeff_univariateTreeSeries_add_three ℚ 3, Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [c1, c2, c3, c4, c5]; norm_num
  have c7 : PowerSeries.coeff 7 (univariateTreeSeries ℚ) = 543 := by
    rw [coeff_univariateTreeSeries_add_three ℚ 4, Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [c1, c2, c3, c4, c5, c6]; norm_num
  have c8 : PowerSeries.coeff 8 (univariateTreeSeries ℚ) = 2219 := by
    rw [coeff_univariateTreeSeries_add_three ℚ 5, Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [c1, c2, c3, c4, c5, c6, c7]; norm_num
  exact ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8⟩

/-- The height-bounded generating series $A_h(z) \in R\llbracket z \rrbracket$ for marked ordered
trees of height at most $h$ (with $A_0 = 0$, $A_1 = z$, and
$A_{h+1} = -z + z(2 - z)\mathrm{Ring.inverse}(1 - A_h)$ for $h \ge 1$). -/
noncomputable def heightBoundedSeries (R : Type*) [CommRing R] : ℕ → R⟦X⟧
  | 0 => 0
  | 1 => PowerSeries.X
  | h + 2 => -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
      Ring.inverse (1 - heightBoundedSeries R (h + 1))

/-- Height-`0` base value `heightBoundedSeries R 0 = 0`. -/
@[simp]
theorem heightBoundedSeries_zero (R : Type*) [CommRing R] :
    heightBoundedSeries R 0 = 0 :=
  rfl

/-- Height-`1` base value `heightBoundedSeries R 1 = X`. -/
@[simp]
theorem heightBoundedSeries_one (R : Type*) [CommRing R] :
    heightBoundedSeries R 1 = PowerSeries.X :=
  rfl

/-- Recurrence step for `heightBoundedSeries R (h + 2)`. -/
theorem heightBoundedSeries_succ_succ (R : Type*) [CommRing R] (h : ℕ) :
    heightBoundedSeries R (h + 2) =
      -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
        Ring.inverse (1 - heightBoundedSeries R (h + 1)) :=
  rfl

/-- Recurrence step for `heightBoundedSeries R (h + 1)` whenever `1 ≤ h`. -/
theorem heightBoundedSeries_succ_of_one_le (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    heightBoundedSeries R (h + 1) =
      -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
        Ring.inverse (1 - heightBoundedSeries R h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  exact heightBoundedSeries_succ_succ R k

/-- Every height-bounded series `heightBoundedSeries R h` has zero constant coefficient. -/
@[simp, grind =]
theorem constantCoeff_heightBoundedSeries (R : Type*) [CommRing R] (h : ℕ) :
    PowerSeries.constantCoeff (heightBoundedSeries R h) = 0 := by
  induction h with
  | zero => simp
  | succ h ih =>
    rcases h with _ | h
    · simp
    · rw [heightBoundedSeries_succ_succ]
      simp

/-- Uniqueness of the height-bounded recurrence for $h \ge 1$. -/
theorem eq_heightBoundedSeries_of_rec {R : Type*} [CommRing R] {B : ℕ → R⟦X⟧}
    (hB1 : B 1 = PowerSeries.X)
    (hBrec : ∀ h : ℕ, 1 ≤ h → B (h + 1) = -PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
      Ring.inverse (1 - B h))
    {h : ℕ} (hh : 1 ≤ h) :
    B h = heightBoundedSeries R h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · simp [hB1]
    · have hh1 : 1 ≤ h + 1 := by omega
      rw [hBrec (h + 1) hh1, heightBoundedSeries_succ_of_one_le R hh1, ih hh1]

/-- For every $h \ge 1$, $z^{h+1} \mid (A(z) - A_h(z))$, so $A_h(z)$ agrees with $A(z)$ up to
degree $h$. -/
theorem X_pow_succ_dvd_univariateTreeSeries_sub_heightBoundedSeries (R : Type*) [CommRing R]
    {h : ℕ} (hh : 1 ≤ h) :
    (PowerSeries.X : R⟦X⟧) ^ (h + 1) ∣
      univariateTreeSeries R - heightBoundedSeries R h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · have hsub : univariateTreeSeries R - heightBoundedSeries R 1 =
          PowerSeries.X ^ 2 * (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) := by
        rw [heightBoundedSeries_one, univariateTreeSeries_def]
        calc
          PowerSeries.X * (1 + vSeriesOfX R) - PowerSeries.X
              = PowerSeries.X * vSeriesOfX R := by ring
          _ = PowerSeries.X * (PowerSeries.X * (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2)) := by
              conv_lhs => rhs; rw [vSeriesOfX_eq]
          _ = PowerSeries.X ^ 2 * (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) := by ring
      exact ⟨1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2, hsub⟩
    · have hh1 : 1 ≤ h + 1 := by omega
      have huA : IsUnit (1 - univariateTreeSeries R) :=
        isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
      have huAh : IsUnit (1 - heightBoundedSeries R (h + 1)) :=
        isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
      have hsub : univariateTreeSeries R - heightBoundedSeries R (h + 2) =
          PowerSeries.X * ((2 - PowerSeries.X) *
            Ring.inverse (1 - univariateTreeSeries R) *
            Ring.inverse (1 - heightBoundedSeries R (h + 1))) *
            (univariateTreeSeries R - heightBoundedSeries R (h + 1)) := by
        have hinv := inverse_sub_inverse_of_isUnit huA huAh
        rw [show (1 - heightBoundedSeries R (h + 1)) - (1 - univariateTreeSeries R) =
          univariateTreeSeries R - heightBoundedSeries R (h + 1) by ring] at hinv
        calc
          univariateTreeSeries R - heightBoundedSeries R (h + 2)
              = (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
                    Ring.inverse (1 - univariateTreeSeries R)) -
                  (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
                    Ring.inverse (1 - heightBoundedSeries R (h + 1))) := by
                  conv_lhs =>
                    rw [univariateTreeSeries_eq_neg_X_add_inv, heightBoundedSeries_succ_succ R h]
          _ = PowerSeries.X * (2 - PowerSeries.X) *
                (Ring.inverse (1 - univariateTreeSeries R) -
                  Ring.inverse (1 - heightBoundedSeries R (h + 1))) := by ring
          _ = PowerSeries.X * (2 - PowerSeries.X) *
                ((univariateTreeSeries R - heightBoundedSeries R (h + 1)) *
                  Ring.inverse (1 - univariateTreeSeries R) *
                  Ring.inverse (1 - heightBoundedSeries R (h + 1))) := by rw [hinv]
          _ = PowerSeries.X * ((2 - PowerSeries.X) *
                Ring.inverse (1 - univariateTreeSeries R) *
                Ring.inverse (1 - heightBoundedSeries R (h + 1))) *
                (univariateTreeSeries R - heightBoundedSeries R (h + 1)) := by ring
      rw [hsub, pow_succ']
      exact mul_dvd_mul (dvd_mul_right _ _) (ih hh1)

end UnivariateAndHeightBounded

/-! ### Section 2: Linear Recurrence and Characteristic Roots -/

section LinearRecurrence

mutual
/-- Numerator sequence $f_h$ defined by $f_1 = z$ and $f_{h+1} = z f_h + z(1 - z) g_h$
for $h \ge 1$. -/
def linRecF {A : Type*} [CommRing A] (z : A) : ℕ → A
  | 0 => 0
  | 1 => z
  | h + 2 => z * linRecF z (h + 1) + z * (1 - z) * linRecG z (h + 1)

/-- Denominator sequence $g_h$ defined by $g_1 = 1$ and $g_{h+1} = g_h - f_h$ for $h \ge 1$. -/
def linRecG {A : Type*} [CommRing A] (z : A) : ℕ → A
  | 0 => 1
  | 1 => 1
  | h + 2 => linRecG z (h + 1) - linRecF z (h + 1)
end

/-- Base value `linRecF z 0 = 0`. -/
@[simp]
theorem linRecF_zero {A : Type*} [CommRing A] (z : A) : linRecF z 0 = 0 :=
  rfl

/-- Base value `linRecG z 0 = 1`. -/
@[simp]
theorem linRecG_zero {A : Type*} [CommRing A] (z : A) : linRecG z 0 = 1 :=
  rfl

/-- Base value `linRecF z 1 = z`. -/
@[simp]
theorem linRecF_one {A : Type*} [CommRing A] (z : A) : linRecF z 1 = z :=
  rfl

/-- Base value `linRecG z 1 = 1`. -/
@[simp]
theorem linRecG_one {A : Type*} [CommRing A] (z : A) : linRecG z 1 = 1 :=
  rfl

/-- Value `linRecF z 2 = z`. -/
@[simp]
theorem linRecF_two {A : Type*} [CommRing A] (z : A) : linRecF z 2 = z := by
  change z * z + z * (1 - z) * 1 = z
  ring

/-- Value `linRecG z 2 = 1 - z`. -/
@[simp]
theorem linRecG_two {A : Type*} [CommRing A] (z : A) : linRecG z 2 = 1 - z :=
  rfl

/-- Recurrence step for `linRecF z (h + 1)` when `1 ≤ h`. -/
theorem linRecF_succ_of_one_le {A : Type*} [CommRing A] (z : A) {h : ℕ} (hh : 1 ≤ h) :
    linRecF z (h + 1) = z * linRecF z h + z * (1 - z) * linRecG z h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rfl

/-- Recurrence step for `linRecG z (h + 1)` when `1 ≤ h`. -/
theorem linRecG_succ_of_one_le {A : Type*} [CommRing A] (z : A) {h : ℕ} (hh : 1 ≤ h) :
    linRecG z (h + 1) = linRecG z h - linRecF z h := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
  rfl

/-- For `z = X` in `R⟦X⟧`, `linRecF X h` has constant coefficient `0` and `linRecG X h` has
constant coefficient `1` for every `h ≥ 1`. -/
theorem constantCoeff_linRecFG_X (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    PowerSeries.constantCoeff (linRecF (PowerSeries.X : R⟦X⟧) h) = 0 ∧
      PowerSeries.constantCoeff (linRecG (PowerSeries.X : R⟦X⟧) h) = 1 := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · simp
    · have hh1 : 1 ≤ h + 1 := by omega
      obtain ⟨ihF, ihG⟩ := ih hh1
      rw [linRecF_succ_of_one_le _ hh1, linRecG_succ_of_one_le _ hh1]
      exact ⟨by simp [ihF], by simp [ihF, ihG]⟩

/-- Fundamental fraction identity $A_h(z) \cdot g_h(z) = f_h(z)$ in $R\llbracket z \rrbracket$
for all $h \ge 1$. -/
theorem heightBoundedSeries_mul_linRecG (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    heightBoundedSeries R h * linRecG PowerSeries.X h = linRecF PowerSeries.X h := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · simp
    · have hh1 : 1 ≤ h + 1 := by omega
      have ih' := ih hh1
      have hu : IsUnit (1 - heightBoundedSeries R (h + 1)) :=
        isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
      have hg : linRecG (PowerSeries.X : R⟦X⟧) (h + 2) =
          (1 - heightBoundedSeries R (h + 1)) * linRecG PowerSeries.X (h + 1) := by
        rw [linRecG_succ_of_one_le _ hh1, ← ih']
        ring
      rw [heightBoundedSeries_succ_succ R h, linRecF_succ_of_one_le _ hh1, hg]
      calc
        (-PowerSeries.X + PowerSeries.X * (2 - PowerSeries.X) *
            Ring.inverse (1 - heightBoundedSeries R (h + 1))) *
          ((1 - heightBoundedSeries R (h + 1)) * linRecG PowerSeries.X (h + 1))
            = -PowerSeries.X * (1 - heightBoundedSeries R (h + 1)) *
                linRecG PowerSeries.X (h + 1) +
                PowerSeries.X * (2 - PowerSeries.X) *
                  (Ring.inverse (1 - heightBoundedSeries R (h + 1)) *
                    (1 - heightBoundedSeries R (h + 1))) *
                  linRecG PowerSeries.X (h + 1) := by ring
        _ = -PowerSeries.X * (1 - heightBoundedSeries R (h + 1)) *
              linRecG PowerSeries.X (h + 1) +
              PowerSeries.X * (2 - PowerSeries.X) * linRecG PowerSeries.X (h + 1) := by
            rw [Ring.inverse_mul_cancel _ hu, mul_one]
        _ = PowerSeries.X * (heightBoundedSeries R (h + 1) * linRecG PowerSeries.X (h + 1)) +
              PowerSeries.X * (1 - PowerSeries.X) * linRecG PowerSeries.X (h + 1) := by ring
        _ = PowerSeries.X * linRecF PowerSeries.X (h + 1) +
              PowerSeries.X * (1 - PowerSeries.X) * linRecG PowerSeries.X (h + 1) := by rw [ih']

/-- Second-order linear recurrence $g_{h+2} - (1 + z) g_{h+1} + z(2 - z) g_h = 0$ for all
$h \ge 1$. -/
theorem linRecG_second_order_rec {A : Type*} [CommRing A] (z : A) {h : ℕ} (hh : 1 ≤ h) :
    linRecG z (h + 2) - (1 + z) * linRecG z (h + 1) + z * (2 - z) * linRecG z h = 0 := by
  have hh1 : 1 ≤ h + 1 := by omega
  rw [linRecG_succ_of_one_le z hh1, linRecF_succ_of_one_le z hh, linRecG_succ_of_one_le z hh]
  ring

/-- Characteristic polynomial factorization $(Y - \lambda)(Y - \mu) = Y^2 - (1 + z)Y + z(2 - z)$
over any commutative ring where `2` is invertible. -/
theorem charPoly_factor_invertible {A : Type*} [CommRing A] [Invertible (2 : A)] {z s : A}
    (hs : s ^ 2 = 1 - 6 * z + 5 * z ^ 2) (Y : A) :
    (Y - (1 + z + s) * ⅟(2 : A)) * (Y - (1 + z - s) * ⅟(2 : A)) =
      Y ^ 2 - (1 + z) * Y + z * (2 - z) := by
  have h2 : (2 : A) * ⅟(2 : A) = 1 := mul_invOf_self 2
  have h4 : (4 : A) * ⅟(2 : A) ^ 2 = 1 := by
    calc
      (4 : A) * ⅟(2 : A) ^ 2 = (2 * ⅟(2 : A)) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [h2]
      _ = 1 := one_pow 2
  calc
    (Y - (1 + z + s) * ⅟(2 : A)) * (Y - (1 + z - s) * ⅟(2 : A))
        = Y ^ 2 - (1 + z) * ((2 : A) * ⅟(2 : A)) * Y +
            ((1 + z) ^ 2 - s ^ 2) * ⅟(2 : A) ^ 2 := by ring
    _ = Y ^ 2 - (1 + z) * Y + ((1 + z) ^ 2 - (1 - 6 * z + 5 * z ^ 2)) * ⅟(2 : A) ^ 2 := by
        rw [h2, mul_one, hs]
    _ = Y ^ 2 - (1 + z) * Y + z * (2 - z) * ((4 : A) * ⅟(2 : A) ^ 2) := by ring
    _ = Y ^ 2 - (1 + z) * Y + z * (2 - z) := by rw [h4, mul_one]

/-- Characteristic polynomial factorization $(Y - \lambda)(Y - \mu) = Y^2 - (1 + z)Y + z(2 - z)$
over any field where `2 ≠ 0`. -/
theorem charPoly_factor_field {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {z s : K}
    (hs : s ^ 2 = 1 - 6 * z + 5 * z ^ 2) (Y : K) :
    (Y - (1 + z + s) / 2) * (Y - (1 + z - s) / 2) =
      Y ^ 2 - (1 + z) * Y + z * (2 - z) := by
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero h2 h2
  calc
    (Y - (1 + z + s) / 2) * (Y - (1 + z - s) / 2)
        = Y ^ 2 - (1 + z) * Y + ((1 + z) ^ 2 - s ^ 2) / 4 := by
          field_simp; ring
    _ = Y ^ 2 - (1 + z) * Y + ((1 + z) ^ 2 - (1 - 6 * z + 5 * z ^ 2)) / 4 := by rw [hs]
    _ = Y ^ 2 - (1 + z) * Y + z * (2 - z) := by
          field_simp; ring

end LinearRecurrence

/-! ### Section 3: The $v$-Substitution $z = \frac{v}{1 + 3v + v^2}$ -/

section VSubstitution

section FieldIdentities

variable {K : Type*} [Field K]

/-- Discriminant square identity $1 - 6z + 5z^2 = \left(\frac{1 - v^2}{1 + 3v + v^2}\right)^2$
under $z = \frac{v}{1 + 3v + v^2}$. -/
theorem discriminant_of_v {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    1 - 6 * z + 5 * z ^ 2 = ((1 - v ^ 2) / (1 + 3 * v + v ^ 2)) ^ 2 := by
  dsimp only
  have hv2 : (1 + 3 * v + v ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hv
  conv_rhs => rw [div_pow]
  rw [eq_div_iff hv2]
  calc
    (1 - 6 * (v / (1 + 3 * v + v ^ 2)) + 5 * (v / (1 + 3 * v + v ^ 2)) ^ 2) *
        (1 + 3 * v + v ^ 2) ^ 2
        = (1 + 3 * v + v ^ 2) ^ 2 -
            6 * (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) * (1 + 3 * v + v ^ 2) +
            5 * (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) ^ 2 := by ring
    _ = (1 + 3 * v + v ^ 2) ^ 2 - 6 * v * (1 + 3 * v + v ^ 2) + 5 * v ^ 2 := by
        rw [div_mul_cancel₀ _ hv]
    _ = (1 - v ^ 2) ^ 2 := by ring

/-- Quadratic tree equation satisfied by $A = z(1 + v)$ under $z = \frac{v}{1 + 3v + v^2}$. -/
theorem treeQuad_of_v {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    let A := z * (1 + v)
    A ^ 2 - (1 - z) * A + z * (1 - z) = 0 := by
  dsimp only
  apply mul_right_cancel₀ (pow_ne_zero 2 hv)
  rw [zero_mul]
  calc
    ((v / (1 + 3 * v + v ^ 2) * (1 + v)) ^ 2 -
        (1 - v / (1 + 3 * v + v ^ 2)) * (v / (1 + 3 * v + v ^ 2) * (1 + v)) +
        v / (1 + 3 * v + v ^ 2) * (1 - v / (1 + 3 * v + v ^ 2))) *
        (1 + 3 * v + v ^ 2) ^ 2
        = (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) ^ 2 * (1 + v) ^ 2 -
            ((1 + 3 * v + v ^ 2) - v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) *
              (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) * (1 + v) +
            (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) *
              ((1 + 3 * v + v ^ 2) - v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) := by ring
    _ = v ^ 2 * (1 + v) ^ 2 - (1 + 3 * v + v ^ 2 - v) * v * (1 + v) +
          v * (1 + 3 * v + v ^ 2 - v) := by rw [div_mul_cancel₀ _ hv]
    _ = 0 := by ring

/-- Square-root branch identity $\frac{1 - z - s}{2} = z(1 + v)$ for
$z = \frac{v}{1 + 3v + v^2}$ and $s = \frac{1 - v^2}{1 + 3v + v^2}$. -/
theorem treeSeries_of_v (h2 : (2 : K) ≠ 0) {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    let s := (1 - v ^ 2) / (1 + 3 * v + v ^ 2)
    (1 - z - s) / 2 = z * (1 + v) := by
  dsimp only
  rw [div_eq_iff h2]
  apply mul_right_cancel₀ hv
  calc
    (1 - v / (1 + 3 * v + v ^ 2) - (1 - v ^ 2) / (1 + 3 * v + v ^ 2)) * (1 + 3 * v + v ^ 2)
        = (1 + 3 * v + v ^ 2) - v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) -
            (1 - v ^ 2) / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) := by ring
    _ = (1 + 3 * v + v ^ 2) - v - (1 - v ^ 2) := by rw [div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv]
    _ = v * (1 + v) * 2 := by ring
    _ = v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) * (1 + v) * 2 := by
        rw [div_mul_cancel₀ _ hv]
    _ = v / (1 + 3 * v + v ^ 2) * (1 + v) * 2 * (1 + 3 * v + v ^ 2) := by ring

/-- Characteristic root $\lambda = \frac{1 + z + s}{2} = \frac{1 + 2v}{1 + 3v + v^2}$ under
$z = \frac{v}{1 + 3v + v^2}$ and $s = \frac{1 - v^2}{1 + 3v + v^2}$. -/
theorem charRootLambda_of_v (h2 : (2 : K) ≠ 0) {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    let s := (1 - v ^ 2) / (1 + 3 * v + v ^ 2)
    (1 + z + s) / 2 = (1 + 2 * v) / (1 + 3 * v + v ^ 2) := by
  dsimp only
  rw [div_eq_iff h2]
  apply mul_right_cancel₀ hv
  calc
    (1 + v / (1 + 3 * v + v ^ 2) + (1 - v ^ 2) / (1 + 3 * v + v ^ 2)) * (1 + 3 * v + v ^ 2)
        = (1 + 3 * v + v ^ 2) + v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) +
            (1 - v ^ 2) / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) := by ring
    _ = (1 + 3 * v + v ^ 2) + v + (1 - v ^ 2) := by rw [div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv]
    _ = (1 + 2 * v) * 2 := by ring
    _ = (1 + 2 * v) / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) * 2 := by
        rw [div_mul_cancel₀ _ hv]
    _ = (1 + 2 * v) / (1 + 3 * v + v ^ 2) * 2 * (1 + 3 * v + v ^ 2) := by ring

/-- Product form $\frac{1 + 2v}{1 + 3v + v^2} = z(2 + v^{-1})$ of $\lambda$ for $v \ne 0$. -/
theorem charRootLambda_eq_mul_of_v {v : K} (hv0 : v ≠ 0) (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    (1 + 2 * v) / (1 + 3 * v + v ^ 2) = z * (2 + v⁻¹) := by
  dsimp only
  rw [div_mul_eq_mul_div, eq_div_iff hv, div_mul_cancel₀ _ hv, mul_add, mul_inv_cancel₀ hv0]
  ring

/-- Characteristic root $\mu = \frac{1 + z - s}{2} = \frac{v(2 + v)}{1 + 3v + v^2}$ under
$z = \frac{v}{1 + 3v + v^2}$ and $s = \frac{1 - v^2}{1 + 3v + v^2}$. -/
theorem charRootMu_of_v (h2 : (2 : K) ≠ 0) {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    let s := (1 - v ^ 2) / (1 + 3 * v + v ^ 2)
    (1 + z - s) / 2 = v * (2 + v) / (1 + 3 * v + v ^ 2) := by
  dsimp only
  rw [div_eq_iff h2]
  apply mul_right_cancel₀ hv
  calc
    (1 + v / (1 + 3 * v + v ^ 2) - (1 - v ^ 2) / (1 + 3 * v + v ^ 2)) * (1 + 3 * v + v ^ 2)
        = (1 + 3 * v + v ^ 2) + v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) -
            (1 - v ^ 2) / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) := by ring
    _ = (1 + 3 * v + v ^ 2) + v - (1 - v ^ 2) := by rw [div_mul_cancel₀ _ hv, div_mul_cancel₀ _ hv]
    _ = v * (2 + v) * 2 := by ring
    _ = v * (2 + v) / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2) * 2 := by
        rw [div_mul_cancel₀ _ hv]
    _ = v * (2 + v) / (1 + 3 * v + v ^ 2) * 2 * (1 + 3 * v + v ^ 2) := by ring

/-- Product form $\frac{v(2 + v)}{1 + 3v + v^2} = z(2 + v)$ of $\mu$. -/
theorem charRootMu_eq_mul_of_v (v : K) :
    let z := v / (1 + 3 * v + v ^ 2)
    v * (2 + v) / (1 + 3 * v + v ^ 2) = z * (2 + v) := by
  dsimp only
  rw [div_mul_eq_mul_div]

/-- Ratio $q = \frac{\mu}{\lambda} = \frac{v(2 + v)}{1 + 2v}$ under
$z = \frac{v}{1 + 3v + v^2}$. -/
theorem qRatio_of_v {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    (v * (2 + v) / (1 + 3 * v + v ^ 2)) / ((1 + 2 * v) / (1 + 3 * v + v ^ 2)) =
      v * (2 + v) / (1 + 2 * v) :=
  div_div_div_cancel_right₀ hv _ _

/-- Equivalent identity $q = \frac{1 + z}{(2 - z)z}\mu - 1 = \frac{v(2 + v)}{1 + 2v}$. -/
theorem qRatio_eq_sub_one_of_v {v : K} (hv0 : v ≠ 0) (hv2 : 2 + v ≠ 0) (h2v : 1 + 2 * v ≠ 0)
    (hv : 1 + 3 * v + v ^ 2 ≠ 0) :
    let z := v / (1 + 3 * v + v ^ 2)
    let mu := v * (2 + v) / (1 + 3 * v + v ^ 2)
    (1 + z) / ((2 - z) * z) * mu - 1 = v * (2 + v) / (1 + 2 * v) := by
  dsimp only
  have h1z : 1 + v / (1 + 3 * v + v ^ 2) = (1 + 4 * v + v ^ 2) / (1 + 3 * v + v ^ 2) := by
    rw [eq_div_iff hv, add_mul, one_mul, div_mul_cancel₀ _ hv]; ring
  have h2z : 2 - v / (1 + 3 * v + v ^ 2) = (2 + v) * (1 + 2 * v) / (1 + 3 * v + v ^ 2) := by
    rw [eq_div_iff hv, sub_mul, div_mul_cancel₀ _ hv]; ring
  rw [h1z, h2z]
  calc
    (1 + 4 * v + v ^ 2) / (1 + 3 * v + v ^ 2) /
        ((2 + v) * (1 + 2 * v) / (1 + 3 * v + v ^ 2) * (v / (1 + 3 * v + v ^ 2))) *
        (v * (2 + v) / (1 + 3 * v + v ^ 2)) - 1
        = ((1 + 4 * v + v ^ 2) / (1 + 3 * v + v ^ 2) * (v * (2 + v) / (1 + 3 * v + v ^ 2))) /
            ((2 + v) * (1 + 2 * v) / (1 + 3 * v + v ^ 2) * (v / (1 + 3 * v + v ^ 2))) - 1 := by
          ring
    _ = ((1 + 4 * v + v ^ 2) * (v * (2 + v)) /
            ((1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2))) /
          (((2 + v) * (1 + 2 * v) * v) /
            ((1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2))) - 1 := by
          rw [div_mul_div_comm, div_mul_div_comm]
    _ = ((1 + 4 * v + v ^ 2) * (v * (2 + v))) / ((2 + v) * (1 + 2 * v) * v) - 1 := by
          rw [div_div_div_cancel_right₀ (mul_ne_zero hv hv)]
    _ = (1 + 4 * v + v ^ 2) / (1 + 2 * v) - 1 := by
          congr 1
          rw [show (2 + v) * (1 + 2 * v) * v = (1 + 2 * v) * (v * (2 + v)) by ring]
          exact mul_div_mul_right _ _ (mul_ne_zero hv0 hv2)
    _ = v * (2 + v) / (1 + 2 * v) := by
          rw [div_sub_one h2v]; ring_nf

private lemma heightBounded_den_step {A : Type*} [CommRing A] (v Xh Yh : A) :
    (Xh - v * Yh) * (1 + 3 * v + v ^ 2) - v * (1 + v) * (Xh - Yh) =
      (1 + 2 * v) * Xh - v * (v * (v + 2) * Yh) := by
  ring

private lemma heightBounded_num_step {A : Type*} [CommRing A] (v Xh Yh : A) :
    -v * ((1 + 2 * v) * Xh - v * (v * (v + 2) * Yh)) +
        v * (2 * (1 + 3 * v + v ^ 2) - v) * (Xh - v * Yh) =
      v * (1 + v) * ((1 + 2 * v) * Xh - v * (v + 2) * Yh) := by
  ring

/-- Closed form over a field $K$ for any sequence satisfying the height-bounded recurrence at
$z = \frac{v}{1 + 3v + v^2}$:
$A_h = z(1 + v)\frac{(1 + 2v)^{h-1} - v^h(v + 2)^{h-1}}{(1 + 2v)^{h-1} - v^{h+1}(v + 2)^{h-1}}$
for all $h \ge 1$. -/
theorem heightBounded_closedForm_field {v : K} (hv : 1 + 3 * v + v ^ 2 ≠ 0)
    (recA : ℕ → K)
    (hrec1 : recA 1 = v / (1 + 3 * v + v ^ 2))
    (hrec : ∀ k : ℕ, 1 ≤ k →
      recA (k + 1) = -(v / (1 + 3 * v + v ^ 2)) +
        (v / (1 + 3 * v + v ^ 2)) * (2 - v / (1 + 3 * v + v ^ 2)) / (1 - recA k))
    {h : ℕ} (hh : 1 ≤ h)
    (hden : ∀ k : ℕ, 1 ≤ k → k ≤ h →
      (1 + 2 * v) ^ (k - 1) - v ^ (k + 1) * (v + 2) ^ (k - 1) ≠ 0) :
    recA h =
      (v / (1 + 3 * v + v ^ 2)) * (1 + v) *
        ((1 + 2 * v) ^ (h - 1) - v ^ h * (v + 2) ^ (h - 1)) /
        ((1 + 2 * v) ^ (h - 1) - v ^ (h + 1) * (v + 2) ^ (h - 1)) := by
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · have hd1 : (1 : K) - v ^ 2 ≠ 0 := by simpa using hden 1 le_rfl le_rfl
      rw [hrec1]
      simp only [Nat.reduceSub, pow_zero, mul_one, pow_one, Nat.reduceAdd]
      rw [eq_div_iff hd1]
      calc
        v / (1 + 3 * v + v ^ 2) * (1 - v ^ 2)
            = v / (1 + 3 * v + v ^ 2) * ((1 + v) * (1 - v)) := by ring
        _ = v / (1 + 3 * v + v ^ 2) * (1 + v) * (1 - v) := by ring
    · have hh1 : 1 ≤ h + 1 := by omega
      have ih' := ih hh1 (fun k hk1 hkh ↦ hden k hk1 (by omega))
      have hdk : (1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h ≠ 0 := by
        simpa using hden (h + 1) hh1 (by omega)
      have hdk1 : (1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1) ≠ 0 := by
        simpa using hden (h + 2) (by omega) le_rfl
      have hone_sub : 1 - recA (h + 1) =
          ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) /
            ((1 + 3 * v + v ^ 2) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h)) := by
        rw [ih']
        simp only [Nat.add_sub_cancel, show h + 1 + 1 = h + 2 by omega]
        rw [eq_div_iff (mul_ne_zero hv hdk)]
        have hstep := heightBounded_den_step v ((1 + 2 * v) ^ h) (v ^ (h + 1) * (v + 2) ^ h)
        calc
          (1 - v / (1 + 3 * v + v ^ 2) * (1 + v) *
              ((1 + 2 * v) ^ h - v ^ (h + 1) * (v + 2) ^ h) /
              ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h)) *
            ((1 + 3 * v + v ^ 2) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h))
              = (1 + 3 * v + v ^ 2) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h) -
                  (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) * (1 + v) *
                    ((1 + 2 * v) ^ h - v ^ (h + 1) * (v + 2) ^ h) *
                    (((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h) /
                      ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h)) := by ring
          _ = (1 + 3 * v + v ^ 2) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h) -
                v * (1 + v) * ((1 + 2 * v) ^ h - v ^ (h + 1) * (v + 2) ^ h) * 1 := by
              rw [div_mul_cancel₀ _ hv, div_self hdk]
          _ = ((1 + 2 * v) ^ h - v * (v ^ (h + 1) * (v + 2) ^ h)) * (1 + 3 * v + v ^ 2) -
                v * (1 + v) * ((1 + 2 * v) ^ h - v ^ (h + 1) * (v + 2) ^ h) := by ring
          _ = (1 + 2 * v) * (1 + 2 * v) ^ h -
                v * (v * (v + 2) * (v ^ (h + 1) * (v + 2) ^ h)) := hstep
          _ = (1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1) := by ring
      rw [hrec (h + 1) hh1, hone_sub]
      simp only [show h + 2 - 1 = h + 1 by omega, show h + 2 + 1 = h + 3 by omega]
      have hnum := heightBounded_num_step v ((1 + 2 * v) ^ h) (v ^ (h + 1) * (v + 2) ^ h)
      have hnum' :
          -v * ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) +
            v * (2 * (1 + 3 * v + v ^ 2) - v) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h) =
          v * (1 + v) * ((1 + 2 * v) ^ (h + 1) - v ^ (h + 2) * (v + 2) ^ (h + 1)) := by
        calc
          -v * ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) +
              v * (2 * (1 + 3 * v + v ^ 2) - v) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h)
              = -v * ((1 + 2 * v) * (1 + 2 * v) ^ h -
                    v * (v * (v + 2) * (v ^ (h + 1) * (v + 2) ^ h))) +
                  v * (2 * (1 + 3 * v + v ^ 2) - v) *
                    ((1 + 2 * v) ^ h - v * (v ^ (h + 1) * (v + 2) ^ h)) := by ring
          _ = v * (1 + v) *
                ((1 + 2 * v) * (1 + 2 * v) ^ h - v * (v + 2) * (v ^ (h + 1) * (v + 2) ^ h)) :=
              hnum
          _ = v * (1 + v) * ((1 + 2 * v) ^ (h + 1) - v ^ (h + 2) * (v + 2) ^ (h + 1)) := by ring
      rw [eq_div_iff hdk1]
      apply mul_right_cancel₀ hv
      calc
        (-(v / (1 + 3 * v + v ^ 2)) +
            v / (1 + 3 * v + v ^ 2) * (2 - v / (1 + 3 * v + v ^ 2)) /
              (((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) /
                ((1 + 3 * v + v ^ 2) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h)))) *
          ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) * (1 + 3 * v + v ^ 2)
            = (-(v / (1 + 3 * v + v ^ 2)) *
                  ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) +
                v / (1 + 3 * v + v ^ 2) * (2 - v / (1 + 3 * v + v ^ 2)) *
                  ((1 + 3 * v + v ^ 2) * ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h)) /
                  ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) *
                  ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1))) *
                (1 + 3 * v + v ^ 2) := by
              rw [add_mul, div_div_eq_mul_div]
        _ = -(v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) *
                  ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) +
                (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) *
                  (2 * (1 + 3 * v + v ^ 2) - v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) *
                  ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h) := by
              rw [div_mul_cancel₀ _ hdk1]; ring
        _ = -v * ((1 + 2 * v) ^ (h + 1) - v ^ (h + 3) * (v + 2) ^ (h + 1)) +
              v * (2 * (1 + 3 * v + v ^ 2) - v) *
                ((1 + 2 * v) ^ h - v ^ (h + 2) * (v + 2) ^ h) := by
            rw [div_mul_cancel₀ _ hv]
        _ = v * (1 + v) * ((1 + 2 * v) ^ (h + 1) - v ^ (h + 2) * (v + 2) ^ (h + 1)) := hnum'
        _ = (v / (1 + 3 * v + v ^ 2) * (1 + 3 * v + v ^ 2)) * (1 + v) *
              ((1 + 2 * v) ^ (h + 1) - v ^ (h + 1 + 1) * (v + 2) ^ (h + 1)) := by
            rw [div_mul_cancel₀ _ hv, show h + 1 + 1 = h + 2 by omega]
        _ = v / (1 + 3 * v + v ^ 2) * (1 + v) *
              ((1 + 2 * v) ^ (h + 1) - v ^ (h + 1 + 1) * (v + 2) ^ (h + 1)) *
              (1 + 3 * v + v ^ 2) := by ring

end FieldIdentities

section PowerSeriesIdentities

/-- The formal power series $(1 + 3V + V^2)^{-1} \in R\llbracket V \rrbracket$,
equal to $z(V) / V$. -/
noncomputable def zDivV (R : Type*) [CommRing R] : R⟦X⟧ :=
  Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)

/-- Definitional unfolding of `zDivV`. -/
theorem zDivV_def (R : Type*) [CommRing R] :
    zDivV R = Ring.inverse (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) :=
  rfl

/-- The formal $v$-substitution $z(V) = \frac{V}{1 + 3V + V^2} \in R\llbracket V \rrbracket$. -/
noncomputable def zSubV (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * zDivV R

/-- Definitional unfolding of `zSubV`. -/
theorem zSubV_def (R : Type*) [CommRing R] :
    zSubV R = PowerSeries.X * zDivV R :=
  rfl

/-- Characteristic root series $\lambda(V) = \frac{1 + 2V}{1 + 3V + V^2}$ in `R⟦V⟧`. -/
noncomputable def lambdaSubV (R : Type*) [CommRing R] : R⟦X⟧ :=
  (1 + 2 * PowerSeries.X) * zDivV R

/-- Definitional unfolding of `lambdaSubV`. -/
theorem lambdaSubV_def (R : Type*) [CommRing R] :
    lambdaSubV R = (1 + 2 * PowerSeries.X) * zDivV R :=
  rfl

/-- Characteristic root series $\mu(V) = \frac{V(2 + V)}{1 + 3V + V^2}$ in `R⟦V⟧`. -/
noncomputable def muSubV (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * (2 + PowerSeries.X) * zDivV R

/-- Definitional unfolding of `muSubV`. -/
theorem muSubV_def (R : Type*) [CommRing R] :
    muSubV R = PowerSeries.X * (2 + PowerSeries.X) * zDivV R :=
  rfl

/-- The ratio series $q(V) = \frac{V(2 + V)}{1 + 2V} \in R\llbracket V \rrbracket$. -/
noncomputable def qSubV (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X)

/-- Definitional unfolding of `qSubV`. -/
theorem qSubV_def (R : Type*) [CommRing R] :
    qSubV R = PowerSeries.X * (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X) :=
  rfl

/-- The auxiliary series $\frac{2V + 1}{V + 2}$ in `R⟦V⟧` (when `2` is a unit). -/
noncomputable def deltaDivV (R : Type*) [CommRing R] : R⟦X⟧ :=
  (2 * PowerSeries.X + 1) * Ring.inverse (PowerSeries.X + 2)

/-- Definitional unfolding of `deltaDivV`. -/
theorem deltaDivV_def (R : Type*) [CommRing R] :
    deltaDivV R = (2 * PowerSeries.X + 1) * Ring.inverse (PowerSeries.X + 2) :=
  rfl

/-- The auxiliary series $\delta(V) = \frac{V(2V + 1)}{V + 2} \in R\llbracket V \rrbracket$. -/
noncomputable def deltaSubV (R : Type*) [CommRing R] : R⟦X⟧ :=
  PowerSeries.X * deltaDivV R

/-- Definitional unfolding of `deltaSubV`. -/
theorem deltaSubV_def (R : Type*) [CommRing R] :
    deltaSubV R = PowerSeries.X * deltaDivV R :=
  rfl

/-- Constant coefficient of `zDivV R` is `1`. -/
@[simp, grind =]
theorem constantCoeff_zDivV (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (zDivV R) = 1 := by
  have hu : IsUnit (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hc := congrArg PowerSeries.constantCoeff (Ring.mul_inverse_cancel _ hu)
  rw [map_mul, map_one] at hc
  have h1 : PowerSeries.constantCoeff (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) = 1 := by
    simp
  rw [h1, one_mul] at hc
  exact hc

/-- Constant coefficient of `zSubV R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_zSubV (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (zSubV R) = 0 := by
  simp [zSubV_def]

/-- Constant coefficient of `qSubV R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_qSubV (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (qSubV R) = 0 := by
  simp [qSubV_def]

/-- Constant coefficient of `deltaSubV R` is `0`. -/
@[simp, grind =]
theorem constantCoeff_deltaSubV (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (deltaSubV R) = 0 := by
  simp [deltaSubV_def]

/-- Cancellation `zDivV R * (1 + 3 * X + X ^ 2) = 1`. -/
theorem zDivV_mul_denom (R : Type*) [CommRing R] :
    zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_powerSeries_of_constantCoeff_eq_one (by simp))

/-- Cancellation `zSubV R * (1 + 3 * X + X ^ 2) = X`. -/
theorem zSubV_mul_denom (R : Type*) [CommRing R] :
    zSubV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) = PowerSeries.X := by
  rw [zSubV_def, mul_assoc, zDivV_mul_denom, mul_one]

private lemma isUnit_X_add_two {R : Type*} [CommRing R] [Invertible (2 : R)] :
    IsUnit (PowerSeries.X + 2 : R⟦X⟧) := by
  refine PowerSeries.isUnit_iff_constantCoeff.mpr ?_
  rw [map_add, PowerSeries.constantCoeff_X, zero_add]
  exact isUnit_of_invertible (2 : R)

private lemma isUnit_two_add_X {R : Type*} [CommRing R] [Invertible (2 : R)] :
    IsUnit (2 + PowerSeries.X : R⟦X⟧) := by
  rw [add_comm]
  exact isUnit_X_add_two

/-- Key identity $\delta(V) \cdot q(V) = V^2$ whenever `2` is invertible in `R`. -/
theorem deltaSubV_mul_qSubV (R : Type*) [CommRing R] [Invertible (2 : R)] :
    deltaSubV R * qSubV R = PowerSeries.X ^ 2 := by
  have hu21 : IsUnit (1 + 2 * PowerSeries.X : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hu2 : IsUnit (PowerSeries.X + 2 : R⟦X⟧) := isUnit_X_add_two
  calc
    deltaSubV R * qSubV R
        = PowerSeries.X * ((2 * PowerSeries.X + 1) * Ring.inverse (PowerSeries.X + 2)) *
            (PowerSeries.X * (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X)) := rfl
    _ = PowerSeries.X ^ 2 *
          ((1 + 2 * PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X)) *
          ((PowerSeries.X + 2) * Ring.inverse (PowerSeries.X + 2)) := by ring
    _ = PowerSeries.X ^ 2 * 1 * 1 := by
          rw [Ring.mul_inverse_cancel _ hu21, Ring.mul_inverse_cancel _ hu2]
    _ = PowerSeries.X ^ 2 := by ring

/-- Discriminant identity $1 - 6z(V) + 5z(V)^2 = \left(\frac{1 - V^2}{1 + 3V + V^2}\right)^2$
in `R⟦V⟧`. -/
theorem discriminant_zSubV (R : Type*) [CommRing R] :
    1 - 6 * zSubV R + 5 * zSubV R ^ 2 = ((1 - PowerSeries.X ^ 2) * zDivV R) ^ 2 := by
  have hden := zDivV_mul_denom R
  rw [zSubV_def]
  calc
    1 - 6 * (PowerSeries.X * zDivV R) + 5 * (PowerSeries.X * zDivV R) ^ 2
        = 1 ^ 2 - 6 * PowerSeries.X * zDivV R * 1 + 5 * PowerSeries.X ^ 2 * zDivV R ^ 2 := by ring
    _ = (zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) ^ 2 -
          6 * PowerSeries.X * zDivV R * (zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) +
          5 * PowerSeries.X ^ 2 * zDivV R ^ 2 := by rw [hden]
    _ = ((1 - PowerSeries.X ^ 2) * zDivV R) ^ 2 := by ring

/-- Substituting $z = \frac{V}{1 + 3V + V^2}$ into `univariateTreeSeries R` yields
$z(V)(1 + V)$. -/
theorem univariateTreeSeries_subst_zSubV (R : Type*) [CommRing R] :
    (univariateTreeSeries R).subst (zSubV R) = zSubV R * (1 + PowerSeries.X) := by
  have hz0 : PowerSeries.constantCoeff (zSubV R) = 0 := constantCoeff_zSubV R
  have hs : PowerSeries.HasSubst (zSubV R) := .of_constantCoeff_zero' hz0
  have hsq1 : ((univariateTreeSeries R).subst (zSubV R)) ^ 2 -
      (1 - zSubV R) * ((univariateTreeSeries R).subst (zSubV R)) +
      zSubV R * (1 - zSubV R) = 0 := by
    have h0 := congrArg (PowerSeries.substAlgHom hs) (univariateTreeSeries_sq_eq R)
    simpa only [map_add, map_sub, map_mul, map_pow, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hs, map_zero] using h0
  have hsq2 : (zSubV R * (1 + PowerSeries.X)) ^ 2 -
      (1 - zSubV R) * (zSubV R * (1 + PowerSeries.X)) +
      zSubV R * (1 - zSubV R) = 0 := by
    have hden := zDivV_mul_denom R
    rw [zSubV_def]
    linear_combination (PowerSeries.X ^ 2 * zDivV R) * hden
  exact eq_of_treeQuad_eq hz0
    (PowerSeries.constantCoeff_subst_eq_zero hz0 _ (constantCoeff_univariateTreeSeries R))
    (by simp [hz0]) hsq1 hsq2

/-- Characteristic polynomial factorization in `R⟦V⟧` for `lambdaSubV R` and `muSubV R`. -/
theorem charPoly_zSubV (R : Type*) [CommRing R] (Y : R⟦X⟧) :
    (Y - lambdaSubV R) * (Y - muSubV R) =
      Y ^ 2 - (1 + zSubV R) * Y + zSubV R * (2 - zSubV R) := by
  have hden := zDivV_mul_denom R
  have h1 : lambdaSubV R + muSubV R = 1 + zSubV R := by
    rw [lambdaSubV_def, muSubV_def, zSubV_def]
    linear_combination hden
  have h2 : lambdaSubV R * muSubV R = zSubV R * (2 - zSubV R) := by
    rw [lambdaSubV_def, muSubV_def, zSubV_def]
    linear_combination (2 * PowerSeries.X * zDivV R) * hden
  calc
    (Y - lambdaSubV R) * (Y - muSubV R)
        = Y ^ 2 - (lambdaSubV R + muSubV R) * Y + lambdaSubV R * muSubV R := by ring
    _ = Y ^ 2 - (1 + zSubV R) * Y + zSubV R * (2 - zSubV R) := by rw [h1, h2]

/-- Identities relating `lambdaSubV`, `muSubV`, `qSubV`, and `zSubV` in `R⟦V⟧`. -/
theorem lambda_mu_q_relations_zSubV (R : Type*) [CommRing R] :
    PowerSeries.X * lambdaSubV R = zSubV R * (2 * PowerSeries.X + 1) ∧
      muSubV R = zSubV R * (2 + PowerSeries.X) ∧
      lambdaSubV R * qSubV R = muSubV R := by
  have hu21 : IsUnit (1 + 2 * PowerSeries.X : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [lambdaSubV_def, zSubV_def]; ring
  · rw [muSubV_def, zSubV_def]; ring
  · rw [lambdaSubV_def, muSubV_def, qSubV_def]
    calc
      (1 + 2 * PowerSeries.X) * zDivV R *
          (PowerSeries.X * (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X))
          = PowerSeries.X * (2 + PowerSeries.X) * zDivV R *
              ((1 + 2 * PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X)) := by ring
      _ = PowerSeries.X * (2 + PowerSeries.X) * zDivV R := by
          rw [Ring.mul_inverse_cancel _ hu21, mul_one]

/-- Equivalent form $q = \frac{1 + z}{2 - z}(2 + V) - 1$ (since $\mu / z = 2 + V$) in `R⟦V⟧`
whenever `2` is invertible in `R`. -/
theorem qSubV_eq_of_zSubV (R : Type*) [CommRing R] [Invertible (2 : R)] :
    (1 + zSubV R) * Ring.inverse (2 - zSubV R) * (2 + PowerSeries.X) - 1 = qSubV R := by
  have hden := zDivV_mul_denom R
  have hu21 : IsUnit (1 + 2 * PowerSeries.X : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hu2 : IsUnit (2 + PowerSeries.X : R⟦X⟧) := isUnit_two_add_X
  have huD : IsUnit (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2 : R⟦X⟧) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have huZ : IsUnit (zDivV R) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (constantCoeff_zDivV R)
  have hfac : 2 - zSubV R = (2 + PowerSeries.X) * (1 + 2 * PowerSeries.X) * zDivV R := by
    rw [zSubV_def]
    linear_combination -2 * hden
  have hinv_fac : Ring.inverse (2 - zSubV R) =
      Ring.inverse (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X) *
        (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) := by
    rw [hfac, ← inverse_mul_inverse_of_isUnit (hu2.mul hu21) huZ,
      ← inverse_mul_inverse_of_isUnit hu2 hu21, zDivV_def, Ring.inverse_inverse huD]
  have h1z : 1 + zSubV R = (1 + 4 * PowerSeries.X + PowerSeries.X ^ 2) * zDivV R := by
    rw [zSubV_def]
    linear_combination -hden
  rw [h1z, hinv_fac, qSubV_def]
  calc
    (1 + 4 * PowerSeries.X + PowerSeries.X ^ 2) * zDivV R *
        (Ring.inverse (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X) *
          (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
        (2 + PowerSeries.X) - 1
        = (1 + 4 * PowerSeries.X + PowerSeries.X ^ 2) *
            (zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) *
            ((2 + PowerSeries.X) * Ring.inverse (2 + PowerSeries.X)) *
            Ring.inverse (1 + 2 * PowerSeries.X) - 1 := by ring
    _ = (1 + 4 * PowerSeries.X + PowerSeries.X ^ 2) * Ring.inverse (1 + 2 * PowerSeries.X) -
          (1 + 2 * PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X) := by
        rw [hden, mul_one, Ring.mul_inverse_cancel _ hu2, mul_one,
          Ring.mul_inverse_cancel _ hu21]
    _ = PowerSeries.X * (2 + PowerSeries.X) * Ring.inverse (1 + 2 * PowerSeries.X) := by ring

private noncomputable def heightBoundedDenV (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (1 + 2 * PowerSeries.X) ^ (k - 1) - PowerSeries.X ^ (k + 1) * (PowerSeries.X + 2) ^ (k - 1)

private noncomputable def heightBoundedNumV (R : Type*) [CommRing R] (k : ℕ) : R⟦X⟧ :=
  (1 + 2 * PowerSeries.X) ^ (k - 1) - PowerSeries.X ^ k * (PowerSeries.X + 2) ^ (k - 1)

@[simp]
private lemma constantCoeff_heightBoundedDenV (R : Type*) [CommRing R] (k : ℕ) :
    PowerSeries.constantCoeff (heightBoundedDenV R k) = 1 := by
  simp [heightBoundedDenV]

private lemma heightBoundedDenV_rec (R : Type*) [CommRing R] (h : ℕ) :
    heightBoundedDenV R (h + 1) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) -
        PowerSeries.X * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) =
      heightBoundedDenV R (h + 2) := by
  simp only [heightBoundedDenV, heightBoundedNumV, Nat.add_sub_cancel,
    show h + 2 - 1 = h + 1 by omega, show h + 1 + 1 = h + 2 by omega]
  ring

private lemma heightBoundedNumV_rec (R : Type*) [CommRing R] (h : ℕ) :
    -PowerSeries.X * heightBoundedDenV R (h + 2) +
        PowerSeries.X * (2 * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) - PowerSeries.X) *
          heightBoundedDenV R (h + 1) =
      PowerSeries.X * (1 + PowerSeries.X) * heightBoundedNumV R (h + 2) := by
  simp only [heightBoundedDenV, heightBoundedNumV, Nat.add_sub_cancel,
    show h + 2 - 1 = h + 1 by omega, show h + 1 + 1 = h + 2 by omega]
  ring

/-- Closed form in `R⟦V⟧` for `(heightBoundedSeries R h).subst (zSubV R)` for all `h ≥ 1`. -/
theorem heightBoundedSeries_subst_zSubV (R : Type*) [CommRing R] {h : ℕ} (hh : 1 ≤ h) :
    (heightBoundedSeries R h).subst (zSubV R) =
      zSubV R * (1 + PowerSeries.X) *
        ((1 + 2 * PowerSeries.X) ^ (h - 1) - PowerSeries.X ^ h * (PowerSeries.X + 2) ^ (h - 1)) *
        Ring.inverse
          ((1 + 2 * PowerSeries.X) ^ (h - 1) -
            PowerSeries.X ^ (h + 1) * (PowerSeries.X + 2) ^ (h - 1)) := by
  have hs : PowerSeries.HasSubst (zSubV R) := .of_constantCoeff_zero' (constantCoeff_zSubV R)
  have hden := zDivV_mul_denom R
  change (heightBoundedSeries R h).subst (zSubV R) =
    zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R h *
      Ring.inverse (heightBoundedDenV R h)
  induction h with
  | zero => omega
  | succ h ih =>
    rcases h with _ | h
    · have h1x2 : (1 - PowerSeries.X ^ 2 : R⟦X⟧) =
          (1 + PowerSeries.X) * (1 - PowerSeries.X) := by ring
      simp only [heightBoundedSeries_one, PowerSeries.subst_X hs, heightBoundedNumV,
        heightBoundedDenV, Nat.reduceSub, pow_zero, mul_one, pow_one, Nat.reduceAdd]
      rw [h1x2, ← inverse_mul_inverse_of_isUnit
        (isUnit_powerSeries_of_constantCoeff_eq_one (by simp))
        (isUnit_powerSeries_of_constantCoeff_eq_one (by simp))]
      calc
        zSubV R = zSubV R * ((1 + PowerSeries.X) * Ring.inverse (1 + PowerSeries.X)) *
            ((1 - PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) := by
          rw [Ring.mul_inverse_cancel _ (isUnit_powerSeries_of_constantCoeff_eq_one (by simp)),
            Ring.mul_inverse_cancel _ (isUnit_powerSeries_of_constantCoeff_eq_one (by simp)),
            mul_one, mul_one]
        _ = zSubV R * (1 + PowerSeries.X) * (1 - PowerSeries.X) *
              (Ring.inverse (1 + PowerSeries.X) * Ring.inverse (1 - PowerSeries.X)) := by ring
    · have hh1 : 1 ≤ h + 1 := by omega
      have ih' := ih hh1
      have huDk : ∀ k, IsUnit (heightBoundedDenV R k) := fun k ↦
        isUnit_powerSeries_of_constantCoeff_eq_one (constantCoeff_heightBoundedDenV R k)
      have hone_sub : 1 - (heightBoundedSeries R (h + 1)).subst (zSubV R) =
          heightBoundedDenV R (h + 2) * zDivV R *
            Ring.inverse (heightBoundedDenV R (h + 1)) := by
        rw [ih']
        have hD1 : heightBoundedDenV R (h + 1) * Ring.inverse (heightBoundedDenV R (h + 1)) = 1 :=
          Ring.mul_inverse_cancel _ (huDk (h + 1))
        have hmul : (1 - zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) *
            Ring.inverse (heightBoundedDenV R (h + 1))) * heightBoundedDenV R (h + 1) =
            heightBoundedDenV R (h + 2) * zDivV R := by
          calc
            (1 - zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) *
                Ring.inverse (heightBoundedDenV R (h + 1))) * heightBoundedDenV R (h + 1)
                = heightBoundedDenV R (h + 1) * 1 -
                    PowerSeries.X * zDivV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) *
                      (heightBoundedDenV R (h + 1) *
                        Ring.inverse (heightBoundedDenV R (h + 1))) := by
                  rw [zSubV_def]; ring
            _ = heightBoundedDenV R (h + 1) *
                    (zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) -
                  PowerSeries.X * zDivV R * (1 + PowerSeries.X) *
                    heightBoundedNumV R (h + 1) * 1 := by
                  rw [hden, hD1]
            _ = (heightBoundedDenV R (h + 1) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) -
                  PowerSeries.X * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1)) * zDivV R := by
                  ring
            _ = heightBoundedDenV R (h + 2) * zDivV R := by rw [heightBoundedDenV_rec]
        calc
          1 - zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) *
              Ring.inverse (heightBoundedDenV R (h + 1))
              = (1 - zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) *
                  Ring.inverse (heightBoundedDenV R (h + 1))) *
                (heightBoundedDenV R (h + 1) * Ring.inverse (heightBoundedDenV R (h + 1))) := by
                  rw [hD1, mul_one]
          _ = ((1 - zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 1) *
                Ring.inverse (heightBoundedDenV R (h + 1))) * heightBoundedDenV R (h + 1)) *
                Ring.inverse (heightBoundedDenV R (h + 1)) := by ring
          _ = heightBoundedDenV R (h + 2) * zDivV R *
                Ring.inverse (heightBoundedDenV R (h + 1)) := by rw [hmul]
      have hinv_one_sub : Ring.inverse (1 - (heightBoundedSeries R (h + 1)).subst (zSubV R)) =
          (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * heightBoundedDenV R (h + 1) *
            Ring.inverse (heightBoundedDenV R (h + 2)) := by
        rw [hone_sub]
        refine inverse_eq_of_mul_eq_one ?_
        calc
          (heightBoundedDenV R (h + 2) * zDivV R *
              Ring.inverse (heightBoundedDenV R (h + 1))) *
              ((1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * heightBoundedDenV R (h + 1) *
                Ring.inverse (heightBoundedDenV R (h + 2)))
              = (heightBoundedDenV R (h + 2) * Ring.inverse (heightBoundedDenV R (h + 2))) *
                  (heightBoundedDenV R (h + 1) * Ring.inverse (heightBoundedDenV R (h + 1))) *
                  (zDivV R * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2)) := by ring
          _ = 1 := by
              rw [Ring.mul_inverse_cancel _ (huDk (h + 2)),
                Ring.mul_inverse_cancel _ (huDk (h + 1)), hden, mul_one, mul_one]
      have hrec_sub : (heightBoundedSeries R (h + 2)).subst (zSubV R) =
          -zSubV R + zSubV R * (2 - zSubV R) *
            Ring.inverse (1 - (heightBoundedSeries R (h + 1)).subst (zSubV R)) := by
        rw [heightBoundedSeries_succ_succ R h, ← PowerSeries.coe_substAlgHom hs, map_add,
          map_neg, map_mul, map_mul, map_sub, map_ofNat, PowerSeries.coe_substAlgHom,
          PowerSeries.subst_X hs, subst_inverse_of_constantCoeff_eq_one hs (by simp),
          ← PowerSeries.coe_substAlgHom hs, map_sub, map_one, PowerSeries.coe_substAlgHom]
      rw [hrec_sub, hinv_one_sub]
      have hN_rel : -zSubV R * heightBoundedDenV R (h + 2) +
          zSubV R * (2 - zSubV R) * (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) *
            heightBoundedDenV R (h + 1) =
          zSubV R * (1 + PowerSeries.X) * heightBoundedNumV R (h + 2) := by
        have hnum' := heightBoundedNumV_rec R h
        rw [zSubV_def]
        linear_combination zDivV R * hnum' -
          (PowerSeries.X ^ 2 * zDivV R * heightBoundedDenV R (h + 1)) * hden
      have hD2 : heightBoundedDenV R (h + 2) * Ring.inverse (heightBoundedDenV R (h + 2)) = 1 :=
        Ring.mul_inverse_cancel _ (huDk (h + 2))
      linear_combination hN_rel * Ring.inverse (heightBoundedDenV R (h + 2)) + zSubV R * hD2

/-- Power-series inverse form in `K⟦V⟧` for `(heightBoundedSeries K h).subst (zSubV K)` for all
`h ≥ 1`. -/
theorem heightBoundedSeries_subst_zSubV_inv (K : Type*) [Field K] {h : ℕ} (hh : 1 ≤ h) :
    (heightBoundedSeries K h).subst (zSubV K) =
      zSubV K * (1 + PowerSeries.X) *
        ((1 + 2 * PowerSeries.X) ^ (h - 1) - PowerSeries.X ^ h * (PowerSeries.X + 2) ^ (h - 1)) *
        ((1 + 2 * PowerSeries.X) ^ (h - 1) -
          PowerSeries.X ^ (h + 1) * (PowerSeries.X + 2) ^ (h - 1))⁻¹ := by
  rw [heightBoundedSeries_subst_zSubV K hh, powerSeries_field_inverse_eq_inv (by simp)]

/-- Compositional right-inverse identity `(zSubV R).subst (vSeriesOfX R) = X` in `R⟦z⟧`. -/
theorem zSubV_subst_vSeriesOfX (R : Type*) [CommRing R] :
    (zSubV R).subst (vSeriesOfX R) = PowerSeries.X := by
  have hs : PowerSeries.HasSubst (vSeriesOfX R) :=
    .of_constantCoeff_zero' (constantCoeff_vSeriesOfX R)
  have hu : IsUnit (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hsub : (zSubV R).subst (vSeriesOfX R) =
      vSeriesOfX R * Ring.inverse (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) := by
    rw [zSubV_def, zDivV_def, PowerSeries.subst_mul hs, PowerSeries.subst_X hs,
      subst_inverse_of_constantCoeff_eq_one hs (by simp)]
    congr 2
    rw [← PowerSeries.coe_substAlgHom hs, map_add, map_add, map_one, map_mul, map_ofNat,
      map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs]
  calc
    (zSubV R).subst (vSeriesOfX R)
        = vSeriesOfX R * Ring.inverse (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) := hsub
    _ = PowerSeries.X * ((1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2) *
          Ring.inverse (1 + 3 * vSeriesOfX R + vSeriesOfX R ^ 2)) := by
          conv_lhs => arg 1; rw [vSeriesOfX_eq R]
          ring
    _ = PowerSeries.X := by rw [Ring.mul_inverse_cancel _ hu, mul_one]

/-- Compositional inversion `PowerSeries.subst (vSeriesOfX R) (PowerSeries.subst (zSubV R) F) = F`
for all `F : R⟦X⟧`. -/
theorem subst_vSeriesOfX_zSubV (R : Type*) [CommRing R] (F : R⟦X⟧) :
    PowerSeries.subst (vSeriesOfX R) (PowerSeries.subst (zSubV R) F) = F := by
  have hz : PowerSeries.HasSubst (zSubV R) := .of_constantCoeff_zero' (constantCoeff_zSubV R)
  have hv : PowerSeries.HasSubst (vSeriesOfX R) :=
    .of_constantCoeff_zero' (constantCoeff_vSeriesOfX R)
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := (PowerSeries.substAlgHom hv).comp (PowerSeries.substAlgHom hz)
  have hσX : σ PowerSeries.X = PowerSeries.X := by
    simp only [σ, AlgHom.comp_apply, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hz,
      zSubV_subst_vSeriesOfX]
  have hsub : PowerSeries.HasSubst (σ PowerSeries.X) := by
    rw [hσX]
    exact PowerSeries.HasSubst.X'
  have hF := DFunLike.congr_fun (PowerSeries.algHom_eq_substAlgHom hsub) F
  rw [PowerSeries.coe_substAlgHom, hσX, PowerSeries.X_subst] at hF
  dsimp only [σ] at hF
  rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom, PowerSeries.coe_substAlgHom] at hF
  exact hF

/-- Compositional left-inverse identity `PowerSeries.subst (zSubV R) (vSeriesOfX R) = V` in
`R⟦V⟧`. -/
theorem vSeriesOfX_subst_zSubV (R : Type*) [CommRing R] :
    PowerSeries.subst (zSubV R) (vSeriesOfX R) = PowerSeries.X := by
  have hz : PowerSeries.HasSubst (zSubV R) := .of_constantCoeff_zero' (constantCoeff_zSubV R)
  set W : R⟦X⟧ := PowerSeries.subst (zSubV R) (vSeriesOfX R)
  have hW0 : PowerSeries.constantCoeff W = 0 :=
    PowerSeries.constantCoeff_subst_eq_zero (constantCoeff_zSubV R) _ (constantCoeff_vSeriesOfX R)
  have hWeq : W = zSubV R * (1 + 3 * W + W ^ 2) := by
    have h0 := congrArg (PowerSeries.substAlgHom hz) (vSeriesOfX_eq R)
    simpa only [map_add, map_mul, map_one, map_ofNat, map_pow, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hz] using h0
  have hden := zSubV_mul_denom R
  have hprod : (W - PowerSeries.X) * (1 - PowerSeries.X * W) = 0 := by
    linear_combination (1 + 3 * PowerSeries.X + PowerSeries.X ^ 2) * hWeq +
      (1 + 3 * W + W ^ 2) * hden
  have hu : IsUnit (1 - PowerSeries.X * W) :=
    isUnit_powerSeries_of_constantCoeff_eq_one (by simp)
  have hsub0 : W - PowerSeries.X = 0 := by
    calc
      W - PowerSeries.X
          = (W - PowerSeries.X) * ((1 - PowerSeries.X * W) *
              Ring.inverse (1 - PowerSeries.X * W)) := by
            rw [Ring.mul_inverse_cancel _ hu, mul_one]
      _ = ((W - PowerSeries.X) * (1 - PowerSeries.X * W)) *
            Ring.inverse (1 - PowerSeries.X * W) := by ring
      _ = 0 := by rw [hprod, zero_mul]
  exact sub_eq_zero.mp hsub0

/-- Compositional inversion `PowerSeries.subst (zSubV R) (PowerSeries.subst (vSeriesOfX R) G) = G`
for all `G : R⟦X⟧`. -/
theorem subst_zSubV_vSeriesOfX (R : Type*) [CommRing R] (G : R⟦X⟧) :
    PowerSeries.subst (zSubV R) (PowerSeries.subst (vSeriesOfX R) G) = G := by
  have hz : PowerSeries.HasSubst (zSubV R) := .of_constantCoeff_zero' (constantCoeff_zSubV R)
  have hv : PowerSeries.HasSubst (vSeriesOfX R) :=
    .of_constantCoeff_zero' (constantCoeff_vSeriesOfX R)
  let σ : R⟦X⟧ →ₐ[R] R⟦X⟧ := (PowerSeries.substAlgHom hz).comp (PowerSeries.substAlgHom hv)
  have hσX : σ PowerSeries.X = PowerSeries.X := by
    simp only [σ, AlgHom.comp_apply, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hv,
      vSeriesOfX_subst_zSubV]
  have hsub : PowerSeries.HasSubst (σ PowerSeries.X) := by
    rw [hσX]
    exact PowerSeries.HasSubst.X'
  have hG := DFunLike.congr_fun (PowerSeries.algHom_eq_substAlgHom hsub) G
  rw [PowerSeries.coe_substAlgHom, hσX, PowerSeries.X_subst] at hG
  dsimp only [σ] at hG
  rw [AlgHom.comp_apply, PowerSeries.coe_substAlgHom, PowerSeries.coe_substAlgHom] at hG
  exact hG

end PowerSeriesIdentities

end VSubstitution

end Papers.arxiv_2202_05455
