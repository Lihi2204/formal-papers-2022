module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger,
"Skew Dyck paths without up--down--left", arXiv:2203.10516 (v1),
https://arxiv.org/abs/2203.10516. Original paper copyright (c) 2022 Helmut Prodinger,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md.
-/

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import TauCeti.RingTheory.PowerSeries.Derivative
/-!
# Algebraic Curve, Kernel Roots, and D-Finiteness for Skew Dyck Paths Avoiding Up--Down--Left

This module formalizes the algebraic generating-function equations, kernel cubic factorization,
root classification, and D-finite differential equation / P-recurrence for skew Dyck paths avoiding
contiguous `up--down--left` subwords (`arXiv:2203.10516v1`).

## Main declarations

* `Papers.arxiv_2203_10516.skewCubicCoeff`, `Papers.arxiv_2203_10516.skewCubicSeries`,
  `skewRefinedHalfSeries`, `skewAvoidHalfSeries`: recursive formal
  power series solving the A128728 and A128729 cubic equations.
* `skewRefinedHalfSeries_cubic`, `skewAvoidHalfSeries_cubic`,
  `map_eval_zero_skewRefinedHalfSeries`, `eq_of_skewCubic_eq_zero`:
  cubic algebraic equations, specialization at `t = 0`, and universal uniqueness over any
  commutative ring.
* `Papers.arxiv_2203_10516.skewRefinedEvenSeries`, `Papers.arxiv_2203_10516.skewAvoidEvenSeries`,
  `Papers.arxiv_2203_10516.kernelRootU1`, `Papers.arxiv_2203_10516.kernelRootU1Refined`,
  `Papers.arxiv_2203_10516.kernelW2Coeff`, `Papers.arxiv_2203_10516.kernelW2`,
  `Papers.arxiv_2203_10516.kernelV3Coeff`, `Papers.arxiv_2203_10516.kernelV3`,
  `Papers.arxiv_2203_10516.kernelRootU2Refined`, `Papers.arxiv_2203_10516.kernelRootU3Refined`,
  `kernelRootU2`, `kernelRootU3`: even step-length series and the three
  kernel cubic roots.
* `Papers.arxiv_2203_10516.kernelRootU1_eq`, `Papers.arxiv_2203_10516.kernelRootU1Refined_eq`,
  `kernelRootU2Refined_eq`, `kernelRootU3Refined_eq`,
  `Papers.arxiv_2203_10516.kernelRootU2_eq`, `Papers.arxiv_2203_10516.kernelRootU3_eq`,
  `kernelCubicRefined_iff_halfCubic`, `kernelCubic_iff_halfCubic`,
  `kernelPoly_factorization`, `kernelPolyRefined_factorization`,
  `eq_u1_or_u2_or_u3_of_kernelCubic`: kernel cubic equations, algebraic equivalence,
  complete cubic factorization, and root classification.
* `invSubKernelRootU1`, `invSubKernelRootU1_mul_X_sub_C`,
  `isUnit_X_sub_C_kernelRootU1`, `not_isUnit_X_sub_C_kernelRootU2`,
  `Papers.arxiv_2203_10516.not_isUnit_X_sub_C_kernelRootU3`,
  `Papers.arxiv_2203_10516.not_exists_bivariate_inv_X_sub_C_kernelRootU2`,
  `Papers.arxiv_2203_10516.not_exists_bivariate_inv_X_sub_C_kernelRootU3`:
  bivariate power-series invertibility criterion separating `u₁` from `u₂` and `u₃`.
* `skewAvoidHalfSeries_ode`, `isDFinite_skewAvoidHalfSeries`,
  `skewAvoidHalfSeries_coeff_recurrence`: second-order linear ODE, D-finiteness, and
  fourth-order polynomial recurrence.

## Source correspondence

* `main.tex` (arXiv:2203.10516v1), Section 2 (lines 354–446) and
  Section 3 (lines 517–553).
-/

@[expose] public section

namespace Papers.arxiv_2203_10516

open scoped Polynomial PowerSeries LaurentSeries

section Part1

private lemma coeff_sq_eq_sum_fin {A : Type*} [CommRing A] (f : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (f ^ 2) =
      ∑ i : Fin (k + 1), PowerSeries.coeff i f * PowerSeries.coeff (k - i) f := by
  rw [sq, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i f * PowerSeries.coeff j f) k, ← Fin.sum_univ_eq_sum_range]

private lemma coeff_cube_eq_sum_fin {A : Type*} [CommRing A] (f : PowerSeries A) (k : ℕ) :
    PowerSeries.coeff k (f ^ 3) =
      ∑ i : Fin (k + 1),
        (∑ j : Fin (i + 1), PowerSeries.coeff j f * PowerSeries.coeff (i - j) f) *
          PowerSeries.coeff (k - i) f := by
  rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (f ^ 2) * PowerSeries.coeff j f) k,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [coeff_sq_eq_sum_fin]

/-- Coefficient recursion for the unique formal power series solution of the refined skew Dyck
cubic `X ^ 2 * F ^ 3 - X * (2 - X) * F ^ 2 + (1 - X ^ 2) * F - 1 + X + X ^ 2 - C a * X ^ 2 = 0`
over a commutative ring `A` with parameter `a : A`. -/
noncomputable def skewCubicCoeff {A : Type*} [CommRing A] (a : A) : ℕ → A :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ↦
    match n with
    | 0 => fun _ ↦ 1
    | 1 => fun _ ↦ 1
    | m + 2 => fun f ↦
      2 * (∑ i : Fin (m + 2),
        f i i.isLt * f (m + 1 - i) (show m + 1 - i < m + 2 from by omega)) -
        (∑ i : Fin (m + 1),
          (∑ j : Fin (i + 1),
            f j (show (j : ℕ) < m + 2 from by have := i.isLt; have := j.isLt; omega) *
              f (i - j)
                (show (i : ℕ) - j < m + 2 from by have := i.isLt; have := j.isLt; omega)) *
            f (m - i) (show m - i < m + 2 from by have := i.isLt; omega)) -
        (∑ i : Fin (m + 1),
          f i (show (i : ℕ) < m + 2 from by have := i.isLt; omega) *
            f (m - i) (show m - i < m + 2 from by have := i.isLt; omega)) +
        f m (show m < m + 2 from by omega) -
        if m = 0 then 1 - a else 0

@[simp, grind =]
theorem skewCubicCoeff_zero {A : Type*} [CommRing A] (a : A) : skewCubicCoeff a 0 = 1 := by
  dsimp only [skewCubicCoeff]; rw [WellFounded.fix_eq]

@[simp, grind =]
theorem skewCubicCoeff_one {A : Type*} [CommRing A] (a : A) : skewCubicCoeff a 1 = 1 := by
  dsimp only [skewCubicCoeff]; rw [WellFounded.fix_eq]

/-- Step `(m + 2)` recursion for `skewCubicCoeff`. -/
theorem skewCubicCoeff_add_two {A : Type*} [CommRing A] (a : A) (m : ℕ) :
    skewCubicCoeff a (m + 2) =
      2 * (∑ i : Fin (m + 2), skewCubicCoeff a i * skewCubicCoeff a (m + 1 - i)) -
        (∑ i : Fin (m + 1), (∑ j : Fin (i + 1), skewCubicCoeff a j * skewCubicCoeff a (i - j)) *
          skewCubicCoeff a (m - i)) -
        (∑ i : Fin (m + 1), skewCubicCoeff a i * skewCubicCoeff a (m - i)) +
        skewCubicCoeff a m - if m = 0 then 1 - a else 0 := by
  dsimp only [skewCubicCoeff]; rw [WellFounded.fix_eq]

/-- Formal power series solution of the refined skew Dyck cubic with parameter `a : A` over a
commutative ring `A`. -/
noncomputable def skewCubicSeries {A : Type*} [CommRing A] (a : A) : PowerSeries A :=
  PowerSeries.mk (skewCubicCoeff a)

/-- Unfolding lemma for `skewCubicSeries`. -/
theorem skewCubicSeries_def {A : Type*} [CommRing A] (a : A) :
    skewCubicSeries a = PowerSeries.mk (skewCubicCoeff a) := rfl

@[simp, grind =]
theorem coeff_skewCubicSeries {A : Type*} [CommRing A] (a : A) (n : ℕ) :
    PowerSeries.coeff n (skewCubicSeries a) = skewCubicCoeff a n := PowerSeries.coeff_mk _ _

@[simp, grind =]
theorem constantCoeff_skewCubicSeries {A : Type*} [CommRing A] (a : A) :
    PowerSeries.constantCoeff (skewCubicSeries a) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_skewCubicSeries, skewCubicCoeff_zero]

private lemma skewCubicFixedPoint_iff {A : Type*} [CommRing A] (a : A) (F : PowerSeries A) :
    PowerSeries.X ^ 2 * F ^ 3 - PowerSeries.X * (2 - PowerSeries.X) * F ^ 2 +
        (1 - PowerSeries.X ^ 2) * F - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
        PowerSeries.C a * PowerSeries.X ^ 2 = 0 ↔
      F = 1 + PowerSeries.X * (2 * F ^ 2 - 1) -
        PowerSeries.X ^ 2 * (F ^ 3 + F ^ 2 - F + 1 - PowerSeries.C a) := by
  constructor <;> intro h <;> linear_combination h

private lemma coeff_fixedPoint_zero {A : Type*} [CommRing A] (a : A) (F : PowerSeries A) :
    PowerSeries.coeff 0 (1 + PowerSeries.X * (2 * F ^ 2 - 1) -
      PowerSeries.X ^ 2 * (F ^ 3 + F ^ 2 - F + 1 - PowerSeries.C a)) = 1 := by simp

private lemma coeff_fixedPoint_one {A : Type*} [CommRing A] (a : A) (F : PowerSeries A) :
    PowerSeries.coeff 1 (1 + PowerSeries.X * (2 * F ^ 2 - 1) -
      PowerSeries.X ^ 2 * (F ^ 3 + F ^ 2 - F + 1 - PowerSeries.C a)) =
      2 * (PowerSeries.coeff 0 F) ^ 2 - 1 := by
  rw [map_sub, map_add, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
    zero_add, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul']
  simp [sq, map_ofNat]

private lemma coeff_fixedPoint_add_two {A : Type*} [CommRing A] (a : A) (F : PowerSeries A)
    (m : ℕ) :
    PowerSeries.coeff (m + 2) (1 + PowerSeries.X * (2 * F ^ 2 - 1) -
      PowerSeries.X ^ 2 * (F ^ 3 + F ^ 2 - F + 1 - PowerSeries.C a)) =
      2 * (∑ i : Fin (m + 2), PowerSeries.coeff i F * PowerSeries.coeff (m + 1 - i) F) -
        (∑ i : Fin (m + 1),
          (∑ j : Fin (i + 1), PowerSeries.coeff j F * PowerSeries.coeff (i - j) F) *
            PowerSeries.coeff (m - i) F) -
        (∑ i : Fin (m + 1), PowerSeries.coeff i F * PowerSeries.coeff (m - i) F) +
        PowerSeries.coeff m F - if m = 0 then 1 - a else 0 := by
  simp only [map_sub, map_add, PowerSeries.coeff_one, show m + 2 ≠ 0 by omega, ↓reduceIte,
    zero_add]
  rw [show m + 2 = (m + 1) + 1 by omega, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_X_pow_mul']
  simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega, map_sub,
    map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_one, show m + 1 ≠ 0 by omega,
    ↓reduceIte, sub_zero, PowerSeries.coeff_C, coeff_sq_eq_sum_fin, coeff_cube_eq_sum_fin]
  split_ifs <;> ring

/-- The series `skewCubicSeries a` satisfies the fixed-point form of the skew Dyck cubic. -/
theorem skewCubicSeries_eq {A : Type*} [CommRing A] (a : A) :
    skewCubicSeries a = 1 + PowerSeries.X * (2 * skewCubicSeries a ^ 2 - 1) -
      PowerSeries.X ^ 2 * (skewCubicSeries a ^ 3 + skewCubicSeries a ^ 2 -
        skewCubicSeries a + 1 - PowerSeries.C a) := by
  ext n; rcases n with _ | _ | m
  · simp [coeff_fixedPoint_zero]
  · simp [coeff_fixedPoint_one]; norm_num
  · rw [coeff_skewCubicSeries, skewCubicCoeff_add_two, coeff_fixedPoint_add_two]
    simp only [coeff_skewCubicSeries]

/-- The series `skewCubicSeries a` satisfies the refined skew Dyck cubic equation. -/
theorem skewCubicSeries_cubic {A : Type*} [CommRing A] (a : A) :
    PowerSeries.X ^ 2 * skewCubicSeries a ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) * skewCubicSeries a ^ 2 +
      (1 - PowerSeries.X ^ 2) * skewCubicSeries a - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C a * PowerSeries.X ^ 2 = 0 :=
  (skewCubicFixedPoint_iff a (skewCubicSeries a)).mpr (skewCubicSeries_eq a)

private lemma eq_skewCubicSeries_of_cubic {A : Type*} [CommRing A] (a : A) {F : PowerSeries A}
    (hF : PowerSeries.X ^ 2 * F ^ 3 - PowerSeries.X * (2 - PowerSeries.X) * F ^ 2 +
      (1 - PowerSeries.X ^ 2) * F - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C a * PowerSeries.X ^ 2 = 0) :
    F = skewCubicSeries a := by
  have hfp := (skewCubicFixedPoint_iff a F).mp hF
  ext n; rw [coeff_skewCubicSeries]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [hfp, coeff_fixedPoint_zero, skewCubicCoeff_zero]
    · have h0 : PowerSeries.coeff 0 F = 1 := by rw [hfp, coeff_fixedPoint_zero]
      rw [hfp, coeff_fixedPoint_one, h0, skewCubicCoeff_one]; ring
    · have hc := congrArg (PowerSeries.coeff (m + 2)) hfp
      rw [coeff_fixedPoint_add_two] at hc
      have h1 : (∑ i : Fin (m + 2), PowerSeries.coeff i F * PowerSeries.coeff (m + 1 - i) F) =
          ∑ i : Fin (m + 2), skewCubicCoeff a i * skewCubicCoeff a (m + 1 - i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ih i i.isLt, ih (m + 1 - i) (by omega)]
      have h2 : (∑ i : Fin (m + 1),
          (∑ j : Fin (i + 1), PowerSeries.coeff j F * PowerSeries.coeff (i - j) F) *
            PowerSeries.coeff (m - i) F) =
          ∑ i : Fin (m + 1),
            (∑ j : Fin (i + 1), skewCubicCoeff a j * skewCubicCoeff a (i - j)) *
              skewCubicCoeff a (m - i) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [ih (m - i) (by omega)]; congr 1
          exact Finset.sum_congr rfl fun j _ ↦ by rw [ih j (by omega), ih (i - j) (by omega)]
      have h3 : (∑ i : Fin (m + 1), PowerSeries.coeff i F * PowerSeries.coeff (m - i) F) =
          ∑ i : Fin (m + 1), skewCubicCoeff a i * skewCubicCoeff a (m - i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [ih i (by omega), ih (m - i) (by omega)]
      rw [hc, skewCubicCoeff_add_two, h1, h2, h3, ih m (by omega)]

/-- **Universal uniqueness of solutions to the skew Dyck cubic.** Over any commutative ring `A`
and any parameter `a : A`, there is at most one formal power series `F : PowerSeries A` solving
`X ^ 2 * F ^ 3 - X * (2 - X) * F ^ 2 + (1 - X ^ 2) * F - 1 + X + X ^ 2 - C a * X ^ 2 = 0`. -/
theorem eq_of_skewCubic_eq_zero {A : Type*} [CommRing A] {a : A} {F₁ F₂ : PowerSeries A}
    (h₁ : PowerSeries.X ^ 2 * F₁ ^ 3 - PowerSeries.X * (2 - PowerSeries.X) * F₁ ^ 2 +
      (1 - PowerSeries.X ^ 2) * F₁ - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C a * PowerSeries.X ^ 2 = 0)
    (h₂ : PowerSeries.X ^ 2 * F₂ ^ 3 - PowerSeries.X * (2 - PowerSeries.X) * F₂ ^ 2 +
      (1 - PowerSeries.X ^ 2) * F₂ - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C a * PowerSeries.X ^ 2 = 0) :
    F₁ = F₂ :=
  (eq_skewCubicSeries_of_cubic a h₁).trans (eq_skewCubicSeries_of_cubic a h₂).symm

/-- The bivariate generating function `R(Z, t) ∈ (ℚ[t])⟦Z⟧` counting skew Dyck paths returning to
level zero by half-length `Z` and number of `up--down--red` configurations `t` (OEIS A128728). -/
noncomputable def skewRefinedHalfSeries : PowerSeries (Polynomial ℚ) :=
  skewCubicSeries Polynomial.X

/-- Unfolding lemma for `skewRefinedHalfSeries`. -/
theorem skewRefinedHalfSeries_def : skewRefinedHalfSeries = skewCubicSeries Polynomial.X := rfl

/-- The univariate generating function `S(Z) ∈ ℚ⟦Z⟧` counting skew Dyck paths without
`up--down--left` returning to level zero by half-length `Z` (OEIS A128729). -/
noncomputable def skewAvoidHalfSeries : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 0) skewRefinedHalfSeries

/-- Unfolding lemma for `skewAvoidHalfSeries`. -/
theorem skewAvoidHalfSeries_def :
    skewAvoidHalfSeries = PowerSeries.map (Polynomial.evalRingHom 0) skewRefinedHalfSeries := rfl

/-- Setting `t = 0` in `skewRefinedHalfSeries` yields `skewAvoidHalfSeries`. -/
theorem map_eval_zero_skewRefinedHalfSeries :
    PowerSeries.map (Polynomial.evalRingHom 0) skewRefinedHalfSeries = skewAvoidHalfSeries := rfl

private lemma skewAvoidHalfSeries_eq_skewCubicSeries_zero :
    skewAvoidHalfSeries = skewCubicSeries (0 : ℚ) := by
  refine eq_of_skewCubic_eq_zero ?_ (skewCubicSeries_cubic (0 : ℚ))
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ)))
    (skewCubicSeries_cubic (Polynomial.X : Polynomial ℚ))
  rw [← skewRefinedHalfSeries_def] at h
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
    PowerSeries.map_C, Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, zero_mul,
    sub_zero] at h
  rw [← skewAvoidHalfSeries_def] at h
  simpa only [map_zero, zero_mul, sub_zero] using h

/-- `skewRefinedHalfSeries` satisfies the OEIS A128728 cubic equation. -/
theorem skewRefinedHalfSeries_cubic :
    PowerSeries.X ^ 2 * skewRefinedHalfSeries ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) * skewRefinedHalfSeries ^ 2 +
      (1 - PowerSeries.X ^ 2) * skewRefinedHalfSeries - 1 + PowerSeries.X + PowerSeries.X ^ 2 -
      PowerSeries.C Polynomial.X * PowerSeries.X ^ 2 = 0 :=
  skewCubicSeries_cubic Polynomial.X

/-- `skewAvoidHalfSeries` satisfies the OEIS A128729 cubic equation. -/
theorem skewAvoidHalfSeries_cubic :
    PowerSeries.X ^ 2 * skewAvoidHalfSeries ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) * skewAvoidHalfSeries ^ 2 +
      (1 - PowerSeries.X ^ 2) * skewAvoidHalfSeries - 1 + PowerSeries.X + PowerSeries.X ^ 2 =
      0 := by
  simpa [skewAvoidHalfSeries_eq_skewCubicSeries_zero] using skewCubicSeries_cubic (0 : ℚ)

@[simp, grind =]
theorem constantCoeff_skewRefinedHalfSeries :
    PowerSeries.constantCoeff skewRefinedHalfSeries = 1 :=
  constantCoeff_skewCubicSeries Polynomial.X

@[simp, grind =]
theorem constantCoeff_skewAvoidHalfSeries :
    PowerSeries.constantCoeff skewAvoidHalfSeries = 1 := by
  rw [skewAvoidHalfSeries_eq_skewCubicSeries_zero, constantCoeff_skewCubicSeries]

@[simp, grind =]
theorem coeff_zero_skewRefinedHalfSeries :
    PowerSeries.coeff 0 skewRefinedHalfSeries = 1 := by
  rw [skewRefinedHalfSeries_def, coeff_skewCubicSeries, skewCubicCoeff_zero]

@[simp, grind =]
theorem coeff_one_skewRefinedHalfSeries :
    PowerSeries.coeff 1 skewRefinedHalfSeries = 1 := by
  rw [skewRefinedHalfSeries_def, coeff_skewCubicSeries, skewCubicCoeff_one]

private lemma coeff_add_two_skewRefinedHalfSeries (m : ℕ) :
    PowerSeries.coeff (m + 2) skewRefinedHalfSeries =
      2 * (∑ i : Fin (m + 2), PowerSeries.coeff i skewRefinedHalfSeries *
          PowerSeries.coeff (m + 1 - i) skewRefinedHalfSeries) -
        (∑ i : Fin (m + 1), (∑ j : Fin (i + 1), PowerSeries.coeff j skewRefinedHalfSeries *
            PowerSeries.coeff (i - j) skewRefinedHalfSeries) *
          PowerSeries.coeff (m - i) skewRefinedHalfSeries) -
        (∑ i : Fin (m + 1), PowerSeries.coeff i skewRefinedHalfSeries *
          PowerSeries.coeff (m - i) skewRefinedHalfSeries) +
        PowerSeries.coeff m skewRefinedHalfSeries - if m = 0 then 1 - Polynomial.X else 0 := by
  rw [skewRefinedHalfSeries_def]; simp only [coeff_skewCubicSeries, skewCubicCoeff_add_two]

private lemma coeff_add_two_skewAvoidHalfSeries (m : ℕ) :
    PowerSeries.coeff (m + 2) skewAvoidHalfSeries =
      2 * (∑ i : Fin (m + 2), PowerSeries.coeff i skewAvoidHalfSeries *
          PowerSeries.coeff (m + 1 - i) skewAvoidHalfSeries) -
        (∑ i : Fin (m + 1), (∑ j : Fin (i + 1), PowerSeries.coeff j skewAvoidHalfSeries *
            PowerSeries.coeff (i - j) skewAvoidHalfSeries) *
          PowerSeries.coeff (m - i) skewAvoidHalfSeries) -
        (∑ i : Fin (m + 1), PowerSeries.coeff i skewAvoidHalfSeries *
          PowerSeries.coeff (m - i) skewAvoidHalfSeries) +
        PowerSeries.coeff m skewAvoidHalfSeries - if m = 0 then 1 else 0 := by
  rw [skewAvoidHalfSeries_eq_skewCubicSeries_zero]
  simp only [coeff_skewCubicSeries, skewCubicCoeff_add_two, sub_zero]

@[simp, grind =]
theorem coeff_two_skewRefinedHalfSeries :
    PowerSeries.coeff 2 skewRefinedHalfSeries = 2 + Polynomial.X := by
  have h := coeff_add_two_skewRefinedHalfSeries 0
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, ↓reduceIte,
    Nat.reduceAdd, tsub_zero, tsub_self, coeff_zero_skewRefinedHalfSeries,
    coeff_one_skewRefinedHalfSeries] at h; linear_combination h

@[simp, grind =]
theorem coeff_three_skewRefinedHalfSeries :
    PowerSeries.coeff 3 skewRefinedHalfSeries = 6 + 4 * Polynomial.X := by
  have h := coeff_add_two_skewRefinedHalfSeries 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceSub, one_ne_zero, ↓reduceIte, tsub_zero, tsub_self,
    coeff_zero_skewRefinedHalfSeries, coeff_one_skewRefinedHalfSeries,
    coeff_two_skewRefinedHalfSeries] at h; linear_combination h

@[simp, grind =]
theorem coeff_four_skewRefinedHalfSeries :
    PowerSeries.coeff 4 skewRefinedHalfSeries = 20 + 16 * Polynomial.X := by
  have h := coeff_add_two_skewRefinedHalfSeries 2
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, tsub_zero, tsub_self,
    coeff_zero_skewRefinedHalfSeries, coeff_one_skewRefinedHalfSeries,
    coeff_two_skewRefinedHalfSeries, coeff_three_skewRefinedHalfSeries] at h; linear_combination h

@[simp, grind =]
theorem coeff_five_skewRefinedHalfSeries :
    PowerSeries.coeff 5 skewRefinedHalfSeries = 71 + 64 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  have h := coeff_add_two_skewRefinedHalfSeries 3
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, tsub_zero, tsub_self,
    coeff_zero_skewRefinedHalfSeries, coeff_one_skewRefinedHalfSeries,
    coeff_two_skewRefinedHalfSeries, coeff_three_skewRefinedHalfSeries,
    coeff_four_skewRefinedHalfSeries] at h; linear_combination h

@[simp, grind =]
theorem coeff_six_skewRefinedHalfSeries :
    PowerSeries.coeff 6 skewRefinedHalfSeries =
      262 + 261 * Polynomial.X + 20 * Polynomial.X ^ 2 := by
  have h := coeff_add_two_skewRefinedHalfSeries 4
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, tsub_zero, tsub_self,
    coeff_zero_skewRefinedHalfSeries, coeff_one_skewRefinedHalfSeries,
    coeff_two_skewRefinedHalfSeries, coeff_three_skewRefinedHalfSeries,
    coeff_four_skewRefinedHalfSeries, coeff_five_skewRefinedHalfSeries] at h; linear_combination h

@[simp, grind =]
theorem coeff_zero_skewAvoidHalfSeries : PowerSeries.coeff 0 skewAvoidHalfSeries = 1 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_zero_skewRefinedHalfSeries, map_one]

@[simp, grind =]
theorem coeff_one_skewAvoidHalfSeries : PowerSeries.coeff 1 skewAvoidHalfSeries = 1 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_one_skewRefinedHalfSeries, map_one]

@[simp, grind =] theorem coeff_two_skewAvoidHalfSeries :
    PowerSeries.coeff 2 skewAvoidHalfSeries = 2 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_two_skewRefinedHalfSeries]; simp
@[simp, grind =] theorem coeff_three_skewAvoidHalfSeries :
    PowerSeries.coeff 3 skewAvoidHalfSeries = 6 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_three_skewRefinedHalfSeries]; simp
@[simp, grind =] theorem coeff_four_skewAvoidHalfSeries :
    PowerSeries.coeff 4 skewAvoidHalfSeries = 20 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_four_skewRefinedHalfSeries]; simp
@[simp, grind =] theorem coeff_five_skewAvoidHalfSeries :
    PowerSeries.coeff 5 skewAvoidHalfSeries = 71 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_five_skewRefinedHalfSeries]; simp
@[simp, grind =] theorem coeff_six_skewAvoidHalfSeries :
    PowerSeries.coeff 6 skewAvoidHalfSeries = 262 := by
  rw [← map_eval_zero_skewRefinedHalfSeries, PowerSeries.coeff_map,
    coeff_six_skewRefinedHalfSeries]; simp

@[simp, grind =]
theorem coeff_seven_skewAvoidHalfSeries : PowerSeries.coeff 7 skewAvoidHalfSeries = 994 := by
  have h := coeff_add_two_skewAvoidHalfSeries 5
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, tsub_zero, tsub_self,
    coeff_zero_skewAvoidHalfSeries, coeff_one_skewAvoidHalfSeries, coeff_two_skewAvoidHalfSeries,
    coeff_three_skewAvoidHalfSeries, coeff_four_skewAvoidHalfSeries,
    coeff_five_skewAvoidHalfSeries, coeff_six_skewAvoidHalfSeries] at h; linear_combination h

@[simp, grind =]
theorem coeff_eight_skewAvoidHalfSeries : PowerSeries.coeff 8 skewAvoidHalfSeries = 3852 := by
  have h := coeff_add_two_skewAvoidHalfSeries 6
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, Nat.reduceAdd,
    Nat.reduceSub, OfNat.ofNat_ne_zero, ↓reduceIte, tsub_zero, tsub_self,
    coeff_zero_skewAvoidHalfSeries, coeff_one_skewAvoidHalfSeries, coeff_two_skewAvoidHalfSeries,
    coeff_three_skewAvoidHalfSeries, coeff_four_skewAvoidHalfSeries,
    coeff_five_skewAvoidHalfSeries, coeff_six_skewAvoidHalfSeries,
    coeff_seven_skewAvoidHalfSeries] at h; linear_combination h

end Part1

section Part2

/-- The step-length even series `R(z^2, t) ∈ (ℚ[t])⟦z⟧`. -/
noncomputable def skewRefinedEvenSeries : PowerSeries (Polynomial ℚ) :=
  PowerSeries.expand 2 two_ne_zero skewRefinedHalfSeries

/-- Unfolding lemma for `skewRefinedEvenSeries`. -/
theorem skewRefinedEvenSeries_def :
    skewRefinedEvenSeries = PowerSeries.expand 2 two_ne_zero skewRefinedHalfSeries := rfl

/-- The step-length even series `S(z^2) ∈ ℚ⟦z⟧`. -/
noncomputable def skewAvoidEvenSeries : PowerSeries ℚ :=
  PowerSeries.expand 2 two_ne_zero skewAvoidHalfSeries

/-- Unfolding lemma for `skewAvoidEvenSeries`. -/
theorem skewAvoidEvenSeries_def :
    skewAvoidEvenSeries = PowerSeries.expand 2 two_ne_zero skewAvoidHalfSeries := rfl

@[simp, grind =]
theorem coeff_two_mul_skewRefinedEvenSeries (n : ℕ) :
    PowerSeries.coeff (2 * n) skewRefinedEvenSeries = PowerSeries.coeff n skewRefinedHalfSeries :=
  PowerSeries.coeff_expand_mul 2 two_ne_zero skewRefinedHalfSeries n

@[simp, grind =]
theorem coeff_two_mul_add_one_skewRefinedEvenSeries (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) skewRefinedEvenSeries = 0 :=
  PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero skewRefinedHalfSeries (by omega)

@[simp, grind =]
theorem constantCoeff_skewRefinedEvenSeries :
    PowerSeries.constantCoeff skewRefinedEvenSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 by rfl,
    coeff_two_mul_skewRefinedEvenSeries, coeff_zero_skewRefinedHalfSeries]

@[simp, grind =]
theorem coeff_two_mul_skewAvoidEvenSeries (n : ℕ) :
    PowerSeries.coeff (2 * n) skewAvoidEvenSeries = PowerSeries.coeff n skewAvoidHalfSeries :=
  PowerSeries.coeff_expand_mul 2 two_ne_zero skewAvoidHalfSeries n

@[simp, grind =]
theorem coeff_two_mul_add_one_skewAvoidEvenSeries (n : ℕ) :
    PowerSeries.coeff (2 * n + 1) skewAvoidEvenSeries = 0 :=
  PowerSeries.coeff_expand_of_not_dvd 2 two_ne_zero skewAvoidHalfSeries (by omega)

@[simp, grind =]
theorem constantCoeff_skewAvoidEvenSeries : PowerSeries.constantCoeff skewAvoidEvenSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, show (0 : ℕ) = 2 * 0 by rfl,
    coeff_two_mul_skewAvoidEvenSeries, coeff_zero_skewAvoidHalfSeries]

/-- Setting `t = 0` in `skewRefinedEvenSeries` yields `skewAvoidEvenSeries`. -/
theorem map_eval_zero_skewRefinedEvenSeries :
    PowerSeries.map (Polynomial.evalRingHom 0) skewRefinedEvenSeries = skewAvoidEvenSeries := by
  rw [skewRefinedEvenSeries_def, skewAvoidEvenSeries_def, PowerSeries.map_expand,
    map_eval_zero_skewRefinedHalfSeries]

/-- `skewRefinedEvenSeries` satisfies the `Z = z^2` form of the A128728 cubic equation. -/
theorem skewRefinedEvenSeries_cubic :
    PowerSeries.X ^ 4 * skewRefinedEvenSeries ^ 3 -
      PowerSeries.X ^ 2 * (2 - PowerSeries.X ^ 2) * skewRefinedEvenSeries ^ 2 +
      (1 - PowerSeries.X ^ 4) * skewRefinedEvenSeries - 1 + PowerSeries.X ^ 2 +
      PowerSeries.X ^ 4 - PowerSeries.C Polynomial.X * PowerSeries.X ^ 4 = 0 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) skewRefinedHalfSeries_cubic
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
    PowerSeries.expand_C, map_zero, ← skewRefinedEvenSeries_def] at h; linear_combination h

/-- `skewAvoidEvenSeries` satisfies the `Z = z^2` form of the A128729 cubic equation. -/
theorem skewAvoidEvenSeries_cubic :
    PowerSeries.X ^ 4 * skewAvoidEvenSeries ^ 3 -
      PowerSeries.X ^ 2 * (2 - PowerSeries.X ^ 2) * skewAvoidEvenSeries ^ 2 +
      (1 - PowerSeries.X ^ 4) * skewAvoidEvenSeries - 1 + PowerSeries.X ^ 2 +
      PowerSeries.X ^ 4 = 0 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) skewAvoidHalfSeries_cubic
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.expand_X,
    map_zero, ← skewAvoidEvenSeries_def] at h; linear_combination h

/-- The large Laurent root `u₁(z) = z⁻¹ (1 - z² S(z²)) ∈ ℚ⸨z⸩` of the kernel cubic. -/
noncomputable def kernelRootU1 : LaurentSeries ℚ :=
  HahnSeries.single (-1) 1 *
    ((1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries : PowerSeries ℚ) : LaurentSeries ℚ)

/-- Unfolding lemma for `kernelRootU1`. -/
theorem kernelRootU1_def : kernelRootU1 = HahnSeries.single (-1) 1 *
    ((1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries : PowerSeries ℚ) : LaurentSeries ℚ) := rfl

/-- The `t`-dependent large Laurent root `u₁(z, t) = z⁻¹ (1 - z² R(z², t)) ∈ ℚ(t)⸨z⸩`. -/
noncomputable def kernelRootU1Refined : LaurentSeries (RatFunc ℚ) :=
  HahnSeries.single (-1) 1 * ((1 - PowerSeries.X ^ 2 *
    PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
    PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))

/-- Unfolding lemma for `kernelRootU1Refined`. -/
theorem kernelRootU1Refined_def : kernelRootU1Refined =
    HahnSeries.single (-1) 1 * ((1 - PowerSeries.X ^ 2 *
      PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
      PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) := rfl

private lemma single_one_mul_single_neg_one {R : Type*} [Ring R] :
    (HahnSeries.single (1 : ℤ) (1 : R)) * HahnSeries.single (-1 : ℤ) 1 = 1 := by
  rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]

private lemma coe_X_ne_zero_laurent {R : Type*} [Ring R] [Nontrivial R] :
    ((PowerSeries.X : PowerSeries R) : LaurentSeries R) ≠ 0 := by
  rw [PowerSeries.coe_X]; exact HahnSeries.single_ne_zero one_ne_zero

/-- Expressing `S(z²)` in terms of the large kernel root `u₁`: `(1 - z u₁) / z² = S(z²)`. -/
theorem one_sub_X_mul_kernelRootU1_div_X_sq :
    (1 - ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1) /
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 =
      (skewAvoidEvenSeries : LaurentSeries ℚ) := by
  have hz : (HahnSeries.single (1 : ℤ) (1 : ℚ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (HahnSeries.single_ne_zero one_ne_zero)
  rw [kernelRootU1_def, ← mul_assoc, PowerSeries.coe_X, single_one_mul_single_neg_one, one_mul,
    PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_X, sub_sub_cancel, mul_div_cancel_left₀ _ hz]

/-- Expressing `R(z², t)` in terms of the `t`-dependent kernel root `u₁(z, t)`. -/
theorem one_sub_X_mul_kernelRootU1Refined_div_X_sq :
    (1 - ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) *
          kernelRootU1Refined) /
        ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 2 =
      ((PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
        PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) := by
  have hz : (HahnSeries.single (1 : ℤ) (1 : RatFunc ℚ)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (HahnSeries.single_ne_zero one_ne_zero)
  rw [kernelRootU1Refined_def, ← mul_assoc, PowerSeries.coe_X, single_one_mul_single_neg_one,
    one_mul, PowerSeries.coe_sub, PowerSeries.coe_one, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_X, sub_sub_cancel, mul_div_cancel_left₀ _ hz]

private lemma coeff_kernelRootU1_eq (n : ℤ) :
    kernelRootU1.coeff n = ((1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries : PowerSeries ℚ) :
      LaurentSeries ℚ).coeff (n + 1) := by
  conv_lhs => rw [kernelRootU1_def, show n = (n + 1) + (-1) by omega]
  rw [HahnSeries.coeff_single_mul_add, one_mul]

@[simp, grind =]
theorem coeff_neg_one_kernelRootU1 : kernelRootU1.coeff (-1) = 1 := by
  rw [coeff_kernelRootU1_eq, neg_add_cancel]
  change (((1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries : PowerSeries ℚ) :
    LaurentSeries ℚ).coeff (0 : ℕ)) = 1
  rw [LaurentSeries.coeff_coe_powerSeries]; simp

/-- Coefficients of `kernelRootU1` vanish at all exponents strictly below `-1`. -/
theorem coeff_lt_neg_one_kernelRootU1 {n : ℤ} (hn : n < -1) : kernelRootU1.coeff n = 0 := by
  rw [coeff_kernelRootU1_eq, PowerSeries.coeff_coe, ite_eq_left_iff.mpr (fun _ ↦ by omega)]

@[simp, grind =]
theorem coeff_two_mul_kernelRootU1 (k : ℤ) : kernelRootU1.coeff (2 * k) = 0 := by
  rw [coeff_kernelRootU1_eq, PowerSeries.coeff_coe]
  split_ifs with h
  · rfl
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 * k + 1 = (2 * m + 1 : ℕ) := ⟨Int.toNat k, by omega⟩
    rw [hm, Int.natAbs_natCast, map_sub, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (by omega), zero_sub, neg_eq_zero]
    cases m with
    | zero => rw [mul_zero, zero_add, PowerSeries.coeff_X_pow_mul']; simp
    | succ m =>
      rw [PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
        show 2 * (m + 1) + 1 - 2 = 2 * m + 1 by omega, coeff_two_mul_add_one_skewAvoidEvenSeries]

/-- Odd positive Laurent coefficients of `kernelRootU1` negate `skewAvoidHalfSeries`. -/
theorem coeff_two_mul_add_one_kernelRootU1 (k : ℕ) :
    kernelRootU1.coeff (2 * (k : ℤ) + 1) = -PowerSeries.coeff k skewAvoidHalfSeries := by
  rw [coeff_kernelRootU1_eq, show 2 * (k : ℤ) + 1 + 1 = ((2 * k + 2 : ℕ) : ℤ) by omega,
    LaurentSeries.coeff_coe_powerSeries, map_sub, PowerSeries.coeff_one,
    ite_eq_right_iff.mpr (by omega), zero_sub, PowerSeries.coeff_X_pow_mul',
    ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h), Nat.add_sub_cancel,
    coeff_two_mul_skewAvoidEvenSeries]

@[simp, grind =] theorem coeff_zero_kernelRootU1 : kernelRootU1.coeff 0 = 0 := by
  simpa using coeff_two_mul_kernelRootU1 0
@[simp, grind =] theorem coeff_one_kernelRootU1 : kernelRootU1.coeff 1 = -1 := by
  simpa using coeff_two_mul_add_one_kernelRootU1 0
@[simp, grind =] theorem coeff_three_kernelRootU1 : kernelRootU1.coeff 3 = -1 := by
  simpa [coeff_one_skewAvoidHalfSeries] using coeff_two_mul_add_one_kernelRootU1 1
@[simp, grind =] theorem coeff_five_kernelRootU1 : kernelRootU1.coeff 5 = -2 := by
  simpa [coeff_two_skewAvoidHalfSeries] using coeff_two_mul_add_one_kernelRootU1 2
@[simp, grind =] theorem coeff_seven_kernelRootU1 : kernelRootU1.coeff 7 = -6 := by
  simpa [coeff_three_skewAvoidHalfSeries] using coeff_two_mul_add_one_kernelRootU1 3
@[simp, grind =] theorem coeff_nine_kernelRootU1 : kernelRootU1.coeff 9 = -20 := by
  simpa [coeff_four_skewAvoidHalfSeries] using coeff_two_mul_add_one_kernelRootU1 4
@[simp, grind =] theorem coeff_eleven_kernelRootU1 : kernelRootU1.coeff 11 = -71 := by
  simpa [coeff_five_skewAvoidHalfSeries] using coeff_two_mul_add_one_kernelRootU1 5
@[simp, grind =] theorem coeff_thirteen_kernelRootU1 : kernelRootU1.coeff 13 = -262 := by
  simpa [coeff_six_skewAvoidHalfSeries] using coeff_two_mul_add_one_kernelRootU1 6

/-- Algebraic equivalence transforming the `a`-refined kernel cubic in `u` into the `Z = z^2`
half-length cubic in `U` under `1 - z * u = z ^ 2 * U` over any commutative ring with
non-zero-divisor `z`. -/
theorem kernelCubicRefined_iff_halfCubic {R : Type*} [CommRing R] {a z u U : R}
    (hz : z ∈ nonZeroDivisors R) (huU : 1 - z * u = z ^ 2 * U) :
    2 * z * u - z ^ 4 - u ^ 2 + z ^ 4 * a - u * z ^ 3 + z * u ^ 3 - u ^ 2 * z ^ 2 = 0 ↔
      z ^ 4 * U ^ 3 - z ^ 2 * (2 - z ^ 2) * U ^ 2 + (1 - z ^ 4) * U - 1 + z ^ 2 + z ^ 4 -
        a * z ^ 4 = 0 := by
  have hzu : z * u = 1 - z ^ 2 * U := by linear_combination -huU
  have hid :
      z ^ 2 * (2 * z * u - z ^ 4 - u ^ 2 + z ^ 4 * a - u * z ^ 3 + z * u ^ 3 - u ^ 2 * z ^ 2) =
        -(z ^ 2 * (z ^ 4 * U ^ 3 - z ^ 2 * (2 - z ^ 2) * U ^ 2 + (1 - z ^ 4) * U - 1 + z ^ 2 +
          z ^ 4 - a * z ^ 4)) := by
    calc z ^ 2 * (2 * z * u - z ^ 4 - u ^ 2 + z ^ 4 * a - u * z ^ 3 + z * u ^ 3 - u ^ 2 * z ^ 2)
          = 2 * z ^ 2 * (z * u) - z ^ 6 - (z * u) ^ 2 + z ^ 6 * a - z ^ 4 * (z * u) +
              (z * u) ^ 3 - z ^ 2 * (z * u) ^ 2 := by ring
      _ = 2 * z ^ 2 * (1 - z ^ 2 * U) - z ^ 6 - (1 - z ^ 2 * U) ^ 2 + z ^ 6 * a -
            z ^ 4 * (1 - z ^ 2 * U) + (1 - z ^ 2 * U) ^ 3 - z ^ 2 * (1 - z ^ 2 * U) ^ 2 := by
            rw [hzu]
      _ = _ := by ring
  have hz2 : z ^ 2 ∈ nonZeroDivisors R := Submonoid.pow_mem (nonZeroDivisors R) hz 2
  constructor <;> intro h
  · have h' : -(z ^ 2 * (z ^ 4 * U ^ 3 - z ^ 2 * (2 - z ^ 2) * U ^ 2 + (1 - z ^ 4) * U - 1 +
        z ^ 2 + z ^ 4 - a * z ^ 4)) = 0 := by rw [← hid, h, mul_zero]
    exact (mem_nonZeroDivisors_iff_left.mp hz2) _ (neg_eq_zero.mp h')
  · have h' : z ^ 2 * (2 * z * u - z ^ 4 - u ^ 2 + z ^ 4 * a - u * z ^ 3 + z * u ^ 3 -
        u ^ 2 * z ^ 2) = 0 := by rw [hid, h, mul_zero, neg_zero]
    exact (mem_nonZeroDivisors_iff_left.mp hz2) _ h'

/-- Algebraic equivalence transforming the kernel cubic in `u` into the `Z = z^2` half-length
cubic in `U` under `1 - z * u = z ^ 2 * U` over any commutative ring with non-zero-divisor `z`. -/
theorem kernelCubic_iff_halfCubic {R : Type*} [CommRing R] {z u U : R}
    (hz : z ∈ nonZeroDivisors R) (huU : 1 - z * u = z ^ 2 * U) :
    -u ^ 2 + z * u ^ 3 + 2 * z * u - u ^ 2 * z ^ 2 - u * z ^ 3 - z ^ 4 = 0 ↔
      z ^ 4 * U ^ 3 - z ^ 2 * (2 - z ^ 2) * U ^ 2 + (1 - z ^ 4) * U - 1 + z ^ 2 + z ^ 4 = 0 := by
  have h1 : -u ^ 2 + z * u ^ 3 + 2 * z * u - u ^ 2 * z ^ 2 - u * z ^ 3 - z ^ 4 =
      2 * z * u - z ^ 4 - u ^ 2 + z ^ 4 * 0 - u * z ^ 3 + z * u ^ 3 - u ^ 2 * z ^ 2 := by ring
  rw [h1, kernelCubicRefined_iff_halfCubic (a := (0 : R)) hz huU]
  simp only [zero_mul, sub_zero]

/-- The large Laurent root `kernelRootU1` satisfies the kernel cubic equation in `ℚ⸨z⸩`. -/
theorem kernelRootU1_eq :
    -kernelRootU1 ^ 2 +
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1 ^ 3 +
        2 * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * kernelRootU1 -
        kernelRootU1 ^ 2 * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 -
        kernelRootU1 * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 3 -
        ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 4 = 0 := by
  let z : LaurentSeries ℚ := ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)
  have hz : z ∈ nonZeroDivisors (LaurentSeries ℚ) :=
    mem_nonZeroDivisors_of_ne_zero coe_X_ne_zero_laurent
  have huU : 1 - z * kernelRootU1 = z ^ 2 * (skewAvoidEvenSeries : LaurentSeries ℚ) := by
    rw [← one_sub_X_mul_kernelRootU1_div_X_sq,
      mul_div_cancel₀ _ (pow_ne_zero 2 coe_X_ne_zero_laurent)]
  change -kernelRootU1 ^ 2 + z * kernelRootU1 ^ 3 + 2 * z * kernelRootU1 -
    kernelRootU1 ^ 2 * z ^ 2 - kernelRootU1 * z ^ 3 - z ^ 4 = 0
  rw [kernelCubic_iff_halfCubic hz huU]
  have hc := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) skewAvoidEvenSeries_cubic
  simpa [z, map_ofNat, PowerSeries.coe_zero, PowerSeries.coe_one, PowerSeries.coe_add,
    PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_pow] using hc

/-- The `t`-dependent large Laurent root `kernelRootU1Refined` satisfies the refined kernel cubic
equation in `ℚ(t)⸨z⸩`. -/
theorem kernelRootU1Refined_eq :
    2 * ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) *
          kernelRootU1Refined -
        ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 4 -
        kernelRootU1Refined ^ 2 +
        ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 4 *
          HahnSeries.C RatFunc.X -
        kernelRootU1Refined *
          ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 3 +
        ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) *
          kernelRootU1Refined ^ 3 -
        kernelRootU1Refined ^ 2 *
          ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 2 = 0 := by
  let z : LaurentSeries (RatFunc ℚ) :=
    ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))
  have hz : z ∈ nonZeroDivisors (LaurentSeries (RatFunc ℚ)) :=
    mem_nonZeroDivisors_of_ne_zero coe_X_ne_zero_laurent
  let U : LaurentSeries (RatFunc ℚ) :=
    ((PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) skewRefinedEvenSeries :
      PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))
  have huU : 1 - z * kernelRootU1Refined = z ^ 2 * U := by
    dsimp only [U]
    rw [← one_sub_X_mul_kernelRootU1Refined_div_X_sq,
      mul_div_cancel₀ _ (pow_ne_zero 2 coe_X_ne_zero_laurent)]
  change 2 * z * kernelRootU1Refined - z ^ 4 - kernelRootU1Refined ^ 2 +
    z ^ 4 * HahnSeries.C RatFunc.X - kernelRootU1Refined * z ^ 3 + z * kernelRootU1Refined ^ 3 -
    kernelRootU1Refined ^ 2 * z ^ 2 = 0
  rw [kernelCubicRefined_iff_halfCubic hz huU]
  have hc1 := congrArg (PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)))
    skewRefinedEvenSeries_cubic
  have hc2 := congrArg (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)) hc1
  simpa [z, U, map_ofNat, PowerSeries.coe_zero, PowerSeries.coe_one, PowerSeries.coe_add,
    PowerSeries.coe_sub, PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_C,
    PowerSeries.map_X, PowerSeries.map_C, RatFunc.algebraMap_X] using hc2

private lemma coeff_sq_of_constantCoeff_zero {A : Type*} [CommRing A] {f : PowerSeries A}
    (hf : PowerSeries.constantCoeff f = 0) (k : ℕ) :
    PowerSeries.coeff (k + 1) (f ^ 2) =
      ∑ i : Fin k, PowerSeries.coeff (i + 1) f * PowerSeries.coeff (k - i) f := by
  rw [coeff_sq_eq_sum_fin, Fin.sum_univ_succ, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, zero_mul, zero_add]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
  | succ k =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_succ, Fin.val_last, Fin.val_castSucc]
    have h0 : PowerSeries.coeff (k + 1 + 1 - (k + 1 + 1)) f = 0 := by
      rw [tsub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf]
    rw [h0, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show k + 1 + 1 - (i + 1) = k + 1 - i by omega]

/-- Coefficient recursion for the perturbation series `w₂` in `u₂ = z (2 + w₂)`. -/
noncomputable def kernelW2Coeff {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) : ℕ → A :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ↦ match n with
    | 0 => fun _ ↦ 0
    | 1 => fun _ ↦ 0
    | m + 2 => fun f ↦ algebraMap ℚ A (1 / 2) * (
        -(∑ i : Fin (m + 1), f (i + 1) (show (i : ℕ) + 1 < m + 2 from by have := i.isLt; omega) *
            f (m + 1 - i) (show m + 1 - i < m + 2 from by have := i.isLt; omega)) +
        (∑ i : Fin (m + 1), (∑ j : Fin (i + 1),
            f j (show (j : ℕ) < m + 2 from by have := i.isLt; have := j.isLt; omega) *
              f (i - j) (show (i : ℕ) - j < m + 2 from by have := i.isLt; have := j.isLt; omega)) *
            f (m - i) (show m - i < m + 2 from by have := i.isLt; omega)) +
        5 * (∑ i : Fin (m + 1), f i (show (i : ℕ) < m + 2 from by have := i.isLt; omega) *
            f (m - i) (show m - i < m + 2 from by have := i.isLt; omega)) +
        7 * f m (show m < m + 2 from by omega) + if m = 0 then 1 + a else 0)

@[simp, grind =]
theorem kernelW2Coeff_zero {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    kernelW2Coeff a 0 = 0 := by dsimp only [kernelW2Coeff]; rw [WellFounded.fix_eq]

@[simp, grind =]
theorem kernelW2Coeff_one {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    kernelW2Coeff a 1 = 0 := by dsimp only [kernelW2Coeff]; rw [WellFounded.fix_eq]

/-- Step `(m + 2)` recursion for `kernelW2Coeff`. -/
theorem kernelW2Coeff_add_two {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) (m : ℕ) :
    kernelW2Coeff a (m + 2) = algebraMap ℚ A (1 / 2) * (
      -(∑ i : Fin (m + 1), kernelW2Coeff a (i + 1) * kernelW2Coeff a (m + 1 - i)) +
      (∑ i : Fin (m + 1), (∑ j : Fin (i + 1), kernelW2Coeff a j * kernelW2Coeff a (i - j)) *
          kernelW2Coeff a (m - i)) +
      5 * (∑ i : Fin (m + 1), kernelW2Coeff a i * kernelW2Coeff a (m - i)) +
      7 * kernelW2Coeff a m + if m = 0 then 1 + a else 0) := by
  dsimp only [kernelW2Coeff]; rw [WellFounded.fix_eq]

/-- Perturbation series `w₂` solving `2 w₂ = -w₂² + X² ((2 + w₂)³ - (2 + w₂)² - (2 + w₂) -
C (1 - a))`. -/
noncomputable def kernelW2 {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) : PowerSeries A :=
  PowerSeries.mk (kernelW2Coeff a)

@[simp, grind =]
theorem coeff_kernelW2 {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) (n : ℕ) :
    PowerSeries.coeff n (kernelW2 a) = kernelW2Coeff a n := PowerSeries.coeff_mk _ _

@[simp, grind =]
theorem constantCoeff_kernelW2 {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    PowerSeries.constantCoeff (kernelW2 a) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_kernelW2, kernelW2Coeff_zero]

private lemma two_mul_algebraMap_half {A : Type*} [CommRing A] [Algebra ℚ A] (x : A) :
    (2 : A) * (algebraMap ℚ A (1 / 2) * x) = x := by
  rw [← mul_assoc, ← map_ofNat (algebraMap ℚ A) 2, ← map_mul]; norm_num

private lemma kernelW2_eq {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    2 * kernelW2 a = -(kernelW2 a) ^ 2 + PowerSeries.X ^ 2 *
      ((2 + kernelW2 a) ^ 3 - (2 + kernelW2 a) ^ 2 - (2 + kernelW2 a) - PowerSeries.C (1 - a)) := by
  have hrew : -(kernelW2 a) ^ 2 + PowerSeries.X ^ 2 * ((2 + kernelW2 a) ^ 3 - (2 + kernelW2 a) ^ 2 -
      (2 + kernelW2 a) - PowerSeries.C (1 - a)) = -(kernelW2 a) ^ 2 + PowerSeries.X ^ 2 *
      (kernelW2 a ^ 3 + 5 * kernelW2 a ^ 2 + 7 * kernelW2 a + PowerSeries.C (1 + a)) := by
    simp only [map_sub, map_add, map_one]; ring
  rw [hrew]; ext n; rcases n with _ | _ | m
  · simp
  · rw [PowerSeries.coeff_ofNat_mul, coeff_kernelW2, kernelW2Coeff_one, mul_zero, map_add,
      map_neg, coeff_sq_of_constantCoeff_zero (constantCoeff_kernelW2 a) 0, Finset.univ_eq_empty,
      Finset.sum_empty, neg_zero, zero_add, PowerSeries.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
  · rw [PowerSeries.coeff_ofNat_mul, coeff_kernelW2, kernelW2Coeff_add_two,
      two_mul_algebraMap_half, map_add, map_neg,
      coeff_sq_of_constantCoeff_zero (constantCoeff_kernelW2 a), PowerSeries.coeff_X_pow_mul']
    simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega, map_add,
      PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_C, coeff_cube_eq_sum_fin,
      coeff_sq_eq_sum_fin, coeff_kernelW2]
    split_ifs <;> ring

/-- Coefficient recursion for the factor `v₃` in `u₃ = z³ v₃`. -/
noncomputable def kernelV3Coeff {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) : ℕ → A :=
  WellFounded.fix Nat.lt_wfRel.wf fun n f ↦
    algebraMap ℚ A (1 / 2) * ((if n = 0 then 1 - a else 0) +
      (if h2 : 2 ≤ n then f (n - 2) (show n - 2 < n from by omega) +
        ∑ i : Fin (n - 2 + 1), f i (show (i : ℕ) < n from by have := i.isLt; omega) *
          f (n - 2 - i) (show n - 2 - i < n from by have := i.isLt; omega) else 0) +
      (if h4 : 4 ≤ n then ∑ i : Fin (n - 4 + 1),
        f i (show (i : ℕ) < n from by have := i.isLt; omega) *
          f (n - 4 - i) (show n - 4 - i < n from by have := i.isLt; omega) else 0) -
      (if h6 : 6 ≤ n then ∑ i : Fin (n - 6 + 1),
        (∑ j : Fin (i + 1), f j (show (j : ℕ) < n from by have := i.isLt; have := j.isLt; omega) *
          f (i - j) (show (i : ℕ) - j < n from by have := i.isLt; have := j.isLt; omega)) *
        f (n - 6 - i) (show n - 6 - i < n from by have := i.isLt; omega) else 0))

/-- Recursive unfolding formula for `kernelV3Coeff`. -/
theorem kernelV3Coeff_eq {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) (n : ℕ) :
    kernelV3Coeff a n =
      algebraMap ℚ A (1 / 2) * ((if n = 0 then 1 - a else 0) +
        (if 2 ≤ n then kernelV3Coeff a (n - 2) +
          ∑ i : Fin (n - 2 + 1), kernelV3Coeff a i * kernelV3Coeff a (n - 2 - i) else 0) +
        (if 4 ≤ n then
          ∑ i : Fin (n - 4 + 1), kernelV3Coeff a i * kernelV3Coeff a (n - 4 - i) else 0) -
        (if 6 ≤ n then ∑ i : Fin (n - 6 + 1),
          (∑ j : Fin (i + 1), kernelV3Coeff a j * kernelV3Coeff a (i - j)) *
            kernelV3Coeff a (n - 6 - i) else 0)) := by
  dsimp only [kernelV3Coeff]; rw [WellFounded.fix_eq]; simp only [dite_eq_ite]

/-- Factor series `v₃` solving `2 v₃ = C (1 - a) + X² v₃ + (1 + X²) X² v₃² - X⁶ v₃³`. -/
noncomputable def kernelV3 {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) : PowerSeries A :=
  PowerSeries.mk (kernelV3Coeff a)

@[simp, grind =]
theorem coeff_kernelV3 {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) (n : ℕ) :
    PowerSeries.coeff n (kernelV3 a) = kernelV3Coeff a n := PowerSeries.coeff_mk _ _

private lemma kernelV3_eq {A : Type*} [CommRing A] [Algebra ℚ A] (a : A) :
    2 * kernelV3 a = PowerSeries.C (1 - a) + PowerSeries.X ^ 2 * kernelV3 a +
      (1 + PowerSeries.X ^ 2) * PowerSeries.X ^ 2 * kernelV3 a ^ 2 -
      PowerSeries.X ^ 6 * kernelV3 a ^ 3 := by
  have hrew : PowerSeries.C (1 - a) + PowerSeries.X ^ 2 * kernelV3 a +
      (1 + PowerSeries.X ^ 2) * PowerSeries.X ^ 2 * kernelV3 a ^ 2 -
      PowerSeries.X ^ 6 * kernelV3 a ^ 3 = PowerSeries.C (1 - a) +
      (PowerSeries.X ^ 2 * kernelV3 a + PowerSeries.X ^ 2 * kernelV3 a ^ 2) +
      PowerSeries.X ^ 4 * kernelV3 a ^ 2 - PowerSeries.X ^ 6 * kernelV3 a ^ 3 := by ring
  rw [hrew]; ext n
  rw [PowerSeries.coeff_ofNat_mul, coeff_kernelV3, kernelV3Coeff_eq, two_mul_algebraMap_half]
  simp only [map_sub, map_add, PowerSeries.coeff_C, PowerSeries.coeff_X_pow_mul',
    coeff_sq_eq_sum_fin, coeff_cube_eq_sum_fin, coeff_kernelV3]
  split_ifs <;> ring

/-- The `t`-dependent second root `u₂(z, t) ∈ (ℚ[t])⟦z⟧` of the refined kernel cubic. -/
noncomputable def kernelRootU2Refined : PowerSeries (Polynomial ℚ) :=
  PowerSeries.X * (2 + kernelW2 Polynomial.X)

/-- Unfolding lemma for `kernelRootU2Refined`. -/
theorem kernelRootU2Refined_def :
    kernelRootU2Refined = PowerSeries.X * (2 + kernelW2 Polynomial.X) := rfl

/-- The `t`-dependent third root `u₃(z, t) ∈ (ℚ[t])⟦z⟧` of the refined kernel cubic. -/
noncomputable def kernelRootU3Refined : PowerSeries (Polynomial ℚ) :=
  PowerSeries.X ^ 3 * kernelV3 Polynomial.X

/-- Unfolding lemma for `kernelRootU3Refined`. -/
theorem kernelRootU3Refined_def :
    kernelRootU3Refined = PowerSeries.X ^ 3 * kernelV3 Polynomial.X := rfl

/-- The second root `u₂(z) ∈ ℚ⟦z⟧` of the kernel cubic, specialized at `t = 0`. -/
noncomputable def kernelRootU2 : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 0) kernelRootU2Refined

/-- Unfolding lemma for `kernelRootU2`. -/
theorem kernelRootU2_def :
    kernelRootU2 = PowerSeries.map (Polynomial.evalRingHom 0) kernelRootU2Refined := rfl

/-- The third root `u₃(z) ∈ ℚ⟦z⟧` of the kernel cubic, specialized at `t = 0`. -/
noncomputable def kernelRootU3 : PowerSeries ℚ :=
  PowerSeries.map (Polynomial.evalRingHom 0) kernelRootU3Refined

/-- Unfolding lemma for `kernelRootU3`. -/
theorem kernelRootU3_def :
    kernelRootU3 = PowerSeries.map (Polynomial.evalRingHom 0) kernelRootU3Refined := rfl

/-- Setting `t = 0` in `kernelRootU2Refined` yields `kernelRootU2`. -/
theorem map_eval_zero_kernelRootU2Refined :
    PowerSeries.map (Polynomial.evalRingHom 0) kernelRootU2Refined = kernelRootU2 := rfl

/-- Setting `t = 0` in `kernelRootU3Refined` yields `kernelRootU3`. -/
theorem map_eval_zero_kernelRootU3Refined :
    PowerSeries.map (Polynomial.evalRingHom 0) kernelRootU3Refined = kernelRootU3 := rfl

@[simp, grind =]
theorem constantCoeff_kernelRootU2Refined : PowerSeries.constantCoeff kernelRootU2Refined = 0 := by
  rw [kernelRootU2Refined_def, map_mul, PowerSeries.constantCoeff_X, zero_mul]

@[simp, grind =]
theorem constantCoeff_kernelRootU3Refined : PowerSeries.constantCoeff kernelRootU3Refined = 0 := by
  rw [kernelRootU3Refined_def, map_mul, map_pow, PowerSeries.constantCoeff_X,
    zero_pow (by decide), zero_mul]

@[simp, grind =]
theorem constantCoeff_kernelRootU2 : PowerSeries.constantCoeff kernelRootU2 = 0 := by
  rw [kernelRootU2_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelRootU2Refined, map_zero]

@[simp, grind =]
theorem constantCoeff_kernelRootU3 : PowerSeries.constantCoeff kernelRootU3 = 0 := by
  rw [kernelRootU3_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelRootU3Refined, map_zero]

@[simp, grind =]
theorem coeff_one_kernelRootU2Refined : PowerSeries.coeff 1 kernelRootU2Refined = 2 := by
  rw [kernelRootU2Refined_def, PowerSeries.coeff_succ_X_mul, map_add, coeff_kernelW2,
    kernelW2Coeff_zero, add_zero, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C]; simp

@[simp, grind =]
theorem coeff_one_kernelRootU2 : PowerSeries.coeff 1 kernelRootU2 = 2 := by
  rw [kernelRootU2_def, PowerSeries.coeff_map, coeff_one_kernelRootU2Refined]; simp

@[simp, grind =]
theorem coeff_three_kernelRootU2 : PowerSeries.coeff 3 kernelRootU2 = 1 / 2 := by
  rw [kernelRootU2_def, PowerSeries.coeff_map, kernelRootU2Refined_def,
    PowerSeries.coeff_succ_X_mul, map_add, ← map_ofNat PowerSeries.C 2, PowerSeries.coeff_C]
  simp [coeff_kernelW2, kernelW2Coeff_add_two]

@[simp, grind =]
theorem coeff_one_kernelRootU3Refined : PowerSeries.coeff 1 kernelRootU3Refined = 0 := by
  rw [kernelRootU3Refined_def, PowerSeries.coeff_X_pow_mul',
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]

@[simp, grind =]
theorem coeff_one_kernelRootU3 : PowerSeries.coeff 1 kernelRootU3 = 0 := by
  rw [kernelRootU3_def, PowerSeries.coeff_map, coeff_one_kernelRootU3Refined, map_zero]

@[simp, grind =]
theorem coeff_three_kernelRootU3 : PowerSeries.coeff 3 kernelRootU3 = 1 / 2 := by
  rw [kernelRootU3_def, PowerSeries.coeff_map, kernelRootU3Refined_def,
    PowerSeries.coeff_X_pow_mul', ite_eq_left_iff.mpr (fun h ↦ absurd le_rfl h), tsub_self,
    coeff_kernelV3, kernelV3Coeff_eq]; simp

/-- `kernelRootU2Refined` satisfies the refined kernel cubic in `(ℚ[t])⟦z⟧`. -/
theorem kernelRootU2Refined_eq :
    2 * PowerSeries.X * kernelRootU2Refined - PowerSeries.X ^ 4 - kernelRootU2Refined ^ 2 +
      PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X -
      kernelRootU2Refined * PowerSeries.X ^ 3 + PowerSeries.X * kernelRootU2Refined ^ 3 -
      kernelRootU2Refined ^ 2 * PowerSeries.X ^ 2 = 0 := by
  have hw := kernelW2_eq (Polynomial.X : Polynomial ℚ)
  rw [kernelRootU2Refined_def]
  simp only [map_sub, map_one] at hw ⊢
  linear_combination -PowerSeries.X ^ 2 * hw

/-- `kernelRootU3Refined` satisfies the refined kernel cubic in `(ℚ[t])⟦z⟧`. -/
theorem kernelRootU3Refined_eq :
    2 * PowerSeries.X * kernelRootU3Refined - PowerSeries.X ^ 4 - kernelRootU3Refined ^ 2 +
      PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X -
      kernelRootU3Refined * PowerSeries.X ^ 3 + PowerSeries.X * kernelRootU3Refined ^ 3 -
      kernelRootU3Refined ^ 2 * PowerSeries.X ^ 2 = 0 := by
  have hv := kernelV3_eq (Polynomial.X : Polynomial ℚ)
  rw [kernelRootU3Refined_def]
  simp only [map_sub, map_one] at hv ⊢
  linear_combination PowerSeries.X ^ 4 * hv

private lemma eval_zero_kernelCubic_of_refined {u : PowerSeries (Polynomial ℚ)}
    (hu : 2 * PowerSeries.X * u - PowerSeries.X ^ 4 - u ^ 2 +
      PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X - u * PowerSeries.X ^ 3 +
      PowerSeries.X * u ^ 3 - u ^ 2 * PowerSeries.X ^ 2 = 0) :
    -(PowerSeries.map (Polynomial.evalRingHom (0 : ℚ)) u) ^ 2 +
      PowerSeries.X * (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ)) u) ^ 3 +
      2 * PowerSeries.X * (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ)) u) -
      (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ)) u) ^ 2 * PowerSeries.X ^ 2 -
      (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ)) u) * PowerSeries.X ^ 3 -
      PowerSeries.X ^ 4 = 0 := by
  have h := congrArg (PowerSeries.map (Polynomial.evalRingHom (0 : ℚ))) hu
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat, PowerSeries.map_X, PowerSeries.map_C,
    Polynomial.coe_evalRingHom, Polynomial.eval_X, map_zero, mul_zero] at h
  linear_combination h

/-- `kernelRootU2` satisfies the kernel cubic in `ℚ⟦z⟧`. -/
theorem kernelRootU2_eq :
    -kernelRootU2 ^ 2 + PowerSeries.X * kernelRootU2 ^ 3 + 2 * PowerSeries.X * kernelRootU2 -
      kernelRootU2 ^ 2 * PowerSeries.X ^ 2 - kernelRootU2 * PowerSeries.X ^ 3 -
      PowerSeries.X ^ 4 = 0 :=
  eval_zero_kernelCubic_of_refined kernelRootU2Refined_eq

/-- `kernelRootU3` satisfies the kernel cubic in `ℚ⟦z⟧`. -/
theorem kernelRootU3_eq :
    -kernelRootU3 ^ 2 + PowerSeries.X * kernelRootU3 ^ 3 + 2 * PowerSeries.X * kernelRootU3 -
      kernelRootU3 ^ 2 * PowerSeries.X ^ 2 - kernelRootU3 * PowerSeries.X ^ 3 -
      PowerSeries.X ^ 4 = 0 :=
  eval_zero_kernelCubic_of_refined kernelRootU3Refined_eq

private lemma kernelCubic_poly_factorization {L : Type*} [CommRing L] [IsDomain L]
    {a z r₁ r₂ r₃ : L} (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃)
    (hr₁ : 2 * z * r₁ - z ^ 4 - r₁ ^ 2 + z ^ 4 * a - r₁ * z ^ 3 + z * r₁ ^ 3 -
      r₁ ^ 2 * z ^ 2 = 0)
    (hr₂ : 2 * z * r₂ - z ^ 4 - r₂ ^ 2 + z ^ 4 * a - r₂ * z ^ 3 + z * r₂ ^ 3 -
      r₂ ^ 2 * z ^ 2 = 0)
    (hr₃ : 2 * z * r₃ - z ^ 4 - r₃ ^ 2 + z ^ 4 * a - r₃ * z ^ 3 + z * r₃ ^ 3 -
      r₃ ^ 2 * z ^ 2 = 0) :
    Polynomial.C (2 * z) * Polynomial.X - Polynomial.C (z ^ 4) - Polynomial.X ^ 2 +
        Polynomial.C (z ^ 4 * a) - Polynomial.X * Polynomial.C (z ^ 3) +
        Polynomial.C z * Polynomial.X ^ 3 - Polynomial.X ^ 2 * Polynomial.C (z ^ 2) =
      Polynomial.C z * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
        (Polynomial.X - Polynomial.C r₃) := by
  classical
  let P : Polynomial L :=
    Polynomial.C (2 * z) * Polynomial.X - Polynomial.C (z ^ 4) - Polynomial.X ^ 2 +
      Polynomial.C (z ^ 4 * a) - Polynomial.X * Polynomial.C (z ^ 3) +
      Polynomial.C z * Polynomial.X ^ 3 - Polynomial.X ^ 2 * Polynomial.C (z ^ 2)
  let Q : Polynomial L :=
    Polynomial.C z * (Polynomial.X - Polynomial.C r₁) * (Polynomial.X - Polynomial.C r₂) *
      (Polynomial.X - Polynomial.C r₃)
  let D : Polynomial L := P - Q
  have hQ_exp :
      Q = Polynomial.C z * Polynomial.X ^ 3 -
          Polynomial.C (z * (r₁ + r₂ + r₃)) * Polynomial.X ^ 2 +
          Polynomial.C (z * (r₁ * r₂ + r₁ * r₃ + r₂ * r₃)) * Polynomial.X -
          Polynomial.C (z * r₁ * r₂ * r₃) := by simp only [Q, map_add, map_mul]; ring
  have hD_deg : D.natDegree ≤ 2 := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro n hn
    simp only [D, P, hQ_exp, Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_mul_C, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> first | omega | ring
  have hP_eval : ∀ r : L,
      P.eval r = 2 * z * r - z ^ 4 - r ^ 2 + z ^ 4 * a - r * z ^ 3 + z * r ^ 3 -
        r ^ 2 * z ^ 2 := fun r ↦ by simp [P]
  have hD_zero : D = 0 := by
    by_contra hne
    have hsub : ({r₁, r₂, r₃} : Finset L) ⊆ D.roots.toFinset := by
      intro x hx; rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
      rcases Finset.mem_insert.mp hx with rfl | hx
      · simp [D, hP_eval, hr₁, Q]
      · rcases Finset.mem_insert.mp hx with rfl | hx
        · simp [D, hP_eval, hr₂, Q]
        · rw [Finset.mem_singleton.mp hx]; simp [D, hP_eval, hr₃, Q]
    have hcard : ({r₁, r₂, r₃} : Finset L).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [h23]
      · simp [h12, h13]
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le D.roots)
    have hroots := Polynomial.card_roots' D
    omega
  exact sub_eq_zero.mp hD_zero

private noncomputable def laurentMap {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    LaurentSeries R →+* LaurentSeries S where
  toFun f := f.map φ
  map_one' := HahnSeries.map_one φ.toMonoidWithZeroHom
  map_zero' := HahnSeries.map_zero φ.toZeroHom
  map_add' _ _ := HahnSeries.map_add φ.toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul φ.toNonUnitalRingHom

private lemma laurentMap_coe {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (f : PowerSeries R) : laurentMap φ (f : LaurentSeries R) =
      ((PowerSeries.map φ f : PowerSeries S) : LaurentSeries S) := by
  ext n; change φ ((f : LaurentSeries R).coeff n) =
    ((PowerSeries.map φ f : PowerSeries S) : LaurentSeries S).coeff n
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map]
  | negSucc n => simp only [PowerSeries.coeff_coe, Int.negSucc_lt_zero, ↓reduceIte, map_zero]

private lemma laurentMap_X {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    laurentMap φ ((PowerSeries.X : PowerSeries R) : LaurentSeries R) =
      ((PowerSeries.X : PowerSeries S) : LaurentSeries S) := by
  rw [laurentMap_coe, PowerSeries.map_X]

private lemma ne_of_coeff_neg_one_one {K : Type*} [Field K] {u₁ u₂ : LaurentSeries K}
    (h1 : u₁.coeff (-1) = 1) (h2 : u₂.coeff (-1) = 0) : u₁ ≠ u₂ := by
  intro h; have hc := congrArg (fun x : LaurentSeries K ↦ x.coeff (-1)) h
  rw [h1, h2] at hc; exact one_ne_zero hc

private lemma coe_laurent_cubic_of_powerSeries {u : PowerSeries ℚ}
    (hu : -u ^ 2 + PowerSeries.X * u ^ 3 + 2 * PowerSeries.X * u -
      u ^ 2 * PowerSeries.X ^ 2 - u * PowerSeries.X ^ 3 - PowerSeries.X ^ 4 = 0) :
    2 * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * (u : LaurentSeries ℚ) -
      ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 4 - (u : LaurentSeries ℚ) ^ 2 +
      ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 4 * 0 -
      (u : LaurentSeries ℚ) * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 3 +
      ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * (u : LaurentSeries ℚ) ^ 3 -
      (u : LaurentSeries ℚ) ^ 2 * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2 = 0 := by
  have h := congrArg (HahnSeries.ofPowerSeries ℤ ℚ) hu
  simp only [map_ofNat, PowerSeries.coe_zero, PowerSeries.coe_neg, PowerSeries.coe_sub,
    PowerSeries.coe_add, PowerSeries.coe_mul, PowerSeries.coe_pow] at h; linear_combination h

/-- **Complete factorization of the kernel cubic** in `(ℚ⸨z⸩)[u]`. -/
theorem kernelPoly_factorization :
    -Polynomial.X ^ 2 +
        Polynomial.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) * Polynomial.X ^ 3 +
        Polynomial.C (2 * ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)) * Polynomial.X -
        Polynomial.X ^ 2 * Polynomial.C (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 2) -
        Polynomial.X * Polynomial.C (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 3) -
        Polynomial.C (((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) ^ 4) =
      Polynomial.C ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) *
        (Polynomial.X - Polynomial.C kernelRootU1) *
        (Polynomial.X - Polynomial.C (kernelRootU2 : LaurentSeries ℚ)) *
        (Polynomial.X - Polynomial.C (kernelRootU3 : LaurentSeries ℚ)) := by
  let z : LaurentSeries ℚ := ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ)
  have hu1 : 2 * z * kernelRootU1 - z ^ 4 - kernelRootU1 ^ 2 + z ^ 4 * 0 -
      kernelRootU1 * z ^ 3 + z * kernelRootU1 ^ 3 - kernelRootU1 ^ 2 * z ^ 2 = 0 := by
    linear_combination kernelRootU1_eq
  have h12 : kernelRootU1 ≠ (kernelRootU2 : LaurentSeries ℚ) :=
    ne_of_coeff_neg_one_one coeff_neg_one_kernelRootU1
      (by simp only [PowerSeries.coeff_coe, show (-1 : ℤ) < 0 by decide, ↓reduceIte])
  have h13 : kernelRootU1 ≠ (kernelRootU3 : LaurentSeries ℚ) :=
    ne_of_coeff_neg_one_one coeff_neg_one_kernelRootU1
      (by simp only [PowerSeries.coeff_coe, show (-1 : ℤ) < 0 by decide, ↓reduceIte])
  have h23 : (kernelRootU2 : LaurentSeries ℚ) ≠ (kernelRootU3 : LaurentSeries ℚ) := by
    intro h; have hc := congrArg (fun x : LaurentSeries ℚ ↦ x.coeff 1) h
    change ((kernelRootU2 : LaurentSeries ℚ).coeff (1 : ℕ)) =
      ((kernelRootU3 : LaurentSeries ℚ).coeff (1 : ℕ)) at hc
    rw [LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries,
      coeff_one_kernelRootU2, coeff_one_kernelRootU3] at hc; norm_num at hc
  have hfac := kernelCubic_poly_factorization (a := (0 : LaurentSeries ℚ)) h12 h13 h23 hu1
    (coe_laurent_cubic_of_powerSeries kernelRootU2_eq)
    (coe_laurent_cubic_of_powerSeries kernelRootU3_eq)
  simp only [mul_zero, Polynomial.C_0, add_zero] at hfac; linear_combination hfac

/-- **Complete factorization of the `t`-refined kernel cubic** in `(ℚ(t)⸨z⸩)[u]`. -/
theorem kernelPolyRefined_factorization :
    Polynomial.C (2 * ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))) *
        Polynomial.X -
      Polynomial.C (((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 4) -
      Polynomial.X ^ 2 +
      Polynomial.C (((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 4 *
        HahnSeries.C RatFunc.X) -
      Polynomial.X *
        Polynomial.C (((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 3) +
      Polynomial.C ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) *
        Polynomial.X ^ 3 -
      Polynomial.X ^ 2 *
        Polynomial.C (((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) ^ 2) =
      Polynomial.C ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)) *
        (Polynomial.X - Polynomial.C kernelRootU1Refined) *
        (Polynomial.X - Polynomial.C
          ((PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) kernelRootU2Refined :
            PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))) *
        (Polynomial.X - Polynomial.C
          ((PowerSeries.map (algebraMap (Polynomial ℚ) (RatFunc ℚ)) kernelRootU3Refined :
            PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))) := by
  let z : LaurentSeries (RatFunc ℚ) :=
    ((PowerSeries.X : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))
  let ι : Polynomial ℚ →+* RatFunc ℚ := algebraMap (Polynomial ℚ) (RatFunc ℚ)
  let lift (w : PowerSeries (Polynomial ℚ)) : LaurentSeries (RatFunc ℚ) :=
    ((PowerSeries.map ι w : PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))
  have hu_map {w : PowerSeries (Polynomial ℚ)}
      (hw : 2 * PowerSeries.X * w - PowerSeries.X ^ 4 - w ^ 2 +
        PowerSeries.X ^ 4 * PowerSeries.C Polynomial.X - w * PowerSeries.X ^ 3 +
        PowerSeries.X * w ^ 3 - w ^ 2 * PowerSeries.X ^ 2 = 0) :
      2 * z * lift w - z ^ 4 - (lift w) ^ 2 + z ^ 4 * HahnSeries.C RatFunc.X - lift w * z ^ 3 +
        z * (lift w) ^ 3 - (lift w) ^ 2 * z ^ 2 = 0 := by
    have h2 := congrArg (HahnSeries.ofPowerSeries ℤ (RatFunc ℚ)) (congrArg (PowerSeries.map ι) hw)
    simpa [z, lift, ι, map_ofNat, PowerSeries.coe_zero, PowerSeries.coe_sub, PowerSeries.coe_add,
      PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_C, PowerSeries.map_X,
      PowerSeries.map_C, RatFunc.algebraMap_X] using h2
  have hu1_neg : kernelRootU1Refined.coeff (-1) = 1 := by
    rw [kernelRootU1Refined_def]
    have hc := HahnSeries.coeff_single_mul_add (r := (1 : RatFunc ℚ))
      (x := ((1 - PowerSeries.X ^ 2 * PowerSeries.map ι skewRefinedEvenSeries :
        PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ))) (a := (0 : ℤ)) (b := (-1 : ℤ))
    rw [zero_add, one_mul] at hc; rw [hc]
    change (((1 - PowerSeries.X ^ 2 * PowerSeries.map ι skewRefinedEvenSeries :
      PowerSeries (RatFunc ℚ)) : LaurentSeries (RatFunc ℚ)).coeff (0 : ℕ)) = 1
    rw [LaurentSeries.coeff_coe_powerSeries]; simp
  have h12 : kernelRootU1Refined ≠ lift kernelRootU2Refined :=
    ne_of_coeff_neg_one_one hu1_neg
      (by simp only [lift, PowerSeries.coeff_coe, show (-1 : ℤ) < 0 by decide, ↓reduceIte])
  have h13 : kernelRootU1Refined ≠ lift kernelRootU3Refined :=
    ne_of_coeff_neg_one_one hu1_neg
      (by simp only [lift, PowerSeries.coeff_coe, show (-1 : ℤ) < 0 by decide, ↓reduceIte])
  have h23 : lift kernelRootU2Refined ≠ lift kernelRootU3Refined := by
    intro h; have hc := congrArg (fun x : LaurentSeries (RatFunc ℚ) ↦ x.coeff 1) h
    change (lift kernelRootU2Refined).coeff (1 : ℕ) = (lift kernelRootU3Refined).coeff (1 : ℕ) at hc
    simp only [lift, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_map,
      coeff_one_kernelRootU2Refined, coeff_one_kernelRootU3Refined, map_ofNat, map_zero] at hc
    norm_num at hc
  exact kernelCubic_poly_factorization h12 h13 h23 kernelRootU1Refined_eq
    (hu_map kernelRootU2Refined_eq) (hu_map kernelRootU3Refined_eq)

/-- **Root classification**: over any field `K` of characteristic zero, every Laurent series
`u : K⸨z⸩` satisfying the kernel cubic equals the image of `kernelRootU1`, `kernelRootU2`, or
`kernelRootU3`. -/
theorem eq_u1_or_u2_or_u3_of_kernelCubic {K : Type*} [Field K] [CharZero K] {u : LaurentSeries K}
    (hu : -u ^ 2 + ((PowerSeries.X : PowerSeries K) : LaurentSeries K) * u ^ 3 +
      2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) * u -
      u ^ 2 * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 2 -
      u * ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 3 -
      ((PowerSeries.X : PowerSeries K) : LaurentSeries K) ^ 4 = 0) :
    u = kernelRootU1.map (Rat.castHom K) ∨
      u = ((kernelRootU2.map (Rat.castHom K) : PowerSeries K) : LaurentSeries K) ∨
      u = ((kernelRootU3.map (Rat.castHom K) : PowerSeries K) : LaurentSeries K) := by
  let φ : LaurentSeries ℚ →+* LaurentSeries K := laurentMap (Rat.castHom K)
  let z : LaurentSeries K := ((PowerSeries.X : PowerSeries K) : LaurentSeries K)
  let r₁ : LaurentSeries K := φ kernelRootU1
  let r₂ : LaurentSeries K := ((kernelRootU2.map (Rat.castHom K) : PowerSeries K) : LaurentSeries K)
  let r₃ : LaurentSeries K := ((kernelRootU3.map (Rat.castHom K) : PowerSeries K) : LaurentSeries K)
  have hr₂_eq : r₂ = φ (kernelRootU2 : LaurentSeries ℚ) := (laurentMap_coe _ _).symm
  have hr₃_eq : r₃ = φ (kernelRootU3 : LaurentSeries ℚ) := (laurentMap_coe _ _).symm
  have hfac0 := congrArg (Polynomial.map φ) kernelPoly_factorization
  have hφ_z : φ ((PowerSeries.X : PowerSeries ℚ) : LaurentSeries ℚ) = z := laurentMap_X _
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_neg, Polynomial.map_mul,
    Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.map_ofNat, map_mul,
    map_pow, map_ofNat, hφ_z, ← hr₂_eq, ← hr₃_eq] at hfac0
  have heval := congrArg (Polynomial.eval u) hfac0
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_neg, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat] at heval
  have hLHS : -u ^ 2 + z * u ^ 3 + 2 * z * u - u ^ 2 * z ^ 2 - u * z ^ 3 - z ^ 4 = 0 := by
    linear_combination hu
  rw [hLHS] at heval
  rcases mul_eq_zero.mp heval.symm with h12 | h3
  · rcases mul_eq_zero.mp h12 with hz1 | h2
    · rcases mul_eq_zero.mp hz1 with hz0 | h1
      · exact absurd hz0 coe_X_ne_zero_laurent
      · exact Or.inl (sub_eq_zero.mp h1)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h2))
  · exact Or.inr (Or.inr (sub_eq_zero.mp h3))

/-- Explicit bivariate power series inverse of `u - u₁` in `(ℚ⟦z⟧)⟦u⟧`. -/
noncomputable def invSubKernelRootU1 : PowerSeries (PowerSeries ℚ) :=
  PowerSeries.mk fun k ↦
    -(PowerSeries.X * (1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries)⁻¹) ^ (k + 1)

/-- Unfolding lemma for `invSubKernelRootU1`. -/
theorem invSubKernelRootU1_def : invSubKernelRootU1 = PowerSeries.mk fun k ↦
    -(PowerSeries.X * (1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries)⁻¹) ^ (k + 1) := rfl

@[simp, grind =]
theorem coeff_invSubKernelRootU1 (k : ℕ) :
    PowerSeries.coeff k invSubKernelRootU1 =
      -(PowerSeries.X * (1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries)⁻¹) ^ (k + 1) :=
  PowerSeries.coeff_mk _ _

/-- The factor `u - u₁` admits the bivariate power-series inverse `invSubKernelRootU1` in
`(ℚ⟦z⟧)⟦u⟧` when embedded into `(ℚ⸨z⸩)⟦u⟧`. -/
theorem invSubKernelRootU1_mul_X_sub_C :
    (PowerSeries.X - PowerSeries.C kernelRootU1) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) invSubKernelRootU1 = 1 := by
  let V : PowerSeries ℚ := 1 - PowerSeries.X ^ 2 * skewAvoidEvenSeries
  have hV_inv : V * V⁻¹ = 1 := PowerSeries.mul_inv_cancel V (by simp [V])
  let r : LaurentSeries ℚ := ((PowerSeries.X * V⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)
  have hr_u1 : r * kernelRootU1 = 1 := by
    rw [kernelRootU1_def]
    calc r * (HahnSeries.single (-1) 1 * (V : LaurentSeries ℚ))
        = (HahnSeries.single 1 1 * ((V⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)) *
            (HahnSeries.single (-1) 1 * (V : LaurentSeries ℚ)) := by simp [r, PowerSeries.coe_mul]
      _ = (HahnSeries.single 1 (1 : ℚ) * HahnSeries.single (-1) 1) *
            ((V : LaurentSeries ℚ) * ((V⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ)) := by ring
      _ = 1 * ((V * V⁻¹ : PowerSeries ℚ) : LaurentSeries ℚ) := by
          rw [single_one_mul_single_neg_one, PowerSeries.coe_mul]
      _ = 1 := by rw [hV_inv, PowerSeries.coe_one, mul_one]
  have hmap : PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) invSubKernelRootU1 =
      PowerSeries.mk fun k ↦ -(r ^ (k + 1)) := by
    apply PowerSeries.ext; intro k
    rw [PowerSeries.coeff_map, coeff_invSubKernelRootU1, PowerSeries.coeff_mk]
    change (HahnSeries.ofPowerSeries ℤ ℚ) (-(PowerSeries.X * V⁻¹) ^ (k + 1)) = -(r ^ (k + 1))
    rw [map_neg, map_pow]
  rw [hmap]; apply PowerSeries.ext; intro k
  cases k with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_sub,
      PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, zero_sub,
      PowerSeries.constantCoeff_mk, map_one, neg_mul_neg]
    rw [pow_one, mul_comm kernelRootU1 r, hr_u1]
  | succ k =>
    rw [PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), sub_mul, map_sub,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, mul_neg, sub_neg_eq_add, pow_succ' r (k + 1),
      ← mul_assoc kernelRootU1 r (r ^ (k + 1)), mul_comm kernelRootU1 r, hr_u1, one_mul,
      neg_add_cancel]

/-- In `(ℚ⸨z⸩)⟦u⟧`, `u - u₁` is a unit whose inverse lies in the image of `(ℚ⟦z⟧)⟦u⟧`. -/
theorem isUnit_X_sub_C_kernelRootU1 : IsUnit (PowerSeries.X - PowerSeries.C kernelRootU1) :=
  ⟨⟨PowerSeries.X - PowerSeries.C kernelRootU1,
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℚ) invSubKernelRootU1,
      invSubKernelRootU1_mul_X_sub_C,
      (mul_comm _ _).trans invSubKernelRootU1_mul_X_sub_C⟩, rfl⟩

private lemma not_isUnit_X_sub_C_of_constantCoeff_zero {R : Type*} [CommRing R] [Nontrivial R]
    {u : PowerSeries R} (hu : PowerSeries.constantCoeff u = 0) :
    ¬IsUnit (PowerSeries.X - PowerSeries.C u) := by
  intro h; have hc := PowerSeries.isUnit_constantCoeff _ (PowerSeries.isUnit_constantCoeff _ h)
  simp only [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, hu, sub_zero] at hc
  exact not_isUnit_zero hc

/-- In `(ℚ⟦z⟧)⟦u⟧`, `u - u₂` is not a unit because its `(0, 0)`-coefficient vanishes. -/
theorem not_isUnit_X_sub_C_kernelRootU2 :
    ¬IsUnit (PowerSeries.X - PowerSeries.C kernelRootU2) :=
  not_isUnit_X_sub_C_of_constantCoeff_zero constantCoeff_kernelRootU2

/-- In `(ℚ⟦z⟧)⟦u⟧`, `u - u₃` is not a unit because its `(0, 0)`-coefficient vanishes. -/
theorem not_isUnit_X_sub_C_kernelRootU3 :
    ¬IsUnit (PowerSeries.X - PowerSeries.C kernelRootU3) :=
  not_isUnit_X_sub_C_of_constantCoeff_zero constantCoeff_kernelRootU3

private lemma not_exists_bivariate_inv_of_constantCoeff_zero {K : Type*} [Field K]
    {u : PowerSeries K} (hu : PowerSeries.constantCoeff u = 0) :
    ¬∃ g : PowerSeries (PowerSeries K),
      (PowerSeries.X - PowerSeries.C (u : LaurentSeries K)) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) g = 1 := by
  rintro ⟨g, hg⟩
  have h1 :
      PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)
          ((PowerSeries.X - PowerSeries.C u) * g) =
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) 1 := by
    simp only [map_mul, map_sub, PowerSeries.map_X, PowerSeries.map_C, map_one]; exact hg
  have hmul : (PowerSeries.X - PowerSeries.C u) * g = 1 :=
    PowerSeries.map_injective _ HahnSeries.ofPowerSeries_injective h1
  have hc := PowerSeries.isUnit_constantCoeff _
    (PowerSeries.isUnit_constantCoeff _ (IsUnit.of_mul_eq_one g hmul))
  simp only [map_sub, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C, hu,
    sub_zero] at hc
  exact not_isUnit_zero hc

/-- Over any field `K` of characteristic zero, `1 / (u - u₂)` has no bivariate power-series
expansion around `(0, 0)`. -/
theorem not_exists_bivariate_inv_X_sub_C_kernelRootU2 {K : Type*} [Field K] [CharZero K] :
    ¬∃ g : PowerSeries (PowerSeries K),
      (PowerSeries.X - PowerSeries.C
        ((PowerSeries.map (Rat.castHom K) kernelRootU2 : PowerSeries K) : LaurentSeries K)) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) g = 1 :=
  not_exists_bivariate_inv_of_constantCoeff_zero <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelRootU2, map_zero]

/-- Over any field `K` of characteristic zero, `1 / (u - u₃)` has no bivariate power-series
expansion around `(0, 0)`. -/
theorem not_exists_bivariate_inv_X_sub_C_kernelRootU3 {K : Type*} [Field K] [CharZero K] :
    ¬∃ g : PowerSeries (PowerSeries K),
      (PowerSeries.X - PowerSeries.C
        ((PowerSeries.map (Rat.castHom K) kernelRootU3 : PowerSeries K) : LaurentSeries K)) *
        PowerSeries.map (HahnSeries.ofPowerSeries ℤ K) g = 1 :=
  not_exists_bivariate_inv_of_constantCoeff_zero <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_kernelRootU3, map_zero]

end Part2

section Part3

private lemma derivative_ofNat_eq_zero {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.derivative (ofNat(n) : PowerSeries R) = 0 := by
  rw [← map_ofNat PowerSeries.C n, PowerSeries.derivative_C]

/-- **Second-order linear ODE** satisfied by `S := skewAvoidHalfSeries` over `ℚ`. -/
theorem skewAvoidHalfSeries_ode :
    31 * PowerSeries.X - 8 - 15 * PowerSeries.X * skewAvoidHalfSeries -
      (2 * PowerSeries.X - 1) *
        (44 * PowerSeries.X ^ 3 + 15 * PowerSeries.X ^ 2 - 48 * PowerSeries.X + 8) *
        (PowerSeries.derivative skewAvoidHalfSeries) -
      PowerSeries.X * (11 * PowerSeries.X ^ 2 + 16 * PowerSeries.X - 4) *
        (2 * PowerSeries.X - 1) ^ 2 *
        (PowerSeries.derivative (PowerSeries.derivative skewAvoidHalfSeries)) = 0 := by
  set S : PowerSeries ℚ := skewAvoidHalfSeries
  set S' : PowerSeries ℚ := PowerSeries.derivative S
  set S'' : PowerSeries ℚ := PowerSeries.derivative S'
  have hE : PowerSeries.X ^ 2 * S ^ 3 - PowerSeries.X * (2 - PowerSeries.X) * S ^ 2 +
      (1 - PowerSeries.X ^ 2) * S - 1 + PowerSeries.X + PowerSeries.X ^ 2 = 0 :=
    skewAvoidHalfSeries_cubic
  set E_z : PowerSeries ℚ :=
    2 * PowerSeries.X * S ^ 3 - (2 - 2 * PowerSeries.X) * S ^ 2 - 2 * PowerSeries.X * S + 1 +
      2 * PowerSeries.X
  set E_S : PowerSeries ℚ :=
    3 * PowerSeries.X ^ 2 * S ^ 2 - 2 * PowerSeries.X * (2 - PowerSeries.X) * S +
      (1 - PowerSeries.X ^ 2)
  set E_zz : PowerSeries ℚ := 2 * S ^ 3 + 2 * S ^ 2 - 2 * S + 2
  set E_zS : PowerSeries ℚ :=
    6 * PowerSeries.X * S ^ 2 - 2 * (2 - 2 * PowerSeries.X) * S - 2 * PowerSeries.X
  set E_SS : PowerSeries ℚ := 6 * PowerSeries.X ^ 2 * S - 2 * PowerSeries.X * (2 - PowerSeries.X)
  have hD1_raw := congrArg (PowerSeries.derivative (R := ℚ)) hE
  have hD1 : E_z + E_S * S' = 0 := by
    simp only [map_add, map_sub, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, PowerSeries.derivative_one, derivative_ofNat_eq_zero,
      smul_eq_mul] at hD1_raw
    norm_num at hD1_raw; linear_combination hD1_raw
  have hD2_raw := congrArg (PowerSeries.derivative (R := ℚ)) hD1
  have hD2 : E_zz + 2 * E_zS * S' + E_SS * S' ^ 2 + E_S * S'' = 0 := by
    simp only [E_z, E_S, map_add, map_sub, Derivation.leibniz, PowerSeries.derivative_pow,
      PowerSeries.derivative_X, PowerSeries.derivative_one, derivative_ofNat_eq_zero,
      smul_eq_mul] at hD2_raw
    norm_num at hD2_raw; linear_combination hD2_raw
  have h1 : E_S * S' + E_z = 0 := by linear_combination hD1
  have h2 : E_S ^ 3 * S'' - (-E_S ^ 2 * E_zz + 2 * E_S * E_zS * E_z - E_SS * E_z ^ 2) = 0 := by
    linear_combination E_S ^ 2 * hD2 + (-E_S * E_SS * S' - 2 * E_S * E_zS + E_SS * E_z) * hD1
  set Q : PowerSeries ℚ :=
    (16 - 55 * PowerSeries.X - 160 * PowerSeries.X ^ 2 + 308 * PowerSeries.X ^ 3 +
      386 * PowerSeries.X ^ 4 - 481 * PowerSeries.X ^ 5 - 692 * PowerSeries.X ^ 6 +
      264 * PowerSeries.X ^ 7) +
    (16 - 176 * PowerSeries.X + 404 * PowerSeries.X ^ 2 + 984 * PowerSeries.X ^ 3 -
      1658 * PowerSeries.X ^ 4 - 1000 * PowerSeries.X ^ 5 + 1616 * PowerSeries.X ^ 6 +
      1056 * PowerSeries.X ^ 7) * S +
    (-56 * PowerSeries.X + 512 * PowerSeries.X ^ 2 - 1160 * PowerSeries.X ^ 3 -
      1808 * PowerSeries.X ^ 4 + 3122 * PowerSeries.X ^ 5 - 728 * PowerSeries.X ^ 6 -
      528 * PowerSeries.X ^ 7) * S ^ 2 +
    (64 * PowerSeries.X ^ 2 - 544 * PowerSeries.X ^ 3 + 1144 * PowerSeries.X ^ 4 +
      1828 * PowerSeries.X ^ 5 - 1840 * PowerSeries.X ^ 6 + 352 * PowerSeries.X ^ 7) * S ^ 3 +
    (-24 * PowerSeries.X ^ 3 + 192 * PowerSeries.X ^ 4 - 333 * PowerSeries.X ^ 5 -
      852 * PowerSeries.X ^ 6 + 264 * PowerSeries.X ^ 7) * S ^ 4
  have h_prod :
      E_S ^ 3 * (31 * PowerSeries.X - 8 - 15 * PowerSeries.X * S -
        (2 * PowerSeries.X - 1) *
          (44 * PowerSeries.X ^ 3 + 15 * PowerSeries.X ^ 2 - 48 * PowerSeries.X + 8) * S' -
        PowerSeries.X * (11 * PowerSeries.X ^ 2 + 16 * PowerSeries.X - 4) *
          (2 * PowerSeries.X - 1) ^ 2 * S'') = 0 := by
    linear_combination Q * hE + (-E_S ^ 2 * (2 * PowerSeries.X - 1) *
      (44 * PowerSeries.X ^ 3 + 15 * PowerSeries.X ^ 2 - 48 * PowerSeries.X + 8)) * h1 +
      (-PowerSeries.X * (11 * PowerSeries.X ^ 2 + 16 * PowerSeries.X - 4) *
        (2 * PowerSeries.X - 1) ^ 2) * h2
  have hES_ne : E_S ≠ 0 := by
    intro h0; have hc := congrArg PowerSeries.constantCoeff h0; simp [E_S] at hc
  exact (mul_eq_zero.mp h_prod).resolve_left (pow_ne_zero 3 hES_ne)

/-- **Fourth-order polynomial linear recurrence** for the coefficients `s k` of
`skewAvoidHalfSeries` for all `n : ℕ`. -/
theorem skewAvoidHalfSeries_coeff_recurrence (n : ℕ) :
    -44 * (n : ℚ) * (n + 1) * PowerSeries.coeff n skewAvoidHalfSeries -
      2 * (n + 1) * (10 * n - 7) * PowerSeries.coeff (n + 1) skewAvoidHalfSeries +
      3 * (115 + 106 * n + 23 * n ^ 2) * PowerSeries.coeff (n + 2) skewAvoidHalfSeries -
      32 * (n + 4) * (n + 3) * PowerSeries.coeff (n + 3) skewAvoidHalfSeries +
      4 * (n + 5) * (n + 4) * PowerSeries.coeff (n + 4) skewAvoidHalfSeries = 0 := by
  have hode : (31 * PowerSeries.X - 8) - 15 * (PowerSeries.X * skewAvoidHalfSeries) +
      (8 * PowerSeries.derivative skewAvoidHalfSeries -
        64 * (PowerSeries.X * PowerSeries.derivative skewAvoidHalfSeries) +
        111 * (PowerSeries.X ^ 2 * PowerSeries.derivative skewAvoidHalfSeries) +
        14 * (PowerSeries.X ^ 3 * PowerSeries.derivative skewAvoidHalfSeries) -
        88 * (PowerSeries.X ^ 4 * PowerSeries.derivative skewAvoidHalfSeries)) +
      (4 * (PowerSeries.X * PowerSeries.derivative (PowerSeries.derivative skewAvoidHalfSeries)) -
        32 * (PowerSeries.X ^ 2 *
          PowerSeries.derivative (PowerSeries.derivative skewAvoidHalfSeries)) +
        69 * (PowerSeries.X ^ 3 *
          PowerSeries.derivative (PowerSeries.derivative skewAvoidHalfSeries)) -
        20 * (PowerSeries.X ^ 4 *
          PowerSeries.derivative (PowerSeries.derivative skewAvoidHalfSeries)) -
        44 * (PowerSeries.X ^ 5 *
          PowerSeries.derivative (PowerSeries.derivative skewAvoidHalfSeries))) = 0 := by
    linear_combination skewAvoidHalfSeries_ode
  have hc := congrArg (PowerSeries.coeff (n + 3)) hode
  have h31 : PowerSeries.coeff (n + 3) (31 * PowerSeries.X - 8 : PowerSeries ℚ) = 0 := by
    rw [map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_X, ite_eq_right_iff.mpr (by omega),
      mul_zero, zero_sub, neg_eq_zero, ← map_ofNat PowerSeries.C 8, PowerSeries.coeff_C,
      ite_eq_right_iff.mpr (by omega)]
  simp only [map_add, map_sub, map_zero, PowerSeries.coeff_ofNat_mul, h31, zero_sub] at hc
  rcases n with _ | _ | n
  · simp only [Nat.zero_add, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative] at hc; norm_num at hc ⊢
  · simp only [Nat.reduceAdd, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative] at hc; norm_num at hc ⊢
  · rw [show n + 2 + 3 = (n + 4) + 1 by omega] at hc
    simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X_pow_mul'] at hc
    simp only [show 2 ≤ n + 4 + 1 by omega, show 3 ≤ n + 4 + 1 by omega,
      show 4 ≤ n + 4 + 1 by omega, show 5 ≤ n + 4 + 1 by omega, ↓reduceIte,
      show n + 4 + 1 - 2 = n + 3 by omega, show n + 4 + 1 - 3 = n + 2 by omega,
      show n + 4 + 1 - 4 = n + 1 by omega, show n + 4 + 1 - 5 = n by omega,
      PowerSeries.coeff_derivative] at hc
    push_cast at hc ⊢; linear_combination hc

/-- `skewAvoidHalfSeries` is D-finite over `ℚ`. -/
theorem isDFinite_skewAvoidHalfSeries : PowerSeries.IsDFinite ℚ skewAvoidHalfSeries := by
  refine PowerSeries.isDFinite_iff_pRecursive.mpr ⟨4, ![
    -44 * Polynomial.X * (Polynomial.X + 1), -2 * (Polynomial.X + 1) * (10 * Polynomial.X - 7),
    3 * (115 + 106 * Polynomial.X + 23 * Polynomial.X ^ 2),
    -32 * (Polynomial.X + 4) * (Polynomial.X + 3), 4 * (Polynomial.X + 5) * (Polynomial.X + 4)
  ], ?_, fun n ↦ ?_⟩
  · intro h0; have hev := congrArg (Polynomial.eval (0 : ℚ)) h0; norm_num at hev
  · rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_one]
    simp only [Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
      Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one,
      smul_eq_mul, Nat.reduceAdd, add_zero]
    linear_combination skewAvoidHalfSeries_coeff_recurrence n

end Part3

end Papers.arxiv_2203_10516
