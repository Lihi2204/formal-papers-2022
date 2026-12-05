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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Papers.arxiv_2203_10516.AlgebraicCurve
public import Papers.arxiv_2203_10516.AvoidKernel

import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Singularity Analysis and Coefficient Asymptotics for Skew Dyck Paths Avoiding Up--Down--Left

This module formalizes the singularity analysis, local Puiseux expansions, and asymptotic
enumeration of skew Dyck paths avoiding contiguous `up--down--left` subwords (`arXiv:2203.10516v1`).

## Main declarations

* `Papers.arxiv_2203_10516.skewHalfCubicFun`, `Papers.arxiv_2203_10516.skewHalfCubicDerivSFun`,
  `skewHalfCubicDerivSFun_factor`, `hasDerivAt_skewHalfCubicFun_right`:
  the half-length cubic curve polynomial and its partial derivative with respect to `S`.
* `skewDomSingZ0`, `skewDomSingS0`, `skewSecondSingZ1`,
  `Papers.arxiv_2203_10516.skewDomSingZ0_pos`, `Papers.arxiv_2203_10516.skewDomSingZ0_lt_quarter`,
  `Papers.arxiv_2203_10516.inv_skewDomSingZ0`, `Papers.arxiv_2203_10516.skewDomSingS0_eq`,
  `skewHalfCubicFun_domSing`, `skewHalfCubicDerivSFun_domSing`:
  the dominant singularity `(z₀, S₀) = ((2 / 11) * (3 * √3 - 4), 1 + √3 / 2)` and branch-point
  identities.
* `Papers.arxiv_2203_10516.skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff`,
  `Papers.arxiv_2203_10516.skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff_real`,
  `norm_skewDomSingZ0_lt_of_singular`: complete classification of singular points of
  the cubic curve over `ℂ` and `ℝ`, establishing `z₀` as the unique singularity closest to the
  origin.
* `skewAvoidAnalytic`, `analyticOnNhd_skewAvoidAnalytic`,
  `Papers.arxiv_2203_10516.skewHalfCubicFun_skewAvoidAnalytic`,
  `Papers.arxiv_2203_10516.iteratedDeriv_skewAvoidAnalytic_zero_div_factorial`,
  `hasSum_coeff_skewAvoidHalfSeries_complex`: holomorphic generating function solving
  the cubic equation on `Metric.ball 0 skewDomSingZ0` and matching `skewAvoidHalfSeries`.
* `Papers.arxiv_2203_10516.skewAvoidReal`, `Papers.arxiv_2203_10516.ofReal_skewAvoidReal`,
  `Papers.arxiv_2203_10516.skewHalfCubicFun_skewAvoidReal`,
  `Papers.arxiv_2203_10516.hasSum_coeff_skewAvoidHalfSeries_real`,
  `Papers.arxiv_2203_10516.isEquivalent_skewAvoidReal_sub_domSingS0`,
  `Papers.arxiv_2203_10516.skewDomSingZ0_sub_mul_eq`,
  `Papers.arxiv_2203_10516.isEquivalent_sq_skewAvoidReal_sub_domSingS0`,
  `isEquivalent_sub_domSingZ0_sq_skewAvoidReal`: real analytic generating function on
  `(-z₀, z₀)` and local square-root singular expansions as `z → z₀⁻`.
* `Papers.arxiv_2203_10516.isEquivalent_coeff_skewAvoidHalfSeries`,
  `Papers.arxiv_2203_10516.isEquivalent_skewDyckAvoidSeq`,
  `Papers.arxiv_2203_10516.isEquivalent_card_avoidGeomUDLSkewDyckExcursion`: asymptotic equivalence
  `[z^n] S(z) ~ √(2 + (8 / 9) * √3) * (1 / (2 * √π)) * (2 + (3 / 2) * √3) ^ n * n ^ (-3 / 2)`
  for both the formal power series coefficients and the combinatorial excursion counts.

## Source correspondence

* `main.tex` (arXiv:2203.10516v1), Section 2, subsection
  *Asymptotics* (lines 447–471):
  * Lines 451–457 (dominant singularity `(z₀, S₀)` and closest-to-origin characterization):
    `skewHalfCubicFun`, `skewHalfCubicDerivSFun`, `skewDomSingZ0`, `skewDomSingS0`,
    `skewDomSingS0_eq`, `skewHalfCubicFun_domSing`, `skewHalfCubicDerivSFun_domSing`,
    `skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff`, `norm_skewDomSingZ0_lt_of_singular`.
  * Line 458 (local quadratic expansion of `z - z₀`):
    `isEquivalent_sub_domSingZ0_sq_skewAvoidReal`.
  * Line 462 (rescaled local expansion of `(z₀ - z) * (8 + (43 / 9) * √3)`):
    `skewDomSingZ0_sub_mul_eq`, `isEquivalent_sq_skewAvoidReal_sub_domSingS0`.
  * Line 466 (local square-root expansion of `S(z)`):
    `isEquivalent_skewAvoidReal_sub_domSingS0`.
  * Line 470 (coefficient and excursion asymptotics `[z^n] S`):
    `isEquivalent_coeff_skewAvoidHalfSeries`, `isEquivalent_skewDyckAvoidSeq`,
    `isEquivalent_card_avoidGeomUDLSkewDyckExcursion`.
-/

@[expose] public section

namespace Papers.arxiv_2203_10516

open Filter Asymptotics
open scoped Topology Asymptotics PowerSeries

/-! ### 1. Algebraic curve polynomial, partial derivative, and dominant singularity -/

section DominantSingularity

/-- The bivariate polynomial `z^2 S^3 - z (2 - z) S^2 + (1 - z^2) S - 1 + z + z^2` governing the
half-length generating function of skew Dyck paths avoiding `up--down--left`. -/
def skewHalfCubicFun {R : Type*} [CommRing R] (z S : R) : R :=
  z ^ 2 * S ^ 3 - z * (2 - z) * S ^ 2 + (1 - z ^ 2) * S - 1 + z + z ^ 2

/-- Unfolding lemma for `skewHalfCubicFun`. -/
theorem skewHalfCubicFun_def {R : Type*} [CommRing R] (z S : R) :
    skewHalfCubicFun z S =
      z ^ 2 * S ^ 3 - z * (2 - z) * S ^ 2 + (1 - z ^ 2) * S - 1 + z + z ^ 2 := rfl

@[simp, grind =]
theorem skewHalfCubicFun_zero_left {R : Type*} [CommRing R] (S : R) :
    skewHalfCubicFun 0 S = S - 1 := by
  rw [skewHalfCubicFun_def]; ring

/-- Ring homomorphisms commute with `skewHalfCubicFun`. -/
theorem map_skewHalfCubicFun {R S₀ : Type*} [CommRing R] [CommRing S₀] (f : R →+* S₀) (z S : R) :
    f (skewHalfCubicFun z S) = skewHalfCubicFun (f z) (f S) := by
  simp only [skewHalfCubicFun_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- Partial derivative `3 z^2 S^2 - 2 z (2 - z) S + 1 - z^2` of `skewHalfCubicFun` with respect to
its second argument `S`. -/
def skewHalfCubicDerivSFun {R : Type*} [CommRing R] (z S : R) : R :=
  3 * z ^ 2 * S ^ 2 - 2 * z * (2 - z) * S + 1 - z ^ 2

/-- Unfolding lemma for `skewHalfCubicDerivSFun`. -/
theorem skewHalfCubicDerivSFun_def {R : Type*} [CommRing R] (z S : R) :
    skewHalfCubicDerivSFun z S = 3 * z ^ 2 * S ^ 2 - 2 * z * (2 - z) * S + 1 - z ^ 2 := rfl

@[simp, grind =]
theorem skewHalfCubicDerivSFun_zero_left {R : Type*} [CommRing R] (S : R) :
    skewHalfCubicDerivSFun 0 S = 1 := by
  rw [skewHalfCubicDerivSFun_def]; ring

/-- Ring homomorphisms commute with `skewHalfCubicDerivSFun`. -/
theorem map_skewHalfCubicDerivSFun {R S₀ : Type*} [CommRing R] [CommRing S₀] (f : R →+* S₀)
    (z S : R) :
    f (skewHalfCubicDerivSFun z S) = skewHalfCubicDerivSFun (f z) (f S) := by
  simp only [skewHalfCubicDerivSFun_def, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]

/-- Exact linear factorization of `skewHalfCubicDerivSFun` over any commutative ring. -/
theorem skewHalfCubicDerivSFun_factor {R : Type*} [CommRing R] (z S : R) :
    skewHalfCubicDerivSFun z S = (3 * z * S - (z + 1)) * (z * S - (1 - z)) := by
  rw [skewHalfCubicDerivSFun_def]; ring

/-- Over any nontrivially normed field, `skewHalfCubicDerivSFun z S` is the derivative of
`S ↦ skewHalfCubicFun z S` at `S`. -/
theorem hasDerivAt_skewHalfCubicFun_right {K : Type*} [NontriviallyNormedField K] (z S : K) :
    HasDerivAt (skewHalfCubicFun z) (skewHalfCubicDerivSFun z S) S := by
  unfold skewHalfCubicFun
  rw [skewHalfCubicDerivSFun_def]
  have h1 := (hasDerivAt_pow 3 S).const_mul (z ^ 2)
  have h2 := (hasDerivAt_pow 2 S).const_mul (z * (2 - z))
  have h3 := (hasDerivAt_id S).const_mul (1 - z ^ 2)
  refine (((((h1.sub h2).add h3).sub_const 1).add_const z).add_const (z ^ 2)).congr_deriv ?_
  push_cast; ring

/-- Dominant singularity `z₀ = (2 / 11) * (3 * √3 - 4)` of the `up--down--left`-avoiding skew Dyck
half-length generating function. -/
noncomputable def skewDomSingZ0 : ℝ := (2 / 11) * (3 * Real.sqrt 3 - 4)

/-- Unfolding lemma for `skewDomSingZ0`. -/
theorem skewDomSingZ0_def : skewDomSingZ0 = (2 / 11) * (3 * Real.sqrt 3 - 4) := rfl

/-- Value `S₀ = 1 + √3 / 2` of the half-length generating function at `skewDomSingZ0`. -/
noncomputable def skewDomSingS0 : ℝ := 1 + Real.sqrt 3 / 2

/-- Unfolding lemma for `skewDomSingS0`. -/
theorem skewDomSingS0_def : skewDomSingS0 = 1 + Real.sqrt 3 / 2 := rfl

/-- Second real branch-point root `z₁ = -(2 / 11) * (3 * √3 + 4)` of `11 z^2 + 16 z - 4 = 0`. -/
noncomputable def skewSecondSingZ1 : ℝ := -(2 / 11) * (3 * Real.sqrt 3 + 4)

/-- Unfolding lemma for `skewSecondSingZ1`. -/
theorem skewSecondSingZ1_def : skewSecondSingZ1 = -(2 / 11) * (3 * Real.sqrt 3 + 4) := rfl

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sq_sqrt_three_complex : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast sq_sqrt_three

private lemma sqrt_three_bounds : (1732 / 1000 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 1733 / 1000 := by
  have hsq := sq_sqrt_three
  have hpos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  constructor <;> nlinarith

/-- Positivity of the dominant singularity `skewDomSingZ0`. -/
theorem skewDomSingZ0_pos : 0 < skewDomSingZ0 := by
  rw [skewDomSingZ0_def]; linarith [sqrt_three_bounds.1]

private lemma skewDomSingZ0_lt_twentyTwo_hundredths : skewDomSingZ0 < 22 / 100 := by
  rw [skewDomSingZ0_def]; linarith [sqrt_three_bounds.2]

/-- The dominant singularity `skewDomSingZ0` lies strictly inside `(0, 1 / 4)`. -/
theorem skewDomSingZ0_lt_quarter : skewDomSingZ0 < 1 / 4 := by
  linarith [skewDomSingZ0_lt_twentyTwo_hundredths]

private lemma skewSecondSingZ1_lt_neg_one : skewSecondSingZ1 < -1 := by
  rw [skewSecondSingZ1_def]; linarith [sqrt_three_bounds.1]

/-- Exponential growth rate `z₀⁻¹ = 2 + (3 / 2) * √3` reciprocal to `skewDomSingZ0`. -/
theorem inv_skewDomSingZ0 : skewDomSingZ0⁻¹ = 2 + (3 / 2) * Real.sqrt 3 := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [skewDomSingZ0_def]; linear_combination (9 / 11) * sq_sqrt_three

/-- Relation `S₀ = (z₀ + 1) / (3 * z₀)` linking the dominant singularity coordinates. -/
theorem skewDomSingS0_eq : skewDomSingS0 = (skewDomSingZ0 + 1) / (3 * skewDomSingZ0) := by
  have hz : 3 * skewDomSingZ0 ≠ 0 := by linarith [skewDomSingZ0_pos]
  rw [eq_div_iff hz, skewDomSingS0_def, skewDomSingZ0_def]
  linear_combination (9 / 11) * sq_sqrt_three

private lemma discriminant_quad_factor_real (z : ℝ) :
    11 * z ^ 2 + 16 * z - 4 = 11 * (z - skewDomSingZ0) * (z - skewSecondSingZ1) := by
  rw [skewDomSingZ0_def, skewSecondSingZ1_def]; linear_combination 36 / 11 * sq_sqrt_three

private lemma discriminant_quad_factor_complex (z : ℂ) :
    11 * z ^ 2 + 16 * z - 4 =
      11 * (z - (skewDomSingZ0 : ℂ)) * (z - (skewSecondSingZ1 : ℂ)) := by
  rw [skewDomSingZ0_def, skewSecondSingZ1_def]; push_cast
  linear_combination 36 / 11 * sq_sqrt_three_complex

private lemma three_mul_z0_mul_s0 : 3 * skewDomSingZ0 * skewDomSingS0 = skewDomSingZ0 + 1 := by
  rw [skewDomSingS0_def, skewDomSingZ0_def]; linear_combination (9 / 11) * sq_sqrt_three

private lemma three_mul_z1_mul_s1 :
    3 * skewSecondSingZ1 * (1 - Real.sqrt 3 / 2) = skewSecondSingZ1 + 1 := by
  rw [skewSecondSingZ1_def]; linear_combination (9 / 11) * sq_sqrt_three

private lemma skewHalfCubicFun_elim_first {R : Type*} [CommRing R] {z S : R}
    (h : 3 * z * S = z + 1) :
    27 * z * skewHalfCubicFun z S = (2 * z - 1) * (11 * z ^ 2 + 16 * z - 4) := by
  calc 27 * z * skewHalfCubicFun z S
      = (3 * z * S) ^ 3 - 3 * (2 - z) * (3 * z * S) ^ 2 +
          9 * (1 - z ^ 2) * (3 * z * S) + 27 * z * (-1 + z + z ^ 2) := by
          rw [skewHalfCubicFun_def]; ring
    _ = (z + 1) ^ 3 - 3 * (2 - z) * (z + 1) ^ 2 +
          9 * (1 - z ^ 2) * (z + 1) + 27 * z * (-1 + z + z ^ 2) := by rw [h]
    _ = (2 * z - 1) * (11 * z ^ 2 + 16 * z - 4) := by ring

private lemma skewHalfCubicFun_elim_second {R : Type*} [CommRing R] {z S : R}
    (h : z * S = 1 - z) :
    z * skewHalfCubicFun z S = z ^ 2 * (2 * z - 1) := by
  calc z * skewHalfCubicFun z S
      = (z * S) ^ 3 - (2 - z) * (z * S) ^ 2 + (1 - z ^ 2) * (z * S) +
          z * (-1 + z + z ^ 2) := by rw [skewHalfCubicFun_def]; ring
    _ = (1 - z) ^ 3 - (2 - z) * (1 - z) ^ 2 + (1 - z ^ 2) * (1 - z) +
          z * (-1 + z + z ^ 2) := by rw [h]
    _ = z ^ 2 * (2 * z - 1) := by ring

/-- `(skewDomSingZ0, skewDomSingS0)` lies on the half-length cubic curve. -/
theorem skewHalfCubicFun_domSing : skewHalfCubicFun skewDomSingZ0 skewDomSingS0 = 0 := by
  have hz : 27 * skewDomSingZ0 ≠ 0 := by linarith [skewDomSingZ0_pos]
  refine (mul_eq_zero.mp ?_).resolve_left hz
  rw [skewHalfCubicFun_elim_first three_mul_z0_mul_s0, discriminant_quad_factor_real, sub_self,
    mul_zero, zero_mul, mul_zero]

/-- The partial derivative `skewHalfCubicDerivSFun` vanishes at `(skewDomSingZ0, skewDomSingS0)`. -/
theorem skewHalfCubicDerivSFun_domSing :
    skewHalfCubicDerivSFun skewDomSingZ0 skewDomSingS0 = 0 := by
  rw [skewHalfCubicDerivSFun_factor, three_mul_z0_mul_s0, sub_self, zero_mul]

private lemma skewHalfCubicFun_secondSing :
    skewHalfCubicFun skewSecondSingZ1 (1 - Real.sqrt 3 / 2) = 0 ∧
      skewHalfCubicDerivSFun skewSecondSingZ1 (1 - Real.sqrt 3 / 2) = 0 := by
  refine ⟨?_, ?_⟩
  · have hz1 : 27 * skewSecondSingZ1 ≠ 0 := by linarith [skewSecondSingZ1_lt_neg_one]
    refine (mul_eq_zero.mp ?_).resolve_left hz1
    rw [skewHalfCubicFun_elim_first three_mul_z1_mul_s1, discriminant_quad_factor_real,
      sub_self, mul_zero, mul_zero]
  · rw [skewHalfCubicDerivSFun_factor, three_mul_z1_mul_s1, sub_self, zero_mul]

/-- Complete classification of singular points `(z, S) ∈ ℂ × ℂ` satisfying both
`skewHalfCubicFun z S = 0` and `skewHalfCubicDerivSFun z S = 0`. -/
theorem skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff (z S : ℂ) :
    skewHalfCubicFun z S = 0 ∧ skewHalfCubicDerivSFun z S = 0 ↔
      (z = (skewDomSingZ0 : ℂ) ∧ S = (skewDomSingS0 : ℂ)) ∨
        (z = (skewSecondSingZ1 : ℂ) ∧ S = ((1 - Real.sqrt 3 / 2 : ℝ) : ℂ)) ∨
        (z = (1 / 2 : ℂ) ∧ S = 1) := by
  constructor
  · rintro ⟨hcub, hder⟩
    have hz0 : z ≠ 0 := fun h0 ↦
      one_ne_zero (by rw [h0, skewHalfCubicDerivSFun_zero_left] at hder; exact hder)
    rw [skewHalfCubicDerivSFun_factor] at hder
    rcases mul_eq_zero.mp hder with h1 | h2
    · have h3zS : 3 * z * S = z + 1 := sub_eq_zero.mp h1
      have hprod := skewHalfCubicFun_elim_first h3zS
      rw [hcub, mul_zero, discriminant_quad_factor_complex] at hprod
      rcases mul_eq_zero.mp hprod.symm with hz_half | hquad
      · have hz_eq : z = 1 / 2 := by linear_combination (1 / 2 : ℂ) * hz_half
        subst hz_eq; exact Or.inr (Or.inr ⟨rfl, by linear_combination (2 / 3 : ℂ) * h3zS⟩)
      · rcases mul_eq_zero.mp hquad with h11_z0 | hz1
        · have hz_eq : z = (skewDomSingZ0 : ℂ) :=
            sub_eq_zero.mp ((mul_eq_zero.mp h11_z0).resolve_left (by norm_num))
          subst hz_eq
          have h3 : 3 * (skewDomSingZ0 : ℂ) * (skewDomSingS0 : ℂ) = (skewDomSingZ0 : ℂ) + 1 := by
            exact_mod_cast three_mul_z0_mul_s0
          exact Or.inl ⟨rfl, mul_left_cancel₀ (mul_ne_zero (by norm_num) hz0) (h3zS.trans h3.symm)⟩
        · have hz_eq : z = (skewSecondSingZ1 : ℂ) := sub_eq_zero.mp hz1
          subst hz_eq
          have h3 : 3 * (skewSecondSingZ1 : ℂ) * ((1 - Real.sqrt 3 / 2 : ℝ) : ℂ) =
              (skewSecondSingZ1 : ℂ) + 1 := by exact_mod_cast three_mul_z1_mul_s1
          exact Or.inr (Or.inl ⟨rfl,
            mul_left_cancel₀ (mul_ne_zero (by norm_num) hz0) (h3zS.trans h3.symm)⟩)
    · have hzS : z * S = 1 - z := sub_eq_zero.mp h2
      have hprod := skewHalfCubicFun_elim_second hzS
      rw [hcub, mul_zero] at hprod
      have hlin := (mul_eq_zero.mp hprod.symm).resolve_left (pow_ne_zero 2 hz0)
      have hz_eq : z = 1 / 2 := by linear_combination (1 / 2 : ℂ) * hlin
      subst hz_eq; exact Or.inr (Or.inr ⟨rfl, by linear_combination (2 : ℂ) * hzS⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by simpa using (map_skewHalfCubicFun Complex.ofRealHom skewDomSingZ0
          skewDomSingS0).symm.trans (by rw [skewHalfCubicFun_domSing, map_zero]),
        by simpa using (map_skewHalfCubicDerivSFun Complex.ofRealHom skewDomSingZ0
          skewDomSingS0).symm.trans (by rw [skewHalfCubicDerivSFun_domSing, map_zero])⟩
    · exact ⟨by simpa using (map_skewHalfCubicFun Complex.ofRealHom skewSecondSingZ1
          (1 - Real.sqrt 3 / 2)).symm.trans (by rw [skewHalfCubicFun_secondSing.1, map_zero]),
        by simpa using (map_skewHalfCubicDerivSFun Complex.ofRealHom skewSecondSingZ1
          (1 - Real.sqrt 3 / 2)).symm.trans (by rw [skewHalfCubicFun_secondSing.2, map_zero])⟩
    · rw [skewHalfCubicFun_def, skewHalfCubicDerivSFun_def]; constructor <;> norm_num

/-- Complete classification of singular points `(z, S) ∈ ℝ × ℝ` satisfying both
`skewHalfCubicFun z S = 0` and `skewHalfCubicDerivSFun z S = 0`. -/
theorem skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff_real (z S : ℝ) :
    skewHalfCubicFun z S = 0 ∧ skewHalfCubicDerivSFun z S = 0 ↔
      (z = skewDomSingZ0 ∧ S = skewDomSingS0) ∨
        (z = skewSecondSingZ1 ∧ S = 1 - Real.sqrt 3 / 2) ∨
        (z = 1 / 2 ∧ S = 1) := by
  have hc := skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff (z : ℂ) (S : ℂ)
  have h1 : skewHalfCubicFun (z : ℂ) (S : ℂ) = 0 ↔ skewHalfCubicFun z S = 0 := by
    rw [← Complex.ofReal_zero]
    exact (map_skewHalfCubicFun Complex.ofRealHom z S ▸ Complex.ofReal_inj)
  have h2 : skewHalfCubicDerivSFun (z : ℂ) (S : ℂ) = 0 ↔ skewHalfCubicDerivSFun z S = 0 := by
    rw [← Complex.ofReal_zero]
    exact (map_skewHalfCubicDerivSFun Complex.ofRealHom z S ▸ Complex.ofReal_inj)
  have hhalf : ((z : ℂ) = (1 / 2 : ℂ) ∧ (S : ℂ) = 1) ↔ (z = 1 / 2 ∧ S = 1) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_inj, Complex.ofReal_inj]
  simpa only [h1, h2, Complex.ofReal_inj, hhalf] using hc

/-- **Closest-to-origin characterization of `skewDomSingZ0`.** Every singular point `(z, S) ∈ ℂ × ℂ`
of `skewHalfCubicFun` with `z ≠ skewDomSingZ0` satisfies `‖skewDomSingZ0‖ < ‖z‖`. -/
theorem norm_skewDomSingZ0_lt_of_singular {z S : ℂ}
    (hcub : skewHalfCubicFun z S = 0) (hder : skewHalfCubicDerivSFun z S = 0)
    (hne : z ≠ (skewDomSingZ0 : ℂ)) :
    ‖(skewDomSingZ0 : ℂ)‖ < ‖z‖ := by
  rw [Complex.norm_real, Real.norm_of_nonneg skewDomSingZ0_pos.le]
  rcases (skewHalfCubicFun_eq_zero_and_deriv_eq_zero_iff z S).mp ⟨hcub, hder⟩ with
    ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact absurd rfl hne
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [skewSecondSingZ1_lt_neg_one])]
    linarith [skewDomSingZ0_lt_quarter, skewSecondSingZ1_lt_neg_one]
  · rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith [skewDomSingZ0_lt_quarter]

end DominantSingularity

/-! ### 2. Genus-0 slit-plane uniformization and analytic generating function -/

section Uniformization

private noncomputable def auxQ1 (z : ℂ) : ℂ := (1 - z / (skewSecondSingZ1 : ℂ)) ^ (1 / 2 : ℂ)

private noncomputable def skewZMap (σ : ℂ) : ℂ := (skewDomSingZ0 : ℂ) * (1 - σ ^ 2)

private def skewUniformizationDomain : Set ℂ :=
  {σ : ℂ | skewZMap σ ∈ Metric.ball (0 : ℂ) (1 / 4)}

private lemma isOpen_skewUniformizationDomain : IsOpen skewUniformizationDomain :=
  Metric.isOpen_ball.preimage (continuous_const.mul (continuous_const.sub (continuous_pow 2)))

private lemma zero_mem_skewUniformizationDomain : (0 : ℂ) ∈ skewUniformizationDomain := by
  change (skewDomSingZ0 : ℂ) * (1 - 0 ^ 2) ∈ Metric.ball (0 : ℂ) (1 / 4)
  rw [Metric.mem_ball, dist_zero_right, zero_pow two_ne_zero, sub_zero, mul_one,
    Complex.norm_real, Real.norm_of_nonneg skewDomSingZ0_pos.le]
  exact skewDomSingZ0_lt_quarter

private lemma neg_mem_skewUniformizationDomain {σ : ℂ} (hσ : σ ∈ skewUniformizationDomain) :
    -σ ∈ skewUniformizationDomain := by simpa [skewUniformizationDomain, skewZMap] using hσ

private lemma one_sub_two_mul_ne_zero_of_mem_ball {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) : 1 - 2 * z ≠ 0 := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  intro h0
  have hnorm := congrArg norm (show (2 : ℂ) * z = 1 by linear_combination -h0)
  simp only [norm_mul, Complex.norm_ofNat, norm_one] at hnorm
  linarith

private lemma one_sub_div_z1_mem_slitPlane {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) :
    1 - z / (skewSecondSingZ1 : ℂ) ∈ Complex.slitPlane := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [Complex.mem_slitPlane_iff]; left
  have hz1_norm : 1 < ‖(skewSecondSingZ1 : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith [skewSecondSingZ1_lt_neg_one])]
    linarith [skewSecondSingZ1_lt_neg_one]
  have hdiv : ‖z / (skewSecondSingZ1 : ℂ)‖ < 1 / 4 := by
    rw [norm_div, div_lt_iff₀ (zero_lt_one.trans hz1_norm)]; linarith
  have hre : (z / (skewSecondSingZ1 : ℂ)).re ≤ ‖z / (skewSecondSingZ1 : ℂ)‖ := Complex.re_le_norm _
  simp only [Complex.sub_re, Complex.one_re]; linarith

private lemma analyticOnNhd_auxQ1 : AnalyticOnNhd ℂ auxQ1 (Metric.ball 0 (1 / 4)) := fun _ hz ↦
  (analyticAt_const.sub (analyticAt_id.div analyticAt_const
    (Complex.ofReal_ne_zero.mpr (by linarith [skewSecondSingZ1_lt_neg_one])))).cpow
    analyticAt_const (one_sub_div_z1_mem_slitPlane hz)

private lemma auxQ1_sq (z : ℂ) : auxQ1 z ^ 2 = 1 - z / (skewSecondSingZ1 : ℂ) := by
  rw [auxQ1, one_div]; exact Complex.cpow_ofNat_inv_pow _ 2

private lemma four_mul_one_sub_div_z0_mul_z1 (z : ℂ) :
    4 * (1 - z / (skewDomSingZ0 : ℂ)) * (1 - z / (skewSecondSingZ1 : ℂ)) =
      4 * (1 - 2 * z) ^ 2 - 27 * z ^ 2 := by
  have hz0 : (skewDomSingZ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'
  have hz1 : (skewSecondSingZ1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [skewSecondSingZ1_lt_neg_one])
  have hprod : (skewDomSingZ0 : ℂ) * (skewSecondSingZ1 : ℂ) = -4 / 11 := by
    rw [skewDomSingZ0_def, skewSecondSingZ1_def]; push_cast
    linear_combination -36 / 121 * sq_sqrt_three_complex
  have hsum : (skewDomSingZ0 : ℂ) + (skewSecondSingZ1 : ℂ) = -16 / 11 := by
    rw [skewDomSingZ0_def, skewSecondSingZ1_def]; push_cast; ring
  refine mul_left_cancel₀ (mul_ne_zero hz0 hz1) ?_
  calc (skewDomSingZ0 : ℂ) * (skewSecondSingZ1 : ℂ) *
          (4 * (1 - z / (skewDomSingZ0 : ℂ)) * (1 - z / (skewSecondSingZ1 : ℂ)))
      = 4 * ((skewDomSingZ0 : ℂ) - z) * ((skewSecondSingZ1 : ℂ) - z) := by field_simp
    _ = 4 * ((skewDomSingZ0 : ℂ) * (skewSecondSingZ1 : ℂ) -
          ((skewDomSingZ0 : ℂ) + (skewSecondSingZ1 : ℂ)) * z + z ^ 2) := by ring
    _ = 4 * (-4 / 11 - (-16 / 11) * z + z ^ 2) := by rw [hprod, hsum]
    _ = (-4 / 11) * (4 * (1 - 2 * z) ^ 2 - 27 * z ^ 2) := by ring
    _ = (skewDomSingZ0 : ℂ) * (skewSecondSingZ1 : ℂ) *
          (4 * (1 - 2 * z) ^ 2 - 27 * z ^ 2) := by rw [hprod]

private noncomputable def skewPhi3 (σ : ℂ) : ℂ :=
  (3 * (Real.sqrt 3 : ℂ) * skewZMap σ + 2 * Complex.I * σ * auxQ1 (skewZMap σ)) /
    (2 * (1 - 2 * skewZMap σ))

private lemma skewPhi3_quad {σ : ℂ} (hσ : σ ∈ skewUniformizationDomain) :
    (1 - 2 * skewZMap σ) * (skewPhi3 σ ^ 2 + 1) =
      3 * (Real.sqrt 3 : ℂ) * skewZMap σ * skewPhi3 σ := by
  set z := skewZMap σ
  have h1m2z : 1 - 2 * z ≠ 0 := one_sub_two_mul_ne_zero_of_mem_ball hσ
  have hd : 2 * (1 - 2 * z) ≠ 0 := mul_ne_zero two_ne_zero h1m2z
  have hz0 : (skewDomSingZ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'
  have hsig_sq : σ ^ 2 = 1 - z / (skewDomSingZ0 : ℂ) := by
    change σ ^ 2 = 1 - ((skewDomSingZ0 : ℂ) * (1 - σ ^ 2)) / (skewDomSingZ0 : ℂ)
    field_simp; ring
  have hnum_sq : (2 * (1 - 2 * z) * skewPhi3 σ - 3 * (Real.sqrt 3 : ℂ) * z) ^ 2 =
      27 * z ^ 2 - 4 * (1 - 2 * z) ^ 2 := by
    have hlin : 2 * (1 - 2 * z) * skewPhi3 σ - 3 * (Real.sqrt 3 : ℂ) * z =
        2 * Complex.I * σ * auxQ1 z := by
      dsimp only [skewPhi3, z]; rw [mul_div_cancel₀ _ hd]; ring
    rw [hlin]
    calc (2 * Complex.I * σ * auxQ1 z) ^ 2
        = 4 * Complex.I ^ 2 * σ ^ 2 * auxQ1 z ^ 2 := by ring
      _ = -4 * (1 - z / (skewDomSingZ0 : ℂ)) * (1 - z / (skewSecondSingZ1 : ℂ)) := by
          rw [Complex.I_sq, hsig_sq, auxQ1_sq]; ring
      _ = 27 * z ^ 2 - 4 * (1 - 2 * z) ^ 2 := by
          linear_combination -four_mul_one_sub_div_z0_mul_z1 z
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hd)
  calc 2 * (2 * (1 - 2 * z)) * ((1 - 2 * z) * (skewPhi3 σ ^ 2 + 1))
      = (2 * (1 - 2 * z) * skewPhi3 σ - 3 * (Real.sqrt 3 : ℂ) * z) ^ 2 -
          9 * (Real.sqrt 3 : ℂ) ^ 2 * z ^ 2 + 4 * (1 - 2 * z) ^ 2 +
          2 * (2 * (1 - 2 * z)) * (3 * (Real.sqrt 3 : ℂ) * z * skewPhi3 σ) := by ring
    _ = 2 * (2 * (1 - 2 * z)) * (3 * (Real.sqrt 3 : ℂ) * z * skewPhi3 σ) := by
        rw [hnum_sq, sq_sqrt_three_complex]; ring

private lemma skewPhi3_mem_slitPlane {σ : ℂ} (hσ : σ ∈ skewUniformizationDomain) :
    skewPhi3 σ ∈ Complex.slitPlane := by
  by_contra hnot
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hnot
  set r : ℝ := -(skewPhi3 σ).re
  have hr_nonneg : 0 ≤ r := by linarith [hnot.1]
  have hphi_eq : skewPhi3 σ = -(r : ℂ) := by apply Complex.ext <;> simp [r, hnot.2]
  set z := skewZMap σ
  have h1m2z : 1 - 2 * z ≠ 0 := one_sub_two_mul_ne_zero_of_mem_ball hσ
  have hquad := skewPhi3_quad hσ
  rw [hphi_eq] at hquad
  have hr_pos : 0 < r := by
    rcases hr_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0, Complex.ofReal_zero, neg_zero, zero_pow two_ne_zero, zero_add, mul_one,
        mul_zero] at hquad
      exact (h1m2z hquad).elim
    · exact hpos
  set x : ℝ := r + r⁻¹
  have hx_ge : 2 ≤ x := by
    have : 0 ≤ (r - 1) ^ 2 := sq_nonneg (r - 1)
    have hr_inv : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
    dsimp only [x]; nlinarith
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_sq : (-(r : ℂ)) ^ 2 + 1 = (r : ℂ) * (x : ℂ) := by
    dsimp only [x]; push_cast; field_simp
  rw [hr_sq] at hquad
  have hzx : z * ((2 * x - 3 * Real.sqrt 3 : ℝ) : ℂ) = (x : ℂ) := by
    have hcancel : (1 - 2 * z) * (x : ℂ) = -3 * (Real.sqrt 3 : ℂ) * z :=
      mul_right_cancel₀ hrC (by linear_combination hquad)
    push_cast; linear_combination -hcancel
  have hnorm_eq := congrArg norm hzx
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg (by linarith)] at hnorm_eq
  have hz_lt : ‖z‖ < 1 / 4 := by
    simpa [skewUniformizationDomain, Metric.mem_ball, dist_zero_right, z] using hσ
  have hineq : 4 * x ≤ |2 * x - 3 * Real.sqrt 3| := by
    nlinarith [abs_nonneg (2 * x - 3 * Real.sqrt 3)]
  rcases abs_cases (2 * x - 3 * Real.sqrt 3) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
    linarith [sqrt_three_bounds.1, sqrt_three_bounds.2, hineq, habs]

private noncomputable def skewPhi (σ : ℂ) : ℂ := skewPhi3 σ ^ (1 / 3 : ℂ)

private noncomputable def skewOmega : ℂ := (-1 / 2 : ℂ) - ((Real.sqrt 3 : ℂ) / 2) * Complex.I

private noncomputable def skewPsi (σ : ℂ) : ℂ := skewOmega * skewPhi σ

private noncomputable def skewU (σ : ℂ) : ℂ := skewPsi σ + (skewPsi σ)⁻¹

private noncomputable def skewV (σ : ℂ) : ℂ := skewU σ ^ 2 - 2

private noncomputable def skewT (σ : ℂ) : ℂ :=
  (2 - skewZMap σ + (1 - 2 * skewZMap σ) * skewV σ) / 3

private lemma skewOmega_cube : skewOmega ^ 3 = 1 := by
  rw [skewOmega]
  calc ((-1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) ^ 3
      = -1 / 8 - 3 / 8 * (Real.sqrt 3 : ℂ) * Complex.I -
          3 / 8 * (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2 -
          1 / 8 * ((Real.sqrt 3 : ℂ) ^ 2 * (Real.sqrt 3 : ℂ)) *
            (Complex.I ^ 2 * Complex.I) := by ring
    _ = 1 := by rw [sq_sqrt_three_complex, Complex.I_sq]; ring

private lemma skewOmega_ne_zero : skewOmega ≠ 0 := fun h0 ↦
  zero_ne_one (by have := skewOmega_cube; rw [h0, zero_pow (by decide)] at this; exact this)

private lemma skewOmega_inv :
    skewOmega⁻¹ = (-1 / 2 : ℂ) + ((Real.sqrt 3 : ℂ) / 2) * Complex.I := by
  refine inv_eq_of_mul_eq_one_right ?_; rw [skewOmega]
  calc ((-1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
          ((-1 / 2 : ℂ) + (Real.sqrt 3 : ℂ) / 2 * Complex.I)
      = 1 / 4 - 1 / 4 * (Real.sqrt 3 : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = 1 := by rw [sq_sqrt_three_complex, Complex.I_sq]; ring

private lemma skewPhi_cube (σ : ℂ) : skewPhi σ ^ 3 = skewPhi3 σ := by
  rw [skewPhi, one_div]; exact Complex.cpow_ofNat_inv_pow _ 3

private lemma skewPsi_ne_zero {σ : ℂ} (hσ : σ ∈ skewUniformizationDomain) : skewPsi σ ≠ 0 := by
  refine mul_ne_zero skewOmega_ne_zero fun h0 ↦ ?_
  have hc := skewPhi_cube σ
  rw [h0, zero_pow (by decide)] at hc
  exact Complex.slitPlane_ne_zero (skewPhi3_mem_slitPlane hσ) hc.symm

private lemma analyticOnNhd_skewZMap : AnalyticOnNhd ℂ skewZMap Set.univ := fun _ _ ↦
  analyticAt_const.mul (analyticAt_const.sub (analyticAt_id.pow 2))

private lemma analyticOnNhd_skewPhi3 : AnalyticOnNhd ℂ skewPhi3 skewUniformizationDomain := by
  intro σ hσ
  have hz := analyticOnNhd_skewZMap σ (Set.mem_univ σ)
  have hQ := (analyticOnNhd_auxQ1 (skewZMap σ) hσ).comp hz
  exact ((analyticAt_const.mul hz).add ((analyticAt_const.mul analyticAt_id).mul hQ)).div
    (analyticAt_const.mul (analyticAt_const.sub (analyticAt_const.mul hz)))
    (mul_ne_zero two_ne_zero (one_sub_two_mul_ne_zero_of_mem_ball hσ))

private lemma analyticOnNhd_skewT : AnalyticOnNhd ℂ skewT skewUniformizationDomain := by
  intro σ hσ
  have hz := analyticOnNhd_skewZMap σ (Set.mem_univ σ)
  have hphi : AnalyticAt ℂ skewPhi σ :=
    (analyticOnNhd_skewPhi3 σ hσ).cpow analyticAt_const (skewPhi3_mem_slitPlane hσ)
  have hpsi : AnalyticAt ℂ skewPsi σ := analyticAt_const.mul hphi
  have hu : AnalyticAt ℂ skewU σ := hpsi.add (hpsi.inv (skewPsi_ne_zero hσ))
  have hV : AnalyticAt ℂ skewV σ := (hu.pow 2).sub analyticAt_const
  exact (((analyticAt_const.sub hz).add
    ((analyticAt_const.sub (analyticAt_const.mul hz)).mul hV)).div
    analyticAt_const three_ne_zero)

private lemma skewT_cubic {σ : ℂ} (hσ : σ ∈ skewUniformizationDomain) :
    skewT σ ^ 3 - (2 - skewZMap σ) * skewT σ ^ 2 +
      (1 - skewZMap σ ^ 2) * skewT σ +
      skewZMap σ * (-1 + skewZMap σ + skewZMap σ ^ 2) = 0 := by
  set z := skewZMap σ
  have hpsi_ne : skewPsi σ ≠ 0 := skewPsi_ne_zero hσ
  have hpsi_cube : skewPsi σ ^ 3 = skewPhi3 σ := by
    rw [skewPsi, mul_pow, skewOmega_cube, one_mul, skewPhi_cube]
  have hphi3_ne : skewPhi3 σ ≠ 0 := Complex.slitPlane_ne_zero (skewPhi3_mem_slitPlane hσ)
  have hu_cube : (1 - 2 * z) * (skewU σ ^ 3 - 3 * skewU σ) = 3 * (Real.sqrt 3 : ℂ) * z := by
    have hsum : skewU σ ^ 3 - 3 * skewU σ = skewPhi3 σ + (skewPhi3 σ)⁻¹ := by
      dsimp only [skewU]
      calc (skewPsi σ + (skewPsi σ)⁻¹) ^ 3 - 3 * (skewPsi σ + (skewPsi σ)⁻¹)
          = skewPsi σ ^ 3 + (skewPsi σ ^ 3)⁻¹ +
              3 * (skewPsi σ * (skewPsi σ)⁻¹ - 1) * (skewPsi σ + (skewPsi σ)⁻¹) := by
              rw [← inv_pow]; ring
        _ = skewPhi3 σ + (skewPhi3 σ)⁻¹ := by
            rw [mul_inv_cancel₀ hpsi_ne, sub_self, mul_zero, zero_mul, add_zero, hpsi_cube]
    rw [hsum]; apply mul_right_cancel₀ hphi3_ne
    calc (1 - 2 * z) * (skewPhi3 σ + (skewPhi3 σ)⁻¹) * skewPhi3 σ
        = (1 - 2 * z) * (skewPhi3 σ ^ 2 + (skewPhi3 σ)⁻¹ * skewPhi3 σ) := by ring
      _ = (1 - 2 * z) * (skewPhi3 σ ^ 2 + 1) := by rw [inv_mul_cancel₀ hphi3_ne]
      _ = 3 * (Real.sqrt 3 : ℂ) * z * skewPhi3 σ := skewPhi3_quad hσ
  have hu_sq : ((1 - 2 * z) * (skewU σ ^ 3 - 3 * skewU σ)) ^ 2 = 27 * z ^ 2 := by
    rw [hu_cube]
    calc (3 * (Real.sqrt 3 : ℂ) * z) ^ 2 = 9 * (Real.sqrt 3 : ℂ) ^ 2 * z ^ 2 := by ring
      _ = 27 * z ^ 2 := by rw [sq_sqrt_three_complex]; ring
  apply mul_left_cancel₀ (by norm_num : (27 : ℂ) ≠ 0)
  rw [mul_zero]
  calc 27 * (skewT σ ^ 3 - (2 - z) * skewT σ ^ 2 + (1 - z ^ 2) * skewT σ +
          z * (-1 + z + z ^ 2))
      = (1 - 2 * z) * (((1 - 2 * z) * (skewU σ ^ 3 - 3 * skewU σ)) ^ 2 - 27 * z ^ 2) := by
          dsimp only [skewT, skewV, z]; ring
    _ = 0 := by rw [hu_sq, sub_self, mul_zero]

private lemma skewT_one : skewT 1 = 0 := by
  have hz1 : skewZMap 1 = 0 := by simp [skewZMap]
  have hphi3_1 : skewPhi3 1 = Complex.I := by simp [skewPhi3, hz1, auxQ1]
  have hphi_1 : skewPhi 1 = (Real.sqrt 3 : ℂ) / 2 + 1 / 2 * Complex.I := by
    rw [skewPhi, hphi3_1, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, Complex.log_I,
      show (Real.pi : ℂ) / 2 * Complex.I * (1 / 3 : ℂ) =
        (((Real.pi / 6 : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    push_cast; ring
  have hpsi_1 : skewPsi 1 = -Complex.I := by
    rw [skewPsi, skewOmega, hphi_1]
    calc ((-1 / 2 : ℂ) - (Real.sqrt 3 : ℂ) / 2 * Complex.I) *
            ((Real.sqrt 3 : ℂ) / 2 + 1 / 2 * Complex.I)
        = -(1 / 4 + 1 / 4 * (Real.sqrt 3 : ℂ) ^ 2) * Complex.I -
            (Real.sqrt 3 : ℂ) / 4 * (1 + Complex.I ^ 2) := by ring
      _ = -Complex.I := by rw [sq_sqrt_three_complex, Complex.I_sq]; ring
  have hu_1 : skewU 1 = 0 := by
    rw [skewU, hpsi_1, inv_neg, Complex.inv_I, neg_neg, neg_add_cancel]
  simp [skewT, skewV, hz1, hu_1]

private noncomputable def skewSigma0 (z : ℂ) : ℂ :=
  (1 - z / (skewDomSingZ0 : ℂ)) ^ (1 / 2 : ℂ)

private lemma skewSigma0_self : skewSigma0 (skewDomSingZ0 : ℂ) = 0 := by
  have hz0 : (skewDomSingZ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'
  simp [skewSigma0, div_self hz0]

private lemma skewSigma0_sq (z : ℂ) : skewSigma0 z ^ 2 = 1 - z / (skewDomSingZ0 : ℂ) := by
  rw [skewSigma0, one_div]; exact Complex.cpow_ofNat_inv_pow _ 2

private lemma skewZMap_skewSigma0 (z : ℂ) : skewZMap (skewSigma0 z) = z := by
  have hz0 : (skewDomSingZ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'
  rw [skewZMap, skewSigma0_sq]; field_simp; ring

private lemma skewSigma0_mem_domain_of_mem_quarter_ball {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) (1 / 4)) : skewSigma0 z ∈ skewUniformizationDomain := by
  simpa [skewUniformizationDomain, skewZMap_skewSigma0] using hz

private lemma analyticOnNhd_skewSigma0 :
    AnalyticOnNhd ℂ skewSigma0 (Metric.ball 0 skewDomSingZ0) := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hmem : 1 - z / (skewDomSingZ0 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]; left
    have hdiv : ‖z / (skewDomSingZ0 : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg skewDomSingZ0_pos.le]
      exact (div_lt_one skewDomSingZ0_pos).mpr hz
    have hre := Complex.re_le_norm (z / (skewDomSingZ0 : ℂ))
    simp only [Complex.sub_re, Complex.one_re]; linarith
  exact (analyticAt_const.sub (analyticAt_id.div analyticAt_const
    (Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'))).cpow analyticAt_const hmem

private noncomputable def skewAnalyticBranch (z : ℂ) : ℂ :=
  dslope (fun w ↦ skewT (skewSigma0 w)) 0 z

private lemma skewAnalyticBranch_props :
    DifferentiableOn ℂ skewAnalyticBranch (Metric.ball 0 skewDomSingZ0) ∧
      skewAnalyticBranch 0 = 1 ∧
      (∀ z : ℂ, z * skewAnalyticBranch z = skewT (skewSigma0 z)) ∧
      (∀ {z : ℂ}, z ∈ Metric.ball 0 skewDomSingZ0 →
        skewHalfCubicFun z (skewAnalyticBranch z) = 0) := by
  let F : ℂ → ℂ := fun w ↦ skewT (skewSigma0 w)
  have hF0 : F 0 = 0 := by simp [F, skewSigma0, skewT_one]
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) skewDomSingZ0 :=
    Metric.mem_ball_self skewDomSingZ0_pos
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 skewDomSingZ0) := fun z hz ↦
    (analyticOnNhd_skewT (skewSigma0 z)
      (skewSigma0_mem_domain_of_mem_quarter_ball
        (Metric.ball_subset_ball skewDomSingZ0_lt_quarter.le hz))).comp
      (analyticOnNhd_skewSigma0 z hz)
  have hdiff : DifferentiableOn ℂ skewAnalyticBranch (Metric.ball 0 skewDomSingZ0) :=
    (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds h0_mem)).mpr
      hF_an.differentiableOn
  have hmul : ∀ z : ℂ, z * skewAnalyticBranch z = skewT (skewSigma0 z) := fun z ↦ by
    simpa [skewAnalyticBranch, F, hF0] using sub_smul_dslope F 0 z
  have hcub_ne : ∀ {z : ℂ}, z ∈ Metric.ball 0 skewDomSingZ0 → z ≠ 0 →
      skewHalfCubicFun z (skewAnalyticBranch z) = 0 := fun {z} hz hzne ↦ by
    have hT := skewT_cubic (skewSigma0_mem_domain_of_mem_quarter_ball
      (Metric.ball_subset_ball skewDomSingZ0_lt_quarter.le hz))
    rw [skewZMap_skewSigma0, ← hmul z] at hT
    have hfac : z * skewHalfCubicFun z (skewAnalyticBranch z) = 0 := by
      rw [skewHalfCubicFun_def]; linear_combination hT
    exact (mul_eq_zero.mp hfac).resolve_left hzne
  have hcub_zero : skewHalfCubicFun 0 (skewAnalyticBranch 0) = 0 := by
    let G₀ : ℂ → ℂ := fun z ↦ skewHalfCubicFun z (skewAnalyticBranch z)
    have hds_cont : ContinuousAt skewAnalyticBranch 0 :=
      (hdiff.differentiableAt (Metric.isOpen_ball.mem_nhds h0_mem)).continuousAt
    have hG₀_cont : ContinuousAt G₀ 0 := by dsimp only [G₀, skewHalfCubicFun]; fun_prop
    have hev : G₀ =ᶠ[𝓝[≠] 0] 0 := by
      filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds h0_mem),
        self_mem_nhdsWithin] with z hz hzne using hcub_ne hz hzne
    exact tendsto_nhds_unique (tendsto_nhdsWithin_of_tendsto_nhds hG₀_cont.tendsto)
      (tendsto_const_nhds.congr' hev.symm)
  refine ⟨hdiff, sub_eq_zero.mp (by simpa using hcub_zero), hmul, fun {z} hz ↦ ?_⟩
  by_cases hzne : z = 0
  · subst hzne; exact hcub_zero
  · exact hcub_ne hz hzne

private noncomputable def taylorSeriesAtZero (f : ℂ → ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ iteratedDeriv n f 0 / (n.factorial : ℂ)

private lemma coeff_taylorSeriesAtZero (f : ℂ → ℂ) (n : ℕ) :
    PowerSeries.coeff n (taylorSeriesAtZero f) = iteratedDeriv n f 0 / (n.factorial : ℂ) :=
  PowerSeries.coeff_mk _ _

private lemma taylorSeriesAtZero_const (c : ℂ) :
    taylorSeriesAtZero (fun _ ↦ c) = PowerSeries.C c := by
  ext n; rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_C, iteratedDeriv_const]
  split_ifs with h <;> simp [h]

private lemma taylorSeriesAtZero_id : taylorSeriesAtZero (id : ℂ → ℂ) = PowerSeries.X := by
  ext n; rcases n with _ | _ | n <;>
    simp [coeff_taylorSeriesAtZero, PowerSeries.coeff_X, iteratedDeriv_id]

private lemma taylorSeriesAtZero_add {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f + g) = taylorSeriesAtZero f + taylorSeriesAtZero g := by
  ext n
  rw [coeff_taylorSeriesAtZero, map_add, coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero,
    iteratedDeriv_add hf.contDiffAt hg.contDiffAt, add_div]

private lemma taylorSeriesAtZero_sub {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f - g) = taylorSeriesAtZero f - taylorSeriesAtZero g := by
  ext n
  rw [coeff_taylorSeriesAtZero, map_sub, coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero,
    iteratedDeriv_sub hf.contDiffAt hg.contDiffAt, sub_div]

private lemma taylorSeriesAtZero_mul {f g : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylorSeriesAtZero (f * g) = taylorSeriesAtZero f * taylorSeriesAtZero g := by
  ext n
  rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (taylorSeriesAtZero f) *
        PowerSeries.coeff j (taylorSeriesAtZero g)) n,
    iteratedDeriv_mul hf.contDiffAt hg.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [coeff_taylorSeriesAtZero, coeff_taylorSeriesAtZero]
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hm_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm_ne : ((n - m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - m).factorial_ne_zero
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hchoose : (n.choose m : ℂ) * (m.factorial : ℂ) * ((n - m).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmn
  field_simp
  linear_combination (iteratedDeriv m f 0 * iteratedDeriv (n - m) g 0) * hchoose

private lemma taylorSeriesAtZero_pow {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (k : ℕ) :
    taylorSeriesAtZero (f ^ k) = taylorSeriesAtZero f ^ k := by
  induction k with
  | zero => exact taylorSeriesAtZero_const 1
  | succ k ih => rw [pow_succ, pow_succ, taylorSeriesAtZero_mul (hf.pow k) hf, ih]

private lemma taylorSeriesAtZero_skewAnalyticBranch :
    taylorSeriesAtZero skewAnalyticBranch =
      PowerSeries.map (Rat.castHom ℂ) skewAvoidHalfSeries := by
  have hS : AnalyticAt ℂ skewAnalyticBranch 0 :=
    (skewAnalyticBranch_props.1.analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self skewDomSingZ0_pos)
  have hid : AnalyticAt ℂ (id : ℂ → ℂ) 0 := analyticAt_id
  have hc1 : AnalyticAt ℂ (fun _ : ℂ ↦ (1 : ℂ)) 0 := analyticAt_const
  have hc2 : AnalyticAt ℂ (fun _ : ℂ ↦ (2 : ℂ)) 0 := analyticAt_const
  have hev : (fun z ↦ skewHalfCubicFun z (skewAnalyticBranch z)) =ᶠ[𝓝 0] (fun _ ↦ (0 : ℂ)) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self skewDomSingZ0_pos)] with z hz
    exact skewAnalyticBranch_props.2.2.2 hz
  have hzero : taylorSeriesAtZero
      (((id ^ 2 * skewAnalyticBranch ^ 3 - id * ((fun _ ↦ (2 : ℂ)) - id) * skewAnalyticBranch ^ 2) +
        ((fun _ ↦ (1 : ℂ)) - id ^ 2) * skewAnalyticBranch - (fun _ ↦ (1 : ℂ))) + id + id ^ 2) =
      0 := by
    change taylorSeriesAtZero (fun z ↦ skewHalfCubicFun z (skewAnalyticBranch z)) = 0
    ext n; rw [coeff_taylorSeriesAtZero, map_zero, hev.iteratedDeriv_eq n, iteratedDeriv_const]
    simp
  have ha1 := (hid.pow 2).mul (hS.pow 3)
  have ha2 := (hid.mul (hc2.sub hid)).mul (hS.pow 2)
  have ha3 := (hc1.sub (hid.pow 2)).mul hS
  rw [taylorSeriesAtZero_add ((((ha1.sub ha2).add ha3).sub hc1).add hid) (hid.pow 2),
    taylorSeriesAtZero_add (((ha1.sub ha2).add ha3).sub hc1) hid,
    taylorSeriesAtZero_sub ((ha1.sub ha2).add ha3) hc1,
    taylorSeriesAtZero_add (ha1.sub ha2) ha3,
    taylorSeriesAtZero_sub ha1 ha2,
    taylorSeriesAtZero_mul (hid.pow 2) (hS.pow 3),
    taylorSeriesAtZero_mul (hid.mul (hc2.sub hid)) (hS.pow 2),
    taylorSeriesAtZero_mul hid (hc2.sub hid),
    taylorSeriesAtZero_sub hc2 hid,
    taylorSeriesAtZero_mul (hc1.sub (hid.pow 2)) hS,
    taylorSeriesAtZero_sub hc1 (hid.pow 2),
    taylorSeriesAtZero_pow hid 2, taylorSeriesAtZero_pow hS 3, taylorSeriesAtZero_pow hS 2,
    taylorSeriesAtZero_id, taylorSeriesAtZero_const 1, taylorSeriesAtZero_const 2,
    map_one, map_ofNat] at hzero
  have h1 : PowerSeries.X ^ 2 * taylorSeriesAtZero skewAnalyticBranch ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) * taylorSeriesAtZero skewAnalyticBranch ^ 2 +
      (1 - PowerSeries.X ^ 2) * taylorSeriesAtZero skewAnalyticBranch - 1 +
      PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C (0 : ℂ) * PowerSeries.X ^ 2 = 0 := by
    rw [map_zero, zero_mul, sub_zero]; exact hzero
  have h2_raw := congrArg (PowerSeries.map (Rat.castHom ℂ)) skewAvoidHalfSeries_cubic
  have h2 : PowerSeries.X ^ 2 * (PowerSeries.map (Rat.castHom ℂ) skewAvoidHalfSeries) ^ 3 -
      PowerSeries.X * (2 - PowerSeries.X) *
        (PowerSeries.map (Rat.castHom ℂ) skewAvoidHalfSeries) ^ 2 +
      (1 - PowerSeries.X ^ 2) * (PowerSeries.map (Rat.castHom ℂ) skewAvoidHalfSeries) - 1 +
      PowerSeries.X + PowerSeries.X ^ 2 - PowerSeries.C (0 : ℂ) * PowerSeries.X ^ 2 = 0 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, PowerSeries.map_X,
      map_zero, zero_mul, sub_zero] at h2_raw ⊢
    exact h2_raw
  exact eq_of_skewCubic_eq_zero h1 h2

private lemma iteratedDeriv_skewAnalyticBranch_div_factorial (n : ℕ) :
    iteratedDeriv n skewAnalyticBranch 0 / (n.factorial : ℂ) =
      ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) := by
  have hc := congrArg (PowerSeries.coeff n) taylorSeriesAtZero_skewAnalyticBranch
  simpa [coeff_taylorSeriesAtZero] using hc

private lemma iteratedDeriv_succ_mul_skewAnalyticBranch (n : ℕ) :
    iteratedDeriv (n + 1) (fun z ↦ z * skewAnalyticBranch z) 0 / ((n + 1).factorial : ℂ) =
      ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) := by
  have hS : AnalyticAt ℂ skewAnalyticBranch 0 :=
    (skewAnalyticBranch_props.1.analyticOnNhd Metric.isOpen_ball) 0
      (Metric.mem_ball_self skewDomSingZ0_pos)
  have hmul := taylorSeriesAtZero_mul (analyticAt_id : AnalyticAt ℂ (id : ℂ → ℂ) 0) hS
  rw [taylorSeriesAtZero_id, taylorSeriesAtZero_skewAnalyticBranch] at hmul
  have hc := congrArg (PowerSeries.coeff (n + 1)) hmul
  rw [coeff_taylorSeriesAtZero, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_map,
    Rat.coe_castHom] at hc
  exact hc

/-- Complex analytic generating function `S(z) = ∑_{n ≥ 0} s_n z^n` of skew Dyck paths avoiding
`up--down--left`, convergent on `Metric.ball 0 skewDomSingZ0`. -/
noncomputable def skewAvoidAnalytic (z : ℂ) : ℂ :=
  ∑' n : ℕ, ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * z ^ n

/-- Unfolding lemma for `skewAvoidAnalytic`. -/
theorem skewAvoidAnalytic_def (z : ℂ) :
    skewAvoidAnalytic z =
      ∑' n : ℕ, ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * z ^ n := rfl

private lemma hasSum_skewAnalyticBranch {z : ℂ} (hz : z ∈ Metric.ball 0 skewDomSingZ0) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * z ^ n)
      (skewAnalyticBranch z) := by
  refine (Complex.hasSum_taylorSeries_on_ball skewAnalyticBranch_props.1 hz).congr_fun fun n ↦ ?_
  rw [sub_zero, smul_eq_mul, smul_eq_mul, ← iteratedDeriv_skewAnalyticBranch_div_factorial n]
  ring

private lemma skewAvoidAnalytic_eq_branch {z : ℂ} (hz : z ∈ Metric.ball 0 skewDomSingZ0) :
    skewAvoidAnalytic z = skewAnalyticBranch z :=
  (hasSum_skewAnalyticBranch hz).tsum_eq

@[simp, grind =]
theorem skewAvoidAnalytic_zero : skewAvoidAnalytic 0 = 1 := by
  rw [skewAvoidAnalytic_eq_branch (Metric.mem_ball_self skewDomSingZ0_pos),
    skewAnalyticBranch_props.2.1]

/-- On `Metric.ball 0 skewDomSingZ0`, the power series of `skewAvoidHalfSeries` sums to
`skewAvoidAnalytic z`. -/
theorem hasSum_coeff_skewAvoidHalfSeries_complex {z : ℂ}
    (hz : z ∈ Metric.ball 0 skewDomSingZ0) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * z ^ n)
      (skewAvoidAnalytic z) := by
  rw [skewAvoidAnalytic_eq_branch hz]; exact hasSum_skewAnalyticBranch hz

/-- `skewAvoidAnalytic` is complex-analytic on `Metric.ball 0 skewDomSingZ0`. -/
theorem analyticOnNhd_skewAvoidAnalytic :
    AnalyticOnNhd ℂ skewAvoidAnalytic (Metric.ball 0 skewDomSingZ0) := by
  intro z hz
  refine ((skewAnalyticBranch_props.1.analyticOnNhd Metric.isOpen_ball) z hz).congr ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  exact (skewAvoidAnalytic_eq_branch hw).symm

/-- `skewAvoidAnalytic` satisfies the cubic equation on `Metric.ball 0 skewDomSingZ0`. -/
theorem skewHalfCubicFun_skewAvoidAnalytic {z : ℂ} (hz : z ∈ Metric.ball 0 skewDomSingZ0) :
    skewHalfCubicFun z (skewAvoidAnalytic z) = 0 := by
  rw [skewAvoidAnalytic_eq_branch hz]; exact skewAnalyticBranch_props.2.2.2 hz

/-- Every Taylor coefficient of `skewAvoidAnalytic` at `0` equals the corresponding rational
coefficient of `skewAvoidHalfSeries`. -/
theorem iteratedDeriv_skewAvoidAnalytic_zero_div_factorial (n : ℕ) :
    iteratedDeriv n skewAvoidAnalytic 0 / (n.factorial : ℂ) =
      ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) := by
  have hev : skewAvoidAnalytic =ᶠ[𝓝 0] skewAnalyticBranch := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self skewDomSingZ0_pos)] with z hz
    exact skewAvoidAnalytic_eq_branch hz
  rw [hev.iteratedDeriv_eq n, iteratedDeriv_skewAnalyticBranch_div_factorial]

end Uniformization

/-! ### 3. Local singular expansions and coefficient asymptotics -/

section SingularExpansionAndAsymptotics

/-- Real analytic generating function `S(x) = ∑_{n ≥ 0} s_n x^n` on
`(-skewDomSingZ0, skewDomSingZ0)`. -/
noncomputable def skewAvoidReal (x : ℝ) : ℝ :=
  ∑' n : ℕ, ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n

/-- Unfolding lemma for `skewAvoidReal`. -/
theorem skewAvoidReal_def (x : ℝ) :
    skewAvoidReal x =
      ∑' n : ℕ, ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n := rfl

private lemma ofReal_mem_ball_domSingZ0 {x : ℝ}
    (hx : x ∈ Set.Ioo (-skewDomSingZ0) skewDomSingZ0) :
    (x : ℂ) ∈ Metric.ball (0 : ℂ) skewDomSingZ0 := by
  rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lt.mpr hx

/-- On `(-skewDomSingZ0, skewDomSingZ0)`, the real power series with coefficients of
`skewAvoidHalfSeries` converges to `skewAvoidReal x`. -/
theorem hasSum_coeff_skewAvoidHalfSeries_real {x : ℝ}
    (hx : x ∈ Set.Ioo (-skewDomSingZ0) skewDomSingZ0) :
    HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n)
      (skewAvoidReal x) := by
  have hc : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n)
      (skewAvoidAnalytic (x : ℂ)).re := by
    refine (Complex.reCLM.hasSum
      (hasSum_coeff_skewAvoidHalfSeries_complex (ofReal_mem_ball_domSingZ0 hx))).congr_fun
      fun n ↦ ?_
    rw [Complex.reCLM_apply]
    have hcast : (((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * (x : ℂ) ^ n) =
        ((((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  rwa [skewAvoidReal_def, hc.tsum_eq]

/-- For every `x ∈ (-skewDomSingZ0, skewDomSingZ0)`, `skewAvoidAnalytic x` is real and equals
`(skewAvoidReal x : ℂ)`. -/
theorem ofReal_skewAvoidReal {x : ℝ}
    (hx : x ∈ Set.Ioo (-skewDomSingZ0) skewDomSingZ0) :
    (skewAvoidReal x : ℂ) = skewAvoidAnalytic (x : ℂ) := by
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (skewAvoidAnalytic (x : ℂ)).im := by
    refine (Complex.imCLM.hasSum
      (hasSum_coeff_skewAvoidHalfSeries_complex (ofReal_mem_ball_domSingZ0 hx))).congr_fun
      fun n ↦ ?_
    rw [Complex.imCLM_apply]
    have hcast : (((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * (x : ℂ) ^ n) =
        ((((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_im]
  have hre : HasSum (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n)
      (skewAvoidAnalytic (x : ℂ)).re := by
    refine (Complex.reCLM.hasSum
      (hasSum_coeff_skewAvoidHalfSeries_complex (ofReal_mem_ball_domSingZ0 hx))).congr_fun
      fun n ↦ ?_
    rw [Complex.reCLM_apply]
    have hcast : (((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) * (x : ℂ) ^ n) =
        ((((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) * x ^ n : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  apply Complex.ext
  · exact (hasSum_coeff_skewAvoidHalfSeries_real hx).unique hre
  · exact (Complex.ofReal_im _).trans (hasSum_zero.unique him)

@[simp, grind =]
theorem skewAvoidReal_zero : skewAvoidReal 0 = 1 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-skewDomSingZ0) skewDomSingZ0 :=
    ⟨by linarith [skewDomSingZ0_pos], skewDomSingZ0_pos⟩
  exact Complex.ofReal_injective
    ((ofReal_skewAvoidReal h0).trans (by simp [skewAvoidAnalytic_zero]))

/-- On `(-skewDomSingZ0, skewDomSingZ0)`, `skewAvoidReal x` satisfies `skewHalfCubicFun`. -/
theorem skewHalfCubicFun_skewAvoidReal {x : ℝ}
    (hx : x ∈ Set.Ioo (-skewDomSingZ0) skewDomSingZ0) :
    skewHalfCubicFun x (skewAvoidReal x) = 0 := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom (skewHalfCubicFun x (skewAvoidReal x)) = 0
  rw [map_skewHalfCubicFun]
  change skewHalfCubicFun (x : ℂ) (skewAvoidReal x : ℂ) = 0
  rw [ofReal_skewAvoidReal hx]
  exact skewHalfCubicFun_skewAvoidAnalytic (ofReal_mem_ball_domSingZ0 hx)

private lemma skewPhi3_zero : skewPhi3 0 = 1 := by
  have hz0_ball : (skewDomSingZ0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    simpa [skewUniformizationDomain, skewZMap] using zero_mem_skewUniformizationDomain
  have h1m2z0 := one_sub_two_mul_ne_zero_of_mem_ball hz0_ball
  have hnum : 3 * (Real.sqrt 3 : ℂ) * (skewDomSingZ0 : ℂ) =
      2 * (1 - 2 * (skewDomSingZ0 : ℂ)) := by
    have hR : 3 * Real.sqrt 3 * skewDomSingZ0 = 2 * (1 - 2 * skewDomSingZ0) := by
      rw [skewDomSingZ0_def]; linear_combination 18 / 11 * sq_sqrt_three
    exact_mod_cast hR
  have hz0 : skewZMap 0 = (skewDomSingZ0 : ℂ) := by simp [skewZMap]
  rw [skewPhi3, hz0, mul_zero, zero_mul, add_zero, hnum, div_self (mul_ne_zero two_ne_zero h1m2z0)]

private lemma skewU_zero : skewU 0 = -1 := by
  have hp : skewPsi 0 = skewOmega := by simp [skewPsi, skewPhi, skewPhi3_zero]
  rw [skewU, hp, skewOmega_inv, skewOmega]; ring

private lemma skewV_zero : skewV 0 = -1 := by rw [skewV, skewU_zero]; norm_num

private lemma skewT_zero : skewT 0 = ((skewDomSingZ0 * skewDomSingS0 : ℝ) : ℂ) := by
  have hz0 : skewZMap 0 = (skewDomSingZ0 : ℂ) := by simp [skewZMap]
  rw [skewT, hz0, skewV_zero]; push_cast
  have h3C : 3 * (skewDomSingZ0 : ℂ) * (skewDomSingS0 : ℂ) = (skewDomSingZ0 : ℂ) + 1 := by
    exact_mod_cast three_mul_z0_mul_s0
  linear_combination -1 / 3 * h3C

private lemma auxQ1_z0_mul_eq :
    ((2 * Real.sqrt 3 / 9 : ℝ) : ℂ) * auxQ1 (skewDomSingZ0 : ℂ) =
      ((skewDomSingZ0 * Real.sqrt (2 + (8 / 9) * Real.sqrt 3) : ℝ) : ℂ) := by
  have hz0_pos := skewDomSingZ0_pos
  have hz1_neg : skewSecondSingZ1 < 0 := by linarith [skewSecondSingZ1_lt_neg_one]
  have hz1_ne : skewSecondSingZ1 ≠ 0 := hz1_neg.ne
  have harg_pos : 0 < 1 - skewDomSingZ0 / skewSecondSingZ1 := by
    linarith [div_neg_of_pos_of_neg hz0_pos hz1_neg]
  have hQ1_real : auxQ1 (skewDomSingZ0 : ℂ) =
      ((Real.sqrt (1 - skewDomSingZ0 / skewSecondSingZ1) : ℝ) : ℂ) := by
    rw [auxQ1, Real.sqrt_eq_rpow,
      show (1 : ℂ) - (skewDomSingZ0 : ℂ) / (skewSecondSingZ1 : ℂ) =
        ((1 - skewDomSingZ0 / skewSecondSingZ1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow harg_pos.le]
  rw [hQ1_real, ← Complex.ofReal_mul]; congr 1
  have h28_pos : 0 ≤ 2 + (8 / 9) * Real.sqrt 3 := by positivity
  rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.sqrt 3 / 9 * _),
    ← Real.sqrt_sq (by positivity : 0 ≤ skewDomSingZ0 * _)]
  congr 1
  rw [mul_pow, mul_pow, Real.sq_sqrt harg_pos.le, Real.sq_sqrt h28_pos]
  apply mul_left_cancel₀ hz1_ne
  have hclear : skewSecondSingZ1 * ((2 * Real.sqrt 3 / 9) ^ 2 *
        (1 - skewDomSingZ0 / skewSecondSingZ1)) =
      (2 * Real.sqrt 3 / 9) ^ 2 * (skewSecondSingZ1 - skewDomSingZ0) := by field_simp
  rw [hclear, skewDomSingZ0_def, skewSecondSingZ1_def]
  linear_combination
    (-1024 / 3993 + 256 / 3267 * Real.sqrt 3 + 192 / 1331 * Real.sqrt 3 ^ 2) * sq_sqrt_three

private lemma hasDerivAt_skewT_zero :
    HasDerivAt skewT
      ((-skewDomSingZ0 * Real.sqrt (2 + (8 / 9) * Real.sqrt 3) : ℝ) : ℂ) 0 := by
  have hz0_eq : skewZMap 0 = (skewDomSingZ0 : ℂ) := by simp [skewZMap]
  have hz0_ball : (skewDomSingZ0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg skewDomSingZ0_pos.le]
    exact skewDomSingZ0_lt_quarter
  have h1m2z0 := one_sub_two_mul_ne_zero_of_mem_ball hz0_ball
  have hz_deriv : HasDerivAt skewZMap 0 0 :=
    (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hasDerivAt_pow 2 (0 : ℂ))).const_mul
      (skewDomSingZ0 : ℂ)).congr_deriv (by ring)
  have hQ_deriv : HasDerivAt (auxQ1 ∘ skewZMap) 0 0 :=
    ((analyticOnNhd_auxQ1 _ (hz0_eq.symm ▸ hz0_ball)).differentiableAt.hasDerivAt.comp
      (0 : ℂ) hz_deriv).congr_deriv (mul_zero _)
  have hphi3_deriv : HasDerivAt skewPhi3
      (Complex.I * auxQ1 (skewDomSingZ0 : ℂ) / (1 - 2 * (skewDomSingZ0 : ℂ))) 0 := by
    have hnum : HasDerivAt
        (fun σ ↦ 3 * (Real.sqrt 3 : ℂ) * skewZMap σ + 2 * Complex.I * σ * auxQ1 (skewZMap σ))
        (2 * Complex.I * auxQ1 (skewDomSingZ0 : ℂ)) 0 :=
      ((hz_deriv.const_mul (3 * (Real.sqrt 3 : ℂ))).add
        (((hasDerivAt_id (0 : ℂ)).const_mul (2 * Complex.I)).mul hQ_deriv)).congr_deriv
        (by rw [Function.comp_apply, hz0_eq]; ring)
    have hden : HasDerivAt (fun σ ↦ 2 * (1 - 2 * skewZMap σ)) 0 0 :=
      (((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hz_deriv.const_mul 2)).const_mul 2).congr_deriv
        (by ring)
    refine (hnum.div hden (by rw [hz0_eq]; exact mul_ne_zero two_ne_zero h1m2z0)).congr_deriv ?_
    rw [hz0_eq]; field_simp; ring
  have hphi_deriv : HasDerivAt skewPhi
      (Complex.I * auxQ1 (skewDomSingZ0 : ℂ) / (3 * (1 - 2 * (skewDomSingZ0 : ℂ)))) 0 := by
    refine (hphi3_deriv.cpow_const (c := (1 / 3 : ℂ))
      (by rw [skewPhi3_zero]; exact Complex.one_mem_slitPlane)).congr_deriv ?_
    rw [skewPhi3_zero, Complex.one_cpow]; field_simp
  have hpsi_deriv : HasDerivAt skewPsi
      (skewOmega * (Complex.I * auxQ1 (skewDomSingZ0 : ℂ) /
        (3 * (1 - 2 * (skewDomSingZ0 : ℂ))))) 0 := hphi_deriv.const_mul skewOmega
  have hu_deriv : HasDerivAt skewU
      (((Real.sqrt 3 : ℂ) / 3) * auxQ1 (skewDomSingZ0 : ℂ) /
        (1 - 2 * (skewDomSingZ0 : ℂ))) 0 := by
    have hpsi0 : skewPsi 0 = skewOmega := by simp [skewPsi, skewPhi, skewPhi3_zero]
    refine (hpsi_deriv.add (hpsi_deriv.inv
      (skewPsi_ne_zero zero_mem_skewUniformizationDomain))).congr_deriv ?_
    rw [hpsi0]
    set C0 : ℂ := Complex.I * auxQ1 (skewDomSingZ0 : ℂ) / (3 * (1 - 2 * (skewDomSingZ0 : ℂ)))
    have hdiv_om : skewOmega * C0 + -(skewOmega * C0) / skewOmega ^ 2 =
        (skewOmega - skewOmega⁻¹) * C0 := by
      have hom := skewOmega_ne_zero; field_simp; ring
    have hdiff_omega : skewOmega - skewOmega⁻¹ = -(Real.sqrt 3 : ℂ) * Complex.I := by
      rw [skewOmega_inv, skewOmega]; ring
    rw [hdiv_om, hdiff_omega]
    dsimp only [C0]; field_simp; rw [Complex.I_sq]; ring
  have hV_deriv : HasDerivAt skewV
      (-(2 * (Real.sqrt 3 : ℂ) / 3) * auxQ1 (skewDomSingZ0 : ℂ) /
        (1 - 2 * (skewDomSingZ0 : ℂ))) 0 := by
    refine (((hasDerivAt_pow 2 (skewU 0)).comp 0 hu_deriv).sub_const 2).congr_deriv ?_
    rw [skewU_zero]; push_cast; ring
  have hT_deriv : HasDerivAt skewT
      (-((2 * Real.sqrt 3 / 9 : ℝ) : ℂ) * auxQ1 (skewDomSingZ0 : ℂ)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℂ) (2 : ℂ)).sub hz_deriv
    have h2 := ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).sub (hz_deriv.const_mul 2)).mul hV_deriv
    refine ((h1.add h2).div_const 3).congr_deriv ?_
    change (0 - 0 + ((0 - 2 * 0) * skewV 0 + (1 - 2 * skewZMap 0) *
      (-(2 * (Real.sqrt 3 : ℂ) / 3) * auxQ1 (skewDomSingZ0 : ℂ) /
        (1 - 2 * (skewDomSingZ0 : ℂ))))) / 3 = _
    rw [hz0_eq, skewV_zero]; field_simp; push_cast; ring
  refine hT_deriv.congr_deriv ?_
  have hmul := auxQ1_z0_mul_eq
  push_cast at hmul ⊢; linear_combination -hmul

private lemma deriv_skewT_zero :
    deriv skewT 0 = ((-skewDomSingZ0 * Real.sqrt (2 + (8 / 9) * Real.sqrt 3) : ℝ) : ℂ) :=
  hasDerivAt_skewT_zero.deriv

/-- **Local square-root singular expansion of `skewAvoidReal`.** As `z` approaches
`skewDomSingZ0` from below,
`skewAvoidReal z - (1 + √3 / 2) ~ -√(2 + (8 / 9) * √3) * √(1 - z / skewDomSingZ0)`. -/
theorem isEquivalent_skewAvoidReal_sub_domSingS0 :
    (fun z : ℝ ↦ skewAvoidReal z - (1 + Real.sqrt 3 / 2)) ~[𝓝[<] skewDomSingZ0]
      (fun z : ℝ ↦
        -Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * Real.sqrt (1 - z / skewDomSingZ0)) := by
  apply isEquivalent_of_tendsto_one
  have hz0_pos := skewDomSingZ0_pos
  set c : ℝ := Real.sqrt (2 + (8 / 9) * Real.sqrt 3)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  let t : ℝ → ℝ := fun z ↦ Real.sqrt (1 - z / skewDomSingZ0)
  have ht_tendsto : Tendsto t (𝓝[<] skewDomSingZ0) (𝓝 0) := by
    have hlin : Continuous t :=
      Real.continuous_sqrt.comp (continuous_const.sub (continuous_id.div_const _))
    simpa [t, div_self hz0_pos.ne'] using
      tendsto_nhdsWithin_of_tendsto_nhds (hlin.tendsto skewDomSingZ0)
  have ht_nhdsNe : Tendsto (fun z : ℝ ↦ (t z : ℂ)) (𝓝[<] skewDomSingZ0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((Complex.continuous_ofReal.tendsto 0).comp ht_tendsto).congr fun _ ↦ rfl
    · filter_upwards [self_mem_nhdsWithin] with z hz
      rw [Set.mem_Iio] at hz
      exact Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hz0_pos).mpr hz))).ne'
  have hslopeC : Tendsto (fun w : ℂ ↦ w⁻¹ * (skewT w - skewT 0)) (𝓝[≠] 0)
      (𝓝 (((-skewDomSingZ0 * c : ℝ) : ℂ))) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hasDerivAt_skewT_zero).congr fun w ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hslopeR : Tendsto
      (fun z : ℝ ↦ (t z)⁻¹ * ((skewT (t z : ℂ)).re - skewDomSingZ0 * skewDomSingS0))
      (𝓝[<] skewDomSingZ0) (𝓝 (-skewDomSingZ0 * c)) := by
    have hre := (Complex.reCLM.continuous.tendsto _).comp (hslopeC.comp ht_nhdsNe)
    rw [Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr fun z ↦ ?_
    rw [Function.comp_apply, Function.comp_apply, Complex.reCLM_apply, skewT_zero,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]
  have hnum_lim : Tendsto
      (fun z : ℝ ↦ ((t z)⁻¹ * ((skewT (t z : ℂ)).re - skewDomSingZ0 * skewDomSingS0) +
        skewDomSingZ0 * skewDomSingS0 * t z) / (z * (-c)))
      (𝓝[<] skewDomSingZ0) (𝓝 1) := by
    have hadd := hslopeR.add ((tendsto_const_nhds (x := skewDomSingZ0 * skewDomSingS0)).mul
      ht_tendsto)
    have hden : Tendsto (fun z : ℝ ↦ z * (-c)) (𝓝[<] skewDomSingZ0) (𝓝 (skewDomSingZ0 * (-c))) :=
      (tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt).mul tendsto_const_nhds
    have hdiv := hadd.div hden (mul_ne_zero hz0_pos.ne' (neg_ne_zero.mpr hc_pos.ne'))
    convert hdiv using 2
    have hz0_ne := hz0_pos.ne'; have hc_ne := hc_pos.ne'
    simp only [mul_zero, add_zero]; field_simp
  refine hnum_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hz0_pos), self_mem_nhdsWithin] with z hz0 hzl
  rw [Set.mem_Ioi] at hz0; rw [Set.mem_Iio] at hzl
  have hx_mem : z ∈ Set.Ioo (-skewDomSingZ0) skewDomSingZ0 := ⟨by linarith, hzl⟩
  have h1m_pos : 0 < 1 - z / skewDomSingZ0 := sub_pos.mpr ((div_lt_one hz0_pos).mpr hzl)
  have ht_pos : 0 < t z := Real.sqrt_pos.mpr h1m_pos
  have hsig_eq : skewSigma0 (z : ℂ) = (t z : ℂ) := by
    dsimp only [skewSigma0, t]
    rw [Real.sqrt_eq_rpow,
      show (1 : ℂ) - (z : ℂ) / (skewDomSingZ0 : ℂ) = ((1 - z / skewDomSingZ0 : ℝ) : ℂ) by
        push_cast; rfl,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1m_pos.le]
  have hT_re : (skewT (t z : ℂ)).re = z * skewAvoidReal z := by
    have hm := skewAnalyticBranch_props.2.2.1 (z : ℂ)
    rw [← skewAvoidAnalytic_eq_branch (ofReal_mem_ball_domSingZ0 hx_mem),
      ← ofReal_skewAvoidReal hx_mem, hsig_eq, ← Complex.ofReal_mul] at hm
    exact (congrArg Complex.re hm).symm.trans (Complex.ofReal_re _)
  have ht_sq : skewDomSingZ0 * (t z) ^ 2 = skewDomSingZ0 - z := by
    dsimp only [t]; rw [Real.sq_sqrt h1m_pos.le]; field_simp
  rw [Pi.div_apply, hT_re, ← skewDomSingS0_def]
  change ((t z)⁻¹ * (z * skewAvoidReal z - skewDomSingZ0 * skewDomSingS0) +
      skewDomSingZ0 * skewDomSingS0 * t z) / (z * -c) =
    (skewAvoidReal z - skewDomSingS0) / (-c * t z)
  generalize htz : t z = tz at ht_pos ht_sq ⊢
  have hz_ne := hz0.ne'; have htz_ne := ht_pos.ne'; have hc_ne := hc_pos.ne'
  field_simp; linear_combination -skewDomSingS0 * ht_sq

/-- Exact algebraic rescaling
`(z₀ - z) * (8 + (43 / 9) * √3) = (2 + (8 / 9) * √3) * (1 - z / z₀)`. -/
theorem skewDomSingZ0_sub_mul_eq (z : ℝ) :
    (skewDomSingZ0 - z) * (8 + (43 / 9) * Real.sqrt 3) =
      (2 + (8 / 9) * Real.sqrt 3) * (1 - z / skewDomSingZ0) := by
  have hz0 : skewDomSingZ0 ≠ 0 := skewDomSingZ0_pos.ne'
  have hconst : skewDomSingZ0 * (8 + (43 / 9) * Real.sqrt 3) = 2 + (8 / 9) * Real.sqrt 3 := by
    rw [skewDomSingZ0_def]; linear_combination 86 / 33 * sq_sqrt_three
  calc (skewDomSingZ0 - z) * (8 + (43 / 9) * Real.sqrt 3)
      = skewDomSingZ0 * (8 + (43 / 9) * Real.sqrt 3) * (1 - z / skewDomSingZ0) := by field_simp
    _ = (2 + (8 / 9) * Real.sqrt 3) * (1 - z / skewDomSingZ0) := by rw [hconst]

/-- **Rescaled quadratic local singular expansion.** As `z → skewDomSingZ0` from below,
`(skewDomSingZ0 - z) * (8 + (43 / 9) * √3) ~ (skewAvoidReal z - 1 - √3 / 2) ^ 2`. -/
theorem isEquivalent_sq_skewAvoidReal_sub_domSingS0 :
    (fun z : ℝ ↦ (skewDomSingZ0 - z) * (8 + (43 / 9) * Real.sqrt 3)) ~[𝓝[<] skewDomSingZ0]
      (fun z : ℝ ↦ (skewAvoidReal z - 1 - Real.sqrt 3 / 2) ^ 2) := by
  have hsq := isEquivalent_skewAvoidReal_sub_domSingS0.mul isEquivalent_skewAvoidReal_sub_domSingS0
  refine (hsq.symm.congr_left ?_).congr_right (Eventually.of_forall fun z ↦ by
    simp only [Pi.mul_apply]; ring)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Set.mem_Iio] at hz
  have h1m : 0 ≤ 1 - z / skewDomSingZ0 :=
    (sub_pos.mpr ((div_lt_one skewDomSingZ0_pos).mpr hz)).le
  simp only [Pi.mul_apply]
  calc (-Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * Real.sqrt (1 - z / skewDomSingZ0)) *
          (-Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * Real.sqrt (1 - z / skewDomSingZ0))
      = Real.sqrt (2 + (8 / 9) * Real.sqrt 3) ^ 2 *
          Real.sqrt (1 - z / skewDomSingZ0) ^ 2 := by ring
    _ = (2 + (8 / 9) * Real.sqrt 3) * (1 - z / skewDomSingZ0) := by
          rw [Real.sq_sqrt (by positivity), Real.sq_sqrt h1m]
    _ = (skewDomSingZ0 - z) * (8 + (43 / 9) * Real.sqrt 3) := (skewDomSingZ0_sub_mul_eq z).symm

/-- **Local quadratic singular expansion of `z - skewDomSingZ0`.** As `z → skewDomSingZ0` from
below, `z - skewDomSingZ0 ~ ((216 - 129 * √3) / 121) * (skewAvoidReal z - 1 - √3 / 2) ^ 2`. -/
theorem isEquivalent_sub_domSingZ0_sq_skewAvoidReal :
    (fun z : ℝ ↦ z - skewDomSingZ0) ~[𝓝[<] skewDomSingZ0]
      (fun z : ℝ ↦
        ((216 - 129 * Real.sqrt 3) / 121) * (skewAvoidReal z - 1 - Real.sqrt 3 / 2) ^ 2) := by
  have hconst : ((216 - 129 * Real.sqrt 3) / 121) * (8 + (43 / 9) * Real.sqrt 3) = -1 := by
    linear_combination -1849 / 363 * sq_sqrt_three
  refine ((IsEquivalent.refl (u := fun _ : ℝ ↦ (216 - 129 * Real.sqrt 3) / 121)).mul
    isEquivalent_sq_skewAvoidReal_sub_domSingS0).congr_left (Eventually.of_forall fun z ↦ ?_)
  simp only [Pi.mul_apply]
  linear_combination (skewDomSingZ0 - z) * hconst

private noncomputable def skewEvenPart (z : ℂ) : ℂ :=
  (skewT (skewSigma0 z) + skewT (-skewSigma0 z)) / 2

private noncomputable def skewOddQuotient (z : ℂ) : ℂ :=
  (dslope skewT 0 (skewSigma0 z) + dslope skewT 0 (-skewSigma0 z)) / 2

private lemma skewEvenPart_add_skewOddQuotient_mul (z : ℂ) :
    skewEvenPart z + skewOddQuotient z * skewSigma0 z = skewT (skewSigma0 z) := by
  have h1 : skewSigma0 z * dslope skewT 0 (skewSigma0 z) = skewT (skewSigma0 z) - skewT 0 := by
    simpa using sub_smul_dslope skewT 0 (skewSigma0 z)
  have h2 : (-skewSigma0 z) * dslope skewT 0 (-skewSigma0 z) =
      skewT (-skewSigma0 z) - skewT 0 := by
    simpa using sub_smul_dslope skewT 0 (-skewSigma0 z)
  dsimp only [skewEvenPart, skewOddQuotient]
  linear_combination 1 / 2 * h1 - 1 / 2 * h2

private lemma tendsto_skewSigma0_domSingZ0 :
    Tendsto skewSigma0 (𝓝 (skewDomSingZ0 : ℂ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hw : Tendsto (fun z : ℂ ↦ ‖1 - z / (skewDomSingZ0 : ℂ)‖)
      (𝓝 (skewDomSingZ0 : ℂ)) (𝓝 0) := by
    have h0 : ‖(1 : ℂ) - (skewDomSingZ0 : ℂ) / (skewDomSingZ0 : ℂ)‖ = 0 := by
      rw [div_self (Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'), sub_self, norm_zero]
    exact h0 ▸ (continuous_norm.comp
      (continuous_const.sub (continuous_id.div_const _))).tendsto _
  have hrpow : Tendsto (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) (𝓝 0) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 (1 / 2) (Or.inr (by norm_num))).tendsto
    rwa [Real.zero_rpow (by norm_num)] at hc
  refine (hrpow.comp hw).congr fun z ↦ ?_
  dsimp only [Function.comp_apply, skewSigma0]
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_cpow_real]

private lemma differentiableOn_skewEvenPart_and_skewOddQuotient :
    DifferentiableOn ℂ skewEvenPart (Metric.ball 0 (1 / 4)) ∧
      DifferentiableOn ℂ skewOddQuotient (Metric.ball 0 (1 / 4)) := by
  have hz₀_ne : (skewDomSingZ0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr skewDomSingZ0_pos.ne'
  have hz₀_ball : (skewDomSingZ0 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / 4) := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg skewDomSingZ0_pos.le]
    exact skewDomSingZ0_lt_quarter
  have hdT_diff : DifferentiableOn ℂ (dslope skewT 0) skewUniformizationDomain :=
    (Complex.differentiableOn_dslope
      (isOpen_skewUniformizationDomain.mem_nhds zero_mem_skewUniformizationDomain)).mpr
      analyticOnNhd_skewT.differentiableOn
  have hT_cont0 : ContinuousAt skewT 0 :=
    (analyticOnNhd_skewT 0 zero_mem_skewUniformizationDomain).continuousAt
  have hdT_cont0 : ContinuousAt (dslope skewT 0) 0 :=
    (hdT_diff.differentiableAt
      (isOpen_skewUniformizationDomain.mem_nhds zero_mem_skewUniformizationDomain)).continuousAt
  have hsig_cont : ContinuousAt skewSigma0 (skewDomSingZ0 : ℂ) := by
    rw [ContinuousAt, skewSigma0_self]; exact tendsto_skewSigma0_domSingZ0
  have hA_cont : ContinuousAt skewEvenPart (skewDomSingZ0 : ℂ) :=
    ((hT_cont0.comp_of_eq hsig_cont skewSigma0_self).add
      (hT_cont0.comp_of_eq hsig_cont.neg
        (by rw [Pi.neg_apply, skewSigma0_self, neg_zero]))).div_const 2
  have hG_cont : ContinuousAt skewOddQuotient (skewDomSingZ0 : ℂ) :=
    ((hdT_cont0.comp_of_eq hsig_cont skewSigma0_self).add
      (hdT_cont0.comp_of_eq hsig_cont.neg
        (by rw [Pi.neg_apply, skewSigma0_self, neg_zero]))).div_const 2
  have hpunct : ∀ zw ∈ Metric.ball (0 : ℂ) (1 / 4) \ {(skewDomSingZ0 : ℂ)},
      DifferentiableAt ℂ skewEvenPart zw ∧ DifferentiableAt ℂ skewOddQuotient zw := by
    rintro zw ⟨hz_ball, hz_ne⟩
    rw [Set.mem_singleton_iff] at hz_ne
    let w : ℂ → ℂ := fun z ↦ 1 - z / (skewDomSingZ0 : ℂ)
    have hw_ne : w zw ≠ 0 := fun h0 ↦
      hz_ne ((div_eq_one_iff_eq hz₀_ne).mp (sub_eq_zero.mp h0).symm)
    let r : ℂ → ℂ := fun z ↦ w zw ^ (1 / 2 : ℂ) * (w z / w zw) ^ (1 / 2 : ℂ)
    have hr_diff : DifferentiableAt ℂ r zw :=
      ((((differentiableAt_const (1 : ℂ)).sub
        (differentiableAt_id.div_const (skewDomSingZ0 : ℂ))).div_const _).cpow_const
        (by rw [div_self hw_ne]; exact Complex.one_mem_slitPlane)).const_mul _
    have hr_pm : ∀ z : ℂ, r z = skewSigma0 z ∨ r z = -skewSigma0 z := fun z ↦ by
      refine sq_eq_sq_iff_eq_or_eq_neg.mp ?_
      dsimp only [r]
      rw [mul_pow, one_div, Complex.cpow_ofNat_inv_pow _ 2, Complex.cpow_ofNat_inv_pow _ 2,
        mul_div_cancel₀ _ hw_ne, skewSigma0_sq]
    have hr_dom : r zw ∈ skewUniformizationDomain := by
      rcases hr_pm zw with h | h <;> rw [h]
      · exact skewSigma0_mem_domain_of_mem_quarter_ball hz_ball
      · exact neg_mem_skewUniformizationDomain
          (skewSigma0_mem_domain_of_mem_quarter_ball hz_ball)
    have hT_r := (analyticOnNhd_skewT (r zw) hr_dom).differentiableAt.comp zw hr_diff
    have hT_nr := (analyticOnNhd_skewT (-r zw)
      (neg_mem_skewUniformizationDomain hr_dom)).differentiableAt.comp zw hr_diff.neg
    have hdT_r := (hdT_diff.differentiableAt
      (isOpen_skewUniformizationDomain.mem_nhds hr_dom)).comp zw hr_diff
    have hdT_nr := (hdT_diff.differentiableAt
      (isOpen_skewUniformizationDomain.mem_nhds
        (neg_mem_skewUniformizationDomain hr_dom))).comp zw hr_diff.neg
    have hA_eq : skewEvenPart = fun z ↦ (skewT (r z) + skewT (-r z)) / 2 := by
      ext z; dsimp only [skewEvenPart]
      rcases hr_pm z with h | h <;> rw [h]
      rw [neg_neg]; ring
    have hG_eq : skewOddQuotient =
        fun z ↦ (dslope skewT 0 (r z) + dslope skewT 0 (-r z)) / 2 := by
      ext z; dsimp only [skewOddQuotient]
      rcases hr_pm z with h | h <;> rw [h]
      rw [neg_neg]; ring
    exact ⟨hA_eq ▸ (hT_r.add hT_nr).div_const 2, hG_eq ▸ (hdT_r.add hdT_nr).div_const 2⟩
  exact ⟨(Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds hz₀_ball)).mp
      ⟨fun z hz ↦ (hpunct z hz).1.differentiableWithinAt, hA_cont⟩,
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (Metric.isOpen_ball.mem_nhds hz₀_ball)).mp
      ⟨fun z hz ↦ (hpunct z hz).2.differentiableWithinAt, hG_cont⟩⟩

private lemma real_gamma_neg_one_half : Real.Gamma (-1 / 2) = -2 * Real.sqrt Real.pi := by
  have h := Real.Gamma_add_one (s := -1 / 2) (by norm_num)
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring, Real.Gamma_one_half_eq] at h
  linarith

private lemma cast_multichoose_real_to_complex (α : ℝ) (n : ℕ) :
    ((Ring.multichoose α n : ℝ) : ℂ) = Ring.multichoose (α : ℂ) n := by
  rw [Ring.multichoose_eq_prod_range_div_factorial,
    Ring.multichoose_eq_prod_range_div_factorial]
  push_cast; rfl

/-- **Asymptotic enumeration of skew Dyck paths avoiding `up--down--left`.** As `n → ∞`, the
half-length generating-function coefficients satisfy
`[z^n] S(z) ~ √(2 + (8 / 9) * √3) * (1 / (2 * √π)) * (2 + (3 / 2) * √3) ^ n * n ^ (-3 / 2)`. -/
theorem isEquivalent_coeff_skewAvoidHalfSeries :
    (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * (1 / (2 * Real.sqrt Real.pi)) *
          (2 + (3 / 2) * Real.sqrt 3) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  let R₁ : ℝ := 23 / 100
  have hR₁_sub : Metric.closedBall (0 : ℂ) R₁ ⊆ Metric.ball 0 (1 / 4) :=
    Metric.closedBall_subset_ball (by norm_num [R₁])
  have hAB := differentiableOn_skewEvenPart_and_skewOddQuotient
  have hA_diff := hAB.1.mono (Metric.ball_subset_closedBall.trans hR₁_sub)
  have hG_diff := hAB.2.mono (Metric.ball_subset_closedBall.trans hR₁_sub)
  obtain ⟨M_A0, hMA0⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hAB.1.continuousOn.mono hR₁_sub)
  obtain ⟨M_G0, hMG0⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
    (hAB.2.continuousOn.mono hR₁_sub)
  let q : ℝ := skewDomSingZ0 / R₁
  have hz0_pos := skewDomSingZ0_pos
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := (div_lt_one (by norm_num [R₁])).mpr
    (by dsimp only [R₁]; linarith [skewDomSingZ0_lt_twentyTwo_hundredths])
  have hκ : ∀ k : ℕ, (-1 / 2 : ℂ) ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.div_ofNat_re, Complex.neg_re, Complex.one_re, Complex.natCast_re] at hre
    have hk_nat : 2 * k = 1 := by exact_mod_cast (show (2 * (k : ℝ)) = 1 by linarith)
    omega
  obtain ⟨C_err, _, N₀, hextract⟩ :=
    Combinatorics.Analytic.exists_norm_taylorCoeff_add_cpow_sub_le
      (le_max_left 0 M_A0) (le_max_left 0 M_G0) hq0 hq1 hκ
  have hz0_norm : ‖(skewDomSingZ0 : ℂ)‖ = skewDomSingZ0 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hz0_pos.le]
  have hz0_qR₁ : ‖(skewDomSingZ0 : ℂ)‖ ≤ q * R₁ := by
    rw [hz0_norm]; dsimp only [q, R₁]; norm_num
  have hfun_eq : (fun z ↦ skewEvenPart z +
        skewOddQuotient z * (1 - z / (skewDomSingZ0 : ℂ)) ^ (-(-1 / 2 : ℂ))) =ᶠ[𝓝 0]
      (fun z ↦ z * skewAnalyticBranch z) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hz0_pos)] with z _
    rw [show -(-1 / 2 : ℂ) = (1 / 2 : ℂ) by ring]
    change skewEvenPart z + skewOddQuotient z * skewSigma0 z = z * skewAnalyticBranch z
    rw [skewEvenPart_add_skewOddQuotient_mul, skewAnalyticBranch_props.2.2.1]
  set c_G : ℝ := -skewDomSingZ0 * Real.sqrt (2 + (8 / 9) * Real.sqrt 3)
  have hc_G_ne : c_G ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hz0_pos.ne') (Real.sqrt_pos.mpr (by positivity)).ne'
  have hratio_tendsto : Tendsto
      (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) /
        (Ring.multichoose (-1 / 2 : ℝ) (n + 1) * skewDomSingZ0⁻¹ ^ (n + 1)))
      atTop (𝓝 c_G) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have herr_lim : Tendsto (fun n : ℕ ↦ C_err / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ herr_lim
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hb := hextract hA_diff hG_diff
      (fun z hz ↦ (hMA0 z (Metric.ball_subset_closedBall hz)).trans (le_max_right 0 M_A0))
      (fun z hz ↦ (hMG0 z (Metric.ball_subset_closedBall hz)).trans (le_max_right 0 M_G0))
      (hz0_norm.symm ▸ hz0_pos) hz0_qR₁ (n + 1) (by omega)
    have hG_z0 : skewOddQuotient (skewDomSingZ0 : ℂ) = (c_G : ℂ) := by
      simp [skewOddQuotient, skewSigma0_self, deriv_skewT_zero, c_G]
    rw [hfun_eq.iteratedDeriv_eq (n + 1), iteratedDeriv_succ_mul_skewAnalyticBranch n, hG_z0] at hb
    have hmc_cast : Ring.multichoose (-1 / 2 : ℂ) (n + 1) =
        ((Ring.multichoose (-1 / 2 : ℝ) (n + 1) : ℝ) : ℂ) := by
      rw [cast_multichoose_real_to_complex]; congr 1; push_cast; ring
    have hcast : (((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℂ) /
          (Ring.multichoose (-1 / 2 : ℂ) (n + 1) * (skewDomSingZ0 : ℂ)⁻¹ ^ (n + 1)) - (c_G : ℂ)) =
        ((((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ) /
          (Ring.multichoose (-1 / 2 : ℝ) (n + 1) * skewDomSingZ0⁻¹ ^ (n + 1)) - c_G : ℝ) : ℂ) := by
      rw [hmc_cast]; push_cast; rfl
    rwa [hcast, Complex.norm_real] at hb
  have hκR : ∀ k : ℕ, (-1 / 2 : ℝ) ≠ -(k : ℝ) := fun k hk ↦ by
    have hk_nat : 2 * k = 1 := by exact_mod_cast (show (2 * (k : ℝ)) = 1 by linarith)
    omega
  have heq1 : (fun n : ℕ ↦ ((PowerSeries.coeff n skewAvoidHalfSeries : ℚ) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ c_G * (Ring.multichoose (-1 / 2 : ℝ) (n + 1) *
        skewDomSingZ0⁻¹ ^ (n + 1))) := by
    apply isEquivalent_of_tendsto_one
    have hdiv := hratio_tendsto.div_const c_G
    rw [div_self hc_G_ne] at hdiv
    exact hdiv.congr (fun n ↦ by rw [Pi.div_apply, div_div, mul_comm c_G])
  have hmc_eqv : (fun n : ℕ ↦ Ring.multichoose (-1 / 2 : ℝ) (n + 1)) ~[atTop]
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) / Real.Gamma (-1 / 2)) :=
    ((Real.isEquivalent_multichoose hκR).comp_tendsto (tendsto_add_atTop_nat 1)).congr_right
      (Eventually.of_forall fun n ↦ by
        dsimp only [Function.comp_apply]
        rw [show (-1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) by ring])
  have hrpow_eqv : (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
    apply isEquivalent_of_tendsto_one
    have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hadd : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_ne_atTop 0] with n hn
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      field_simp
    have h1 := ((Real.continuousAt_rpow_const 1 (-(3 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto.comp
      hrat)
    rw [Real.one_rpow] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [Function.comp_apply, Pi.div_apply, Nat.cast_add, Nat.cast_one,
      Real.div_rpow (by positivity) hn_pos.le]
  have heq2 : (fun n : ℕ ↦ c_G * (Ring.multichoose (-1 / 2 : ℝ) (n + 1) *
        skewDomSingZ0⁻¹ ^ (n + 1))) ~[atTop]
      (fun n : ℕ ↦ c_G * (((n : ℝ) ^ (-(3 / 2 : ℝ)) / Real.Gamma (-1 / 2)) *
        skewDomSingZ0⁻¹ ^ (n + 1))) :=
    IsEquivalent.refl.mul ((hmc_eqv.trans (hrpow_eqv.div IsEquivalent.refl)).mul IsEquivalent.refl)
  refine (heq1.trans heq2).congr_right (Eventually.of_forall fun n ↦ ?_)
  dsimp only [c_G]
  rw [real_gamma_neg_one_half, pow_succ skewDomSingZ0⁻¹ n]
  have h1 : skewDomSingZ0 * skewDomSingZ0⁻¹ = 1 := mul_inv_cancel₀ hz0_pos.ne'
  calc -skewDomSingZ0 * Real.sqrt (2 + 8 / 9 * Real.sqrt 3) *
          ((n : ℝ) ^ (-(3 / 2 : ℝ)) / (-2 * Real.sqrt Real.pi) *
            (skewDomSingZ0⁻¹ ^ n * skewDomSingZ0⁻¹))
      = (skewDomSingZ0 * skewDomSingZ0⁻¹) *
          ((-1) / (-2 * Real.sqrt Real.pi)) *
          Real.sqrt (2 + (8 / 9) * Real.sqrt 3) *
          skewDomSingZ0⁻¹ ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by ring
    _ = Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * (1 / (2 * Real.sqrt Real.pi)) *
          (2 + (3 / 2) * Real.sqrt 3) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
          have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          rw [h1, inv_skewDomSingZ0]; field_simp

/-- Asymptotic enumeration of `up--down--left`-avoiding skew Dyck excursions of semilength `n`
(OEIS A128729):
`(skewDyckAvoidSeq n : ℝ) ~ √(2 + (8 / 9) * √3) * (1 / (2 * √π)) * (2 + (3 / 2) * √3) ^ n *
  n ^ (-3 / 2)`. -/
theorem isEquivalent_skewDyckAvoidSeq :
    (fun n : ℕ ↦ (skewDyckAvoidSeq n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * (1 / (2 * Real.sqrt Real.pi)) *
          (2 + (3 / 2) * Real.sqrt 3) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine isEquivalent_coeff_skewAvoidHalfSeries.congr_left (Eventually.of_forall fun n ↦ ?_)
  simp [coeff_skewAvoidHalfSeries_eq_skewDyckAvoidSeq]

/-- Asymptotic enumeration of geometric 2D skew Dyck excursions of length `2 * n` in `ℤ × ℤ`
avoiding contiguous `[.up, .down, .left]` subwords. -/
theorem isEquivalent_card_avoidGeomUDLSkewDyckExcursion :
    (fun n : ℕ ↦
      (Fintype.card
        { p : GeometricSkewDyckPath (2 * n) 0 // AvoidsGeomUDL p.1 } : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦
        Real.sqrt (2 + (8 / 9) * Real.sqrt 3) * (1 / (2 * Real.sqrt Real.pi)) *
          (2 + (3 / 2) * Real.sqrt 3) ^ n * (n : ℝ) ^ (-(3 / 2 : ℝ))) := by
  refine isEquivalent_skewDyckAvoidSeq.congr_left (Eventually.of_forall fun n ↦ ?_)
  dsimp only
  rw [skewDyckAvoidSeq_def]
  exact_mod_cast Fintype.card_congr (avoidGeomUDLSkewDyckPathEquiv (2 * n) 0).symm

end SingularExpansionAndAsymptotics

end Papers.arxiv_2203_10516
