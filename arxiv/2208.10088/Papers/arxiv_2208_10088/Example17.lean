module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seiji Tomita, Oliver Couto, "Diophantine
   Equation $n(x^4+y^4)=z^4+w^4$", arXiv:2208.10088 (v1), https://arxiv.org/abs/2208.10088.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_10088.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 5: Third Method and Example for $17(x^4 + y^4) = z^4 + w^4$

This module formalizes Section 5 of Tomita and Couto (`arXiv:2208.10088v1`, lines 249–311): the
simultaneous quadratic system (lines 258–260), elimination of $z^2$ to conic (3), its rational
parameterization, counterexample to the extraneous denominator $(-5 + k^2)^2$ on line 273
together with the sharp repaired identity, reduction to quartic (4)
$V^2 = 8 U^4 - 50 U^3 + 105 U^2 - 80 U + 13$, explicit birational equivalence with the elliptic
curve $E_{17} : Y^2 = X^3 - 91 X + 330$, the Nagell–Lutz non-torsion proof for $P = (7, -6)$ via
$2P = (70/9, 260/27)$, infinitude of primitive integer solutions, and verification of all four rows
of Table 3.

## Main declarations

- `Papers.arxiv_2208_10088.thirdMethod_eliminates_z_sq`,
  `Papers.arxiv_2208_10088.thirdMethod_fourth_power_identity`,
  `Papers.arxiv_2208_10088.thirdMethod_solves_17`:
  Section 5 third-method elimination, algebraic fourth-power identity, and fourth-power reduction.
- `Papers.arxiv_2208_10088.example17_errata_line273_denom`,
  `Papers.arxiv_2208_10088.example17_repaired_line273`:
  line 273 erratum counterexample and repaired identity.
- `Papers.arxiv_2208_10088.example17Quartic`,
  `Papers.arxiv_2208_10088.example17QuarticSol`,
  `Papers.arxiv_2208_10088.example17Curve`,
  `Papers.arxiv_2208_10088.example17ToQuartic`,
  `Papers.arxiv_2208_10088.quarticToExample17`,
  `Papers.arxiv_2208_10088.example17Point`,
  `Papers.arxiv_2208_10088.example17Point_two_nsmul`,
  `Papers.arxiv_2208_10088.example17Point_three_nsmul`,
  `Papers.arxiv_2208_10088.example17Point_four_nsmul`,
  `Papers.arxiv_2208_10088.example17Point_five_nsmul`,
  `Papers.arxiv_2208_10088.example17Point_not_isOfFinAddOrder`,
  `Papers.arxiv_2208_10088.example17_hasInfinitelyManySolutions`,
  `Papers.arxiv_2208_10088.example17_table3_solutions`:
  Section 5 quartic (4), elliptic curve $E_{17}$, birational maps, multiples $2P$–$5P$ and infinite
  order of $P = (7, -6)$, infinitude of primitive solutions for $n = 17$, and derivation of
  Table 3.

## Source correspondence

* Section 5 (`main.tex`, lines 249–311):
  Third method and example for $17(x^4 + y^4) = z^4 + w^4$
  (`example17_hasInfinitelyManySolutions`) and Table 3 (`example17_table3_solutions`).

## Formalization Notes

* Line 273 writes $\frac{-w^2 + 17y^2}{4} = \frac{4(2k^2 - 5k + 1)(4k^2 - 15k + 13)}{(-5 + k^2)^2}$
  with an extraneous denominator $(-5 + k^2)^2$, failing at $k = 4$ ($884 \neq 884/121$);
  formalized in `example17_errata_line273_denom` and repaired in `example17_repaired_line273`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-- Eliminating $z^2$ between the two simultaneous equations $z^2 - w^2 - 5x^2 - 3y^2 =
2t(4x^2 + w^2 - y^2)$ and $(w^2 + z^2 + 5x^2 + 3y^2)t = -(x^2 + w^2 + 4y^2)$ yields the conic
$(1 + 10t + 8t^2)x^2 + (4 + 6t - 2t^2)y^2 + (2t^2 + 1 + 2t)w^2 = 0$. -/
theorem thirdMethod_eliminates_z_sq {R : Type*} [CommRing R] {x y z w t : R}
    (h1 : z ^ 2 - w ^ 2 - 5 * x ^ 2 - 3 * y ^ 2 = 2 * t * (4 * x ^ 2 + w ^ 2 - y ^ 2))
    (h2 : (w ^ 2 + z ^ 2 + 5 * x ^ 2 + 3 * y ^ 2) * t = -(x ^ 2 + w ^ 2 + 4 * y ^ 2)) :
    (1 + 10 * t + 8 * t ^ 2) * x ^ 2 + (4 + 6 * t - 2 * t ^ 2) * y ^ 2 +
      (2 * t ^ 2 + 1 + 2 * t) * w ^ 2 = 0 := by
  linear_combination h2 - t * h1

/-- Algebraic identity for $n = 17$:
$(z^2 - w^2 - 5x^2 - 3y^2)(w^2 + z^2 + 5x^2 + 3y^2) + 2(4x^2 + w^2 - y^2)(x^2 + w^2 + 4y^2) =
z^4 + w^4 - 17(x^4 + y^4)$. -/
theorem thirdMethod_fourth_power_identity {R : Type*} [CommRing R] (x y z w : R) :
    (z ^ 2 - w ^ 2 - 5 * x ^ 2 - 3 * y ^ 2) * (w ^ 2 + z ^ 2 + 5 * x ^ 2 + 3 * y ^ 2) +
      2 * (4 * x ^ 2 + w ^ 2 - y ^ 2) * (x ^ 2 + w ^ 2 + 4 * y ^ 2) =
      z ^ 4 + w ^ 4 - 17 * (x ^ 4 + y ^ 4) := by
  ring1

/-- Any solution of the simultaneous system over $\mathbb{Q}$ satisfies
$17(x^4 + y^4) = z^4 + w^4$. -/
theorem thirdMethod_solves_17 {x y z w t : ℚ}
    (h1 : z ^ 2 - w ^ 2 - 5 * x ^ 2 - 3 * y ^ 2 = 2 * t * (4 * x ^ 2 + w ^ 2 - y ^ 2))
    (h2 : (w ^ 2 + z ^ 2 + 5 * x ^ 2 + 3 * y ^ 2) * t = -(x ^ 2 + w ^ 2 + 4 * y ^ 2)) :
    IsRationalFourthPowerSumEq 17 x y z w := by
  rw [isRationalFourthPowerSumEq_iff]
  have hid := thirdMethod_fourth_power_identity x y z w
  have hclear : (z ^ 2 - w ^ 2 - 5 * x ^ 2 - 3 * y ^ 2) * (w ^ 2 + z ^ 2 + 5 * x ^ 2 + 3 * y ^ 2) =
      -2 * (4 * x ^ 2 + w ^ 2 - y ^ 2) * (x ^ 2 + w ^ 2 + 4 * y ^ 2) := by
    calc (z ^ 2 - w ^ 2 - 5 * x ^ 2 - 3 * y ^ 2) * (w ^ 2 + z ^ 2 + 5 * x ^ 2 + 3 * y ^ 2)
        = 2 * ((w ^ 2 + z ^ 2 + 5 * x ^ 2 + 3 * y ^ 2) * t) * (4 * x ^ 2 + w ^ 2 - y ^ 2) := by
          rw [h1]; ring1
      _ = -2 * (4 * x ^ 2 + w ^ 2 - y ^ 2) * (x ^ 2 + w ^ 2 + 4 * y ^ 2) := by
          rw [h2]; ring1
  linear_combination -hid - hclear

/-- Parametric $x$-coordinate $2(k - 2)(k - 3)$ for the conic at $t = -5/8$. -/
def thirdMethodParamX {R : Type*} [CommRing R] (k : R) : R :=
  2 * (k - 2) * (k - 3)

/-- Parametric $y$-coordinate $(k - 1)(3k - 7)$ for the conic at $t = -5/8$. -/
def thirdMethodParamY {R : Type*} [CommRing R] (k : R) : R :=
  (k - 1) * (3 * k - 7)

/-- Parametric $w$-coordinate $-(25 + 5k^2 - 22k)$ for the conic at $t = -5/8$. -/
def thirdMethodParamW {R : Type*} [CommRing R] (k : R) : R :=
  -(25 + 5 * k ^ 2 - 22 * k)

/-- The parameterization `(thirdMethodParamX k, thirdMethodParamY k, thirdMethodParamW k)`
solves the conic at $t = -5/8$ (where the conic reduces to $w^2 = 4x^2 + y^2$). -/
theorem thirdMethod_param_solves_conic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : K) :
    let t : K := -5 / 8
    let x : K := thirdMethodParamX k
    let y : K := thirdMethodParamY k
    let w : K := thirdMethodParamW k
    (1 + 10 * t + 8 * t ^ 2) * x ^ 2 + (4 + 6 * t - 2 * t ^ 2) * y ^ 2 +
      (2 * t ^ 2 + 1 + 2 * t) * w ^ 2 = 0 := by
  have h8 : (8 : K) ≠ 0 := by
    have h := pow_ne_zero 3 h2; norm_num at h; exact h
  dsimp only [thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]
  field_simp
  ring1

/-- Counterexample at $k = 4$: $(-w(4)^2 + 17 y(4)^2) / 4 = 884$, whereas the expression with
extraneous denominator $(-5 + k^2)^2$ equals $884 / 121 \neq 884$. -/
theorem example17_errata_line273_denom :
    let k : ℚ := 4
    (-thirdMethodParamW k ^ 2 + 17 * thirdMethodParamY k ^ 2) / 4 ≠
      4 * (2 * k ^ 2 - 5 * k + 1) * (4 * k ^ 2 - 15 * k + 13) / (-5 + k ^ 2) ^ 2 := by
  simp only [thirdMethodParamW, thirdMethodParamY]
  norm_num

/-- Repaired polynomial identity over any field $K$ with $2 \neq 0$:
$(-w(k)^2 + 17 y(k)^2) / 4 = 4(2k^2 - 5k + 1)(4k^2 - 15k + 13)$, and $17(x(k)^4 + y(k)^4) =
((-w(k)^2 + 17y(k)^2)/4)^2 + w(k)^4$. -/
theorem example17_repaired_line273 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (k : K) :
    (-thirdMethodParamW k ^ 2 + 17 * thirdMethodParamY k ^ 2) / 4 =
      4 * (2 * k ^ 2 - 5 * k + 1) * (4 * k ^ 2 - 15 * k + 13) ∧
    17 * (thirdMethodParamX k ^ 4 + thirdMethodParamY k ^ 4) =
      ((-thirdMethodParamW k ^ 2 + 17 * thirdMethodParamY k ^ 2) / 4) ^ 2 +
        thirdMethodParamW k ^ 4 := by
  have h4 : (4 : K) ≠ 0 := by have h := pow_ne_zero 2 h2; norm_num at h; exact h
  have h16 : (16 : K) ≠ 0 := by have h := pow_ne_zero 4 h2; norm_num at h; exact h
  simp only [thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]
  exact ⟨by field_simp; ring1, by field_simp; ring1⟩

/-- The affine quartic equation $V^2 = 8 U^4 - 50 U^3 + 105 U^2 - 80 U + 13$. -/
@[expose] def example17Quartic {R : Type*} [CommRing R] (u v : R) : Prop :=
  QuarticEquation 8 (-50) 105 (-80) 13 u v

/-- Unfolding definition of `example17Quartic`. -/
theorem example17Quartic_def {R : Type*} [CommRing R] (u v : R) :
    example17Quartic u v ↔ v ^ 2 = 8 * u ^ 4 - 50 * u ^ 3 + 105 * u ^ 2 - 80 * u + 13 := by
  simp only [example17Quartic, quarticEquation_iff]
  constructor <;> intro h <;> linear_combination h

/-- Simplification characterization of `example17Quartic`. -/
@[simp, grind =] theorem example17Quartic_iff {R : Type*} [CommRing R] (u v : R) :
    example17Quartic u v ↔ v ^ 2 = 8 * u ^ 4 - 50 * u ^ 3 + 105 * u ^ 2 - 80 * u + 13 :=
  example17Quartic_def u v

/-- Every solution $(U, V)$ of `example17Quartic` yields a rational solution
`(thirdMethodParamX U, thirdMethodParamY U, 2 * V, thirdMethodParamW U)` of
$17(x^4 + y^4) = z^4 + w^4$. -/
theorem example17_ratQuad_of_quartic {R : Type*} [CommRing R] {u v : R}
    (hq : example17Quartic u v) :
    17 * (thirdMethodParamX u ^ 4 + thirdMethodParamY u ^ 4) =
      (2 * v) ^ 4 + thirdMethodParamW u ^ 4 := by
  rw [example17Quartic_iff] at hq
  simp only [thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]
  have hv4 : v ^ 4 = (8 * u ^ 4 - 50 * u ^ 3 + 105 * u ^ 2 - 80 * u + 13) ^ 2 := by
    calc v ^ 4 = (v ^ 2) ^ 2 := by ring1
      _ = _ := by rw [hq]
  ring_nf
  simp only [hv4]
  ring1

/-- The short Weierstrass curve $E_{17} : Y^2 = X^3 - 91 X + 330$. -/
@[expose] def example17Curve {R : Type*} [CommRing R] : WeierstrassCurve R :=
  shortCurve (-91) 330

/-- Unfolding definition of `example17Curve`. -/
theorem example17Curve_def {R : Type*} [CommRing R] :
    (example17Curve : WeierstrassCurve R) = shortCurve (-91) 330 :=
  rfl

/-- Over $\mathbb{Q}$, `example17Curve` is an elliptic curve ($\Delta = 1183744 \neq 0$). -/
theorem example17_isElliptic : (example17Curve (R := ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (example17Curve (R := ℚ)).Δ = 1183744 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, example17Curve_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
      shortCurve_a₄, shortCurve_a₆]
    norm_num
  rw [hΔ]
  norm_num

/-- The $U$-coordinate $(6X - 36 + 2Y)/(Y + 2X - 12)$ of the birational map from $E_{17}$ to
`example17Quartic`. -/
@[expose] def example17ToQuarticU {K : Type*} [Field K] (x y : K) : K :=
  (6 * x - 36 + 2 * y) / (y + 2 * x - 12)

/-- The $V$-coordinate $(-18 X^2 - 114 + X^3 + 91 X)/(Y + 2X - 12)^2$ of the birational map
from $E_{17}$ to `example17Quartic`. -/
@[expose] def example17ToQuarticV {K : Type*} [Field K] (x y : K) : K :=
  (-18 * x ^ 2 - 114 + x ^ 3 + 91 * x) / (y + 2 * x - 12) ^ 2

/-- The birational map $(X, Y) \mapsto (U, V)$ from $E_{17}$ to `example17Quartic`. -/
@[expose] def example17ToQuartic {K : Type*} [Field K] (p : K × K) : K × K :=
  (example17ToQuarticU p.1 p.2, example17ToQuarticV p.1 p.2)

/-- First coordinate of `example17ToQuartic`. -/
@[simp, grind =] theorem example17ToQuartic_fst {K : Type*} [Field K] (p : K × K) :
    (example17ToQuartic p).1 = example17ToQuarticU p.1 p.2 :=
  rfl

/-- Second coordinate of `example17ToQuartic`. -/
@[simp, grind =] theorem example17ToQuartic_snd {K : Type*} [Field K] (p : K × K) :
    (example17ToQuartic p).2 = example17ToQuarticV p.1 p.2 :=
  rfl

/-- The $X$-coordinate $(2V + 6 - U^2)/(U^2 - 4U + 4)$ of the inverse birational map from
`example17Quartic` to $E_{17}$. -/
@[expose] def quarticToExample17X {K : Type*} [Field K] (u v : K) : K :=
  (2 * v + 6 - u ^ 2) / (u ^ 2 - 4 * u + 4)

/-- The $Y$-coordinate $(12V - 108 + 180 U - 90 U^2 - 4 V U + 14 U^3)/(U^3 - 6 U^2 + 12 U - 8)$
of the inverse birational map from `example17Quartic` to $E_{17}$. -/
@[expose] def quarticToExample17Y {K : Type*} [Field K] (u v : K) : K :=
  (12 * v - 108 + 180 * u - 90 * u ^ 2 - 4 * v * u + 14 * u ^ 3) /
    (u ^ 3 - 6 * u ^ 2 + 12 * u - 8)

/-- The inverse birational map $(U, V) \mapsto (X, Y)$ from `example17Quartic` to $E_{17}$. -/
@[expose] def quarticToExample17 {K : Type*} [Field K] (p : K × K) : K × K :=
  (quarticToExample17X p.1 p.2, quarticToExample17Y p.1 p.2)

/-- First coordinate of `quarticToExample17`. -/
@[simp, grind =] theorem quarticToExample17_fst {K : Type*} [Field K] (p : K × K) :
    (quarticToExample17 p).1 = quarticToExample17X p.1 p.2 :=
  rfl

/-- Second coordinate of `quarticToExample17`. -/
@[simp, grind =] theorem quarticToExample17_snd {K : Type*} [Field K] (p : K × K) :
    (quarticToExample17 p).2 = quarticToExample17Y p.1 p.2 :=
  rfl

/-- Soundness of `example17ToQuartic`: every affine solution $(X, Y)$ of $E_{17}$ with
$Y + 2X - 12 \neq 0$ maps to a solution of `example17Quartic`. -/
theorem example17ToQuartic_sound {K : Type*} [Field K] {x y : K}
    (hden : y + 2 * x - 12 ≠ 0)
    (heq : (example17Curve (R := K)).toAffine.Equation x y) :
    example17Quartic (example17ToQuarticU x y) (example17ToQuarticV x y) := by
  rw [Affine.equation_iff] at heq
  simp only [example17Curve_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
    shortCurve_a₆] at heq
  have hy2 : y ^ 2 = x ^ 3 - 91 * x + 330 := by linear_combination heq
  have hy4 : y ^ 4 = (x ^ 3 - 91 * x + 330) ^ 2 := by
    calc y ^ 4 = (y ^ 2) ^ 2 := by ring1
      _ = _ := by rw [hy2]
  clear heq
  rw [example17Quartic_iff]
  simp only [example17ToQuarticU, example17ToQuarticV, div_pow]
  set d : K := y + 2 * x - 12
  field_simp; dsimp only [d]; ring_nf; simp only [hy4, hy2]; ring1

/-- Soundness of `quarticToExample17`: every solution $(U, V)$ of `example17Quartic` with
$U \neq 2$ maps to an affine solution of $E_{17}$. -/
theorem quarticToExample17_sound {K : Type*} [Field K] {u v : K} (hu : u ≠ 2)
    (hq : example17Quartic u v) :
    (example17Curve (R := K)).toAffine.Equation
      (quarticToExample17X u v) (quarticToExample17Y u v) := by
  have hu2 : u - 2 ≠ 0 := sub_ne_zero.mpr hu
  rw [example17Quartic_iff] at hq
  have hv3 : v ^ 3 = v * (8 * u ^ 4 - 50 * u ^ 3 + 105 * u ^ 2 - 80 * u + 13) := by
    calc v ^ 3 = v * v ^ 2 := by ring1
      _ = _ := by rw [hq]
  rw [Affine.equation_iff]
  simp only [example17Curve_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
    shortCurve_a₆, quarticToExample17X, quarticToExample17Y]
  have hsq : u ^ 2 - 4 * u + 4 = (u - 2) ^ 2 := by ring1
  have hcu : u ^ 3 - 6 * u ^ 2 + 12 * u - 8 = (u - 2) ^ 3 := by ring1
  rw [hsq, hcu]; field_simp; ring_nf; simp only [hv3, hq]; ring1

/-- Left-inverse round-trip identity on $E_{17}$: `quarticToExample17 (example17ToQuartic (x, y)) =
(x, y)` whenever $(x, y)$ lies on $E_{17}$ with $Y + 2X - 12 \neq 0$ and $2 \neq 0$. -/
theorem quarticToExample17_example17ToQuartic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {x y : K}
    (hden : y + 2 * x - 12 ≠ 0)
    (heq : (example17Curve (R := K)).toAffine.Equation x y) :
    quarticToExample17 (example17ToQuartic (x, y)) = (x, y) := by
  rw [Affine.equation_iff] at heq
  simp only [example17Curve_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
    shortCurve_a₆] at heq
  have hy2 : y ^ 2 = x ^ 3 - 91 * x + 330 := by linear_combination heq
  have hy3 : y ^ 3 = y * (x ^ 3 - 91 * x + 330) := by
    calc y ^ 3 = y * y ^ 2 := by ring1
      _ = _ := by rw [hy2]
  have hu2 : example17ToQuarticU x y - 2 ≠ 0 := by
    simp only [example17ToQuarticU]
    intro h0
    have h1 : (6 * x - 36 + 2 * y) / (y + 2 * x - 12) = 2 := sub_eq_zero.mp h0
    rw [div_eq_iff hden] at h1
    have hlin : 2 * (x - 6) = 0 := by linear_combination h1
    have hx6 : x = 6 := sub_eq_zero.mp ((mul_eq_zero.mp hlin).resolve_left h2)
    rw [hx6] at heq
    norm_num at heq
    rw [hx6, heq] at hden
    norm_num at hden
  clear heq
  have hden2 : example17ToQuarticU x y ^ 2 - 4 * example17ToQuarticU x y + 4 ≠ 0 := by
    have hfac : example17ToQuarticU x y ^ 2 - 4 * example17ToQuarticU x y + 4 =
        (example17ToQuarticU x y - 2) ^ 2 := by ring1
    rw [hfac]
    exact pow_ne_zero 2 hu2
  have hden3 : example17ToQuarticU x y ^ 3 - 6 * example17ToQuarticU x y ^ 2 +
      12 * example17ToQuarticU x y - 8 ≠ 0 := by
    have hfac : example17ToQuarticU x y ^ 3 - 6 * example17ToQuarticU x y ^ 2 +
        12 * example17ToQuarticU x y - 8 = (example17ToQuarticU x y - 2) ^ 3 := by ring1
    rw [hfac]
    exact pow_ne_zero 3 hu2
  simp only [example17ToQuarticU] at hden2 hden3
  ext
  · simp only [quarticToExample17_fst, example17ToQuartic_fst, example17ToQuartic_snd,
      quarticToExample17X, example17ToQuarticU, example17ToQuarticV]
    rw [div_eq_iff hden2]; simp only [div_pow]; set d : K := y + 2 * x - 12
    field_simp; dsimp only [d]; ring_nf; simp only [hy2]; ring1
  · simp only [quarticToExample17_snd, example17ToQuartic_fst, example17ToQuartic_snd,
      quarticToExample17Y, example17ToQuarticU, example17ToQuarticV]
    rw [div_eq_iff hden3]; simp only [div_pow]; set d : K := y + 2 * x - 12
    field_simp; dsimp only [d]; ring_nf; simp only [hy3]; ring1

/-- Right-inverse round-trip identity on `example17Quartic`: `example17ToQuartic
(quarticToExample17 (u, v)) = (u, v)` whenever $(u, v)$ satisfies `example17Quartic` with
$u \neq 2$ and `quarticToExample17Y u v + 2 * quarticToExample17X u v - 12 ≠ 0`. -/
theorem example17ToQuartic_quarticToExample17 {K : Type*} [Field K] {u v : K} (hu : u ≠ 2)
    (hden : quarticToExample17Y u v + 2 * quarticToExample17X u v - 12 ≠ 0)
    (hq : example17Quartic u v) :
    example17ToQuartic (quarticToExample17 (u, v)) = (u, v) := by
  have hu2 : u - 2 ≠ 0 := sub_ne_zero.mpr hu
  have hsq : u ^ 2 - 4 * u + 4 = (u - 2) ^ 2 := by ring1
  have hcu : u ^ 3 - 6 * u ^ 2 + 12 * u - 8 = (u - 2) ^ 3 := by ring1
  rw [example17Quartic_iff] at hq
  have hv3 : v ^ 3 = v * (8 * u ^ 4 - 50 * u ^ 3 + 105 * u ^ 2 - 80 * u + 13) := by
    calc v ^ 3 = v * v ^ 2 := by ring1
      _ = _ := by rw [hq]
  ext
  · simp only [example17ToQuartic_fst, quarticToExample17_fst, quarticToExample17_snd,
      example17ToQuarticU]
    rw [div_eq_iff hden]; simp only [quarticToExample17X, quarticToExample17Y]
    rw [hsq, hcu]; field_simp; ring1
  · simp only [example17ToQuartic_snd, quarticToExample17_fst, quarticToExample17_snd,
      example17ToQuarticV]
    rw [div_eq_iff (pow_ne_zero 2 hden)]; simp only [quarticToExample17X, quarticToExample17Y]
    rw [hsq, hcu]; field_simp; ring_nf; simp only [hv3, hq]; ring1

/-- Rational solution `(x, y, z, w)` on $17(x^4 + y^4) = z^4 + w^4$ associated to `(u, v)` on
`example17Quartic`. -/
@[expose] def example17QuarticSol {R : Type*} [CommRing R] (u v : R) : R × R × R × R :=
  (thirdMethodParamX u, thirdMethodParamY u, 2 * v, thirdMethodParamW u)

/-- Unfolding definition of `example17QuarticSol`. -/
theorem example17QuarticSol_def {R : Type*} [CommRing R] (u v : R) :
    example17QuarticSol u v =
      (thirdMethodParamX u, thirdMethodParamY u, 2 * v, thirdMethodParamW u) :=
  rfl

/-- Nonsingularity of $P = (7, -6)$ on $E_{17}$. -/
lemma example17Point_nonsingular :
    (example17Curve (R := ℚ)).toAffine.Nonsingular 7 (-6) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example17Curve_def, shortCurve_a₄,
    shortCurve_a₆]
  norm_num

/-- The distinguished rational point $P = (7, -6)$ on $E_{17}$. -/
def example17Point : (example17Curve (R := ℚ)).toAffine.Point :=
  Affine.Point.some 7 (-6) example17Point_nonsingular

/-- Nonsingularity of $2P = (70/9, 260/27)$ on $E_{17}$. -/
lemma example17Point2_nonsingular :
    (example17Curve (R := ℚ)).toAffine.Nonsingular (70 / 9) (260 / 27) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example17Curve_def, shortCurve_a₄,
    shortCurve_a₆]
  norm_num

/-- Explicit doubling $2P = (70/9, 260/27)$ on $E_{17}$. -/
theorem example17Point_two_nsmul :
    (2 : ℕ) • example17Point =
      Affine.Point.some (70 / 9) (260 / 27) example17Point2_nonsingular := by
  have hy_ne : (-6 : ℚ) ≠ (example17Curve (R := ℚ)).toAffine.negY 7 (-6) := by
    simp only [Affine.negY, example17Curve_def, shortCurve_a₁, shortCurve_a₃]
    norm_num
  rw [example17Point, two_nsmul, Affine.Point.add_self_of_Y_ne hy_ne, Affine.Point.some.injEq]
  have hsl : (example17Curve (R := ℚ)).toAffine.slope 7 7 (-6) (-6) = -14 / 3 := by
    rw [Affine.slope_of_Y_ne rfl hy_ne]
    simp only [Affine.negY, example17Curve_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃,
      shortCurve_a₄]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hsl]
    simp only [Affine.addX, example17Curve_def, shortCurve_a₁, shortCurve_a₂]
    norm_num
  · rw [hsl]
    simp only [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example17Curve_def,
      shortCurve_a₁, shortCurve_a₂, shortCurve_a₃]
    norm_num

private lemma example17_add_P {x₁ y₁ x₃ y₃ : ℚ}
    (hns₁ : (example17Curve (R := ℚ)).toAffine.Nonsingular x₁ y₁)
    (hns₃ : (example17Curve (R := ℚ)).toAffine.Nonsingular x₃ y₃)
    (hx : x₁ ≠ 7)
    (hx₃ : (example17Curve (R := ℚ)).toAffine.addX x₁ 7
      ((y₁ - (-6)) / (x₁ - 7)) = x₃)
    (hy₃ : (example17Curve (R := ℚ)).toAffine.addY x₁ 7 y₁
      ((y₁ - (-6)) / (x₁ - 7)) = y₃) :
    Affine.Point.some x₁ y₁ hns₁ + example17Point = Affine.Point.some x₃ y₃ hns₃ := by
  rw [example17Point, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq,
    Affine.slope_of_X_ne hx]
  exact ⟨hx₃, hy₃⟩

/-- Nonsingularity of $3P = (19063/49, -2631222/343)$ on $E_{17}$. -/
lemma example17Point3_nonsingular :
    (example17Curve (R := ℚ)).toAffine.Nonsingular (19063 / 49) (-2631222 / 343) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example17Curve_def, shortCurve_a₄,
    shortCurve_a₆]
  norm_num

/-- Explicit multiple $3P = (19063/49, -2631222/343)$ on $E_{17}$. -/
theorem example17Point_three_nsmul :
    (3 : ℕ) • example17Point =
      Affine.Point.some (19063 / 49) (-2631222 / 343) example17Point3_nonsingular := by
  rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, example17Point_two_nsmul]
  exact example17_add_P example17Point2_nonsingular example17Point3_nonsingular (by norm_num)
    (by simp [Affine.addX, example17Curve_def]; norm_num)
    (by simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example17Curve_def]; norm_num)

/-- Nonsingularity of $4P = (15858241/2433600, -14059816289/3796416000)$ on $E_{17}$. -/
lemma example17Point4_nonsingular :
    (example17Curve (R := ℚ)).toAffine.Nonsingular
      (15858241 / 2433600) (-14059816289 / 3796416000) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example17Curve_def, shortCurve_a₄,
    shortCurve_a₆]
  norm_num

/-- Explicit multiple $4P = (15858241/2433600, -14059816289/3796416000)$ on $E_{17}$. -/
theorem example17Point_four_nsmul :
    (4 : ℕ) • example17Point = Affine.Point.some
      (15858241 / 2433600) (-14059816289 / 3796416000) example17Point4_nonsingular := by
  rw [show (4 : ℕ) = 3 + 1 by decide, add_nsmul, one_nsmul, example17Point_three_nsmul]
  exact example17_add_P example17Point3_nonsingular example17Point4_nonsingular (by norm_num)
    (by simp [Affine.addX, example17Curve_def]; norm_num)
    (by simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example17Curve_def]; norm_num)

/-- Nonsingularity of
$5P = (255356243863/28270050769, 74401012889957802/4753241526147353)$ on $E_{17}$. -/
lemma example17Point5_nonsingular :
    (example17Curve (R := ℚ)).toAffine.Nonsingular
      (255356243863 / 28270050769) (74401012889957802 / 4753241526147353) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example17Curve_def, shortCurve_a₄,
    shortCurve_a₆]
  norm_num

/-- Explicit multiple
$5P = (255356243863/28270050769, 74401012889957802/4753241526147353)$ on $E_{17}$. -/
theorem example17Point_five_nsmul :
    (5 : ℕ) • example17Point = Affine.Point.some
      (255356243863 / 28270050769) (74401012889957802 / 4753241526147353)
      example17Point5_nonsingular := by
  rw [show (5 : ℕ) = 4 + 1 by decide, add_nsmul, one_nsmul, example17Point_four_nsmul]
  exact example17_add_P example17Point4_nonsingular example17Point5_nonsingular (by norm_num)
    (by simp [Affine.addX, example17Curve_def]; norm_num)
    (by simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example17Curve_def]; norm_num)

/-- By Nagell–Lutz applied to $2P = (70/9, 260/27)$ ($70/9 \notin \mathbb{Z}$), $P = (7, -6)$
has infinite order and $E_{17}(\mathbb{Q})$ is infinite. -/
theorem example17Point_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder example17Point ∧ Infinite (example17Curve (R := ℚ)).toAffine.Point := by
  have hcurve : (example17Curve (R := ℤ)).baseChange ℚ = example17Curve (R := ℚ) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, example17Curve_def,
      shortCurve_a₄, shortCurve_a₆]
  have hx4 : ¬ IsLocalization.IsInteger ℤ (4 * (70 / 9 : ℚ)) := by
    rintro ⟨z, hz⟩
    rw [eq_intCast] at hz
    norm_num at hz
    have hz_int : 9 * z = 280 := Int.cast_injective (α := ℚ) (by push_cast; linarith)
    omega
  have hnot_tor_2 : ¬ IsOfFinAddOrder ((2 : ℕ) • example17Point) := by
    rw [example17Point_two_nsmul]
    have hns' :
        ((example17Curve (R := ℤ)).baseChange ℚ).toAffine.Nonsingular (70 / 9) (260 / 27) :=
      hcurve.symm ▸ example17Point2_nonsingular
    have hnot_tor_base :
        ¬ IsOfFinAddOrder (Affine.Point.some (70 / 9) (260 / 27) hns') :=
      not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger
        (example17Curve (R := ℤ)) hns' hx4
    revert hns' hnot_tor_base
    rw [hcurve]
    intro _ hnot_tor_base
    exact hnot_tor_base
  have hnot_tor : ¬ IsOfFinAddOrder example17Point := by
    intro htor
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor
    obtain ⟨m, hm, hmP⟩ := htor
    apply hnot_tor_2
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨m, hm, by rw [← mul_nsmul, mul_comm, mul_nsmul, hmP, nsmul_zero]⟩
  have hinj : Function.Injective (fun n : ℕ ↦ n • example17Point) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr hnot_tor
  exact ⟨hnot_tor, Infinite.of_injective _ hinj⟩

private lemma poly_roots_finite {P : Polynomial ℚ} (hP : P ≠ 0) :
    {x : ℚ | P.IsRoot x}.Finite := by
  refine P.roots.toFinset.finite_toSet.subset fun x hx ↦ ?_
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP]
  exact hx

private lemma thirdMethodParamY_ne_zero_of_quartic {u v : ℚ} (hq : example17Quartic u v) :
    thirdMethodParamY u ≠ 0 := by
  intro hy0
  simp only [thirdMethodParamY, mul_eq_zero] at hy0
  rw [example17Quartic_iff] at hq
  have hv2 : 0 ≤ v ^ 2 := sq_nonneg v
  rcases hy0 with hu1 | hu7
  · have h1 : u = 1 := sub_eq_zero.mp hu1
    rw [h1] at hq; norm_num at hq; linarith
  · have h7 : u = 7 / 3 := by linear_combination hu7 / 3
    rw [h7] at hq; norm_num at hq; linarith

/-- $17(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive nonzero integer solutions. -/
theorem example17_hasInfinitelyManySolutions : HasInfinitelyManySolutions 17 := by
  have : (example17Curve (R := ℚ)).IsElliptic := example17_isElliptic
  have hE_inf : Infinite (example17Curve (R := ℚ)).toAffine.Point :=
    example17Point_not_isOfFinAddOrder.2
  have hE_eq_inf : {p : ℚ × ℚ | (example17Curve (R := ℚ)).toAffine.Equation p.1 p.2}.Infinite := by
    have hpt := (example17Curve (R := ℚ)).toAffine.pointEquiv.infinite_iff.mp hE_inf
    have hopt := (Option.infinite_iff
      (α := {xy : ℚ × ℚ // (example17Curve (R := ℚ)).toAffine.Equation xy.1 xy.2})).mp hpt
    exact Set.infinite_coe_iff.mp hopt
  have hE_reg_inf :
      {p : ℚ × ℚ | (example17Curve (R := ℚ)).toAffine.Equation p.1 p.2 ∧
        p.2 + 2 * p.1 - 12 ≠ 0}.Infinite := by
    have hline_fin :
        {p : ℚ × ℚ | (example17Curve (R := ℚ)).toAffine.Equation p.1 p.2 ∧
          p.2 + 2 * p.1 - 12 = 0}.Finite := by
      let Pline : Polynomial ℚ :=
        Polynomial.X ^ 3 - Polynomial.C 4 * Polynomial.X ^ 2 -
          Polynomial.C 43 * Polynomial.X + Polynomial.C 186
      have hPline_ne : Pline ≠ 0 := by
        intro h0
        have hc : Pline.coeff 3 = 0 := by rw [h0]; simp
        simp only [Pline, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
          Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc
        norm_num at hc
      refine ((poly_roots_finite hPline_ne).image (fun x ↦ (x, 12 - 2 * x))).subset ?_
      rintro ⟨x, y⟩ ⟨heq, hlin⟩
      have hy : y = 12 - 2 * x := by linear_combination hlin
      refine ⟨x, ?_, Prod.ext rfl hy.symm⟩
      rw [Affine.equation_iff] at heq
      simp only [example17Curve_def, shortCurve_a₁, shortCurve_a₂, shortCurve_a₃, shortCurve_a₄,
        shortCurve_a₆, hy] at heq
      change Pline.IsRoot x
      rw [Polynomial.IsRoot.def]
      simp only [Pline, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_mul]
      linear_combination -heq
    refine (Set.infinite_union.mp (hE_eq_inf.mono fun ⟨x, y⟩ heq ↦ ?_)).resolve_right
      hline_fin.not_infinite
    by_cases hden : y + 2 * x - 12 = 0
    · exact Or.inr ⟨heq, hden⟩
    · exact Or.inl ⟨heq, hden⟩
  have hQ_inf : {p : ℚ × ℚ | example17Quartic p.1 p.2}.Infinite := by
    have himg_inf : (example17ToQuartic ''
        {p : ℚ × ℚ | (example17Curve (R := ℚ)).toAffine.Equation p.1 p.2 ∧
          p.2 + 2 * p.1 - 12 ≠ 0}).Infinite := by
      intro hfin
      refine hE_reg_inf (Set.Finite.of_finite_fibers example17ToQuartic hfin ?_)
      rintro uv ⟨⟨x₀, y₀⟩, ⟨heq₀, hden₀⟩, rfl⟩
      refine (({(x₀, y₀)} : Set (ℚ × ℚ)).toFinite).subset ?_
      rintro ⟨x', y'⟩ ⟨⟨heq', hden'⟩, hmap⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmap ⊢
      have h1 := quarticToExample17_example17ToQuartic two_ne_zero hden₀ heq₀
      have h2 := quarticToExample17_example17ToQuartic two_ne_zero hden' heq'
      rw [hmap] at h2
      exact h2.symm.trans h1
    refine himg_inf.mono ?_
    rintro _ ⟨⟨x, y⟩, ⟨heq, hden⟩, rfl⟩
    exact example17ToQuartic_sound hden heq
  let χ : ℚ × ℚ → ℚ × ℚ × ℚ × ℚ := fun p ↦
    (thirdMethodParamX p.1, thirdMethodParamY p.1, 2 * p.2, thirdMethodParamW p.1)
  have hχ_fibers : ∀ q : ℚ × ℚ × ℚ × ℚ, {p : ℚ × ℚ | χ p = q}.Finite := by
    intro q
    let Q : Polynomial ℚ :=
      Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 10 * Polynomial.X +
        Polynomial.C (12 - q.1)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc2 : Q.coeff 2 = 0 := by rw [hQ0]; simp
      simp only [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc2
      norm_num at hc2
    refine ((poly_roots_finite hQ_ne).prod (Set.finite_singleton (q.2.2.1 / 2))).subset ?_
    rintro ⟨u, v⟩ hχu
    have hx : thirdMethodParamX u = q.1 := congrArg Prod.fst hχu
    have hz : 2 * v = q.2.2.1 := congrArg (fun p ↦ p.2.2.1) hχu
    simp only [thirdMethodParamX] at hx
    have hv : v = q.2.2.1 / 2 := by linear_combination hz / 2
    refine ⟨?_, hv⟩
    change Q.IsRoot u
    rw [Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hx
  have hS_inf : (χ '' {p : ℚ × ℚ | example17Quartic p.1 p.2}).Infinite := by
    intro hfin
    exact hQ_inf (Set.Finite.of_finite_fibers χ hfin fun q _ ↦ (hχ_fibers q).subset fun _ h ↦ h.2)
  refine hasInfinitelyManySolutions_of_infinite_rat_x_div_y
    (S := χ '' {p : ℚ × ℚ | example17Quartic p.1 p.2}) hS_inf ?_ ?_
  · rintro _ ⟨⟨u, v⟩, hq, rfl⟩
    refine ⟨?_, thirdMethodParamY_ne_zero_of_quartic hq⟩
    rw [isRationalFourthPowerSumEq_iff]
    exact_mod_cast example17_ratQuad_of_quartic hq
  · intro r
    let P : Polynomial ℚ :=
      Polynomial.C (2 - 3 * r) * Polynomial.X ^ 2 +
        Polynomial.C (-10 + 10 * r) * Polynomial.X + Polynomial.C (12 - 7 * r)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0 : P.coeff 0 = 0 := by rw [hP0]; simp
      have hc2 : P.coeff 2 = 0 := by rw [hP0]; simp
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc0 hc2
      norm_num at hc0 hc2
      linarith
    have hUV_fin : {p : ℚ × ℚ | example17Quartic p.1 p.2 ∧ P.IsRoot p.1}.Finite := by
      refine Set.Finite.of_finite_fibers Prod.fst ((poly_roots_finite hP_ne).subset ?_) ?_
      · rintro u ⟨⟨u', v'⟩, ⟨-, hroot⟩, rfl⟩
        exact hroot
      · rintro u ⟨⟨u₀, v₀⟩, ⟨hq₀, -⟩, rfl⟩
        refine (({(u₀, v₀), (u₀, -v₀)} : Set (ℚ × ℚ)).toFinite).subset ?_
        rintro ⟨u', v'⟩ ⟨⟨hq', -⟩, hfst⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfst
        subst hfst
        rw [example17Quartic_iff] at hq₀ hq'
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq'.trans hq₀.symm) with rfl | rfl <;> simp
    refine (hUV_fin.image χ).subset ?_
    rintro q ⟨⟨⟨u, v⟩, hq, rfl⟩, hr⟩
    refine ⟨⟨u, v⟩, ⟨hq, ?_⟩, rfl⟩
    simp only [χ] at hr
    rw [div_eq_iff (thirdMethodParamY_ne_zero_of_quartic hq)] at hr
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    simp only [thirdMethodParamX, thirdMethodParamY] at hr
    linear_combination hr

private lemma example17_table3_row {k : ℕ} {X Y : ℚ}
    {hns : (example17Curve (R := ℚ)).toAffine.Nonsingular X Y}
    (hkP : k • example17Point = Affine.Point.some X Y hns) (hden : Y + 2 * X - 12 ≠ 0)
    {c sx sy sz sw : ℚ} (hc : c ≠ 0)
    (hsx : sx ^ 4 = 1) (hsy : sy ^ 4 = 1) (hsz : sz ^ 4 = 1) (hsw : sw ^ 4 = 1)
    {tx ty tz tw : ℤ}
    (hsol : example17QuarticSol (example17ToQuarticU X Y) (example17ToQuarticV X Y) =
      (c * sx * (tx : ℚ), c * sy * (ty : ℚ), c * sz * (tz : ℚ), c * sw * (tw : ℚ)))
    (hnz : tx ≠ 0 ∨ ty ≠ 0 ∨ tz ≠ 0 ∨ tw ≠ 0)
    (hgcd : Nat.gcd (Nat.gcd tx.natAbs ty.natAbs) (Nat.gcd tz.natAbs tw.natAbs) = 1) :
    k • example17Point = Affine.Point.some X Y hns ∧
      example17QuarticSol (example17ToQuarticU X Y) (example17ToQuarticV X Y) =
        (c * sx * (tx : ℚ), c * sy * (ty : ℚ), c * sz * (tz : ℚ), c * sw * (tw : ℚ)) ∧
      IsPrimitiveFourthPowerSol 17 tx ty tz tw := by
  refine ⟨hkP, hsol, ?_⟩
  rw [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
  refine ⟨?_, hnz, hgcd⟩
  let u := example17ToQuarticU X Y
  let v := example17ToQuarticV X Y
  have hrat := example17_ratQuad_of_quartic (example17ToQuartic_sound hden hns.left)
  change 17 * ((example17QuarticSol u v).1 ^ 4 + (example17QuarticSol u v).2.1 ^ 4) =
      (example17QuarticSol u v).2.2.1 ^ 4 + (example17QuarticSol u v).2.2.2 ^ 4 at hrat
  change example17QuarticSol u v =
      (c * sx * (tx : ℚ), c * sy * (ty : ℚ), c * sz * (tz : ℚ), c * sw * (tw : ℚ)) at hsol
  rw [hsol] at hrat
  have hscaled : c ^ 4 * (17 * ((tx : ℚ) ^ 4 + (ty : ℚ) ^ 4)) =
      c ^ 4 * ((tz : ℚ) ^ 4 + (tw : ℚ) ^ 4) := by
    calc c ^ 4 * (17 * ((tx : ℚ) ^ 4 + (ty : ℚ) ^ 4))
        = 17 * (c ^ 4 * sx ^ 4 * (tx : ℚ) ^ 4 + c ^ 4 * sy ^ 4 * (ty : ℚ) ^ 4) := by
          rw [hsx, hsy]; ring1
      _ = 17 * ((c * sx * (tx : ℚ)) ^ 4 + (c * sy * (ty : ℚ)) ^ 4) := by ring1
      _ = (c * sz * (tz : ℚ)) ^ 4 + (c * sw * (tw : ℚ)) ^ 4 := hrat
      _ = c ^ 4 * sz ^ 4 * (tz : ℚ) ^ 4 + c ^ 4 * sw ^ 4 * (tw : ℚ) ^ 4 := by ring1
      _ = c ^ 4 * ((tz : ℚ) ^ 4 + (tw : ℚ) ^ 4) := by rw [hsz, hsw]; ring1
  exact Int.cast_injective (α := ℚ)
    (by push_cast; exact mul_left_cancel₀ (pow_ne_zero 4 hc) hscaled)

/-- Derivation and verification of the four primitive nonzero integer solutions of
$17(x^4 + y^4) = z^4 + w^4$ obtained from the multiples $2P, 3P, 4P, 5P$ of `example17Point`
via `example17ToQuartic` and `example17QuarticSol`. -/
theorem example17_table3_solutions :
    ((2 : ℕ) • example17Point =
        Affine.Point.some (70 / 9) (260 / 27) example17Point2_nonsingular ∧
      example17QuarticSol (example17ToQuarticU (70 / 9) (260 / 27))
          (example17ToQuarticV (70 / 9) (260 / 27)) =
        ((1 / 7921 : ℚ) * (-1) * 3120, (1 / 7921) * (-1) * 1921,
          (1 / 7921) * (-1) * 2242, (1 / 7921) * (-1) * 6529) ∧
      IsPrimitiveFourthPowerSol 17 3120 1921 2242 6529) ∧
    ((3 : ℕ) • example17Point =
        Affine.Point.some (19063 / 49) (-2631222 / 343) example17Point3_nonsingular ∧
      example17QuarticSol (example17ToQuarticU (19063 / 49) (-2631222 / 343))
          (example17ToQuarticV (19063 / 49) (-2631222 / 343)) =
        ((1 / 74718736 : ℚ) * 1 * 18418554, (1 / 74718736) * (-1) * 88538885,
          (1 / 74718736) * 1 * 176117272, (1 / 74718736) * (-1) * 95896333) ∧
      IsPrimitiveFourthPowerSol 17 18418554 88538885 176117272 95896333) ∧
    ((4 : ℕ) • example17Point = Affine.Point.some
        (15858241 / 2433600) (-14059816289 / 3796416000) example17Point4_nonsingular ∧
      example17QuarticSol
          (example17ToQuarticU (15858241 / 2433600) (-14059816289 / 3796416000))
          (example17ToQuarticV (15858241 / 2433600) (-14059816289 / 3796416000)) =
        ((1 / 81806399106721 : ℚ) * 1 * 87733253643360,
          (1 / 81806399106721) * (-1) * 108376421998081,
          (1 / 81806399106721) * (-1) * 198203611434238,
          (1 / 81806399106721) * (-1) * 206237591201281) ∧
      IsPrimitiveFourthPowerSol 17 87733253643360 108376421998081
        198203611434238 206237591201281) ∧
    ((5 : ℕ) • example17Point = Affine.Point.some
        (255356243863 / 28270050769) (74401012889957802 / 4753241526147353)
        example17Point5_nonsingular ∧
      example17QuarticSol
          (example17ToQuarticU (255356243863 / 28270050769)
            (74401012889957802 / 4753241526147353))
          (example17ToQuarticV (255356243863 / 28270050769)
            (74401012889957802 / 4753241526147353)) =
        ((1 / 31074484402687912492804 : ℚ) * (-1) * 12509563104278834954874,
          (1 / 31074484402687912492804) * (-1) * 6446124521923428875525,
          (1 / 31074484402687912492804) * (-1) * 3117838409641509334568,
          (1 / 31074484402687912492804) * (-1) * 25836199364300466735373) ∧
      IsPrimitiveFourthPowerSol 17 12509563104278834954874 6446124521923428875525
        3117838409641509334568 25836199364300466735373) := by
  refine ⟨
    example17_table3_row example17Point_two_nsmul (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp [example17QuarticSol, example17ToQuarticU,
        example17ToQuarticV, thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]; norm_num)
      (Or.inl (by norm_num)) (by norm_num),
    example17_table3_row example17Point_three_nsmul (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp [example17QuarticSol, example17ToQuarticU,
        example17ToQuarticV, thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]; norm_num)
      (Or.inl (by norm_num)) (by norm_num),
    example17_table3_row example17Point_four_nsmul (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp [example17QuarticSol, example17ToQuarticU,
        example17ToQuarticV, thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]; norm_num)
      (Or.inl (by norm_num)) (by norm_num),
    example17_table3_row example17Point_five_nsmul (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by simp [example17QuarticSol, example17ToQuarticU,
        example17ToQuarticV, thirdMethodParamX, thirdMethodParamY, thirdMethodParamW]; norm_num)
      (Or.inl (by norm_num)) (by norm_num)⟩

end Papers.arxiv_2208_10088
