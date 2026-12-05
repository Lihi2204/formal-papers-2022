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
# Section 4: Explicit Example for $41(x^4 + y^4) = z^4 + w^4$

This module formalizes Section 4 of Tomita and Couto (`arXiv:2208.10088v1`, lines 207–245): the
reduction of $41(x^4 + y^4) = z^4 + w^4$ at $(a, b, m) = (4, 5, 3)$ to the quartic
$V^2 = U^4 - 108 U^3 - 18 U^2 + 996 U + 409$, explicit birational equivalence with the elliptic
curve $E_{41} : Y^2 + X Y + Y = X^3 - X^2 - 27 X + 26$, the Nagell–Lutz non-torsion proof for
$P = (6, -11)$ via $2P = (109/9, 823/27)$, infinitude of primitive integer solutions, and
verification of all four rows of Table 2.

## Main declarations

- `Papers.arxiv_2208_10088.example41Quartic`,
  `Papers.arxiv_2208_10088.example41Curve`,
  `Papers.arxiv_2208_10088.example41ToQuartic`,
  `Papers.arxiv_2208_10088.quarticToExample41`:
  Section 4 quartic curve, elliptic curve $E_{41}$, and explicit birational coordinate maps.
- `Papers.arxiv_2208_10088.example41Point`,
  `Papers.arxiv_2208_10088.example41Point_two_nsmul`,
  `Papers.arxiv_2208_10088.example41Point_three_nsmul`,
  `Papers.arxiv_2208_10088.example41Point_four_nsmul`,
  `Papers.arxiv_2208_10088.example41Point_five_nsmul`,
  `Papers.arxiv_2208_10088.example41Point_not_isOfFinAddOrder`,
  `Papers.arxiv_2208_10088.example41QuarticSol`,
  `Papers.arxiv_2208_10088.example41_hasInfinitelyManySolutions`,
  `Papers.arxiv_2208_10088.example41_table2_solutions`:
  multiples $2P$–$5P$ and infinite order of $P = (6, -11)$ on $E_{41}$, infinitude of primitive
  solutions for $n = 41$, and derivation of Table 2.

## Source correspondence

* Section 4 (`main.tex`, lines 207–245):
  Example for $41(x^4 + y^4) = z^4 + w^4$ (`example41_hasInfinitelyManySolutions`) and Table 2
  (`example41_table2_solutions`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-- The affine quartic equation $V^2 = U^4 - 108 U^3 - 18 U^2 + 996 U + 409$. -/
@[expose] def example41Quartic {R : Type*} [CommRing R] (u v : R) : Prop :=
  QuarticEquation 1 (-108) (-18) 996 409 u v

/-- Unfolding definition of `example41Quartic`. -/
theorem example41Quartic_def {R : Type*} [CommRing R] (u v : R) :
    example41Quartic u v ↔ v ^ 2 = u ^ 4 - 108 * u ^ 3 - 18 * u ^ 2 + 996 * u + 409 := by
  simp only [example41Quartic, quarticEquation_iff]
  constructor <;> intro h <;> linear_combination h

/-- Simplification characterization of `example41Quartic`. -/
@[simp, grind =] theorem example41Quartic_iff {R : Type*} [CommRing R] (u v : R) :
    example41Quartic u v ↔ v ^ 2 = u ^ 4 - 108 * u ^ 3 - 18 * u ^ 2 + 996 * u + 409 :=
  example41Quartic_def u v

/-- The Weierstrass curve $E_{41} : Y^2 + X Y + Y = X^3 - X^2 - 27 X + 26$. -/
@[expose] def example41Curve {R : Type*} [CommRing R] : WeierstrassCurve R :=
  ⟨1, -1, 1, -27, 26⟩

/-- Unfolding definition of `example41Curve`. -/
theorem example41Curve_def {R : Type*} [CommRing R] :
    (example41Curve : WeierstrassCurve R) = ⟨1, -1, 1, -27, 26⟩ :=
  rfl

/-- Over $\mathbb{Q}$, `example41Curve` is an elliptic curve ($\Delta = 1050625 \neq 0$). -/
theorem example41_isElliptic : (example41Curve (R := ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  have hΔ : (example41Curve (R := ℚ)).Δ = 1050625 := by
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, example41Curve_def]
    norm_num
  rw [hΔ]
  norm_num

/-- The $U$-coordinate $(4Y + 29X - 10)/(X - 46)$ of the birational map from $E_{41}$ to
`example41Quartic`. -/
@[expose] def example41ToQuarticU {K : Type*} [Field K] (x y : K) : K :=
  (4 * y + 29 * x - 10) / (x - 46)

/-- The $V$-coordinate $(16 X^3 - 2208 X^2 - 3392 X + 13744 - 9840 Y)/(X - 46)^2$ of the
birational map from $E_{41}$ to `example41Quartic`. -/
@[expose] def example41ToQuarticV {K : Type*} [Field K] (x y : K) : K :=
  (16 * x ^ 3 - 2208 * x ^ 2 - 3392 * x + 13744 - 9840 * y) / (x - 46) ^ 2

/-- The birational map $(X, Y) \mapsto (U, V)$ from $E_{41}$ to `example41Quartic`. -/
@[expose] def example41ToQuartic {K : Type*} [Field K] (p : K × K) : K × K :=
  (example41ToQuarticU p.1 p.2, example41ToQuarticV p.1 p.2)

/-- First coordinate of `example41ToQuartic`. -/
@[simp, grind =] theorem example41ToQuartic_fst {K : Type*} [Field K] (p : K × K) :
    (example41ToQuartic p).1 = example41ToQuarticU p.1 p.2 :=
  rfl

/-- Second coordinate of `example41ToQuartic`. -/
@[simp, grind =] theorem example41ToQuartic_snd {K : Type*} [Field K] (p : K × K) :
    (example41ToQuartic p).2 = example41ToQuarticV p.1 p.2 :=
  rfl

/-- The $X$-coordinate $(V + U^2 - 54 U + 5)/32$ of the inverse birational map from
`example41Quartic` to $E_{41}$. -/
@[expose] def quarticToExample41X {K : Type*} [Field K] (u v : K) : K :=
  (v + u ^ 2 - 54 * u + 5) / 32

/-- The $Y$-coordinate $(U V + U^3 - 83 U^2 + 99 U - 29 V + 175)/128$ of the inverse birational
map from `example41Quartic` to $E_{41}$. -/
@[expose] def quarticToExample41Y {K : Type*} [Field K] (u v : K) : K :=
  (u * v + u ^ 3 - 83 * u ^ 2 + 99 * u - 29 * v + 175) / 128

/-- The inverse birational map $(U, V) \mapsto (X, Y)$ from `example41Quartic` to $E_{41}$. -/
@[expose] def quarticToExample41 {K : Type*} [Field K] (p : K × K) : K × K :=
  (quarticToExample41X p.1 p.2, quarticToExample41Y p.1 p.2)

/-- First coordinate of `quarticToExample41`. -/
@[simp, grind =] theorem quarticToExample41_fst {K : Type*} [Field K] (p : K × K) :
    (quarticToExample41 p).1 = quarticToExample41X p.1 p.2 :=
  rfl

/-- Second coordinate of `quarticToExample41`. -/
@[simp, grind =] theorem quarticToExample41_snd {K : Type*} [Field K] (p : K × K) :
    (quarticToExample41 p).2 = quarticToExample41Y p.1 p.2 :=
  rfl

/-- Soundness of `example41ToQuartic`: every affine solution $(X, Y)$ of $E_{41}$ with $X \neq 46$
maps to a solution of `example41Quartic`. -/
theorem example41ToQuartic_sound {K : Type*} [Field K] {x y : K} (hx : x ≠ 46)
    (heq : (example41Curve (R := K)).toAffine.Equation x y) :
    example41Quartic (example41ToQuarticU x y) (example41ToQuarticV x y) := by
  have hx46 : x - 46 ≠ 0 := sub_ne_zero.mpr hx
  rw [Affine.equation_iff] at heq
  simp only [example41Curve_def] at heq
  have hy2 : y ^ 2 = x ^ 3 - x ^ 2 - 27 * x + 26 - x * y - y := by linear_combination heq
  have hy3 : y ^ 3 = y * (x ^ 3 - x ^ 2 - 27 * x + 26 - x * y - y) := by
    calc
      y ^ 3 = y * y ^ 2 := by ring1
      _ = _ := by rw [hy2]
  have hy4 : y ^ 4 = (x ^ 3 - x ^ 2 - 27 * x + 26 - x * y - y) ^ 2 := by
    calc
      y ^ 4 = (y ^ 2) ^ 2 := by ring1
      _ = _ := by rw [hy2]
  rw [example41Quartic_iff]
  simp only [example41ToQuarticU, example41ToQuarticV]
  field_simp
  ring_nf
  simp only [hy4, hy3, hy2]
  ring_nf
  simp only [hy2]
  ring1

/-- Soundness of `quarticToExample41`: every solution $(U, V)$ of `example41Quartic` (over a
field with $2 \neq 0$) maps to an affine solution of $E_{41}$. -/
theorem quarticToExample41_sound {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {u v : K}
    (hq : example41Quartic u v) :
    (example41Curve (R := K)).toAffine.Equation
      (quarticToExample41X u v) (quarticToExample41Y u v) := by
  have h32 : (32 : K) ≠ 0 := by
    have h := pow_ne_zero 5 h2; norm_num at h; exact h
  have h128 : (128 : K) ≠ 0 := by
    have h := pow_ne_zero 7 h2; norm_num at h; exact h
  have h32768 : (32768 : K) ≠ 0 := by
    have h := pow_ne_zero 15 h2; norm_num at h; exact h
  rw [example41Quartic_iff] at hq
  have hv3 : v ^ 3 = v * (u ^ 4 - 108 * u ^ 3 - 18 * u ^ 2 + 996 * u + 409) := by
    calc
      v ^ 3 = v * v ^ 2 := by ring1
      _ = _ := by rw [hq]
  rw [Affine.equation_iff]
  simp only [example41Curve_def, quarticToExample41X, quarticToExample41Y]
  field_simp
  ring_nf
  simp only [hv3, hq]
  ring1

/-- Left-inverse round-trip identity on $E_{41}$: `quarticToExample41 (example41ToQuartic (x, y)) =
(x, y)` whenever $(x, y)$ lies on $E_{41}$ with $x \neq 46$ and $2 \neq 0$. -/
theorem quarticToExample41_example41ToQuartic {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {x y : K} (hx : x ≠ 46) (heq : (example41Curve (R := K)).toAffine.Equation x y) :
    quarticToExample41 (example41ToQuartic (x, y)) = (x, y) := by
  have hx46 : x - 46 ≠ 0 := sub_ne_zero.mpr hx
  have h32 : (32 : K) ≠ 0 := by
    have h := pow_ne_zero 5 h2; norm_num at h; exact h
  have h128 : (128 : K) ≠ 0 := by
    have h := pow_ne_zero 7 h2; norm_num at h; exact h
  rw [Affine.equation_iff] at heq
  simp only [example41Curve_def] at heq
  have hy2 : y ^ 2 = x ^ 3 - x ^ 2 - 27 * x + 26 - x * y - y := by linear_combination heq
  have hy3 : y ^ 3 = y * (x ^ 3 - x ^ 2 - 27 * x + 26 - x * y - y) := by
    calc
      y ^ 3 = y * y ^ 2 := by ring1
      _ = _ := by rw [hy2]
  ext
  · simp only [quarticToExample41_fst, example41ToQuartic_fst, example41ToQuartic_snd,
      quarticToExample41X, example41ToQuarticU, example41ToQuarticV]
    field_simp
    ring_nf
    simp only [hy2]
    ring1
  · simp only [quarticToExample41_snd, example41ToQuartic_fst, example41ToQuartic_snd,
      quarticToExample41Y, example41ToQuarticU, example41ToQuarticV]
    field_simp
    ring_nf
    simp only [hy3, hy2]
    ring_nf
    simp only [hy2]
    ring1

/-- Right-inverse round-trip identity on `example41Quartic`: `example41ToQuartic
(quarticToExample41 (u, v)) = (u, v)` whenever $(u, v)$ satisfies `example41Quartic`,
`quarticToExample41X u v ≠ 46`, and $2 \neq 0$. -/
theorem example41ToQuartic_quarticToExample41 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {u v : K} (hq : example41Quartic u v) (hx : quarticToExample41X u v ≠ 46) :
    example41ToQuartic (quarticToExample41 (u, v)) = (u, v) := by
  have h32 : (32 : K) ≠ 0 := by
    have h := pow_ne_zero 5 h2; norm_num at h; exact h
  have h128 : (128 : K) ≠ 0 := by
    have h := pow_ne_zero 7 h2; norm_num at h; exact h
  have h32768 : (32768 : K) ≠ 0 := by
    have h := pow_ne_zero 15 h2; norm_num at h; exact h
  have hden : v + u ^ 2 - 54 * u - 1467 ≠ 0 := by
    intro h0
    apply hx
    simp only [quarticToExample41X]
    rw [div_eq_iff h32]
    linear_combination h0
  have hden_sub : (v + u ^ 2 - 54 * u + 5) / 32 - 46 ≠ 0 := by
    have hsub : (v + u ^ 2 - 54 * u + 5) / 32 - 46 =
        (v + u ^ 2 - 54 * u - 1467) / 32 := by
      field_simp
      ring1
    rw [hsub]
    exact div_ne_zero hden h32
  rw [example41Quartic_iff] at hq
  have hv3 : v ^ 3 = v * (u ^ 4 - 108 * u ^ 3 - 18 * u ^ 2 + 996 * u + 409) := by
    calc
      v ^ 3 = v * v ^ 2 := by ring1
      _ = _ := by rw [hq]
  ext
  · simp only [example41ToQuartic_fst, quarticToExample41_fst, quarticToExample41_snd,
      example41ToQuarticU, quarticToExample41X, quarticToExample41Y]
    rw [div_eq_iff hden_sub]
    field_simp
    ring1
  · simp only [example41ToQuartic_snd, quarticToExample41_fst, quarticToExample41_snd,
      example41ToQuarticV, quarticToExample41X, quarticToExample41Y]
    rw [div_eq_iff (pow_ne_zero 2 hden_sub)]
    field_simp
    ring_nf
    simp only [hv3, hq]
    ring1

/-- Rational solution `(x, y, z, w)` associated to `(u, v)` via the parameterization
$(u^2 - 6u - 11,\; -u^2 - 6u + 7,\; 3u^2 + 2u + 27,\; v)$. -/
@[expose] def example41QuarticSol {R : Type*} [Ring R] (u v : R) : R × R × R × R :=
  (u ^ 2 - 6 * u - 11, -u ^ 2 - 6 * u + 7, 3 * u ^ 2 + 2 * u + 27, v)

/-- Unfolding definition of `example41QuarticSol`. -/
theorem example41QuarticSol_def {R : Type*} [Ring R] (u v : R) :
    example41QuarticSol u v =
      (u ^ 2 - 6 * u - 11, -u ^ 2 - 6 * u + 7, 3 * u ^ 2 + 2 * u + 27, v) :=
  rfl

/-- Every solution $(U, V)$ of `example41Quartic` yields a rational solution
$(U^2 - 6U - 11,\; -U^2 - 6U + 7,\; 3U^2 + 2U + 27,\; V)$ of $41(x^4 + y^4) = z^4 + w^4$. -/
theorem example41_ratQuad_of_quartic {R : Type*} [CommRing R] {u v : R}
    (hq : example41Quartic u v) :
    41 * ((u ^ 2 - 6 * u - 11) ^ 4 + (-u ^ 2 - 6 * u + 7) ^ 4) =
      (3 * u ^ 2 + 2 * u + 27) ^ 4 + v ^ 4 := by
  rw [example41Quartic_iff] at hq
  have hv4 : v ^ 4 = (u ^ 4 - 108 * u ^ 3 - 18 * u ^ 2 + 996 * u + 409) ^ 2 := by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring1
      _ = _ := by rw [hq]
  rw [hv4]
  ring1

/-- Nonsingularity of $P = (6, -11)$ on $E_{41}$. -/
lemma example41Point_nonsingular :
    (example41Curve (R := ℚ)).toAffine.Nonsingular 6 (-11) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example41Curve_def]
  norm_num

/-- The distinguished rational point $P = (6, -11)$ on $E_{41}$. -/
def example41Point : (example41Curve (R := ℚ)).toAffine.Point :=
  Affine.Point.some 6 (-11) example41Point_nonsingular

/-- Nonsingularity of $2P = (109/9, 823/27)$ on $E_{41}$. -/
lemma example41Point2_nonsingular :
    (example41Curve (R := ℚ)).toAffine.Nonsingular (109 / 9) (823 / 27) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example41Curve_def]
  norm_num

/-- Explicit doubling $2P = (109/9, 823/27)$ on $E_{41}$. -/
theorem example41Point_two_nsmul :
    (2 : ℕ) • example41Point =
      Affine.Point.some (109 / 9) (823 / 27) example41Point2_nonsingular := by
  have hy_ne : (-11 : ℚ) ≠ (example41Curve (R := ℚ)).toAffine.negY 6 (-11) := by
    simp [Affine.negY, example41Curve_def]
    norm_num
  rw [example41Point, two_nsmul, Affine.Point.add_self_of_Y_ne hy_ne]
  simp only [Affine.Point.some.injEq]
  have hsl : (example41Curve (R := ℚ)).toAffine.slope 6 6 (-11) (-11) = -16 / 3 := by
    rw [Affine.slope_of_Y_ne rfl hy_ne]
    simp [Affine.negY, example41Curve_def]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [hsl]
    simp [Affine.addX, example41Curve_def]
    norm_num
  · rw [hsl]
    simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example41Curve_def]
    norm_num

private lemma example41_add_P {x₁ y₁ x₃ y₃ : ℚ}
    (hns₁ : (example41Curve (R := ℚ)).toAffine.Nonsingular x₁ y₁)
    (hns₃ : (example41Curve (R := ℚ)).toAffine.Nonsingular x₃ y₃)
    (hx : x₁ ≠ 6)
    (hx₃ : (example41Curve (R := ℚ)).toAffine.addX x₁ 6
      ((y₁ - (-11)) / (x₁ - 6)) = x₃)
    (hy₃ : (example41Curve (R := ℚ)).toAffine.addY x₁ 6 y₁
      ((y₁ - (-11)) / (x₁ - 6)) = y₃) :
    Affine.Point.some x₁ y₁ hns₁ + example41Point = Affine.Point.some x₃ y₃ hns₃ := by
  rw [example41Point, Affine.Point.add_of_X_ne hx, Affine.Point.some.injEq,
    Affine.slope_of_X_ne hx]
  exact ⟨hx₃, hy₃⟩

/-- Nonsingularity of $3P = (4326/121, -303076/1331)$ on $E_{41}$. -/
lemma example41Point3_nonsingular :
    (example41Curve (R := ℚ)).toAffine.Nonsingular (4326 / 121) (-303076 / 1331) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example41Curve_def]
  norm_num

/-- Explicit multiple $3P = (4326/121, -303076/1331)$ on $E_{41}$. -/
theorem example41Point_three_nsmul :
    (3 : ℕ) • example41Point =
      Affine.Point.some (4326 / 121) (-303076 / 1331) example41Point3_nonsingular := by
  rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, one_nsmul, example41Point_two_nsmul]
  exact example41_add_P example41Point2_nonsingular example41Point3_nonsingular (by norm_num)
    (by simp [Affine.addX, example41Curve_def]; norm_num)
    (by simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example41Curve_def]; norm_num)

/-- Nonsingularity of $4P = (288961/57600, -30120761/13824000)$ on $E_{41}$. -/
lemma example41Point4_nonsingular :
    (example41Curve (R := ℚ)).toAffine.Nonsingular
      (288961 / 57600) (-30120761 / 13824000) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example41Curve_def]
  norm_num

/-- Explicit multiple $4P = (288961/57600, -30120761/13824000)$ on $E_{41}$. -/
theorem example41Point_four_nsmul :
    (4 : ℕ) • example41Point = Affine.Point.some
      (288961 / 57600) (-30120761 / 13824000) example41Point4_nonsingular := by
  rw [show (4 : ℕ) = 3 + 1 by decide, add_nsmul, one_nsmul, example41Point_three_nsmul]
  exact example41_add_P example41Point3_nonsingular example41Point4_nonsingular (by norm_num)
    (by simp [Affine.addX, example41Curve_def]; norm_num)
    (by simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example41Curve_def]; norm_num)

/-- Nonsingularity of $5P = (1630173606/26512201, 60922390116361/136511322949)$ on $E_{41}$. -/
lemma example41Point5_nonsingular :
    (example41Curve (R := ℚ)).toAffine.Nonsingular
      (1630173606 / 26512201) (60922390116361 / 136511322949) := by
  simp [Affine.nonsingular_iff, Affine.equation_iff, example41Curve_def]
  norm_num

/-- Explicit multiple $5P = (1630173606/26512201, 60922390116361/136511322949)$ on $E_{41}$. -/
theorem example41Point_five_nsmul :
    (5 : ℕ) • example41Point = Affine.Point.some
      (1630173606 / 26512201) (60922390116361 / 136511322949) example41Point5_nonsingular := by
  rw [show (5 : ℕ) = 4 + 1 by decide, add_nsmul, one_nsmul, example41Point_four_nsmul]
  exact example41_add_P example41Point4_nonsingular example41Point5_nonsingular (by norm_num)
    (by simp [Affine.addX, example41Curve_def]; norm_num)
    (by simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, example41Curve_def]; norm_num)

/-- By Nagell–Lutz applied to $2P = (109/9, 823/27)$ ($4 \cdot \frac{109}{9} \notin \mathbb{Z}$),
$P = (6, -11)$ has infinite order and $E_{41}(\mathbb{Q})$ is infinite. -/
theorem example41Point_not_isOfFinAddOrder :
    ¬ IsOfFinAddOrder example41Point ∧ Infinite (example41Curve (R := ℚ)).toAffine.Point := by
  have hcurve : (example41Curve (R := ℤ)).baseChange ℚ = example41Curve (R := ℚ) := by
    ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.map, example41Curve_def]
  have hx4 : ¬ IsLocalization.IsInteger ℤ (4 * (109 / 9 : ℚ)) := by
    rintro ⟨z, hz⟩
    rw [eq_intCast] at hz
    norm_num at hz
    have hz_int : 9 * z = 436 := Int.cast_injective (α := ℚ) (by push_cast; linarith)
    omega
  have hnot_tor_2 : ¬ IsOfFinAddOrder ((2 : ℕ) • example41Point) := by
    rw [example41Point_two_nsmul]
    have hns' :
        ((example41Curve (R := ℤ)).baseChange ℚ).toAffine.Nonsingular (109 / 9) (823 / 27) :=
      hcurve.symm ▸ example41Point2_nonsingular
    exact not_isOfFinAddOrder_int_of_four_mul_x_not_isInteger
      (example41Curve (R := ℤ)) hns' hx4
  have hnot_tor : ¬ IsOfFinAddOrder example41Point := by
    intro htor
    rw [isOfFinAddOrder_iff_nsmul_eq_zero] at htor
    obtain ⟨m, hm, hmP⟩ := htor
    apply hnot_tor_2
    rw [isOfFinAddOrder_iff_nsmul_eq_zero]
    exact ⟨m, hm, by rw [← mul_nsmul, mul_comm, mul_nsmul, hmP, nsmul_zero]⟩
  have hinj : Function.Injective (fun n : ℕ ↦ n • example41Point) :=
    injective_nsmul_iff_not_isOfFinAddOrder.mpr hnot_tor
  exact ⟨hnot_tor, Infinite.of_injective _ hinj⟩

private lemma rat_sq_ne_five (q : ℚ) : q ^ 2 ≠ 5 := by
  intro hq
  have hnum : (q.num : ℚ) ^ 2 = 5 * (q.den : ℚ) ^ 2 := by
    have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have h1 : ((q.num : ℚ) / (q.den : ℚ)) ^ 2 = 5 := by rwa [hq_eq]
    field_simp at h1
    linear_combination h1
  have hnat : q.num.natAbs ^ 2 = 5 * q.den ^ 2 := by
    have hint : q.num ^ 2 = 5 * (q.den : ℤ) ^ 2 := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      exact hnum
    have habs := congrArg Int.natAbs hint
    simpa [Int.natAbs_mul, Int.natAbs_pow] using habs
  have hp : Nat.Prime 5 := by decide
  have h5_num : 5 ∣ q.num.natAbs := hp.dvd_of_dvd_pow ⟨q.den ^ 2, hnat⟩
  obtain ⟨k, hk⟩ := h5_num
  have h5_den2 : 5 ∣ q.den ^ 2 := by
    refine ⟨k ^ 2, ?_⟩
    have h1 : 25 * k ^ 2 = 5 * q.den ^ 2 := by
      calc
        25 * k ^ 2 = (5 * k) ^ 2 := by ring
        _ = q.num.natAbs ^ 2 := by rw [← hk]
        _ = 5 * q.den ^ 2 := hnat
    omega
  have h5_den : 5 ∣ q.den := hp.dvd_of_dvd_pow h5_den2
  exact hp.not_dvd_one (q.reduced ▸ Nat.dvd_gcd ⟨k, hk⟩ h5_den)

/-- $41(x^4 + y^4) = z^4 + w^4$ has infinitely many primitive nonzero integer solutions. -/
theorem example41_hasInfinitelyManySolutions : HasInfinitelyManySolutions 41 := by
  have : (example41Curve (R := ℚ)).IsElliptic := example41_isElliptic
  have hE_inf : Infinite (example41Curve (R := ℚ)).toAffine.Point :=
    example41Point_not_isOfFinAddOrder.2
  have hE_eq_inf : {p : ℚ × ℚ | (example41Curve (R := ℚ)).toAffine.Equation p.1 p.2}.Infinite := by
    have hpt := (example41Curve (R := ℚ)).toAffine.pointEquiv.infinite_iff.mp hE_inf
    have hopt := (Option.infinite_iff
      (α := {xy : ℚ × ℚ // (example41Curve (R := ℚ)).toAffine.Equation xy.1 xy.2})).mp hpt
    exact Set.infinite_coe_iff.mp hopt
  have hE_reg_inf :
      {p : ℚ × ℚ | (example41Curve (R := ℚ)).toAffine.Equation p.1 p.2 ∧ p.1 ≠ 46}.Infinite := by
    have h46_fin :
        {p : ℚ × ℚ | (example41Curve (R := ℚ)).toAffine.Equation p.1 p.2 ∧ p.1 = 46}.Finite := by
      refine Set.Finite.of_finite_fibers Prod.fst
        (({(46 : ℚ)} : Set ℚ).toFinite.subset ?_) ?_
      · rintro x ⟨⟨x', y'⟩, ⟨-, hx'⟩, rfl⟩
        exact hx'
      · rintro x ⟨⟨x₀, y₀⟩, ⟨heq₀, -⟩, hfst0⟩
        have hx₀ : x₀ = x := hfst0
        refine (({(x₀, y₀), (x₀, -y₀ - x₀ - 1)} : Set (ℚ × ℚ)).toFinite).subset ?_
        rintro ⟨x', y'⟩ ⟨⟨heq', -⟩, hfst⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfst
        rw [hfst, ← hx₀] at heq' ⊢
        rw [Affine.equation_iff] at heq₀ heq'
        simp only [example41Curve_def] at heq₀ heq'
        have hfac : (y' - y₀) * (y' + y₀ + x₀ + 1) = 0 := by linear_combination heq' - heq₀
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, true_and]
        rcases mul_eq_zero.mp hfac with h1 | h2
        · left; exact sub_eq_zero.mp h1
        · right; linear_combination h2
    refine (Set.infinite_union.mp (hE_eq_inf.mono fun ⟨x, y⟩ heq ↦ ?_)).resolve_right
      h46_fin.not_infinite
    by_cases hx : x = 46
    · exact Or.inr ⟨heq, hx⟩
    · exact Or.inl ⟨heq, hx⟩
  have hQ_inf : {p : ℚ × ℚ | example41Quartic p.1 p.2}.Infinite := by
    have himg_inf : (example41ToQuartic ''
        {p : ℚ × ℚ | (example41Curve (R := ℚ)).toAffine.Equation p.1 p.2 ∧ p.1 ≠ 46}).Infinite := by
      intro hfin
      refine hE_reg_inf (Set.Finite.of_finite_fibers example41ToQuartic hfin ?_)
      rintro uv ⟨⟨x₀, y₀⟩, ⟨heq₀, hx₀⟩, rfl⟩
      refine (({(x₀, y₀)} : Set (ℚ × ℚ)).toFinite).subset ?_
      rintro ⟨x', y'⟩ ⟨⟨heq', hx'⟩, hmap⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hmap ⊢
      have h1 := quarticToExample41_example41ToQuartic two_ne_zero hx₀ heq₀
      have h2 := quarticToExample41_example41ToQuartic two_ne_zero hx' heq'
      rw [hmap] at h2
      exact h2.symm.trans h1
    refine himg_inf.mono ?_
    rintro _ ⟨⟨x, y⟩, ⟨heq, hx⟩, rfl⟩
    exact example41ToQuartic_sound hx heq
  let ψ : ℚ × ℚ → ℚ × ℚ × ℚ × ℚ := fun p ↦
    (p.1 ^ 2 - 6 * p.1 - 11, -p.1 ^ 2 - 6 * p.1 + 7, 3 * p.1 ^ 2 + 2 * p.1 + 27, p.2)
  have hψ_fibers : ∀ q : ℚ × ℚ × ℚ × ℚ, {p : ℚ × ℚ | ψ p = q}.Finite := by
    intro q
    let Q : Polynomial ℚ :=
      Polynomial.X ^ 2 - Polynomial.C 6 * Polynomial.X - Polynomial.C (11 + q.1)
    have hQ_ne : Q ≠ 0 := by
      intro hQ0
      have hc2 : Q.coeff 2 = 0 := by rw [hQ0]; simp
      simp only [Q, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc2
      norm_num at hc2
    have hQ_fin : {u : ℚ | Q.IsRoot u}.Finite := by
      refine Q.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
      exact hu
    refine (hQ_fin.prod (Set.finite_singleton q.2.2.2)).subset ?_
    rintro ⟨u, v⟩ hψu
    have hx : u ^ 2 - 6 * u - 11 = q.1 := congrArg Prod.fst hψu
    have hv : v = q.2.2.2 := congrArg (fun p ↦ p.2.2.2) hψu
    refine ⟨?_, hv⟩
    change Q.IsRoot u
    rw [Polynomial.IsRoot.def]
    simp only [Q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hx
  have hS_inf : (ψ '' {p : ℚ × ℚ | example41Quartic p.1 p.2}).Infinite := by
    intro hfin
    exact hQ_inf (Set.Finite.of_finite_fibers ψ hfin fun q _ ↦ (hψ_fibers q).subset fun _ h ↦ h.2)
  refine hasInfinitelyManySolutions_of_infinite_rat_x_div_y
    (S := ψ '' {p : ℚ × ℚ | example41Quartic p.1 p.2}) hS_inf ?_ ?_
  · rintro _ ⟨⟨u, v⟩, hq, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [isRationalFourthPowerSumEq_iff]
      exact_mod_cast example41_ratQuad_of_quartic hq
    · intro hy0
      simp only [ψ] at hy0
      have hy_lin : (u + 3) ^ 2 = 16 := by linear_combination -hy0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hy_lin : (u + 3) ^ 2 = 4 ^ 2) with
        hu | hu
      · have hu1 : u = 1 := by linear_combination hu
        change example41Quartic u v at hq
        rw [example41Quartic_iff, hu1] at hq
        norm_num at hq
        exact rat_sq_ne_five (v / 16) (by linear_combination hq / 256)
      · have hum7 : u = -7 := by linear_combination hu
        change example41Quartic u v at hq
        rw [example41Quartic_iff, hum7] at hq
        norm_num at hq
        exact rat_sq_ne_five (v / 80) (by linear_combination hq / 6400)
  · intro r
    let P : Polynomial ℚ :=
      Polynomial.C (1 + r) * Polynomial.X ^ 2 +
        Polynomial.C (-6 + 6 * r) * Polynomial.X + Polynomial.C (-11 - 7 * r)
    have hP_ne : P ≠ 0 := by
      intro hP0
      have hc0 : P.coeff 0 = 0 := by rw [hP0]; simp
      have hc2 : P.coeff 2 = 0 := by rw [hP0]; simp
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte] at hc0 hc2
      norm_num at hc0 hc2
      linarith
    have hroots_fin : {u : ℚ | P.IsRoot u}.Finite := by
      refine P.roots.toFinset.finite_toSet.subset fun u hu ↦ ?_
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      exact hu
    have hUV_fin : {p : ℚ × ℚ | example41Quartic p.1 p.2 ∧ P.IsRoot p.1}.Finite := by
      refine Set.Finite.of_finite_fibers Prod.fst (hroots_fin.subset ?_) ?_
      · rintro u ⟨⟨u', v'⟩, ⟨-, hroot⟩, rfl⟩
        exact hroot
      · rintro u ⟨⟨u₀, v₀⟩, ⟨hq₀, -⟩, rfl⟩
        refine (({(u₀, v₀), (u₀, -v₀)} : Set (ℚ × ℚ)).toFinite).subset ?_
        rintro ⟨u', v'⟩ ⟨⟨hq', -⟩, hfst⟩
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hfst
        subst hfst
        rw [example41Quartic_iff] at hq₀ hq'
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hq'.trans hq₀.symm) with rfl | rfl <;> simp
    refine (hUV_fin.image ψ).subset ?_
    rintro q ⟨⟨⟨u, v⟩, hq, rfl⟩, hr⟩
    refine ⟨⟨u, v⟩, ⟨hq, ?_⟩, rfl⟩
    simp only [ψ] at hr
    have hy_ne : -u ^ 2 - 6 * u + 7 ≠ 0 := by
      intro hy0
      have hy_lin : (u + 3) ^ 2 = 16 := by linear_combination -hy0
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination hy_lin : (u + 3) ^ 2 = 4 ^ 2) with
        hu | hu
      · have hu1 : u = 1 := by linear_combination hu
        change example41Quartic u v at hq
        rw [example41Quartic_iff, hu1] at hq
        norm_num at hq
        exact rat_sq_ne_five (v / 16) (by linear_combination hq / 256)
      · have hum7 : u = -7 := by linear_combination hu
        change example41Quartic u v at hq
        rw [example41Quartic_iff, hum7] at hq
        norm_num at hq
        exact rat_sq_ne_five (v / 80) (by linear_combination hq / 6400)
    rw [div_eq_iff hy_ne] at hr
    rw [Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hr

private lemma example41_table2_row {k : ℕ} {X Y : ℚ}
    {hns : (example41Curve (R := ℚ)).toAffine.Nonsingular X Y}
    (hkP : k • example41Point = Affine.Point.some X Y hns) (hX : X ≠ 46)
    {c sx sy sz sw : ℚ} (hc : c ≠ 0)
    (hsx : sx ^ 4 = 1) (hsy : sy ^ 4 = 1) (hsz : sz ^ 4 = 1) (hsw : sw ^ 4 = 1)
    {tx ty tz tw : ℤ}
    (hsol : example41QuarticSol (example41ToQuarticU X Y) (example41ToQuarticV X Y) =
      (c * sx * (tx : ℚ), c * sy * (ty : ℚ), c * sz * (tz : ℚ), c * sw * (tw : ℚ)))
    (hnz : tx ≠ 0 ∨ ty ≠ 0 ∨ tz ≠ 0 ∨ tw ≠ 0)
    (hgcd : Nat.gcd (Nat.gcd tx.natAbs ty.natAbs) (Nat.gcd tz.natAbs tw.natAbs) = 1) :
    k • example41Point = Affine.Point.some X Y hns ∧
      example41QuarticSol (example41ToQuarticU X Y) (example41ToQuarticV X Y) =
        (c * sx * (tx : ℚ), c * sy * (ty : ℚ), c * sz * (tz : ℚ), c * sw * (tw : ℚ)) ∧
      IsPrimitiveFourthPowerSol 41 tx ty tz tw := by
  refine ⟨hkP, hsol, ?_⟩
  rw [isPrimitiveFourthPowerSol_iff, isFourthPowerSumEq_iff]
  refine ⟨?_, hnz, hgcd⟩
  let u := example41ToQuarticU X Y
  let v := example41ToQuarticV X Y
  have hrat := example41_ratQuad_of_quartic (example41ToQuartic_sound hX hns.left)
  change 41 * ((example41QuarticSol u v).1 ^ 4 + (example41QuarticSol u v).2.1 ^ 4) =
      (example41QuarticSol u v).2.2.1 ^ 4 + (example41QuarticSol u v).2.2.2 ^ 4 at hrat
  change example41QuarticSol u v =
      (c * sx * (tx : ℚ), c * sy * (ty : ℚ), c * sz * (tz : ℚ), c * sw * (tw : ℚ)) at hsol
  rw [hsol] at hrat
  have hscaled : c ^ 4 * (41 * ((tx : ℚ) ^ 4 + (ty : ℚ) ^ 4)) =
      c ^ 4 * ((tz : ℚ) ^ 4 + (tw : ℚ) ^ 4) := by
    calc
      c ^ 4 * (41 * ((tx : ℚ) ^ 4 + (ty : ℚ) ^ 4))
        = 41 * (c ^ 4 * sx ^ 4 * (tx : ℚ) ^ 4 + c ^ 4 * sy ^ 4 * (ty : ℚ) ^ 4) := by
          rw [hsx, hsy]; ring1
      _ = 41 * ((c * sx * (tx : ℚ)) ^ 4 + (c * sy * (ty : ℚ)) ^ 4) := by ring1
      _ = (c * sz * (tz : ℚ)) ^ 4 + (c * sw * (tw : ℚ)) ^ 4 := hrat
      _ = c ^ 4 * sz ^ 4 * (tz : ℚ) ^ 4 + c ^ 4 * sw ^ 4 * (tw : ℚ) ^ 4 := by ring1
      _ = c ^ 4 * ((tz : ℚ) ^ 4 + (tw : ℚ) ^ 4) := by rw [hsz, hsw]; ring1
  exact Int.cast_injective (α := ℚ)
    (by push_cast; exact mul_left_cancel₀ (pow_ne_zero 4 hc) hscaled)

/-- Derivation and verification of the four primitive nonzero integer solutions of
$41(x^4 + y^4) = z^4 + w^4$ obtained from the multiples $2P, 3P, 4P, 5P$ of `example41Point`
via `example41ToQuartic` and `example41QuarticSol`. -/
theorem example41_table2_solutions :
    ((2 : ℕ) • example41Point =
        Affine.Point.some (109 / 9) (823 / 27) example41Point2_nonsingular ∧
      example41QuarticSol (example41ToQuarticU (109 / 9) (823 / 27))
          (example41ToQuarticV (109 / 9) (823 / 27)) =
        ((80 / 9 : ℚ) * 1 * 29, (80 / 9) * (-1) * 11,
          (80 / 9) * 1 * 63, (80 / 9) * (-1) * 61) ∧
      IsPrimitiveFourthPowerSol 41 29 11 63 61) ∧
    ((3 : ℕ) • example41Point =
        Affine.Point.some (4326 / 121) (-303076 / 1331) example41Point3_nonsingular ∧
      example41QuarticSol (example41ToQuarticU (4326 / 121) (-303076 / 1331))
          (example41ToQuarticV (4326 / 121) (-303076 / 1331)) =
        ((5 / 484 : ℚ) * 1 * 17909, (5 / 484) * (-1) * 5149,
          (5 / 484) * 1 * 37623, (5 / 484) * 1 * 38699) ∧
      IsPrimitiveFourthPowerSol 41 17909 5149 37623 38699) ∧
    ((4 : ℕ) • example41Point = Affine.Point.some
        (288961 / 57600) (-30120761 / 13824000) example41Point4_nonsingular ∧
      example41QuarticSol
          (example41ToQuarticU (288961 / 57600) (-30120761 / 13824000))
          (example41ToQuarticV (288961 / 57600) (-30120761 / 13824000)) =
        ((1 / 13395600 : ℚ) * 1 * 229422601, (1 / 13395600) * 1 * 214213319,
          (1 / 13395600) * 1 * 663306603, (1 / 13395600) * (-1) * 282177719) ∧
      IsPrimitiveFourthPowerSol 41 229422601 214213319 663306603 282177719) ∧
    ((5 : ℕ) • example41Point = Affine.Point.some
        (1630173606 / 26512201) (60922390116361 / 136511322949)
        example41Point5_nonsingular ∧
      example41QuarticSol
          (example41ToQuarticU (1630173606 / 26512201) (60922390116361 / 136511322949))
          (example41ToQuarticV (1630173606 / 26512201) (60922390116361 / 136511322949)) =
        ((16 / 25478225161 : ℚ) * 1 * 81840455152441,
          (16 / 25478225161) * 1 * (-86237007592439),
          (16 / 25478225161) * 1 * 252933880274523,
          (16 / 25478225161) * (-1) * 61172008172039) ∧
      IsPrimitiveFourthPowerSol 41 81840455152441 (-86237007592439)
        252933880274523 61172008172039) := by
  refine ⟨example41_table2_row example41Point_two_nsmul (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [example41QuarticSol, example41ToQuarticU, example41ToQuarticV]; norm_num)
      (Or.inl (by norm_num)) (by norm_num),
    example41_table2_row example41Point_three_nsmul (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [example41QuarticSol, example41ToQuarticU, example41ToQuarticV]; norm_num)
      (Or.inl (by norm_num)) (by norm_num),
    example41_table2_row example41Point_four_nsmul (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [example41QuarticSol, example41ToQuarticU, example41ToQuarticV]; norm_num)
      (Or.inl (by norm_num)) (by norm_num),
    example41_table2_row example41Point_five_nsmul (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by simp [example41QuarticSol, example41ToQuarticU, example41ToQuarticV]; norm_num)
      (Or.inl (by norm_num)) (by norm_num)⟩

end Papers.arxiv_2208_10088
