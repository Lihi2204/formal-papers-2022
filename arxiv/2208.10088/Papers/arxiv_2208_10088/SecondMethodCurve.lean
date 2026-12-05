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

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Section 3: Second-Method Identity, Quartic (2), and Elliptic Curve $E$

This module formalizes the geometric and algebraic setup of Section 3 of Tomita and Couto
(`arXiv:2208.10088v1`, lines 151–172): the counterexample and sharp repair for the polynomial
two-square identity on lines 151–152, rational parameterization of quartic equation (2),
Washington's Weierstrass curve $E$, its discriminant, ellipticity for $m \neq 0, |m| \neq 1$,
and the counterexample and repaired birational equivalence with basepoint $(0, -m)$.

## Main declarations

- `Papers.arxiv_2208_10088.secondMethod_errata_line151_identity`,
  `Papers.arxiv_2208_10088.secondMethod_repaired_identity_int`,
  `Papers.arxiv_2208_10088.secondMethod_repaired_identity`,
  `Papers.arxiv_2208_10088.secondMethod_coeff_eq`:
  counterexample to lines 151–152 and repaired polynomial two-square identity.
- `Papers.arxiv_2208_10088.secondMethodQuartic`,
  `Papers.arxiv_2208_10088.secondMethod_parameterization_z`,
  `Papers.arxiv_2208_10088.secondMethod_parameterization_w`,
  `Papers.arxiv_2208_10088.secondMethod_ratQuad_of_quartic`:
  rational parameterization and fourth-power reduction of quartic equation (2).
- `Papers.arxiv_2208_10088.secondMethodCurve`,
  `Papers.arxiv_2208_10088.secondMethod_Δ`,
  `Papers.arxiv_2208_10088.secondMethod_isElliptic`,
  `Papers.arxiv_2208_10088.secondMethod_errata_birational_map`,
  `Papers.arxiv_2208_10088.secondMethod_birational_sound_forward`,
  `Papers.arxiv_2208_10088.secondMethod_birational_sound_inverse`,
  `Papers.arxiv_2208_10088.secondMethod_birational_left_inv`,
  `Papers.arxiv_2208_10088.secondMethod_birational_right_inv`:
  elliptic curve $E$, discriminant, birational counterexample, and repaired birational maps.

## Source correspondence

* Section 3 (`main.tex`, lines 151–172):
  polynomial identity, quartic (2), elliptic curve $E$, and birational coordinate maps.

## Formalization Notes

1. Lines 151–152 print $(b, e, p) = (\frac{1}{2d} + 1, \frac{1}{2d}, 1 + d + \frac{1}{2d^2})$,
   failing at $m = 3, t = 0$ (`secondMethod_errata_line151_identity`); the repaired values are
   $(\frac{d}{2} + 1, \frac{d}{2}, 1 + d + \frac{d^2}{2})$ (`secondMethod_repaired_identity`).
2. Lines 168–171 copy transformation signs for basepoint $(0, m)$ instead of $(0, -m)$, failing
   on $2P$ at $m = 3$ (`secondMethod_errata_birational_map`).
   See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2208_10088

open WeierstrassCurve

/-! ### Polynomial identity and Section 3 Erratum 1 -/

/-- Counterexample showing that at $m = 3$ ($d = m^2 - 1 = 8$) and $t = 0$, the printed parameters
$(a, b, c, e, p) = (d + 2, \frac{1}{2d} + 1, 1 + d, \frac{1}{2d}, 1 + d + \frac{1}{2d^2})$ fail
$p((t + 1)^4 + t^4) = (t^2 + a t + b)^2 + (c t^2 + d t + e)^2$. -/
theorem secondMethod_errata_line151_identity :
    let d : ℚ := 3 ^ 2 - 1
    let t : ℚ := 0
    let a : ℚ := d + 2
    let b : ℚ := 1 / (2 * d) + 1
    let c : ℚ := 1 + d
    let e : ℚ := 1 / (2 * d)
    let p : ℚ := 1 + d + 1 / (2 * d ^ 2)
    p * ((t + 1) ^ 4 + t ^ 4) ≠ (t ^ 2 + a * t + b) ^ 2 + (c * t ^ 2 + d * t + e) ^ 2 := by
  norm_num

/-- Cleared-denominator polynomial identity over any commutative ring $R$:
$(4 + 4d + 2d^2)((t + 1)^4 + t^4) = (2t^2 + 2(d + 2)t + (d + 2))^2 + (2(1 + d)t^2 + 2dt + d)^2$. -/
theorem secondMethod_repaired_identity_int {R : Type*} [CommRing R] (d t : R) :
    (4 + 4 * d + 2 * d ^ 2) * ((t + 1) ^ 4 + t ^ 4) =
      (2 * t ^ 2 + 2 * (d + 2) * t + (d + 2)) ^ 2 +
        (2 * (1 + d) * t ^ 2 + 2 * d * t + d) ^ 2 := by
  ring1

/-- Repaired polynomial identity over any field $K$ with $2 \neq 0$:
with $(a, b, c, e, p) = (d + 2, \frac{d}{2} + 1, 1 + d, \frac{d}{2}, 1 + d + \frac{d^2}{2})$,
$p((t + 1)^4 + t^4) = (t^2 + a t + b)^2 + (c t^2 + d t + e)^2$. -/
theorem secondMethod_repaired_identity {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (d t : K) :
    let a : K := d + 2
    let b : K := d / 2 + 1
    let c : K := 1 + d
    let e : K := d / 2
    let p : K := 1 + d + d ^ 2 / 2
    p * ((t + 1) ^ 4 + t ^ 4) = (t ^ 2 + a * t + b) ^ 2 + (c * t ^ 2 + d * t + e) ^ 2 := by
  dsimp only
  field_simp
  ring1

/-- Substituting $d = m^2 - 1$ into $1 + d + d^2 / 2$ yields $(m^4 + 1) / 2$ whenever $2 \neq 0$. -/
theorem secondMethod_coeff_eq {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : K) :
    let d : K := m ^ 2 - 1
    1 + d + d ^ 2 / 2 = (m ^ 4 + 1) / 2 := by
  dsimp only
  field_simp
  ring1

/-! ### Quartic curve (2) and rational parameterization -/

/-- The affine quartic equation
$V^2 = (4m^6 + 5m^2) U^4 + (-8m^4 - 4) U^3 - 2m^2 U^2 + 4U + m^2$. -/
@[expose] def secondMethodQuartic {R : Type*} [CommRing R] (m u v : R) : Prop :=
  QuarticEquation (4 * m ^ 6 + 5 * m ^ 2) (-8 * m ^ 4 - 4) (-2 * m ^ 2) 4 (m ^ 2) u v

/-- Unfolding definition of `secondMethodQuartic`. -/
theorem secondMethodQuartic_def {R : Type*} [CommRing R] (m u v : R) :
    secondMethodQuartic m u v ↔
      v ^ 2 = (4 * m ^ 6 + 5 * m ^ 2) * u ^ 4 + (-8 * m ^ 4 - 4) * u ^ 3 -
        2 * m ^ 2 * u ^ 2 + 4 * u + m ^ 2 := by
  simp only [secondMethodQuartic, quarticEquation_iff]
  constructor <;> intro h <;> linear_combination h

/-- Simplification characterization of `secondMethodQuartic`. -/
@[simp, grind =] theorem secondMethodQuartic_iff {R : Type*} [CommRing R] (m u v : R) :
    secondMethodQuartic m u v ↔
      v ^ 2 = (4 * m ^ 6 + 5 * m ^ 2) * u ^ 4 + (-8 * m ^ 4 - 4) * u ^ 3 -
        2 * m ^ 2 * u ^ 2 + 4 * u + m ^ 2 :=
  secondMethodQuartic_def m u v

/-- Rational parameterization of the first quadratic condition
$z^2 = t^2 + (m^2 + 1)t + (m^2 + 1)/2$ via the secant of slope $k = 1/u$ through $(-1/2, 1/2)$. -/
theorem secondMethod_parameterization_z {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (m : K) {u : K} (hu1 : 1 - u ^ 2 ≠ 0) :
    let t : K := ((2 * m ^ 2 + 1) * u ^ 2 - 2 * u - 1) / (2 * (1 - u ^ 2))
    let z : K := (2 * m ^ 2 * u - u ^ 2 - 1) / (2 * (1 - u ^ 2))
    z ^ 2 = t ^ 2 + (m ^ 2 + 1) * t + (m ^ 2 + 1) / 2 := by
  dsimp only
  have hden : 2 * (1 - u ^ 2) ≠ 0 := mul_ne_zero h2 hu1
  field_simp
  ring1

/-- Substituting the parameterization $t(u)$ into the second quadratic condition
$w^2 = m^2 t^2 + (m^2 - 1)t + (m^2 - 1)/2$ and scaling by $2 (1 - u^2)$ yields the right-hand
side of `secondMethodQuartic`. -/
theorem secondMethod_parameterization_w {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (m : K) {u : K} (hu1 : 1 - u ^ 2 ≠ 0) :
    let t : K := ((2 * m ^ 2 + 1) * u ^ 2 - 2 * u - 1) / (2 * (1 - u ^ 2))
    (2 * (1 - u ^ 2)) ^ 2 * (m ^ 2 * t ^ 2 + (m ^ 2 - 1) * t + (m ^ 2 - 1) / 2) =
      (4 * m ^ 6 + 5 * m ^ 2) * u ^ 4 + (-8 * m ^ 4 - 4) * u ^ 3 -
        2 * m ^ 2 * u ^ 2 + 4 * u + m ^ 2 := by
  dsimp only
  have hden : 2 * (1 - u ^ 2) ≠ 0 := mul_ne_zero h2 hu1
  field_simp
  ring1

/-- Any solution $(u, v)$ of `secondMethodQuartic` over $\mathbb{Q}$ produces a rational solution of
$\frac{m^4 + 1}{2}(x^4 + y^4) = z^4 + w^4$. -/
theorem secondMethod_ratQuad_of_quartic {m u v : ℚ} (hq : secondMethodQuartic m u v) :
    IsRationalFourthPowerSumEq ((m ^ 4 + 1) / 2)
      (1 - 2 * u + (2 * m ^ 2 - 1) * u ^ 2)
      (1 + 2 * u - (2 * m ^ 2 + 1) * u ^ 2)
      (1 - 2 * m ^ 2 * u + u ^ 2)
      v := by
  rw [secondMethodQuartic_iff] at hq
  rw [isRationalFourthPowerSumEq_iff]
  have hv4 : v ^ 4 = ((4 * m ^ 6 + 5 * m ^ 2) * u ^ 4 + (-8 * m ^ 4 - 4) * u ^ 3 -
      2 * m ^ 2 * u ^ 2 + 4 * u + m ^ 2) ^ 2 := by
    calc
      v ^ 4 = (v ^ 2) ^ 2 := by ring1
      _ = _ := by rw [hq]
  rw [hv4]
  ring1

/-! ### Associated elliptic curve $E$, birational equivalence, and Section 3 Erratum 2 -/

/-- Washington's cubic Weierstrass curve $E$ associated to `secondMethodQuartic m` with
basepoint $(0, -m)$:
$Y^2 - \frac{4}{m} Y X + (8m + 16m^5) Y = X^3 - \frac{2(m^4 + 2)}{m^2} X^2 +
(-20m^4 - 16m^8) X + 104m^6 + 32m^{10} + 80m^2$. -/
@[expose] def secondMethodCurve {K : Type*} [Field K] (m : K) : WeierstrassCurve K :=
  quarticWeierstrass (4 * m ^ 6 + 5 * m ^ 2) (-8 * m ^ 4 - 4) (-2 * m ^ 2) 4 (-m)

/-- Unfolding definition of `secondMethodCurve`. -/
theorem secondMethodCurve_def {K : Type*} [Field K] (m : K) :
    secondMethodCurve m =
      quarticWeierstrass (4 * m ^ 6 + 5 * m ^ 2) (-8 * m ^ 4 - 4) (-2 * m ^ 2) 4 (-m) :=
  rfl

/-- Explicit Weierstrass coefficients of `secondMethodCurve m` whenever $2 \neq 0$ and
$m \neq 0$. -/
theorem secondMethodCurve_coeffs {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) :
    (secondMethodCurve m).a₁ = -4 / m ∧
      (secondMethodCurve m).a₂ = -2 * (m ^ 4 + 2) / m ^ 2 ∧
      (secondMethodCurve m).a₃ = 8 * m + 16 * m ^ 5 ∧
      (secondMethodCurve m).a₄ = -20 * m ^ 4 - 16 * m ^ 8 ∧
      (secondMethodCurve m).a₆ = 104 * m ^ 6 + 32 * m ^ 10 + 80 * m ^ 2 := by
  have h4 : (4 : K) ≠ 0 := by
    have h := pow_ne_zero 2 h2; norm_num at h; exact h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [secondMethodCurve_def, quarticWeierstrass_a₁]
    field_simp
  · simp only [secondMethodCurve_def, quarticWeierstrass_a₂]
    field_simp
    ring1
  · simp only [secondMethodCurve_def, quarticWeierstrass_a₃]
    ring1
  · simp only [secondMethodCurve_def, quarticWeierstrass_a₄]
    ring1
  · simp only [secondMethodCurve_def, quarticWeierstrass_a₆]
    field_simp
    ring1

/-- The discriminant of `secondMethodCurve m` over any field $K$ with $2 \neq 0$ and $m \neq 0$ is
$262144 (m^4 - 1)^4 (m^4 + 1)^2$. -/
theorem secondMethod_Δ {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {m : K} (hm : m ≠ 0) :
    (secondMethodCurve m).Δ = 262144 * (m ^ 4 - 1) ^ 4 * (m ^ 4 + 1) ^ 2 := by
  rw [secondMethodCurve_def, Δ_quarticWeierstrass h2 (neg_ne_zero.mpr hm),
    Polynomial.quarticDisc_def]
  ring1

/-- Over $\mathbb{Q}$, `secondMethodCurve m` is an elliptic curve for every integer $m$ with
$m \neq 0$ and $|m| \neq 1$. -/
theorem secondMethod_isElliptic {m : ℤ} (hm0 : m ≠ 0) (hm1 : m.natAbs ≠ 1) :
    (secondMethodCurve (m : ℚ)).IsElliptic := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero,
    secondMethod_Δ two_ne_zero (Int.cast_ne_zero.mpr hm0)]
  have hm4_ne_1 : (m : ℚ) ^ 4 - 1 ≠ 0 := by
    intro h0
    have h4 : (m : ℚ) ^ 4 = 1 := sub_eq_zero.mp h0
    have hsq : ((m : ℚ) ^ 2) ^ 2 = 1 ^ 2 := by linear_combination h4
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h2 | h2
    · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination h2 : (m : ℚ) ^ 2 = 1 ^ 2) with
        h1 | h1
      · exact hm1 (by
          have : m = 1 := by exact_mod_cast h1
          simp [this])
      · exact hm1 (by
          have : m = -1 := by exact_mod_cast h1
          simp [this])
    · have hnonneg : 0 ≤ (m : ℚ) ^ 2 := sq_nonneg _
      linarith
  have hm4_pos : (m : ℚ) ^ 4 + 1 ≠ 0 := by
    have hnonneg : 0 ≤ (m : ℚ) ^ 4 := by positivity
    linarith
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hm4_ne_1)) (pow_ne_zero 2 hm4_pos)

/-- Counterexample showing that at $m = 3$, the rational point $(X_2, Y_2) = (6886/9, -183680/9)$
lies on `secondMethodCurve 3` with $Y_2 \neq 0$, yet the printed transformation formulas produce
$(U_{\mathrm{print}}, V_{\mathrm{print}})$ not satisfying `secondMethodQuartic`. -/
theorem secondMethod_errata_birational_map :
    let m : ℚ := 3
    let X₂ : ℚ := 6886 / 9
    let Y₂ : ℚ := -183680 / 9
    let U_print : ℚ := (2 * m ^ 2 * X₂ - 4 * m ^ 4 - 8) / (Y₂ * m)
    let V_print : ℚ :=
      (m ^ 4 * X₂ ^ 3 - 6 * m ^ 6 * X₂ ^ 2 - 12 * X₂ ^ 2 * m ^ 2 +
        28 * m ^ 8 * X₂ + 32 * m ^ 4 * X₂ + 32 * X₂ + 16 * Y₂ * m -
        16 * m ^ 9 * Y₂ + 16 * m ^ 12 * X₂ - 32 * m ^ 14 - 104 * m ^ 10 - 80 * m ^ 6) /
        (Y₂ ^ 2 * m ^ 3)
    (secondMethodCurve m).toAffine.Equation X₂ Y₂ ∧ Y₂ ≠ 0 ∧
      ¬ secondMethodQuartic m U_print V_print := by
  dsimp only
  refine ⟨?_, by norm_num, ?_⟩
  · rw [Affine.equation_iff]
    simp only [secondMethodCurve_def, quarticWeierstrass_a₁, quarticWeierstrass_a₂,
      quarticWeierstrass_a₃, quarticWeierstrass_a₄, quarticWeierstrass_a₆]
    norm_num
  · rw [secondMethodQuartic_iff]
    norm_num

/-- Repaired forward birational soundness from quartic (2) to `secondMethodCurve m` via
`quarticToWeierstrass (-2 * m ^ 2) 4 (-m)` (basepoint $(0, -m)$). -/
theorem secondMethod_birational_sound_forward {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m u v : K} (hm : m ≠ 0) (hu : u ≠ 0) (hq : secondMethodQuartic m u v) :
    (secondMethodCurve m).toAffine.Equation
      (quarticToWeierstrassX 4 (-m) u v) (quarticToWeierstrassY (-2 * m ^ 2) 4 (-m) u v) := by
  have hq' :
      QuarticEquation (4 * m ^ 6 + 5 * m ^ 2) (-8 * m ^ 4 - 4) (-2 * m ^ 2) 4 ((-m) ^ 2) u v := by
    simpa only [secondMethodQuartic, even_two.neg_pow] using hq
  exact equation_quarticWeierstrass_of_quarticEquation h2 (neg_ne_zero.mpr hm) hu hq'

/-- Repaired inverse birational soundness from `secondMethodCurve m` back to quartic (2) via
`weierstrassToQuartic (-2 * m ^ 2) 4 (-m)`. -/
theorem secondMethod_birational_sound_inverse {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m x y : K} (hm : m ≠ 0) (hy : y ≠ 0) (heq : (secondMethodCurve m).toAffine.Equation x y) :
    secondMethodQuartic m
      (weierstrassToQuarticU (-2 * m ^ 2) 4 (-m) x y)
      (weierstrassToQuarticV 4 (-m) x (weierstrassToQuarticU (-2 * m ^ 2) 4 (-m) x y)) := by
  have hq' := quarticEquation_of_equation_quarticWeierstrass h2 (neg_ne_zero.mpr hm) hy heq
  simpa only [secondMethodQuartic, even_two.neg_pow] using hq'

/-- Left inverse of the repaired birational equivalence between quartic (2) and
`secondMethodCurve m`. -/
theorem secondMethod_birational_left_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m u v : K} (hm : m ≠ 0) (hu : u ≠ 0)
    (hy : quarticToWeierstrassY (-2 * m ^ 2) 4 (-m) u v ≠ 0) :
    weierstrassToQuartic (-2 * m ^ 2) 4 (-m)
      (quarticToWeierstrass (-2 * m ^ 2) 4 (-m) (u, v)) = (u, v) :=
  weierstrassToQuartic_quarticToWeierstrass h2 (neg_ne_zero.mpr hm) hu hy

/-- Right inverse of the repaired birational equivalence between quartic (2) and
`secondMethodCurve m`. -/
theorem secondMethod_birational_right_inv {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m x y : K} (hm : m ≠ 0) (hy : y ≠ 0) (hx : x ≠ -(secondMethodCurve m).a₂) :
    quarticToWeierstrass (-2 * m ^ 2) 4 (-m)
      (weierstrassToQuartic (-2 * m ^ 2) 4 (-m) (x, y)) = (x, y) :=
  quarticToWeierstrass_weierstrassToQuartic h2 (neg_ne_zero.mpr hm) hy hx

end Papers.arxiv_2208_10088
