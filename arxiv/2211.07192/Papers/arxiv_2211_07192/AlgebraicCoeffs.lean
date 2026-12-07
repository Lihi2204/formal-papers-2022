module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hasibul Hassan Chowdhury, Talal Ahmed
   Chowdhury, "On a charged spinless point particle minimally coupled to a constant magnetic
   field in a noncommutative plane", arXiv:2211.07192 (v3), https://arxiv.org/abs/2211.07192, DOI:
   https://doi.org/10.1016/j.aop.2023.169308. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algebraic Parameter Relations for Noncommutative Landau Gauge Couplings

This module formalizes the scalar parameters and algebraic identities underlying the gauge-invariant
minimal coupling prescription of Chowdhury and Chowdhury (Sections 1, 2, 3, and 4):
- discriminant `ncDisc r e ħ ϑ B` and denominator `ncDenom r e ħ ϑ B`,
- vector-potential coefficients `ncFieldCoeffX` and `ncFieldCoeffY`,
- kinetic momentum coupling factors `ncMomCoeffX`, `ncMomCoeffY`,
- renormalization factor `lambdaBar r e ħ ϑ B = \bar{\Lambda}(r)`, effective mass `effMass`,
  effective charge `effCharge`, and effective magnetic field `bBar = \bar{B}(r, \vartheta)`,
- Seiberg-Witten commutative magnetic field `swMagField` (`\mathfrak{B}`) and inverse map
  `swInverseBBar`.

## Main declarations

* `Papers.arxiv_2211_07192.ncDisc`, `Papers.arxiv_2211_07192.ncDenom`: discriminant
  `\hbar^2 - 4 r(r - 1) e \hbar \vartheta B` and denominator `\hbar + \sqrt{\Delta}`.
* `Papers.arxiv_2211_07192.ncFieldCoeffX`, `Papers.arxiv_2211_07192.ncFieldCoeffY`:
  noncommutative `U(1)` gauge-field coefficients from minimal coupling.
* `Papers.arxiv_2211_07192.lambdaBar`, `Papers.arxiv_2211_07192.effMass`,
  `Papers.arxiv_2211_07192.effCharge`, `Papers.arxiv_2211_07192.bBar`: renormalized parameters
  `\bar{\Lambda}`, `m_*`, `e_*`, and effective magnetic field `\bar{B}`.
* `Papers.arxiv_2211_07192.lambdaBar_eq_ncDenom_div`: key algebraic identity
  `\bar{\Lambda}(r) = (\hbar + \sqrt{\Delta}) / (2\hbar)` whenever `\hbar \ne 0` and
  `0 \le \Delta`.
* `Papers.arxiv_2211_07192.lambdaBar_mul_bBar`,
  `Papers.arxiv_2211_07192.effCharge_sq_mul_b_sq_div_effMass`,
  `Papers.arxiv_2211_07192.eff_cyclotron_energy_eq`: gauge-invariance identities.
* `Papers.arxiv_2211_07192.swMagField`, `Papers.arxiv_2211_07192.swInverseBBar_eq_bBar`:
  Seiberg-Witten commutative field strength relation.

## Source correspondence

From `main.tex`:
* `(1.2)`, `(2.6)–(2.11)`, `(2.13)`: `ncFieldCoeffX`, `ncFieldCoeffY`, symmetric/Landau gauge
  values.
* `(3.14)`, `(3.17)`, `(3.20)`, `(3.22)–(3.29)`: `lambdaBar`, `effMass`, `effCharge`, `bBar`,
  gauge invariance identities, and symmetric-gauge specializations.
* `(4.1)`, `(4.4)`, `(4.19)`: `swMagField` and `swInverseBBar`.

## Formalization Notes

None for the scalar identities in this module.
-/

@[expose] public section

namespace Papers.arxiv_2211_07192

/-- Discriminant `\hbar^2 - 4 r (r - 1) e \hbar \vartheta B` inside the minimal-coupling
square root. -/
noncomputable def ncDisc (r e ħ ϑ B : ℝ) : ℝ :=
  ħ ^ 2 - 4 * r * (r - 1) * e * ħ * ϑ * B

theorem ncDisc_def (r e ħ ϑ B : ℝ) :
    ncDisc r e ħ ϑ B = ħ ^ 2 - 4 * r * (r - 1) * e * ħ * ϑ * B :=
  rfl

/-- Denominator `\hbar + \sqrt{\hbar^2 - 4 r (r - 1) e \hbar \vartheta B}` appearing in the
minimal-coupling gauge fields. -/
noncomputable def ncDenom (r e ħ ϑ B : ℝ) : ℝ :=
  ħ + Real.sqrt (ncDisc r e ħ ϑ B)

theorem ncDenom_def (r e ħ ϑ B : ℝ) :
    ncDenom r e ħ ϑ B = ħ + Real.sqrt (ncDisc r e ħ ϑ B) :=
  rfl

/-- Coordinate coefficient of `\hat{Y}^r` in `\hat{\mathbf{A}}^r_x`. -/
noncomputable def ncFieldCoeffX (r e ħ ϑ B : ℝ) : ℝ :=
  -2 * (1 - r) * ħ * B / ncDenom r e ħ ϑ B

theorem ncFieldCoeffX_def (r e ħ ϑ B : ℝ) :
    ncFieldCoeffX r e ħ ϑ B = -2 * (1 - r) * ħ * B / ncDenom r e ħ ϑ B :=
  rfl

/-- Coordinate coefficient of `\hat{X}^r` in `\hat{\mathbf{A}}^r_y`. -/
noncomputable def ncFieldCoeffY (r e ħ ϑ B : ℝ) : ℝ :=
  2 * r * ħ * B / ncDenom r e ħ ϑ B

theorem ncFieldCoeffY_def (r e ħ ϑ B : ℝ) :
    ncFieldCoeffY r e ħ ϑ B = 2 * r * ħ * B / ncDenom r e ħ ϑ B :=
  rfl

/-- Coefficient of `\hat{y}` in `\hat{\Pi}^r_x = \hat{p}_x - e \hat{\mathbf{A}}^r_x`. -/
noncomputable def ncMomCoeffX (r e ħ ϑ B : ℝ) : ℝ :=
  2 * (1 - r) * e * ħ * B / ncDenom r e ħ ϑ B

theorem ncMomCoeffX_def (r e ħ ϑ B : ℝ) :
    ncMomCoeffX r e ħ ϑ B = 2 * (1 - r) * e * ħ * B / ncDenom r e ħ ϑ B :=
  rfl

/-- Coefficient of `\hat{x}` in `\hat{\Pi}^r_y = \hat{p}_y - e \hat{\mathbf{A}}^r_y`. -/
noncomputable def ncMomCoeffY (r e ħ ϑ B : ℝ) : ℝ :=
  -2 * r * e * ħ * B / ncDenom r e ħ ϑ B

theorem ncMomCoeffY_def (r e ħ ϑ B : ℝ) :
    ncMomCoeffY r e ħ ϑ B = -2 * r * e * ħ * B / ncDenom r e ħ ϑ B :=
  rfl

/-- Momentum renormalization factor `\bar{\Lambda}(r)` from equation `(3.14)`. -/
noncomputable def lambdaBar (r e ħ ϑ B : ℝ) : ℝ :=
  1 + 2 * r * (1 - r) * e * ϑ * B / ncDenom r e ħ ϑ B

theorem lambdaBar_def (r e ħ ϑ B : ℝ) :
    lambdaBar r e ħ ϑ B = 1 + 2 * r * (1 - r) * e * ϑ * B / ncDenom r e ħ ϑ B :=
  rfl

/-- Effective (renormalized) mass `m_* = m / \bar{\Lambda}(r)^2`. -/
noncomputable def effMass (r mass e ħ ϑ B : ℝ) : ℝ :=
  mass / lambdaBar r e ħ ϑ B ^ 2

theorem effMass_def (r mass e ħ ϑ B : ℝ) :
    effMass r mass e ħ ϑ B = mass / lambdaBar r e ħ ϑ B ^ 2 :=
  rfl

/-- Effective (renormalized) coupling `e_* = e / \bar{\Lambda}(r)`. -/
noncomputable def effCharge (r e ħ ϑ B : ℝ) : ℝ :=
  e / lambdaBar r e ħ ϑ B

theorem effCharge_def (r e ħ ϑ B : ℝ) :
    effCharge r e ħ ϑ B = e / lambdaBar r e ħ ϑ B :=
  rfl

/-- Effective magnetic field `\bar{B}(r, \vartheta) = 2 \hbar B / \mathrm{ncDenom}`. -/
noncomputable def bBar (r e ħ ϑ B : ℝ) : ℝ :=
  2 * ħ * B / ncDenom r e ħ ϑ B

theorem bBar_def (r e ħ ϑ B : ℝ) :
    bBar r e ħ ϑ B = 2 * ħ * B / ncDenom r e ħ ϑ B :=
  rfl

/-- Seiberg-Witten commutative magnetic field strength
`\mathfrak{B} = \hbar B / (\hbar - 4 r(r - 1) e \vartheta B)`. -/
noncomputable def swMagField (r e ħ ϑ B : ℝ) : ℝ :=
  ħ * B / (ħ - 4 * r * (r - 1) * e * ϑ * B)

theorem swMagField_def (r e ħ ϑ B : ℝ) :
    swMagField r e ħ ϑ B = ħ * B / (ħ - 4 * r * (r - 1) * e * ϑ * B) :=
  rfl

/-- Inverse Seiberg-Witten formula expressing `\bar{B}(r, \vartheta)` in terms of
`\mathfrak{B}`. -/
noncomputable def swInverseBBar (r e ħ ϑ frakB : ℝ) : ℝ :=
  ħ / (2 * r * (1 - r) * e * ϑ) *
    (1 / Real.sqrt (1 + 4 * r * (r - 1) * e * ϑ * frakB / ħ) - 1)

theorem swInverseBBar_def (r e ħ ϑ frakB : ℝ) :
    swInverseBBar r e ħ ϑ frakB =
      ħ / (2 * r * (1 - r) * e * ϑ) *
        (1 / Real.sqrt (1 + 4 * r * (r - 1) * e * ϑ * frakB / ħ) - 1) :=
  rfl

section BasicBounds

/-- Positivity of `ncDenom` whenever `\hbar > 0`. -/
theorem ncDenom_pos {r e ħ ϑ B : ℝ} (hħ : 0 < ħ) : 0 < ncDenom r e ħ ϑ B := by
  rw [ncDenom_def]
  have hs : 0 ≤ Real.sqrt (ncDisc r e ħ ϑ B) := Real.sqrt_nonneg _
  linarith

/-- Lower bound `\hbar \le \mathrm{ncDenom}`. -/
theorem le_ncDenom (r e ħ ϑ B : ℝ) : ħ ≤ ncDenom r e ħ ϑ B := by
  rw [ncDenom_def]
  have hs : 0 ≤ Real.sqrt (ncDisc r e ħ ϑ B) := Real.sqrt_nonneg _
  linarith

/-- Nonvanishing of `ncDenom` whenever `0 < ħ`. -/
theorem ncDenom_ne_zero {r e ħ ϑ B : ℝ} (hħ : 0 < ħ) : ncDenom r e ħ ϑ B ≠ 0 :=
  (ncDenom_pos hħ).ne'

/-- Positivity of `ncDisc` expressed as an explicit linear condition on `\hbar`. -/
theorem ncDisc_eq_ħ_mul {r e ħ ϑ B : ℝ} :
    ncDisc r e ħ ϑ B = ħ * (ħ - 4 * r * (r - 1) * e * ϑ * B) := by
  rw [ncDisc_def]
  ring

/-- When `0 < ħ`, `0 < ncDisc r e ħ ϑ B` is equivalent to `0 < ħ - 4 * r * (r - 1) * e * ϑ * B`. -/
theorem ncDisc_pos_iff {r e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    0 < ncDisc r e ħ ϑ B ↔ 0 < ħ - 4 * r * (r - 1) * e * ϑ * B := by
  rw [ncDisc_eq_ħ_mul]
  exact mul_pos_iff_of_pos_left hħ

/-- When `0 < ħ`, `0 \le ncDisc r e ħ ϑ B` is equivalent to
`0 \le ħ - 4 * r * (r - 1) * e * ϑ * B`. -/
theorem ncDisc_nonneg_iff {r e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    0 ≤ ncDisc r e ħ ϑ B ↔ 0 ≤ ħ - 4 * r * (r - 1) * e * ϑ * B := by
  rw [ncDisc_eq_ħ_mul]
  exact mul_nonneg_iff_of_pos_left hħ

end BasicBounds

section AlgebraIdentities

/-- Relation between `ncMomCoeffX` and `ncFieldCoeffX`: `ncMomCoeffX = -e * ncFieldCoeffX`. -/
theorem ncMomCoeffX_eq_neg_mul_ncFieldCoeffX (r e ħ ϑ B : ℝ) :
    ncMomCoeffX r e ħ ϑ B = -e * ncFieldCoeffX r e ħ ϑ B := by
  rw [ncMomCoeffX_def, ncFieldCoeffX_def]
  ring

/-- Relation between `ncMomCoeffY` and `ncFieldCoeffY`: `ncMomCoeffY = -e * ncFieldCoeffY`. -/
theorem ncMomCoeffY_eq_neg_mul_ncFieldCoeffY (r e ħ ϑ B : ℝ) :
    ncMomCoeffY r e ħ ϑ B = -e * ncFieldCoeffY r e ħ ϑ B := by
  rw [ncMomCoeffY_def, ncFieldCoeffY_def]
  ring

/-- Consistency between `(2.6)` and `(2.7)` for the `y` coefficient:
`ncMomCoeffX * (r * ϑ / ħ)` contributes the renormalization `lambdaBar - 1`. -/
theorem one_add_ncMomCoeffX_mul_eq_lambdaBar {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    1 + ncMomCoeffX r e ħ ϑ B * (r * ϑ / ħ) = lambdaBar r e ħ ϑ B := by
  rw [ncMomCoeffX_def, lambdaBar_def]
  field_simp

/-- Consistency between `(2.6)` and `(2.7)` for the `x` coefficient:
`1 + ncMomCoeffY * ((r - 1) * ϑ / ħ) = lambdaBar`. -/
theorem one_add_ncMomCoeffY_mul_eq_lambdaBar {r e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) :
    1 + ncMomCoeffY r e ħ ϑ B * ((r - 1) * ϑ / ħ) = lambdaBar r e ħ ϑ B := by
  rw [ncMomCoeffY_def, lambdaBar_def]
  field_simp
  ring

/-- Fundamental identity reducing `\bar{\Lambda}(r)` to `(\hbar + \sqrt{\Delta}) / (2 \hbar)`
whenever `\hbar \ne 0`, `0 \le \mathrm{ncDisc}`, and `\mathrm{ncDenom} \ne 0`. -/
theorem lambdaBar_eq_ncDenom_div {r e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hden : ncDenom r e ħ ϑ B ≠ 0) :
    lambdaBar r e ħ ϑ B = ncDenom r e ħ ϑ B / (2 * ħ) := by
  rw [ncDenom_def] at hden
  rw [lambdaBar_def, ncDenom_def]
  set s := Real.sqrt (ncDisc r e ħ ϑ B)
  have hsq : s ^ 2 = ħ ^ 2 - 4 * r * (r - 1) * e * ħ * ϑ * B := by
    simpa [s, ncDisc_def] using Real.sq_sqrt hdisc
  field_simp
  linear_combination -hsq

/-- Whenever `0 < ħ` and `0 \le ncDisc r e ħ ϑ B`, `1 / 2 \le lambdaBar r e ħ ϑ B`. -/
theorem half_le_lambdaBar {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    (1 / 2 : ℝ) ≤ lambdaBar r e ħ ϑ B := by
  rw [lambdaBar_eq_ncDenom_div hħ.ne' hdisc (ncDenom_ne_zero hħ)]
  have hden := le_ncDenom r e ħ ϑ B
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Strict positivity `0 < lambdaBar r e ħ ϑ B` whenever `0 < ħ` and `0 \le ncDisc r e ħ ϑ B`. -/
theorem lambdaBar_pos {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    0 < lambdaBar r e ħ ϑ B :=
  lt_of_lt_of_le (by norm_num) (half_le_lambdaBar hħ hdisc)

/-- Nonvanishing `lambdaBar r e ħ ϑ B \ne 0` whenever `0 < ħ` and `0 \le ncDisc r e ħ ϑ B`. -/
theorem lambdaBar_ne_zero {r e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    lambdaBar r e ħ ϑ B ≠ 0 :=
  (lambdaBar_pos hħ hdisc).ne'

/-- Positivity of effective mass `0 < effMass` whenever `0 < mass`, `0 < ħ`, and
`0 \le ncDisc`. -/
theorem effMass_pos {r mass e ħ ϑ B : ℝ}
    (hmass : 0 < mass) (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    0 < effMass r mass e ħ ϑ B := by
  rw [effMass_def]
  exact div_pos hmass (sq_pos_of_pos (lambdaBar_pos hħ hdisc))

/-- Gauge-invariance product identity `(3.24)`: `\bar{\Lambda}(r) \bar{B}(r, \vartheta) = B`. -/
theorem lambdaBar_mul_bBar {r e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hden : ncDenom r e ħ ϑ B ≠ 0) :
    lambdaBar r e ħ ϑ B * bBar r e ħ ϑ B = B := by
  rw [lambdaBar_eq_ncDenom_div hħ hdisc hden, bBar_def]
  field_simp

/-- Relation between `ncFieldCoeffX`, `lambdaBar`, and `bBar`: `ncFieldCoeffX = (r - 1) * bBar`. -/
theorem ncFieldCoeffX_eq_mul_bBar (r e ħ ϑ B : ℝ) :
    ncFieldCoeffX r e ħ ϑ B = (r - 1) * bBar r e ħ ϑ B := by
  rw [ncFieldCoeffX_def, bBar_def]
  ring

/-- Relation between `ncFieldCoeffY` and `bBar`: `ncFieldCoeffY = r * bBar`. -/
theorem ncFieldCoeffY_eq_mul_bBar (r e ħ ϑ B : ℝ) :
    ncFieldCoeffY r e ħ ϑ B = r * bBar r e ħ ϑ B := by
  rw [ncFieldCoeffY_def, bBar_def]
  ring

/-- Product of effective charge and effective magnetic field:
`e_* \bar{B}(r, \vartheta) = e B / \bar{\Lambda}(r)^2`. -/
theorem effCharge_mul_bBar_eq {r e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hden : ncDenom r e ħ ϑ B ≠ 0) :
    effCharge r e ħ ϑ B * bBar r e ħ ϑ B = e * B / lambdaBar r e ħ ϑ B ^ 2 := by
  have hlam : lambdaBar r e ħ ϑ B ≠ 0 := by
    rw [lambdaBar_eq_ncDenom_div hħ hdisc hden]
    exact div_ne_zero hden (mul_ne_zero two_ne_zero hħ)
  have hlb := lambdaBar_mul_bBar hħ hdisc hden
  rw [effCharge_def]
  field_simp
  rw [mul_assoc, hlb]

/-- Quotient identity `(3.26)`: `\bar{\Lambda}(r) = 1 - r (r - 1) e \vartheta \bar{B} / \hbar`. -/
theorem lambdaBar_eq_one_sub_mul_bBar {r e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hden : ncDenom r e ħ ϑ B ≠ 0) :
    lambdaBar r e ħ ϑ B = 1 - r * (r - 1) * e * ϑ * bBar r e ħ ϑ B / ħ := by
  rw [lambdaBar_def, bBar_def]
  field_simp
  ring

/-- Equation `(3.25)`: `B = (1 - r (r - 1) e \vartheta \bar{B} / \hbar) \bar{B}`. -/
theorem magField_eq_mul_bBar {r e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hden : ncDenom r e ħ ϑ B ≠ 0) :
    B = (1 - r * (r - 1) * e * ϑ * bBar r e ħ ϑ B / ħ) * bBar r e ħ ϑ B := by
  rw [← lambdaBar_eq_one_sub_mul_bBar hħ hden, lambdaBar_mul_bBar hħ hdisc hden]

/-- Gauge invariance `(3.29)` of `e_*^2 B^2 / m_* = e^2 B^2 / m`. -/
theorem effCharge_sq_mul_b_sq_div_effMass {r mass e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) (hden : ncDenom r e ħ ϑ B ≠ 0) :
    effCharge r e ħ ϑ B ^ 2 * B ^ 2 / effMass r mass e ħ ϑ B = e ^ 2 * B ^ 2 / mass := by
  have hlam : lambdaBar r e ħ ϑ B ≠ 0 := by
    rw [lambdaBar_eq_ncDenom_div hħ hdisc hden]
    exact div_ne_zero hden (mul_ne_zero two_ne_zero hħ)
  rw [effCharge_def, effMass_def]
  field_simp

/-- Gauge invariance `(3.22)–(3.23)` of the cyclotron frequency factor
`\hbar |e_* \bar{B}| / m_* = \hbar |e B| / m`. -/
theorem eff_cyclotron_energy_eq {r mass e ħ ϑ B : ℝ}
    (hħ : 0 < ħ) (hdisc : 0 ≤ ncDisc r e ħ ϑ B) :
    ħ * |effCharge r e ħ ϑ B * bBar r e ħ ϑ B| / effMass r mass e ħ ϑ B =
      ħ * |e * B| / mass := by
  have hlam_pos : 0 < lambdaBar r e ħ ϑ B := lambdaBar_pos hħ hdisc
  have hden : ncDenom r e ħ ϑ B ≠ 0 := ncDenom_ne_zero hħ
  have hlb : lambdaBar r e ħ ϑ B * bBar r e ħ ϑ B = B :=
    lambdaBar_mul_bBar hħ.ne' hdisc hden
  have harg : effCharge r e ħ ϑ B * bBar r e ħ ϑ B = (e * B) / lambdaBar r e ħ ϑ B ^ 2 := by
    rw [effCharge_def]
    have hlam0 := hlam_pos.ne'
    field_simp
    rw [mul_assoc, hlb]
  rw [harg, abs_div, abs_of_pos (sq_pos_of_pos hlam_pos), effMass_def]
  have hlam0 := hlam_pos.ne'
  field_simp

end AlgebraIdentities

section GaugeSpecializations

/-- In the Landau gauge `r = 1`, the discriminant reduces to `\hbar^2`. -/
@[simp]
theorem ncDisc_one (e ħ ϑ B : ℝ) : ncDisc 1 e ħ ϑ B = ħ ^ 2 := by
  rw [ncDisc_def]
  ring

/-- In the Landau gauge `r = 1`, for `0 \le \hbar`, `ncDenom = 2 \hbar`. -/
theorem ncDenom_one {e ħ ϑ B : ℝ} (hħ : 0 ≤ ħ) : ncDenom 1 e ħ ϑ B = 2 * ħ := by
  rw [ncDenom_def, ncDisc_one, Real.sqrt_sq hħ]
  ring

/-- In the Landau gauge `r = 1`, `ncFieldCoeffX = 0` and `ncFieldCoeffY = B` whenever `0 < ħ`. -/
theorem ncFieldCoeff_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    ncFieldCoeffX 1 e ħ ϑ B = 0 ∧ ncFieldCoeffY 1 e ħ ϑ B = B := by
  rw [ncFieldCoeffX_def, ncFieldCoeffY_def, ncDenom_one hħ.le]
  constructor
  · ring
  · have hħ0 : ħ ≠ 0 := hħ.ne'
    field_simp

/-- In the Landau gauge `r = 1`, `\bar{\Lambda}(1) = 1` and `\bar{B}(1, \vartheta) = B`
for `0 < ħ`. -/
theorem lambdaBar_bBar_one {e ħ ϑ B : ℝ} (hħ : 0 < ħ) :
    lambdaBar 1 e ħ ϑ B = 1 ∧ bBar 1 e ħ ϑ B = B := by
  rw [lambdaBar_def, bBar_def, ncDenom_one hħ.le]
  have hħ0 : ħ ≠ 0 := hħ.ne'
  constructor
  · ring
  · field_simp

/-- In the `r = 0` Landau gauge, the discriminant reduces to `\hbar^2`. -/
@[simp]
theorem ncDisc_zero (e ħ ϑ B : ℝ) : ncDisc 0 e ħ ϑ B = ħ ^ 2 := by
  rw [ncDisc_def]
  ring

/-- In the `r = 0` Landau gauge, for `0 \le \hbar`, `ncDenom = 2 \hbar`. -/
theorem ncDenom_zero {e ħ ϑ B : ℝ} (hħ : 0 ≤ ħ) : ncDenom 0 e ħ ϑ B = 2 * ħ := by
  rw [ncDenom_def, ncDisc_zero, Real.sqrt_sq hħ]
  ring

/-- In the commutative limit `\vartheta = 0`, `ncDisc = \hbar^2`. -/
@[simp]
theorem ncDisc_theta_zero (r e ħ B : ℝ) : ncDisc r e ħ 0 B = ħ ^ 2 := by
  rw [ncDisc_def]
  ring

/-- In the symmetric gauge `r = 1/2`, the discriminant simplifies to
`\hbar^2 + e \hbar \vartheta B`. -/
theorem ncDisc_half (e ħ ϑ B : ℝ) : ncDisc (1 / 2) e ħ ϑ B = ħ ^ 2 + e * ħ * ϑ * B := by
  rw [ncDisc_def]
  ring

/-- Symmetric gauge formula `(3.27)` for `\bar{\Lambda}(1/2)`. -/
theorem lambdaBar_half {e ħ ϑ B : ℝ} (hħ : ħ ≠ 0) (hden : ncDenom (1 / 2) e ħ ϑ B ≠ 0) :
    lambdaBar (1 / 2) e ħ ϑ B = 1 + e * ϑ * bBar (1 / 2) e ħ ϑ B / (4 * ħ) := by
  rw [lambdaBar_eq_one_sub_mul_bBar hħ hden]
  ring

/-- Symmetric gauge formula `(3.28)`:
`\bar{B}(1/2, \vartheta) = \frac{2}{e \vartheta}(\sqrt{\hbar^2 + e\hbar\vartheta B} - \hbar)`
whenever `e \ne 0`, `\vartheta \ne 0`, `0 < \hbar`, and `0 \le \hbar^2 + e \hbar \vartheta B`. -/
theorem bBar_half_eq {e ħ ϑ B : ℝ} (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hħ : 0 < ħ)
    (hdisc : 0 ≤ ħ ^ 2 + e * ħ * ϑ * B) :
    bBar (1 / 2) e ħ ϑ B = 2 / (e * ϑ) * (Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B) - ħ) := by
  rw [bBar_def, ncDenom_def, ncDisc_half]
  set s := Real.sqrt (ħ ^ 2 + e * ħ * ϑ * B)
  have hsq : s ^ 2 = ħ ^ 2 + e * ħ * ϑ * B := Real.sq_sqrt hdisc
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hden0 : ħ + s ≠ 0 := by linarith
  have heϑ : e * ϑ ≠ 0 := mul_ne_zero he hϑ
  rw [div_mul_eq_mul_div, div_eq_div_iff hden0 heϑ]
  calc
    2 * ħ * B * (e * ϑ) = 2 * (e * ħ * ϑ * B) := by ring
    _ = 2 * (s ^ 2 - ħ ^ 2) := by rw [hsq]; ring
    _ = 2 * (s - ħ) * (ħ + s) := by ring

end GaugeSpecializations

section SeibergWittenFieldIdentities

/-- Inverse formula `(4.4)` agrees with `\bar{B}(r, \vartheta)` `(3.20)` when `r \ne 0`, `r \ne 1`,
`e \ne 0`, `\vartheta \ne 0`, `0 < \hbar`, and `0 < \mathrm{ncDisc}`. -/
theorem swInverseBBar_eq_bBar {r e ħ ϑ B : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (he : e ≠ 0) (hϑ : ϑ ≠ 0)
    (hħ : 0 < ħ) (hdisc : 0 < ncDisc r e ħ ϑ B) :
    swInverseBBar r e ħ ϑ (swMagField r e ħ ϑ B) = bBar r e ħ ϑ B := by
  rw [swInverseBBar_def, swMagField_def, bBar_def, ncDenom_def]
  have hrem_pos : 0 < ħ - 4 * r * (r - 1) * e * ϑ * B := (ncDisc_pos_iff hħ).mp hdisc
  have hrem0 : ħ - 4 * r * (r - 1) * e * ϑ * B ≠ 0 := hrem_pos.ne'
  have hr1' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  have hħ0 : ħ ≠ 0 := hħ.ne'
  have hinside :
      1 + 4 * r * (r - 1) * e * ϑ * (ħ * B / (ħ - 4 * r * (r - 1) * e * ϑ * B)) / ħ =
        ħ / (ħ - 4 * r * (r - 1) * e * ϑ * B) := by
    field_simp
    ring
  have hs_pos : 0 < Real.sqrt (ncDisc r e ħ ϑ B) := Real.sqrt_pos.mpr hdisc
  have hs_mul :
      Real.sqrt (ħ / (ħ - 4 * r * (r - 1) * e * ϑ * B)) =
        ħ / Real.sqrt (ncDisc r e ħ ϑ B) := by
    have hquot :
        ħ / (ħ - 4 * r * (r - 1) * e * ϑ * B) =
          ħ ^ 2 / ncDisc r e ħ ϑ B := by
      rw [ncDisc_eq_ħ_mul]
      field_simp
    rw [hquot, Real.sqrt_div (sq_nonneg ħ), Real.sqrt_sq hħ.le]
  rw [hinside, hs_mul]
  have hsq : Real.sqrt (ncDisc r e ħ ϑ B) ^ 2 = ħ ^ 2 - 4 * r * (r - 1) * e * ħ * ϑ * B :=
    (Real.sq_sqrt hdisc.le).trans (ncDisc_def r e ħ ϑ B)
  have hs0 : Real.sqrt (ncDisc r e ħ ϑ B) ≠ 0 := hs_pos.ne'
  have hden0 : ħ + Real.sqrt (ncDisc r e ħ ϑ B) ≠ 0 := by linarith
  field_simp
  linear_combination hsq

/-- Equation `(4.19)`: `\mathfrak{B} (1 - 4 r(1-r) e \vartheta \mathfrak{B} / \hbar)^{-1} = B`
whenever `\hbar \ne 0` and `\hbar - 4 r(r - 1) e \vartheta B \ne 0`. -/
theorem swFieldStrengthNC_eq_magField {r e ħ ϑ B : ℝ}
    (hħ : ħ ≠ 0) (hrem : ħ - 4 * r * (r - 1) * e * ϑ * B ≠ 0) :
    swMagField r e ħ ϑ B *
        (1 - 4 * r * (1 - r) * e * ϑ * swMagField r e ħ ϑ B / ħ)⁻¹ = B := by
  rw [swMagField_def]
  set D : ℝ := ħ - 4 * r * (r - 1) * e * ϑ * B
  have hfac : 1 - 4 * r * (1 - r) * e * ϑ * (ħ * B / D) / ħ = ħ / D := by
    rw [eq_div_iff hrem, sub_mul, one_mul]
    have hterm : 4 * r * (1 - r) * e * ϑ * (ħ * B / D) / ħ * D =
        4 * r * (1 - r) * e * ϑ * B := by
      field_simp [D, hħ, hrem]
    rw [hterm]
    dsimp only [D]
    ring
  rw [hfac, inv_div, div_mul_div_cancel₀ hrem]
  exact mul_div_cancel_left₀ B hħ

/-- Algebraic Seiberg–Witten field-strength identity `(4.16)–(4.18)`:
`\bar{B}(1 - r(r - 1)e\vartheta \bar{B} / \hbar) =
  \mathfrak{B} / (1 + 4 r(r - 1)e\vartheta \mathfrak{B} / \hbar)`. -/
theorem swInverseBBar_fieldStrength_eq {r e ħ ϑ frakB : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (he : e ≠ 0) (hϑ : ϑ ≠ 0) (hħ : ħ ≠ 0)
    (ht : 0 < 1 + 4 * r * (r - 1) * e * ϑ * frakB / ħ) :
    let b := swInverseBBar r e ħ ϑ frakB
    b * (1 - r * (r - 1) * e * ϑ * b / ħ) =
      frakB / (1 + 4 * r * (r - 1) * e * ϑ * frakB / ħ) := by
  intro b
  dsimp only [b, swInverseBBar_def]
  set t : ℝ := 4 * r * (r - 1) * e * ϑ * frakB / ħ
  set s : ℝ := Real.sqrt (1 + t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr ht
  have hs0 : s ≠ 0 := hs_pos.ne'
  have hsq : s ^ 2 = 1 + t := Real.sq_sqrt ht.le
  have ht1 : 1 + t ≠ 0 := ht.ne'
  have hr1' : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.symm
  calc
    (ħ / (2 * r * (1 - r) * e * ϑ) * (1 / s - 1)) *
        (1 - r * (r - 1) * e * ϑ * (ħ / (2 * r * (1 - r) * e * ϑ) * (1 / s - 1)) / ħ)
      = ħ / (4 * r * (1 - r) * e * ϑ) * (1 / s ^ 2 - 1) := by
          field_simp [hr0, hr1', he, hϑ, hħ, hs0]; ring
    _ = ħ / (4 * r * (1 - r) * e * ϑ) * (-t / (1 + t)) := by
          rw [hsq]; field_simp [ht1]; ring
    _ = frakB / (1 + t) := by
          dsimp only [t]; field_simp [hr0, hr1', he, hϑ, hħ, ht1]; ring

end SeibergWittenFieldIdentities

section NonVacuity

/-- Intended-domain non-vacuity witness showing that all coupling assumptions (`0 < ħ`, `0 < mass`,
`e ≠ 0`, `ϑ ≠ 0`, `B ≠ 0`, `r = 1/2`, `0 < ncDisc`, `lambdaBar ≠ 1`) are jointly satisfied on a
concrete non-degenerate parameter point, with `\bar{\Lambda}(1/2) \bar{B}(1/2, \vartheta) = B`. -/
theorem exists_nondegenerate_parameters :
    ∃ r mass e ħ ϑ B : ℝ,
      r = 1 / 2 ∧ 0 < mass ∧ 0 < ħ ∧ e ≠ 0 ∧ ϑ ≠ 0 ∧ B ≠ 0 ∧
        0 < ncDisc r e ħ ϑ B ∧ lambdaBar r e ħ ϑ B ≠ 1 ∧
          lambdaBar r e ħ ϑ B * bBar r e ħ ϑ B = B := by
  refine ⟨1 / 2, 1, 1, 1, 1, 3, rfl, one_pos, one_pos, one_ne_zero, one_ne_zero,
    by norm_num, ?_, ?_, ?_⟩
  · rw [ncDisc_half]
    norm_num
  · rw [lambdaBar_def, ncDenom_def, ncDisc_half]
    have hsq : Real.sqrt (1 ^ 2 + 1 * 1 * 1 * 3) = 2 := by
      rw [show (1 : ℝ) ^ 2 + 1 * 1 * 1 * 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hsq]
    norm_num
  · refine lambdaBar_mul_bBar one_ne_zero ?_ (ncDenom_ne_zero one_pos)
    rw [ncDisc_half]
    norm_num

end NonVacuity

end Papers.arxiv_2211_07192
