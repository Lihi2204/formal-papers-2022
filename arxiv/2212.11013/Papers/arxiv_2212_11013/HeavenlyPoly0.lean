module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Kryński, "Deformations of
   dispersionless Lax systems", arXiv:2212.11013 (v1), https://arxiv.org/abs/2212.11013.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Bracket Polynomial Identity (`0`-Component) for the Deformed General Heavenly Equation

This module proves `deformedHeavenly_bracket_poly0`, the multivariate polynomial identity showing
that the `0`-component combination `W * B_0 - (lam - l_3) * B_2 * F_{0,0} - (lam - l_2) * B_3 *`
`F_{1,0}` of the deformed general heavenly Lax bracket factors through the deformed general
heavenly residual `H` and its `x^1`-derivative `dH1`.

## Source correspondence

* `deformations.tex`, lines 304–353 (Section 3.3, Lax
  integrability of `(\tilde L_0, \tilde L_1)` for the deformed general heavenly equation).
-/

public section

namespace Papers.arxiv_2212_11013

private noncomputable def dhLinear0
    (lam l0 l1 l2 l3 F00 F01 F02 F10 F11 F13 W H
      df10 df00 df11 df01 df12 df03 df020 df021 df023 df130 df131 df132 dH dW : ℝ) : ℝ :=
  let B0 := (F00 * df10 - F10 * df00) + (F01 * df11 - F11 * df01) +
    F02 * df12 - F13 * df03
  let B2 := -F10 * df020 - F11 * df021 - F13 * df023
  let B3 := F00 * df130 + F01 * df131 + F02 * df132
  (W * B0 - (lam - l3) * B2 * F00 - (lam - l2) * B3 * F10) -
    (lam - l0) * (lam - l1) * (W * dH - dW * H)

private theorem dhLinear0_add
    (lam l0 l1 l2 l3 F00 F01 F02 F10 F11 F13 W H
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
      b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 : ℝ) :
    dhLinear0 lam l0 l1 l2 l3 F00 F01 F02 F10 F11 F13 W H
        (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) (a5 + b5) (a6 + b6) (a7 + b7)
        (a8 + b8) (a9 + b9) (a10 + b10) (a11 + b11) (a12 + b12) (a13 + b13) (a14 + b14) =
      dhLinear0 lam l0 l1 l2 l3 F00 F01 F02 F10 F11 F13 W H
          a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 +
        dhLinear0 lam l0 l1 l2 l3 F00 F01 F02 F10 F11 F13 W H
          b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 := by
  dsimp only [dhLinear0]
  ring

private theorem dhCore0_d
    (lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 d0 d1 : ℝ) :
    dhLinear0 lam l0 l1 l2 l3
      ((lam - l0) * (l1 - l2) * u12) ((lam - l1) * (l2 - l0) * u02)
      ((lam - l2) * (l0 - l1) * u01) ((lam - l0) * (l1 - l3) * u13)
      ((lam - l1) * (l3 - l0) * u03) ((lam - l3) * (l0 - l1) * u01)
      ((lam - l2) * (lam - l3) * (l0 - l1) * u01)
      ((l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * u13)
      ((-d0) * (l1 - l3) * u13) ((-d0) * (l1 - l2) * u12)
      ((lam - l0) * d1 * u13) ((lam - l0) * d1 * u12) 0 0
      ((lam - l2) * d0 * u01) ((lam - l2) * (-d1) * u01) 0
      ((lam - l3) * d0 * u01) ((lam - l3) * (-d1) * u01) 0
      ((-d1) * (l2 - l3) * u01 * u23 + d1 * (l0 - l3) * u12 * u03 +
        (l2 - l0) * d1 * u02 * u13)
      ((lam - l2) * (lam - l3) * (-d1) * u01) = 0 := by
  dsimp only [dhLinear0]
  ring

private theorem dhCore0_q
    (lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 q0 q1 q2 q3 : ℝ) :
    dhLinear0 lam l0 l1 l2 l3
      ((lam - l0) * (l1 - l2) * u12) ((lam - l1) * (l2 - l0) * u02)
      ((lam - l2) * (l0 - l1) * u01) ((lam - l0) * (l1 - l3) * u13)
      ((lam - l1) * (l3 - l0) * u03) ((lam - l3) * (l0 - l1) * u01)
      ((lam - l2) * (lam - l3) * (l0 - l1) * u01)
      ((l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * u13)
      ((lam - l0) * (q1 * u01 - q3 * u03) * u13)
      ((lam - l0) * (q1 * u01 - q2 * u02) * u12)
      ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (-q3 * u13) * u13)
      ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (-q2 * u12) * u12)
      ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13)
      ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12)
      ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (-q1 * u01) * u01)
      ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01) * u01)
      ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01)
      ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (-q1 * u01) * u01)
      ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01) * u01)
      ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01)
      ((q0 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
        (-q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
        (q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 + (l2 - l0) * (-q3 * u13) * u02 * u13)
      ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
        (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
        (lam - l2) * (lam - l3) * (q0 * u01) * u01) = 0 := by
  dsimp only [dhLinear0]
  ring

private theorem dhCore0_tA
    (lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 t01 t11 t21 t31 : ℝ) :
    dhLinear0 lam l0 l1 l2 l3
      ((lam - l0) * (l1 - l2) * u12) ((lam - l1) * (l2 - l0) * u02)
      ((lam - l2) * (l0 - l1) * u01) ((lam - l0) * (l1 - l3) * u13)
      ((lam - l1) * (l3 - l0) * u03) ((lam - l3) * (l0 - l1) * u01)
      ((lam - l2) * (lam - l3) * (l0 - l1) * u01)
      ((l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * u13)
      ((lam - l0) * (l1 - l3) * t31) ((lam - l0) * (l1 - l2) * t21)
      0 0 0 0
      ((lam - l2) * (l0 - l1) * t01) ((lam - l2) * (l0 - l1) * t11)
      ((lam - l2) * (l0 - l1) * t31)
      ((lam - l3) * (l0 - l1) * t01) ((lam - l3) * (l0 - l1) * t11)
      ((lam - l3) * (l0 - l1) * t21)
      ((l0 - l1) * (l2 - l3) * t11 * u23 + (l1 - l2) * (l0 - l3) * u12 * t31 +
        (l2 - l0) * (l1 - l3) * t21 * u13)
      ((lam - l2) * (lam - l3) * (l0 - l1) * t11) = 0 := by
  dsimp only [dhLinear0]
  ring

private theorem dhCore0_tB
    (lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 t12 t13 t33 : ℝ) :
    dhLinear0 lam l0 l1 l2 l3
      ((lam - l0) * (l1 - l2) * u12) ((lam - l1) * (l2 - l0) * u02)
      ((lam - l2) * (l0 - l1) * u01) ((lam - l0) * (l1 - l3) * u13)
      ((lam - l1) * (l3 - l0) * u03) ((lam - l3) * (l0 - l1) * u01)
      ((lam - l2) * (lam - l3) * (l0 - l1) * u01)
      ((l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * u13)
      0 0
      ((lam - l0) * (l1 - l3) * t13) ((lam - l0) * (l1 - l2) * t12)
      ((lam - l0) * (l1 - l3) * t33) ((lam - l0) * (l1 - l2) * t33)
      0 0 0 0 0 0
      ((l0 - l1) * (l2 - l3) * u01 * t33 + (l1 - l2) * (l0 - l3) * t12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * t13)
      0 = 0 := by
  dsimp only [dhLinear0]
  ring

/-- Bilinear polynomial identity eliminating the zeroth Lax-bracket component `W * B_0` in
terms of the deformed general heavenly residual `H` and its `x^1`-derivative `dH1`. -/
theorem deformedHeavenly_bracket_poly0
    (lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 d0 d1 q0 q1 q2 q3
      t01 t21 t31 t33 t12 t13 t11 : ℝ) :
    let F00 := (lam - l0) * (l1 - l2) * u12
    let F01 := (lam - l1) * (l2 - l0) * u02
    let F02 := (lam - l2) * (l0 - l1) * u01
    let F10 := (lam - l0) * (l1 - l3) * u13
    let F11 := (lam - l1) * (l3 - l0) * u03
    let F13 := (lam - l3) * (l0 - l1) * u01
    let W := (lam - l2) * (lam - l3) * (l0 - l1) * u01
    let H := (l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
      (l2 - l0) * (l1 - l3) * u02 * u13
    let dH1 :=
      ((q0 * u01 - d1) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
        (l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33) +
      ((d1 - q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
        (l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
      ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 +
        (l2 - l0) * (d1 - q3 * u13) * u02 * u13 +
        (l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13)
    let dF0_0 :=
      (-d0) * (l1 - l2) * u12 + (lam - l0) * (q1 * u01 - q2 * u02) * u12 +
        (lam - l0) * (l1 - l2) * t21
    let dF0_1 :=
      (-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (d1 - q2 * u12) * u12 +
        (lam - l0) * (l1 - l2) * t12
    let dF0_3 :=
      (-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
        (lam - l0) * (l1 - l2) * t33
    let dF1_0 :=
      (-d0) * (l1 - l3) * u13 + (lam - l0) * (q1 * u01 - q3 * u03) * u13 +
        (lam - l0) * (l1 - l3) * t31
    let dF1_1 :=
      (-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (d1 - q3 * u13) * u13 +
        (lam - l0) * (l1 - l3) * t13
    let dF1_2 :=
      (-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
        (lam - l0) * (l1 - l3) * t33
    let dF02_0 :=
      (-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (d0 - q1 * u01) * u01 +
        (lam - l2) * (l0 - l1) * t01
    let dF02_1 :=
      (-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01 - d1) * u01 +
        (lam - l2) * (l0 - l1) * t11
    let dF02_3 :=
      (-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
        (lam - l2) * (l0 - l1) * t31
    let dF13_0 :=
      (-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (d0 - q1 * u01) * u01 +
        (lam - l3) * (l0 - l1) * t01
    let dF13_1 :=
      (-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01 - d1) * u01 +
        (lam - l3) * (l0 - l1) * t11
    let dF13_2 :=
      (-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
        (lam - l3) * (l0 - l1) * t21
    let B0 := (F00 * dF1_0 - F10 * dF0_0) + (F01 * dF1_1 - F11 * dF0_1) +
      F02 * dF1_2 - F13 * dF0_3
    let B2 := -F10 * dF02_0 - F11 * dF02_1 - F13 * dF02_3
    let B3 := F00 * dF13_0 + F01 * dF13_1 + F02 * dF13_2
    W * B0 - (lam - l3) * B2 * F00 - (lam - l2) * B3 * F10 =
      (lam - l0) * (lam - l1) * (W * dH1 -
        ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
          (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
          (lam - l2) * (lam - l3) * (q0 * u01 - d1) * u01 +
          (lam - l2) * (lam - l3) * (l0 - l1) * t11) * H) := by
  dsimp only
  apply sub_eq_zero.mp
  have hd := dhCore0_d lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 d0 d1
  have hq := dhCore0_q lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 q0 q1 q2 q3
  have htA := dhCore0_tA lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 t01 t11 t21 t31
  have htB := dhCore0_tB lam l0 l1 l2 l3 u01 u02 u03 u12 u13 u23 t12 t13 t33
  have hadd :=
    dhLinear0_add lam l0 l1 l2 l3
      ((lam - l0) * (l1 - l2) * u12) ((lam - l1) * (l2 - l0) * u02)
      ((lam - l2) * (l0 - l1) * u01) ((lam - l0) * (l1 - l3) * u13)
      ((lam - l1) * (l3 - l0) * u03) ((lam - l3) * (l0 - l1) * u01)
      ((lam - l2) * (lam - l3) * (l0 - l1) * u01)
      ((l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
        (l2 - l0) * (l1 - l3) * u02 * u13)
  have h01 := hadd
    ((-d0) * (l1 - l3) * u13) ((-d0) * (l1 - l2) * u12)
    ((lam - l0) * d1 * u13) ((lam - l0) * d1 * u12) 0 0
    ((lam - l2) * d0 * u01) ((lam - l2) * (-d1) * u01) 0
    ((lam - l3) * d0 * u01) ((lam - l3) * (-d1) * u01) 0
    ((-d1) * (l2 - l3) * u01 * u23 + d1 * (l0 - l3) * u12 * u03 + (l2 - l0) * d1 * u02 * u13)
    ((lam - l2) * (lam - l3) * (-d1) * u01)
    ((lam - l0) * (q1 * u01 - q3 * u03) * u13 + (lam - l0) * (l1 - l3) * t31)
    ((lam - l0) * (q1 * u01 - q2 * u02) * u12 + (lam - l0) * (l1 - l2) * t21)
    ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (-q3 * u13) * u13 +
      (lam - l0) * (l1 - l3) * t13)
    ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (-q2 * u12) * u12 +
      (lam - l0) * (l1 - l2) * t12)
    ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
      (lam - l0) * (l1 - l3) * t33)
    ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
      (lam - l0) * (l1 - l2) * t33)
    ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (-q1 * u01) * u01 +
      (lam - l2) * (l0 - l1) * t01)
    ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01) * u01 +
      (lam - l2) * (l0 - l1) * t11)
    ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
      (lam - l2) * (l0 - l1) * t31)
    ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (-q1 * u01) * u01 +
      (lam - l3) * (l0 - l1) * t01)
    ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01) * u01 +
      (lam - l3) * (l0 - l1) * t11)
    ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
      (lam - l3) * (l0 - l1) * t21)
    ((q0 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
      (l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33 +
      ((-q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
        (l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
      ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 + (l2 - l0) * (-q3 * u13) * u02 * u13 +
        (l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13))
    ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
      (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
      (lam - l2) * (lam - l3) * (q0 * u01) * u01 +
      (lam - l2) * (lam - l3) * (l0 - l1) * t11)
  have h23 := hadd
    ((lam - l0) * (q1 * u01 - q3 * u03) * u13)
    ((lam - l0) * (q1 * u01 - q2 * u02) * u12)
    ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (-q3 * u13) * u13)
    ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (-q2 * u12) * u12)
    ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13)
    ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12)
    ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (-q1 * u01) * u01)
    ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01) * u01)
    ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01)
    ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (-q1 * u01) * u01)
    ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01) * u01)
    ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01)
    ((q0 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
      (-q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
      (q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 + (l2 - l0) * (-q3 * u13) * u02 * u13)
    ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
      (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
      (lam - l2) * (lam - l3) * (q0 * u01) * u01)
    ((lam - l0) * (l1 - l3) * t31) ((lam - l0) * (l1 - l2) * t21)
    ((lam - l0) * (l1 - l3) * t13) ((lam - l0) * (l1 - l2) * t12)
    ((lam - l0) * (l1 - l3) * t33) ((lam - l0) * (l1 - l2) * t33)
    ((lam - l2) * (l0 - l1) * t01) ((lam - l2) * (l0 - l1) * t11)
    ((lam - l2) * (l0 - l1) * t31)
    ((lam - l3) * (l0 - l1) * t01) ((lam - l3) * (l0 - l1) * t11)
    ((lam - l3) * (l0 - l1) * t21)
    ((l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33 +
      ((l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
      ((l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13))
    ((lam - l2) * (lam - l3) * (l0 - l1) * t11)
  have h45 := hadd
    ((lam - l0) * (l1 - l3) * t31) ((lam - l0) * (l1 - l2) * t21) 0 0 0 0
    ((lam - l2) * (l0 - l1) * t01) ((lam - l2) * (l0 - l1) * t11)
    ((lam - l2) * (l0 - l1) * t31)
    ((lam - l3) * (l0 - l1) * t01) ((lam - l3) * (l0 - l1) * t11)
    ((lam - l3) * (l0 - l1) * t21)
    ((l0 - l1) * (l2 - l3) * t11 * u23 + (l1 - l2) * (l0 - l3) * u12 * t31 +
      (l2 - l0) * (l1 - l3) * t21 * u13)
    ((lam - l2) * (lam - l3) * (l0 - l1) * t11)
    0 0 ((lam - l0) * (l1 - l3) * t13) ((lam - l0) * (l1 - l2) * t12)
    ((lam - l0) * (l1 - l3) * t33) ((lam - l0) * (l1 - l2) * t33)
    0 0 0 0 0 0
    ((l0 - l1) * (l2 - l3) * u01 * t33 + (l1 - l2) * (l0 - l3) * t12 * u03 +
      (l2 - l0) * (l1 - l3) * u02 * t13)
    0
  have hsimp :
      dhLinear0 lam l0 l1 l2 l3
        ((lam - l0) * (l1 - l2) * u12) ((lam - l1) * (l2 - l0) * u02)
        ((lam - l2) * (l0 - l1) * u01) ((lam - l0) * (l1 - l3) * u13)
        ((lam - l1) * (l3 - l0) * u03) ((lam - l3) * (l0 - l1) * u01)
        ((lam - l2) * (lam - l3) * (l0 - l1) * u01)
        ((l0 - l1) * (l2 - l3) * u01 * u23 + (l1 - l2) * (l0 - l3) * u12 * u03 +
          (l2 - l0) * (l1 - l3) * u02 * u13)
        ((-d0) * (l1 - l3) * u13 + (lam - l0) * (q1 * u01 - q3 * u03) * u13 +
          (lam - l0) * (l1 - l3) * t31)
        ((-d0) * (l1 - l2) * u12 + (lam - l0) * (q1 * u01 - q2 * u02) * u12 +
          (lam - l0) * (l1 - l2) * t21)
        ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (d1 - q3 * u13) * u13 +
          (lam - l0) * (l1 - l3) * t13)
        ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (d1 - q2 * u12) * u12 +
          (lam - l0) * (l1 - l2) * t12)
        ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
          (lam - l0) * (l1 - l3) * t33)
        ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
          (lam - l0) * (l1 - l2) * t33)
        ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (d0 - q1 * u01) * u01 +
          (lam - l2) * (l0 - l1) * t01)
        ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01 - d1) * u01 +
          (lam - l2) * (l0 - l1) * t11)
        ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
          (lam - l2) * (l0 - l1) * t31)
        ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (d0 - q1 * u01) * u01 +
          (lam - l3) * (l0 - l1) * t01)
        ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01 - d1) * u01 +
          (lam - l3) * (l0 - l1) * t11)
        ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
          (lam - l3) * (l0 - l1) * t21)
        (((q0 * u01 - d1) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
          (l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33) +
        ((d1 - q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
          (l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
        ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 +
          (l2 - l0) * (d1 - q3 * u13) * u02 * u13 +
          (l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13))
        ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
          (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
          (lam - l2) * (lam - l3) * (q0 * u01 - d1) * u01 +
          (lam - l2) * (lam - l3) * (l0 - l1) * t11) = 0 := by
    rw [show ((-d0) * (l1 - l3) * u13 + (lam - l0) * (q1 * u01 - q3 * u03) * u13 +
        (lam - l0) * (l1 - l3) * t31) =
        ((-d0) * (l1 - l3) * u13) +
          ((lam - l0) * (q1 * u01 - q3 * u03) * u13 + (lam - l0) * (l1 - l3) * t31) by ring,
      show ((-d0) * (l1 - l2) * u12 + (lam - l0) * (q1 * u01 - q2 * u02) * u12 +
        (lam - l0) * (l1 - l2) * t21) =
        ((-d0) * (l1 - l2) * u12) +
          ((lam - l0) * (q1 * u01 - q2 * u02) * u12 + (lam - l0) * (l1 - l2) * t21) by ring,
      show ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (d1 - q3 * u13) * u13 +
        (lam - l0) * (l1 - l3) * t13) =
        ((lam - l0) * d1 * u13) +
          ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (-q3 * u13) * u13 +
            (lam - l0) * (l1 - l3) * t13) by ring,
      show ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (d1 - q2 * u12) * u12 +
        (lam - l0) * (l1 - l2) * t12) =
        ((lam - l0) * d1 * u12) +
          ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (-q2 * u12) * u12 +
            (lam - l0) * (l1 - l2) * t12) by ring,
      show ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
        (lam - l0) * (l1 - l3) * t33) =
        0 + ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
          (lam - l0) * (l1 - l3) * t33) by ring,
      show ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
        (lam - l0) * (l1 - l2) * t33) =
        0 + ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
          (lam - l0) * (l1 - l2) * t33) by ring,
      show ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (d0 - q1 * u01) * u01 +
        (lam - l2) * (l0 - l1) * t01) =
        ((lam - l2) * d0 * u01) +
          ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (-q1 * u01) * u01 +
            (lam - l2) * (l0 - l1) * t01) by ring,
      show ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01 - d1) * u01 +
        (lam - l2) * (l0 - l1) * t11) =
        ((lam - l2) * (-d1) * u01) +
          ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01) * u01 +
            (lam - l2) * (l0 - l1) * t11) by ring,
      show ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
        (lam - l2) * (l0 - l1) * t31) =
        0 + ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
          (lam - l2) * (l0 - l1) * t31) by ring,
      show ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (d0 - q1 * u01) * u01 +
        (lam - l3) * (l0 - l1) * t01) =
        ((lam - l3) * d0 * u01) +
          ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (-q1 * u01) * u01 +
            (lam - l3) * (l0 - l1) * t01) by ring,
      show ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01 - d1) * u01 +
        (lam - l3) * (l0 - l1) * t11) =
        ((lam - l3) * (-d1) * u01) +
          ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01) * u01 +
            (lam - l3) * (l0 - l1) * t11) by ring,
      show ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
        (lam - l3) * (l0 - l1) * t21) =
        0 + ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
          (lam - l3) * (l0 - l1) * t21) by ring,
      show (((q0 * u01 - d1) * (l2 - l3) * u01 * u23 +
          (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
          (l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33) +
        ((d1 - q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
          (l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
        ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 +
          (l2 - l0) * (d1 - q3 * u13) * u02 * u13 +
          (l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13)) =
        ((-d1) * (l2 - l3) * u01 * u23 + d1 * (l0 - l3) * u12 * u03 +
          (l2 - l0) * d1 * u02 * u13) +
        ((q0 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
          (l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33 +
          ((-q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
            (l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
          ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 + (l2 - l0) * (-q3 * u13) * u02 * u13 +
            (l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13)) by ring,
      show ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
          (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
          (lam - l2) * (lam - l3) * (q0 * u01 - d1) * u01 +
          (lam - l2) * (lam - l3) * (l0 - l1) * t11) =
        ((lam - l2) * (lam - l3) * (-d1) * u01) +
        ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
          (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
          (lam - l2) * (lam - l3) * (q0 * u01) * u01 +
          (lam - l2) * (lam - l3) * (l0 - l1) * t11) by ring]
    rw [h01, hd, zero_add]
    rw [show ((lam - l0) * (q1 * u01 - q3 * u03) * u13 + (lam - l0) * (l1 - l3) * t31) =
        ((lam - l0) * (q1 * u01 - q3 * u03) * u13) + ((lam - l0) * (l1 - l3) * t31) by rfl,
      show ((lam - l0) * (q1 * u01 - q2 * u02) * u12 + (lam - l0) * (l1 - l2) * t21) =
        ((lam - l0) * (q1 * u01 - q2 * u02) * u12) + ((lam - l0) * (l1 - l2) * t21) by rfl,
      show ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (-q3 * u13) * u13 +
        (lam - l0) * (l1 - l3) * t13) =
        ((-q0 * u01) * (l1 - l3) * u13 + (lam - l0) * (-q3 * u13) * u13) +
          ((lam - l0) * (l1 - l3) * t13) by rfl,
      show ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (-q2 * u12) * u12 +
        (lam - l0) * (l1 - l2) * t12) =
        ((-q0 * u01) * (l1 - l2) * u12 + (lam - l0) * (-q2 * u12) * u12) +
          ((lam - l0) * (l1 - l2) * t12) by rfl,
      show ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13 +
        (lam - l0) * (l1 - l3) * t33) =
        ((-q0 * u02) * (l1 - l3) * u13 + (lam - l0) * (q1 * u12 - q3 * u23) * u13) +
          ((lam - l0) * (l1 - l3) * t33) by rfl,
      show ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12 +
        (lam - l0) * (l1 - l2) * t33) =
        ((-q0 * u03) * (l1 - l2) * u12 + (lam - l0) * (q1 * u13 - q2 * u23) * u12) +
          ((lam - l0) * (l1 - l2) * t33) by rfl,
      show ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (-q1 * u01) * u01 +
        (lam - l2) * (l0 - l1) * t01) =
        ((-q2 * u02) * (l0 - l1) * u01 + (lam - l2) * (-q1 * u01) * u01) +
          ((lam - l2) * (l0 - l1) * t01) by rfl,
      show ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01) * u01 +
        (lam - l2) * (l0 - l1) * t11) =
        ((-q2 * u12) * (l0 - l1) * u01 + (lam - l2) * (q0 * u01) * u01) +
          ((lam - l2) * (l0 - l1) * t11) by rfl,
      show ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01 +
        (lam - l2) * (l0 - l1) * t31) =
        ((-q2 * u23) * (l0 - l1) * u01 + (lam - l2) * (q0 * u03 - q1 * u13) * u01) +
          ((lam - l2) * (l0 - l1) * t31) by rfl,
      show ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (-q1 * u01) * u01 +
        (lam - l3) * (l0 - l1) * t01) =
        ((-q3 * u03) * (l0 - l1) * u01 + (lam - l3) * (-q1 * u01) * u01) +
          ((lam - l3) * (l0 - l1) * t01) by rfl,
      show ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01) * u01 +
        (lam - l3) * (l0 - l1) * t11) =
        ((-q3 * u13) * (l0 - l1) * u01 + (lam - l3) * (q0 * u01) * u01) +
          ((lam - l3) * (l0 - l1) * t11) by rfl,
      show ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01 +
        (lam - l3) * (l0 - l1) * t21) =
        ((-q3 * u23) * (l0 - l1) * u01 + (lam - l3) * (q0 * u02 - q1 * u12) * u01) +
          ((lam - l3) * (l0 - l1) * t21) by rfl,
      show ((q0 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
          (l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33 +
          ((-q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
            (l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
          ((q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 + (l2 - l0) * (-q3 * u13) * u02 * u13 +
            (l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13)) =
        ((q0 * u01) * (l2 - l3) * u01 * u23 + (l0 - l1) * (q2 * u12 - q3 * u13) * u01 * u23 +
          (-q2 * u12) * (l0 - l3) * u12 * u03 + (l1 - l2) * (q0 * u01 - q3 * u13) * u12 * u03 +
          (q2 * u12 - q0 * u01) * (l1 - l3) * u02 * u13 + (l2 - l0) * (-q3 * u13) * u02 * u13) +
        ((l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33 +
          ((l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
          ((l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13)) by ring,
      show ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
          (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
          (lam - l2) * (lam - l3) * (q0 * u01) * u01 +
          (lam - l2) * (lam - l3) * (l0 - l1) * t11) =
        ((-q2 * u12) * (lam - l3) * (l0 - l1) * u01 +
          (lam - l2) * (-q3 * u13) * (l0 - l1) * u01 +
          (lam - l2) * (lam - l3) * (q0 * u01) * u01) +
        ((lam - l2) * (lam - l3) * (l0 - l1) * t11) by rfl]
    rw [h23, hq, zero_add]
    rw [show ((lam - l0) * (l1 - l3) * t13) = 0 + ((lam - l0) * (l1 - l3) * t13) by ring,
      show ((lam - l0) * (l1 - l2) * t12) = 0 + ((lam - l0) * (l1 - l2) * t12) by ring,
      show ((lam - l0) * (l1 - l3) * t33) = 0 + ((lam - l0) * (l1 - l3) * t33) by ring,
      show ((lam - l0) * (l1 - l2) * t33) = 0 + ((lam - l0) * (l1 - l2) * t33) by ring,
      show ((lam - l0) * (l1 - l3) * t31) = ((lam - l0) * (l1 - l3) * t31) + 0 by ring,
      show ((lam - l0) * (l1 - l2) * t21) = ((lam - l0) * (l1 - l2) * t21) + 0 by ring,
      show ((lam - l2) * (l0 - l1) * t01) = ((lam - l2) * (l0 - l1) * t01) + 0 by ring,
      show ((lam - l2) * (l0 - l1) * t11) = ((lam - l2) * (l0 - l1) * t11) + 0 by ring,
      show ((lam - l2) * (l0 - l1) * t31) = ((lam - l2) * (l0 - l1) * t31) + 0 by ring,
      show ((lam - l3) * (l0 - l1) * t01) = ((lam - l3) * (l0 - l1) * t01) + 0 by ring,
      show ((lam - l3) * (l0 - l1) * t11) = ((lam - l3) * (l0 - l1) * t11) + 0 by ring,
      show ((lam - l3) * (l0 - l1) * t21) = ((lam - l3) * (l0 - l1) * t21) + 0 by ring,
      show ((l0 - l1) * (l2 - l3) * t11 * u23 + (l0 - l1) * (l2 - l3) * u01 * t33 +
        ((l1 - l2) * (l0 - l3) * t12 * u03 + (l1 - l2) * (l0 - l3) * u12 * t31) +
        ((l2 - l0) * (l1 - l3) * t21 * u13 + (l2 - l0) * (l1 - l3) * u02 * t13)) =
        ((l0 - l1) * (l2 - l3) * t11 * u23 + (l1 - l2) * (l0 - l3) * u12 * t31 +
          (l2 - l0) * (l1 - l3) * t21 * u13) +
        ((l0 - l1) * (l2 - l3) * u01 * t33 + (l1 - l2) * (l0 - l3) * t12 * u03 +
          (l2 - l0) * (l1 - l3) * u02 * t13) by ring,
      show ((lam - l2) * (lam - l3) * (l0 - l1) * t11) =
        ((lam - l2) * (lam - l3) * (l0 - l1) * t11) + 0 by ring]
    rw [h45, htA, htB, add_zero]
  simpa only [dhLinear0] using hsimp

end Papers.arxiv_2212_11013
