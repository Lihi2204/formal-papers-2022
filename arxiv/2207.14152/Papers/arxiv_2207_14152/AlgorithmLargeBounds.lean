module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asha Barua, Angelina Chavera, Ivan
   Djordjevic, Valerie Manzano, Sergio Soto Quintero, Mrinal Kanti Roychowdhury, Hilda Tejeda,
   "Quantization for the mixtures of overlap probability distributions", arXiv:2207.14152v2,
   https://arxiv.org/abs/2207.14152. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_14152.AlgorithmSmallBounds

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Large-`n` (`400 ≤ n`) Derivative Estimates and `aSeq n ≤ kStar n < (8*n + 13)/26`

This module proves uniform lower and upper bounds on the `v1Cost` minimizer `kStar n` for all
$n \ge 400$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Explicit
telescoping bounds on `harmonicSqSumQ` and 1D mean-value estimates on `v1Cost` yield
`inV1Locus n (aSeq n)` and `aSeq n ≤ kStar n`, while a positive bivariate cone decomposition of the
1D derivative numerator on `8 * Y ≤ 5 * X ≤ 21 / 2 * Y` establishes `26 * kStar n < 8 * n + 13`.

## Main declarations

- `qNi`, `qNi_pos`, `hasDerivAt_v1Irr_sqrt`: 1D calculus derivatives of the rational and
  irrational parts of `v1Cost`.
- `aSeq_large_interval_bounds`, `aSeq_le_kStar_large`: harmonic starting estimates and lower bound
  `aSeq n ≤ kStar n` for all `400 ≤ n`.
- `kStar_upper_large`: strict upper bound `26 * kStar n < 8 * n + 13` for all `400 ≤ n`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4, Subsection 4.9 (`Algorithm`, `(i)–(iv)`, lines 894–908): large-`n` admissibility
    and minimizer localization.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace Papers.arxiv_2207_14152

private lemma v1RatXY_eq (X Y : ℝ) :
    v1RatXY X Y =
      (X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
          4 * Y ^ 4 + 27 * Y ^ 2) /
        (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1IrrXY_eq (X Y : ℝ) :
    v1IrrXY X Y =
      X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) /
        (48 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2) := rfl

private lemma v1Cost_eq (n k : ℕ) :
    v1Cost n k =
      let X : ℝ := 2 * (k : ℝ) + 1
      let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
      v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := rfl

/-! ### Continuous `v1` Coordinates, Derivatives, and Cone Polynomials -/

private noncomputable def nr4 (X Y : ℝ) : ℝ :=
  X ^ 6 * Y ^ 3 + 6 * X ^ 6 * Y - 3 * X ^ 4 * Y ^ 3 + 72 * X ^ 4 * Y -
    4 * X ^ 3 * Y ^ 6 + 30 * X ^ 3 * Y ^ 4 - 90 * X ^ 3 * Y ^ 2 + 108 * X ^ 3 -
    9 * X ^ 2 * Y ^ 3 + 162 * X ^ 2 * Y + 12 * X * Y ^ 6 - 90 * X * Y ^ 4 +
    162 * X * Y ^ 2 + 27 * Y ^ 3

private noncomputable def nrP9 (u v : ℝ) : ℝ :=
  38405509824 * u ^ 9 + 320149389696 * u ^ 8 * v + 1170126797904 * u ^ 7 * v ^ 2 +
    2451816939056 * u ^ 6 * v ^ 3 + 3227459126004 * u ^ 5 * v ^ 4 +
    2743115042424 * u ^ 4 * v ^ 5 + 1482072746271 * u ^ 3 * v ^ 6 +
    475943356629 * u ^ 2 * v ^ 7 + 76392592281 * u * v ^ 8 + 3432044479 * v ^ 9

private noncomputable def nrP7 (u v : ℝ) : ℝ :=
  2557429621056 * u ^ 7 + 18567419939712 * u ^ 6 * v + 57780619392096 * u ^ 5 * v ^ 2 +
    99908104211760 * u ^ 4 * v ^ 3 + 103664888320860 * u ^ 3 * v ^ 4 +
    64546964884476 * u ^ 2 * v ^ 5 + 22331097077562 * u * v ^ 6 + 3311545375626 * v ^ 7

private noncomputable def nrP5 (u v : ℝ) : ℝ :=
  1550461320000 * u ^ 5 + 7399825200000 * u ^ 4 * v + 14010679350000 * u ^ 3 * v ^ 2 +
    13132446300000 * u ^ 2 * v ^ 3 + 6079736250000 * u * v ^ 4 + 1108605420000 * v ^ 5

private noncomputable def nrP3 (u v : ℝ) : ℝ :=
  15183099000000 * u ^ 3 + 47660562000000 * u ^ 2 * v + 49872064500000 * u * v ^ 2 +
    17396289000000 * v ^ 3

private noncomputable def nrC97 (u v : ℝ) : ℝ :=
  861566541418944 * u ^ 9 + 7179678988978176 * u ^ 8 * v +
    26230380063947424 * u ^ 7 * v ^ 2 + 54931844365824336 * u ^ 6 * v ^ 3 +
    72256568618953524 * u ^ 5 * v ^ 4 + 61348303608802044 * u ^ 4 * v ^ 5 +
    33091546875930126 * u ^ 3 * v ^ 6 + 10596204819737274 * u ^ 2 * v ^ 7 +
    1689879138493686 * u * v ^ 8 + 73909455401874 * v ^ 9

private noncomputable def nrC53 (u v : ℝ) : ℝ :=
  34870196601000000 * u ^ 5 + 166418040240000000 * u ^ 4 * v +
    315079909087500000 * u ^ 3 * v ^ 2 + 295315240770000000 * u ^ 2 * v ^ 3 +
    136709400982500000 * u * v ^ 4 + 24926225661000000 * v ^ 5

private lemma nr4_neg_of_cone {X Y : ℝ} (hlo : 74 * Y ≤ 50 * X) (hhi : 50 * X ≤ 79 * Y)
    (hY : 150 ≤ Y) : nr4 X Y < 0 := by
  let u : ℝ := (79 * Y - 50 * X) / 5
  let v : ℝ := (50 * X - 74 * Y) / 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hYuv : Y = u + v := by dsimp only [u, v]; ring
  have hXuv : X = (74 * u + 79 * v) / 50 := by dsimp only [u, v]; ring
  have huv_pos : 0 < u + v := by linarith
  have hC97_pos : 0 < nrC97 u v := by
    rw [nrC97]
    rcases lt_or_ge 0 u with hu_p | _
    · positivity
    · have hv_p : 0 < v := by linarith
      positivity
  have hC53_pos : 0 < nrC53 u v := by
    rw [nrC53]
    rcases lt_or_ge 0 u with hu_p | _
    · positivity
    · have hv_p : 0 < v := by linarith
      positivity
  have hP7_nn : 0 ≤ nrP7 u v := by rw [nrP7]; positivity
  have hP3_nn : 0 ≤ nrP3 u v := by rw [nrP3]; positivity
  have hid97 : 22500 * nrP9 u v - (u + v) ^ 2 * nrP7 u v = nrC97 u v := by
    rw [nrP9, nrP7, nrC97]; ring
  have hid53 : 22500 * nrP5 u v - (u + v) ^ 2 * nrP3 u v = nrC53 u v := by
    rw [nrP5, nrP3, nrC53]; ring
  have h225 : (22500 : ℝ) ≤ (u + v) ^ 2 := by nlinarith
  have h97 : nrP7 u v < nrP9 u v := by nlinarith
  have h53 : nrP3 u v < nrP5 u v := by nlinarith
  have hid4 : -((50 : ℝ) ^ 6) * nr4 ((74 * u + 79 * v) / 50) (u + v) =
      nrP9 u v - nrP7 u v + nrP5 u v - nrP3 u v := by
    rw [nr4, nrP9, nrP7, nrP5, nrP3]; ring
  rw [hXuv, hYuv]
  linarith

/-- Polynomial numerator factor `qNi X Y` in the derivative of the irrational part of `v1Cost`. -/
@[expose] noncomputable def qNi (X Y : ℝ) : ℝ :=
  3 * X ^ 5 * Y ^ 2 + 2 * X ^ 5 + 14 * X ^ 3 * Y ^ 2 + 18 * X ^ 3 +
    6 * X ^ 2 * Y ^ 5 - 35 * X ^ 2 * Y ^ 3 + 54 * X ^ 2 * Y +
    27 * X * Y ^ 2 - 2 * Y ^ 5 + 9 * Y ^ 3

/-- Definitional equation for `qNi`. -/
theorem qNi_def (X Y : ℝ) :
    qNi X Y =
      3 * X ^ 5 * Y ^ 2 + 2 * X ^ 5 + 14 * X ^ 3 * Y ^ 2 + 18 * X ^ 3 +
        6 * X ^ 2 * Y ^ 5 - 35 * X ^ 2 * Y ^ 3 + 54 * X ^ 2 * Y +
        27 * X * Y ^ 2 - 2 * Y ^ 5 + 9 * Y ^ 3 :=
  rfl

/-- Positivity of `qNi X Y` whenever `0 < X`, `4 ≤ Y`, and `2 * Y ^ 2 < X ^ 2`. -/
theorem qNi_pos {X Y : ℝ} (hX : 0 < X) (hY : 4 ≤ Y) (hXY : 2 * Y ^ 2 < X ^ 2) :
    0 < qNi X Y := by
  have hYp : 0 < Y := by linarith
  have hYX : Y < X := by nlinarith
  have hX3Y3 : 0 < X ^ 3 - Y ^ 3 := by nlinarith
  have h6Y : 0 < 6 * Y ^ 2 - 35 := by nlinarith
  have hid : qNi X Y = 3 * X ^ 5 * Y ^ 2 + 2 * X ^ 5 + 12 * X ^ 3 * Y ^ 2 +
      2 * Y ^ 2 * (X ^ 3 - Y ^ 3) + 18 * X ^ 3 + X ^ 2 * Y ^ 3 * (6 * Y ^ 2 - 35) +
      54 * X ^ 2 * Y + 27 * X * Y ^ 2 + 9 * Y ^ 3 := by
    rw [qNi_def]; ring
  rw [hid]
  positivity

private lemma hasDerivAt_v1Rat (n : ℕ) (t : ℝ)
    (hden : (2 * t + 1) ^ 2 * ((n : ℝ) - 2 * t - 1) ^ 2 -
      2 * (2 * t + 1) ^ 2 + ((n : ℝ) - 2 * t - 1) ^ 2 ≠ 0) :
    let X := 2 * t + 1
    let Y := (n : ℝ) - 2 * t - 1
    HasDerivAt (fun s : ℝ ↦ v1RatXY (2 * s + 1) ((n : ℝ) - 2 * s - 1))
      (nr4 X Y / (24 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3)) t := by
  intro X Y
  let Xf : ℝ → ℝ := fun s ↦ 2 * s + 1
  let Yf : ℝ → ℝ := fun s ↦ (n : ℝ) - 2 * s - 1
  have hX : HasDerivAt Xf 2 t := by
    have h := ((hasDerivAt_id t).const_mul 2).add_const (1 : ℝ)
    exact h.congr_deriv (by simp)
  have hY : HasDerivAt Yf (-2) t := by
    have h := ((hasDerivAt_const t (n : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).sub_const (1 : ℝ)
    exact h.congr_deriv (by simp)
  have hX2 : HasDerivAt (fun s ↦ Xf s ^ 2) (4 * X) t := by
    have hraw := hX.pow 2
    change HasDerivAt (fun s ↦ Xf s ^ 2) _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [X, Xf]; ring)
  have hX4 : HasDerivAt (fun s ↦ Xf s ^ 4) (8 * X ^ 3) t := by
    have hraw := hX.pow 4
    change HasDerivAt (fun s ↦ Xf s ^ 4) _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [X, Xf]; ring)
  have hY2 : HasDerivAt (fun s ↦ Yf s ^ 2) (-4 * Y) t := by
    have hraw := hY.pow 2
    change HasDerivAt (fun s ↦ Yf s ^ 2) _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [Y, Yf]; ring)
  have hY4 : HasDerivAt (fun s ↦ Yf s ^ 4) (-8 * Y ^ 3) t := by
    have hraw := hY.pow 4
    change HasDerivAt (fun s ↦ Yf s ^ 4) _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [Y, Yf]; ring)
  let N : ℝ → ℝ := fun s ↦
    Xf s ^ 4 * Yf s ^ 2 + 2 * Xf s ^ 4 + 4 * Xf s ^ 2 * Yf s ^ 4 -
      20 * Xf s ^ 2 * Yf s ^ 2 + 54 * Xf s ^ 2 - 4 * Yf s ^ 4 + 27 * Yf s ^ 2
  let dBase : ℝ → ℝ := fun s ↦ Xf s ^ 2 * Yf s ^ 2 - 2 * Xf s ^ 2 + Yf s ^ 2
  let D : ℝ → ℝ := fun s ↦ 96 * dBase s ^ 2
  have hN : HasDerivAt N
      ((8 * X ^ 3 * Y ^ 2 + X ^ 4 * (-4 * Y) + 16 * X ^ 3) +
        (16 * X * Y ^ 4 + 4 * X ^ 2 * (-8 * Y ^ 3)) -
        (80 * X * Y ^ 2 + 20 * X ^ 2 * (-4 * Y)) + 54 * (4 * X) -
        4 * (-8 * Y ^ 3) + 27 * (-4 * Y)) t := by
    have hraw := (((((hX4.mul hY2).add (hX4.const_mul 2)).add
      ((hX2.const_mul 4).mul hY4)).sub ((hX2.const_mul 20).mul hY2)).add
      (hX2.const_mul 54)).sub (hY4.const_mul 4) |>.add (hY2.const_mul 27)
    change HasDerivAt N _ t at hraw
    refine hraw.congr_deriv ?_
    dsimp only [X, Y, Xf, Yf]
    ring
  have hd_base : HasDerivAt dBase
      (4 * X * Y ^ 2 + X ^ 2 * (-4 * Y) - 8 * X - 4 * Y) t := by
    have hraw := ((hX2.mul hY2).sub (hX2.const_mul 2)).add hY2
    change HasDerivAt dBase _ t at hraw
    refine hraw.congr_deriv ?_
    dsimp only [X, Y, Xf, Yf]
    ring
  have hD : HasDerivAt D
      (192 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) *
        (4 * X * Y ^ 2 + X ^ 2 * (-4 * Y) - 8 * X - 4 * Y)) t := by
    have hraw := (hd_base.pow 2).const_mul (96 : ℝ)
    change HasDerivAt D _ t at hraw
    refine hraw.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    dsimp only [X, Y, dBase, Xf, Yf]
    ring
  have hD_ne : D t ≠ 0 := by
    dsimp only [D, dBase, Xf, Yf]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)
  have heq : (fun s : ℝ ↦ v1RatXY (2 * s + 1) ((n : ℝ) - 2 * s - 1)) = fun s ↦ N s / D s := by
    ext s; rw [v1RatXY_eq]
  rw [heq]
  refine (hN.div hD hD_ne).congr_deriv ?_
  let d : ℝ := X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2
  have hd_ne : d ≠ 0 := hden
  change _ / (96 * d ^ 2) ^ 2 = nr4 X Y / (24 * d ^ 3)
  have hN_eq : N t =
      X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 +
        54 * X ^ 2 - 4 * Y ^ 4 + 27 * Y ^ 2 := rfl
  have hD_eq : D t = 96 * d ^ 2 := rfl
  rw [hN_eq, hD_eq, nr4]
  field_simp [hd_ne]
  ring

/-- Derivative of the irrational part of `v1Cost n t` along `t : ℝ`. -/
theorem hasDerivAt_v1Irr_sqrt (n : ℕ) (t : ℝ)
    (hden : (2 * t + 1) ^ 2 * ((n : ℝ) - 2 * t - 1) ^ 2 -
      2 * (2 * t + 1) ^ 2 + ((n : ℝ) - 2 * t - 1) ^ 2 ≠ 0)
    (hS : 0 < 2 * ((2 * t + 1) ^ 2 - 2 * ((n : ℝ) - 2 * t - 1) ^ 2 + 9)) :
    let X := 2 * t + 1
    let Y := (n : ℝ) - 2 * t - 1
    let S := 2 * (X ^ 2 - 2 * Y ^ 2 + 9)
    HasDerivAt
      (fun s : ℝ ↦ v1IrrXY (2 * s + 1) ((n : ℝ) - 2 * s - 1) *
        Real.sqrt (2 * ((2 * s + 1) ^ 2 - 2 * ((n : ℝ) - 2 * s - 1) ^ 2 + 9)))
      ((X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y /
        (12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 * Real.sqrt S)) t := by
  intro X Y S
  let Xf : ℝ → ℝ := fun s ↦ 2 * s + 1
  let Yf : ℝ → ℝ := fun s ↦ (n : ℝ) - 2 * s - 1
  have hX : HasDerivAt Xf 2 t := by
    have h := ((hasDerivAt_id t).const_mul 2).add_const (1 : ℝ)
    exact h.congr_deriv (by simp)
  have hY : HasDerivAt Yf (-2) t := by
    have h := ((hasDerivAt_const t (n : ℝ)).sub ((hasDerivAt_id t).const_mul 2)).sub_const (1 : ℝ)
    exact h.congr_deriv (by simp)
  have hX2 : HasDerivAt (fun s ↦ Xf s ^ 2) (4 * X) t := by
    have hraw := hX.pow 2
    change HasDerivAt (fun s ↦ Xf s ^ 2) _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [X, Xf]; ring)
  have hY2 : HasDerivAt (fun s ↦ Yf s ^ 2) (-4 * Y) t := by
    have hraw := hY.pow 2
    change HasDerivAt (fun s ↦ Yf s ^ 2) _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; dsimp only [Y, Yf]; ring)
  let Q : ℝ → ℝ := fun s ↦ Xf s ^ 2 - 2 * Yf s ^ 2 + 9
  have hQ : HasDerivAt Q (4 * X + 8 * Y) t := by
    have hraw := (hX2.sub (hY2.const_mul 2)).add_const (9 : ℝ)
    change HasDerivAt Q _ t at hraw
    refine hraw.congr_deriv ?_
    ring
  let N : ℝ → ℝ := fun s ↦ Xf s * Yf s * Q s
  have hN : HasDerivAt N
      ((2 * Y - 2 * X) * (X ^ 2 - 2 * Y ^ 2 + 9) + X * Y * (4 * X + 8 * Y)) t := by
    have hraw := (hX.mul hY).mul hQ
    change HasDerivAt N _ t at hraw
    refine hraw.congr_deriv ?_
    simp only [Pi.mul_apply]
    dsimp only [Q, X, Y, Xf, Yf]
    ring
  let dBase : ℝ → ℝ := fun s ↦ Xf s ^ 2 * Yf s ^ 2 - 2 * Xf s ^ 2 + Yf s ^ 2
  let D : ℝ → ℝ := fun s ↦ 48 * dBase s ^ 2
  have hd_base : HasDerivAt dBase
      (4 * X * Y ^ 2 + X ^ 2 * (-4 * Y) - 8 * X - 4 * Y) t := by
    have hraw := ((hX2.mul hY2).sub (hX2.const_mul 2)).add hY2
    change HasDerivAt dBase _ t at hraw
    refine hraw.congr_deriv ?_
    dsimp only [X, Y, Xf, Yf]
    ring
  have hD : HasDerivAt D
      (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) *
        (4 * X * Y ^ 2 + X ^ 2 * (-4 * Y) - 8 * X - 4 * Y)) t := by
    have hraw := (hd_base.pow 2).const_mul (48 : ℝ)
    change HasDerivAt D _ t at hraw
    refine hraw.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]
    dsimp only [X, Y, dBase, Xf, Yf]
    ring
  have hD_ne : D t ≠ 0 := by
    dsimp only [D, dBase, Xf, Yf]
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hden)
  have hb_deriv := hN.div hD hD_ne
  have hS_deriv : HasDerivAt (fun s ↦ 2 * Q s) (8 * X + 16 * Y) t := by
    exact (hQ.const_mul 2).congr_deriv (by ring)
  have hsqrt := hS_deriv.sqrt hS.ne'
  have hprod := hb_deriv.mul hsqrt
  have heq : (fun s : ℝ ↦ v1IrrXY (2 * s + 1) ((n : ℝ) - 2 * s - 1) *
        Real.sqrt (2 * ((2 * s + 1) ^ 2 - 2 * ((n : ℝ) - 2 * s - 1) ^ 2 + 9))) =
      fun s ↦ (N s / D s) * Real.sqrt (2 * Q s) := by
    ext s; rw [v1IrrXY_eq]
  rw [heq]
  refine hprod.congr_deriv ?_
  let d : ℝ := X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2
  have hd_ne : d ≠ 0 := hden
  have hsq_ne : Real.sqrt S ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  have hN_eq : N t = X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) := rfl
  have hD_eq : D t = 48 * d ^ 2 := rfl
  have hQ_eq : 2 * Q t = S := rfl
  have hND_eq : (N / D) t = N t / D t := rfl
  rw [hND_eq, hN_eq, hD_eq, hQ_eq]
  change _ = (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y / (12 * d ^ 3 * Real.sqrt S)
  field_simp [hd_ne, hsq_ne]
  rw [Real.sq_sqrt hS.le, qNi_def]
  ring

/-! ### Large-`n` (`400 ≤ n`) Harmonic Bounds and `aSeq n ≤ kStar n` -/

private lemma harmonic_tail_le (d : ℕ) :
    ∑ k ∈ Finset.Icc 201 (200 + d), (1 : ℚ) / (k : ℚ) ^ 2 ≤
      1 / 200 - 1 / ((200 + d : ℕ) : ℚ) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 200 + (d + 1) = (200 + d) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    have hd0 : (0 : ℚ) ≤ d := Nat.cast_nonneg d
    have h1 : (0 : ℚ) < 200 + (d : ℚ) := by positivity
    have h2 : (0 : ℚ) < 200 + (d : ℚ) + 1 := by positivity
    have hstep : 1 / ((200 + d + 1 : ℕ) : ℚ) ^ 2 ≤
        1 / ((200 + d : ℕ) : ℚ) - 1 / ((200 + d + 1 : ℕ) : ℚ) := by
      push_cast
      rw [show 1 / (200 + (d : ℚ)) - 1 / (200 + (d : ℚ) + 1) =
          1 / ((200 + (d : ℚ)) * (200 + (d : ℚ) + 1)) by field_simp [h1.ne', h2.ne']; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    push_cast at ih hstep ⊢
    linarith

private lemma harmonicSqSumQ_large_bounds {N : ℕ} (hN : 200 ≤ N) :
    (163994 : ℚ) / 100000 ≤ harmonicSqSumQ N ∧
      harmonicSqSumQ N ≤ 164495 / 100000 := by
  have hu : Finset.Icc 1 200 ∪ Finset.Icc 201 N = Finset.Icc 1 N := by
    ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hd : Disjoint (Finset.Icc 1 200) (Finset.Icc 201 N) :=
    Finset.disjoint_left.mpr fun k h1 h2 ↦ by simp only [Finset.mem_Icc] at h1 h2; omega
  have hsplit : harmonicSqSumQ N =
      harmonicSqSumQ 200 + ∑ k ∈ Finset.Icc 201 N, (1 : ℚ) / (k : ℚ) ^ 2 := by
    rw [harmonicSqSumQ_def, harmonicSqSumQ_def, ← hu, Finset.sum_union hd]
  have htail_nn : 0 ≤ ∑ k ∈ Finset.Icc 201 N, (1 : ℚ) / (k : ℚ) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have htail_ub : ∑ k ∈ Finset.Icc 201 N, (1 : ℚ) / (k : ℚ) ^ 2 ≤ 1 / 200 := by
    have hN_eq : 200 + (N - 200) = N := by omega
    have h1 := hN_eq ▸ harmonic_tail_le (N - 200)
    have hpos : (0 : ℚ) < 1 / (N : ℚ) := by positivity
    linarith
  have h200 := harmonicSqSumQ_200_bounds
  rw [hsplit]
  exact ⟨by linarith [h200.1, htail_nn], by linarith [h200.2, htail_ub]⟩

/-- Harmonic starting bounds for `aSeq n` and cone inequalities on `[aSeq n - 1, aSeq n]` for all
`400 ≤ n`. -/
theorem aSeq_large_interval_bounds {n : ℕ} (hn : 400 ≤ n) :
    121 ≤ aSeq n ∧ 50000 * ((n : ℚ) - 1) < 164495 * ((aSeq n : ℚ) + 1) ∧
      ∀ t : ℝ, (aSeq n : ℝ) - 1 ≤ t → t ≤ (aSeq n : ℝ) →
        let X : ℝ := 2 * t + 1
        let Y : ℝ := (n : ℝ) - 2 * t - 1
        74 * Y ≤ 50 * X ∧ 50 * X ≤ 79 * Y ∧ 150 ≤ Y ∧ 1 ≤ t ∧ 2 * Y ^ 2 < X ^ 2 := by
  have hN : 200 ≤ n / 2 := by omega
  have hH := harmonicSqSumQ_large_bounds hN
  have hH_pos : 0 < harmonicSqSumQ (n / 2) := by linarith [hH.1]
  have ha_eq : aSeq n = Nat.floor (((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2)) := by
    rw [aSeq_def, ite_eq_right_iff.mpr (by omega)]
  have hq0 : 0 ≤ ((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2) := by positivity
  have hfl_le : (aSeq n : ℚ) ≤ ((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2) := by
    rw [ha_eq]; exact Nat.floor_le hq0
  have hlt_fl : ((n / 2 : ℕ) : ℚ) / harmonicSqSumQ (n / 2) < (aSeq n : ℚ) + 1 := by
    rw [ha_eq]; exact Nat.lt_floor_add_one _
  have hmul_le : (aSeq n : ℚ) * harmonicSqSumQ (n / 2) ≤ ((n / 2 : ℕ) : ℚ) :=
    (le_div_iff₀ hH_pos).mp hfl_le
  have hlt_mul : ((n / 2 : ℕ) : ℚ) < ((aSeq n : ℚ) + 1) * harmonicSqSumQ (n / 2) :=
    (div_lt_iff₀ hH_pos).mp hlt_fl
  have hN_le : ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) / 2 := by
    have : 2 * (n / 2) ≤ n := by omega
    have hq : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) ≤ n := by exact_mod_cast this
    linarith
  have hN_ge : ((n : ℚ) - 1) / 2 ≤ ((n / 2 : ℕ) : ℚ) := by
    have hq : (n : ℚ) ≤ 2 * ((n / 2 : ℕ) : ℚ) + 1 := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2) + 1)
    linarith
  have ha_nn : (0 : ℚ) ≤ aSeq n := Nat.cast_nonneg _
  have ha_ub_q : 163994 * (aSeq n : ℚ) ≤ 50000 * (n : ℚ) := by nlinarith [hH.1, hmul_le, hN_le]
  have ha_lb_q : 50000 * ((n : ℚ) - 1) < 164495 * ((aSeq n : ℚ) + 1) := by
    nlinarith [hH.2, hlt_mul, hN_ge]
  have ha_ub : 163994 * (aSeq n : ℝ) ≤ 50000 * (n : ℝ) := by exact_mod_cast ha_ub_q
  have ha_lb : 50000 * ((n : ℝ) - 1) < 164495 * ((aSeq n : ℝ) + 1) := by exact_mod_cast ha_lb_q
  have hn_r : (400 : ℝ) ≤ n := by exact_mod_cast hn
  have ha121_nat : 121 ≤ aSeq n := by
    by_contra hlt
    have hle120 : (aSeq n : ℝ) ≤ 120 := by exact_mod_cast (by omega : aSeq n ≤ 120)
    linarith
  refine ⟨ha121_nat, ha_lb_q, fun t ht1 ht2 ↦ ?_⟩
  intro X Y
  have ha121 : (121 : ℝ) ≤ aSeq n := by exact_mod_cast ha121_nat
  have ht_ge1 : 1 ≤ t := by linarith
  have hlo : 74 * Y ≤ 50 * X := by
    dsimp only [X, Y]
    have h248 : 74 * (n : ℝ) ≤ 248 * ((aSeq n : ℝ) - 1) + 124 := by linarith
    linarith
  have hhi : 50 * X ≤ 79 * Y := by
    dsimp only [X, Y]
    have h258 : 258 * (aSeq n : ℝ) + 129 ≤ 79 * (n : ℝ) := by linarith
    linarith
  have hY150 : 150 ≤ Y := by
    dsimp only [X, Y]
    linarith
  have hXY_sq : 2 * Y ^ 2 < X ^ 2 := by nlinarith
  exact ⟨hlo, hhi, hY150, ht_ge1, hXY_sq⟩

private lemma v1Cost_aSeq_lt_pred_and_inV1_large {n : ℕ} (hn : 400 ≤ n) :
    inV1Locus n (aSeq n - 1) ∧ inV1Locus n (aSeq n) ∧
      v1Cost n (aSeq n) < v1Cost n (aSeq n - 1) := by
  obtain ⟨ha121, _, hint⟩ := aSeq_large_interval_bounds hn
  have ha1 : 1 ≤ aSeq n := by omega
  have hpred_bd := hint ((aSeq n - 1 : ℕ) : ℝ)
    (by rw [Nat.cast_sub ha1, Nat.cast_one])
    (by rw [Nat.cast_sub ha1, Nat.cast_one]; linarith)
  have hcur_bd := hint (aSeq n : ℝ) (by linarith) le_rfl
  have hin_of : ∀ {k : ℕ}, 1 ≤ k →
      (let X : ℝ := 2 * (k : ℝ) + 1
       let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
       50 * X ≤ 79 * Y ∧ 150 ≤ Y ∧ 2 * Y ^ 2 < X ^ 2) → inV1Locus n k := by
    intro k hk1 hbd
    dsimp only at hbd
    have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    have h3k_r : 3 * (k : ℝ) ≤ (n : ℝ) := by linarith [hbd.1]
    have h3k : 3 * k ≤ n := by exact_mod_cast h3k_r
    have hkN : k < n / 2 := by omega
    have hY_nat : ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hXY_nat : 2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2 := by
      have h1 : ((2 * (n - 2 * k - 1) ^ 2 : ℕ) : ℝ) < ((2 * k + 1) ^ 2 : ℕ) := by
        push_cast; rw [hY_nat]; exact hbd.2.2
      exact Nat.cast_lt.mp h1
    exact ⟨hk1, hkN, h3k, hXY_nat⟩
  have hin_pred : inV1Locus n (aSeq n - 1) :=
    hin_of (by omega) ⟨hpred_bd.2.1, hpred_bd.2.2.1, hpred_bd.2.2.2.2⟩
  have hin_cur : inV1Locus n (aSeq n) :=
    hin_of ha1 ⟨hcur_bd.2.1, hcur_bd.2.2.1, hcur_bd.2.2.2.2⟩
  refine ⟨hin_pred, hin_cur, ?_⟩
  let f : ℝ → ℝ := fun t ↦
    let X : ℝ := 2 * t + 1
    let Y : ℝ := (n : ℝ) - 2 * t - 1
    v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))
  have hf_deriv : ∀ t ∈ Icc ((aSeq n : ℝ) - 1) (aSeq n : ℝ),
      ∃ f' < (0 : ℝ), HasDerivAt f f' t := fun t ht ↦ by
    obtain ⟨hlo, hhi, hY150, _, hXY_sq⟩ := hint t ht.1 ht.2
    let X : ℝ := 2 * t + 1
    let Y : ℝ := (n : ℝ) - 2 * t - 1
    have hden_pos : 0 < X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 := by
      have hY2m : 0 < Y ^ 2 - 2 := by nlinarith
      have hX2p : 0 < X ^ 2 := by positivity
      have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
      linarith
    have hS_pos : 0 < 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by linarith
    have hdr := hasDerivAt_v1Rat n t hden_pos.ne'
    have hdi := hasDerivAt_v1Irr_sqrt n t hden_pos.ne' hS_pos
    have hnr4 : nr4 X Y < 0 := nr4_neg_of_cone hlo hhi hY150
    have hqni : 0 < qNi X Y := qNi_pos (by linarith) (by linarith) hXY_sq
    have hr_neg : nr4 X Y / (24 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3) < 0 :=
      div_neg_of_neg_of_pos hnr4 (by positivity)
    have hi_pos : 0 < (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y /
        (12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 *
          Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) := by
      have hQ_pos : 0 < X ^ 2 - 2 * Y ^ 2 + 9 := by linarith
      have hsqrt_pos : 0 < Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := Real.sqrt_pos.mpr hS_pos
      positivity
    refine ⟨_, sub_neg.mpr (hr_neg.trans hi_pos), hdr.sub hdi⟩
  have hcont : ContinuousOn f (Icc ((aSeq n : ℝ) - 1) (aSeq n : ℝ)) := fun t ht ↦
    (hf_deriv t ht).choose_spec.2.continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Ioo ((aSeq n : ℝ) - 1) (aSeq n : ℝ),
      HasDerivAt f (deriv f t) t ∧ deriv f t < 0 := fun t ht ↦ by
    obtain ⟨f', hf'0, hdf⟩ := hf_deriv t (Ioo_subset_Icc_self ht)
    rw [hdf.deriv]
    exact ⟨hdf, hf'0⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith) hcont
    (fun t ht ↦ (hdiff t ht).1)
  have hc_neg : deriv f c < 0 := (hdiff c hc_mem).2
  have hlt_real : f (aSeq n : ℝ) < f ((aSeq n : ℝ) - 1) := by
    rw [hc_eq, div_neg_iff] at hc_neg
    rcases hc_neg with ⟨_, hbad⟩ | ⟨hsub_neg, _⟩
    · linarith
    · linarith
  have hfa : f (aSeq n : ℝ) = v1Cost n (aSeq n) := by rw [v1Cost_eq]
  have hfpred : f ((aSeq n : ℝ) - 1) = v1Cost n (aSeq n - 1) := by
    rw [v1Cost_eq, Nat.cast_sub ha1, Nat.cast_one]
  rwa [hfa, hfpred] at hlt_real

/-- For every `400 ≤ n`, `aSeq n ∈ inV1Locus n` and `aSeq n ≤ kStar n`. -/
theorem aSeq_le_kStar_large {n : ℕ} (hn : 400 ≤ n) :
    inV1Locus n (aSeq n) ∧ aSeq n ≤ kStar n := by
  obtain ⟨_, hin_cur, hdec⟩ := v1Cost_aSeq_lt_pred_and_inV1_large hn
  refine ⟨hin_cur, ?_⟩
  by_contra hgt
  have hlt : kStar n < aSeq n := not_le.mp hgt
  have hkS := kStar_spec (n := n) (by omega)
  have hL := L1_spec (n := n) (by omega)
  have ha_div : aSeq n ≤ n / 3 := (hL.2.2.2 (aSeq n)).mp hin_cur |>.2
  rcases eq_or_lt_of_le (by omega : kStar n ≤ aSeq n - 1) with heq | hlt1
  · have hle := hkS.2.2.2.1 (aSeq n) hin_cur
    rw [heq] at hle
    linarith only [hdec, hle]
  · have hinc := v1Cost_strict_inc_above_kStar (n := n) (by omega) (aSeq n - 1) hlt1 (by omega)
    rw [show aSeq n - 1 + 1 = aSeq n by omega] at hinc
    linarith only [hdec, hinc]

/-! ### Upper Cone Derivative Positivity and `26 * kStar n < 8 * n + 13` -/

private noncomputable def ucP10 (u v : ℝ) : ℝ :=
  3932160 * u ^ 10 + 200294400 * u ^ 9 * v + 1823462400 * u ^ 8 * v ^ 2 +
    7946360000 * u ^ 7 * v ^ 3 + 20590548800 * u ^ 6 * v ^ 4 + 34540437120 * u ^ 5 * v ^ 5 +
    38735682650 * u ^ 4 * v ^ 6 + 28987759400 * u ^ 3 * v ^ 7 + 13945585500 * u ^ 2 * v ^ 8 +
    3911581800 * u * v ^ 9 + 487221210 * v ^ 10

private noncomputable def ucP9 (u v : ℝ) : ℝ :=
  524353536 * u ^ 9 + 6875357184 * u ^ 8 * v + 38601144576 * u ^ 7 * v ^ 2 +
    123176027904 * u ^ 6 * v ^ 3 + 247868688096 * u ^ 5 * v ^ 4 + 327633674736 * u ^ 4 * v ^ 5 +
    285313121184 * u ^ 3 * v ^ 6 + 158175008526 * u ^ 2 * v ^ 7 + 50733743004 * u * v ^ 8 +
    7180982046 * v ^ 9

private noncomputable def ucP8 (u v : ℝ) : ℝ :=
  2230824960 * u ^ 8 + 20700276480 * u ^ 7 * v + 84158196480 * u ^ 6 * v ^ 2 +
    195797470560 * u ^ 5 * v ^ 3 + 285108460200 * u ^ 4 * v ^ 4 + 266057585760 * u ^ 3 * v ^ 5 +
    155367399180 * u ^ 2 * v ^ 6 + 51902372280 * u * v ^ 7 + 7592824260 * v ^ 8

private noncomputable def ucP7 (u v : ℝ) : ℝ :=
  8278324224 * u ^ 7 + 68440439808 * u ^ 6 * v + 243827439744 * u ^ 5 * v ^ 2 +
    485156829440 * u ^ 4 * v ^ 3 + 582105018640 * u ^ 3 * v ^ 4 + 420977013304 * u ^ 2 * v ^ 5 +
    169830459008 * u * v ^ 6 + 29467271564 * v ^ 7

private noncomputable def ucP6Pos (u v : ℝ) : ℝ :=
  1330380000 * u ^ 4 * v ^ 2 + 12830940000 * u ^ 3 * v ^ 3 + 20318580000 * u ^ 2 * v ^ 4 +
    13541652000 * u * v ^ 5 + 3380832000 * v ^ 6

private noncomputable def ucP6Neg (u v : ℝ) : ℝ :=
  638208000 * u ^ 6 + 1981008000 * u ^ 5 * v

private noncomputable def ucP5 (u v : ℝ) : ℝ :=
  567475200 * u ^ 5 + 18678816000 * u ^ 4 * v + 81298512000 * u ^ 3 * v ^ 2 +
    140957892000 * u ^ 2 * v ^ 3 + 110325636000 * u * v ^ 4 + 32577415200 * v ^ 5

private noncomputable def ucP4 (u v : ℝ) : ℝ :=
  11432880000 * u ^ 4 + 53280720000 * u ^ 3 * v + 92945880000 * u ^ 2 * v ^ 2 +
    71916120000 * u * v ^ 3 + 20818080000 * v ^ 4

private noncomputable def ucP3 (u v : ℝ) : ℝ :=
  47550240000 * u ^ 3 + 173074320000 * u ^ 2 * v + 209815920000 * u * v ^ 2 +
    84696840000 * v ^ 3

private noncomputable def ucC109 (u v : ℝ) : ℝ :=
  2095448064 * u ^ 10 + 606163353600 * u ^ 9 * v + 6077083768320 * u ^ 8 * v ^ 2 +
    27386227792640 * u ^ 7 * v ^ 3 + 72099152444480 * u ^ 6 * v ^ 4 +
    121959343605888 * u ^ 5 * v ^ 5 + 137367945532400 * u ^ 4 * v ^ 6 +
    102993780621620 * u ^ 3 * v ^ 7 + 49559839417590 * u ^ 2 * v ^ 8 +
    13886875633680 * u * v ^ 9 + 1726274396574 * v ^ 10

private noncomputable def ucC87 (u v : ℝ) : ℝ :=
  4246413490176 * u ^ 8 + 39364473474048 * u ^ 7 * v + 159855225892608 * u ^ 6 * v ^ 2 +
    371422212922496 * u ^ 5 * v ^ 3 + 540042328202720 * u ^ 4 * v ^ 4 +
    503124513596256 * u ^ 3 * v ^ 5 + 293268919013368 * u ^ 2 * v ^ 6 +
    97773851270088 * u * v ^ 7 + 14272163101516 * v ^ 8

private noncomputable def ucC86 (u v : ℝ) : ℝ :=
  35691473645568000 * u ^ 8 + 331194951869184000 * u ^ 7 * v +
    1346515916868864000 * u ^ 6 * v ^ 2 + 3132751913965248000 * u ^ 5 * v ^ 3 +
    4561735363200000000 * u ^ 4 * v ^ 4 + 4256921372160000000 * u ^ 3 * v ^ 5 +
    2485878386880000000 * u ^ 2 * v ^ 6 + 830437956480000000 * u * v ^ 7 +
    121485188160000000 * v ^ 8

private noncomputable def ucC85 (u v : ℝ) : ℝ :=
  142772757544223539200 * u ^ 8 + 1324816238820396441600 * u ^ 7 * v +
    5386113991762971033600 * u ^ 6 * v ^ 2 + 12531002093507577523200 * u ^ 5 * v ^ 3 +
    18246871647765589824000 * u ^ 4 * v ^ 4 + 17027603502966507475200 * u ^ 3 * v ^ 5 +
    9943455478949909385600 * u ^ 2 * v ^ 6 + 3321728911324357449600 * u * v ^ 7 +
    485936870584895107200 * v ^ 8

private noncomputable def ucC43 (u v : ℝ) : ℝ :=
  44495213760000 * u ^ 4 + 207148890240000 * u ^ 3 * v + 360963002160000 * u ^ 2 * v ^ 2 +
    278958068640000 * u * v ^ 3 + 80646717960000 * v ^ 4

private lemma v1DerivNum_pos_of_upper_cone {X Y : ℝ} (hlo : 8 * Y ≤ 5 * X)
    (hhi : 10 * X ≤ 21 * Y) (hsum : 400 ≤ X + Y) :
    2 * (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y < nr4 X Y * Y := by
  let u : ℝ := (21 * Y - 10 * X) / 5
  let v : ℝ := (10 * X - 16 * Y) / 5
  have hu : 0 ≤ u := by dsimp only [u]; linarith
  have hv : 0 ≤ v := by dsimp only [v]; linarith
  have hYuv : Y = u + v := by dsimp only [u, v]; ring
  have hXuv : X = (16 * u + 21 * v) / 10 := by dsimp only [u, v]; ring
  let L : ℝ := 26 * u + 31 * v
  have hL_eq : L = 10 * (X + Y) := by dsimp only [L, u, v]; ring
  have hL_ge : 4000 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hP10_nn : 0 ≤ ucP10 u v := by rw [ucP10]; positivity
  have hP8_nn : 0 ≤ ucP8 u v := by rw [ucP8]; positivity
  have hP6P_nn : 0 ≤ ucP6Pos u v := by rw [ucP6Pos]; positivity
  have hC109_pos : 0 < ucC109 u v := by
    rw [ucC109]
    rcases lt_or_ge 0 u with hu_p | _
    · positivity
    · have hv_p : 0 < v := by dsimp only [L] at hL_pos; linarith
      positivity
  have hC87_nn : 0 ≤ ucC87 u v := by rw [ucC87]; positivity
  have hC86_nn : 0 ≤ ucC86 u v := by rw [ucC86]; positivity
  have hC85_nn : 0 ≤ ucC85 u v := by rw [ucC85]; positivity
  have hC43_nn : 0 ≤ ucC43 u v := by rw [ucC43]; positivity
  have hid109 : 4000 * ucP10 u v - L * ucP9 u v = ucC109 u v := by
    dsimp only [L]; rw [ucP10, ucP9, ucC109]; ring
  have hid87 : 2000 * ucP8 u v - L * ucP7 u v = ucC87 u v := by
    dsimp only [L]; rw [ucP8, ucP7, ucC87]; ring
  have hid86 : 4000 ^ 2 * ucP8 u v - 4 * L ^ 2 * ucP6Neg u v = ucC86 u v := by
    dsimp only [L]; rw [ucP8, ucP6Neg, ucC86]; ring
  have hid85 : 4000 ^ 3 * ucP8 u v - 4 * L ^ 3 * ucP5 u v = ucC85 u v := by
    dsimp only [L]; rw [ucP8, ucP5, ucC85]; ring
  have hid43 : 4000 * ucP4 u v - L * ucP3 u v = ucC43 u v := by
    dsimp only [L]; rw [ucP4, ucP3, ucC43]; ring
  have h109 : 0 < ucP10 u v - ucP9 u v := by
    have hmul : 0 < L * (ucP10 u v - ucP9 u v) := by
      have h1 : 4000 * ucP10 u v ≤ L * ucP10 u v := mul_le_mul_of_nonneg_right hL_ge hP10_nn
      linarith
    exact (mul_pos_iff_of_pos_left hL_pos).mp hmul
  have h87 : 0 ≤ ucP8 u v / 2 - ucP7 u v := by
    have hmul : 0 ≤ L * (ucP8 u v / 2 - ucP7 u v) := by
      have h1 : 4000 * (ucP8 u v / 2) ≤ L * (ucP8 u v / 2) :=
        mul_le_mul_of_nonneg_right hL_ge (by positivity)
      linarith
    exact (mul_nonneg_iff_of_pos_left hL_pos).mp hmul
  have h86 : 0 ≤ ucP8 u v / 4 - ucP6Neg u v := by
    have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
    have hL2_ge : (4000 : ℝ) ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ (by norm_num) hL_ge 2
    have hmul : 0 ≤ 4 * L ^ 2 * (ucP8 u v / 4 - ucP6Neg u v) := by
      have h1 : 4000 ^ 2 * ucP8 u v ≤ L ^ 2 * ucP8 u v := mul_le_mul_of_nonneg_right hL2_ge hP8_nn
      linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * L ^ 2)).mp hmul
  have h85 : 0 ≤ ucP8 u v / 4 - ucP5 u v := by
    have hL3_pos : 0 < L ^ 3 := pow_pos hL_pos 3
    have hL3_ge : (4000 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL_ge 3
    have hmul : 0 ≤ 4 * L ^ 3 * (ucP8 u v / 4 - ucP5 u v) := by
      have h1 : 4000 ^ 3 * ucP8 u v ≤ L ^ 3 * ucP8 u v := mul_le_mul_of_nonneg_right hL3_ge hP8_nn
      linarith
    exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * L ^ 3)).mp hmul
  have h43 : 0 ≤ ucP4 u v - ucP3 u v := by
    have hP4_nn : 0 ≤ ucP4 u v := by rw [ucP4]; positivity
    have hmul : 0 ≤ L * (ucP4 u v - ucP3 u v) := by
      have h1 : 4000 * ucP4 u v ≤ L * ucP4 u v := mul_le_mul_of_nonneg_right hL_ge hP4_nn
      linarith
    exact (mul_nonneg_iff_of_pos_left hL_pos).mp hmul
  have hid_main :
      (10 : ℝ) ^ 7 *
          (nr4 ((16 * u + 21 * v) / 10) (u + v) * (u + v) -
            2 * (((16 * u + 21 * v) / 10) ^ 2 - 2 * (u + v) ^ 2 + 9) *
              qNi ((16 * u + 21 * v) / 10) (u + v)) =
        (ucP10 u v - ucP9 u v) +
          ((ucP8 u v / 2 - ucP7 u v) + (ucP8 u v / 4 - ucP6Neg u v) +
            (ucP8 u v / 4 - ucP5 u v) + ucP6Pos u v) +
          (ucP4 u v - ucP3 u v) := by
    rw [nr4, qNi_def, ucP10, ucP9, ucP8, ucP7, ucP6Pos, ucP6Neg, ucP5, ucP4, ucP3]
    ring
  rw [hXuv, hYuv]
  linarith

/-- For every `400 ≤ n`, `kStar n` satisfies the strict upper bound `26 * kStar n < 8 * n + 13`. -/
theorem kStar_upper_large {n : ℕ} (hn : 400 ≤ n) : 26 * kStar n < 8 * n + 13 := by
  by_contra hge
  have hk_ge : 8 * n + 13 ≤ 26 * kStar n := not_lt.mp hge
  set k := kStar n
  have hkS := kStar_spec (n := n) (by omega)
  have hk3 : 3 * k ≤ n := by have := hkS.2.1; omega
  have hk124 : 124 ≤ k := by omega
  have hkm1_cone : 8 * ((n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1) ≤
      5 * (2 * ((k - 1 : ℕ) : ℝ) + 1) := by
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hkr : 8 * (n : ℝ) + 13 ≤ 26 * (k : ℝ) := by exact_mod_cast hk_ge
    rw [hcast]
    linarith
  have hin_pred : inV1Locus n (k - 1) := by
    refine ⟨by omega, by omega, by omega, ?_⟩
    have hY0 : 0 ≤ (n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
      have h3r : 3 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk3
      have hk_r : (124 : ℝ) ≤ k := by exact_mod_cast hk124
      linarith
    have hX0 : 0 < 2 * ((k - 1 : ℕ) : ℝ) + 1 := by positivity
    have hsq_r : 2 * ((n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1) ^ 2 <
        (2 * ((k - 1 : ℕ) : ℝ) + 1) ^ 2 := by
      nlinarith
    have hY_nat : ((n - 2 * (k - 1) - 1 : ℕ) : ℝ) =
        (n : ℝ) - 2 * ((k - 1 : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    have h_cast : ((2 * (n - 2 * (k - 1) - 1) ^ 2 : ℕ) : ℝ) < ((2 * (k - 1) + 1) ^ 2 : ℕ) := by
      push_cast; rw [hY_nat]; exact hsq_r
    exact Nat.cast_lt.mp h_cast
  have hle_cost : v1Cost n k ≤ v1Cost n (k - 1) := hkS.2.2.2.1 (k - 1) hin_pred
  let f : ℝ → ℝ := fun t ↦
    let X : ℝ := 2 * t + 1
    let Y : ℝ := (n : ℝ) - 2 * t - 1
    v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))
  have hf_deriv : ∀ t ∈ Icc ((k : ℝ) - 1) (k : ℝ), ∃ f' > (0 : ℝ), HasDerivAt f f' t := by
    intro t ht
    let X : ℝ := 2 * t + 1
    let Y : ℝ := (n : ℝ) - 2 * t - 1
    have h3r : 3 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk3
    have hkr : (124 : ℝ) ≤ k := by exact_mod_cast hk124
    have hnr : (400 : ℝ) ≤ n := by exact_mod_cast hn
    have hlo : 8 * Y ≤ 5 * X := by
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast] at hkm1_cone
      dsimp only [X, Y]
      linarith [ht.1]
    have hhi : 10 * X ≤ 21 * Y := by
      dsimp only [X, Y]
      linarith [ht.2]
    have hsum : 400 ≤ X + Y := by dsimp only [X, Y]; linarith
    have hY4 : 4 ≤ Y := by dsimp only [X, Y]; linarith [ht.2]
    have hX_pos : 0 < X := by dsimp only [X]; linarith [ht.1]
    have hXY_sq : 2 * Y ^ 2 < X ^ 2 := by nlinarith
    have hden_pos : 0 < X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 := by
      have hY2m : 0 < Y ^ 2 - 2 := by nlinarith
      have hX2p : 0 < X ^ 2 := by positivity
      have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
      linarith
    have hS_pos : 0 < 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by linarith
    have hdr := hasDerivAt_v1Rat n t hden_pos.ne'
    have hdi := hasDerivAt_v1Irr_sqrt n t hden_pos.ne' hS_pos
    have hqni : 0 < qNi X Y := qNi_pos hX_pos hY4 hXY_sq
    have hQ_pos : 0 < X ^ 2 - 2 * Y ^ 2 + 9 := by linarith
    have hP_pos := v1DerivNum_pos_of_upper_cone hlo hhi hsum
    have hY_le_sqrt : Y ≤ Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith
    have hnr4_pos : 0 < nr4 X Y := by
      have hmul_pos : 0 < nr4 X Y * Y := by
        have : 0 < 2 * (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y := by positivity
        linarith
      exact (mul_pos_iff_of_pos_right (by linarith : 0 < Y)).mp hmul_pos
    have hnum_sqrt : 2 * (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y <
        nr4 X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := by
      have hmul : nr4 X Y * Y ≤ nr4 X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) :=
        mul_le_mul_of_nonneg_left hY_le_sqrt hnr4_pos.le
      linarith
    have hsqrt_pos : 0 < Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := Real.sqrt_pos.mpr hS_pos
    have hf'_pos : 0 <
        nr4 X Y / (24 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3) -
          (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y /
            (12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 *
              Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) := by
      have hden3 : 0 < (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 := pow_pos hden_pos 3
      rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
      have hl : (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y *
          (24 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3) =
          12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 *
            (2 * (X ^ 2 - 2 * Y ^ 2 + 9) * qNi X Y) := by ring
      have hr : nr4 X Y * (12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 *
          Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) =
          12 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 3 *
            (nr4 X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) := by ring
      rw [hl, hr]
      exact mul_lt_mul_of_pos_left hnum_sqrt (by positivity)
    exact ⟨_, hf'_pos, hdr.sub hdi⟩
  have hcont : ContinuousOn f (Icc ((k : ℝ) - 1) (k : ℝ)) := fun t ht ↦
    (hf_deriv t ht).choose_spec.2.continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Ioo ((k : ℝ) - 1) (k : ℝ),
      HasDerivAt f (deriv f t) t ∧ 0 < deriv f t := fun t ht ↦ by
    obtain ⟨f', hf'0, hdf⟩ := hf_deriv t (Ioo_subset_Icc_self ht)
    rw [hdf.deriv]
    exact ⟨hdf, hf'0⟩
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) (by linarith) hcont
    (fun t ht ↦ (hdiff t ht).1)
  have hc_pos : 0 < deriv f c := (hdiff c hc_mem).2
  have hlt_real : f ((k : ℝ) - 1) < f (k : ℝ) := by
    rw [hc_eq, div_pos_iff] at hc_pos
    rcases hc_pos with ⟨hsub, _⟩ | ⟨_, hbad⟩
    · linarith
    · linarith
  have hfk : f (k : ℝ) = v1Cost n k := by rw [v1Cost_eq]
  have hfpred : f ((k : ℝ) - 1) = v1Cost n (k - 1) := by
    rw [v1Cost_eq, Nat.cast_sub (by omega), Nat.cast_one]
  linarith

end Papers.arxiv_2207_14152
