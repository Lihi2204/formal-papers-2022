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

public import Papers.arxiv_2207_14152.Algorithm

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exact `V1` Locus Characterization and Strict Midpoint Convexity of `v1Cost`

This module analyzes the unified $(X, Y) = (2k + 1, n - 2k - 1)$ parametrization ($X + Y = n$) of
the straddling branch `V1(n, k)` across both even and odd $n \ge 4$. It proves exact nonemptiness
and singleton characterization of `V1EvenSet` and `V1OddSet` on `inV1Locus n k`, verifies empty
`V1` sets at `(1, m)` for $m \ge 2$ (`prop72` vacuity), and establishes strict discrete midpoint
convexity of `v1Cost n ·` on `inV1Locus n` via 1D calculus along straddling segments.

## Main declarations

- `inV1Locus`, `inV1Locus_interval`, `inV1Locus_div_three`: exact admissible interval of left
  counts $k$ supporting a valid `V1` straddling root ($[L_1(n), \lfloor n / 3 \rfloor]$).
- `v1Root`, `v1Cost`, `v1Cost_eq_rat_sub_irr`: closed-form `V1` root and distortion value.
- `V1EvenSet_eq_empty_of_not_inV1Locus`, `V1OddSet_eq_empty_of_not_inV1Locus`,
  `V1EvenSet_one_ge_two_eq_empty`, `V1OddSet_one_ge_two_eq_empty`: exact emptiness outside
  `inV1Locus` (including $(1, m)$ for $m \ge 2$).
- `V1EvenSet_eq_singleton_of_inV1Locus`, `V1OddSet_eq_singleton_of_inV1Locus`: singleton `V1`
  realization on `inV1Locus`.
- `v1Cost_strict_midpoint_convex`: strict discrete convexity `2 * v1Cost n (k + 1) < v1Cost n k +
  v1Cost n (k + 2)` whenever `inV1Locus n k` and `inV1Locus n (k + 2)`.

## Source correspondence

- `08.02.2025.Overlap_mixed_distribution.tex` (`arXiv:2207.14152v2`):
  - Section 4 (Definition 4.6 and Subsection 4.9, lines 868–908): `V1` critical locus and
    convexity of the optimal `V1(k, m)` branch.

## Formalization Notes

- For $k = 1$ and $m \ge 2$, `V1EvenSet 1 m = ∅` and `V1OddSet 1 m = ∅`
  (`V1EvenSet_one_ge_two_eq_empty`, `V1OddSet_one_ge_two_eq_empty`), complementing
  `V2EvenSet_one_eq_empty` and `V2OddSet_one_eq_empty` (`SymmetricStraddle.lean`).
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2207_14152

/-! ### Unified `(X, Y)` Algebra and Irrationality Helper -/

/-- Exact rational part of `v1Cost` in the unified `(X, Y)` coordinates. -/
@[expose] noncomputable def v1RatXY (X Y : ℝ) : ℝ :=
  (X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
      4 * Y ^ 4 + 27 * Y ^ 2) /
    (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2)

/-- Exact irrational coefficient (multiplied by `√(2 * (X^2 - 2*Y^2 + 9))`) in `v1Cost`. -/
@[expose] noncomputable def v1IrrXY (X Y : ℝ) : ℝ :=
  X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) /
    (48 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) ^ 2)

/-- Unified linear remainder function in `(X, Y)` coordinates (valid for `D = 0` / `Y = 1` as
well as `Y ≥ 2`). -/
@[expose] noncomputable def linearRemXY (X Y c : ℝ) : ℝ :=
  -(8 * X ^ 2 * c - 5 * X ^ 2 - 16 * Y ^ 2 * c + 4 * Y ^ 2 + 72 * c - 27) /
    (96 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))

/-- For all positive integers `Y`, `2 * Y ^ 2 ≠ X ^ 2`. -/
theorem two_mul_sq_ne_sq (X : ℕ) {Y : ℕ} (hY : 1 ≤ Y) : 2 * Y ^ 2 ≠ X ^ 2 := by
  induction Y using Nat.strong_induction_on generalizing X with
  | ind Y ih =>
    intro heq
    have hXeven : Even X := by
      have hsq : Even (X ^ 2) := ⟨Y ^ 2, by rw [← heq]; ring⟩
      exact (Nat.even_pow.mp hsq).1
    rcases hXeven with ⟨X', rfl⟩
    have hYeq : 2 * X' ^ 2 = Y ^ 2 := by nlinarith
    have hYeven : Even Y := by
      have hsq : Even (Y ^ 2) := ⟨X' ^ 2, by rw [← hYeq]; ring⟩
      exact (Nat.even_pow.mp hsq).1
    rcases hYeven with ⟨Y', rfl⟩
    have hY'pos : 1 ≤ Y' := by omega
    have hnext : 2 * Y' ^ 2 = X' ^ 2 := by nlinarith
    exact ih Y' (by omega) X' hY'pos hnext

lemma denXY_ne_zero_of_ge_two {X Y : ℝ} (hX : 3 ≤ X) (hY : 2 ≤ Y) :
    X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 ≠ 0 := by
  have hY2 : 0 < Y ^ 2 - 2 := by nlinarith
  have hX2 : 0 < X ^ 2 := by positivity
  have h1 : 0 < X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 := by positivity
  have heq : X ^ 2 * (Y ^ 2 - 2) + Y ^ 2 = X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 := by ring
  rw [← heq]
  exact h1.ne'

private lemma denXY_ne_zero_of_one {X : ℝ} (hX : 3 ≤ X) :
    X ^ 2 * (1 : ℝ) ^ 2 - 2 * X ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by
  nlinarith

private lemma straddleQuad_XY_eq_aux (p D c : ℝ) (hp : 2 * p + 1 ≠ 0) (hD : D + 1 ≠ 0) :
    2 * (2 * p + 1) ^ 2 * (D + 1) ^ 2 *
        (4 * c * (4 * ((D * c + 3 / 4) / (D + 1)) - 2 * (2 * p * c / (2 * p + 1)) - 1) -
          (8 * ((D * c + 3 / 4) / (D + 1)) ^ 2 - 4 * (2 * p * c / (2 * p + 1)) ^ 2 - 1)) =
      8 * ((2 * p + 1) ^ 2 * (D + 1) ^ 2 - 2 * (2 * p + 1) ^ 2 + (D + 1) ^ 2) * c ^ 2 -
        8 * ((2 * p + 1) ^ 2 * (D + 1) ^ 2 - 3 * (2 * p + 1) ^ 2) * c +
        (2 * (2 * p + 1) ^ 2 * (D + 1) ^ 2 - 9 * (2 * p + 1) ^ 2) := by
  field_simp [hp, hD]
  ring

lemma straddleQuad_XY_eq {p D : ℕ} (c : ℝ) :
    2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 * straddleQuad p D c =
      8 * ((2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 -
          2 * (2 * (p : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2) * c ^ 2 -
        8 * ((2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 -
          3 * (2 * (p : ℝ) + 1) ^ 2) * c +
        (2 * (2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 -
          9 * (2 * (p : ℝ) + 1) ^ 2) := by
  rw [straddleQuad_def]
  exact straddleQuad_XY_eq_aux (p : ℝ) (D : ℝ) c (by positivity) (by positivity)

lemma straddleLinearRem_eq_linearRemXY {p D : ℕ} (c : ℝ) :
    straddleLinearRem p D c = linearRemXY (2 * (p : ℝ) + 1) ((D : ℝ) + 1) c := by
  rw [straddleLinearRem_def, linearRemXY]
  have hnum : -(8 * (2 * (p : ℝ) + 1) ^ 2 * c - 5 * (2 * (p : ℝ) + 1) ^ 2 -
      16 * ((D : ℝ) + 1) ^ 2 * c + 4 * ((D : ℝ) + 1) ^ 2 + 72 * c - 27) =
      4 * ((5 * (p : ℝ) ^ 2 + 5 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 7) -
        4 * c * (2 * (p : ℝ) ^ 2 + 2 * (p : ℝ) - (D : ℝ) ^ 2 - 2 * (D : ℝ) + 4)) := by
    ring
  have hden : 96 * ((2 * (p : ℝ) + 1) ^ 2 * ((D : ℝ) + 1) ^ 2 -
      2 * (2 * (p : ℝ) + 1) ^ 2 + ((D : ℝ) + 1) ^ 2) =
      4 * (48 * (2 * ((D : ℝ) ^ 2 + 2 * (D : ℝ) - 1) * (p : ℝ) * ((p : ℝ) + 1) +
        (D : ℝ) * ((D : ℝ) + 2))) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]

lemma straddleCost_eq_linearRemXY {p D : ℕ} (hp : 1 ≤ p) {c : ℝ}
    (hu0 : 0 ≤ 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
    (hu12 : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hv34 : ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1) ≤ 3 / 4)
    (huv : 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1) < ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1))
    (hq : straddleQuad p D c = 0) :
    2 * straddleHalfCost p D (2 * (p : ℝ) * c / (2 * (p : ℝ) + 1))
        (((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)) =
      linearRemXY (2 * (p : ℝ) + 1) ((D : ℝ) + 1) c := by
  rcases Nat.eq_zero_or_pos D with rfl | hD
  · let u : ℝ := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
    let v : ℝ := ((0 : ℝ) * c + 3 / 4) / ((0 : ℝ) + 1)
    have hv_eq : v = 3 / 4 := by dsimp only [v]; norm_num
    have hu12' : u ≤ 1 / 2 := hu12
    have hstr := halfIntervalVariance_straddle_eq hu0 hu12 hv12 hv34 huv
    have hcent_eq : 4 * halfIntervalCentroid u v * (4 * v - 2 * u - 1) =
        8 * v ^ 2 - 4 * u ^ 2 - 1 := by
      simpa only [u, v, Nat.cast_zero] using hstr.1
    have hvar_eq : halfIntervalVariance u v =
        (1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
          halfIntervalCentroid u v ^ 2 * (4 * v - 2 * u - 1) / 4 := by
      simpa only [u, v, Nat.cast_zero] using hstr.2
    have hden : 4 * (4 * v - 2 * u - 1) ≠ 0 := by linarith only [hu12', hv_eq]
    have hq' : 4 * c * (4 * v - 2 * u - 1) = 8 * v ^ 2 - 4 * u ^ 2 - 1 := by
      rw [straddleQuad_def] at hq
      have hq0 : 4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) = 0 := by
        simpa only [u, v, Nat.cast_zero] using hq
      linarith only [hq0]
    have hc_eq : halfIntervalCentroid u v = c :=
      mul_right_cancel₀ hden (by linarith only [hcent_eq, hq'])
    have hpz : p ≠ 0 := by omega
    have hp_r : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hpz
    have hX_ne : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
    have hD1 : (2 * (p : ℝ) + 1) ^ 2 * ((0 : ℝ) + 1) ^ 2 - 2 * (2 * (p : ℝ) + 1) ^ 2 +
        ((0 : ℝ) + 1) ^ 2 ≠ 0 := by
      have hp1 : (1 : ℝ) ≤ p := Nat.one_le_cast.mpr hp
      nlinarith
    have hq_poly : 8 * (1 - (2 * (p : ℝ) + 1) ^ 2) * c ^ 2 -
        8 * (-2 * (2 * (p : ℝ) + 1) ^ 2) * c + (-7 * (2 * (p : ℝ) + 1) ^ 2) = 0 := by
      have h := straddleQuad_XY_eq (p := p) (D := 0) c
      rw [hq, mul_zero, Nat.cast_zero] at h
      linarith only [h]
    rw [straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hpz),
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Nat.cast_zero]
    change 2 * (u ^ 3 / (24 * (p : ℝ) ^ 2) + halfIntervalVariance u v + 0) = _
    rw [hvar_eq, hc_eq, linearRemXY, hv_eq]
    rw [eq_div_iff (mul_ne_zero (by norm_num) hD1)]
    have hX2_ne : (2 * (p : ℝ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hX_ne
    have hid : (2 * (p : ℝ) + 1) ^ 2 *
        (2 * (u ^ 3 / (24 * (p : ℝ) ^ 2) + ((1 / 8 - u ^ 3) / 6 +
          ((3 / 4 : ℝ) ^ 3 - 1 / 8) / 3 - c ^ 2 * (4 * (3 / 4) - 2 * u - 1) / 4) + 0) *
          (96 * ((2 * (p : ℝ) + 1) ^ 2 * ((0 : ℝ) + 1) ^ 2 - 2 * (2 * (p : ℝ) + 1) ^ 2 +
            ((0 : ℝ) + 1) ^ 2)) +
          (8 * (2 * (p : ℝ) + 1) ^ 2 * c - 5 * (2 * (p : ℝ) + 1) ^ 2 -
            16 * ((0 : ℝ) + 1) ^ 2 * c + 4 * ((0 : ℝ) + 1) ^ 2 + 72 * c - 27)) =
        (4 * (2 * (p : ℝ) + 1) ^ 2 - 8 * (1 - (2 * (p : ℝ) + 1) ^ 2) * c) *
          (8 * (1 - (2 * (p : ℝ) + 1) ^ 2) * c ^ 2 -
            8 * (-2 * (2 * (p : ℝ) + 1) ^ 2) * c + (-7 * (2 * (p : ℝ) + 1) ^ 2)) := by
      dsimp only [u]; field_simp [hp_r, hX_ne]; ring
    rw [hq_poly, mul_zero] at hid
    have hid0 := (mul_eq_zero.mp hid).resolve_left hX2_ne
    linarith only [hid0]
  · rw [straddleCost_eq_linearRem hp hD hu0 hu12 hv12 hv34 huv hq,
      straddleLinearRem_eq_linearRemXY]

private lemma linearRemXY_sub_rat_irr_aux {X Y S d : ℝ} (hd : d ≠ 0)
    (hd_eq : d = X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2) :
    -(8 * X ^ 2 * ((4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) + 2 * X * Y * S) / (8 * d)) -
        5 * X ^ 2 - 16 * Y ^ 2 * ((4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) + 2 * X * Y * S) / (8 * d)) +
        4 * Y ^ 2 + 72 * ((4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) + 2 * X * Y * S) / (8 * d)) - 27) /
      (96 * d) =
      (X ^ 4 * Y ^ 2 + 2 * X ^ 4 + 4 * X ^ 2 * Y ^ 4 - 20 * X ^ 2 * Y ^ 2 + 54 * X ^ 2 -
          4 * Y ^ 4 + 27 * Y ^ 2) / (96 * d ^ 2) -
        X * Y * (X ^ 2 - 2 * Y ^ 2 + 9) / (48 * d ^ 2) * S := by
  field_simp [hd]
  rw [hd_eq]
  ring

lemma linearRemXY_sub_rat_irr {X Y c : ℝ} (hden : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 ≠ 0)
    (hc : c = (4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) +
      2 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) /
      (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))) :
    linearRemXY X Y c =
      v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := by
  rw [linearRemXY, v1RatXY, v1IrrXY, hc]
  exact linearRemXY_sub_rat_irr_aux hden rfl

/-! ### Exact `V1` Critical Locus `inV1Locus` -/

/-- Exact admissible range of left-interval counts $k$ (`1 ≤ k < n / 2`) for which the `V1(n, k)`
straddling system has a centroidal solution: $3k \le n$ and $2(n - 2k - 1)^2 < (2k + 1)^2$. -/
@[expose] def inV1Locus (n k : ℕ) : Prop :=
  1 ≤ k ∧ k < n / 2 ∧ 3 * k ≤ n ∧ 2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2

/-- Definitional equation for `inV1Locus`. -/
theorem inV1Locus_def (n k : ℕ) :
    inV1Locus n k ↔
      1 ≤ k ∧ k < n / 2 ∧ 3 * k ≤ n ∧ 2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2 :=
  Iff.rfl

/-- For every `n ≥ 5`, `n / 3` belongs to `inV1Locus n`. -/
theorem inV1Locus_div_three {n : ℕ} (hn : 5 ≤ n) : inV1Locus n (n / 3) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hq : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hmod : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  set q := n / 3
  set r := n % 3
  have hq1 : 1 ≤ q := by omega
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2) with hr | hr | hr
  · have hn_eq : n = 3 * q := by omega
    have hq2 : 2 ≤ q := by omega
    have hsub : n - 2 * q - 1 = q - 1 := by omega
    rw [hsub]
    zify [hq1]
    nlinarith
  · have hn_eq : n = 3 * q + 1 := by omega
    have hsub : n - 2 * q - 1 = q := by omega
    rw [hsub]
    nlinarith
  · have hn_eq : n = 3 * q + 2 := by omega
    have hsub : n - 2 * q - 1 = q + 1 := by omega
    rw [hsub]
    rcases (by omega : q = 1 ∨ 2 ≤ q) with hq1' | hq2
    · rw [hq1']; norm_num
    · nlinarith

/-- Convexity of `inV1Locus n` as a discrete interval in `k`. -/
theorem inV1Locus_interval {n k₁ k k₂ : ℕ} (h1 : inV1Locus n k₁) (h2 : inV1Locus n k₂)
    (hk1 : k₁ ≤ k) (hk2 : k ≤ k₂) : inV1Locus n k := by
  obtain ⟨hk1_1, _, _, hk1_sq⟩ := h1
  obtain ⟨_, hk2_N, hk2_3, _⟩ := h2
  refine ⟨by omega, by omega, by omega, ?_⟩
  have hle1 : n - 2 * k - 1 ≤ n - 2 * k₁ - 1 := by omega
  have hle2 : 2 * k₁ + 1 ≤ 2 * k + 1 := by omega
  calc 2 * (n - 2 * k - 1) ^ 2 ≤ 2 * (n - 2 * k₁ - 1) ^ 2 := by gcongr
    _ < (2 * k₁ + 1) ^ 2 := hk1_sq
    _ ≤ (2 * k + 1) ^ 2 := by gcongr

/-- Closed-form unique `V1` straddling root `c_+` in `(1/2, 3/4)`. -/
@[expose] noncomputable def v1Root (n k : ℕ) : ℝ :=
  let X : ℝ := 2 * (k : ℝ) + 1
  let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
  (4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) +
      2 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) /
    (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))

/-- Closed-form `V1(n, k)` distortion value. -/
@[expose] noncomputable def v1Cost (n k : ℕ) : ℝ :=
  let X : ℝ := 2 * (k : ℝ) + 1
  let Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
  v1RatXY X Y - v1IrrXY X Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))

private def qA (X Y : ℝ) : ℝ := 8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)
private def qB (X Y : ℝ) : ℝ := -8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2)
private def qC (X Y : ℝ) : ℝ := 2 * X ^ 2 * Y ^ 2 - 9 * X ^ 2

private lemma qEval_12 (X Y : ℝ) :
    qA X Y * (1 / 2) ^ 2 + qB X Y * (1 / 2) + qC X Y = 2 * Y ^ 2 - X ^ 2 := by
  dsimp only [qA, qB, qC]; ring

private lemma qEval_34 (X Y : ℝ) :
    qA X Y * (3 / 4) ^ 2 + qB X Y * (3 / 4) + qC X Y = Y ^ 2 * (X ^ 2 + 9) / 2 := by
  dsimp only [qA, qB, qC]; ring

private lemma qEval_cu {X Y : ℝ} (hX : X - 1 ≠ 0) :
    qA X Y * (X / (2 * (X - 1))) ^ 2 + qB X Y * (X / (2 * (X - 1))) + qC X Y =
      -(X ^ 2 * (X - 2 * Y - 3) * (X + 2 * Y - 3) / (X - 1) ^ 2) := by
  dsimp only [qA, qB, qC]; field_simp [hX]; ring

private lemma qDisc_eq (X Y : ℝ) :
    qB X Y ^ 2 - 4 * qA X Y * qC X Y = 32 * X ^ 2 * Y ^ 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by
  dsimp only [qA, qB, qC]; ring

private lemma qDeriv_pos {X Y c : ℝ} (hX : 3 ≤ X) (hY : 1 ≤ Y)
    (hc1 : 1 / 2 ≤ c) (hc2 : c ≤ 3 / 4) : 0 < 2 * qA X Y * c + qB X Y := by
  have h12 : 2 * qA X Y * (1 / 2) + qB X Y = 8 * (X ^ 2 + Y ^ 2) := by
    dsimp only [qA, qB]; ring
  have h34 : 2 * qA X Y * (3 / 4) + qB X Y = 4 * Y ^ 2 * (X ^ 2 + 3) := by
    dsimp only [qA, qB]; ring
  have hp1 : 0 < 2 * qA X Y * (1 / 2) + qB X Y := by rw [h12]; positivity
  have hp2 : 0 < 2 * qA X Y * (3 / 4) + qB X Y := by rw [h34]; positivity
  have hid : (3 / 4 - 1 / 2) * (2 * qA X Y * c + qB X Y) =
      (3 / 4 - c) * (2 * qA X Y * (1 / 2) + qB X Y) +
        (c - 1 / 2) * (2 * qA X Y * (3 / 4) + qB X Y) := by ring
  rcases eq_or_lt_of_le hc1 with rfl | h1lt
  · exact hp1
  · have ht1 : 0 ≤ (3 / 4 - c) * (2 * qA X Y * (1 / 2) + qB X Y) :=
      mul_nonneg (sub_nonneg.mpr hc2) hp1.le
    have ht2 : 0 < (c - 1 / 2) * (2 * qA X Y * (3 / 4) + qB X Y) :=
      mul_pos (sub_pos.mpr h1lt) hp2
    linarith only [hid, ht1, ht2]

private lemma qQuad_mono {X Y c₁ c₂ : ℝ} (hX : 3 ≤ X) (hY : 1 ≤ Y)
    (h1 : 1 / 2 ≤ c₁) (hlt : c₁ < c₂) (h2 : c₂ ≤ 3 / 4) :
    qA X Y * c₁ ^ 2 + qB X Y * c₁ + qC X Y < qA X Y * c₂ ^ 2 + qB X Y * c₂ + qC X Y := by
  have havg1 : 1 / 2 ≤ (c₁ + c₂) / 2 := by linarith only [h1, hlt]
  have havg2 : (c₁ + c₂) / 2 ≤ 3 / 4 := by linarith only [hlt, h2]
  have hdpos := qDeriv_pos hX hY havg1 havg2
  have hdiff : (qA X Y * c₂ ^ 2 + qB X Y * c₂ + qC X Y) -
      (qA X Y * c₁ ^ 2 + qB X Y * c₁ + qC X Y) =
      (c₂ - c₁) * (2 * qA X Y * ((c₁ + c₂) / 2) + qB X Y) := by ring
  have hpos : 0 < (c₂ - c₁) * (2 * qA X Y * ((c₁ + c₂) / 2) + qB X Y) :=
    mul_pos (sub_pos.mpr hlt) hdpos
  linarith only [hdiff, hpos]

private lemma qQuad_root_unique {X Y c : ℝ} (hX : 3 ≤ X) (hY : 1 ≤ Y)
    (hden : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 ≠ 0)
    (hc12 : 1 / 2 < c) (hc34 : c < 3 / 4) (hcu : (X - 1) * c ≤ X / 2)
    (hQc0 : qA X Y * c ^ 2 + qB X Y * c + qC X Y = 0) :
    2 * Y ^ 2 < X ^ 2 ∧ X - 2 * Y - 3 ≤ 0 ∧
      c = (4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) +
        2 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) /
        (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) := by
  have hQ12_lt : qA X Y * (1 / 2) ^ 2 + qB X Y * (1 / 2) + qC X Y < 0 := by
    have hlt := qQuad_mono hX hY le_rfl hc12 hc34.le
    linarith only [hlt, hQc0]
  have hXY_r : 2 * Y ^ 2 < X ^ 2 := by linarith only [qEval_12 X Y, hQ12_lt]
  have hX1 : 0 < X - 1 := by linarith only [hX]
  have hcu' : c ≤ X / (2 * (X - 1)) := by
    rw [le_div_iff₀ (by linarith only [hX1])]
    linarith only [hcu]
  have hcu34 : X / (2 * (X - 1)) ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (by linarith only [hX1]) (by norm_num)]
    linarith only [hX]
  have hQcu_nn : 0 ≤ qA X Y * (X / (2 * (X - 1))) ^ 2 + qB X Y * (X / (2 * (X - 1))) + qC X Y := by
    rcases eq_or_lt_of_le hcu' with rfl | hlt
    · exact hQc0.ge
    · have hm := qQuad_mono hX hY hc12.le hlt hcu34
      linarith only [hm, hQc0]
  have hle0 : X - 2 * Y - 3 ≤ 0 := by
    rw [qEval_cu hX1.ne'] at hQcu_nn
    have hplus : 0 < X + 2 * Y - 3 := by linarith only [hX, hY]
    by_contra hgt
    have hgt' : 0 < X - 2 * Y - 3 := by linarith only [hgt]
    have hpos : 0 < X ^ 2 * (X - 2 * Y - 3) * (X + 2 * Y - 3) / (X - 1) ^ 2 := by positivity
    linarith only [hQcu_nn, hpos]
  have hdisc_arg : 0 < 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by linarith only [hXY_r]
  have hsq_eq : (2 * qA X Y * c + qB X Y) ^ 2 = qB X Y ^ 2 - 4 * qA X Y * qC X Y := by
    linear_combination 4 * qA X Y * hQc0
  have hsqrt_sq : (4 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) ^ 2 =
      qB X Y ^ 2 - 4 * qA X Y * qC X Y := by
    rw [qDisc_eq, mul_pow, Real.sq_sqrt hdisc_arg.le]; ring
  have hprod : (2 * qA X Y * c + qB X Y - 4 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) *
      (2 * qA X Y * c + qB X Y + 4 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) = 0 := by
    nlinarith only [hsq_eq, hsqrt_sq]
  have hderiv_pos : 0 < 2 * qA X Y * c + qB X Y := qDeriv_pos hX hY hc12.le hc34.le
  have hsq_nn : 0 ≤ 4 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := by positivity
  have hc_lin : 2 * qA X Y * c + qB X Y = 4 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := by
    rcases mul_eq_zero.mp hprod with hm | hp
    · linarith only [hm]
    · exfalso; linarith only [hp, hderiv_pos, hsq_nn]
  have hc_eq : c = (4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) +
      2 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) /
      (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hden)]
    have hqAB : 2 * qA X Y * c + qB X Y =
        2 * (c * (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))) - 8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) := by
      dsimp only [qA, qB]; ring
    linarith only [hc_lin, hqAB]
  exact ⟨hXY_r, hle0, hc_eq⟩

private lemma qQuad_v1Root_prop {X Y : ℝ} (hX : 3 ≤ X) (hY : 1 ≤ Y)
    (hden : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 ≠ 0)
    (hXY : 2 * Y ^ 2 < X ^ 2) (h3k : X - 2 * Y - 3 ≤ 0) :
    let c := (4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) +
        2 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9))) /
        (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))
    qA X Y * c ^ 2 + qB X Y * c + qC X Y = 0 ∧
      1 / 2 < c ∧ c < 3 / 4 ∧ c ≤ X / (2 * (X - 1)) := by
  intro c
  have hD_pos : 0 < 2 * (X ^ 2 - 2 * Y ^ 2 + 9) := by linarith only [hXY]
  have hc_mul : c * (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2)) =
      4 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) + 2 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hden)
  have hc_id : 2 * qA X Y * c + qB X Y = 4 * X * Y * Real.sqrt (2 * (X ^ 2 - 2 * Y ^ 2 + 9)) := by
    have hqAB : 2 * qA X Y * c + qB X Y =
        2 * (c * (8 * (X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2))) - 8 * (X ^ 2 * Y ^ 2 - 3 * X ^ 2) := by
      dsimp only [qA, qB]; ring
    linarith only [hqAB, hc_mul]
  have hA_ne : qA X Y ≠ 0 := by
    dsimp only [qA]; exact mul_ne_zero (by norm_num) hden
  have hc_root : qA X Y * c ^ 2 + qB X Y * c + qC X Y = 0 := by
    have hsq : (2 * qA X Y * c + qB X Y) ^ 2 = qB X Y ^ 2 - 4 * qA X Y * qC X Y := by
      rw [hc_id, qDisc_eq, mul_pow, Real.sq_sqrt hD_pos.le]; ring
    have h4A : 4 * qA X Y * (qA X Y * c ^ 2 + qB X Y * c + qC X Y) = 0 := by
      linear_combination hsq
    exact (mul_eq_zero.mp h4A).resolve_left (mul_ne_zero (by norm_num) hA_ne)
  have hderiv_c : 0 < 2 * qA X Y * c + qB X Y := by rw [hc_id]; positivity
  have hc12 : 1 / 2 < c := by
    rcases lt_or_ge (1 / 2) c with hlt | hle
    · exact hlt
    · exfalso
      have hQ12_neg : qA X Y * (1 / 2) ^ 2 + qB X Y * (1 / 2) + qC X Y < 0 := by
        linarith only [qEval_12 X Y, hXY]
      rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
      · have hderiv12 : 0 < 2 * qA X Y * (1 / 2) + qB X Y := qDeriv_pos hX hY le_rfl (by norm_num)
        have hdiff : (qA X Y * (1 / 2) ^ 2 + qB X Y * (1 / 2) + qC X Y) -
            (qA X Y * c ^ 2 + qB X Y * c + qC X Y) =
            (1 / 2 - c) * ((2 * qA X Y * (1 / 2) + qB X Y) - qA X Y * (1 / 2 - c)) := by ring
        have h1 : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hle
        have h2 : 0 < (2 * qA X Y * (1 / 2) + qB X Y) - qA X Y * (1 / 2 - c) := by
          nlinarith only [hderiv12, hA_neg, h1]
        have hnn : 0 ≤ (1 / 2 - c) * ((2 * qA X Y * (1 / 2) + qB X Y) - qA X Y * (1 / 2 - c)) :=
          mul_nonneg h1 h2.le
        linarith only [hQ12_neg, hc_root, hdiff, hnn]
      · have hdiff : (qA X Y * (1 / 2) ^ 2 + qB X Y * (1 / 2) + qC X Y) -
            (qA X Y * c ^ 2 + qB X Y * c + qC X Y) =
            (1 / 2 - c) * ((2 * qA X Y * c + qB X Y) + qA X Y * (1 / 2 - c)) := by ring
        have h1 : 0 ≤ 1 / 2 - c := sub_nonneg.mpr hle
        have h2 : 0 < (2 * qA X Y * c + qB X Y) + qA X Y * (1 / 2 - c) := by
          nlinarith only [hderiv_c, hA_pos, h1]
        have hnn : 0 ≤ (1 / 2 - c) * ((2 * qA X Y * c + qB X Y) + qA X Y * (1 / 2 - c)) :=
          mul_nonneg h1 h2.le
        linarith only [hQ12_neg, hc_root, hdiff, hnn]
  have hc34 : c < 3 / 4 := by
    by_contra hge
    have hle : 3 / 4 ≤ c := not_lt.mp hge
    have hQ34_pos : 0 < qA X Y * (3 / 4) ^ 2 + qB X Y * (3 / 4) + qC X Y := by
      rw [qEval_34]; positivity
    rcases lt_or_gt_of_ne hA_ne with hA_neg | hA_pos
    · have hdiff : (qA X Y * c ^ 2 + qB X Y * c + qC X Y) -
          (qA X Y * (3 / 4) ^ 2 + qB X Y * (3 / 4) + qC X Y) =
          (c - 3 / 4) * ((2 * qA X Y * c + qB X Y) - qA X Y * (c - 3 / 4)) := by ring
      have h1 : 0 ≤ c - 3 / 4 := sub_nonneg.mpr hle
      have h2 : 0 < (2 * qA X Y * c + qB X Y) - qA X Y * (c - 3 / 4) := by
        nlinarith only [hderiv_c, hA_neg, h1]
      have hnn : 0 ≤ (c - 3 / 4) * ((2 * qA X Y * c + qB X Y) - qA X Y * (c - 3 / 4)) :=
        mul_nonneg h1 h2.le
      linarith only [hQ34_pos, hc_root, hdiff, hnn]
    · have hderiv34 : 0 < 2 * qA X Y * (3 / 4) + qB X Y := qDeriv_pos hX hY (by norm_num) le_rfl
      have hdiff : (qA X Y * c ^ 2 + qB X Y * c + qC X Y) -
          (qA X Y * (3 / 4) ^ 2 + qB X Y * (3 / 4) + qC X Y) =
          (c - 3 / 4) * ((2 * qA X Y * (3 / 4) + qB X Y) + qA X Y * (c - 3 / 4)) := by ring
      have h1 : 0 ≤ c - 3 / 4 := sub_nonneg.mpr hle
      have h2 : 0 < (2 * qA X Y * (3 / 4) + qB X Y) + qA X Y * (c - 3 / 4) := by
        nlinarith only [hderiv34, hA_pos, h1]
      have hnn : 0 ≤ (c - 3 / 4) * ((2 * qA X Y * (3 / 4) + qB X Y) + qA X Y * (c - 3 / 4)) :=
        mul_nonneg h1 h2.le
      linarith only [hQ34_pos, hc_root, hdiff, hnn]
  have hX1 : X - 1 ≠ 0 := by linarith only [hX]
  have hcu_le : c ≤ X / (2 * (X - 1)) := by
    have hQcu_nn : 0 ≤ qA X Y * (X / (2 * (X - 1))) ^ 2 +
        qB X Y * (X / (2 * (X - 1))) + qC X Y := by
      rw [qEval_cu hX1]
      have hplus : 0 < X + 2 * Y - 3 := by linarith only [hX, hY]
      have hX2 : 0 ≤ X ^ 2 := sq_nonneg X
      have hnum : X ^ 2 * (X - 2 * Y - 3) * (X + 2 * Y - 3) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hX2 h3k) hplus.le
      have hdiv : X ^ 2 * (X - 2 * Y - 3) * (X + 2 * Y - 3) / (X - 1) ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hnum (sq_nonneg _)
      linarith only [hdiv]
    by_contra hgt
    have hlt : X / (2 * (X - 1)) < c := not_le.mp hgt
    have hcu12 : 1 / 2 ≤ X / (2 * (X - 1)) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith only [hX])]; linarith only [hX]
    have hm := qQuad_mono hX hY hcu12 hlt hc34.le
    linarith only [hm, hc_root, hQcu_nn]
  exact ⟨hc_root, hc12, hc34, hcu_le⟩

/-- Unified `V1` straddling root uniqueness and characterization: any valid `V1` straddling root
forces `inV1Locus n k`, `c = v1Root n k`, and `2 * straddleHalfCost p D u v = v1Cost n k`;
conversely, `inV1Locus n k` implies `v1Root n k` is a valid `V1` straddling root realizing
`v1Cost n k`. -/
theorem straddleQuad_v1_iff {n k : ℕ} (hk : 1 ≤ k) (hkN : k < n / 2) :
    let p := k
    let D := n - 2 * k - 2
    (∀ c : ℝ, 1 / 2 < c → c < 3 / 4 →
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      u ≤ 1 / 2 → 1 / 2 ≤ v → straddleQuad p D c = 0 →
      inV1Locus n k ∧ c = v1Root n k ∧ 2 * straddleHalfCost p D u v = v1Cost n k) ∧
    (inV1Locus n k →
      let c := v1Root n k
      let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
      let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
      1 / 2 < c ∧ c < 3 / 4 ∧ 0 ≤ u ∧ u ≤ 1 / 2 ∧ 1 / 2 ≤ v ∧ v ≤ 3 / 4 ∧ u < v ∧
      straddleQuad p D c = 0 ∧ 2 * straddleHalfCost p D u v = v1Cost n k) := by
  intro p D
  have h2k : 2 * k + 1 ≤ n := by omega
  have hY_nat : n - 2 * k - 1 = D + 1 := by dsimp only [D]; omega
  have hY_cast : (n : ℝ) - 2 * (k : ℝ) - 1 = ((D : ℕ) : ℝ) + 1 := by
    have h1 : ((n - 2 * k - 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by exact_mod_cast hY_nat
    have h2 : ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
    linarith only [h1, h2]
  set X : ℝ := 2 * (k : ℝ) + 1
  set Y : ℝ := (n : ℝ) - 2 * (k : ℝ) - 1
  have hX3 : 3 ≤ X := by
    have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    dsimp only [X]; linarith only [hk_r]
  have hY1 : 1 ≤ Y := by
    rw [hY_cast]; linarith only [show (0 : ℝ) ≤ D by positivity]
  have hden_ne : X ^ 2 * Y ^ 2 - 2 * X ^ 2 + Y ^ 2 ≠ 0 := by
    rcases Nat.eq_zero_or_pos D with hD0 | hD1
    · have hY1' : Y = 1 := by rw [hY_cast, hD0]; norm_num
      rw [hY1']; exact denXY_ne_zero_of_one hX3
    · have hD_r : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD1
      have hY2 : 2 ≤ Y := by rw [hY_cast]; linarith only [hD_r]
      exact denXY_ne_zero_of_ge_two hX3 hY2
  have hQ_iff : ∀ c : ℝ, straddleQuad p D c = 0 ↔ qA X Y * c ^ 2 + qB X Y * c + qC X Y = 0 := by
    intro c
    have hq := straddleQuad_XY_eq (p := p) (D := D) c
    have hpX : 2 * (p : ℝ) + 1 = X := rfl
    have hDY : (D : ℝ) + 1 = Y := hY_cast.symm
    rw [hpX, hDY] at hq
    have hmul : 2 * X ^ 2 * Y ^ 2 ≠ 0 := by positivity
    have hpoly : 2 * X ^ 2 * Y ^ 2 * straddleQuad p D c =
        qA X Y * c ^ 2 + qB X Y * c + qC X Y := by
      rw [hq]; dsimp only [qA, qB, qC]; ring
    rw [← mul_eq_zero_iff_left hmul, hpoly]
  constructor
  · intro c hc12 hc34 u v hu12 hv12 hq
    have hQc0 : qA X Y * c ^ 2 + qB X Y * c + qC X Y = 0 := (hQ_iff c).mp hq
    have hcu : (X - 1) * c ≤ X / 2 := by
      have hu' : 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1) ≤ 1 / 2 := hu12
      rw [div_le_iff₀ (by positivity)] at hu'
      change (2 * (k : ℝ) + 1 - 1) * c ≤ (2 * (k : ℝ) + 1) / 2
      linarith only [hu']
    obtain ⟨hXY_r, h3k_r, hc_eq⟩ := qQuad_root_unique hX3 hY1 hden_ne hc12 hc34 hcu hQc0
    have h3k_le : 3 * k ≤ n := by
      have h1 : 3 * (k : ℝ) ≤ (n : ℝ) := by dsimp only [X, Y] at h3k_r; linarith only [h3k_r]
      exact_mod_cast h1
    have hYn : ((n - 2 * k - 1 : ℕ) : ℝ) = Y := by
      change ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hXY_nat : 2 * (n - 2 * k - 1) ^ 2 < (2 * k + 1) ^ 2 := by
      have h1 : ((2 * (n - 2 * k - 1) ^ 2 : ℕ) : ℝ) < ((2 * k + 1) ^ 2 : ℕ) := by
        push_cast; rw [hYn]; exact hXY_r
      exact Nat.cast_lt.mp h1
    have hin : inV1Locus n k := ⟨hk, hkN, h3k_le, hXY_nat⟩
    have hv1_root : c = v1Root n k := hc_eq
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hv34 : v ≤ 3 / 4 := by
      dsimp only [v]; rw [div_le_iff₀ (by positivity)]
      nlinarith only [hc34, show (0 : ℝ) ≤ D by positivity]
    have huv : u < v := hu12.trans_lt (by
      dsimp only [v]; rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hc12, show (0 : ℝ) ≤ D by positivity])
    have hcost := straddleCost_eq_linearRemXY hk hu0 hu12 hv12 hv34 huv hq
    have hv1_cost : linearRemXY X Y c = v1Cost n k :=
      linearRemXY_sub_rat_irr hden_ne hc_eq
    rw [hY_cast] at hv1_cost
    dsimp only [X] at hv1_cost
    exact ⟨hin, hv1_root, hcost.trans hv1_cost⟩
  · intro hin
    let c := v1Root n k
    let u := 2 * (p : ℝ) * c / (2 * (p : ℝ) + 1)
    let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
    have hYn : ((n - 2 * k - 1 : ℕ) : ℝ) = Y := by
      change ((n - 2 * k - 1 : ℕ) : ℝ) = (n : ℝ) - 2 * (k : ℝ) - 1
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    have hXY_r : 2 * Y ^ 2 < X ^ 2 := by
      have h1 : ((2 * (n - 2 * k - 1) ^ 2 : ℕ) : ℝ) < ((2 * k + 1) ^ 2 : ℕ) :=
        Nat.cast_lt.mpr hin.2.2.2
      push_cast at h1; rw [hYn] at h1; exact h1
    have h3k_r : X - 2 * Y - 3 ≤ 0 := by
      have h3k : (3 * (k : ℝ)) ≤ n := by exact_mod_cast hin.2.2.1
      dsimp only [X, Y]; linarith only [h3k]
    obtain ⟨hc_root, hc12', hc34', hcu_le⟩ := qQuad_v1Root_prop hX3 hY1 hden_ne hXY_r h3k_r
    have hc12 : 1 / 2 < c := hc12'
    have hc34 : c < 3 / 4 := hc34'
    have hq : straddleQuad p D c = 0 := (hQ_iff c).mpr hc_root
    have hc0 : 0 ≤ c := by linarith only [hc12]
    have hu0 : 0 ≤ u := by dsimp only [u]; positivity
    have hu12 : u ≤ 1 / 2 := by
      dsimp only [u, p]
      rw [div_le_iff₀ (by positivity)]
      have hX_eq : X = 2 * (k : ℝ) + 1 := rfl
      have hcu_le' : c ≤ X / (2 * (X - 1)) := hcu_le
      rw [le_div_iff₀ (by linarith only [hX3]), hX_eq] at hcu_le'
      linarith only [hcu_le']
    have hv12 : 1 / 2 ≤ v := by
      dsimp only [v]; rw [le_div_iff₀ (by positivity)]
      nlinarith only [hc12, show (0 : ℝ) ≤ D by positivity]
    have hv34 : v ≤ 3 / 4 := by
      dsimp only [v]; rw [div_le_iff₀ (by positivity)]
      nlinarith only [hc34, show (0 : ℝ) ≤ D by positivity]
    have huv : u < v := hu12.trans_lt (by
      dsimp only [v]; rw [lt_div_iff₀ (by positivity)]
      nlinarith only [hc12, show (0 : ℝ) ≤ D by positivity])
    have hcost := straddleCost_eq_linearRemXY hk hu0 hu12 hv12 hv34 huv hq
    have hv1_cost : linearRemXY X Y c = v1Cost n k :=
      linearRemXY_sub_rat_irr hden_ne rfl
    rw [hY_cast] at hv1_cost
    dsimp only [X] at hv1_cost
    exact ⟨hc12, hc34, hu0, hu12, hv12, hv34, huv, hq, hcost.trans hv1_cost⟩

/-! ### Exact `V1EvenSet` and `V1OddSet` Evaluation on and off `inV1Locus` -/

private lemma even_D_eq {n k : ℕ} (hn : Even n) (hkN : k < n / 2) :
    2 * (n / 2 - k - 1) = n - 2 * k - 2 := by
  obtain ⟨m, rfl⟩ := hn
  omega

private lemma odd_D_eq {n k : ℕ} (hn : ¬ Even n) (hkN : k < n / 2) :
    2 * (n / 2 - k - 1) + 1 = n - 2 * k - 2 := by
  rcases Nat.even_or_odd n with h | ⟨m, rfl⟩
  · exact absurd h hn
  · omega

/-- Outside `inV1Locus n k`, `V1EvenSet k (n / 2 - k)` is empty for even `n`. -/
theorem V1EvenSet_eq_empty_of_not_inV1Locus {n k : ℕ} (hn : Even n) (hk : 1 ≤ k)
    (hkN : k < n / 2) (hnot : ¬ inV1Locus n k) : V1EvenSet k (n / 2 - k) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨c, hc1, hc2, _, hu12, hv12, _, _, hq, _⟩ :=
    mem_V1EvenSet_to_straddle hk (by omega : 1 ≤ n / 2 - k) hd
  rw [even_D_eq hn hkN] at hv12 hq
  exact hnot ((straddleQuad_v1_iff hk hkN).1 c hc1 hc2 hu12 hv12 hq).1

/-- Outside `inV1Locus n k`, `V1OddSet k (n / 2 - k)` is empty for odd `n`. -/
theorem V1OddSet_eq_empty_of_not_inV1Locus {n k : ℕ} (hn : ¬ Even n) (hk : 1 ≤ k)
    (hkN : k < n / 2) (hnot : ¬ inV1Locus n k) : V1OddSet k (n / 2 - k) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro d hd
  obtain ⟨c, hc1, hc2, _, hu12, hv12, _, _, hq, _⟩ :=
    mem_V1OddSet_to_straddle hk (by omega : 1 ≤ n / 2 - k) hd
  rw [odd_D_eq hn hkN] at hv12 hq
  exact hnot ((straddleQuad_v1_iff hk hkN).1 c hc1 hc2 hu12 hv12 hq).1

/-- For every `m ≥ 2`, `V1EvenSet 1 m = ∅` (Proposition 4.2 vacuity complement). -/
theorem V1EvenSet_one_ge_two_eq_empty {m : ℕ} (hm : 2 ≤ m) : V1EvenSet 1 m = ∅ := by
  have hn : Even (2 * (1 + m)) := ⟨1 + m, by ring⟩
  have hkN : 1 < 2 * (1 + m) / 2 := by omega
  have hnot : ¬ inV1Locus (2 * (1 + m)) 1 := by
    intro h
    have hlt := h.2.2.2
    have hsub : 2 * (1 + m) - 2 * 1 - 1 = 2 * m - 1 := by omega
    rw [hsub] at hlt
    have hm1 : 3 ≤ 2 * m - 1 := by omega
    nlinarith
  simpa [show 2 * (1 + m) / 2 - 1 = m by omega] using
    V1EvenSet_eq_empty_of_not_inV1Locus hn le_rfl hkN hnot

/-- For every `m ≥ 2`, `V1OddSet 1 m = ∅` (Proposition 4.2 vacuity complement). -/
theorem V1OddSet_one_ge_two_eq_empty {m : ℕ} (hm : 2 ≤ m) : V1OddSet 1 m = ∅ := by
  have hn : ¬ Even (2 * (1 + m) + 1) := by
    rintro ⟨r, hr⟩; omega
  have hkN : 1 < (2 * (1 + m) + 1) / 2 := by omega
  have hnot : ¬ inV1Locus (2 * (1 + m) + 1) 1 := by
    intro h
    have hlt := h.2.2.2
    have hsub : 2 * (1 + m) + 1 - 2 * 1 - 1 = 2 * m := by omega
    rw [hsub] at hlt
    nlinarith
  simpa [show (2 * (1 + m) + 1) / 2 - 1 = m by omega] using
    V1OddSet_eq_empty_of_not_inV1Locus hn le_rfl hkN hnot

/-- On `inV1Locus n k` for even `n`, `V1EvenSet k (n / 2 - k)` is the singleton `{v1Cost n k}`. -/
theorem V1EvenSet_eq_singleton_of_inV1Locus {n k : ℕ} (hn : Even n) (hin : inV1Locus n k) :
    V1EvenSet k (n / 2 - k) = {v1Cost n k} := by
  have hk : 1 ≤ k := hin.1
  have hkN : k < n / 2 := hin.2.1
  have hD : 2 * (n / 2 - k - 1) = n - 2 * k - 2 := even_D_eq hn hkN
  have hm_eq : n / 2 - k - 1 + 1 = n / 2 - k := by omega
  have hN_eq : n / 2 - 1 - k = n / 2 - k - 1 := by omega
  ext d
  rw [Set.mem_singleton_iff]
  constructor
  · intro hd
    obtain ⟨c, hc1, hc2, _, hu12, hv12, _, _, hq, rfl⟩ :=
      mem_V1EvenSet_to_straddle hk (by omega : 1 ≤ n / 2 - k) hd
    rw [hD] at hv12 hq ⊢
    exact ((straddleQuad_v1_iff hk hkN).1 c hc1 hc2 hu12 hv12 hq).2.2
  · rintro rfl
    obtain ⟨hc1, hc2, _, hu12, hv12, _, _, hq, hcost⟩ := (straddleQuad_v1_iff hk hkN).2 hin
    have hr := exists_symmSplitEven_of_straddleRoot (N := n / 2) (p := k) (by omega) hkN
      (by linarith) hc2 hu12 (by simpa [hN_eq, hD] using hv12) (by simpa [hN_eq, hD] using hq)
    have hmem := hr.2.1 hc1
    simp only [hN_eq, hm_eq, hD] at hmem
    rwa [hcost] at hmem

/-- On `inV1Locus n k` for odd `n`, `V1OddSet k (n / 2 - k)` is the singleton `{v1Cost n k}`. -/
theorem V1OddSet_eq_singleton_of_inV1Locus {n k : ℕ} (hn : ¬ Even n) (hin : inV1Locus n k) :
    V1OddSet k (n / 2 - k) = {v1Cost n k} := by
  have hk : 1 ≤ k := hin.1
  have hkN : k < n / 2 := hin.2.1
  have hD : 2 * (n / 2 - k - 1) + 1 = n - 2 * k - 2 := odd_D_eq hn hkN
  have hm_eq : n / 2 - k - 1 + 1 = n / 2 - k := by omega
  have hN_eq : n / 2 - 1 - k = n / 2 - k - 1 := by omega
  ext d
  rw [Set.mem_singleton_iff]
  constructor
  · intro hd
    obtain ⟨c, hc1, hc2, _, hu12, hv12, _, _, hq, rfl⟩ :=
      mem_V1OddSet_to_straddle hk (by omega : 1 ≤ n / 2 - k) hd
    rw [hD] at hv12 hq ⊢
    exact ((straddleQuad_v1_iff hk hkN).1 c hc1 hc2 hu12 hv12 hq).2.2
  · rintro rfl
    obtain ⟨hc1, hc2, _, hu12, hv12, _, _, hq, hcost⟩ := (straddleQuad_v1_iff hk hkN).2 hin
    have hr := exists_symmSplitOdd_of_straddleRoot (N := n / 2) (p := k) (by omega) hkN
      (by linarith) hc2 hu12 (by simpa [hN_eq, hD] using hv12) (by simpa [hN_eq, hD] using hq)
    have hmem := hr.2.1 hc1
    simp only [hN_eq, hm_eq, hD] at hmem
    rwa [hcost] at hmem

/-- Outside `inV1Locus n k`, the `V1` branch of `algoCost` contributes `⊤`. -/
theorem v1_optSetVal_eq_top_of_not_inV1Locus {n k : ℕ} (hk : 1 ≤ k) (hkN : k < n / 2)
    (hnot : ¬ inV1Locus n k) :
    (Even n → optSetVal (V1EvenSet k (n / 2 - k)) = ⊤) ∧
      (¬ Even n → optSetVal (V1OddSet k (n / 2 - k)) = ⊤) :=
  ⟨fun hn ↦ optSetVal_of_empty (V1EvenSet_eq_empty_of_not_inV1Locus hn hk hkN hnot),
   fun hn ↦ optSetVal_of_empty (V1OddSet_eq_empty_of_not_inV1Locus hn hk hkN hnot)⟩

/-- On `inV1Locus n k`, `algoCost n k ≤ (v1Cost n k : WithTop ℝ)`. -/
theorem algoCost_le_v1Cost {n k : ℕ} (hin : inV1Locus n k) :
    algoCost n k ≤ (v1Cost n k : WithTop ℝ) := by
  by_cases hn : Even n
  · rw [algoCost_even hn hin.1 hin.2.1, FEven_def, V1EvenSet_eq_singleton_of_inV1Locus hn hin,
      optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
    exact min_le_left _ _
  · rw [algoCost_odd hn hin.1 hin.2.1, FOdd_def, V1OddSet_eq_singleton_of_inV1Locus hn hin,
      optSetVal_of_nonempty (Set.singleton_nonempty _), csInf_singleton]
    exact min_le_left _ _

/-! ### 1D-MVT Strict Midpoint Convexity of `v1Cost` on `inV1Locus` -/

private noncomputable def halfVarAB (a b : ℝ) : ℝ :=
  (a ^ 4 + 8 * a ^ 3 * b + 12 * a ^ 2 * b ^ 2 + 8 * a * b ^ 3 + 4 * b ^ 4) /
    (192 * (a + 2 * b))

private noncomputable def halfVarABDeriv (a b da db : ℝ) : ℝ :=
  ((a ^ 2 + 4 * a * b + 2 * b ^ 2) ^ 2 * da + 2 * (a ^ 2 + 2 * a * b + 2 * b ^ 2) ^ 2 * db) /
    (64 * (a + 2 * b) ^ 2)

private noncomputable def halfVarABDeriv2 (a b da db : ℝ) : ℝ :=
  ((a ^ 4 + 8 * a ^ 3 * b + 24 * a ^ 2 * b ^ 2 + 32 * a * b ^ 3 + 12 * b ^ 4) * da ^ 2 +
    4 * (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2) * da * db +
    (8 * a ^ 3 * b + 24 * a ^ 2 * b ^ 2 + 32 * a * b ^ 3 + 16 * b ^ 4) * db ^ 2) /
    (32 * (a + 2 * b) ^ 3)

private lemma halfVarAB_eq_aux {u v d : ℝ} (hd : d ≠ 0) (hd_eq : d = 4 * v - 2 * u - 1) :
    (1 / 8 - u ^ 3) / 6 + (v ^ 3 - 1 / 8) / 3 -
        ((8 * v ^ 2 - 4 * u ^ 2 - 1) / (4 * d)) ^ 2 * d / 4 =
      ((1 - 2 * u) ^ 4 + 8 * (1 - 2 * u) ^ 3 * (2 * v - 1) +
          12 * (1 - 2 * u) ^ 2 * (2 * v - 1) ^ 2 + 8 * (1 - 2 * u) * (2 * v - 1) ^ 3 +
          4 * (2 * v - 1) ^ 4) / (192 * d) := by
  field_simp [hd]
  rw [hd_eq]
  ring

private lemma halfIntervalVariance_eq_halfVarAB {u v : ℝ} (hu0 : 0 ≤ u) (hu12 : u ≤ 1 / 2)
    (hv12 : 1 / 2 ≤ v) (hv34 : v ≤ 3 / 4) (huv : u < v) :
    halfIntervalVariance u v = halfVarAB (1 - 2 * u) (2 * v - 1) := by
  have hstr := halfIntervalVariance_straddle_eq hu0 hu12 hv12 hv34 huv
  have hden : 4 * v - 2 * u - 1 ≠ 0 := by linarith only [hu12, hv12, huv]
  have hc_eq : halfIntervalCentroid u v =
      (8 * v ^ 2 - 4 * u ^ 2 - 1) / (4 * (4 * v - 2 * u - 1)) :=
    (eq_div_iff (mul_ne_zero (by norm_num) hden)).mpr (by linarith only [hstr.1])
  rw [hstr.2, hc_eq, halfVarAB]
  have h12 : (1 - 2 * u) + 2 * (2 * v - 1) = 4 * v - 2 * u - 1 := by ring
  rw [h12]
  exact halfVarAB_eq_aux hden rfl

private lemma hasDerivAt_affine (a₀ da t : ℝ) :
    HasDerivAt (fun s ↦ a₀ + s * da) da t := by
  have h := (hasDerivAt_const t a₀).add ((hasDerivAt_id t).mul_const da)
  exact h.congr_deriv (by simp only [zero_add, one_mul])

private lemma hasDerivAt_halfVarAB (a₀ b₀ da db t : ℝ)
    (hden : a₀ + t * da + 2 * (b₀ + t * db) ≠ 0) :
    HasDerivAt (fun s ↦ halfVarAB (a₀ + s * da) (b₀ + s * db))
      (halfVarABDeriv (a₀ + t * da) (b₀ + t * db) da db) t := by
  let a : ℝ → ℝ := fun s ↦ a₀ + s * da
  let b : ℝ → ℝ := fun s ↦ b₀ + s * db
  have ha : HasDerivAt a da t := hasDerivAt_affine a₀ da t
  have hb : HasDerivAt b db t := hasDerivAt_affine b₀ db t
  let N : ℝ → ℝ := fun s ↦
    (a s) ^ 4 + 8 * (a s) ^ 3 * b s + 12 * (a s) ^ 2 * (b s) ^ 2 +
      8 * a s * (b s) ^ 3 + 4 * (b s) ^ 4
  let D : ℝ → ℝ := fun s ↦ 192 * (a s + 2 * b s)
  have hN : HasDerivAt N
      ((4 * (a t) ^ 3 + 24 * (a t) ^ 2 * b t + 24 * a t * (b t) ^ 2 + 8 * (b t) ^ 3) * da +
        (8 * (a t) ^ 3 + 24 * (a t) ^ 2 * b t + 24 * a t * (b t) ^ 2 + 16 * (b t) ^ 3) * db) t := by
    have h1 := ha.pow 4
    have h2 := ((ha.pow 3).const_mul 8).mul hb
    have h3 := ((ha.pow 2).const_mul 12).mul (hb.pow 2)
    have h4 := (ha.const_mul 8).mul (hb.pow 3)
    have h5 := (hb.pow 4).const_mul 4
    refine ((((h1.add h2).add h3).add h4).add h5).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
    ring
  have hD : HasDerivAt D (192 * (da + 2 * db)) t := (ha.add (hb.const_mul 2)).const_mul 192
  have hden' : a t + 2 * b t ≠ 0 := hden
  have hD_ne : D t ≠ 0 := mul_ne_zero (by norm_num) hden'
  change HasDerivAt (fun s ↦ N s / D s) (halfVarABDeriv (a t) (b t) da db) t
  refine (hN.div hD hD_ne).congr_deriv ?_
  dsimp only [halfVarABDeriv, N, D]
  field_simp [hden']
  ring

private lemma hasDerivAt_halfVarABDeriv (a₀ b₀ da db t : ℝ)
    (hden : a₀ + t * da + 2 * (b₀ + t * db) ≠ 0) :
    HasDerivAt (fun s ↦ halfVarABDeriv (a₀ + s * da) (b₀ + s * db) da db)
      (halfVarABDeriv2 (a₀ + t * da) (b₀ + t * db) da db) t := by
  let a : ℝ → ℝ := fun s ↦ a₀ + s * da
  let b : ℝ → ℝ := fun s ↦ b₀ + s * db
  have ha : HasDerivAt a da t := hasDerivAt_affine a₀ da t
  have hb : HasDerivAt b db t := hasDerivAt_affine b₀ db t
  let P1 : ℝ → ℝ := fun s ↦ (a s) ^ 2 + 4 * a s * b s + 2 * (b s) ^ 2
  let P2 : ℝ → ℝ := fun s ↦ (a s) ^ 2 + 2 * a s * b s + 2 * (b s) ^ 2
  have hP1 : HasDerivAt P1 ((2 * a t + 4 * b t) * da + (4 * a t + 4 * b t) * db) t := by
    have hraw := ((ha.pow 2).add ((ha.const_mul 4).mul hb)).add ((hb.pow 2).const_mul 2)
    change HasDerivAt P1 _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  have hP2 : HasDerivAt P2 ((2 * a t + 2 * b t) * da + (2 * a t + 4 * b t) * db) t := by
    have hraw := ((ha.pow 2).add ((ha.const_mul 2).mul hb)).add ((hb.pow 2).const_mul 2)
    change HasDerivAt P2 _ t at hraw
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
  let N : ℝ → ℝ := fun s ↦ (P1 s) ^ 2 * da + 2 * (P2 s) ^ 2 * db
  let D : ℝ → ℝ := fun s ↦ 64 * (a s + 2 * b s) ^ 2
  have hN : HasDerivAt N
      (2 * P1 t * ((2 * a t + 4 * b t) * da + (4 * a t + 4 * b t) * db) * da +
        4 * P2 t * ((2 * a t + 2 * b t) * da + (2 * a t + 4 * b t) * db) * db) t := by
    have h1 := ((hP1.pow 2).mul_const da)
    have h2 := ((hP2.pow 2).const_mul 2).mul_const db
    refine (h1.add h2).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  have hD : HasDerivAt D (128 * (a t + 2 * b t) * (da + 2 * db)) t := by
    have hlin : HasDerivAt (fun s ↦ a s + 2 * b s) (da + 2 * db) t := ha.add (hb.const_mul 2)
    refine ((hlin.pow 2).const_mul 64).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  have hden' : a t + 2 * b t ≠ 0 := hden
  have hD_ne : D t ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hden')
  change HasDerivAt (fun s ↦ N s / D s) (halfVarABDeriv2 (a t) (b t) da db) t
  refine (hN.div hD hD_ne).congr_deriv ?_
  dsimp only [halfVarABDeriv2, P1, P2, N, D]
  field_simp [hden']
  ring

private lemma halfVarABDeriv2_nonneg {a b da db : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hcone : a ^ 2 < 2 * b ^ 2) :
    0 ≤ halfVarABDeriv2 a b da db ∧ (halfVarABDeriv2 a b da db = 0 ↔ da = 0 ∧ db = 0) := by
  have hden : 0 < a + 2 * b := by linarith only [ha, hb]
  let A₀ : ℝ := (a ^ 2 + 4 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 6 * b ^ 2)
  let B₀ : ℝ := 4 * (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2)
  have hA₀ : 0 < A₀ := by dsimp only [A₀]; positivity
  let num : ℝ :=
    (a ^ 4 + 8 * a ^ 3 * b + 24 * a ^ 2 * b ^ 2 + 32 * a * b ^ 3 + 12 * b ^ 4) * da ^ 2 +
      4 * (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2) * da * db +
      (8 * a ^ 3 * b + 24 * a ^ 2 * b ^ 2 + 32 * a * b ^ 3 + 16 * b ^ 4) * db ^ 2
  have hid : 4 * A₀ * num = (2 * A₀ * da + B₀ * db) ^ 2 +
      16 * db ^ 2 * (a + 2 * b) ^ 2 * (2 * b ^ 2 - a ^ 2) *
        (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2) := by
    dsimp only [A₀, B₀, num]; ring
  have hrem_nn : 0 ≤ 16 * db ^ 2 * (a + 2 * b) ^ 2 * (2 * b ^ 2 - a ^ 2) *
      (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2) := by
    have : 0 < 2 * b ^ 2 - a ^ 2 := sub_pos.mpr hcone
    positivity
  have hnum_nn : 0 ≤ num := by nlinarith only [sq_nonneg (2 * A₀ * da + B₀ * db), hrem_nn, hid, hA₀]
  have hval : halfVarABDeriv2 a b da db = num / (32 * (a + 2 * b) ^ 3) := rfl
  refine ⟨div_nonneg hnum_nn (by positivity), ?_⟩
  constructor
  · intro h0
    rw [hval, div_eq_zero_iff] at h0
    have hnum0 : num = 0 := h0.resolve_right (by positivity)
    rw [hnum0, mul_zero] at hid
    have hsq_nn : 0 ≤ (2 * A₀ * da + B₀ * db) ^ 2 := sq_nonneg _
    have h1 : (2 * A₀ * da + B₀ * db) ^ 2 = 0 := by linarith only [hid, hrem_nn, hsq_nn]
    have h2 : 16 * db ^ 2 * (a + 2 * b) ^ 2 * (2 * b ^ 2 - a ^ 2) *
        (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2) = 0 := by
      linarith only [hid, h1]
    have hdb : db = 0 := by
      by_contra hne
      have hdb_sq : 0 < db ^ 2 := sq_pos_of_ne_zero hne
      have hcone' : 0 < 2 * b ^ 2 - a ^ 2 := sub_pos.mpr hcone
      have hp1 : 0 < a ^ 2 + 2 * a * b + 2 * b ^ 2 := by positivity
      have hp2 : 0 < a ^ 2 + 4 * a * b + 2 * b ^ 2 := by positivity
      have hpos : 0 < 16 * db ^ 2 * (a + 2 * b) ^ 2 * (2 * b ^ 2 - a ^ 2) *
          (a ^ 2 + 2 * a * b + 2 * b ^ 2) * (a ^ 2 + 4 * a * b + 2 * b ^ 2) := by positivity
      linarith only [h2, hpos]
    rw [hdb, mul_zero, add_zero] at h1
    have hda : da = 0 := by
      have : 2 * A₀ * da = 0 := sq_eq_zero_iff.mp h1
      exact (mul_eq_zero.mp this).resolve_left (by linarith only [hA₀])
    exact ⟨hda, hdb⟩
  · rintro ⟨rfl, rfl⟩
    dsimp only [halfVarABDeriv2]; ring

private lemma cone_convex_segment {a₀ b₀ a₁ b₁ t : ℝ} (ha0 : 0 ≤ a₀) (hb0 : 0 < b₀)
    (hc0 : a₀ ^ 2 < 2 * b₀ ^ 2) (ha1 : 0 ≤ a₁) (hb1 : 0 < b₁) (hc1 : a₁ ^ 2 < 2 * b₁ ^ 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let a := (1 - t) * a₀ + t * a₁
    let b := (1 - t) * b₀ + t * b₁
    0 ≤ a ∧ 0 < b ∧ a ^ 2 < 2 * b ^ 2 := by
  intro a b
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have ha : 0 ≤ a := add_nonneg (mul_nonneg h1t ha0) (mul_nonneg ht0 ha1)
  have hb : 0 < b := by
    rcases eq_or_lt_of_le ht0 with rfl | htp
    · linarith only [hb0]
    · nlinarith only [hb0, hb1, h1t, htp]
  have hcross : a₀ * a₁ < 2 * b₀ * b₁ := by
    have hsq : (a₀ * a₁) ^ 2 < (2 * b₀ * b₁) ^ 2 := by nlinarith only [hc0, hc1]
    exact (abs_lt_of_sq_lt_sq' hsq (by positivity)).2
  have hcone : a ^ 2 < 2 * b ^ 2 := by
    have ht_pos : 0 < (1 - t) ^ 2 * (2 * b₀ ^ 2 - a₀ ^ 2) + t ^ 2 * (2 * b₁ ^ 2 - a₁ ^ 2) := by
      rcases eq_or_lt_of_le ht0 with rfl | htp
      · have h0 : 0 < 2 * b₀ ^ 2 - a₀ ^ 2 := sub_pos.mpr hc0; linarith only [h0]
      · have h0 : 0 ≤ (1 - t) ^ 2 * (2 * b₀ ^ 2 - a₀ ^ 2) :=
          mul_nonneg (sq_nonneg _) (sub_pos.mpr hc0).le
        have h1 : 0 < t ^ 2 * (2 * b₁ ^ 2 - a₁ ^ 2) :=
          mul_pos (sq_pos_of_pos htp) (sub_pos.mpr hc1)
        linarith only [h0, h1]
    have hid : 2 * b ^ 2 - a ^ 2 = (1 - t) ^ 2 * (2 * b₀ ^ 2 - a₀ ^ 2) +
        2 * (1 - t) * t * (2 * b₀ * b₁ - a₀ * a₁) + t ^ 2 * (2 * b₁ ^ 2 - a₁ ^ 2) := by
      dsimp only [a, b]; ring
    have hmid : 0 ≤ 2 * (1 - t) * t * (2 * b₀ * b₁ - a₀ * a₁) := by
      have : 0 ≤ 2 * (1 - t) * t := mul_nonneg (mul_nonneg (by norm_num) h1t) ht0
      exact mul_nonneg this (sub_pos.mpr hcross).le
    linarith only [ht_pos, hid, hmid]
  exact ⟨ha, hb, hcone⟩

private lemma hasDerivAt_invSq_cube (A₀ A₁ B₀ B₁ t : ℝ) (hA : A₀ + t * (A₁ - A₀) ≠ 0) :
    HasDerivAt (fun s ↦ (B₀ + s * (B₁ - B₀)) ^ 3 / (A₀ + s * (A₁ - A₀)) ^ 2)
      ((B₀ + t * (B₁ - B₀)) ^ 2 * (3 * (B₁ - B₀) * (A₀ + t * (A₁ - A₀)) -
        2 * (B₀ + t * (B₁ - B₀)) * (A₁ - A₀)) / (A₀ + t * (A₁ - A₀)) ^ 3) t := by
  let A : ℝ → ℝ := fun s ↦ A₀ + s * (A₁ - A₀)
  let B : ℝ → ℝ := fun s ↦ B₀ + s * (B₁ - B₀)
  have hA_d : HasDerivAt A (A₁ - A₀) t := hasDerivAt_affine A₀ (A₁ - A₀) t
  have hB_d : HasDerivAt B (B₁ - B₀) t := hasDerivAt_affine B₀ (B₁ - B₀) t
  have hpowB : HasDerivAt (fun s ↦ (B s) ^ 3) (3 * (B t) ^ 2 * (B₁ - B₀)) t := by
    refine (hB_d.pow 3).congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub]
  have hpowA : HasDerivAt (fun s ↦ (A s) ^ 2) (2 * A t * (A₁ - A₀)) t := by
    refine (hA_d.pow 2).congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  have hAt : A t ≠ 0 := hA
  change HasDerivAt (fun s ↦ B s ^ 3 / A s ^ 2)
    (B t ^ 2 * (3 * (B₁ - B₀) * A t - 2 * B t * (A₁ - A₀)) / A t ^ 3) t
  refine (hpowB.div hpowA (pow_ne_zero 2 hAt)).congr_deriv ?_
  field_simp [hAt]

private lemma hasDerivAt_invSq_cube_deriv (A₀ A₁ B₀ B₁ t : ℝ) (hA : A₀ + t * (A₁ - A₀) ≠ 0) :
    HasDerivAt (fun s ↦ (B₀ + s * (B₁ - B₀)) ^ 2 *
        (3 * (B₁ - B₀) * (A₀ + s * (A₁ - A₀)) - 2 * (B₀ + s * (B₁ - B₀)) * (A₁ - A₀)) /
        (A₀ + s * (A₁ - A₀)) ^ 3)
      (6 * (A₀ * B₁ - A₁ * B₀) ^ 2 * (B₀ + t * (B₁ - B₀)) / (A₀ + t * (A₁ - A₀)) ^ 4) t := by
  let A : ℝ → ℝ := fun s ↦ A₀ + s * (A₁ - A₀)
  let B : ℝ → ℝ := fun s ↦ B₀ + s * (B₁ - B₀)
  have hA_d : HasDerivAt A (A₁ - A₀) t := hasDerivAt_affine A₀ (A₁ - A₀) t
  have hB_d : HasDerivAt B (B₁ - B₀) t := hasDerivAt_affine B₀ (B₁ - B₀) t
  let L : ℝ → ℝ := fun s ↦ 3 * (B₁ - B₀) * A s - 2 * B s * (A₁ - A₀)
  have hL : HasDerivAt L ((B₁ - B₀) * (A₁ - A₀)) t := by
    change HasDerivAt (fun s ↦ 3 * (B₁ - B₀) * A s - 2 * B s * (A₁ - A₀)) _ t
    refine ((hA_d.const_mul (3 * (B₁ - B₀))).sub
      ((hB_d.const_mul 2).mul_const (A₁ - A₀))).congr_deriv ?_
    ring
  have hB2 : HasDerivAt (fun s ↦ (B s) ^ 2) (2 * B t * (B₁ - B₀)) t := by
    refine (hB_d.pow 2).congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub]; ring
  have hnum := hB2.mul hL
  have hden : HasDerivAt (fun s ↦ (A s) ^ 3) (3 * (A t) ^ 2 * (A₁ - A₀)) t := by
    refine (hA_d.pow 3).congr_deriv ?_; simp only [Nat.cast_ofNat, Nat.reduceSub]
  have hAt : A t ≠ 0 := hA
  have hAB : A₀ * B₁ - A₁ * B₀ = A t * (B₁ - B₀) - B t * (A₁ - A₀) := by
    dsimp only [A, B]; ring
  rw [hAB]
  change HasDerivAt (fun s ↦ (B s ^ 2 * L s) / A s ^ 3)
    (6 * (A t * (B₁ - B₀) - B t * (A₁ - A₀)) ^ 2 * B t / A t ^ 4) t
  refine (hnum.div hden (pow_ne_zero 3 hAt)).congr_deriv ?_
  simp only [Pi.mul_apply]
  dsimp only [L]
  field_simp [hAt]
  ring

private lemma mvt_nonneg_of_deriv2 {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1)) (hcont' : ContinuousOn f' (Icc 0 1))
    (hd1 : ∀ t ∈ Ioo 0 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Ioo 0 1, HasDerivAt f' (f'' t) t)
    (hf'0 : f' 0 = 0) (hf'' : ∀ t ∈ Ioo 0 1, 0 ≤ f'' t) : f 0 ≤ f 1 := by
  obtain ⟨t₁, ht₁, heq1⟩ := exists_hasDerivAt_eq_slope f f' zero_lt_one hcont hd1
  obtain ⟨t₂, ht₂, heq2⟩ := exists_hasDerivAt_eq_slope f' f'' ht₁.1
    (hcont'.mono (Icc_subset_Icc_right ht₁.2.le))
    (fun t ht ↦ hd2 t ⟨ht.1, ht.2.trans ht₁.2⟩)
  have ht₂_in : t₂ ∈ Ioo 0 1 := ⟨ht₂.1, ht₂.2.trans ht₁.2⟩
  have hnn : 0 ≤ f' t₁ := by
    have hdiv : 0 ≤ (f' t₁ - f' 0) / (t₁ - 0) := heq2 ▸ hf'' t₂ ht₂_in
    rw [hf'0, sub_zero, sub_zero, div_nonneg_iff] at hdiv
    rcases hdiv with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith only [ht₁.1, h]
  norm_num at heq1
  linarith only [heq1, hnn]

private lemma mvt_midpoint_lt_of_deriv2_pos {f f' f'' : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc 0 1)) (hcont' : ContinuousOn f' (Icc 0 1))
    (hd1 : ∀ t ∈ Ioo 0 1, HasDerivAt f (f' t) t)
    (hd2 : ∀ t ∈ Ioo 0 1, HasDerivAt f' (f'' t) t)
    (hf'' : ∀ t ∈ Ioo 0 1, 0 < f'' t) : 2 * f (1 / 2) < f 0 + f 1 := by
  obtain ⟨c₁, hc₁, heq1⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (0 : ℝ) < 1 / 2)
    (hcont.mono (Icc_subset_Icc_right (by norm_num)))
    (fun t ht ↦ hd1 t ⟨ht.1, ht.2.trans (by norm_num)⟩)
  obtain ⟨c₂, hc₂, heq2⟩ := exists_hasDerivAt_eq_slope f f' (by norm_num : (1 / 2 : ℝ) < 1)
    (hcont.mono (Icc_subset_Icc_left (by norm_num)))
    (fun t ht ↦ hd1 t ⟨(by norm_num : (0 : ℝ) < 1 / 2).trans ht.1, ht.2⟩)
  have hc12 : c₁ < c₂ := hc₁.2.trans hc₂.1
  obtain ⟨c₃, hc₃, heq3⟩ := exists_hasDerivAt_eq_slope f' f'' hc12
    (hcont'.mono (Icc_subset_Icc hc₁.1.le hc₂.2.le))
    (fun t ht ↦ hd2 t ⟨hc₁.1.trans ht.1, ht.2.trans hc₂.2⟩)
  have hc₃_in : c₃ ∈ Ioo 0 1 := ⟨hc₁.1.trans hc₃.1, hc₃.2.trans hc₂.2⟩
  have hpos : 0 < (f' c₂ - f' c₁) / (c₂ - c₁) := heq3 ▸ hf'' c₃ hc₃_in
  have hlt_slope : f' c₁ < f' c₂ := by
    rw [lt_div_iff₀ (sub_pos.mpr hc12)] at hpos
    linarith only [hpos]
  rw [heq1, heq2] at hlt_slope
  norm_num at hlt_slope
  linarith only [hlt_slope]

private lemma straddleQuad_cone_lt {c u v : ℝ} (hc12 : 1 / 2 < c)
    (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 < v)
    (hq : 4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) = 0) :
    (1 - 2 * u) ^ 2 < 2 * (2 * v - 1) ^ 2 := by
  have hid : 4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) =
      2 * (2 * c - 1) * ((1 - 2 * u) + 2 * (2 * v - 1)) -
        (2 * (2 * v - 1) ^ 2 - (1 - 2 * u) ^ 2) := by
    ring
  have hpos : 0 < 2 * (2 * c - 1) * ((1 - 2 * u) + 2 * (2 * v - 1)) := by
    have h1 : 0 < 2 * c - 1 := by linarith only [hc12]
    have h2 : 0 < (1 - 2 * u) + 2 * (2 * v - 1) := by linarith only [hu12, hv12]
    positivity
  linarith only [hq, hid, hpos]

private lemma straddleQuad_cone_offsets {c u v : ℝ} (hu12 : u ≤ 1 / 2) (hv12 : 1 / 2 < v)
    (hq : 4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) = 0) :
    let a := 1 - 2 * u
    let b := 2 * v - 1
    c - u = (a ^ 2 + 4 * a * b + 2 * b ^ 2) / (4 * (a + 2 * b)) ∧
      v - c = (a ^ 2 + 2 * a * b + 2 * b ^ 2) / (4 * (a + 2 * b)) := by
  intro a b
  have hden : a + 2 * b ≠ 0 := by dsimp only [a, b]; linarith only [hu12, hv12]
  have hid : 2 * (2 * c - 1) * (a + 2 * b) = 2 * b ^ 2 - a ^ 2 := by
    have h1 : 4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) =
        2 * (2 * c - 1) * (a + 2 * b) - (2 * b ^ 2 - a ^ 2) := by
      dsimp only [a, b]; ring
    linarith only [hq, h1]
  have ha : 2 * u = 1 - a := by dsimp only [a]; ring
  have hb : 2 * v = 1 + b := by dsimp only [b]; ring
  constructor <;> rw [eq_div_iff (mul_ne_zero (by norm_num) hden)] <;>
    nlinarith only [hid, ha, hb]

private lemma v1_cone_bounds {n k : ℕ} (hin : inV1Locus n k) (hD1 : 1 ≤ n - 2 * k - 2) :
    let D := n - 2 * k - 2
    let c := v1Root n k
    let u := 2 * (k : ℝ) * c / (2 * (k : ℝ) + 1)
    let v := ((D : ℝ) * c + 3 / 4) / ((D : ℝ) + 1)
    1 / 2 < c ∧ c < 3 / 4 ∧ 0 < u ∧ u ≤ 1 / 2 ∧ 1 / 2 < v ∧ v < 3 / 4 ∧
      (1 - 2 * u) ^ 2 < 2 * (2 * v - 1) ^ 2 ∧
      4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) = 0 ∧
      2 * straddleHalfCost k D u v = v1Cost n k := by
  intro D c u v
  obtain ⟨hc12, hc34, _, hu12, _, _, _, hq, hcost⟩ :=
    (straddleQuad_v1_iff hin.1 hin.2.1).2 hin
  have hc12' : 1 / 2 < c := hc12
  have hc34' : c < 3 / 4 := hc34
  have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hin.1
  have hD_r : (1 : ℝ) ≤ D := Nat.one_le_cast.mpr hD1
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hv_gt : 1 / 2 < v := by
    dsimp only [v]; rw [lt_div_iff₀ (by positivity)]; nlinarith only [hc12', hD_r]
  have hv_lt : v < 3 / 4 := by
    dsimp only [v]; rw [div_lt_iff₀ (by positivity)]; nlinarith only [hc34', hD_r]
  have hq' : 4 * c * (4 * v - 2 * u - 1) - (8 * v ^ 2 - 4 * u ^ 2 - 1) = 0 := by
    rw [straddleQuad_def] at hq; exact hq
  exact ⟨hc12, hc34, hu_pos, hu12, hv_gt, hv_lt,
    straddleQuad_cone_lt hc12 hu12 hv_gt hq', hq', hcost⟩

private lemma hf'0_alg {p D a b u₁ v₁ cu vc du dv : ℝ} (hp : p ≠ 0) (hD : D ≠ 0)
    (hden : a + 2 * b ≠ 0) (hu : u₁ = cu * (2 * p)) (hv : 3 / 4 - v₁ = vc * D)
    (hcu : cu = (a ^ 2 + 4 * a * b + 2 * b ^ 2) / (4 * (a + 2 * b)))
    (hvc : vc = (a ^ 2 + 2 * a * b + 2 * b ^ 2) / (4 * (a + 2 * b))) :
    2 * (u₁ ^ 2 * du / (8 * p ^ 2) + halfVarABDeriv a b (-2 * du) (2 * dv) -
      (3 / 4 - v₁) ^ 2 * dv / D ^ 2) = 0 := by
  rw [hu, hv, hcu, hvc, halfVarABDeriv]; field_simp [hp, hD, hden]; ring

private lemma v1_midpoint_opt_step {n k : ℕ} (_hk : 1 ≤ k) (_hkN : k + 1 < n / 2)
    (hin : inV1Locus n (k + 1)) (hD1 : 1 ≤ n - 2 * (k + 1) - 2) {u_m v_m : ℝ}
    (hu0 : 0 ≤ u_m) (hu12 : u_m ≤ 1 / 2) (hv12 : 1 / 2 < v_m) (hv34 : v_m < 3 / 4)
    (hcone_m : (1 - 2 * u_m) ^ 2 < 2 * (2 * v_m - 1) ^ 2) :
    let p := k + 1
    let D := n - 2 * (k + 1) - 2
    v1Cost n (k + 1) ≤ 2 * straddleHalfCost p D u_m v_m := by
  intro p D
  have hp_ne : (p : ℝ) ≠ 0 := by positivity
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨_, _, hu1_pos, hu1_12, hv1_strict, hv1_lt34, hcone₁, hq1', hcost1⟩ :=
    v1_cone_bounds hin hD1
  let c₁ := v1Root n (k + 1)
  let u₁ := 2 * (p : ℝ) * c₁ / (2 * (p : ℝ) + 1)
  let v₁ := ((D : ℝ) * c₁ + 3 / 4) / ((D : ℝ) + 1)
  let a₁ := 1 - 2 * u₁; let b₁ := 2 * v₁ - 1
  let a_m := 1 - 2 * u_m; let b_m := 2 * v_m - 1
  let da := a_m - a₁; let db := b_m - b₁
  let u : ℝ → ℝ := fun t ↦ u₁ + t * (u_m - u₁)
  let v : ℝ → ℝ := fun t ↦ v₁ + t * (v_m - v₁)
  let f : ℝ → ℝ := fun t ↦
    2 * ((u t) ^ 3 / (24 * (p : ℝ) ^ 2) + halfVarAB (a₁ + t * da) (b₁ + t * db) +
      (3 / 4 - v t) ^ 3 / (3 * (D : ℝ) ^ 2))
  let f' : ℝ → ℝ := fun t ↦
    2 * ((u t) ^ 2 * (u_m - u₁) / (8 * (p : ℝ) ^ 2) +
      halfVarABDeriv (a₁ + t * da) (b₁ + t * db) da db -
      (3 / 4 - v t) ^ 2 * (v_m - v₁) / (D : ℝ) ^ 2)
  let f'' : ℝ → ℝ := fun t ↦
    2 * ((u t) * (u_m - u₁) ^ 2 / (4 * (p : ℝ) ^ 2) +
      halfVarABDeriv2 (a₁ + t * da) (b₁ + t * db) da db +
      2 * (3 / 4 - v t) * (v_m - v₁) ^ 2 / (D : ℝ) ^ 2)
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ a₁ + t * da ∧ 0 < b₁ + t * db ∧ (a₁ + t * da) ^ 2 < 2 * (b₁ + t * db) ^ 2 ∧
      0 ≤ u t ∧ v t ≤ 3 / 4 := fun t ht ↦ by
    have hc := cone_convex_segment (a₀ := a₁) (b₀ := b₁) (a₁ := a_m) (b₁ := b_m)
      (sub_nonneg.mpr (by linarith only [hu1_12])) (sub_pos.mpr (by linarith only [hv1_strict]))
      hcone₁ (sub_nonneg.mpr (by linarith only [hu12])) (sub_pos.mpr (by linarith only [hv12]))
      hcone_m ht.1 ht.2
    have h1 : a₁ + t * da = (1 - t) * a₁ + t * a_m := by dsimp only [da]; ring
    have h2 : b₁ + t * db = (1 - t) * b₁ + t * b_m := by dsimp only [db]; ring
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hu_nn : 0 ≤ u t := by rw [show u t = (1 - t) * u₁ + t * u_m by dsimp only [u]; ring]
                               nlinarith only [h1t, ht.1, hu1_pos, hu0]
    have hv_le : v t ≤ 3 / 4 := by rw [show v t = (1 - t) * v₁ + t * v_m by dsimp only [v]; ring]
                                   nlinarith only [h1t, ht.1, hv1_lt34, hv34]
    exact ⟨h1 ▸ hc.1, h2 ▸ hc.2.1, h1 ▸ h2 ▸ hc.2.2, hu_nn, hv_le⟩
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' t) t := fun t ht ↦ by
    have hs := hseg t ht
    have hden : a₁ + t * da + 2 * (b₁ + t * db) ≠ 0 := by linarith only [hs.1, hs.2.1]
    have hu_d := hasDerivAt_affine u₁ (u_m - u₁) t
    have hv_d := hasDerivAt_affine v₁ (v_m - v₁) t
    have hL : HasDerivAt (fun s ↦ (u s) ^ 3 / (24 * (p : ℝ) ^ 2))
        ((u t) ^ 2 * (u_m - u₁) / (8 * (p : ℝ) ^ 2)) t := by
      refine ((hu_d.pow 3).div_const (24 * (p : ℝ) ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [hp_ne]; ring
    have hR : HasDerivAt (fun s ↦ (3 / 4 - v s) ^ 3 / (3 * (D : ℝ) ^ 2))
        (-((3 / 4 - v t) ^ 2 * (v_m - v₁) / (D : ℝ) ^ 2)) t := by
      have hsub : HasDerivAt (fun s ↦ 3 / 4 - v s) (-(v_m - v₁)) t :=
        ((hasDerivAt_const t (3 / 4 : ℝ)).sub hv_d).congr_deriv (by ring)
      refine ((hsub.pow 3).div_const (3 * (D : ℝ) ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [hD_ne]
    change HasDerivAt (fun s ↦ 2 * _) (f' t) t
    refine (((hL.add (hasDerivAt_halfVarAB a₁ b₁ da db t hden)).add hR).const_mul 2).congr_deriv
      ?_
    dsimp only [f']; ring
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have hs := hseg t ht
    have hden : a₁ + t * da + 2 * (b₁ + t * db) ≠ 0 := by linarith only [hs.1, hs.2.1]
    have hu_d := hasDerivAt_affine u₁ (u_m - u₁) t
    have hv_d := hasDerivAt_affine v₁ (v_m - v₁) t
    have hL : HasDerivAt (fun s ↦ (u s) ^ 2 * (u_m - u₁) / (8 * (p : ℝ) ^ 2))
        ((u t) * (u_m - u₁) ^ 2 / (4 * (p : ℝ) ^ 2)) t := by
      refine (((hu_d.pow 2).mul_const (u_m - u₁)).div_const (8 * (p : ℝ) ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [hp_ne]; ring
    have hR : HasDerivAt (fun s ↦ (3 / 4 - v s) ^ 2 * (v_m - v₁) / (D : ℝ) ^ 2)
        (-(2 * (3 / 4 - v t) * (v_m - v₁) ^ 2 / (D : ℝ) ^ 2)) t := by
      have hsub : HasDerivAt (fun s ↦ 3 / 4 - v s) (-(v_m - v₁)) t :=
        ((hasDerivAt_const t (3 / 4 : ℝ)).sub hv_d).congr_deriv (by ring)
      refine (((hsub.pow 2).mul_const (v_m - v₁)).div_const ((D : ℝ) ^ 2)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.reduceSub]; field_simp [hD_ne]
    change HasDerivAt (fun s ↦ 2 * _) (f'' t) t
    refine (((hL.add (hasDerivAt_halfVarABDeriv a₁ b₁ da db t hden)).sub hR).const_mul
      2).congr_deriv ?_
    dsimp only [f'']; ring
  have hcont : ContinuousOn f (Icc 0 1) := fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn f' (Icc 0 1) := fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt
  have hf'0 : f' 0 = 0 := by
    obtain ⟨hcu_sub, hvc_sub⟩ := straddleQuad_cone_offsets hu1_12 hv1_strict hq1'
    have hcu_u : u₁ = (c₁ - u₁) * (2 * (p : ℝ)) := by
      have h2p1 : 2 * (p : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [u₁]; field_simp [h2p1]; ring
    have hvc_D : 3 / 4 - v₁ = (v₁ - c₁) * (D : ℝ) := by
      have hD1' : (D : ℝ) + 1 ≠ 0 := by positivity
      dsimp only [v₁]; field_simp [hD1']; ring
    have hden1 : a₁ + 2 * b₁ ≠ 0 := by dsimp only [a₁, b₁]; linarith only [hu1_12, hv1_strict]
    dsimp only [f', u, v]; simp only [zero_mul, add_zero]
    rw [show da = -2 * (u_m - u₁) by dsimp only [da, a_m, a₁]; ring,
      show db = 2 * (v_m - v₁) by dsimp only [db, b_m, b₁]; ring]
    exact hf'0_alg hp_ne hD_ne hden1 hcu_u hvc_D hcu_sub hvc_sub
  have hf'' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ f'' t := fun t ht ↦ by
    have hs := hseg t (Ioo_subset_Icc_self ht)
    have hM := (halfVarABDeriv2_nonneg hs.1 hs.2.1 hs.2.2.1 (da := da) (db := db)).1
    have hL : 0 ≤ (u t) * (u_m - u₁) ^ 2 / (4 * (p : ℝ) ^ 2) := by
      have := hs.2.2.2.1; positivity
    have hR : 0 ≤ 2 * (3 / 4 - v t) * (v_m - v₁) ^ 2 / (D : ℝ) ^ 2 := by
      have : 0 ≤ 3 / 4 - v t := sub_nonneg.mpr hs.2.2.2.2; positivity
    dsimp only [f'']; linarith only [hM, hL, hR]
  have hle := mvt_nonneg_of_deriv2 hcont hcont'
    (fun t ht ↦ hd1 t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hd2 t (Ioo_subset_Icc_self ht)) hf'0 hf''
  have hf0 : f 0 = v1Cost n (k + 1) := by
    rw [← hcost1, straddleHalfCost_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      halfIntervalVariance_eq_halfVarAB hu1_pos.le hu1_12 hv1_strict.le hv1_lt34.le
        (hu1_12.trans_lt hv1_strict)]
    dsimp only [f, u, v, u₁, v₁, p, D, a₁, b₁, c₁]; simp only [zero_mul, add_zero]
  have hf1 : f 1 = 2 * straddleHalfCost p D u_m v_m := by
    rw [straddleHalfCost_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      halfIntervalVariance_eq_halfVarAB hu0 hu12 hv12.le hv34.le (hu12.trans_lt hv12)]
    dsimp only [f, u, v, da, db, a₁, b₁, a_m, b_m]; simp only [one_mul, add_sub_cancel]
  linarith only [hle, hf0, hf1]

private lemma v1_midpoint_cost_lt {n k : ℕ} (hin0 : inV1Locus n k) (hin2 : inV1Locus n (k + 2)) :
    let p₀ := k
    let p₂ := k + 2
    let D₀ := n - 2 * k - 2
    let D₂ := n - 2 * (k + 2) - 2
    let u₀ := 2 * (p₀ : ℝ) * v1Root n k / (2 * (p₀ : ℝ) + 1)
    let v₀ := ((D₀ : ℝ) * v1Root n k + 3 / 4) / ((D₀ : ℝ) + 1)
    let u₂ := 2 * (p₂ : ℝ) * v1Root n (k + 2) / (2 * (p₂ : ℝ) + 1)
    let v₂ := ((D₂ : ℝ) * v1Root n (k + 2) + 3 / 4) / ((D₂ : ℝ) + 1)
    2 * straddleHalfCost (k + 1) (n - 2 * (k + 1) - 2) ((u₀ + u₂) / 2) ((v₀ + v₂) / 2) <
      (v1Cost n k + v1Cost n (k + 2)) / 2 := by
  intro p₀ p₂ D₀ D₂ u₀ v₀ u₂ v₂
  have hk0 : 1 ≤ k := hin0.1
  have hD₂ : 1 ≤ D₂ := by have h3 := hin2.2.2.1; dsimp only [D₂]; omega
  have hD₀ : 5 ≤ D₀ := by dsimp only [D₀]; omega
  have hp₀ : 1 ≤ p₀ := hin0.1
  have hp₂ : 1 ≤ p₂ := by dsimp only [p₂]; omega
  have hD_avg : ((D₀ : ℝ) + (D₂ : ℝ)) / 2 = ((n - 2 * (k + 1) - 2 : ℕ) : ℝ) := by
    have hsum : D₀ + D₂ = 2 * (n - 2 * (k + 1) - 2) := by
      have h3 := hin2.2.2.1; dsimp only [D₀, D₂]; omega
    have h1 : (D₀ : ℝ) + (D₂ : ℝ) = 2 * ((n - 2 * (k + 1) - 2 : ℕ) : ℝ) := by exact_mod_cast hsum
    linarith only [h1]
  have hp_avg : ((p₀ : ℝ) + (p₂ : ℝ)) / 2 = ((k + 1 : ℕ) : ℝ) := by
    dsimp only [p₀, p₂]; push_cast; ring
  obtain ⟨_, _, hu0_pos, hu0_12, hv0_gt, hv0_lt, hcone0, _, hcost0⟩ :=
    v1_cone_bounds hin0 (by dsimp only [D₀] at hD₀; omega)
  obtain ⟨_, _, hu2_pos, hu2_12, hv2_gt, hv2_lt, hcone2, _, hcost2⟩ :=
    v1_cone_bounds hin2 hD₂
  let a₀ := 1 - 2 * u₀; let b₀ := 2 * v₀ - 1
  let a₂ := 1 - 2 * u₂; let b₂ := 2 * v₂ - 1
  let da := a₂ - a₀; let db := b₂ - b₀
  let dp : ℝ := (p₂ : ℝ) - (p₀ : ℝ); let dD : ℝ := (D₂ : ℝ) - (D₀ : ℝ)
  let du : ℝ := u₂ - u₀; let dv : ℝ := v₂ - v₀
  let p : ℝ → ℝ := fun t ↦ (p₀ : ℝ) + t * dp
  let D : ℝ → ℝ := fun t ↦ (D₀ : ℝ) + t * dD
  let u : ℝ → ℝ := fun t ↦ u₀ + t * du
  let v : ℝ → ℝ := fun t ↦ v₀ + t * dv
  let h : ℝ → ℝ := fun t ↦
    (u t) ^ 3 / (24 * (p t) ^ 2) + halfVarAB (a₀ + t * da) (b₀ + t * db) +
      (3 / 4 - v t) ^ 3 / (3 * (D t) ^ 2)
  let h' : ℝ → ℝ := fun t ↦
    ((u t) ^ 2 * (3 * du * p t - 2 * u t * dp) / (p t) ^ 3) / 24 +
      halfVarABDeriv (a₀ + t * da) (b₀ + t * db) da db +
      ((3 / 4 - v t) ^ 2 * (3 * (-dv) * D t - 2 * (3 / 4 - v t) * dD) / (D t) ^ 3) / 3
  let h'' : ℝ → ℝ := fun t ↦
    (6 * ((p₀ : ℝ) * u₂ - (p₂ : ℝ) * u₀) ^ 2 * u t / (p t) ^ 4) / 24 +
      halfVarABDeriv2 (a₀ + t * da) (b₀ + t * db) da db +
      (6 * ((D₀ : ℝ) * (3 / 4 - v₂) - (D₂ : ℝ) * (3 / 4 - v₀)) ^ 2 *
        (3 / 4 - v t) / (D t) ^ 4) / 3
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      0 ≤ a₀ + t * da ∧ 0 < b₀ + t * db ∧ (a₀ + t * da) ^ 2 < 2 * (b₀ + t * db) ^ 2 ∧
      0 < u t ∧ v t < 3 / 4 ∧ 1 ≤ p t ∧ 1 ≤ D t := fun t ht ↦ by
    have hc := cone_convex_segment (a₀ := a₀) (b₀ := b₀) (a₁ := a₂) (b₁ := b₂)
      (sub_nonneg.mpr (by linarith only [hu0_12])) (sub_pos.mpr (by linarith only [hv0_gt]))
      hcone0 (sub_nonneg.mpr (by linarith only [hu2_12])) (sub_pos.mpr (by linarith only [hv2_gt]))
      hcone2 ht.1 ht.2
    have h1 : a₀ + t * da = (1 - t) * a₀ + t * a₂ := by dsimp only [da]; ring
    have h2 : b₀ + t * db = (1 - t) * b₀ + t * b₂ := by dsimp only [db]; ring
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hu_pos : 0 < u t := by
      rw [show u t = (1 - t) * u₀ + t * u₂ by dsimp only [u, du]; ring]
      rcases eq_or_lt_of_le ht.1 with rfl | htp
      · linarith only [hu0_pos]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg h1t hu0_pos.le) (mul_pos htp hu2_pos)
    have hv_lt : v t < 3 / 4 := by
      rw [show v t = (1 - t) * v₀ + t * v₂ by dsimp only [v, dv]; ring]
      have hdiff0 : 0 ≤ (1 - t) * (3 / 4 - v₀) := mul_nonneg h1t (sub_pos.mpr hv0_lt).le
      have hpos : 0 < (1 - t) * (3 / 4 - v₀) + t * (3 / 4 - v₂) := by
        rcases eq_or_lt_of_le ht.1 with rfl | htp
        · linarith only [hv0_lt]
        · exact add_pos_of_nonneg_of_pos hdiff0 (mul_pos htp (sub_pos.mpr hv2_lt))
      linarith only [hpos]
    have hp_ge : 1 ≤ p t := by
      rw [show p t = (1 - t) * (p₀ : ℝ) + t * (p₂ : ℝ) by dsimp only [p, dp]; ring]
      have hp0r : (1 : ℝ) ≤ p₀ := Nat.one_le_cast.mpr hp₀
      have hp2r : (1 : ℝ) ≤ p₂ := Nat.one_le_cast.mpr hp₂
      nlinarith only [h1t, ht.1, hp0r, hp2r]
    have hD_ge : 1 ≤ D t := by
      rw [show D t = (1 - t) * (D₀ : ℝ) + t * (D₂ : ℝ) by dsimp only [D, dD]; ring]
      have hD0r : (1 : ℝ) ≤ D₀ := by exact_mod_cast (by omega : 1 ≤ D₀)
      have hD2r : (1 : ℝ) ≤ D₂ := Nat.one_le_cast.mpr hD₂
      nlinarith only [h1t, ht.1, hD0r, hD2r]
    exact ⟨h1 ▸ hc.1, h2 ▸ hc.2.1, h1 ▸ h2 ▸ hc.2.2, hu_pos, hv_lt, hp_ge, hD_ge⟩
  have hd1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h (h' t) t := fun t ht ↦ by
    have hs := hseg t ht
    have hden : a₀ + t * da + 2 * (b₀ + t * db) ≠ 0 := by linarith only [hs.1, hs.2.1]
    have hp_ne : p t ≠ 0 := by linarith only [hs.2.2.2.2.2.1]
    have hD_ne : D t ≠ 0 := by linarith only [hs.2.2.2.2.2.2]
    have hL := (hasDerivAt_invSq_cube (p₀ : ℝ) (p₂ : ℝ) u₀ u₂ t hp_ne).div_const 24
    have hM := hasDerivAt_halfVarAB a₀ b₀ da db t hden
    have hR :=
      (hasDerivAt_invSq_cube (D₀ : ℝ) (D₂ : ℝ) (3 / 4 - v₀) (3 / 4 - v₂) t hD_ne).div_const 3
    have heq_f : h = fun s ↦
        (u₀ + s * (u₂ - u₀)) ^ 3 / ((p₀ : ℝ) + s * ((p₂ : ℝ) - (p₀ : ℝ))) ^ 2 / 24 +
        halfVarAB (a₀ + s * da) (b₀ + s * db) +
        ((3 / 4 - v₀) + s * ((3 / 4 - v₂) - (3 / 4 - v₀))) ^ 3 /
          ((D₀ : ℝ) + s * ((D₂ : ℝ) - (D₀ : ℝ))) ^ 2 / 3 := by
      ext s; dsimp only [h, u, du, p, dp, v, dv, D, dD]
      rw [div_div, div_div, mul_comm _ (24 : ℝ), mul_comm _ (3 : ℝ),
        show 3 / 4 - (v₀ + s * (v₂ - v₀)) = (3 / 4 - v₀) + s * ((3 / 4 - v₂) - (3 / 4 - v₀))
          by ring]
    rw [heq_f]
    refine ((hL.add hM).add hR).congr_deriv ?_
    dsimp only [h', u, du, p, dp, v, dv, D, dD]
    rw [show 3 / 4 - (v₀ + t * (v₂ - v₀)) = (3 / 4 - v₀) + t * ((3 / 4 - v₂) - (3 / 4 - v₀))
      by ring, show -(v₂ - v₀) = (3 / 4 - v₂) - (3 / 4 - v₀) by ring]
  have hd2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt h' (h'' t) t := fun t ht ↦ by
    have hs := hseg t ht
    have hden : a₀ + t * da + 2 * (b₀ + t * db) ≠ 0 := by linarith only [hs.1, hs.2.1]
    have hp_ne : p t ≠ 0 := by linarith only [hs.2.2.2.2.2.1]
    have hD_ne : D t ≠ 0 := by linarith only [hs.2.2.2.2.2.2]
    have hL := (hasDerivAt_invSq_cube_deriv (p₀ : ℝ) (p₂ : ℝ) u₀ u₂ t hp_ne).div_const 24
    have hM := hasDerivAt_halfVarABDeriv a₀ b₀ da db t hden
    have hR := (hasDerivAt_invSq_cube_deriv (D₀ : ℝ) (D₂ : ℝ)
      (3 / 4 - v₀) (3 / 4 - v₂) t hD_ne).div_const 3
    have heq_f' : h' = fun s ↦
        ((u₀ + s * (u₂ - u₀)) ^ 2 * (3 * (u₂ - u₀) * ((p₀ : ℝ) + s * ((p₂ : ℝ) - (p₀ : ℝ))) -
          2 * (u₀ + s * (u₂ - u₀)) * ((p₂ : ℝ) - (p₀ : ℝ))) /
          ((p₀ : ℝ) + s * ((p₂ : ℝ) - (p₀ : ℝ))) ^ 3) / 24 +
        halfVarABDeriv (a₀ + s * da) (b₀ + s * db) da db +
        (((3 / 4 - v₀) + s * ((3 / 4 - v₂) - (3 / 4 - v₀))) ^ 2 *
          (3 * ((3 / 4 - v₂) - (3 / 4 - v₀)) * ((D₀ : ℝ) + s * ((D₂ : ℝ) - (D₀ : ℝ))) -
            2 * ((3 / 4 - v₀) + s * ((3 / 4 - v₂) - (3 / 4 - v₀))) *
              ((D₂ : ℝ) - (D₀ : ℝ))) /
          ((D₀ : ℝ) + s * ((D₂ : ℝ) - (D₀ : ℝ))) ^ 3) / 3 := by
      ext s; dsimp only [h', u, du, p, dp, v, dv, D, dD]
      rw [show 3 / 4 - (v₀ + s * (v₂ - v₀)) = (3 / 4 - v₀) + s * ((3 / 4 - v₂) - (3 / 4 - v₀))
        by ring, show -(v₂ - v₀) = (3 / 4 - v₂) - (3 / 4 - v₀) by ring]
    rw [heq_f']
    refine ((hL.add hM).add hR).congr_deriv ?_
    dsimp only [h'', u, du, p, dp, v, dv, D, dD]
    rw [show 3 / 4 - (v₀ + t * (v₂ - v₀)) = (3 / 4 - v₀) + t * ((3 / 4 - v₂) - (3 / 4 - v₀))
      by ring, show (D₀ : ℝ) * (3 / 4 - v₂) - (D₂ : ℝ) * (3 / 4 - v₀) =
      (D₀ : ℝ) * ((3 / 4 - v₂) - (3 / 4 - v₀)) - ((D₂ : ℝ) - (D₀ : ℝ)) * (3 / 4 - v₀) by ring]
  have hcont : ContinuousOn h (Icc 0 1) := fun t ht ↦ (hd1 t ht).continuousAt.continuousWithinAt
  have hcont' : ContinuousOn h' (Icc 0 1) := fun t ht ↦ (hd2 t ht).continuousAt.continuousWithinAt
  have hf'' : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < h'' t := fun t ht ↦ by
    have hs := hseg t (Ioo_subset_Icc_self ht)
    have hM := halfVarABDeriv2_nonneg hs.1 hs.2.1 hs.2.2.1 (da := da) (db := db)
    have hL_nn : 0 ≤ (6 * ((p₀ : ℝ) * u₂ - (p₂ : ℝ) * u₀) ^ 2 * u t / (p t) ^ 4) / 24 := by
      have hu_p := hs.2.2.2.1; have hp_p : 0 < p t := by linarith only [hs.2.2.2.2.2.1]
      positivity
    have hR_nn : 0 ≤ (6 * ((D₀ : ℝ) * (3 / 4 - v₂) - (D₂ : ℝ) * (3 / 4 - v₀)) ^ 2 *
        (3 / 4 - v t) / (D t) ^ 4) / 3 := by
      have hv_p : 0 < 3 / 4 - v t := sub_pos.mpr hs.2.2.2.2.1
      have hD_p : 0 < D t := by linarith only [hs.2.2.2.2.2.2]
      positivity
    by_cases hzero : da = 0 ∧ db = 0
    · have hu_eq : u₂ = u₀ := by dsimp only [da, a₂, a₀] at hzero; linarith only [hzero.1]
      have hne : (p₀ : ℝ) * u₂ - (p₂ : ℝ) * u₀ ≠ 0 := by
        rw [hu_eq]
        have hp_diff : (p₂ : ℝ) - (p₀ : ℝ) = 2 := by dsimp only [p₀, p₂]; push_cast; ring
        nlinarith only [hu0_pos, hp_diff]
      have hL_pos : 0 < (6 * ((p₀ : ℝ) * u₂ - (p₂ : ℝ) * u₀) ^ 2 * u t / (p t) ^ 4) / 24 := by
        have hsq : 0 < ((p₀ : ℝ) * u₂ - (p₂ : ℝ) * u₀) ^ 2 := sq_pos_of_ne_zero hne
        have hu_p := hs.2.2.2.1; have hp_p : 0 < p t := by linarith only [hs.2.2.2.2.2.1]
        positivity
      dsimp only [h'']; linarith only [hL_pos, hM.1, hR_nn]
    · have hM_pos : 0 < halfVarABDeriv2 (a₀ + t * da) (b₀ + t * db) da db :=
        lt_of_le_of_ne hM.1 fun heq ↦ hzero (hM.2.mp heq.symm)
      dsimp only [h'']; linarith only [hL_nn, hM_pos, hR_nn]
  have hlt := mvt_midpoint_lt_of_deriv2_pos hcont hcont'
    (fun t ht ↦ hd1 t (Ioo_subset_Icc_self ht))
    (fun t ht ↦ hd2 t (Ioo_subset_Icc_self ht)) hf''
  have hh0 : 2 * h 0 = v1Cost n k := by
    rw [← hcost0, straddleHalfCost_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      halfIntervalVariance_eq_halfVarAB hu0_pos.le hu0_12 hv0_gt.le hv0_lt.le
        (hu0_12.trans_lt hv0_gt)]
    dsimp only [h, u, v, p, D, u₀, v₀, p₀, D₀, a₀, b₀]; simp only [zero_mul, add_zero]
  have hh1 : 2 * h 1 = v1Cost n (k + 2) := by
    rw [← hcost2, straddleHalfCost_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
      halfIntervalVariance_eq_halfVarAB hu2_pos.le hu2_12 hv2_gt.le hv2_lt.le
        (hu2_12.trans_lt hv2_gt)]
    dsimp only [h, u, v, p, D, da, db, dp, dD, du, dv, u₀, v₀, u₂, v₂, p₀, p₂, D₀, D₂,
      a₀, b₀, a₂, b₂]; simp only [one_mul, add_sub_cancel]
  have hh_mid : 2 * h (1 / 2) =
      2 * straddleHalfCost (k + 1) (n - 2 * (k + 1) - 2) ((u₀ + u₂) / 2) ((v₀ + v₂) / 2) := by
    have hu_mid : u (1 / 2) = (u₀ + u₂) / 2 := by dsimp only [u, du]; ring
    have hv_mid : v (1 / 2) = (v₀ + v₂) / 2 := by dsimp only [v, dv]; ring
    have hp_mid : p (1 / 2) = ((k + 1 : ℕ) : ℝ) := by dsimp only [p, dp]; rw [← hp_avg]; ring
    have hD_mid : D (1 / 2) = ((n - 2 * (k + 1) - 2 : ℕ) : ℝ) := by
      dsimp only [D, dD]; rw [← hD_avg]; ring
    have ha_mid : a₀ + (1 / 2 : ℝ) * da = 1 - 2 * ((u₀ + u₂) / 2) := by
      dsimp only [da, a₀, a₂]; ring
    have hb_mid : b₀ + (1 / 2 : ℝ) * db = 2 * ((v₀ + v₂) / 2) - 1 := by
      dsimp only [db, b₀, b₂]; ring
    have hu_m12 : (u₀ + u₂) / 2 ≤ 1 / 2 := by linarith only [hu0_12, hu2_12]
    have hv_m12 : 1 / 2 ≤ (v₀ + v₂) / 2 := by linarith only [hv0_gt, hv2_gt]
    have hD1_ne : n - 2 * (k + 1) - 2 ≠ 0 := by have h3 := hin2.2.2.1; omega
    rw [straddleHalfCost_def,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by positivity)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hD1_ne),
      halfIntervalVariance_eq_halfVarAB (by linarith only [hu0_pos, hu2_pos]) hu_m12 hv_m12
        (by linarith only [hv0_lt, hv2_lt]) (hu_m12.trans_lt (by linarith only [hv0_gt, hv2_gt]))]
    dsimp only [h]; rw [hu_mid, hv_mid, hp_mid, hD_mid, ha_mid, hb_mid]
  linarith only [hlt, hh0, hh1, hh_mid]

/-- Strict discrete midpoint convexity of `v1Cost n` on `inV1Locus n`:
whenever `inV1Locus n k` and `inV1Locus n (k + 2)`,
`2 * v1Cost n (k + 1) < v1Cost n k + v1Cost n (k + 2)`. -/
theorem v1Cost_strict_midpoint_convex {n k : ℕ} (hin0 : inV1Locus n k)
    (hin2 : inV1Locus n (k + 2)) :
    2 * v1Cost n (k + 1) < v1Cost n k + v1Cost n (k + 2) := by
  have hin1 : inV1Locus n (k + 1) := inV1Locus_interval hin0 hin2 (by omega) (by omega)
  have hD0_ge : 1 ≤ n - 2 * k - 2 := by have h1 := hin2.2.1; omega
  have hD1_ge : 1 ≤ n - 2 * (k + 1) - 2 := by have h1 := hin2.2.1; omega
  have hD2_ge : 1 ≤ n - 2 * (k + 2) - 2 := by have hk1 := hin0.1; have h3 := hin2.2.2.1; omega
  let u₀ := 2 * (k : ℝ) * v1Root n k / (2 * (k : ℝ) + 1)
  let v₀ := ((n - 2 * k - 2 : ℕ) * v1Root n k + 3 / 4) / ((n - 2 * k - 2 : ℕ) + 1)
  let u₂ := 2 * ((k + 2 : ℕ) : ℝ) * v1Root n (k + 2) / (2 * ((k + 2 : ℕ) : ℝ) + 1)
  let v₂ := ((n - 2 * (k + 2) - 2 : ℕ) * v1Root n (k + 2) + 3 / 4) /
    ((n - 2 * (k + 2) - 2 : ℕ) + 1)
  obtain ⟨_, _, hu0_pos, hu0_12, hv0_gt, hv0_lt, hcone0, _, _⟩ := v1_cone_bounds hin0 hD0_ge
  obtain ⟨_, _, hu2_pos, hu2_12, hv2_gt, hv2_lt, hcone2, _, _⟩ := v1_cone_bounds hin2 hD2_ge
  have hcone_m : (1 - 2 * ((u₀ + u₂) / 2)) ^ 2 < 2 * (2 * ((v₀ + v₂) / 2) - 1) ^ 2 := by
    let a₀ := 1 - 2 * u₀; let b₀ := 2 * v₀ - 1; let a₂ := 1 - 2 * u₂; let b₂ := 2 * v₂ - 1
    have hm := cone_convex_segment (a₀ := a₀) (b₀ := b₀) (a₁ := a₂) (b₁ := b₂) (t := 1 / 2)
      (by dsimp only [a₀]; linarith only [hu0_12]) (by dsimp only [b₀]; linarith only [hv0_gt])
      hcone0 (by dsimp only [a₂]; linarith only [hu2_12])
      (by dsimp only [b₂]; linarith only [hv2_gt]) hcone2 (by norm_num) (by norm_num)
    have h12_eq : (1 - (1 / 2 : ℝ)) * a₀ + (1 / 2 : ℝ) * a₂ = (a₀ + a₂) / 2 := by ring
    have h12_b : (1 - (1 / 2 : ℝ)) * b₀ + (1 / 2 : ℝ) * b₂ = (b₀ + b₂) / 2 := by ring
    have hm2 := hm.2.2
    rw [h12_eq, h12_b, show (a₀ + a₂) / 2 = 1 - 2 * ((u₀ + u₂) / 2) by dsimp only [a₀, a₂]; ring,
      show (b₀ + b₂) / 2 = 2 * ((v₀ + v₂) / 2) - 1 by dsimp only [b₀, b₂]; ring] at hm2
    exact hm2
  have hstep1 := v1_midpoint_opt_step hin0.1 hin1.2.1 hin1 hD1_ge
    (by linarith only [hu0_pos, hu2_pos]) (by linarith only [hu0_12, hu2_12])
    (by linarith only [hv0_gt, hv2_gt]) (by linarith only [hv0_lt, hv2_lt]) hcone_m
  have hstep2 := v1_midpoint_cost_lt hin0 hin2
  linarith only [hstep1, hstep2]

end Papers.arxiv_2207_14152
