module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jared Coleman, Evangelos Kranakis, Danny
   Krizanc, Oscar Morales-Ponce, "Delivery to Safety with Two Cooperating Robots",
   arXiv:2210.04080, https://arxiv.org/abs/2210.04080. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04080.SpiralAlg

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Refutation of Lemma 4.2 (`lm:vb_lower`) and Theorem 4.1 (`NoAxis / VisibleBoundary`)

This module proves that `spiralVisibleBoundaryAlg : NoAxisVisibleAlg` (constructed in
`Papers.arxiv_2210_04080.SpiralAlg`) has competitive ratio at most `2412 / 1000 = 2.412 < 1 + √2`
across every Bomb Squad instance `I` and every pair of disoriented local frames `O₁, O₂ : O(2)`.

This constructively refutes Lemma 4.2 (`lm:vb_lower`, `main.tex:440-476`) and Theorem 4.1
(`main.tex:430-437`, claiming optimal competitive ratio `1 + √2`) of Coleman, Kranakis, Krizanc,
and Morales-Ponce (`arXiv:2210.04080`) on standard Lean axioms.

## Main results

- `spiralVisibleBoundaryAlg_competitive`: `spiralVisibleBoundaryAlg` has competitive ratio at
  most `2412 / 1000`.
- `refute_lemma_vb_lower`: constructive disproof of Lemma 4.2 (`lm:vb_lower`, `main.tex:440-476`).
- `refute_theorem_vb_optimal`: constructive disproof of Theorem 4.1 (`main.tex:430-437`).
-/

public section

namespace Papers.arxiv_2210_04080

/-! ### Numeric exponential and polynomial certificates for CR ≤ `2412 / 1000 < 1 + √2` -/

private lemma exp_le_inv_one_sub {y : ℝ} (hy : y < 1) : Real.exp y ≤ (1 - y)⁻¹ := by
  have h1 : 0 < 1 - y := sub_pos.mpr hy
  have h2 : 1 - y ≤ (Real.exp y)⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-y)]
  simpa using inv_anti₀ h1 h2

private lemma exp_neg_le_inv_one_add {z : ℝ} (hz : 0 ≤ z) : Real.exp (-z) ≤ (1 + z)⁻¹ := by
  have h1 : 0 < 1 + z := by linarith
  have h2 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  rw [Real.exp_neg]
  exact inv_anti₀ h1 h2

private lemma spiral_exp_bound_215 {b : ℝ} (hb : 43 / 20 ≤ b) :
    Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) < 28 := by
  have hsq : (1903 / 1000 : ℝ) < Real.sqrt (b ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hx : 2 * Real.pi / Real.sqrt (b ^ 2 - 1) < 3 + 2 * (151 / 1000 : ℝ) := by
    have h1 : 2 * Real.pi / Real.sqrt (b ^ 2 - 1) < 2 * (31416 / 10000) / (1903 / 1000) :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
    linarith [show (2 : ℝ) * (31416 / 10000) / (1903 / 1000) < 3 + 2 * (151 / 1000) by norm_num]
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsplit : Real.exp (3 + 2 * (151 / 1000 : ℝ)) =
      (Real.exp 1) ^ 3 * (Real.exp (151 / 1000)) ^ 2 := by
    rw [Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (151 / 1000 : ℝ) ≤ (1 - 151 / 1000 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have h3 : (Real.exp 1) ^ 3 < (27183 / 10000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
  have h4 : (Real.exp (151 / 1000 : ℝ)) ^ 2 ≤ ((1 - 151 / 1000 : ℝ)⁻¹) ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  have h5 : Real.exp (3 + 2 * (151 / 1000 : ℝ)) < 28 := by
    rw [hsplit]
    have hmul : (Real.exp 1) ^ 3 * (Real.exp (151 / 1000)) ^ 2 ≤
        (27183 / 10000 : ℝ) ^ 3 * ((1 - 151 / 1000 : ℝ)⁻¹) ^ 2 :=
      mul_le_mul h3.le h4 (by positivity) (by positivity)
    linarith [show (27183 / 10000 : ℝ) ^ 3 * ((1 - 151 / 1000 : ℝ)⁻¹) ^ 2 < 28 by norm_num]
  exact lt_trans (Real.exp_lt_exp.mpr hx) h5

private lemma spiral_exp_bound_232 {b : ℝ} (hb : 58 / 25 ≤ b) :
    Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) < 21 := by
  have hsq : (2093 / 1000 : ℝ) < Real.sqrt (b ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hx : 2 * Real.pi / Real.sqrt (b ^ 2 - 1) < 3 + (3 / 1000 : ℝ) := by
    have h1 : 2 * Real.pi / Real.sqrt (b ^ 2 - 1) < 2 * (31416 / 10000) / (2093 / 1000) :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
    linarith [show (2 : ℝ) * (31416 / 10000) / (2093 / 1000) < 3 + 3 / 1000 by norm_num]
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsplit : Real.exp (3 + (3 / 1000 : ℝ)) = (Real.exp 1) ^ 3 * Real.exp (3 / 1000) := by
    rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (3 / 1000 : ℝ) ≤ (1 - 3 / 1000 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have h3 : (Real.exp 1) ^ 3 < (27183 / 10000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
  have h5 : Real.exp (3 + (3 / 1000 : ℝ)) < 21 := by
    rw [hsplit]
    have hmul : (Real.exp 1) ^ 3 * Real.exp (3 / 1000) ≤
        (27183 / 10000 : ℝ) ^ 3 * (1 - 3 / 1000 : ℝ)⁻¹ :=
      mul_le_mul h3.le h2 (Real.exp_pos _).le (by positivity)
    linarith [show (27183 / 10000 : ℝ) ^ 3 * (1 - 3 / 1000 : ℝ)⁻¹ < 21 by norm_num]
  exact lt_trans (Real.exp_lt_exp.mpr hx) h5

private lemma spiral_exp_bound_250 {b : ℝ} (hb : 5 / 2 ≤ b) :
    Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) < 16 := by
  have hsq : (2291 / 1000 : ℝ) < Real.sqrt (b ^ 2 - 1) := by
    rw [Real.lt_sqrt (by norm_num)]; nlinarith
  have hpi : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have hx : 2 * Real.pi / Real.sqrt (b ^ 2 - 1) < 3 + (-(257 / 1000) : ℝ) := by
    have h1 : 2 * Real.pi / Real.sqrt (b ^ 2 - 1) < 2 * (31416 / 10000) / (2291 / 1000) :=
      (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr (by nlinarith [Real.pi_pos])
    linarith [show (2 : ℝ) * (31416 / 10000) / (2291 / 1000) < 3 + -(257 / 1000) by norm_num]
  have he1 : Real.exp 1 < 27183 / 10000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsplit : Real.exp (3 + (-(257 / 1000) : ℝ)) =
      (Real.exp 1) ^ 3 * Real.exp (-(257 / 1000)) := by
    rw [Real.exp_add, ← Real.exp_nat_mul]; norm_num
  have h2 : Real.exp (-(257 / 1000 : ℝ)) ≤ (1 + 257 / 1000 : ℝ)⁻¹ :=
    exp_neg_le_inv_one_add (by norm_num)
  have h3 : (Real.exp 1) ^ 3 < (27183 / 10000 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
  have h5 : Real.exp (3 + (-(257 / 1000) : ℝ)) < 16 := by
    rw [hsplit]
    have hmul : (Real.exp 1) ^ 3 * Real.exp (-(257 / 1000)) ≤
        (27183 / 10000 : ℝ) ^ 3 * (1 + 257 / 1000 : ℝ)⁻¹ :=
      mul_le_mul h3.le h2 (Real.exp_pos _).le (by positivity)
    linarith [show (27183 / 10000 : ℝ) ^ 3 * (1 + 257 / 1000 : ℝ)⁻¹ < 16 by norm_num]
  exact lt_trans (Real.exp_lt_exp.mpr hx) h5

private lemma spiral_poly_outer {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 51 / 50)
    (houter : b ≤ 43 / 20 ∨ 77 / 20 ≤ b) :
    (1420 * a + 500) * b * (a + b) ≤
      2412 * a * (a + b + (23 / 25) * b * (b - a)) := by
  let A : ℝ := 2412 * a * (23 / 25) - (1420 * a + 500)
  let B : ℝ := 2412 * a * (1 - (23 / 25) * a) - (1420 * a + 500) * a
  let C : ℝ := 2412 * a ^ 2
  have hA : 0 < A := by dsimp only [A]; linarith
  have hident : 2412 * a * (a + b + (23 / 25) * b * (b - a)) - (1420 * a + 500) * b * (a + b) =
      A * b ^ 2 + B * b + C := by dsimp only [A, B, C]; ring
  rcases houter with hlo | hhi
  · have htaylor : A * b ^ 2 + B * b + C =
        (A * (43 / 20) ^ 2 + B * (43 / 20) + C) +
        (43 / 20 - b) * (-(2 * A * (43 / 20) + B)) + A * (43 / 20 - b) ^ 2 := by ring
    have hP0 : 0 ≤ A * (43 / 20) ^ 2 + B * (43 / 20) + C := by dsimp only [A, B, C]; nlinarith
    have hPb : 0 ≤ -(2 * A * (43 / 20) + B) := by dsimp only [A, B]; nlinarith
    have hnn : 0 ≤ A * b ^ 2 + B * b + C := by
      rw [htaylor]
      nlinarith [sq_nonneg (43 / 20 - b), mul_nonneg (sub_nonneg.mpr hlo) hPb]
    linarith
  · have htaylor : A * b ^ 2 + B * b + C =
        (A * (77 / 20) ^ 2 + B * (77 / 20) + C) +
        (b - 77 / 20) * (2 * A * (77 / 20) + B) + A * (b - 77 / 20) ^ 2 := by ring
    have hP0 : 0 ≤ A * (77 / 20) ^ 2 + B * (77 / 20) + C := by dsimp only [A, B, C]; nlinarith
    have hPb : 0 ≤ 2 * A * (77 / 20) + B := by dsimp only [A, B]; nlinarith
    have hnn : 0 ≤ A * b ^ 2 + B * b + C := by
      rw [htaylor]
      nlinarith [sq_nonneg (b - 77 / 20), mul_nonneg (sub_nonneg.mpr hhi) hPb]
    linarith

private lemma spiral_poly_z1 {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 51 / 50) (hb : b ≤ 58 / 25) :
    (1420 * a + 500) * b * (a + b) ≤
      2412 * a * (a + b + ((23 / 25) * b + (b - 1) / 56) * (b - a)) := by
  let t : ℝ := 23 / 25 + 1 / 56
  let A : ℝ := 2412 * a * t - (1420 * a + 500)
  let B : ℝ := 2412 * a * (1 - t * a - 1 / 56) - (1420 * a + 500) * a
  let C : ℝ := 2412 * a ^ 2 * (1 + 1 / 56)
  have hA : 0 < A := by dsimp only [A, t]; linarith
  have hident : 2412 * a * (a + b + ((23 / 25) * b + (b - 1) / 56) * (b - a)) -
      (1420 * a + 500) * b * (a + b) = A * b ^ 2 + B * b + C := by
    dsimp only [A, B, C, t]; ring
  have htaylor : A * b ^ 2 + B * b + C =
      (A * (58 / 25) ^ 2 + B * (58 / 25) + C) +
      (58 / 25 - b) * (-(2 * A * (58 / 25) + B)) + A * (58 / 25 - b) ^ 2 := by ring
  have hP0 : 0 ≤ A * (58 / 25) ^ 2 + B * (58 / 25) + C := by dsimp only [A, B, C, t]; nlinarith
  have hPb : 0 ≤ -(2 * A * (58 / 25) + B) := by dsimp only [A, B, t]; nlinarith
  have hnn : 0 ≤ A * b ^ 2 + B * b + C := by
    rw [htaylor]
    nlinarith [sq_nonneg (58 / 25 - b), mul_nonneg (sub_nonneg.mpr hb) hPb]
  linarith

private lemma spiral_poly_z2 {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 51 / 50) (hb : b ≤ 5 / 2) :
    (1420 * a + 500) * b * (a + b) ≤
      2412 * a * (a + b + ((23 / 25) * b + (b - 1) / 42) * (b - a)) := by
  let t : ℝ := 23 / 25 + 1 / 42
  let A : ℝ := 2412 * a * t - (1420 * a + 500)
  let B : ℝ := 2412 * a * (1 - t * a - 1 / 42) - (1420 * a + 500) * a
  let C : ℝ := 2412 * a ^ 2 * (1 + 1 / 42)
  have hA : 0 < A := by dsimp only [A, t]; linarith
  have hident : 2412 * a * (a + b + ((23 / 25) * b + (b - 1) / 42) * (b - a)) -
      (1420 * a + 500) * b * (a + b) = A * b ^ 2 + B * b + C := by
    dsimp only [A, B, C, t]; ring
  have htaylor : A * b ^ 2 + B * b + C =
      (A * (5 / 2) ^ 2 + B * (5 / 2) + C) +
      (5 / 2 - b) * (-(2 * A * (5 / 2) + B)) + A * (5 / 2 - b) ^ 2 := by ring
  have hP0 : 0 ≤ A * (5 / 2) ^ 2 + B * (5 / 2) + C := by dsimp only [A, B, C, t]; nlinarith
  have hPb : 0 ≤ -(2 * A * (5 / 2) + B) := by dsimp only [A, B, t]; nlinarith
  have hnn : 0 ≤ A * b ^ 2 + B * b + C := by
    rw [htaylor]
    nlinarith [sq_nonneg (5 / 2 - b), mul_nonneg (sub_nonneg.mpr hb) hPb]
  linarith

private lemma spiral_poly_z3 {a b : ℝ} (ha1 : 1 ≤ a) (ha2 : a ≤ 51 / 50) :
    (1420 * a + 500) * b * (a + b) ≤
      2412 * a * (a + b + ((51 / 50) * (23 / 25) * b) * (b - a)) := by
  let t : ℝ := (51 / 50) * (23 / 25)
  let A : ℝ := 2412 * a * t - (1420 * a + 500)
  let B : ℝ := 2412 * a * (1 - t * a) - (1420 * a + 500) * a
  let C : ℝ := 2412 * a ^ 2
  have hA : 340 ≤ A := by dsimp only [A, t]; linarith
  have hident : 2412 * a * (a + b + (t * b) * (b - a)) - (1420 * a + 500) * b * (a + b) =
      A * b ^ 2 + B * b + C := by dsimp only [A, B, C]; ring
  let b₀ : ℝ := 13 / 5
  let P0 : ℝ := A * b₀ ^ 2 + B * b₀ + C
  let Pb : ℝ := 2 * A * b₀ + B
  have htaylor : A * b ^ 2 + B * b + C =
      P0 + Pb * (b - b₀) + 340 * (b - b₀) ^ 2 + (A - 340) * (b - b₀) ^ 2 := by
    dsimp only [P0, Pb]; ring
  have hP0 : 50 ≤ P0 := by dsimp only [P0, A, B, C, t, b₀]; nlinarith
  have hPb_lo : -20 ≤ Pb := by dsimp only [Pb, A, B, t, b₀]; nlinarith
  have hPb_hi : Pb ≤ 20 := by dsimp only [Pb, A, B, t, b₀]; nlinarith
  have hquad : 0 ≤ 50 + Pb * (b - b₀) + 340 * (b - b₀) ^ 2 := by
    have hcs : 50 + Pb * (b - b₀) + 340 * (b - b₀) ^ 2 =
        340 * ((b - b₀) + Pb / 680) ^ 2 + (50 - Pb ^ 2 / 1360) := by ring
    rw [hcs]
    nlinarith [sq_nonneg ((b - b₀) + Pb / 680)]
  have hnn : 0 ≤ A * b ^ 2 + B * b + C := by
    rw [htaylor]
    nlinarith [sq_nonneg (b - b₀)]
  dsimp only [t] at hident
  linarith

private lemma spiral_poly_catch {a b : ℝ} (ha2 : a ≤ 51 / 50) (hb : 43 / 20 ≤ b) :
    (1420 * b + 500) * (a + b) ≤ 2412 * (a + b + (23 / 25) * b * (b - a)) := by
  nlinarith

/-! ### Competitive ratio upper bound `≤ 2412 / 1000 < 1 + √2` -/

private lemma spiral_early_ordered (I : Instance) (O₁ O₂ : PlaneIsometry)
    (h12 : I.speed₁ ≤ I.speed₂)
    (h1 : spiralDepTime I.pos₁ I.source I.radius I.speed₁ < I.dist₂ / I.speed₂)
    (hearly : I.dist₁ / I.speed₁ ≤ spiralWait * I.radius / qSpeed I.speed₁) :
    (spiralVisibleBoundarySchedule I O₁ O₂).time ≤ (2412 / 1000 : ℝ) * offlineOptTime I := by
  let t₂ := I.dist₂ / I.speed₂
  let d₁ := spiralDepTime I.pos₁ I.source I.radius I.speed₁
  have hle_solo : (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
      spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ :=
    spiralSchedule_time_le_solo₁ I O₁ O₂ h12 h1
  let u₁ := qSpeed I.speed₁
  have hu₁ : 0 < u₁ := qSpeed_pos I.speed₁
  have hu₁_le : u₁ ≤ I.speed₁ := qSpeed_le I.speed₁_pos
  have hv₁_lt : I.speed₁ < spiralAlpha * u₁ := lt_mul_qSpeed I.speed₁_pos
  have hd₁_eq : d₁ = spiralWait * I.radius / u₁ := spiralDepTime_of_le hearly
  have hsolo_eq : spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ =
      (spiralWait + spiralRadius) * I.radius / u₁ +
      (1 - spiralRadius) * I.radius / I.speed₁ := spiralSoloEnd_of_le hearly
  have hopt_ge : optTimeOrdered 0 I.dist₂ I.speed₁ I.speed₂ I.radius ≤ offlineOptTime I := by
    rw [offlineOptTime_of_le h12]
    exact optTimeOrdered_mono_d₁ I.dist₁_nonneg I.speed₁_pos I.speed₂_pos
  suffices hzero : (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
      (2412 / 1000 : ℝ) * optTimeOrdered 0 I.dist₂ I.speed₁ I.speed₂ I.radius by
    linarith
  let a : ℝ := I.speed₁ / u₁
  let b : ℝ := I.speed₂ / u₁
  let τ : ℝ := t₂ * u₁ / I.radius
  have ha1 : 1 ≤ a := (one_le_div hu₁).mpr hu₁_le
  have ha2 : a ≤ 51 / 50 := by
    dsimp only [a]; rw [div_le_iff₀ hu₁]; exact hv₁_lt.le
  have hab : a ≤ b := div_le_div_of_nonneg_right h12 hu₁.le
  have hb_pos : 0 < b := lt_of_lt_of_le (by linarith) hab
  have hτ_gt : 23 / 25 < τ := by
    dsimp only [τ]
    have h1' : spiralWait * I.radius / u₁ < t₂ := hd₁_eq ▸ h1
    have h2 := (div_lt_iff₀ hu₁).mp h1'
    rw [lt_div_iff₀ I.radius_pos]
    rw [spiralWait_val] at h2; linarith
  have hscale_pos : 0 < I.radius / u₁ := div_pos I.radius_pos hu₁
  by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * 0
  · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar, zero_add]
    have h1' : spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ ≤
        (2412 / 1000 : ℝ) * (I.radius / I.speed₁) := by
      rw [hsolo_eq]
      have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
      have hu₁' : u₁ ≠ 0 := hu₁.ne'
      have hden : 0 < u₁ * I.speed₁ := mul_pos hu₁ I.speed₁_pos
      have hL : ((spiralWait + spiralRadius) * I.radius / u₁ +
          (1 - spiralRadius) * I.radius / I.speed₁) * (u₁ * I.speed₁) =
          I.radius * ((spiralWait + spiralRadius) * I.speed₁ +
            (1 - spiralRadius) * u₁) := by field_simp
      have hR : (2412 / 1000 : ℝ) * (I.radius / I.speed₁) * (u₁ * I.speed₁) =
          I.radius * ((2412 / 1000 : ℝ) * u₁) := by field_simp
      have hpoly : (spiralWait + spiralRadius) * I.speed₁ + (1 - spiralRadius) * u₁ ≤
          (2412 / 1000 : ℝ) * u₁ := by
        rw [spiralAlpha_val] at hv₁_lt
        rw [spiralWait_val, spiralRadius_val]
        nlinarith
      exact le_of_mul_le_mul_right (by nlinarith [I.radius_pos]) hden
    exact hle_solo.trans h1'
  · rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
      (by simp [div_nonneg I.dist₂_nonneg I.speed₂_pos.le]) (le_of_not_ge hfar)]
    have hopt_form : (I.radius - I.dist₂) / I.speed₂ +
        2 * (0 + I.dist₂) / (I.speed₁ + I.speed₂) =
        (I.radius / u₁) * ((a + b + τ * b * (b - a)) / (b * (a + b))) := by
      dsimp only [a, b, τ, t₂]
      have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
      have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
      have hv12 : I.speed₁ + I.speed₂ ≠ 0 := by linarith [I.speed₁_pos, I.speed₂_pos]
      have hu₁' : u₁ ≠ 0 := hu₁.ne'
      have hD : I.radius ≠ 0 := I.radius_pos.ne'
      have hab' : I.speed₁ / u₁ + I.speed₂ / u₁ ≠ 0 := by positivity
      field_simp; ring
    have hsolo_form : spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ =
        (I.radius / u₁) * ((1420 * a + 500) / (1000 * a)) := by
      rw [hsolo_eq, spiralWait_val, spiralRadius_val]; dsimp only [a]
      have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
      have hu₁' : u₁ ≠ 0 := hu₁.ne'
      field_simp; ring
    have hreduce_solo : ∀ tb : ℝ, tb ≤ τ * b →
        (1420 * a + 500) * b * (a + b) ≤ 2412 * a * (a + b + tb * (b - a)) →
        (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
          (2412 / 1000 : ℝ) * ((I.radius - I.dist₂) / I.speed₂ +
            2 * (0 + I.dist₂) / (I.speed₁ + I.speed₂)) := by
      intro tb htb hpoly
      refine hle_solo.trans ?_
      rw [hsolo_form, hopt_form, ← mul_assoc, mul_comm (2412 / 1000 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hscale_pos.le
      have hden : 0 < 1000 * a * b * (a + b) := by positivity
      have ha' : a ≠ 0 := by linarith
      have hb' : b ≠ 0 := hb_pos.ne'
      have hab' : a + b ≠ 0 := by linarith
      have hL : (1420 * a + 500) / (1000 * a) * (1000 * a * b * (a + b)) =
          (1420 * a + 500) * b * (a + b) := by field_simp
      have hR : (2412 / 1000 : ℝ) * ((a + b + τ * b * (b - a)) / (b * (a + b))) *
          (1000 * a * b * (a + b)) = 2412 * a * (a + b + τ * b * (b - a)) := by
        field_simp
      have hmono : 2412 * a * (a + b + tb * (b - a)) ≤
          2412 * a * (a + b + τ * b * (b - a)) := by
        have h1' : tb * (b - a) ≤ τ * b * (b - a) :=
          mul_le_mul_of_nonneg_right htb (sub_nonneg.mpr hab)
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      exact le_of_mul_le_mul_right (by linarith) hden
    have hcatch_bound : 43 / 20 ≤ b → τ ≤ (51 / 50) * (23 / 25) →
        (τ - 23 / 25) * b / (b - 1) * Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) ≤
          1 / 2 →
        (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
          (2412 / 1000 : ℝ) * ((I.radius - I.dist₂) / I.speed₂ +
            2 * (0 + I.dist₂) / (I.speed₁ + I.speed₂)) := by
      intro hb_ge hτ_le hsp_fit
      have ht₂_hi : t₂ ≤ spiralAlpha * (spiralWait * I.radius / u₁) := by
        dsimp only [τ] at hτ_le
        have h1' := (div_le_iff₀ I.radius_pos).mp hτ_le
        rw [spiralAlpha_val, spiralWait_val]
        rw [mul_div_assoc', le_div_iff₀ hu₁]; linarith
      have hu₁_lt_v₂ : u₁ < I.speed₂ := by
        dsimp only [b] at hb_ge; have := (le_div_iff₀ hu₁).mp hb_ge; linarith
      let t_base := spiralWait * I.radius / u₁
      let t_cone := (I.speed₂ * t₂ - u₁ * t_base) / (I.speed₂ - u₁)
      let t_cap := t_base + spiralRadius * I.radius / u₁
      have hend_le_cap : spiralEndTime u₁ I.speed₂ t_base t_cone ≤ t_cap := by
        rw [spiralEndTime_eq]
        dsimp only [t_cap]
        have hdt : t_cone - t_base = (I.radius / u₁) * ((τ - 23 / 25) * b / (b - 1)) := by
          dsimp only [t_cone, t_base, τ, b]; rw [spiralWait_val]
          have hu₁' : u₁ ≠ 0 := hu₁.ne'
          have hD : I.radius ≠ 0 := I.radius_pos.ne'
          have hsub1 : I.speed₂ - u₁ ≠ 0 := (sub_pos.mpr hu₁_lt_v₂).ne'
          have hsub2 : I.speed₂ / u₁ - 1 ≠ 0 := by
            have : 1 < I.speed₂ / u₁ := (one_lt_div hu₁).mpr hu₁_lt_v₂; linarith
          field_simp; ring
        have hexp_eq : 2 * Real.pi * u₁ / Real.sqrt (I.speed₂ ^ 2 - u₁ ^ 2) =
            2 * Real.pi / Real.sqrt (b ^ 2 - 1) := by
          have hsq : Real.sqrt (I.speed₂ ^ 2 - u₁ ^ 2) = u₁ * Real.sqrt (b ^ 2 - 1) := by
            have hfac : I.speed₂ ^ 2 - u₁ ^ 2 = u₁ ^ 2 * (b ^ 2 - 1) := by
              dsimp only [b]; have hu₁' : u₁ ≠ 0 := hu₁.ne'; field_simp
            rw [hfac, Real.sqrt_mul (sq_nonneg u₁), Real.sqrt_sq hu₁.le]
          rw [hsq]
          have hu₁' : u₁ ≠ 0 := hu₁.ne'
          have hsq' : Real.sqrt (b ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
          field_simp
        rw [hdt, hexp_eq, mul_assoc]
        have hmul := mul_le_mul_of_nonneg_left hsp_fit hscale_pos.le
        have hhalf : I.radius / u₁ * (1 / 2) = 1 / 2 * I.radius / u₁ := by ring
        rw [spiralRadius_val]; linarith
      have hcatch := spiralSchedule_time_of_spiral_catch I O₁ O₂ h12 hearly (hd₁_eq ▸ h1)
        ht₂_hi hu₁_lt_v₂ hend_le_cap
      have hcap_val : t_cap + (I.radius - u₁ * (t_cap - t_base)) / I.speed₂ =
          (I.radius / u₁) * ((1420 * b + 500) / (1000 * b)) := by
        dsimp only [t_cap, t_base, b]; rw [spiralWait_val, spiralRadius_val]
        have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
        have hu₁' : u₁ ≠ 0 := hu₁.ne'
        field_simp; ring
      refine (hcatch.trans hcap_val.le).trans ?_
      rw [hopt_form, ← mul_assoc, mul_comm (2412 / 1000 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hscale_pos.le
      have hden : 0 < 1000 * b * (a + b) := by positivity
      have hb' : b ≠ 0 := hb_pos.ne'
      have hab' : a + b ≠ 0 := by linarith
      have hL : (1420 * b + 500) / (1000 * b) * (1000 * b * (a + b)) =
          (1420 * b + 500) * (a + b) := by field_simp
      have hR : (2412 / 1000 : ℝ) * ((a + b + τ * b * (b - a)) / (b * (a + b))) *
          (1000 * b * (a + b)) = 2412 * (a + b + τ * b * (b - a)) := by field_simp
      have hpoly := spiral_poly_catch ha2 hb_ge
      have hmono : 2412 * (a + b + (23 / 25) * b * (b - a)) ≤
          2412 * (a + b + τ * b * (b - a)) := by
        have h1' : (23 / 25 : ℝ) * b * (b - a) ≤ τ * b * (b - a) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hτ_gt.le hb_pos.le) (sub_nonneg.mpr hab)
        linarith
      exact le_of_mul_le_mul_right (by linarith) hden
    rcases le_or_gt b (43 / 20) with hb1 | hb1
    · exact hreduce_solo ((23 / 25) * b) (mul_le_mul_of_nonneg_right hτ_gt.le hb_pos.le)
        (spiral_poly_outer ha1 ha2 (Or.inl hb1))
    · rcases le_or_gt (77 / 20) b with hb5 | hb5
      · exact hreduce_solo ((23 / 25) * b) (mul_le_mul_of_nonneg_right hτ_gt.le hb_pos.le)
          (spiral_poly_outer ha1 ha2 (Or.inr hb5))
      · rcases le_or_gt b (58 / 25) with hb2 | hb2
        · rcases le_or_gt (τ * b) ((23 / 25) * b + (b - 1) / 56) with hcat | hmiss
          · have hτ_le : τ ≤ (51 / 50) * (23 / 25) :=
              le_of_mul_le_mul_right (by linarith) hb_pos
            have hexp := spiral_exp_bound_215 hb1.le
            have hfit : (τ - 23 / 25) * b / (b - 1) *
                Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) ≤ 1 / 2 := by
              have hbm1 : 0 < b - 1 := by linarith
              have hfac : (τ - 23 / 25) * b / (b - 1) ≤ 1 / 56 := by
                have hsub : (τ - 23 / 25) * b = τ * b - (23 / 25) * b := by ring
                rw [div_le_iff₀ hbm1]; linarith
              exact (mul_le_mul hfac hexp.le (Real.exp_pos _).le (by norm_num)).trans
                (by norm_num)
            exact hcatch_bound hb1.le hτ_le hfit
          · exact hreduce_solo ((23 / 25) * b + (b - 1) / 56) hmiss.le
              (spiral_poly_z1 ha1 ha2 hb2)
        · rcases le_or_gt b (5 / 2) with hb3 | hb3
          · rcases le_or_gt (τ * b) ((23 / 25) * b + (b - 1) / 42) with hcat | hmiss
            · have hτ_le : τ ≤ (51 / 50) * (23 / 25) :=
                le_of_mul_le_mul_right (by linarith) hb_pos
              have hexp := spiral_exp_bound_232 hb2.le
              have hfit : (τ - 23 / 25) * b / (b - 1) *
                  Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) ≤ 1 / 2 := by
                have hbm1 : 0 < b - 1 := by linarith
                have hfac : (τ - 23 / 25) * b / (b - 1) ≤ 1 / 42 := by
                  have hsub : (τ - 23 / 25) * b = τ * b - (23 / 25) * b := by ring
                  rw [div_le_iff₀ hbm1]; linarith
                exact (mul_le_mul hfac hexp.le (Real.exp_pos _).le (by norm_num)).trans
                  (by norm_num)
              exact hcatch_bound hb1.le hτ_le hfit
            · exact hreduce_solo ((23 / 25) * b + (b - 1) / 42) hmiss.le
                (spiral_poly_z2 ha1 ha2 hb3)
          · rcases le_or_gt τ ((51 / 50) * (23 / 25)) with hcat | hmiss
            · have hexp := spiral_exp_bound_250 hb3.le
              have hfit : (τ - 23 / 25) * b / (b - 1) *
                  Real.exp (2 * Real.pi / Real.sqrt (b ^ 2 - 1)) ≤ 1 / 2 := by
                have hbm1 : 0 < b - 1 := by linarith
                have hfac : (τ - 23 / 25) * b / (b - 1) ≤ 1 / 32 := by
                  have hmul : (τ - 23 / 25) * b ≤ ((51 / 50) * (23 / 25) - 23 / 25) * b :=
                    mul_le_mul_of_nonneg_right (by linarith) hb_pos.le
                  rw [div_le_iff₀ hbm1]; linarith
                exact (mul_le_mul hfac hexp.le (Real.exp_pos _).le (by norm_num)).trans
                  (by norm_num)
              exact hcatch_bound hb1.le hcat hfit
            · exact hreduce_solo ((51 / 50) * (23 / 25) * b)
                (mul_le_mul_of_nonneg_right hmiss.le hb_pos.le)
                (spiral_poly_z3 ha1 ha2)

private lemma spiral_upper_ordered (I : Instance) (O₁ O₂ : PlaneIsometry)
    (h12 : I.speed₁ ≤ I.speed₂) :
    (spiralVisibleBoundaryAlg.run I O₁ O₂).time ≤ (2412 / 1000 : ℝ) * offlineOptTime I := by
  rw [spiralVisibleBoundaryAlg_run]
  let t₁ := I.dist₁ / I.speed₁
  let t₂ := I.dist₂ / I.speed₂
  let d₁ := spiralDepTime I.pos₁ I.source I.radius I.speed₁
  let d₂ := spiralDepTime I.pos₂ I.source I.radius I.speed₂
  have hopt_pos : 0 < offlineOptTime I := offlineOptTime_pos I
  by_cases hmeet : t₂ ≤ d₁ ∧ t₁ ≤ d₂
  · rw [spiralSchedule_time_of_meet I O₁ O₂ hmeet, max_eq_right h12]
    have hmeet_vb : t₂ ≤ t₁ + I.radius / I.speed₁ ∧ t₁ ≤ t₂ + I.radius / I.speed₂ :=
      ⟨hmeet.1.trans (spiralDepTime_le_arr_add I.radius_pos I.speed₁_pos),
       hmeet.2.trans (spiralDepTime_le_arr_add I.radius_pos I.speed₂_pos)⟩
    rw [offlineOptTime_of_le h12]
    rcases le_total t₂ t₁ with hfast | hslow
    · rw [max_eq_left hfast,
        optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfast]
      have h1' : t₁ ≤ (I.dist₂ + I.radius) / I.speed₂ := by
        have : t₂ + I.radius / I.speed₂ = (I.dist₂ + I.radius) / I.speed₂ := by
          dsimp only [t₂]; ring
        linarith [hmeet_vb.2]
      have h2' : I.radius / I.speed₂ ≤ (I.dist₂ + I.radius) / I.speed₂ :=
        div_le_div_of_nonneg_right (by linarith [I.dist₂_nonneg]) I.speed₂_pos.le
      nlinarith [div_pos (by linarith [I.dist₂_nonneg, I.radius_pos] : 0 < I.dist₂ + I.radius)
        I.speed₂_pos]
    · rw [max_eq_right hslow]
      by_cases hfar : I.radius * (I.speed₁ + I.speed₂) ≤ I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁
      · rw [optTimeOrdered_eq_first I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfar]
        have h1' : t₂ ≤ (I.dist₁ + I.radius) / I.speed₁ := by
          have : t₁ + I.radius / I.speed₁ = (I.dist₁ + I.radius) / I.speed₁ := by
            dsimp only [t₁]; ring
          linarith [hmeet_vb.1]
        have h2' : I.radius / I.speed₂ ≤ (I.dist₁ + I.radius) / I.speed₁ := by
          rw [div_le_div_iff₀ I.speed₂_pos I.speed₁_pos]
          nlinarith [I.dist₁_nonneg, I.radius_pos, I.speed₁_pos, h12]
        nlinarith [div_pos (by linarith [I.dist₁_nonneg, I.radius_pos] : 0 < I.dist₁ + I.radius)
          I.speed₁_pos]
      · rw [optTimeOrdered_shift I.speed₁_pos I.speed₂_pos]
        let d₂' := I.dist₂ - (I.speed₂ / I.speed₁) * I.dist₁
        have hd₂'_nn : 0 ≤ d₂' := by
          have h := (div_le_div_iff₀ I.speed₁_pos I.speed₂_pos).mp hslow
          have h2 : I.speed₂ / I.speed₁ * I.dist₁ ≤ I.dist₂ := by
            rw [div_mul_eq_mul_div, div_le_iff₀ I.speed₁_pos]; linarith
          linarith
        have hmeet' : I.speed₁ * d₂' - I.speed₂ * 0 ≤ I.radius * (I.speed₁ + I.speed₂) := by
          have hlt := lt_of_not_ge hfar
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have : I.speed₁ * d₂' = I.speed₁ * I.dist₂ - I.speed₂ * I.dist₁ := by
            dsimp only [d₂']; field_simp
          linarith
        rw [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
          (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet']
        have ht₂_shift : t₂ + I.radius / I.speed₂ = t₁ + (d₂' + I.radius) / I.speed₂ := by
          dsimp only [t₁, t₂, d₂']; have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'; field_simp; ring
        have hrx : I.speed₁ * d₂' ≤ I.speed₂ * I.radius := by
          have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have h1' : d₂' / I.speed₂ ≤ I.radius / I.speed₁ := by
            have : d₂' / I.speed₂ = I.dist₂ / I.speed₂ - I.dist₁ / I.speed₁ := by
              dsimp only [d₂']; field_simp
            dsimp only [t₁, t₂] at hmeet_vb; linarith [hmeet_vb.1]
          have := (div_le_div_iff₀ I.speed₂_pos I.speed₁_pos).mp h1'; linarith
        have hzero : (d₂' + I.radius) / I.speed₂ ≤
            2 * ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) := by
          have hv12_pos : 0 < I.speed₁ + I.speed₂ := by linarith [I.speed₁_pos, I.speed₂_pos]
          have hden : 0 < I.speed₂ * (I.speed₁ + I.speed₂) := mul_pos I.speed₂_pos hv12_pos
          have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
          have hv12 : I.speed₁ + I.speed₂ ≠ 0 := hv12_pos.ne'
          suffices hpoly : (d₂' + I.radius) * (I.speed₁ + I.speed₂) ≤
              2 * ((I.radius - d₂') * (I.speed₁ + I.speed₂) + 2 * d₂' * I.speed₂) by
            have hL : (d₂' + I.radius) / I.speed₂ * (I.speed₂ * (I.speed₁ + I.speed₂)) =
                (d₂' + I.radius) * (I.speed₁ + I.speed₂) := by field_simp
            have hR : 2 * ((I.radius - d₂') / I.speed₂ + 2 * (0 + d₂') / (I.speed₁ + I.speed₂)) *
                (I.speed₂ * (I.speed₁ + I.speed₂)) =
                2 * ((I.radius - d₂') * (I.speed₁ + I.speed₂) + 2 * d₂' * I.speed₂) := by
              field_simp; ring
            exact le_of_mul_le_mul_right (by linarith) hden
          rcases le_total (3 * I.speed₁) I.speed₂ with h3 | h3
          · nlinarith [I.radius_pos, I.speed₁_pos, I.speed₂_pos, hd₂'_nn]
          · rcases le_total d₂' I.radius with hleD | hgeD
            · nlinarith [I.radius_pos, I.speed₁_pos, I.speed₂_pos, hd₂'_nn, h12]
            · have hd₂'_pos : 0 < d₂' := lt_of_lt_of_le I.radius_pos hgeD
              have hmul : 0 ≤ (I.radius * (I.speed₁ + I.speed₂) +
                  d₂' * (I.speed₂ - 3 * I.speed₁)) * d₂' := by
                have hsq : 0 ≤ I.speed₂ * (d₂' - I.radius) ^ 2 :=
                  mul_nonneg I.speed₂_pos.le (sq_nonneg _)
                nlinarith [I.radius_pos, I.speed₁_pos, hd₂'_pos, hrx, hsq]
              linarith [nonneg_of_mul_nonneg_left hmul hd₂'_pos]
        have ht₁_nn : 0 ≤ t₁ := div_nonneg I.dist₁_nonneg I.speed₁_pos.le
        have hopt_sh_pos : 0 < (I.radius - d₂') / I.speed₂ +
            2 * (0 + d₂') / (I.speed₁ + I.speed₂) := by
          have := optTimeOrdered_pos le_rfl hd₂'_nn I.speed₁_pos I.speed₂_pos h12 I.radius_pos
          rwa [optTimeOrdered_eq_third I.speed₁_pos I.speed₂_pos h12
            (by simp [div_nonneg hd₂'_nn I.speed₂_pos.le]) hmeet'] at this
        rw [ht₂_shift]; nlinarith
  · by_cases h1 : d₁ < t₂
    · -- Slow robot leaves alone (`d₁ < t₂`): main case!
      let u₁ := qSpeed I.speed₁
      by_cases hearly : t₁ ≤ spiralWait * I.radius / u₁
      · exact spiral_early_ordered I O₁ O₂ h12 h1 hearly
      · -- Late regime (`w * D / u₁ < t₁`).
        have hle_solo : (spiralVisibleBoundarySchedule I O₁ O₂).time ≤
            spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ :=
          spiralSchedule_time_le_solo₁ I O₁ O₂ h12 h1
        have hu₁ : 0 < u₁ := qSpeed_pos I.speed₁
        have hu₁_le : u₁ ≤ I.speed₁ := qSpeed_le I.speed₁_pos
        have hgt : spiralWait * I.radius / u₁ < t₁ := lt_of_not_ge hearly
        have hd₁_eq : d₁ = t₁ + I.radius / I.speed₁ := spiralDepTime_of_gt hgt
        have hsolo_eq : spiralSoloEnd I.pos₁ I.source I.radius I.speed₁ =
            t₁ + 2 * I.radius / I.speed₁ := spiralSoloEnd_of_gt hgt
        have ht₁_ge : (23 / 25 : ℝ) * (I.radius / I.speed₁) ≤ t₁ := by
          have hdiv : spiralWait * I.radius / I.speed₁ ≤ spiralWait * I.radius / u₁ :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by rw [spiralWait_val]; norm_num) I.radius_pos.le)
              hu₁ hu₁_le
          rw [spiralWait_val] at hgt hdiv
          rw [mul_div_assoc] at hdiv
          linarith
        have hslow : t₁ ≤ t₂ := by
          have : t₁ + I.radius / I.speed₁ < t₂ := hd₁_eq ▸ h1
          linarith [div_pos I.radius_pos I.speed₁_pos]
        have hopt_shift : offlineOptTime I = t₁ + offlineOptTime (shiftedInstance I) :=
          offlineOptTime_shift I h12 hslow
        have hvb_sh := lemma_vb_upper (shiftedInstance I) O₁ O₂
        have hvb_time : (visibleBoundaryAlg.run (shiftedInstance I) O₁ O₂).time =
            2 * I.radius / I.speed₁ := by
          set J := shiftedInstance I
          have hJ_d1 : J.dist₁ = 0 := dist₁_shiftedInstance I
          have hJ_d2 : J.dist₂ = I.dist₂ - I.speed₂ / I.speed₁ * I.dist₁ :=
            dist₂_shiftedInstance I hslow
          have hJ_v1 : J.speed₁ = I.speed₁ := rfl
          have hJ_v2 : J.speed₂ = I.speed₂ := rfl
          have hJ_D : J.radius = I.radius := rfl
          rw [visibleBoundaryAlg_run, visibleBoundarySchedule_time]
          dsimp only
          have hgt' : J.dist₁ / J.speed₁ + J.radius / J.speed₁ < J.dist₂ / J.speed₂ := by
            rw [hJ_d1, hJ_d2, hJ_v1, hJ_v2, hJ_D, zero_div, zero_add]
            have hv₁ : I.speed₁ ≠ 0 := I.speed₁_pos.ne'
            have hv₂ : I.speed₂ ≠ 0 := I.speed₂_pos.ne'
            have heq : (I.dist₂ - I.speed₂ / I.speed₁ * I.dist₁) / I.speed₂ = t₂ - t₁ := by
              dsimp only [t₁, t₂]; field_simp
            rw [heq]; have : t₁ + I.radius / I.speed₁ < t₂ := hd₁_eq ▸ h1; linarith
          split_ifs with ha
          · exact absurd hgt' (not_lt.mpr ha.1)
          · rw [hJ_d1, hJ_v1, hJ_D]; ring
        rw [hvb_time, mul_div_assoc] at hvb_sh
        have hs2_lt : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hsh_lb : (4 / 5 : ℝ) * (I.radius / I.speed₁) ≤ offlineOptTime (shiftedInstance I) := by
          have hpos := offlineOptTime_pos (shiftedInstance I)
          nlinarith
        rw [hopt_shift]
        have hbound : t₁ + 2 * I.radius / I.speed₁ ≤
            (2412 / 1000 : ℝ) * (t₁ + offlineOptTime (shiftedInstance I)) := by
          rw [mul_div_assoc]
          nlinarith [div_pos I.radius_pos I.speed₁_pos]
        linarith
    · -- Fast robot leaves alone (`d₂ < t₁`).
      have h2 : d₂ < t₁ := by by_contra hle; exact hmeet ⟨le_of_not_gt h1, le_of_not_gt hle⟩
      have hfast : t₂ ≤ t₁ := (arr_le_spiralDepTime I.radius_pos I.speed₂_pos).trans h2.le
      rw [offlineOptTime_of_le h12,
        optTimeOrdered_eq_second I.speed₁_pos I.speed₂_pos h12 I.radius_pos hfast]
      have hle2 := spiralSchedule_time_le_twice_of_fast_leaves I O₁ O₂ h12 hmeet h1
      have hpos : 0 < (I.dist₂ + I.radius) / I.speed₂ :=
        div_pos (by linarith [I.dist₂_nonneg, I.radius_pos]) I.speed₂_pos
      linarith

/-- `spiralVisibleBoundaryAlg` achieves competitive ratio at most `2412 / 1000 = 2.412`
uniformly across all instances `I` and all disoriented local frames `O₁, O₂ : O(2)`. -/
public theorem spiralVisibleBoundaryAlg_competitive :
    spiralVisibleBoundaryAlg.HasCompetitiveRatio (2412 / 1000 : ℝ) := by
  intro I O₁ O₂
  by_cases h12 : I.speed₁ ≤ I.speed₂
  · exact spiral_upper_ordered I O₁ O₂ h12
  · have h21 : I.speed₂ ≤ I.speed₁ := le_of_not_ge h12
    have htime : (spiralVisibleBoundaryAlg.run I O₁ O₂).time =
        (spiralVisibleBoundaryAlg.run I.swap O₂ O₁).time := by
      rw [spiralVisibleBoundaryAlg_run, spiralVisibleBoundaryAlg_run]
      exact spiralSchedule_swap I O₁ O₂
    rw [htime, ← offlineOptTime_swap I]
    exact spiral_upper_ordered I.swap O₂ O₁ h21

/-- **Refutation of Lemma 4.2 (`lm:vb_lower`, `main.tex:440-476`)**:
There exists a valid `NoAxisVisibleAlg` (`spiralVisibleBoundaryAlg`) whose competitive ratio
`c = 2412 / 1000` is strictly less than `1 + √2`. -/
public theorem refute_lemma_vb_lower :
    ∃ (A : NoAxisVisibleAlg) (c : ℝ),
      A.HasCompetitiveRatio c ∧ c < 1 + Real.sqrt 2 := by
  refine ⟨spiralVisibleBoundaryAlg, 2412 / 1000, spiralVisibleBoundaryAlg_competitive, ?_⟩
  have hs2 : (1412 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- **Refutation of Theorem 4.1 (`main.tex:430-437`)**:
`1 + √2` is NOT the optimal competitive ratio in the `NoAxis / VisibleBoundary` model. -/
public theorem refute_theorem_vb_optimal :
    ¬ (∀ (A : NoAxisVisibleAlg) (c : ℝ), A.HasCompetitiveRatio c → 1 + Real.sqrt 2 ≤ c) := by
  intro hall
  obtain ⟨A, c, hc, hlt⟩ := refute_lemma_vb_lower
  linarith [hall A c hc]

end Papers.arxiv_2210_04080
end
