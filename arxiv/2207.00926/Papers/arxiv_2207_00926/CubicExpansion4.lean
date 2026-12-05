module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meng Mei, Tao Yu, Yuan Jiang, "Asymptotic
   Uncertainty of False Discovery Proportion", arXiv:2207.00926,
   https://arxiv.org/abs/2207.00926. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_00926.Setup
public import Papers.arxiv_2207_00926.HermiteDerivatives
public import Papers.arxiv_2207_00926.CumulantReduction
public import Papers.arxiv_2207_00926.CumulantMoments

/-!
# Exact Cubic Expansion (`d = 4`) for `arXiv:2207.00926v1`

This module evaluates `cubicTaylorApprox` exactly for `d = 4` (`cubicTaylorApprox_d4_eq`) in
terms of `dCoef1`, `dCoef2`, and `dCoef3`. Using face-wise inclusion-exclusion over the four
3-coordinate faces of `Fin 4`, all terms omitting at least one coordinate vanish via
`stdPolyExpect_eq_zero_of_omit`, and the remaining 11 monomial patterns reduce cleanly via 1D
centered-indicator moments, cancelling the `-3` star contributions against `z ^ 3 = g_3 + 3 g_1`.

## Main declarations

- `Papers.arxiv_2207_00926.cubicTaylorApprox_d4_eq`: exact evaluation of `cubicTaylorApprox`
  for `d = 4`.

## Source correspondence

- `Supp.tex` Section 2, Lemma `\label{lem-6}` (lines 460–557), specifically Cases `(B1)` and `(B2)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

section CubicEvaluation4

private lemma edge_sq_decomp (e01 e02 e03 e12 e13 e23 : ℝ) :
    (1 / 8 : ℝ) * (2 * (e01 + e02 + e03 + e12 + e13 + e23)) ^ 2 =
      (e01 * e23 + e02 * e13 + e03 * e12) +
        (1 / 2 : ℝ) * (e12 + e13 + e23) ^ 2 +
        (1 / 2 : ℝ) * ((e02 + e03 + e23) ^ 2 - e23 ^ 2) +
        (1 / 2 : ℝ) * ((e01 + e03 + e13) ^ 2 - e03 ^ 2 - e13 ^ 2) +
        (1 / 2 : ℝ) * ((e01 + e02 + e12) ^ 2 - e01 ^ 2 - e02 ^ 2 - e12 ^ 2) := by
  ring

private lemma edge_cube_decomp (e01 e02 e03 e12 e13 e23 : ℝ) :
    (1 / 48 : ℝ) * (2 * (e01 + e02 + e03 + e12 + e13 + e23)) ^ 3 =
      ((e01 * e02 * e03 + e01 * e12 * e13 + e02 * e12 * e23 + e03 * e13 * e23) +
        (1 / 2 : ℝ) * (e01 ^ 2 * e23 + e01 * e23 ^ 2 + e02 ^ 2 * e13 + e02 * e13 ^ 2 +
          e03 ^ 2 * e12 + e03 * e12 ^ 2) +
        (e01 * e02 * e13 + e01 * e03 * e12 + e01 * e02 * e23 + e02 * e03 * e12 +
          e01 * e03 * e23 + e02 * e03 * e13 + e01 * e12 * e23 + e02 * e12 * e13 +
          e01 * e13 * e23 + e03 * e12 * e13 + e02 * e13 * e23 + e03 * e12 * e23)) +
        (1 / 6 : ℝ) * (e12 + e13 + e23) ^ 3 +
        (1 / 6 : ℝ) * ((e02 + e03 + e23) ^ 3 - e23 ^ 3) +
        (1 / 6 : ℝ) * ((e01 + e03 + e13) ^ 3 - e03 ^ 3 - e13 ^ 3) +
        (1 / 6 : ℝ) * ((e01 + e02 + e12) ^ 3 - e01 ^ 3 - e02 ^ 3 - e12 ^ 3) := by
  ring

private lemma q12_decomp (z0 z1 z2 z3 A01 A02 A03 A12 A13 A23 R0 R1 R2 R3
    S01 S02 S03 S12 S13 S23 : ℝ) :
    let q1 : ℝ := 2 * (A01 * z0 * z1 + A02 * z0 * z2 + A03 * z0 * z3 +
      A12 * z1 * z2 + A13 * z1 * z3 + A23 * z2 * z3)
    let q2 : ℝ := R0 * z0 ^ 2 + R1 * z1 ^ 2 + R2 * z2 ^ 2 + R3 * z3 ^ 2 +
      2 * (S01 * z0 * z1 + S02 * z0 * z2 + S03 * z0 * z3 +
        S12 * z1 * z2 + S13 * z1 * z3 + S23 * z2 * z3)
    let g123 : ℝ := 2 * (A12 * z1 * z2 + A13 * z1 * z3 + A23 * z2 * z3) *
      (R1 * z1 ^ 2 + R2 * z2 ^ 2 + R3 * z3 ^ 2 +
        2 * (S12 * z1 * z2 + S13 * z1 * z3 + S23 * z2 * z3))
    let g023 : ℝ := 2 * (A02 * z0 * z2 + A03 * z0 * z3 + A23 * z2 * z3) *
      (R0 * z0 ^ 2 + R2 * z2 ^ 2 + R3 * z3 ^ 2 +
        2 * (S02 * z0 * z2 + S03 * z0 * z3 + S23 * z2 * z3))
    let g013 : ℝ := 2 * (A01 * z0 * z1 + A03 * z0 * z3 + A13 * z1 * z3) *
      (R0 * z0 ^ 2 + R1 * z1 ^ 2 + R3 * z3 ^ 2 +
        2 * (S01 * z0 * z1 + S03 * z0 * z3 + S13 * z1 * z3))
    let g012 : ℝ := 2 * (A01 * z0 * z1 + A02 * z0 * z2 + A12 * z1 * z2) *
      (R0 * z0 ^ 2 + R1 * z1 ^ 2 + R2 * z2 ^ 2 +
        2 * (S01 * z0 * z1 + S02 * z0 * z2 + S12 * z1 * z2))
    let g23 : ℝ := 2 * (A23 * z2 * z3) * (R2 * z2 ^ 2 + R3 * z3 ^ 2 + 2 * (S23 * z2 * z3))
    let g03 : ℝ := 2 * (A03 * z0 * z3) * (R0 * z0 ^ 2 + R3 * z3 ^ 2 + 2 * (S03 * z0 * z3))
    let g13 : ℝ := 2 * (A13 * z1 * z3) * (R1 * z1 ^ 2 + R3 * z3 ^ 2 + 2 * (S13 * z1 * z3))
    let g01 : ℝ := 2 * (A01 * z0 * z1) * (R0 * z0 ^ 2 + R1 * z1 ^ 2 + 2 * (S01 * z0 * z1))
    let g02 : ℝ := 2 * (A02 * z0 * z2) * (R0 * z0 ^ 2 + R2 * z2 ^ 2 + 2 * (S02 * z0 * z2))
    let g12 : ℝ := 2 * (A12 * z1 * z2) * (R1 * z1 ^ 2 + R2 * z2 ^ 2 + 2 * (S12 * z1 * z2));
    -(1 / 4 : ℝ) * (q1 * q2) =
      -(A01 * S23 + A02 * S13 + A03 * S12 + A12 * S03 + A13 * S02 + A23 * S01) *
          (z0 * z1 * z2 * z3) -
        (1 / 4 : ℝ) * g123 - (1 / 4 : ℝ) * (g023 - g23) -
        (1 / 4 : ℝ) * (g013 - g03 - g13) -
        (1 / 4 : ℝ) * (g012 - g01 - g02 - g12) := by
  intro q1 q2 g123 g023 g013 g012 g23 g03 g13 g01 g02 g12
  ring

private def faceRem (k01 k02 k12 a01 a02 a12 r0 r1 r2 s01 s02 s12 : ℝ) (w : Fin 3 → ℝ) : ℝ :=
  let e01 := a01 * (w 0 * w 1)
  let e02 := a02 * (w 0 * w 2)
  let e12 := a12 * (w 1 * w 2)
  let q := 2 * (e01 + e02 + e12)
  let q2 := r0 * w 0 ^ 2 + r1 * w 1 ^ 2 + r2 * w 2 ^ 2 +
    2 * (s01 * (w 0 * w 1) + s02 * (w 0 * w 2) + s12 * (w 1 * w 2))
  let g01 := 2 * e01 * (r0 * w 0 ^ 2 + r1 * w 1 ^ 2 + 2 * (s01 * (w 0 * w 1)))
  let g02 := 2 * e02 * (r0 * w 0 ^ 2 + r2 * w 2 ^ 2 + 2 * (s02 * (w 0 * w 2)))
  let g12 := 2 * e12 * (r1 * w 1 ^ 2 + r2 * w 2 ^ 2 + 2 * (s12 * (w 1 * w 2)))
  (1 / 2 : ℝ) * ((e01 + e02 + e12) ^ 2 - (k01 * e01 ^ 2 + k02 * e02 ^ 2 + k12 * e12 ^ 2)) +
    (1 / 6 : ℝ) * ((e01 + e02 + e12) ^ 3 - (k01 * e01 ^ 3 + k02 * e02 ^ 3 + k12 * e12 ^ 3)) -
    (1 / 4 : ℝ) * (q * q2 - (k01 * g01 + k02 * g02 + k12 * g12))

private lemma measurable_faceRem (k01 k02 k12 a01 a02 a12 r0 r1 r2 s01 s02 s12 : ℝ) :
    Measurable (faceRem k01 k02 k12 a01 a02 a12 r0 r1 r2 s01 s02 s12) := by
  unfold faceRem
  fun_prop

private lemma abs_faceRem_le {M : ℝ} (hM_nn : 0 ≤ M) (w : Fin 3 → ℝ)
    {k01 k02 k12 a01 a02 a12 r0 r1 r2 s01 s02 s12 : ℝ}
    (hk01 : |k01| ≤ 1) (hk02 : |k02| ≤ 1) (hk12 : |k12| ≤ 1)
    (ha01 : |a01| ≤ M) (ha02 : |a02| ≤ M) (ha12 : |a12| ≤ M)
    (hr0 : |r0| ≤ 3 * M ^ 2) (hr1 : |r1| ≤ 3 * M ^ 2) (hr2 : |r2| ≤ 3 * M ^ 2)
    (hs01 : |s01| ≤ 2 * M ^ 2) (hs02 : |s02| ≤ 2 * M ^ 2) (hs12 : |s12| ≤ 2 * M ^ 2) :
    |faceRem k01 k02 k12 a01 a02 a12 r0 r1 r2 s01 s02 s12 w| ≤
      200 * (M ^ 3 + M ^ 2 + 1) * ∏ c : Fin 3, (1 + w c ^ 2) ^ 3 := by
  dsimp only [faceRem]
  set P : ℝ := ∏ c : Fin 3, (1 + w c ^ 2)
  have hP1 : 1 ≤ P := by
    calc (1 : ℝ) = ∏ _c : Fin 3, (1 : ℝ) := by simp
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun c _ => by
          linarith [sq_nonneg (w c)]
  have hP2_le : P ^ 2 ≤ P ^ 3 := by nlinarith [sq_nonneg (P - 1)]
  have he_bd : ∀ a b : Fin 3, ∀ c : ℝ, |c| ≤ M → |c * (w a * w b)| ≤ M * P := fun a b c hc => by
    rw [abs_mul]
    exact mul_le_mul hc (abs_mul_coord_le_prod_one_add_sq w a b) (abs_nonneg _) hM_nn
  set e01 := a01 * (w 0 * w 1)
  set e02 := a02 * (w 0 * w 2)
  set e12 := a12 * (w 1 * w 2)
  set q := 2 * (e01 + e02 + e12)
  set q2 := r0 * w 0 ^ 2 + r1 * w 1 ^ 2 + r2 * w 2 ^ 2 +
    2 * (s01 * (w 0 * w 1) + s02 * (w 0 * w 2) + s12 * (w 1 * w 2))
  set g01 := 2 * e01 * (r0 * w 0 ^ 2 + r1 * w 1 ^ 2 + 2 * (s01 * (w 0 * w 1)))
  set g02 := 2 * e02 * (r0 * w 0 ^ 2 + r2 * w 2 ^ 2 + 2 * (s02 * (w 0 * w 2)))
  set g12 := 2 * e12 * (r1 * w 1 ^ 2 + r2 * w 2 ^ 2 + 2 * (s12 * (w 1 * w 2)))
  have he01 : |e01| ≤ M * P := he_bd 0 1 a01 ha01
  have he02 : |e02| ≤ M * P := he_bd 0 2 a02 ha02
  have he12 : |e12| ≤ M * P := he_bd 1 2 a12 ha12
  have hsq_bd : ∀ k x : ℝ, |k| ≤ 1 → |x| ≤ M * P → |k * x ^ 2| ≤ M ^ 2 * P ^ 3 :=
    fun k x hk hx => by
      rw [abs_mul, abs_pow, sq_abs]
      calc |k| * x ^ 2 ≤ 1 * (M * P) ^ 2 := by
            have hx2 : x ^ 2 ≤ (M * P) ^ 2 := by
              rw [← sq_abs x]
              exact pow_le_pow_left₀ (abs_nonneg _) hx 2
            exact mul_le_mul hk hx2 (sq_nonneg x) zero_le_one
        _ = M ^ 2 * P ^ 2 := by ring
        _ ≤ M ^ 2 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (sq_nonneg M)
  have hcb_bd : ∀ k x : ℝ, |k| ≤ 1 → |x| ≤ M * P → |k * x ^ 3| ≤ M ^ 3 * P ^ 3 :=
    fun k x hk hx => by
      rw [abs_mul, abs_pow]
      calc |k| * |x| ^ 3 ≤ 1 * (M * P) ^ 3 :=
            mul_le_mul hk (pow_le_pow_left₀ (abs_nonneg _) hx 3) (by positivity) zero_le_one
        _ = M ^ 3 * P ^ 3 := by ring
  have hsum_e : |e01 + e02 + e12| ≤ 3 * M * P := by
    have t1 := abs_add_le (e01 + e02) e12
    have t2 := abs_add_le e01 e02
    linarith
  have hsum_e2 : (e01 + e02 + e12) ^ 2 ≤ 9 * M ^ 2 * P ^ 3 := by
    calc (e01 + e02 + e12) ^ 2 = |e01 + e02 + e12| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * M * P) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_e 2
      _ = 9 * M ^ 2 * P ^ 2 := by ring
      _ ≤ 9 * M ^ 2 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have hsum_e3 : |(e01 + e02 + e12) ^ 3| ≤ 27 * M ^ 3 * P ^ 3 := by
    rw [abs_pow]
    calc |e01 + e02 + e12| ^ 3 ≤ (3 * M * P) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hsum_e 3
      _ = 27 * M ^ 3 * P ^ 3 := by ring
  have hq2_sub : ∀ a b : Fin 3, ∀ rA rB sAB : ℝ, |rA| ≤ 3 * M ^ 2 → |rB| ≤ 3 * M ^ 2 →
      |sAB| ≤ 2 * M ^ 2 →
      |rA * w a ^ 2 + rB * w b ^ 2 + 2 * (sAB * (w a * w b))| ≤ 10 * M ^ 2 * P :=
    fun a b rA rB sAB hrA hrB hsAB => by
      have ha : |rA * w a ^ 2| ≤ 3 * M ^ 2 * P := by
        rw [abs_mul, abs_pow, sq_abs]
        exact mul_le_mul hrA (sq_coord_le_prod_one_add_sq w a) (sq_nonneg _) (by positivity)
      have hb : |rB * w b ^ 2| ≤ 3 * M ^ 2 * P := by
        rw [abs_mul, abs_pow, sq_abs]
        exact mul_le_mul hrB (sq_coord_le_prod_one_add_sq w b) (sq_nonneg _) (by positivity)
      have hc : |2 * (sAB * (w a * w b))| ≤ 4 * M ^ 2 * P := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hsAB (abs_mul_coord_le_prod_one_add_sq w a b)
          (abs_nonneg _) (by positivity)
        linarith
      have t1 := abs_add_le (rA * w a ^ 2 + rB * w b ^ 2) (2 * (sAB * (w a * w b)))
      have t2 := abs_add_le (rA * w a ^ 2) (rB * w b ^ 2)
      linarith
  have hq2_full : |q2| ≤ 21 * M ^ 2 * P := by
    have ht : ∀ a : Fin 3, ∀ rA : ℝ, |rA| ≤ 3 * M ^ 2 → |rA * w a ^ 2| ≤ 3 * M ^ 2 * P :=
      fun a rA hrA => by
        rw [abs_mul, abs_pow, sq_abs]
        exact mul_le_mul hrA (sq_coord_le_prod_one_add_sq w a) (sq_nonneg _) (by positivity)
    have hs : ∀ a b : Fin 3, ∀ sAB : ℝ, |sAB| ≤ 2 * M ^ 2 →
        |sAB * (w a * w b)| ≤ 2 * M ^ 2 * P := fun a b sAB hsAB => by
      rw [abs_mul]
      exact mul_le_mul hsAB (abs_mul_coord_le_prod_one_add_sq w a b) (abs_nonneg _) (by positivity)
    have htr0 := ht 0 r0 hr0
    have htr1 := ht 1 r1 hr1
    have htr2 := ht 2 r2 hr2
    have hts01 := hs 0 1 s01 hs01
    have hts02 := hs 0 2 s02 hs02
    have hts12 := hs 1 2 s12 hs12
    dsimp only [q2]
    have t1 := abs_add_le (r0 * w 0 ^ 2 + r1 * w 1 ^ 2 + r2 * w 2 ^ 2)
      (2 * (s01 * (w 0 * w 1) + s02 * (w 0 * w 2) + s12 * (w 1 * w 2)))
    have t2 := abs_add_le (r0 * w 0 ^ 2 + r1 * w 1 ^ 2) (r2 * w 2 ^ 2)
    have t3 := abs_add_le (r0 * w 0 ^ 2) (r1 * w 1 ^ 2)
    have t4 := abs_add_le (s01 * (w 0 * w 1) + s02 * (w 0 * w 2)) (s12 * (w 1 * w 2))
    have t5 := abs_add_le (s01 * (w 0 * w 1)) (s02 * (w 0 * w 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t1
    linarith
  have hqq2 : |q * q2| ≤ 126 * M ^ 3 * P ^ 3 := by
    have hq_bd : |q| ≤ 6 * M * P := by
      dsimp only [q]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [abs_mul]
    calc |q| * |q2| ≤ (6 * M * P) * (21 * M ^ 2 * P) :=
          mul_le_mul hq_bd hq2_full (abs_nonneg _) (by positivity)
      _ = 126 * M ^ 3 * P ^ 2 := by ring
      _ ≤ 126 * M ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have hg_bd : ∀ k e rA rB sAB : ℝ, ∀ a b : Fin 3, |k| ≤ 1 → |e| ≤ M * P →
      |rA| ≤ 3 * M ^ 2 → |rB| ≤ 3 * M ^ 2 → |sAB| ≤ 2 * M ^ 2 →
      |k * (2 * e * (rA * w a ^ 2 + rB * w b ^ 2 + 2 * (sAB * (w a * w b))))| ≤
        20 * M ^ 3 * P ^ 3 := fun k e rA rB sAB a b hk he hrA hrB hsAB => by
    have hm := hq2_sub a b rA rB sAB hrA hrB hsAB
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc |k| * (2 * |e| * |rA * w a ^ 2 + rB * w b ^ 2 + 2 * (sAB * (w a * w b))|)
        ≤ 1 * (2 * (M * P) * (10 * M ^ 2 * P)) := by
          have := mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 2)
          gcongr
      _ = 20 * M ^ 3 * P ^ 2 := by ring
      _ ≤ 20 * M ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have hg01 := hg_bd k01 e01 r0 r1 s01 0 1 hk01 he01 hr0 hr1 hs01
  have hg02 := hg_bd k02 e02 r0 r2 s02 0 2 hk02 he02 hr0 hr2 hs02
  have hg12 := hg_bd k12 e12 r1 r2 s12 1 2 hk12 he12 hr1 hr2 hs12
  have he01_2 := hsq_bd k01 e01 hk01 he01
  have he02_2 := hsq_bd k02 e02 hk02 he02
  have he12_2 := hsq_bd k12 e12 hk12 he12
  have he01_3 := hcb_bd k01 e01 hk01 he01
  have he02_3 := hcb_bd k02 e02 hk02 he02
  have he12_3 := hcb_bd k12 e12 hk12 he12
  have hP3_eq : P ^ 3 = ∏ c : Fin 3, (1 + w c ^ 2) ^ 3 := by simp [P, Finset.prod_pow]
  rw [← hP3_eq]
  set T1 := (1 / 2 : ℝ) * ((e01 + e02 + e12) ^ 2 - (k01 * e01 ^ 2 + k02 * e02 ^ 2 + k12 * e12 ^ 2))
  set T2 := (1 / 6 : ℝ) * ((e01 + e02 + e12) ^ 3 - (k01 * e01 ^ 3 + k02 * e02 ^ 3 + k12 * e12 ^ 3))
  set T3 := (1 / 4 : ℝ) * (q * q2 - (k01 * g01 + k02 * g02 + k12 * g12))
  have hT1 : |T1| ≤ 6 * M ^ 2 * P ^ 3 := by
    dsimp only [T1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have t1 := abs_sub ((e01 + e02 + e12) ^ 2) (k01 * e01 ^ 2 + k02 * e02 ^ 2 + k12 * e12 ^ 2)
    have t2 := abs_add_le (k01 * e01 ^ 2 + k02 * e02 ^ 2) (k12 * e12 ^ 2)
    have t3 := abs_add_le (k01 * e01 ^ 2) (k02 * e02 ^ 2)
    rw [abs_of_nonneg (sq_nonneg (e01 + e02 + e12))] at t1
    linarith
  have hT2 : |T2| ≤ 5 * M ^ 3 * P ^ 3 := by
    dsimp only [T2]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have t1 := abs_sub ((e01 + e02 + e12) ^ 3) (k01 * e01 ^ 3 + k02 * e02 ^ 3 + k12 * e12 ^ 3)
    have t2 := abs_add_le (k01 * e01 ^ 3 + k02 * e02 ^ 3) (k12 * e12 ^ 3)
    have t3 := abs_add_le (k01 * e01 ^ 3) (k02 * e02 ^ 3)
    linarith
  have hT3 : |T3| ≤ 47 * M ^ 3 * P ^ 3 := by
    dsimp only [T3]
    change |k01 * g01| ≤ 20 * M ^ 3 * P ^ 3 at hg01
    change |k02 * g02| ≤ 20 * M ^ 3 * P ^ 3 at hg02
    change |k12 * g12| ≤ 20 * M ^ 3 * P ^ 3 at hg12
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    have t1 := abs_sub (q * q2) (k01 * g01 + k02 * g02 + k12 * g12)
    have t2 := abs_add_le (k01 * g01 + k02 * g02) (k12 * g12)
    have t3 := abs_add_le (k01 * g01) (k02 * g02)
    have hMP3 : 0 ≤ M ^ 3 * P ^ 3 := by positivity
    linarith
  have hm1 := abs_sub (T1 + T2) T3
  have hm2 := abs_add_le T1 T2
  have hP3_nn : 0 ≤ P ^ 3 := by positivity
  have hcomb : 6 * M ^ 2 * P ^ 3 + 5 * M ^ 3 * P ^ 3 + 47 * M ^ 3 * P ^ 3 ≤
      200 * (M ^ 3 + M ^ 2 + 1) * P ^ 3 := by
    nlinarith [pow_nonneg hM_nn 2, pow_nonneg hM_nn 3]
  change |T1 + T2 - T3| ≤ _
  linarith

private lemma prod_succAbove_le (a : Fin 4) (z : Fin 4 → ℝ) :
    ∏ k : Fin 3, (1 + z (a.succAbove k) ^ 2) ^ 3 ≤ ∏ c : Fin 4, (1 + z c ^ 2) ^ 3 := by
  rw [Fin.prod_univ_succAbove (fun c => (1 + z c ^ 2) ^ 3) a]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => by positivity)
    (one_le_pow₀ (by linarith [sq_nonneg (z a)]))

private lemma abs_sum3_sq_le {M a b c : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M) :
    |a ^ 2 + b ^ 2 + c ^ 2| ≤ 3 * M ^ 2 := by
  have hnn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by positivity
  rw [abs_of_nonneg hnn]
  have ha2 : a ^ 2 ≤ M ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) ha 2
  have hb2 : b ^ 2 ≤ M ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg b) hb 2
  have hc2 : c ^ 2 ≤ M ^ 2 := by rw [← sq_abs c]; exact pow_le_pow_left₀ (abs_nonneg c) hc 2
  linarith

private lemma abs_sum2_mul_le {M a b c d : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hc : |c| ≤ M)
    (hd : |d| ≤ M) : |a * b + c * d| ≤ 2 * M ^ 2 := by
  have t := abs_add_le (a * b) (c * d)
  rw [abs_mul, abs_mul] at t
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have h1 : |a| * |b| ≤ M ^ 2 := by
    calc |a| * |b| ≤ M * M := mul_le_mul ha hb (abs_nonneg b) hM
      _ = M ^ 2 := by ring
  have h2 : |c| * |d| ≤ M ^ 2 := by
    calc |c| * |d| ≤ M * M := mul_le_mul hc hd (abs_nonneg d) hM
      _ = M ^ 2 := by ring
  linarith

/-- Exact evaluation of `cubicTaylorApprox t m A` when `d = 4`, `t ∈ (0, 1)`, `A` is symmetric,
and `∀ a, A a a = 0`. -/
theorem cubicTaylorApprox_d4_eq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : Fin 4 → ℝ)
    {A : Matrix (Fin 4) (Fin 4) ℝ} (hA : A.IsHermitian) (hdiag : ∀ a, A a a = 0) :
    cubicTaylorApprox t m A =
      (A 0 1 * A 2 3 + A 0 2 * A 1 3 + A 0 3 * A 1 2) *
          dCoef1 t (m 0) * dCoef1 t (m 1) * dCoef1 t (m 2) * dCoef1 t (m 3) +
        (1 / 2 : ℝ) *
          (A 0 1 ^ 2 * A 2 3 * dCoef2 t (m 0) * dCoef2 t (m 1) * dCoef1 t (m 2) * dCoef1 t (m 3) +
            A 0 1 * A 2 3 ^ 2 * dCoef1 t (m 0) * dCoef1 t (m 1) * dCoef2 t (m 2) * dCoef2 t (m 3) +
            A 0 2 ^ 2 * A 1 3 * dCoef2 t (m 0) * dCoef1 t (m 1) * dCoef2 t (m 2) * dCoef1 t (m 3) +
            A 0 2 * A 1 3 ^ 2 * dCoef1 t (m 0) * dCoef2 t (m 1) * dCoef1 t (m 2) * dCoef2 t (m 3) +
            A 0 3 ^ 2 * A 1 2 * dCoef2 t (m 0) * dCoef1 t (m 1) * dCoef1 t (m 2) * dCoef2 t (m 3) +
            A 0 3 * A 1 2 ^ 2 * dCoef1 t (m 0) * dCoef2 t (m 1) * dCoef2 t (m 2) * dCoef1 t (m 3)) +
        ((A 0 1 * A 0 3 * A 1 2 + A 0 1 * A 0 2 * A 1 3) *
            dCoef2 t (m 0) * dCoef2 t (m 1) * dCoef1 t (m 2) * dCoef1 t (m 3) +
          (A 0 2 * A 0 3 * A 1 2 + A 0 1 * A 0 2 * A 2 3) *
            dCoef2 t (m 0) * dCoef1 t (m 1) * dCoef2 t (m 2) * dCoef1 t (m 3) +
          (A 0 2 * A 0 3 * A 1 3 + A 0 1 * A 0 3 * A 2 3) *
            dCoef2 t (m 0) * dCoef1 t (m 1) * dCoef1 t (m 2) * dCoef2 t (m 3) +
          (A 0 2 * A 1 2 * A 1 3 + A 0 1 * A 1 2 * A 2 3) *
            dCoef1 t (m 0) * dCoef2 t (m 1) * dCoef2 t (m 2) * dCoef1 t (m 3) +
          (A 0 3 * A 1 2 * A 1 3 + A 0 1 * A 1 3 * A 2 3) *
            dCoef1 t (m 0) * dCoef2 t (m 1) * dCoef1 t (m 2) * dCoef2 t (m 3) +
          (A 0 3 * A 1 2 * A 2 3 + A 0 2 * A 1 3 * A 2 3) *
            dCoef1 t (m 0) * dCoef1 t (m 1) * dCoef2 t (m 2) * dCoef2 t (m 3)) +
        (A 0 1 * A 0 2 * A 0 3 *
            dCoef3 t (m 0) * dCoef1 t (m 1) * dCoef1 t (m 2) * dCoef1 t (m 3) +
          A 0 1 * A 1 2 * A 1 3 *
            dCoef1 t (m 0) * dCoef3 t (m 1) * dCoef1 t (m 2) * dCoef1 t (m 3) +
          A 0 2 * A 1 2 * A 2 3 *
            dCoef1 t (m 0) * dCoef1 t (m 1) * dCoef3 t (m 2) * dCoef1 t (m 3) +
          A 0 3 * A 1 3 * A 2 3 *
            dCoef1 t (m 0) * dCoef1 t (m 1) * dCoef1 t (m 2) * dCoef3 t (m 3)) := by
  have hs01 : A 1 0 = A 0 1 := by simpa using hA.apply 0 1
  have hs02 : A 2 0 = A 0 2 := by simpa using hA.apply 0 2
  have hs03 : A 3 0 = A 0 3 := by simpa using hA.apply 0 3
  have hs12 : A 2 1 = A 1 2 := by simpa using hA.apply 1 2
  have hs13 : A 3 1 = A 1 3 := by simpa using hA.apply 1 3
  have hs23 : A 3 2 = A 2 3 := by simpa using hA.apply 2 3
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  have hd3 := hdiag 3
  set M : ℝ := 1 + |A 0 1| + |A 0 2| + |A 0 3| + |A 1 2| + |A 1 3| + |A 2 3|
  have hnn01 := abs_nonneg (A 0 1)
  have hnn02 := abs_nonneg (A 0 2)
  have hnn03 := abs_nonneg (A 0 3)
  have hnn12 := abs_nonneg (A 1 2)
  have hnn13 := abs_nonneg (A 1 3)
  have hnn23 := abs_nonneg (A 2 3)
  have hM01 : |A 0 1| ≤ M := by dsimp [M]; linarith
  have hM02 : |A 0 2| ≤ M := by dsimp [M]; linarith
  have hM03 : |A 0 3| ≤ M := by dsimp [M]; linarith
  have hM12 : |A 1 2| ≤ M := by dsimp [M]; linarith
  have hM13 : |A 1 3| ≤ M := by dsimp [M]; linarith
  have hM23 : |A 2 3| ≤ M := by dsimp [M]; linarith
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  set R0 : ℝ := A 0 1 ^ 2 + A 0 2 ^ 2 + A 0 3 ^ 2
  set R1 : ℝ := A 0 1 ^ 2 + A 1 2 ^ 2 + A 1 3 ^ 2
  set R2 : ℝ := A 0 2 ^ 2 + A 1 2 ^ 2 + A 2 3 ^ 2
  set R3 : ℝ := A 0 3 ^ 2 + A 1 3 ^ 2 + A 2 3 ^ 2
  set S01 : ℝ := A 0 2 * A 1 2 + A 0 3 * A 1 3
  set S02 : ℝ := A 0 1 * A 1 2 + A 0 3 * A 2 3
  set S03 : ℝ := A 0 1 * A 1 3 + A 0 2 * A 2 3
  set S12 : ℝ := A 0 1 * A 0 2 + A 1 3 * A 2 3
  set S13 : ℝ := A 0 1 * A 0 3 + A 1 2 * A 2 3
  set S23 : ℝ := A 0 2 * A 0 3 + A 1 2 * A 1 3
  have hR0 : |R0| ≤ 3 * M ^ 2 := abs_sum3_sq_le hM01 hM02 hM03
  have hR1 : |R1| ≤ 3 * M ^ 2 := abs_sum3_sq_le hM01 hM12 hM13
  have hR2 : |R2| ≤ 3 * M ^ 2 := abs_sum3_sq_le hM02 hM12 hM23
  have hR3 : |R3| ≤ 3 * M ^ 2 := abs_sum3_sq_le hM03 hM13 hM23
  have hS01 : |S01| ≤ 2 * M ^ 2 := abs_sum2_mul_le hM02 hM12 hM03 hM13
  have hS02 : |S02| ≤ 2 * M ^ 2 := abs_sum2_mul_le hM01 hM12 hM03 hM23
  have hS03 : |S03| ≤ 2 * M ^ 2 := abs_sum2_mul_le hM01 hM13 hM02 hM23
  have hS12 : |S12| ≤ 2 * M ^ 2 := abs_sum2_mul_le hM01 hM02 hM13 hM23
  have hS13 : |S13| ≤ 2 * M ^ 2 := abs_sum2_mul_le hM01 hM03 hM12 hM23
  have hS23 : |S23| ≤ 2 * M ^ 2 := abs_sum2_mul_le hM02 hM03 hM12 hM13
  let f11 : (Fin 4 → ℝ) → ℝ := fun z => (1 / 8 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) ^ 2
  let f12 : (Fin 4 → ℝ) → ℝ := fun z => (1 / 4 : ℝ) * ((z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (A ^ 2 *ᵥ z)))
  let f111 : (Fin 4 → ℝ) → ℝ := fun z => (1 / 48 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) ^ 3
  let fsub : (Fin 4 → ℝ) → ℝ := fun z => f11 z - f12 z
  let P_poly : (Fin 4 → ℝ) → ℝ := fun z => fsub z + f111 z
  have hf11_int : StdPolyInt t m f11 := (stdPolyInt_quad_sq t m A).const_mul (1 / 8)
  have hf12_int : StdPolyInt t m f12 := (stdPolyInt_quad_mul_quad t m A (A ^ 2)).const_mul (1 / 4)
  have hf111_int : StdPolyInt t m f111 := (stdPolyInt_quad_cube t m A).const_mul (1 / 48)
  have hfsub_int : StdPolyInt t m fsub := hf11_int.sub hf12_int
  have hP_eval : cubicTaylorApprox t m A = stdPolyExpect t m P_poly := by
    rw [cubicTaylorApprox_eq_three_terms (by decide) ht m hdiag,
      ← stdPolyExpect_const_mul t m (1 / 8), ← stdPolyExpect_const_mul t m (1 / 4),
      ← stdPolyExpect_const_mul t m (1 / 48)]
    change _ = stdPolyExpect t m (fun z => fsub z + f111 z)
    rw [stdPolyExpect_add hfsub_int hf111_int]
    change _ = stdPolyExpect t m (fun z => f11 z - f12 z) + _
    rw [stdPolyExpect_sub hf11_int hf12_int]
  let c1111 : ℝ := A 0 1 * A 2 3 + A 0 2 * A 1 3 + A 0 3 * A 1 2 -
    3 * (A 0 1 * A 0 2 * A 0 3 + A 0 1 * A 1 2 * A 1 3 +
      A 0 2 * A 1 2 * A 2 3 + A 0 3 * A 1 3 * A 2 3)
  let c3111 : ℝ := A 0 1 * A 0 2 * A 0 3
  let c1311 : ℝ := A 0 1 * A 1 2 * A 1 3
  let c1131 : ℝ := A 0 2 * A 1 2 * A 2 3
  let c1113 : ℝ := A 0 3 * A 1 3 * A 2 3
  let c2211 : ℝ := (1 / 2 : ℝ) * A 0 1 ^ 2 * A 2 3 + A 0 1 * A 0 3 * A 1 2 + A 0 1 * A 0 2 * A 1 3
  let c2121 : ℝ := (1 / 2 : ℝ) * A 0 2 ^ 2 * A 1 3 + A 0 2 * A 0 3 * A 1 2 + A 0 1 * A 0 2 * A 2 3
  let c2112 : ℝ := (1 / 2 : ℝ) * A 0 3 ^ 2 * A 1 2 + A 0 2 * A 0 3 * A 1 3 + A 0 1 * A 0 3 * A 2 3
  let c1221 : ℝ := (1 / 2 : ℝ) * A 0 3 * A 1 2 ^ 2 + A 0 2 * A 1 2 * A 1 3 + A 0 1 * A 1 2 * A 2 3
  let c1212 : ℝ := (1 / 2 : ℝ) * A 0 2 * A 1 3 ^ 2 + A 0 3 * A 1 2 * A 1 3 + A 0 1 * A 1 3 * A 2 3
  let c1122 : ℝ := (1 / 2 : ℝ) * A 0 1 * A 2 3 ^ 2 + A 0 3 * A 1 2 * A 2 3 + A 0 2 * A 1 3 * A 2 3
  let mon : ℝ → ℕ → ℕ → ℕ → ℕ → (Fin 4 → ℝ) → ℝ := fun c e0 e1 e2 e3 z =>
    c * (z 0 ^ e0 * z 1 ^ e1 * z 2 ^ e2 * z 3 ^ e3)
  let s1 : (Fin 4 → ℝ) → ℝ := fun z => mon c1111 1 1 1 1 z + mon c3111 3 1 1 1 z
  let s2 : (Fin 4 → ℝ) → ℝ := fun z => s1 z + mon c1311 1 3 1 1 z
  let s3 : (Fin 4 → ℝ) → ℝ := fun z => s2 z + mon c1131 1 1 3 1 z
  let s4 : (Fin 4 → ℝ) → ℝ := fun z => s3 z + mon c1113 1 1 1 3 z
  let s5 : (Fin 4 → ℝ) → ℝ := fun z => s4 z + mon c2211 2 2 1 1 z
  let s6 : (Fin 4 → ℝ) → ℝ := fun z => s5 z + mon c2121 2 1 2 1 z
  let s7 : (Fin 4 → ℝ) → ℝ := fun z => s6 z + mon c2112 2 1 1 2 z
  let s8 : (Fin 4 → ℝ) → ℝ := fun z => s7 z + mon c1221 1 2 2 1 z
  let s9 : (Fin 4 → ℝ) → ℝ := fun z => s8 z + mon c1212 1 2 1 2 z
  let mainF : (Fin 4 → ℝ) → ℝ := fun z => s9 z + mon c1122 1 1 2 2 z
  let r0_fn := faceRem 0 0 0 (A 1 2) (A 1 3) (A 2 3) R1 R2 R3 S12 S13 S23
  let r1_fn := faceRem 0 0 1 (A 0 2) (A 0 3) (A 2 3) R0 R2 R3 S02 S03 S23
  let r2_fn := faceRem 0 1 1 (A 0 1) (A 0 3) (A 1 3) R0 R1 R3 S01 S03 S13
  let r3_fn := faceRem 1 1 1 (A 0 1) (A 0 2) (A 1 2) R0 R1 R2 S01 S02 S12
  let b0 : (Fin 4 → ℝ) → ℝ := fun z => r0_fn (fun k => z ((0 : Fin 4).succAbove k))
  let b1 : (Fin 4 → ℝ) → ℝ := fun z => r1_fn (fun k => z ((1 : Fin 4).succAbove k))
  let b2 : (Fin 4 → ℝ) → ℝ := fun z => r2_fn (fun k => z ((2 : Fin 4).succAbove k))
  let b3 : (Fin 4 → ℝ) → ℝ := fun z => r3_fn (fun k => z ((3 : Fin 4).succAbove k))
  have s0 : (0 : Fin 4).succAbove 0 = 1 := by decide
  have s0b : (0 : Fin 4).succAbove 1 = 2 := by decide
  have s0c : (0 : Fin 4).succAbove 2 = 3 := by decide
  have s1a : (1 : Fin 4).succAbove 0 = 0 := by decide
  have s1b : (1 : Fin 4).succAbove 1 = 2 := by decide
  have s1c : (1 : Fin 4).succAbove 2 = 3 := by decide
  have s2a : (2 : Fin 4).succAbove 0 = 0 := by decide
  have s2b : (2 : Fin 4).succAbove 1 = 1 := by decide
  have s2c : (2 : Fin 4).succAbove 2 = 3 := by decide
  have s3a : (3 : Fin 4).succAbove 0 = 0 := by decide
  have s3b : (3 : Fin 4).succAbove 1 = 1 := by decide
  have s3c : (3 : Fin 4).succAbove 2 = 2 := by decide
  have hpoly_eq : P_poly = fun z => (((mainF z + b0 z) + b1 z) + b2 z) + b3 z := by
    ext z
    have hq1 : z ⬝ᵥ (A *ᵥ z) = 2 * (A 0 1 * z 0 * z 1 + A 0 2 * z 0 * z 2 +
        A 0 3 * z 0 * z 3 + A 1 2 * z 1 * z 2 + A 1 3 * z 1 * z 3 + A 2 3 * z 2 * z 3) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, hd0, hd1, hd2, hd3,
        hs01, hs02, hs03, hs12, hs13, hs23]
      ring
    have hq2 : z ⬝ᵥ (A ^ 2 *ᵥ z) = R0 * z 0 ^ 2 + R1 * z 1 ^ 2 + R2 * z 2 ^ 2 +
        R3 * z 3 ^ 2 + 2 * (S01 * z 0 * z 1 + S02 * z 0 * z 2 + S03 * z 0 * z 3 +
          S12 * z 1 * z 2 + S13 * z 1 * z 3 + S23 * z 2 * z 3) := by
      simp only [dotProduct, Matrix.mulVec, sq, Matrix.mul_apply, Fin.sum_univ_four,
        hd0, hd1, hd2, hd3, hs01, hs02, hs03, hs12, hs13, hs23]
      dsimp only [R0, R1, R2, R3, S01, S02, S03, S12, S13, S23]
      ring
    have hf11_d := edge_sq_decomp (A 0 1 * (z 0 * z 1)) (A 0 2 * (z 0 * z 2))
      (A 0 3 * (z 0 * z 3)) (A 1 2 * (z 1 * z 2)) (A 1 3 * (z 1 * z 3)) (A 2 3 * (z 2 * z 3))
    have hf111_d := edge_cube_decomp (A 0 1 * (z 0 * z 1)) (A 0 2 * (z 0 * z 2))
      (A 0 3 * (z 0 * z 3)) (A 1 2 * (z 1 * z 2)) (A 1 3 * (z 1 * z 3)) (A 2 3 * (z 2 * z 3))
    have hf12_d := q12_decomp (z 0) (z 1) (z 2) (z 3) (A 0 1) (A 0 2) (A 0 3) (A 1 2) (A 1 3)
      (A 2 3) R0 R1 R2 R3 S01 S02 S03 S12 S13 S23
    have hf11_val : f11 z = (1 / 8 : ℝ) * (2 * (A 0 1 * (z 0 * z 1) + A 0 2 * (z 0 * z 2) +
        A 0 3 * (z 0 * z 3) + A 1 2 * (z 1 * z 2) + A 1 3 * (z 1 * z 3) +
        A 2 3 * (z 2 * z 3))) ^ 2 := by
      dsimp only [f11]; rw [hq1]; ring
    have hf111_val : f111 z = (1 / 48 : ℝ) * (2 * (A 0 1 * (z 0 * z 1) + A 0 2 * (z 0 * z 2) +
        A 0 3 * (z 0 * z 3) + A 1 2 * (z 1 * z 2) + A 1 3 * (z 1 * z 3) +
        A 2 3 * (z 2 * z 3))) ^ 3 := by
      dsimp only [f111]; rw [hq1]; ring
    have hf12_val : -(f12 z) = -(1 / 4 : ℝ) * ((2 * (A 0 1 * z 0 * z 1 + A 0 2 * z 0 * z 2 +
        A 0 3 * z 0 * z 3 + A 1 2 * z 1 * z 2 + A 1 3 * z 1 * z 3 + A 2 3 * z 2 * z 3)) *
        (R0 * z 0 ^ 2 + R1 * z 1 ^ 2 + R2 * z 2 ^ 2 + R3 * z 3 ^ 2 +
          2 * (S01 * z 0 * z 1 + S02 * z 0 * z 2 + S03 * z 0 * z 3 +
            S12 * z 1 * z 2 + S13 * z 1 * z 3 + S23 * z 2 * z 3))) := by
      dsimp only [f12]; rw [hq1, hq2]; ring
    have hstar : A 0 1 * S23 + A 0 2 * S13 + A 0 3 * S12 + A 1 2 * S03 + A 1 3 * S02 +
        A 2 3 * S01 = 3 * (A 0 1 * A 0 2 * A 0 3 + A 0 1 * A 1 2 * A 1 3 +
          A 0 2 * A 1 2 * A 2 3 + A 0 3 * A 1 3 * A 2 3) := by
      dsimp only [S01, S02, S03, S12, S13, S23]; ring
    dsimp only [P_poly, fsub]
    rw [show f11 z - f12 z + f111 z = f11 z + -(f12 z) + f111 z by ring,
      hf11_val, hf12_val, hf111_val, hf11_d, hf12_d, hf111_d]
    dsimp only [mainF, s9, s8, s7, s6, s5, s4, s3, s2, s1, mon,
      b0, b1, b2, b3, r0_fn, r1_fn, r2_fn, r3_fn, faceRem,
      c1111, c3111, c1311, c1131, c1113, c2211, c2121, c2112, c1221, c1212, c1122]
    rw [s0, s0b, s0c, s1a, s1b, s1c, s2a, s2b, s2c, s3a, s3b, s3c, ← hstar]
    ring
  have int_mon : ∀ (c : ℝ) (e0 e1 e2 e3 : ℕ), StdPolyInt t m (mon c e0 e1 e2 e3) := by
    intro c e0 e1 e2 e3
    let e : Fin 4 → ℕ := ![e0, e1, e2, e3]
    have heq : mon c e0 e1 e2 e3 = fun z => c * ∏ a : Fin 4, z a ^ e a := by
      ext z; simp [mon, e, Fin.prod_univ_four, mul_assoc]
    rw [heq]
    exact (stdPolyInt_monomial t m e).const_mul c
  have hs1 : StdPolyInt t m s1 := (int_mon c1111 1 1 1 1).add (int_mon c3111 3 1 1 1)
  have hs2 : StdPolyInt t m s2 := hs1.add (int_mon c1311 1 3 1 1)
  have hs3 : StdPolyInt t m s3 := hs2.add (int_mon c1131 1 1 3 1)
  have hs4 : StdPolyInt t m s4 := hs3.add (int_mon c1113 1 1 1 3)
  have hs5 : StdPolyInt t m s5 := hs4.add (int_mon c2211 2 2 1 1)
  have hs6 : StdPolyInt t m s6 := hs5.add (int_mon c2121 2 1 2 1)
  have hs7 : StdPolyInt t m s7 := hs6.add (int_mon c2112 2 1 1 2)
  have hs8 : StdPolyInt t m s8 := hs7.add (int_mon c1221 1 2 2 1)
  have hs9 : StdPolyInt t m s9 := hs8.add (int_mon c1212 1 2 1 2)
  have hmain_int : StdPolyInt t m mainF := hs9.add (int_mon c1122 1 1 2 2)
  have hbucket : ∀ (a : Fin 4) (r : (Fin 3 → ℝ) → ℝ), Measurable r →
      (∀ w : Fin 3 → ℝ, |r w| ≤ 200 * (M ^ 3 + M ^ 2 + 1) * ∏ c : Fin 3, (1 + w c ^ 2) ^ 3) →
      StdPolyInt t m (fun z => r (fun k => z (a.succAbove k))) := fun a r hm hb =>
    stdPolyInt_of_abs_le t m (hm.comp (measurable_pi_iff.mpr fun k =>
      measurable_pi_apply (a.succAbove k))) (200 * (M ^ 3 + M ^ 2 + 1)) fun z =>
      (hb (fun k => z (a.succAbove k))).trans (mul_le_mul_of_nonneg_left
        (prod_succAbove_le a z) (by positivity))
  have hk0 : |(0 : ℝ)| ≤ 1 := by norm_num
  have hk1 : |(1 : ℝ)| ≤ 1 := by norm_num
  have hb0_int : StdPolyInt t m b0 := hbucket 0 r0_fn (measurable_faceRem _ _ _ _ _ _ _ _ _ _ _ _)
    fun w => abs_faceRem_le hM_nn w hk0 hk0 hk0 hM12 hM13 hM23 hR1 hR2 hR3 hS12 hS13 hS23
  have hb1_int : StdPolyInt t m b1 := hbucket 1 r1_fn (measurable_faceRem _ _ _ _ _ _ _ _ _ _ _ _)
    fun w => abs_faceRem_le hM_nn w hk0 hk0 hk1 hM02 hM03 hM23 hR0 hR2 hR3 hS02 hS03 hS23
  have hb2_int : StdPolyInt t m b2 := hbucket 2 r2_fn (measurable_faceRem _ _ _ _ _ _ _ _ _ _ _ _)
    fun w => abs_faceRem_le hM_nn w hk0 hk1 hk1 hM01 hM03 hM13 hR0 hR1 hR3 hS01 hS03 hS13
  have hb3_int : StdPolyInt t m b3 := hbucket 3 r3_fn (measurable_faceRem _ _ _ _ _ _ _ _ _ _ _ _)
    fun w => abs_faceRem_le hM_nn w hk1 hk1 hk1 hM01 hM02 hM12 hR0 hR1 hR2 hS01 hS02 hS12
  have hb01_int : StdPolyInt t m (fun z => mainF z + b0 z) := hmain_int.add hb0_int
  have hb012_int : StdPolyInt t m (fun z => (mainF z + b0 z) + b1 z) := hb01_int.add hb1_int
  have hb0123_int : StdPolyInt t m (fun z => ((mainF z + b0 z) + b1 z) + b2 z) :=
    hb012_int.add hb2_int
  rw [hP_eval, hpoly_eq, stdPolyExpect_add hb0123_int hb3_int,
    stdPolyExpect_add hb012_int hb2_int, stdPolyExpect_add hb01_int hb1_int,
    stdPolyExpect_add hmain_int hb0_int,
    stdPolyExpect_eq_zero_of_omit 0 ht m r0_fn, stdPolyExpect_eq_zero_of_omit 1 ht m r1_fn,
    stdPolyExpect_eq_zero_of_omit 2 ht m r2_fn, stdPolyExpect_eq_zero_of_omit 3 ht m r3_fn,
    add_zero, add_zero, add_zero, add_zero]
  have eval_mon : ∀ (c : ℝ) (e0 e1 e2 e3 : ℕ),
      stdPolyExpect t m (mon c e0 e1 e2 e3) =
        c * ((∫ x, centeredInd t (m 0) x * x ^ e0 ∂gaussianReal 0 1) *
          (∫ x, centeredInd t (m 1) x * x ^ e1 ∂gaussianReal 0 1) *
          (∫ x, centeredInd t (m 2) x * x ^ e2 ∂gaussianReal 0 1) *
          (∫ x, centeredInd t (m 3) x * x ^ e3 ∂gaussianReal 0 1)) := by
    intro c e0 e1 e2 e3
    let e : Fin 4 → ℕ := ![e0, e1, e2, e3]
    have heq : mon c e0 e1 e2 e3 = fun z => c * ∏ a : Fin 4, z a ^ e a := by
      ext z; simp [mon, e, Fin.prod_univ_four, mul_assoc]
    rw [heq, stdPolyExpect_const_mul, stdPolyExpect_monomial, monomialExpect_def,
      Fin.prod_univ_four]
    simp [e, mul_assoc]
  change stdPolyExpect t m (fun z => s9 z + mon c1122 1 1 2 2 z) = _
  rw [stdPolyExpect_add hs9 (int_mon c1122 1 1 2 2)]
  change stdPolyExpect t m (fun z => s8 z + mon c1212 1 2 1 2 z) + _ = _
  rw [stdPolyExpect_add hs8 (int_mon c1212 1 2 1 2)]
  change stdPolyExpect t m (fun z => s7 z + mon c1221 1 2 2 1 z) + _ + _ = _
  rw [stdPolyExpect_add hs7 (int_mon c1221 1 2 2 1)]
  change stdPolyExpect t m (fun z => s6 z + mon c2112 2 1 1 2 z) + _ + _ + _ = _
  rw [stdPolyExpect_add hs6 (int_mon c2112 2 1 1 2)]
  change stdPolyExpect t m (fun z => s5 z + mon c2121 2 1 2 1 z) + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs5 (int_mon c2121 2 1 2 1)]
  change stdPolyExpect t m (fun z => s4 z + mon c2211 2 2 1 1 z) + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs4 (int_mon c2211 2 2 1 1)]
  change stdPolyExpect t m (fun z => s3 z + mon c1113 1 1 1 3 z) + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs3 (int_mon c1113 1 1 1 3)]
  change stdPolyExpect t m (fun z => s2 z + mon c1131 1 1 3 1 z) + _ + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs2 (int_mon c1131 1 1 3 1)]
  change stdPolyExpect t m (fun z => s1 z + mon c1311 1 3 1 1 z) + _ + _ + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs1 (int_mon c1311 1 3 1 1)]
  change stdPolyExpect t m (fun z => mon c1111 1 1 1 1 z + mon c3111 3 1 1 1 z) +
    _ + _ + _ + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add (int_mon c1111 1 1 1 1) (int_mon c3111 3 1 1 1)]
  simp_rw [eval_mon]
  have hm1 : ∀ a : Fin 4,
      ∫ x, centeredInd t (m a) x * x ^ 1 ∂gaussianReal 0 1 = dCoef1 t (m a) := fun a => by
    simpa [pow_one, dCoef1_def] using integral_centeredInd_mul_id ht (m a)
  have hm2 : ∀ a : Fin 4,
      ∫ x, centeredInd t (m a) x * x ^ 2 ∂gaussianReal 0 1 = dCoef2 t (m a) := fun a =>
    integral_centeredInd_mul_sq ht (m a)
  have hm3 : ∀ a : Fin 4,
      ∫ x, centeredInd t (m a) x * x ^ 3 ∂gaussianReal 0 1 =
        dCoef3 t (m a) + 3 * dCoef1 t (m a) := fun a =>
    integral_centeredInd_mul_cube ht (m a)
  simp only [hm1, hm2, hm3]
  dsimp only [c1111, c3111, c1311, c1131, c1113, c2211, c2121, c2112, c1221, c1212, c1122]
  ring

end CubicEvaluation4

end Papers.arxiv_2207_00926

end
