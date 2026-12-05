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
# Exact Cubic Expansion (`d = 3`) for `arXiv:2207.00926v1`

This module evaluates `cubicTaylorApprox` exactly for `d = 3` (`cubicTaylorApprox_d3_eq`) in
terms of `dCoef1`, `dCoef2`, and `dCoef3` by subtracting coordinate-omission buckets annihilated by
`stdPolyExpect_eq_zero_of_omit`.

## Main declarations

- `Papers.arxiv_2207_00926.cubicTaylorApprox_d3_eq`: exact evaluation of `cubicTaylorApprox`
  for `d = 3`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology Matrix Finset

namespace Papers.arxiv_2207_00926

section CubicEvaluation3

private lemma abs_cubic_rem3_le {M : ℝ} (hM_nn : 0 ≤ M) (z : Fin 3 → ℝ) (u v : Fin 3)
    {x y zc : ℝ} (hx : |x| ≤ M) (hy : |y| ≤ M) (hzc : |zc| ≤ M) :
    |(1 / 2 : ℝ) * (x * (z u * z v)) ^ 2 + (1 / 6 : ℝ) * (x * (z u * z v)) ^ 3 -
      (1 / 2 : ℝ) * (x * (z u * z v)) * ((y ^ 2 + x ^ 2) * z u ^ 2 +
        (zc ^ 2 + x ^ 2) * z v ^ 2) - x * y * zc * (z u * z v) ^ 2| ≤
      (10 * (M ^ 3 + M ^ 2 + 1)) * ∏ c : Fin 3, (1 + z c ^ 2) ^ 3 := by
  set P : ℝ := ∏ c : Fin 3, (1 + z c ^ 2)
  have hP1 : 1 ≤ P := by
    calc (1 : ℝ) = ∏ _c : Fin 3, (1 : ℝ) := by simp
      _ ≤ P := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun c _ => by
          linarith [sq_nonneg (z c)]
  have hP2_le : P ^ 2 ≤ P ^ 3 := by nlinarith [sq_nonneg (P - 1)]
  have huv : |z u * z v| ≤ P := abs_mul_coord_le_prod_one_add_sq z u v
  have hu2 : z u ^ 2 ≤ P := sq_coord_le_prod_one_add_sq z u
  have hv2 : z v ^ 2 ≤ P := sq_coord_le_prod_one_add_sq z v
  set t1 := (1 / 2 : ℝ) * (x * (z u * z v)) ^ 2
  set t2 := (1 / 6 : ℝ) * (x * (z u * z v)) ^ 3
  set t3 := (1 / 2 : ℝ) * (x * (z u * z v)) *
    ((y ^ 2 + x ^ 2) * z u ^ 2 + (zc ^ 2 + x ^ 2) * z v ^ 2)
  set t4 := x * y * zc * (z u * z v) ^ 2
  have hterm1 : |t1| ≤ M ^ 2 * P ^ 3 := by
    dsimp only [t1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_mul]
    have hxu : |x| * |z u * z v| ≤ M * P := mul_le_mul hx huv (abs_nonneg _) hM_nn
    calc (1 / 2 : ℝ) * (|x| * |z u * z v|) ^ 2
        ≤ 1 * (M * P) ^ 2 := mul_le_mul (by norm_num)
            (pow_le_pow_left₀ (by positivity) hxu 2) (by positivity) zero_le_one
      _ = M ^ 2 * P ^ 2 := by ring
      _ ≤ M ^ 2 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (sq_nonneg M)
  have hterm2 : |t2| ≤ M ^ 3 * P ^ 3 := by
    dsimp only [t2]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), abs_pow, abs_mul]
    have hxu : |x| * |z u * z v| ≤ M * P := mul_le_mul hx huv (abs_nonneg _) hM_nn
    calc (1 / 6 : ℝ) * (|x| * |z u * z v|) ^ 3
        ≤ 1 * (M * P) ^ 3 := mul_le_mul (by norm_num)
            (pow_le_pow_left₀ (by positivity) hxu 3) (by positivity) zero_le_one
      _ = M ^ 3 * P ^ 3 := by ring
  have hterm3 : |t3| ≤ 2 * M ^ 3 * P ^ 3 := by
    dsimp only [t3]
    have hy2 : y ^ 2 + x ^ 2 ≤ 2 * M ^ 2 := by
      have := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn] : |y| ≤ |M|)
      have := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn] : |x| ≤ |M|)
      linarith
    have hzc2 : zc ^ 2 + x ^ 2 ≤ 2 * M ^ 2 := by
      have := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn] : |zc| ≤ |M|)
      have := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nn] : |x| ≤ |M|)
      linarith
    have hnn_lin : 0 ≤ (y ^ 2 + x ^ 2) * z u ^ 2 + (zc ^ 2 + x ^ 2) * z v ^ 2 := by positivity
    have hlin : |(y ^ 2 + x ^ 2) * z u ^ 2 + (zc ^ 2 + x ^ 2) * z v ^ 2| ≤ 4 * M ^ 2 * P := by
      rw [abs_of_nonneg hnn_lin]
      calc (y ^ 2 + x ^ 2) * z u ^ 2 + (zc ^ 2 + x ^ 2) * z v ^ 2
          ≤ (2 * M ^ 2) * P + (2 * M ^ 2) * P := by gcongr
        _ = 4 * M ^ 2 * P := by ring
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul]
    calc (1 / 2 : ℝ) * (|x| * |z u * z v|) *
          |(y ^ 2 + x ^ 2) * z u ^ 2 + (zc ^ 2 + x ^ 2) * z v ^ 2|
        ≤ (1 / 2 : ℝ) * (M * P) * (4 * M ^ 2 * P) := by
          have := mul_le_mul hx huv (abs_nonneg _) hM_nn
          gcongr
      _ = 2 * M ^ 3 * P ^ 2 := by ring
      _ ≤ 2 * M ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have hterm4 : |t4| ≤ M ^ 3 * P ^ 3 := by
    dsimp only [t4]
    rw [abs_mul, abs_mul, abs_mul, abs_pow]
    have huv2 : |z u * z v| ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huv 2
    calc |x| * |y| * |zc| * |z u * z v| ^ 2
        ≤ M * M * M * P ^ 2 := by gcongr
      _ = M ^ 3 * P ^ 2 := by ring
      _ ≤ M ^ 3 * P ^ 3 := mul_le_mul_of_nonneg_left hP2_le (by positivity)
  have htri1 := abs_sub (t1 + t2 - t3) t4
  have htri2 := abs_sub (t1 + t2) t3
  have htri3 := abs_add_le t1 t2
  have hP3_eq : P ^ 3 = ∏ c : Fin 3, (1 + z c ^ 2) ^ 3 := by simp [P, Finset.prod_pow]
  rw [← hP3_eq]
  have hcomb : M ^ 2 * P ^ 3 + M ^ 3 * P ^ 3 + 2 * M ^ 3 * P ^ 3 + M ^ 3 * P ^ 3 ≤
      10 * (M ^ 3 + M ^ 2 + 1) * P ^ 3 := by
    have hP3_nn : 0 ≤ P ^ 3 := by positivity
    nlinarith [pow_nonneg hM_nn 2, pow_nonneg hM_nn 3]
  change |t1 + t2 - t3 - t4| ≤ _
  linarith

/-- Exact evaluation of `cubicTaylorApprox t m A` when `d = 3`, `t ∈ (0, 1)`, `A` is symmetric,
and `∀ a, A a a = 0`. -/
theorem cubicTaylorApprox_d3_eq {t : ℝ} (ht : t ∈ Set.Ioo 0 1) (m : Fin 3 → ℝ)
    {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) (hdiag : ∀ a, A a a = 0) :
    cubicTaylorApprox t m A =
      A 0 1 * A 0 2 * dCoef2 t (m 0) * dCoef1 t (m 1) * dCoef1 t (m 2) +
        A 0 1 * A 1 2 * dCoef1 t (m 0) * dCoef2 t (m 1) * dCoef1 t (m 2) +
        A 0 2 * A 1 2 * dCoef1 t (m 0) * dCoef1 t (m 1) * dCoef2 t (m 2) +
        (1 / 2 : ℝ) * (A 0 1 ^ 2 * A 0 2 * dCoef3 t (m 0) * dCoef2 t (m 1) * dCoef1 t (m 2) +
          A 0 1 * A 0 2 ^ 2 * dCoef3 t (m 0) * dCoef1 t (m 1) * dCoef2 t (m 2) +
          A 0 1 ^ 2 * A 1 2 * dCoef2 t (m 0) * dCoef3 t (m 1) * dCoef1 t (m 2) +
          A 0 1 * A 1 2 ^ 2 * dCoef1 t (m 0) * dCoef3 t (m 1) * dCoef2 t (m 2) +
          A 0 2 ^ 2 * A 1 2 * dCoef2 t (m 0) * dCoef1 t (m 1) * dCoef3 t (m 2) +
          A 0 2 * A 1 2 ^ 2 * dCoef1 t (m 0) * dCoef2 t (m 1) * dCoef3 t (m 2)) +
        A 0 1 * A 0 2 * A 1 2 * dCoef2 t (m 0) * dCoef2 t (m 1) * dCoef2 t (m 2) := by
  have hs01 : A 1 0 = A 0 1 := by simpa using hA.apply 0 1
  have hs02 : A 2 0 = A 0 2 := by simpa using hA.apply 0 2
  have hs12 : A 2 1 = A 1 2 := by simpa using hA.apply 1 2
  have hd0 := hdiag 0
  have hd1 := hdiag 1
  have hd2 := hdiag 2
  let M : ℝ := 1 + |A 0 1| + |A 0 2| + |A 1 2|
  have hM : |A 0 1| ≤ M ∧ |A 0 2| ≤ M ∧ |A 1 2| ≤ M := by
    refine ⟨?_, ?_, ?_⟩ <;> dsimp [M] <;>
      linarith [abs_nonneg (A 0 1), abs_nonneg (A 0 2), abs_nonneg (A 1 2)]
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let f11 : (Fin 3 → ℝ) → ℝ := fun z => (1 / 8 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) ^ 2
  let f12 : (Fin 3 → ℝ) → ℝ := fun z => (1 / 4 : ℝ) * ((z ⬝ᵥ (A *ᵥ z)) * (z ⬝ᵥ (A ^ 2 *ᵥ z)))
  let f111 : (Fin 3 → ℝ) → ℝ := fun z => (1 / 48 : ℝ) * (z ⬝ᵥ (A *ᵥ z)) ^ 3
  let fsub : (Fin 3 → ℝ) → ℝ := fun z => f11 z - f12 z
  let P_poly : (Fin 3 → ℝ) → ℝ := fun z => fsub z + f111 z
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
  let c211 : ℝ := A 0 1 * A 0 2 - (3 / 2 : ℝ) * (A 0 1 ^ 2 + A 0 2 ^ 2) * A 1 2
  let c121 : ℝ := A 0 1 * A 1 2 - (3 / 2 : ℝ) * (A 0 1 ^ 2 + A 1 2 ^ 2) * A 0 2
  let c112 : ℝ := A 0 2 * A 1 2 - (3 / 2 : ℝ) * (A 0 2 ^ 2 + A 1 2 ^ 2) * A 0 1
  let c321 : ℝ := (1 / 2 : ℝ) * A 0 1 ^ 2 * A 0 2
  let c312 : ℝ := (1 / 2 : ℝ) * A 0 1 * A 0 2 ^ 2
  let c231 : ℝ := (1 / 2 : ℝ) * A 0 1 ^ 2 * A 1 2
  let c132 : ℝ := (1 / 2 : ℝ) * A 0 1 * A 1 2 ^ 2
  let c213 : ℝ := (1 / 2 : ℝ) * A 0 2 ^ 2 * A 1 2
  let c123 : ℝ := (1 / 2 : ℝ) * A 0 2 * A 1 2 ^ 2
  let c222 : ℝ := A 0 1 * A 0 2 * A 1 2
  let mon : ℝ → ℕ → ℕ → ℕ → (Fin 3 → ℝ) → ℝ := fun c e0 e1 e2 z =>
    c * (z 0 ^ e0 * z 1 ^ e1 * z 2 ^ e2)
  let s1 : (Fin 3 → ℝ) → ℝ := fun z => mon c211 2 1 1 z + mon c121 1 2 1 z
  let s2 : (Fin 3 → ℝ) → ℝ := fun z => s1 z + mon c112 1 1 2 z
  let s3 : (Fin 3 → ℝ) → ℝ := fun z => s2 z + mon c321 3 2 1 z
  let s4 : (Fin 3 → ℝ) → ℝ := fun z => s3 z + mon c312 3 1 2 z
  let s5 : (Fin 3 → ℝ) → ℝ := fun z => s4 z + mon c231 2 3 1 z
  let s6 : (Fin 3 → ℝ) → ℝ := fun z => s5 z + mon c132 1 3 2 z
  let s7 : (Fin 3 → ℝ) → ℝ := fun z => s6 z + mon c213 2 1 3 z
  let s8 : (Fin 3 → ℝ) → ℝ := fun z => s7 z + mon c123 1 2 3 z
  let mainF : (Fin 3 → ℝ) → ℝ := fun z => s8 z + mon c222 2 2 2 z
  let r0 : (Fin 2 → ℝ) → ℝ := fun w =>
    (1 / 2 : ℝ) * (A 1 2 * (w 0 * w 1)) ^ 2 + (1 / 6 : ℝ) * (A 1 2 * (w 0 * w 1)) ^ 3 -
      (1 / 2 : ℝ) * (A 1 2 * (w 0 * w 1)) * ((A 0 1 ^ 2 + A 1 2 ^ 2) * w 0 ^ 2 +
        (A 0 2 ^ 2 + A 1 2 ^ 2) * w 1 ^ 2) -
      A 1 2 * A 0 1 * A 0 2 * (w 0 * w 1) ^ 2
  let r1 : (Fin 2 → ℝ) → ℝ := fun w =>
    (1 / 2 : ℝ) * (A 0 2 * (w 0 * w 1)) ^ 2 + (1 / 6 : ℝ) * (A 0 2 * (w 0 * w 1)) ^ 3 -
      (1 / 2 : ℝ) * (A 0 2 * (w 0 * w 1)) * ((A 0 1 ^ 2 + A 0 2 ^ 2) * w 0 ^ 2 +
        (A 1 2 ^ 2 + A 0 2 ^ 2) * w 1 ^ 2) -
      A 0 2 * A 0 1 * A 1 2 * (w 0 * w 1) ^ 2
  let r2 : (Fin 2 → ℝ) → ℝ := fun w =>
    (1 / 2 : ℝ) * (A 0 1 * (w 0 * w 1)) ^ 2 + (1 / 6 : ℝ) * (A 0 1 * (w 0 * w 1)) ^ 3 -
      (1 / 2 : ℝ) * (A 0 1 * (w 0 * w 1)) * ((A 0 2 ^ 2 + A 0 1 ^ 2) * w 0 ^ 2 +
        (A 1 2 ^ 2 + A 0 1 ^ 2) * w 1 ^ 2) -
      A 0 1 * A 0 2 * A 1 2 * (w 0 * w 1) ^ 2
  let b0 : (Fin 3 → ℝ) → ℝ := fun z => r0 (fun k => z ((0 : Fin 3).succAbove k))
  let b1 : (Fin 3 → ℝ) → ℝ := fun z => r1 (fun k => z ((1 : Fin 3).succAbove k))
  let b2 : (Fin 3 → ℝ) → ℝ := fun z => r2 (fun k => z ((2 : Fin 3).succAbove k))
  have h0a : (0 : Fin 3).succAbove 0 = 1 := by decide
  have h0b : (0 : Fin 3).succAbove 1 = 2 := by decide
  have h1a : (1 : Fin 3).succAbove 0 = 0 := by decide
  have h1b : (1 : Fin 3).succAbove 1 = 2 := by decide
  have h2a : (2 : Fin 3).succAbove 0 = 0 := by decide
  have h2b : (2 : Fin 3).succAbove 1 = 1 := by decide
  have hpoly_eq : P_poly = fun z => ((mainF z + b0 z) + b1 z) + b2 z := by
    ext z
    have hq1 : z ⬝ᵥ (A *ᵥ z) =
        2 * (A 0 1 * (z 0 * z 1) + A 0 2 * (z 0 * z 2) + A 1 2 * (z 1 * z 2)) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, hd0, hd1, hd2, hs01, hs02, hs12]
      ring
    have hq2 : z ⬝ᵥ (A ^ 2 *ᵥ z) =
        (A 0 1 ^ 2 + A 0 2 ^ 2) * z 0 ^ 2 + (A 0 1 ^ 2 + A 1 2 ^ 2) * z 1 ^ 2 +
          (A 0 2 ^ 2 + A 1 2 ^ 2) * z 2 ^ 2 +
          2 * (A 0 2 * A 1 2 * (z 0 * z 1) + A 0 1 * A 1 2 * (z 0 * z 2) +
            A 0 1 * A 0 2 * (z 1 * z 2)) := by
      simp only [dotProduct, Matrix.mulVec, sq, Matrix.mul_apply, Fin.sum_univ_three,
        hd0, hd1, hd2, hs01, hs02, hs12]
      ring
    dsimp only [P_poly, fsub, f11, f12, f111, mainF, s8, s7, s6, s5, s4, s3, s2, s1, mon,
      b0, b1, b2, r0, r1, r2, c211, c121, c112, c321, c312, c231, c132, c213, c123, c222]
    rw [h0a, h0b, h1a, h1b, h2a, h2b, hq1, hq2]
    ring
  have int_mon : ∀ (c : ℝ) (e0 e1 e2 : ℕ), StdPolyInt t m (mon c e0 e1 e2) := by
    intro c e0 e1 e2
    let e : Fin 3 → ℕ := ![e0, e1, e2]
    have heq : mon c e0 e1 e2 = fun z => c * ∏ a : Fin 3, z a ^ e a := by
      ext z; simp [mon, e, Fin.prod_univ_three, mul_assoc]
    rw [heq]
    exact (stdPolyInt_monomial t m e).const_mul c
  have hs1 : StdPolyInt t m s1 := (int_mon c211 2 1 1).add (int_mon c121 1 2 1)
  have hs2 : StdPolyInt t m s2 := hs1.add (int_mon c112 1 1 2)
  have hs3 : StdPolyInt t m s3 := hs2.add (int_mon c321 3 2 1)
  have hs4 : StdPolyInt t m s4 := hs3.add (int_mon c312 3 1 2)
  have hs5 : StdPolyInt t m s5 := hs4.add (int_mon c231 2 3 1)
  have hs6 : StdPolyInt t m s6 := hs5.add (int_mon c132 1 3 2)
  have hs7 : StdPolyInt t m s7 := hs6.add (int_mon c213 2 1 3)
  have hs8 : StdPolyInt t m s8 := hs7.add (int_mon c123 1 2 3)
  have hmain_int : StdPolyInt t m mainF := hs8.add (int_mon c222 2 2 2)
  have hbucket : ∀ (a : Fin 3) (r : (Fin 2 → ℝ) → ℝ), Measurable r →
      (∀ z : Fin 3 → ℝ, |r (fun k => z (a.succAbove k))| ≤
        10 * (M ^ 3 + M ^ 2 + 1) * ∏ c : Fin 3, (1 + z c ^ 2) ^ 3) →
      StdPolyInt t m (fun z => r (fun k => z (a.succAbove k))) := fun a r hm hb =>
    stdPolyInt_of_abs_le t m (hm.comp (measurable_pi_iff.mpr fun k =>
      measurable_pi_apply (a.succAbove k))) _ hb
  have hb0_int : StdPolyInt t m b0 := hbucket 0 r0 (by dsimp [r0]; fun_prop) fun z => by
    dsimp only [r0]; rw [h0a, h0b]
    exact abs_cubic_rem3_le hM_nn z 1 2 hM.2.2 hM.1 hM.2.1
  have hb1_int : StdPolyInt t m b1 := hbucket 1 r1 (by dsimp [r1]; fun_prop) fun z => by
    dsimp only [r1]; rw [h1a, h1b]
    exact abs_cubic_rem3_le hM_nn z 0 2 hM.2.1 hM.1 hM.2.2
  have hb2_int : StdPolyInt t m b2 := hbucket 2 r2 (by dsimp [r2]; fun_prop) fun z => by
    dsimp only [r2]; rw [h2a, h2b]
    exact abs_cubic_rem3_le hM_nn z 0 1 hM.1 hM.2.1 hM.2.2
  have hb01_int : StdPolyInt t m (fun z => mainF z + b0 z) := hmain_int.add hb0_int
  have hb012_int : StdPolyInt t m (fun z => (mainF z + b0 z) + b1 z) := hb01_int.add hb1_int
  rw [hP_eval, hpoly_eq, stdPolyExpect_add hb012_int hb2_int,
    stdPolyExpect_add hb01_int hb1_int, stdPolyExpect_add hmain_int hb0_int,
    stdPolyExpect_eq_zero_of_omit 0 ht m r0, stdPolyExpect_eq_zero_of_omit 1 ht m r1,
    stdPolyExpect_eq_zero_of_omit 2 ht m r2, add_zero, add_zero, add_zero]
  have eval_mon : ∀ (c : ℝ) (e0 e1 e2 : ℕ),
      stdPolyExpect t m (mon c e0 e1 e2) =
        c * ((∫ x, centeredInd t (m 0) x * x ^ e0 ∂gaussianReal 0 1) *
          (∫ x, centeredInd t (m 1) x * x ^ e1 ∂gaussianReal 0 1) *
          (∫ x, centeredInd t (m 2) x * x ^ e2 ∂gaussianReal 0 1)) := by
    intro c e0 e1 e2
    let e : Fin 3 → ℕ := ![e0, e1, e2]
    have heq : mon c e0 e1 e2 = fun z => c * ∏ a : Fin 3, z a ^ e a := by
      ext z; simp [mon, e, Fin.prod_univ_three, mul_assoc]
    rw [heq, stdPolyExpect_const_mul, stdPolyExpect_monomial, monomialExpect_def,
      Fin.prod_univ_three]
    simp [e, mul_assoc]
  change stdPolyExpect t m (fun z => s8 z + mon c222 2 2 2 z) = _
  rw [stdPolyExpect_add hs8 (int_mon c222 2 2 2)]
  change stdPolyExpect t m (fun z => s7 z + mon c123 1 2 3 z) + _ = _
  rw [stdPolyExpect_add hs7 (int_mon c123 1 2 3)]
  change stdPolyExpect t m (fun z => s6 z + mon c213 2 1 3 z) + _ + _ = _
  rw [stdPolyExpect_add hs6 (int_mon c213 2 1 3)]
  change stdPolyExpect t m (fun z => s5 z + mon c132 1 3 2 z) + _ + _ + _ = _
  rw [stdPolyExpect_add hs5 (int_mon c132 1 3 2)]
  change stdPolyExpect t m (fun z => s4 z + mon c231 2 3 1 z) + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs4 (int_mon c231 2 3 1)]
  change stdPolyExpect t m (fun z => s3 z + mon c312 3 1 2 z) + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs3 (int_mon c312 3 1 2)]
  change stdPolyExpect t m (fun z => s2 z + mon c321 3 2 1 z) + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs2 (int_mon c321 3 2 1)]
  change stdPolyExpect t m (fun z => s1 z + mon c112 1 1 2 z) + _ + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add hs1 (int_mon c112 1 1 2)]
  change stdPolyExpect t m (fun z => mon c211 2 1 1 z + mon c121 1 2 1 z) +
    _ + _ + _ + _ + _ + _ + _ + _ = _
  rw [stdPolyExpect_add (int_mon c211 2 1 1) (int_mon c121 1 2 1)]
  simp_rw [eval_mon]
  have hm1 : ∀ a : Fin 3,
      ∫ x, centeredInd t (m a) x * x ^ 1 ∂gaussianReal 0 1 = dCoef1 t (m a) := fun a => by
    simpa [pow_one, dCoef1_def] using integral_centeredInd_mul_id ht (m a)
  have hm2 : ∀ a : Fin 3,
      ∫ x, centeredInd t (m a) x * x ^ 2 ∂gaussianReal 0 1 = dCoef2 t (m a) := fun a =>
    integral_centeredInd_mul_sq ht (m a)
  have hm3 : ∀ a : Fin 3,
      ∫ x, centeredInd t (m a) x * x ^ 3 ∂gaussianReal 0 1 =
        dCoef3 t (m a) + 3 * dCoef1 t (m a) := fun a =>
    integral_centeredInd_mul_cube ht (m a)
  simp only [hm1, hm2, hm3]
  dsimp only [c211, c121, c112, c321, c312, c231, c132, c213, c123, c222]
  ring

end CubicEvaluation3

end Papers.arxiv_2207_00926

end
