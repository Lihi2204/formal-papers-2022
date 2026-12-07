module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.DescentRecurrence
public import PaperLib.Optimization.TrustRegion.ConvergenceRate
public import Papers.arxiv_2207_05597.ConvergenceRates

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Ill-Case Sublinear Descent and Local Convergence Rates of (PG) (Lemma 2.2)

One-step sublinear objective descent of projected gradient sequences `(PG)` in the ill case and
Lemma 2.2 (lines 225–232, Jiang and Li 2022, Theorem 5.1) establishing local linear and
sublinear convergence rates of `(PG)` on `(TRS)`.

## Main declarations

- **Local convergence rate of `(PG)` (Lemma 2.2)**: `jiang_li_local_convergence_rate`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Lemma 2.2 (lines 225–232): `jiang_li_local_convergence_rate`.

## Formalization Notes

- In `TRS_Solving_0711.tex:229`, the well-case display in Lemma 2.2 prints the
  exponent `k` instead of `k - K` on `(M^2 / (M^2 + 1))`. `jiang_li_local_convergence_rate`
  states the corrected exponent `k - K` with the problem-and-stepsize constant `M > 0` quantified
  uniformly outside the sequence, limit point `xStar`, and neighborhood radius `ε`, and
  `jiang_li_local_convergence_rate_raw_exponent_false` exhibits a concrete 1D counterexample
  (`H = (1)`, `c = 0`, `L = 1`, `η = 1 / 2`, `x⁰ = 1`, for every `K > 0` at `k = K`) refuting the
  unshifted exponent `k`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

section IllCaseSublinearStep

private lemma illCase_step_large_orth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {xStar x u x' : E} (hxStar_norm1 : ‖xStar‖ = 1) (hx_norm_ge34 : 3 / 4 ≤ ‖x‖)
    {a η S sn α : ℝ} (hη0 : 0 < η) (_hS_pos : 0 < S) (hs_pos : 0 < sn) (hsn_le_S : sn ≤ S)
    (hα_def : α = sn⁻¹) (hx'_eq : x' = α • (a • x - η • u)) (hw_le16 : ‖x - xStar‖ ≤ 3 / 16)
    (hcase1 : |inner ℝ xStar u| ≤ (1 / 4) * ‖u‖) :
    ((2 * η) / (5 * S)) * ‖u‖ ≤ ‖x' - x‖ := by
  let w := x - xStar
  have hα_pos : 0 < α := by rw [hα_def]; exact inv_pos.mpr hs_pos
  have hα_ge : S⁻¹ ≤ α := by rw [hα_def]; exact inv_anti₀ hs_pos hsn_le_S
  have hdiff_eq : x' - x = (α * a - 1) • x - (α * η) • u := by
    rw [hx'_eq, smul_sub, smul_smul, smul_smul, sub_smul, one_smul]
    abel
  have hcoeff_ub : |α * a - 1| ≤ (4 / 3) * (‖x' - x‖ + (α * η) * ‖u‖) := by
    have hvec : (α * a - 1) • x = (x' - x) + (α * η) • u := by rw [hdiff_eq]; abel
    have htri : |α * a - 1| * ‖x‖ ≤ ‖x' - x‖ + (α * η) * ‖u‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, hvec]
      calc
        ‖(x' - x) + (α * η) • u‖ ≤ ‖x' - x‖ + ‖(α * η) • u‖ := norm_add_le _ _
        _ = ‖x' - x‖ + (α * η) * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos hη0)]
    nlinarith only [htri, abs_nonneg (α * a - 1), hx_norm_ge34]
  let uperp := u - (inner ℝ xStar u) • xStar
  have horth_u : inner ℝ xStar uperp = 0 := by
    dsimp [uperp]
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hxStar_norm1]
    ring
  have huperp_ge : (3 / 4) * ‖u‖ ≤ ‖uperp‖ := by
    have hpyth : ‖u‖ ^ 2 = (inner ℝ xStar u) ^ 2 + ‖uperp‖ ^ 2 := by
      have h1 : u = (inner ℝ xStar u) • xStar + uperp := by dsimp [uperp]; abel
      conv_lhs => rw [h1]
      rw [norm_add_sq_real, real_inner_smul_left, horth_u, mul_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hxStar_norm1]
      ring
    have hsq_in : (inner ℝ xStar u) ^ 2 ≤ (1 / 16) * ‖u‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hcase1 2
      rw [sq_abs] at h1
      linarith only [h1]
    nlinarith only [hpyth, hsq_in, norm_nonneg u, norm_nonneg uperp]
  let orthPart := (α * a - 1 - α * η * inner ℝ xStar u) • xStar - (α * η) • uperp
  have horthPart_ge : (3 / 4) * (α * η) * ‖u‖ ≤ ‖orthPart‖ := by
    have horth_p : inner ℝ ((α * a - 1 - α * η * inner ℝ xStar u) • xStar)
        ((α * η) • uperp) = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, horth_u]
      ring
    have hpyth : ‖orthPart‖ ^ 2 =
        (α * a - 1 - α * η * inner ℝ xStar u) ^ 2 * ‖xStar‖ ^ 2 +
          (α * η) ^ 2 * ‖uperp‖ ^ 2 := by
      dsimp [orthPart]
      rw [norm_sub_sq_real, horth_p, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos hη0), mul_pow]
      ring
    rw [hxStar_norm1] at hpyth
    have h1 : ((3 / 4) * (α * η) * ‖u‖) ^ 2 ≤ ((α * η) * ‖uperp‖) ^ 2 := by
      have hmul : (3 / 4) * (α * η) * ‖u‖ ≤ (α * η) * ‖uperp‖ := by
        calc
          (3 / 4) * (α * η) * ‖u‖ = (α * η) * ((3 / 4) * ‖u‖) := by ring
          _ ≤ (α * η) * ‖uperp‖ :=
              mul_le_mul_of_nonneg_left huperp_ge (mul_pos hα_pos hη0).le
      exact pow_le_pow_left₀
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) (mul_pos hα_pos hη0).le)
          (norm_nonneg u))
        hmul 2
    nlinarith only [hpyth, h1, norm_nonneg orthPart, mul_pos hα_pos hη0, norm_nonneg u,
      sq_nonneg (α * a - 1 - α * η * inner ℝ xStar u)]
  have hdecomp_diff : x' - x = orthPart + (α * a - 1) • w := by
    have hw_eq : x = xStar + w := by dsimp [w]; abel
    dsimp [orthPart, uperp]
    rw [hdiff_eq, hw_eq]; module
  have htri_orth : ‖orthPart‖ ≤ ‖x' - x‖ + |α * a - 1| * ‖w‖ := by
    have h1 : orthPart = (x' - x) - (α * a - 1) • w := eq_sub_of_add_eq hdecomp_diff.symm
    rw [h1]
    calc
      ‖(x' - x) - (α * a - 1) • w‖ ≤ ‖x' - x‖ + ‖(α * a - 1) • w‖ := norm_sub_le _ _
      _ = ‖x' - x‖ + |α * a - 1| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
  have hw_prod : |α * a - 1| * ‖w‖ ≤ (1 / 4) * ‖x' - x‖ + (1 / 4) * (α * η) * ‖u‖ := by
    nlinarith only [hcoeff_ub, hw_le16, abs_nonneg (α * a - 1)]
  have hαη_ge : η / S ≤ α * η := by
    have := mul_le_mul_of_nonneg_right hα_ge hη0.le
    rwa [inv_mul_eq_div] at this
  have h1 : (1 / 2) * (α * η) * ‖u‖ ≤ (5 / 4) * ‖x' - x‖ := by
    linarith only [horthPart_ge, htri_orth, hw_prod]
  have h2 : (1 / 2) * (η / S) * ‖u‖ ≤ (1 / 2) * (α * η) * ‖u‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαη_ge (by norm_num)) (norm_nonneg u)
  have h3 : (1 / 2) * (η / S) * ‖u‖ = (5 / 4) * (((2 * η) / (5 * S)) * ‖u‖) := by ring
  linarith only [h1, h2, h3]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma illCase_step_large_minEig {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {xStar x w₂ x' : EuclideanSpace ℝ ι} (hxStar_proj0 : minEigProj hH xStar = 0)
    (hx_ball_norm : ‖x‖ ≤ 1)
    {a η S sn α κ c_u2 Δ : ℝ} (hη0 : 0 < η) (hS_pos : 0 < S) (hs_pos : 0 < sn) (hsn_le_S : sn ≤ S)
    (hα_def : α = sn⁻¹) (hκ_pos : 0 < κ) (hc_u2_pos : 0 < c_u2) (hΔ_nn : 0 ≤ Δ)
    (hx'_eq : x' = α • (a • x - η • WithLp.toLp 2 ((H - minEig H • 1).mulVec w₂.ofLp)))
    (hw1_big : κ * ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec w₂.ofLp)‖ ≤
      ‖minEigProj hH (x - xStar)‖ ^ 2)
    (hu_ge_rpow : Real.sqrt c_u2 * Δ ^ ((1 : ℝ) / 2) ≤
      ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec w₂.ofLp)‖) :
    min (((2 * η) / (5 * S)) ^ 2 *
        ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec w₂.ofLp)‖ ^ 2)
      ((((η / (2 * S)) ^ 2) * (κ * Real.sqrt c_u2) * c_u2) * Δ ^ ((3 : ℝ) / 2)) ≤
      ‖x' - x‖ ^ 2 := by
  let u := WithLp.toLp 2 ((H - minEig H • 1).mulVec w₂.ofLp)
  let w := x - xStar
  let w₁ := minEigProj hH w
  have hsn_vec : sn • (x' - x) = (a - sn) • x - η • u := by
    rw [hx'_eq, hα_def, smul_sub, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; module
  by_cases hsn_close : |a - sn| ≤ (1 / 2) * η * ‖u‖
  · refine (min_le_left _ _).trans ?_
    have htri : η * ‖u‖ - |a - sn| * ‖x‖ ≤ sn * ‖x' - x‖ := by
      have h1 : ‖η • u‖ - ‖(a - sn) • x‖ ≤ ‖(a - sn) • x - η • u‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le _ _
      rw [← hsn_vec, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_pos hs_pos, abs_of_pos hη0] at h1
      exact h1
    have h1 : (1 / 2) * η * ‖u‖ ≤ S * ‖x' - x‖ := by
      nlinarith only [htri, hsn_close, hx_ball_norm, abs_nonneg (a - sn), hsn_le_S,
        norm_nonneg (x' - x)]
    have h2 : S * (((2 * η) / (5 * S)) * ‖u‖) ≤ (1 / 2) * η * ‖u‖ := by
      have hcancel : S * ((2 * η) / (5 * S)) = (2 / 5) * η := by field_simp [hS_pos.ne']
      calc
        S * (((2 * η) / (5 * S)) * ‖u‖) = (S * ((2 * η) / (5 * S))) * ‖u‖ := by ring
        _ = ((2 / 5) * η) * ‖u‖ := by rw [hcancel]
        _ ≤ (1 / 2) * η * ‖u‖ := by nlinarith only [hη0, norm_nonneg u]
    have hdiff_ge : ((2 * η) / (5 * S)) * ‖u‖ ≤ ‖x' - x‖ :=
      le_of_mul_le_mul_left (h2.trans h1) hS_pos
    have hsq := pow_le_pow_left₀ (by positivity) hdiff_ge 2
    rwa [mul_pow] at hsq
  · push Not at hsn_close
    refine (min_le_right _ _).trans ?_
    have horth_xStar_w₁ : inner ℝ xStar w₁ = 0 := by
      have h1 : orthMinEigProj hH xStar = xStar := by
        have h2 := minEigProj_add_orthMinEigProj hH xStar
        rwa [hxStar_proj0, zero_add] at h2
      rw [← h1, real_inner_comm]
      exact inner_minEigProj_orthMinEigProj hH w xStar
    have hsn_split : sn • (x' - x) =
        (a - sn) • w₁ + ((a - sn) • (xStar + orthMinEigProj hH w) - η • u) := by
      have hx_split : x = w₁ + (xStar + orthMinEigProj hH w) := by
        have hw_sum : w₁ + orthMinEigProj hH w = w := minEigProj_add_orthMinEigProj hH w
        calc x = xStar + (w₁ + orthMinEigProj hH w) := by rw [hw_sum]; dsimp [w]; abel
          _ = w₁ + (xStar + orthMinEigProj hH w) := by abel
      calc
        sn • (x' - x) = (a - sn) • x - η • u := hsn_vec
        _ = (a - sn) • (w₁ + (xStar + orthMinEigProj hH w)) - η • u := by rw [hx_split]
        _ = (a - sn) • w₁ + ((a - sn) • (xStar + orthMinEigProj hH w) - η • u) := by
            rw [smul_add]; abel
    have horth_sn :
        inner ℝ ((a - sn) • w₁) ((a - sn) • (xStar + orthMinEigProj hH w) - η • u) = 0 := by
      have hu_min0 : minEigProj hH u = 0 := minEigProj_shifted_mulVec hH w₂.ofLp
      have horth_w1_u : inner ℝ w₁ u = 0 := by
        have hu_orth : orthMinEigProj hH u = u := by
          have h2 := minEigProj_add_orthMinEigProj hH u
          rwa [hu_min0, zero_add] at h2
        rw [← hu_orth]
        exact inner_minEigProj_orthMinEigProj hH w u
      rw [real_inner_comm] at horth_xStar_w₁
      rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right, inner_add_right,
        horth_xStar_w₁, inner_minEigProj_orthMinEigProj hH w w, real_inner_smul_right, horth_w1_u]
      ring
    have hpyth_sn : sn ^ 2 * ‖x' - x‖ ^ 2 =
        (a - sn) ^ 2 * ‖w₁‖ ^ 2 +
          ‖(a - sn) • (xStar + orthMinEigProj hH w) - η • u‖ ^ 2 := by
      have h1 : ‖sn • (x' - x)‖ ^ 2 = sn ^ 2 * ‖x' - x‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, mul_pow]
      rw [← h1, hsn_split, norm_add_sq_real, horth_sn, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring
    have hsq_sn : ((1 / 2) * η * ‖u‖) ^ 2 ≤ (a - sn) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hsn_close.le 2
      rwa [sq_abs] at h1
    have hu_cube : (Real.sqrt c_u2) ^ 3 * Δ ^ ((3 : ℝ) / 2) ≤ ‖u‖ ^ 3 := by
      have h1 := pow_le_pow_left₀ (by positivity) hu_ge_rpow 3
      rw [mul_pow, ← Real.rpow_natCast (Δ ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hΔ_nn,
        show ((1 : ℝ) / 2) * (3 : ℕ) = (3 : ℝ) / 2 by norm_num] at h1
      exact h1
    have hsqrt_cube : (Real.sqrt c_u2) ^ 3 = c_u2 * Real.sqrt c_u2 := by
      rw [pow_succ, pow_two, Real.mul_self_sqrt hc_u2_pos.le]
    have hsn_sq : sn ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ hs_pos.le hsn_le_S 2
    have hprod1 : ((1 / 2) * η) ^ 2 * κ * ‖u‖ ^ 3 ≤ (a - sn) ^ 2 * ‖w₁‖ ^ 2 := by
      calc
        ((1 / 2) * η) ^ 2 * κ * ‖u‖ ^ 3
            = (((1 / 2) * η * ‖u‖) ^ 2) * (κ * ‖u‖) := by ring
        _ ≤ (a - sn) ^ 2 * ‖w₁‖ ^ 2 :=
            mul_le_mul hsq_sn hw1_big (by positivity) (sq_nonneg _)
    have hprod2 :
        S ^ 2 * ((((η / (2 * S)) ^ 2) * (κ * Real.sqrt c_u2) * c_u2) * Δ ^ ((3 : ℝ) / 2)) =
          ((1 / 2) * η) ^ 2 * κ * ((Real.sqrt c_u2) ^ 3 * Δ ^ ((3 : ℝ) / 2)) := by
      rw [hsqrt_cube]; field_simp [hS_pos.ne']
    have hbound_S :
        S ^ 2 * ((((η / (2 * S)) ^ 2) * (κ * Real.sqrt c_u2) * c_u2) * Δ ^ ((3 : ℝ) / 2)) ≤
          S ^ 2 * ‖x' - x‖ ^ 2 := by
      have hpos_coeff : 0 ≤ ((1 / 2) * η) ^ 2 * κ := by positivity
      have h3 : ((1 / 2) * η) ^ 2 * κ * ((Real.sqrt c_u2) ^ 3 * Δ ^ ((3 : ℝ) / 2)) ≤
          ((1 / 2) * η) ^ 2 * κ * ‖u‖ ^ 3 :=
        mul_le_mul_of_nonneg_left hu_cube hpos_coeff
      have h4 : sn ^ 2 * ‖x' - x‖ ^ 2 ≤ S ^ 2 * ‖x' - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hsn_sq (sq_nonneg _)
      have h5 : 0 ≤ ‖(a - sn) • (xStar + orthMinEigProj hH w) - η • u‖ ^ 2 := sq_nonneg _
      linarith only [hpyth_sn, hprod1, hprod2, h3, h4, h5]
    exact le_of_mul_le_mul_left hbound_S (sq_pos_of_pos hS_pos)

private lemma illCase_step_tangent {H : Matrix ι ι ℝ} (hH : H.IsHermitian) {c : ι → ℝ}
    {xStar x x' : EuclideanSpace ℝ ι} (hxStar_norm1 : ‖xStar‖ = 1)
    (hxStar_proj0 : minEigProj hH xStar = 0)
    (hstat_B : (H - minEig H • 1).mulVec xStar.ofLp = -c)
    (hx_ball_norm : ‖x‖ ≤ 1) (hx_norm_ge34 : 3 / 4 ≤ ‖x‖)
    {a η S sn α κ : ℝ} (hη0 : 0 < η) (hS_pos : 0 < S) (hs_pos : 0 < sn) (hsn_le_S : sn ≤ S)
    (hα_def : α = sn⁻¹) (hκ_pos : 0 < κ)
    (hx'_eq : x' = α • (a • x - η •
      WithLp.toLp 2 ((H - minEig H • 1).mulVec (orthMinEigProj hH (x - xStar)).ofLp)))
    (hw_le16 : ‖x - xStar‖ ≤ 3 / 16)
    (hw_le_δκ : ‖x - xStar‖ ≤ spectralGap hH * κ)
    (hw_le_δLB : ‖x - xStar‖ ≤ spectralGap hH / (16 * (opNormMat (H - minEig H • 1) + 1)))
    (hκ_C : κ * (‖WithLp.toLp 2 c‖ + 1) ≤ 1 / 8)
    (hκ_CLB : κ * ((‖WithLp.toLp 2 c‖ + 1) * (opNormMat (H - minEig H • 1) + 1)) ≤
      spectralGap hH / 8)
    (hball_small : 1 - ‖x‖ ^ 2 <
      κ * ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec (orthMinEigProj hH (x - xStar)).ofLp)‖)
    (hw1_small : ‖minEigProj hH (x - xStar)‖ ^ 2 <
      κ * ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec (orthMinEigProj hH (x - xStar)).ofLp)‖)
    (hu_pos : 0 <
      ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec (orthMinEigProj hH (x - xStar)).ofLp)‖) :
    ((spectralGap hH * η) / (14 * S * (opNormMat (H - minEig H • 1) + 1))) *
      ‖WithLp.toLp 2 ((H - minEig H • 1).mulVec (orthMinEigProj hH (x - xStar)).ofLp)‖ ≤
      ‖x' - x‖ := by
  let B := H - minEig H • 1
  let δ := spectralGap hH
  let LB := opNormMat B
  let C := ‖WithLp.toLp 2 c‖ + 1
  let w := x - xStar
  let w₁ := minEigProj hH w
  let w₂ := orthMinEigProj hH w
  let u := WithLp.toLp 2 (B.mulVec w₂.ofLp)
  have hδ_pos : 0 < δ := spectralGap_pos hH
  have hLB_nn : 0 ≤ LB := opNormMat_nonneg B
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hα_pos : 0 < α := by rw [hα_def]; exact inv_pos.mpr hs_pos
  have hα_ge : S⁻¹ ≤ α := by rw [hα_def]; exact inv_anti₀ hs_pos hsn_le_S
  have hdiff_eq : x' - x = (α * a - 1) • x - (α * η) • u := by
    rw [hx'_eq, smul_sub, smul_smul, smul_smul, sub_smul, one_smul]
    abel
  have hcoeff_ub : |α * a - 1| ≤ (4 / 3) * (‖x' - x‖ + (α * η) * ‖u‖) := by
    have hvec : (α * a - 1) • x = (x' - x) + (α * η) • u := by rw [hdiff_eq]; abel
    have htri : |α * a - 1| * ‖x‖ ≤ ‖x' - x‖ + (α * η) * ‖u‖ := by
      rw [← Real.norm_eq_abs, ← norm_smul, hvec]
      calc
        ‖(x' - x) + (α * η) • u‖ ≤ ‖x' - x‖ + ‖(α * η) • u‖ := norm_add_le _ _
        _ = ‖x' - x‖ + (α * η) * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos hη0)]
    nlinarith only [htri, abs_nonneg (α * a - 1), hx_norm_ge34]
  have hw_pyth : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := norm_sq_eq_minEigProj_add_orthMinEigProj hH w
  have hw₂_le : ‖w₂‖ ≤ ‖w‖ := by
    nlinarith only [hw_pyth, norm_nonneg w₂, norm_nonneg w, sq_nonneg ‖w₁‖]
  have horth_xStar_w₁ : inner ℝ xStar w₁ = 0 := by
    have h1 : orthMinEigProj hH xStar = xStar := by
      have h2 := minEigProj_add_orthMinEigProj hH xStar
      rwa [hxStar_proj0, zero_add] at h2
    rw [← h1, real_inner_comm]
    exact inner_minEigProj_orthMinEigProj hH w xStar
  have horth_w₁_w₂ : inner ℝ w₁ w₂ = 0 := inner_minEigProj_orthMinEigProj hH w w
  let t := -inner ℝ xStar w₂
  have hx_norm_id : ‖x‖ ^ 2 = ‖w₁‖ ^ 2 + 1 - 2 * t + ‖w₂‖ ^ 2 := by
    have hx_split : x = w₁ + (xStar + w₂) := by
      have hw_sum : w₁ + w₂ = w := minEigProj_add_orthMinEigProj hH w
      calc x = xStar + (w₁ + w₂) := by rw [hw_sum]; dsimp [w]; abel
        _ = w₁ + (xStar + w₂) := by abel
    have horth1 : inner ℝ w₁ (xStar + w₂) = 0 := by
      rw [inner_add_right, real_inner_comm, horth_xStar_w₁, horth_w₁_w₂, add_zero]
    conv_lhs => rw [hx_split]
    rw [norm_add_sq_real, horth1, norm_add_sq_real, hxStar_norm1]
    dsimp [t]; ring
  have h1_sub_x : 1 - ‖x‖ ^ 2 = 2 * t - ‖w₁‖ ^ 2 - ‖w₂‖ ^ 2 := by linarith only [hx_norm_id]
  have hgap : δ * ‖w₂‖ ≤ ‖u‖ := by
    have h1 := spectralGap_mul_norm_orth_le hH w
    rwa [← shifted_mulVec_orthMinEigProj] at h1
  let w₂p := w₂ + t • xStar
  have horth_xStar_w2p : inner ℝ xStar w₂p = 0 := by
    dsimp [w₂p, t]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hxStar_norm1]
    ring
  have hw2_decomp : w₂ = (-t) • xStar + w₂p := by dsimp [w₂p]; module
  have hw2p_le : ‖w₂p‖ ≤ ‖w₂‖ := by
    have hpyth : ‖w₂‖ ^ 2 = t ^ 2 + ‖w₂p‖ ^ 2 := by
      conv_lhs => rw [hw2_decomp]
      rw [norm_add_sq_real, real_inner_smul_left, horth_xStar_w2p, mul_zero, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs, hxStar_norm1]
      ring
    nlinarith only [hpyth, norm_nonneg w₂, norm_nonneg w₂p, sq_nonneg t]
  have horth_w1_w2p : inner ℝ w₁ w₂p = 0 := by
    dsimp [w₂p]
    rw [real_inner_comm] at horth_xStar_w₁
    rw [inner_add_right, horth_w₁_w₂, real_inner_smul_right, horth_xStar_w₁, mul_zero, add_zero]
  have hw2p_x : inner ℝ w₂p x = ‖w₂p‖ ^ 2 := by
    have hx_split : x = xStar + w₁ + (-t) • xStar + w₂p := by
      have hw_sum : w₁ + w₂ = w := minEigProj_add_orthMinEigProj hH w
      calc x = xStar + (w₁ + w₂) := by rw [hw_sum]; dsimp [w]; rw [add_sub_cancel]
        _ = xStar + w₁ + (-t) • xStar + w₂p := by
            rw [hw2_decomp, neg_smul, ← add_assoc, ← add_assoc]
    rw [real_inner_comm] at horth_xStar_w2p horth_w1_w2p
    rw [hx_split, inner_add_right, inner_add_right, inner_add_right,
      horth_xStar_w2p, horth_w1_w2p, real_inner_smul_right, horth_xStar_w2p,
      real_inner_self_eq_norm_sq]
    ring
  have hq_le_u : ‖w₂‖ ^ 2 ≤ κ * ‖u‖ := by
    have hw₂_ε : ‖w₂‖ ≤ δ * κ := hw₂_le.trans hw_le_δκ
    calc
      ‖w₂‖ ^ 2 = ‖w₂‖ * ‖w₂‖ := sq ‖w₂‖
      _ ≤ (δ * κ) * ‖w₂‖ := mul_le_mul_of_nonneg_right hw₂_ε (norm_nonneg w₂)
      _ = κ * (δ * ‖w₂‖) := by ring
      _ ≤ κ * ‖u‖ := mul_le_mul_of_nonneg_left hgap hκ_pos.le
  have ht_ub : t ≤ (3 / 2) * κ * ‖u‖ := by
    linarith only [h1_sub_x, hball_small, hw1_small, hq_le_u]
  have ht_nn : 0 ≤ t := by
    have hball_nn : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith only [hx_ball_norm, norm_nonneg x]
    linarith only [h1_sub_x, hball_nn, sq_nonneg ‖w₁‖, sq_nonneg ‖w₂‖]
  have hu_decomp : u = t • WithLp.toLp 2 c + WithLp.toLp 2 (B.mulVec w₂p.ofLp) := by
    ext i
    have hof : w₂.ofLp = (-t) • xStar.ofLp + w₂p.ofLp := by
      simpa using congrArg WithLp.ofLp hw2_decomp
    dsimp [u]
    rw [hof, mulVec_add, mulVec_smul, hstat_B]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
    ring
  have hBw2p_norm : ‖WithLp.toLp 2 (B.mulVec w₂p.ofLp)‖ ≤ (LB + 1) * ‖w₂p‖ := by
    have h1 : ‖WithLp.toLp 2 (B.mulVec w₂p.ofLp)‖ ≤ LB * ‖w₂p‖ := opNormMat_mulVec_le B w₂p
    linarith only [h1, norm_nonneg w₂p]
  have htC_le : t * C ≤ (3 / 16) * ‖u‖ := by
    have h1 := mul_le_mul_of_nonneg_right ht_ub hC_pos.le
    have h2 : (3 / 2) * κ * ‖u‖ * C = ((3 / 2) * (κ * C)) * ‖u‖ := by ring
    have h3 : ((3 / 2) * (κ * C)) * ‖u‖ ≤ ((3 / 2) * (1 / 8)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_C (by norm_num)) (norm_nonneg u)
    linarith only [h1, h2, h3]
  have hw2p_lb : ‖u‖ ≤ 2 * (LB + 1) * ‖w₂p‖ := by
    have htri : ‖u‖ ≤ t * C + (LB + 1) * ‖w₂p‖ := by
      calc
        ‖u‖ ≤ ‖t • WithLp.toLp 2 c‖ + ‖WithLp.toLp 2 (B.mulVec w₂p.ofLp)‖ := by
              rw [hu_decomp]; exact norm_add_le _ _
        _ = t * ‖WithLp.toLp 2 c‖ + ‖WithLp.toLp 2 (B.mulVec w₂p.ofLp)‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht_nn]
        _ ≤ t * C + (LB + 1) * ‖w₂p‖ := by
              dsimp [C]; nlinarith only [hBw2p_norm, ht_nn]
    have hpos : 0 ≤ (LB + 1) * ‖w₂p‖ :=
      mul_nonneg (by linarith only [hLB_nn]) (norm_nonneg w₂p)
    linarith only [htri, htC_le, hpos]
  have hw2p_pos : 0 < ‖w₂p‖ := by
    nlinarith only [hu_pos, hw2p_lb, hLB_nn]
  have hquad_w2p : δ * ‖w₂p‖ ^ 2 ≤ dotProduct w₂p.ofLp (B.mulVec w₂p.ofLp) := by
    have horth_idem : orthMinEigProj hH w₂p = w₂p := by
      have hmin_w2p : minEigProj hH w₂p = 0 := by
        have hmin_w2 : minEigProj hH w₂ = 0 := by
          have h2 := minEigProj_add_orthMinEigProj hH w₂
          have hidem : orthMinEigProj hH w₂ = w₂ := by
            ext k
            rw [orthMinEigProj_def]
            dsimp only [w₂]
            rw [orthMinEigProj_def]
            obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
            have hinner : (fun i ↦ if hH.eigenvalues i = minEig H then 0 else
                (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
                  ((hH.eigenvectorUnitary : Matrix ι ι ℝ).mulVec
                    (fun m ↦ if hH.eigenvalues m = minEig H then 0 else
                      (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec w.ofLp m)) i) =
                (fun i ↦ if hH.eigenvalues i = minEig H then 0 else
                  (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec w.ofLp i) := by
              ext i; rw [mulVec_mulVec, hUtU, one_mulVec]
              by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
            rw [hinner]
          have h3 : minEigProj hH w₂ + w₂ = 0 + w₂ := by simpa [hidem] using h2
          exact add_right_cancel h3
        ext k
        rw [minEigProj_def]
        dsimp only [w₂p]
        have h1 := congrFun (congrArg WithLp.ofLp hmin_w2) k
        have h2 := congrFun (congrArg WithLp.ofLp hxStar_proj0) k
        rw [minEigProj_def] at h1 h2
        simp only [WithLp.ofLp_zero, Pi.zero_apply] at h1 h2
        have hvec : (fun i ↦ if hH.eigenvalues i = minEig H then
              ((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec (w₂ + t • xStar).ofLp) i else 0) =
            (fun i ↦ if hH.eigenvalues i = minEig H then
              ((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec w₂.ofLp) i else 0) +
            t • (fun i ↦ if hH.eigenvalues i = minEig H then
              ((hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec xStar.ofLp) i else 0) := by
          ext i
          rw [WithLp.ofLp_add, WithLp.ofLp_smul, mulVec_add, mulVec_smul]
          by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
        change ((hH.eigenvectorUnitary : Matrix ι ι ℝ).mulVec _) k = 0
        rw [hvec, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          h1, h2, mul_zero, add_zero]
      have h2 := minEigProj_add_orthMinEigProj hH w₂p
      rwa [hmin_w2p, zero_add] at h2
    have h1 := spectralGap_mul_norm_orth_sq_le hH w₂p
    rwa [horth_idem] at h1
  have hw2p_u : (5 * δ / 8) * ‖w₂p‖ ^ 2 ≤ inner ℝ w₂p u := by
    have hid : inner ℝ w₂p u =
        t * inner ℝ w₂p (WithLp.toLp 2 c) + dotProduct w₂p.ofLp (B.mulVec w₂p.ofLp) := by
      conv_lhs => rw [hu_decomp]
      rw [inner_add_right, real_inner_smul_right, inner_euclidean_eq_dotProduct,
        inner_euclidean_eq_dotProduct]
    have hcs : -‖w₂p‖ * C ≤ inner ℝ w₂p (WithLp.toLp 2 c) := by
      have h1 := (abs_le.mp (abs_real_inner_le_norm w₂p (WithLp.toLp 2 c))).1
      dsimp [C]; nlinarith only [h1, norm_nonneg w₂p]
    have htC_w2p : t * C ≤ (3 * δ / 8) * ‖w₂p‖ := by
      have h1 : t * C ≤ ((3 / 2) * κ * ‖u‖) * C := mul_le_mul_of_nonneg_right ht_ub hC_pos.le
      have h2 : ((3 / 2) * κ * ‖u‖) * C ≤ ((3 / 2) * κ * (2 * (LB + 1) * ‖w₂p‖)) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw2p_lb (by positivity)) hC_pos.le
      have h3 : ((3 / 2) * κ * (2 * (LB + 1) * ‖w₂p‖)) * C =
          (3 * (κ * (C * (LB + 1)))) * ‖w₂p‖ := by ring
      have h4 : (3 * (κ * (C * (LB + 1)))) * ‖w₂p‖ ≤ (3 * (δ / 8)) * ‖w₂p‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hκ_CLB (by norm_num))
          (norm_nonneg w₂p)
      linarith only [h1, h2, h3, h4]
    have h5 : t * (-‖w₂p‖ * C) ≤ t * inner ℝ w₂p (WithLp.toLp 2 c) :=
      mul_le_mul_of_nonneg_left hcs ht_nn
    have h6 : t * (-‖w₂p‖ * C) = -(t * C) * ‖w₂p‖ := by ring
    have h7 : -((3 * δ / 8) * ‖w₂p‖) * ‖w₂p‖ ≤ -(t * C) * ‖w₂p‖ :=
      mul_le_mul_of_nonneg_right (neg_le_neg htC_w2p) (norm_nonneg w₂p)
    linarith only [hid, hquad_w2p, h5, h6, h7]
  have hw2p_le_δ : ‖w₂p‖ ≤ δ / (16 * (LB + 1)) :=
    hw2p_le.trans (hw₂_le.trans hw_le_δLB)
  have hproj_w2p : inner ℝ w₂p (x' - x) =
      (α * a - 1) * ‖w₂p‖ ^ 2 - (α * η) * inner ℝ w₂p u := by
    rw [hdiff_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hw2p_x]
  have hcs_diff : -‖w₂p‖ * ‖x' - x‖ ≤ inner ℝ w₂p (x' - x) := by
    have h1 := (abs_le.mp (abs_real_inner_le_norm w₂p (x' - x))).1
    linarith only [h1]
  have hcoeff_w2p : |α * a - 1| ≤
      (4 / 3) * (‖x' - x‖ + (α * η) * (2 * (LB + 1) * ‖w₂p‖)) := by
    have h1 := mul_le_mul_of_nonneg_left hw2p_lb (mul_pos hα_pos hη0).le
    linarith only [hcoeff_ub, h1]
  have hw2p_le1 : ‖w₂p‖ ≤ 1 := by linarith only [hw2p_le, hw₂_le, hw_le16]
  have hsmall_term : (4 / 3) * (α * η) * (2 * (LB + 1) * ‖w₂p‖) ≤ (δ / 6) * (α * η) := by
    have h0 : ‖w₂p‖ * (16 * (LB + 1)) ≤ δ := (le_div_iff₀ (by positivity)).mp hw2p_le_δ
    have h1 : (LB + 1) * ‖w₂p‖ ≤ δ / 16 := by linarith only [h0]
    have h2 : (4 / 3) * (α * η) * (2 * (LB + 1) * ‖w₂p‖) =
        ((8 / 3) * (α * η)) * ((LB + 1) * ‖w₂p‖) := by ring
    have h3 : ((8 / 3) * (α * η)) * ((LB + 1) * ‖w₂p‖) ≤ ((8 / 3) * (α * η)) * (δ / 16) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith only [h2, h3]
  have hcomb : (11 / 24) * δ * (α * η) * ‖w₂p‖ ^ 2 ≤ (7 / 3) * ‖w₂p‖ * ‖x' - x‖ := by
    have h1 : (α * a - 1) * ‖w₂p‖ ^ 2 ≤ |α * a - 1| * ‖w₂p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h2 : |α * a - 1| * ‖w₂p‖ ^ 2 ≤
        ((4 / 3) * ‖x' - x‖ + (δ / 6) * (α * η)) * ‖w₂p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hcoeff_w2p, hsmall_term]) (sq_nonneg _)
    have h3 : ((4 / 3) * ‖x' - x‖) * ‖w₂p‖ ^ 2 ≤ ((4 / 3) * ‖x' - x‖) * ‖w₂p‖ := by
      have hsq1 : ‖w₂p‖ ^ 2 ≤ ‖w₂p‖ := by nlinarith only [hw2p_le1, norm_nonneg w₂p]
      exact mul_le_mul_of_nonneg_left hsq1 (by positivity)
    have h4 : (α * η) * ((5 * δ / 8) * ‖w₂p‖ ^ 2) ≤ (α * η) * inner ℝ w₂p u :=
      mul_le_mul_of_nonneg_left hw2p_u (mul_pos hα_pos hη0).le
    linarith only [hproj_w2p, hcs_diff, h1, h2, h3, h4]
  have h1 : (11 / 24) * δ * (α * η) * ‖w₂p‖ ≤ (7 / 3) * ‖x' - x‖ := by
    have hmul : ‖w₂p‖ * ((11 / 24) * δ * (α * η) * ‖w₂p‖) ≤ ‖w₂p‖ * ((7 / 3) * ‖x' - x‖) := by
      linarith only [hcomb]
    exact le_of_mul_le_mul_left hmul hw2p_pos
  have hαη_ge : η / S ≤ α * η := by
    have := mul_le_mul_of_nonneg_right hα_ge hη0.le; rwa [inv_mul_eq_div] at this
  have h2 : ((δ * η) / (7 * S)) * ‖w₂p‖ ≤ ‖x' - x‖ := by
    have h3 : (7 / 3) * (((δ * η) / (7 * S)) * ‖w₂p‖) = (1 / 3) * δ * (η / S) * ‖w₂p‖ := by ring
    have h4 : (1 / 3) * δ * (η / S) * ‖w₂p‖ ≤ (11 / 24) * δ * (α * η) * ‖w₂p‖ := by
      have h4a : (1 / 3) * δ * (η / S) ≤ (1 / 3) * δ * (α * η) :=
        mul_le_mul_of_nonneg_left hαη_ge (by positivity)
      have h4b : (1 / 3) * δ * (α * η) ≤ (11 / 24) * δ * (α * η) := by
        nlinarith only [hδ_pos, mul_pos hα_pos hη0]
      exact mul_le_mul_of_nonneg_right (h4a.trans h4b) (norm_nonneg w₂p)
    linarith only [h1, h3, h4]
  have h3 : ((δ * η) / (14 * S * (LB + 1))) * ‖u‖ ≤ ((δ * η) / (7 * S)) * ‖w₂p‖ := by
    have h4 : ((δ * η) / (14 * S * (LB + 1))) * (2 * (LB + 1) * ‖w₂p‖) =
        ((δ * η) / (7 * S)) * ‖w₂p‖ := by
      field_simp [hS_pos.ne', (show LB + 1 ≠ 0 by positivity)]; ring
    calc
      ((δ * η) / (14 * S * (LB + 1))) * ‖u‖
          ≤ ((δ * η) / (14 * S * (LB + 1))) * (2 * (LB + 1) * ‖w₂p‖) :=
            mul_le_mul_of_nonneg_left hw2p_lb (by positivity)
      _ = ((δ * η) / (7 * S)) * ‖w₂p‖ := h4
  exact h3.trans h2

private lemma sublinear_step_of_isIllCase [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    {c : ι → ℝ} {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L)
    (hill : IsIllCase H c) :
    ∃ γ ε₀ : ℝ, 0 < γ ∧ 0 < ε₀ ∧
      ∀ {xStar : EuclideanSpace ℝ ι}, IsTrsGlobalMin H c xStar →
        ∀ x ∈ unitBall ι, ‖x - xStar‖ ≤ ε₀ →
          γ * (trsObj H c x - trsObj H c xStar) ^ ((3 : ℝ) / 2) ≤
            (trsObj H c x - trsObj H c xStar) -
              (trsObj H c (pgStep H c η x) - trsObj H c xStar) := by
  have hc₀ : 0 < 1 / η - opNormMat H / 2 := by
    have h1 : η * L < 2 := (lt_div_iff₀ hL).mp hηL
    have h2 : η * opNormMat H ≤ η * L := mul_le_mul_of_nonneg_left hHL hη0.le
    have h3 : opNormMat H / 2 < 1 / η := by rw [div_lt_div_iff₀ two_pos hη0]; linarith
    linarith
  set c₀ := 1 / η - opNormMat H / 2
  rcases hill with ⟨hhard, ⟨x₀, lam₀, hgmin₀, hKKT₀, hlam₀⟩, hpinv_eq1⟩
  let lamStar : ℝ := -minEig H
  have hB_eq : H + lamStar • 1 = H - minEig H • 1 := shifted_eq_sub_minEig rfl
  set B := H - minEig H • 1
  have hlam_nn : 0 ≤ lamStar := by dsimp [lamStar]; rw [← hlam₀]; exact hKKT₀.lam_nonneg
  set δ := spectralGap hH
  have hδ_pos : 0 < δ := spectralGap_pos hH
  set LB := opNormMat B
  have hLB_nn : 0 ≤ LB := opNormMat_nonneg B
  let xmin : EuclideanSpace ℝ ι := -WithLp.toLp 2 (B.pinv.mulVec c)
  have hxmin_norm1 : ‖xmin‖ = 1 := by simpa [xmin, B] using hpinv_eq1
  have hxmin_proj0 : minEigProj hH xmin = 0 := by
    dsimp [xmin, B]
    rw [minEigProj_neg, minEigProj_pinv_mulVec, neg_zero]
  have hxmin_stat : B.mulVec xmin.ofLp = -c := by
    rcases hhard with ⟨u, hu⟩
    have h1 : B.mulVec (B.pinv.mulVec c) = c := by
      calc
        B.mulVec (B.pinv.mulVec c) = B.mulVec (B.pinv.mulVec (B.mulVec u)) := by rw [hu]
        _ = (B * B.pinv * B).mulVec u := by simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = c := by rw [B.mul_pinv_mul_self, hu]
    have hof : xmin.ofLp = -(B.pinv.mulVec c) := rfl
    rw [hof, mulVec_neg, h1]
  let C := ‖WithLp.toLp 2 c‖ + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  let S := 2 + 2 * η * (lamStar + LB)
  have hS_pos : 0 < S := by positivity
  let κ := min (1 / (8 * C)) (δ / (8 * C * (LB + 1)))
  have hκ_pos : 0 < κ := lt_min (by positivity) (by positivity)
  let δ_lam := if lamStar = 0 then 1 else (η * lamStar) / (4 * (1 + η * lamStar) * (1 + η * LB))
  have hδ_lam_pos : 0 < δ_lam := by
    dsimp [δ_lam]; split_ifs with h0
    · exact zero_lt_one
    · have hpos : 0 < lamStar := lt_of_le_of_ne hlam_nn (Ne.symm h0)
      positivity
  let ε₀ := min (3 / 16) (min (1 / (LB + lamStar + 1))
    (min (δ * κ) (min (δ / (16 * (LB + 1))) δ_lam)))
  have hε₀_pos : 0 < ε₀ :=
    lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) hδ_lam_pos)))
  let C_jump := max (2 * (LB + 1)) (LB * (3 * (1 + η * lamStar) + 2 * η * LB) ^ 2 + 1)
  have hC_jump_ge : 2 * (LB + 1) ≤ C_jump := le_max_left _ _
  have hC_jump_pos : 0 < C_jump := lt_of_lt_of_le (by positivity) hC_jump_ge
  let c_u2 := δ ^ 2 / C_jump
  have hc_u2_pos : 0 < c_u2 := by dsimp [c_u2]; positivity
  let c_orth := ((2 * η) / (5 * S)) ^ 2
  let c_tan := ((δ * η) / (14 * S * (LB + 1))) ^ 2
  let c_1 := (κ / 2) ^ 2
  let c_w1 := ((η / (2 * S)) ^ 2) * (κ * Real.sqrt c_u2)
  let c_B := min (η ^ 2) (min c_orth (min c_tan c_1))
  have hc_B_pos : 0 < c_B := by dsimp [c_B, c_orth, c_tan, c_1]; positivity
  let c_low := min (1 / (4 * (lamStar + 1) ^ 2)) (min (c_B * c_u2) (c_w1 * c_u2))
  have hc_low_pos : 0 < c_low := by dsimp [c_low, c_w1]; positivity
  refine ⟨min (1 / 2) (c₀ * c_low), ε₀, lt_min (by norm_num) (mul_pos hc₀ hc_low_pos),
    hε₀_pos, fun {xStar} hxStar x hx hx_close ↦ ?_⟩
  obtain ⟨lam', ⟨hKKT', _⟩, _⟩ := (isTrsGlobalMin_iff_existsUnique_kkt hH c xStar).mp hxStar
  have hlam' : lam' = lamStar :=
    (isTrsGlobalMin_unique_lam hH hxStar hKKT' hgmin₀ hKKT₀).trans hlam₀
  have hKKT : IsTrsKKT H c xStar lamStar := hlam' ▸ hKKT'
  have hKKT_c := hKKT
  rw [isTrsKKT_iff] at hKKT_c
  have hstat_B : B.mulVec xStar.ofLp = -c := by
    rw [← hB_eq]
    exact hKKT_c.2.1
  have hxStar_eq_xmin : xStar = xmin := by
    have hdiff_B : B.mulVec (orthMinEigProj hH xStar - xmin).ofLp = 0 := by
      rw [WithLp.ofLp_sub, mulVec_sub, shifted_mulVec_orthMinEigProj, hstat_B, hxmin_stat, sub_self]
    have hgap_le := spectralGap_mul_norm_orth_le hH (orthMinEigProj hH xStar - xmin)
    rw [hdiff_B, WithLp.toLp_zero, norm_zero] at hgap_le
    have hmin0 : minEigProj hH (orthMinEigProj hH xStar - xmin) = 0 := by
      have h1 : orthMinEigProj hH xStar = xStar - minEigProj hH xStar :=
        eq_sub_of_add_eq' (minEigProj_add_orthMinEigProj hH xStar)
      rw [h1, minEigProj_sub, minEigProj_sub, hxmin_proj0]
      have hv_idem : minEigProj hH (minEigProj hH xStar) = minEigProj hH xStar := by
        have h2 := minEigProj_add_orthMinEigProj hH (minEigProj hH xStar)
        have horth0 : orthMinEigProj hH (minEigProj hH xStar) = 0 := by
          ext k
          rw [orthMinEigProj_def, minEigProj_def]
          dsimp only
          obtain ⟨hUtU, _, _⟩ := isHermitian_spectral_real hH
          have hinner : (fun i ↦ if hH.eigenvalues i = minEig H then 0 else
              (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec
                ((hH.eigenvectorUnitary : Matrix ι ι ℝ).mulVec
                  (fun m ↦ if hH.eigenvalues m = minEig H then
                    (hH.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ.mulVec xStar.ofLp m
                  else 0)) i) = 0 := by
            ext i
            rw [mulVec_mulVec, hUtU, one_mulVec]
            by_cases hi : hH.eigenvalues i = minEig H <;> simp [hi]
          rw [hinner, mulVec_zero]; rfl
        rwa [horth0, add_zero] at h2
      rw [hv_idem, sub_self, sub_zero]
    have horth_idem : orthMinEigProj hH (orthMinEigProj hH xStar - xmin) =
        orthMinEigProj hH xStar - xmin := by
      have h2 := minEigProj_add_orthMinEigProj hH (orthMinEigProj hH xStar - xmin)
      rwa [hmin0, zero_add] at h2
    rw [horth_idem] at hgap_le
    have horth_eq : orthMinEigProj hH xStar = xmin := by
      have hle0 : ‖orthMinEigProj hH xStar - xmin‖ ≤ 0 := nonpos_of_mul_nonpos_right hgap_le hδ_pos
      exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _)))
    have hpyth := norm_sq_eq_minEigProj_add_orthMinEigProj hH xStar
    rw [horth_eq, hxmin_norm1] at hpyth
    have hmin_zero : minEigProj hH xStar = 0 := by
      have hle0 : ‖minEigProj hH xStar‖ ^ 2 ≤ 0 := by nlinarith [hKKT_c.2.2.1, norm_nonneg xStar]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
    calc
      xStar = minEigProj hH xStar + orthMinEigProj hH xStar :=
        (minEigProj_add_orthMinEigProj hH xStar).symm
      _ = xmin := by rw [hmin_zero, horth_eq, zero_add]
  have hxStar_norm1 : ‖xStar‖ = 1 := hxStar_eq_xmin ▸ hxmin_norm1
  have hxStar_proj0 : minEigProj hH xStar = 0 := hxStar_eq_xmin ▸ hxmin_proj0
  have hx_ball_norm : ‖x‖ ≤ 1 := (mem_unitBall_iff ι x).mp hx
  set w := x - xStar
  set w₁ := minEigProj hH w
  set w₂ := orthMinEigProj hH w
  have hw_le16 : ‖w‖ ≤ 3 / 16 := hx_close.trans (min_le_left _ _)
  have hw_pyth : ‖w‖ ^ 2 = ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := norm_sq_eq_minEigProj_add_orthMinEigProj hH w
  have hw₁_le : ‖w₁‖ ≤ ‖w‖ := by
    nlinarith only [hw_pyth, norm_nonneg w₁, norm_nonneg w, sq_nonneg ‖w₂‖]
  have hw₂_le : ‖w₂‖ ≤ ‖w‖ := by
    nlinarith only [hw_pyth, norm_nonneg w₂, norm_nonneg w, sq_nonneg ‖w₁‖]
  have hx_norm_ge34 : 3 / 4 ≤ ‖x‖ := by
    have htri := norm_sub_norm_le xStar x
    rw [norm_sub_rev, hxStar_norm1] at htri
    linarith only [htri, hw_le16]
  have horth_xStar_w₁ : inner ℝ xStar w₁ = 0 := by
    have h2 := minEigProj_add_orthMinEigProj hH xStar
    rw [hxStar_proj0, zero_add] at h2
    rw [← h2, real_inner_comm]
    exact inner_minEigProj_orthMinEigProj hH w xStar
  have horth_w₁_w₂ : inner ℝ w₁ w₂ = 0 := inner_minEigProj_orthMinEigProj hH w w
  set t := -inner ℝ xStar w₂
  set q := ‖w₂‖ ^ 2
  have hx_norm_id : ‖x‖ ^ 2 = ‖w₁‖ ^ 2 + 1 - 2 * t + q := by
    have hx_split : x = w₁ + (xStar + w₂) := by
      have hw_sum : w₁ + w₂ = w := minEigProj_add_orthMinEigProj hH w
      calc x = xStar + (w₁ + w₂) := by rw [hw_sum]; dsimp [w]; abel
        _ = w₁ + (xStar + w₂) := by abel
    have horth1 : inner ℝ w₁ (xStar + w₂) = 0 := by
      rw [inner_add_right, real_inner_comm, horth_xStar_w₁, horth_w₁_w₂, add_zero]
    conv_lhs => rw [hx_split]
    rw [norm_add_sq_real, horth1, norm_add_sq_real, hxStar_norm1]
    dsimp [t, q]; ring
  have h1_sub_x : 1 - ‖x‖ ^ 2 = 2 * t - ‖w₁‖ ^ 2 - q := by linarith only [hx_norm_id]
  have hball_nonneg : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith only [hx_ball_norm, norm_nonneg x]
  have ht_nn : 0 ≤ t := by nlinarith only [h1_sub_x, hball_nonneg, sq_nonneg ‖w₁‖, sq_nonneg ‖w₂‖]
  let u := WithLp.toLp 2 (B.mulVec w₂.ofLp)
  have hu_le : ‖u‖ ≤ LB * ‖w₂‖ := opNormMat_mulVec_le B w₂
  have hgap : δ * ‖w₂‖ ≤ ‖u‖ := by
    have h1 := spectralGap_mul_norm_orth_le hH w
    rwa [← shifted_mulVec_orthMinEigProj] at h1
  have hgap_sq : δ ^ 2 * q ≤ ‖u‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hgap 2
    dsimp [q]; rwa [mul_pow] at h1
  have hx_sub := trsObj_sub_eq_of_kkt hH hKKT x
  rw [hB_eq] at hx_sub
  have hquad_w₂ : dotProduct w.ofLp (B.mulVec w.ofLp) = dotProduct w₂.ofLp u.ofLp := by
    have hw_split : w.ofLp = w₁.ofLp + w₂.ofLp := by
      rw [← WithLp.ofLp_add, minEigProj_add_orthMinEigProj]
    have hsym_B : B.IsHermitian := by
      simpa [B, sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-minEig H)
    rw [hw_split, mulVec_add, shifted_mulVec_minEigProj, zero_add, add_dotProduct,
      dotProduct_mulVec_comm hsym_B, shifted_mulVec_minEigProj, dotProduct_zero, zero_add]
  have hw_ofLp : w.ofLp = x.ofLp - xStar.ofLp := rfl
  rw [← hw_ofLp, hquad_w₂] at hx_sub
  have hquad_nn : 0 ≤ dotProduct w₂.ofLp u.ofLp := by
    have hpsd : (H + (-minEig H) • 1).PosSemidef :=
      (shifted_posSemidef_iff_ge_neg_minEig hH (-minEig H)).mpr (le_refl _)
    simpa [u, B, sub_eq_add_neg, neg_smul] using hpsd.dotProduct_mulVec_nonneg w₂.ofLp
  have hquad_ub : dotProduct w₂.ofLp u.ofLp ≤ LB * q := by
    calc
      dotProduct w₂.ofLp u.ofLp ≤ ‖w₂‖ * ‖u‖ := by
          rw [← inner_euclidean_eq_dotProduct]; exact real_inner_le_norm _ _
      _ ≤ ‖w₂‖ * (LB * ‖w₂‖) := mul_le_mul_of_nonneg_left hu_le (norm_nonneg w₂)
      _ = LB * q := by dsimp [q]; ring
  set Δ := trsObj H c x - trsObj H c xStar
  have hΔ_nn : 0 ≤ Δ := by
    have h1 : 0 ≤ (lamStar / 2) * (1 - ‖x‖ ^ 2) :=
      mul_nonneg (div_nonneg hlam_nn (by norm_num)) hball_nonneg
    linarith only [hx_sub, hquad_nn, h1]
  have hΔ_le1 : Δ ≤ 1 := by
    have hq_le : q ≤ ‖w₂‖ := by dsimp [q]; nlinarith only [norm_nonneg w₂, hw₂_le, hw_le16]
    have ht_le : t ≤ ‖w₂‖ := by
      have hcs := (abs_le.mp (abs_real_inner_le_norm xStar w₂)).1
      rw [hxStar_norm1] at hcs; dsimp [t]; linarith only [hcs]
    have hw₂_ε : ‖w₂‖ ≤ 1 / (LB + lamStar + 1) :=
      hw₂_le.trans (hx_close.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hmul : (LB + lamStar + 1) * ‖w₂‖ ≤ 1 := by
      have hpos_d : 0 < LB + lamStar + 1 := by positivity
      have h1 : ‖w₂‖ * (LB + lamStar + 1) ≤ 1 := (le_div_iff₀ hpos_d).mp hw₂_ε
      linarith only [h1, show (LB + lamStar + 1) * ‖w₂‖ = ‖w₂‖ * (LB + lamStar + 1) by ring]
    have hball_part : (lamStar / 2) * (1 - ‖x‖ ^ 2) ≤ lamStar * t := by
      have hsub2t : 1 - ‖x‖ ^ 2 ≤ 2 * t := by
        linarith only [h1_sub_x, sq_nonneg ‖w₁‖, sq_nonneg ‖w₂‖]
      have h1 := mul_le_mul_of_nonneg_left hsub2t (div_nonneg hlam_nn two_pos.le)
      linarith only [h1, show (lamStar / 2) * (2 * t) = lamStar * t by ring]
    have hq_part : dotProduct w₂.ofLp u.ofLp ≤ LB * ‖w₂‖ :=
      hquad_ub.trans (mul_le_mul_of_nonneg_left hq_le hLB_nn)
    have ht_part : lamStar * t ≤ lamStar * ‖w₂‖ :=
      mul_le_mul_of_nonneg_left ht_le hlam_nn
    nlinarith only [hx_sub, hquad_nn, hq_part, hball_part, ht_part, hmul, norm_nonneg w₂]
  set x' := pgStep H c η x
  have hdesc := pgStep_descent hH c hη0 hx
  rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
  · rw [← hΔ0, Real.zero_rpow (by norm_num), mul_zero]
    have h1 := mul_le_mul_of_nonneg_left (sq_nonneg ‖pgStep H c η x - x‖) hc₀.le
    have hdesc' : trsObj H c (pgStep H c η x) - trsObj H c x ≤
        -c₀ * ‖pgStep H c η x - x‖ ^ 2 := hdesc
    dsimp [Δ, x'] at hΔ0 ⊢; linarith only [hdesc', h1, hΔ0]
  have hΔ_rpow_le_self : Δ ^ ((3 : ℝ) / 2) ≤ Δ := by
    have h1 : Δ ^ ((3 : ℝ) / 2) ≤ Δ ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hΔ_pos hΔ_le1 (by norm_num)
    rwa [Real.rpow_one] at h1
  have hs_eq : x - η • trsGrad H c x = (1 + η * lamStar) • x - η • u := by
    have hBu : WithLp.toLp 2 (B.mulVec (x.ofLp - xStar.ofLp)) = u := by
      ext i
      have hw_decomp : x.ofLp - xStar.ofLp = w₁.ofLp + w₂.ofLp :=
        congrArg WithLp.ofLp (minEigProj_add_orthMinEigProj hH w).symm
      change (B.mulVec (x.ofLp - xStar.ofLp)) i = (B.mulVec w₂.ofLp) i
      rw [hw_decomp, mulVec_add, shifted_mulVec_minEigProj hH w, zero_add]
    rw [trsGrad_eq_shifted_sub_smul hKKT x, hB_eq, hBu, smul_sub, smul_smul]; module
  have hs_gt1_of_lam : 0 < lamStar → 1 < ‖(1 + η * lamStar) • x - η • u‖ := by
    intro hlam_pos
    have hw_le_δ : ‖w‖ ≤ (η * lamStar) / (4 * (1 + η * lamStar) * (1 + η * LB)) := by
      have h1 : ‖w‖ ≤ δ_lam :=
        hx_close.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))
      dsimp [δ_lam] at h1; rwa [ite_eq_right hlam_pos.ne'] at h1
    have htri_s : ‖(1 + η * lamStar) • x‖ - ‖η • u‖ ≤ ‖(1 + η * lamStar) • x - η • u‖ :=
      norm_sub_norm_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      norm_smul, Real.norm_eq_abs, abs_of_pos hη0] at htri_s
    have hx_ge : 1 - ‖w‖ ≤ ‖x‖ := by
      have htri := norm_sub_norm_le xStar x; rw [norm_sub_rev, hxStar_norm1] at htri
      linarith only [htri]
    have hu_w : ‖u‖ ≤ LB * ‖w‖ := hu_le.trans (mul_le_mul_of_nonneg_left hw₂_le hLB_nn)
    have h1 : (1 + η * lamStar) * (1 - ‖w‖) - η * (LB * ‖w‖) =
        1 + η * lamStar - (1 + η * lamStar + η * LB) * ‖w‖ := by ring
    have h2 : (1 + η * lamStar + η * LB) * ‖w‖ ≤ ((1 + η * lamStar) * (1 + η * LB)) * ‖w‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg w)
      have hprod : 0 ≤ (η * lamStar) * (η * LB) :=
        mul_nonneg (mul_nonneg hη0.le hlam_pos.le) (mul_nonneg hη0.le hLB_nn)
      linarith only [hprod]
    have h3 : ((1 + η * lamStar) * (1 + η * LB)) * ‖w‖ ≤ (η * lamStar) / 4 := by
      rw [mul_comm, ← le_div_iff₀ (by positivity)]
      convert hw_le_δ using 1; field_simp
    have h4 : (1 + η * lamStar) * (1 - ‖w‖) ≤ (1 + η * lamStar) * ‖x‖ :=
      mul_le_mul_of_nonneg_left hx_ge (by positivity)
    have h5 : η * ‖u‖ ≤ η * (LB * ‖w‖) := mul_le_mul_of_nonneg_left hu_w hη0.le
    have hpos_ηlam : 0 < η * lamStar := mul_pos hη0 hlam_pos
    linarith only [htri_s, h1, h2, h3, h4, h5, hpos_ηlam]
  by_cases hq_small : q ≤ Δ / C_jump
  · have hq_C : C_jump * q ≤ Δ := by
      have h1 : q * C_jump ≤ Δ := (le_div_iff₀ hC_jump_pos).mp hq_small
      linarith only [h1, show C_jump * q = q * C_jump by ring]
    have hLB_q_le : LB * q ≤ (1 / 2) * Δ := by
      have hq_nn : 0 ≤ q := sq_nonneg ‖w₂‖
      nlinarith only [hq_C, hC_jump_ge, hLB_nn, hq_nn]
    have hbranch : (1 / 2) * Δ ≤ (lamStar / 2) * (1 - ‖x‖ ^ 2) := by
      have hhalf_ub : (1 / 2) * dotProduct w₂.ofLp u.ofLp ≤ (1 / 2) * (LB * q) := by
        linarith only [hquad_ub]
      have hquarter_le : (1 / 2) * (LB * q) ≤ (1 / 4) * Δ := by linarith only [hLB_q_le]
      linarith only [hx_sub, hhalf_ub, hquarter_le, hΔ_nn]
    have hlam_pos : 0 < lamStar := by
      by_contra hle0
      have hlam0 : lamStar = 0 := le_antisymm (not_lt.mp hle0) hlam_nn
      simp only [hlam0, zero_div, zero_mul] at hbranch
      linarith only [hbranch, hΔ_pos]
    have hs_gt1 := hs_gt1_of_lam hlam_pos
    set sn := ‖(1 + η * lamStar) • x - η • u‖
    have hs_pos : 0 < sn := zero_lt_one.trans hs_gt1
    set α := sn⁻¹
    set a := 1 + η * lamStar
    have ha_pos : 0 < a := by dsimp [a]; positivity
    have hα_pos : 0 < α := inv_pos.mpr hs_pos
    have hα_le1 : α ≤ 1 := inv_le_one_of_one_le₀ hs_gt1.le
    have hx'_eq : x' = α • (a • x - η • u) := by
      dsimp [x', α, sn, a]; rw [pgStep_eq_ite]; dsimp only
      rw [hs_eq, ite_eq_right (not_le.mpr hs_gt1)]
    have hx'_norm1 : ‖x'‖ = 1 := by
      rw [hx'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, inv_mul_cancel₀ hs_pos.ne']
    have ht_le_w2 : t ≤ ‖w₂‖ := by
      have hcs := (abs_le.mp (abs_real_inner_le_norm xStar w₂)).1
      rw [hxStar_norm1] at hcs; dsimp [t]; linarith only [hcs]
    have h1x_le_w2 : 1 - ‖x‖ ^ 2 ≤ 2 * ‖w₂‖ := by
      linarith only [h1_sub_x, ht_le_w2, sq_nonneg ‖w₁‖, sq_nonneg ‖w₂‖]
    have hsn_ub : sn ≤ a + η * LB * ‖w₂‖ := by
      calc
        sn ≤ ‖a • x‖ + ‖η • u‖ := norm_sub_le _ _
        _ = a * ‖x‖ + η * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos,
              norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        _ ≤ a * 1 + η * (LB * ‖w₂‖) := by
            have h1 := mul_le_mul_of_nonneg_left hx_ball_norm ha_pos.le
            have h2 := mul_le_mul_of_nonneg_left hu_le hη0.le
            linarith only [h1, h2]
        _ = a + η * LB * ‖w₂‖ := by ring
    have hsn_lb : a - (2 * a + η * LB) * ‖w₂‖ ≤ sn := by
      have htri : ‖a • x‖ - ‖η • u‖ ≤ sn := norm_sub_norm_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ha_pos,
        norm_smul, Real.norm_eq_abs, abs_of_pos hη0] at htri
      have hx_sq_le : ‖x‖ ^ 2 ≤ ‖x‖ := by nlinarith only [hx_ball_norm, norm_nonneg x]
      have h1 := mul_le_mul_of_nonneg_left hx_sq_le ha_pos.le
      have h2 := mul_le_mul_of_nonneg_left hu_le hη0.le
      nlinarith only [htri, h1, h2, h1x_le_w2, ha_pos]
    have hcoeff_bound : |α * a - 1| ≤ (2 * a + η * LB) * ‖w₂‖ := by
      have heq : α * a - 1 = (a - sn) * α := by
        dsimp [α]; field_simp [hs_pos.ne']
      rw [heq, abs_mul, abs_of_pos hα_pos]
      have habs : |a - sn| ≤ (2 * a + η * LB) * ‖w₂‖ := by
        have hpos_a : 0 ≤ 2 * a * ‖w₂‖ := mul_nonneg (by positivity) (norm_nonneg w₂)
        have hexp : (2 * a + η * LB) * ‖w₂‖ = 2 * a * ‖w₂‖ + η * LB * ‖w₂‖ := by ring
        exact abs_le.mpr ⟨by linarith only [hsn_ub, hpos_a, hexp], by linarith only [hsn_lb]⟩
      calc
        |a - sn| * α ≤ |a - sn| * 1 := mul_le_mul_of_nonneg_left hα_le1 (abs_nonneg _)
        _ = |a - sn| := mul_one _
        _ ≤ (2 * a + η * LB) * ‖w₂‖ := habs
    set z : EuclideanSpace ℝ ι := (α * a - 1) • xStar + (α * a) • w₂ - (α * η) • u
    have hz_norm : ‖z‖ ≤ (3 * a + 2 * η * LB) * ‖w₂‖ := by
      have htri1 : ‖z‖ ≤ ‖(α * a - 1) • xStar + (α * a) • w₂‖ + ‖(α * η) • u‖ := norm_sub_le _ _
      have htri2 : ‖(α * a - 1) • xStar + (α * a) • w₂‖ ≤
          ‖(α * a - 1) • xStar‖ + ‖(α * a) • w₂‖ := norm_add_le _ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hα_pos hη0)] at htri1
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hxStar_norm1, mul_one,
        abs_of_pos (mul_pos hα_pos ha_pos)] at htri2
      have h1 : (α * a) * ‖w₂‖ ≤ a * ‖w₂‖ :=
        mul_le_mul_of_nonneg_right (by nlinarith only [hα_le1, ha_pos]) (norm_nonneg w₂)
      have h2 : (α * η) * ‖u‖ ≤ η * (LB * ‖w₂‖) := by
        have h2a := mul_le_mul_of_nonneg_left hu_le (mul_pos hα_pos hη0).le
        have h2b : (α * η) * (LB * ‖w₂‖) ≤ η * (LB * ‖w₂‖) :=
          mul_le_mul_of_nonneg_right (by nlinarith only [hα_le1, hη0])
            (mul_nonneg hLB_nn (norm_nonneg w₂))
        linarith only [h2a, h2b]
      linarith only [htri1, htri2, hcoeff_bound, h1, h2]
    have hdiff_z : (x' - xStar) - z = (α * a) • w₁ := by
      have hx_w : x = xStar + (w₁ + w₂) := by
        dsimp [w₁, w₂, w]; rw [minEigProj_add_orthMinEigProj]; abel
      rw [hx'_eq, hx_w]; dsimp [z]; module
    have hquad_x' : dotProduct (x'.ofLp - xStar.ofLp) (B.mulVec (x'.ofLp - xStar.ofLp)) =
        dotProduct z.ofLp (B.mulVec z.ofLp) := by
      have hof : x'.ofLp - xStar.ofLp = z.ofLp + (α * a) • w₁.ofLp := by
        have h1 := congrArg WithLp.ofLp hdiff_z
        rw [WithLp.ofLp_sub, WithLp.ofLp_sub, WithLp.ofLp_smul] at h1
        exact sub_eq_iff_eq_add'.mp h1
      have hBw1 : B.mulVec ((α * a) • w₁.ofLp) = 0 := by
        dsimp only [B]; rw [mulVec_smul, shifted_mulVec_minEigProj hH w, smul_zero]
      have hsym_B : B.IsHermitian := by
        simpa [B, sub_eq_add_neg, neg_smul] using shifted_isHermitian hH (-minEig H)
      have hsym : dotProduct ((α * a) • w₁.ofLp) (B.mulVec z.ofLp) = 0 := by
        rw [dotProduct_mulVec_comm hsym_B, hBw1, dotProduct_zero]
      rw [hof, mulVec_add, hBw1, add_zero, add_dotProduct, hsym, add_zero]
    have hquad_z_ub : dotProduct z.ofLp (B.mulVec z.ofLp) ≤ LB * ‖z‖ ^ 2 := by
      have h1 : dotProduct z.ofLp (B.mulVec z.ofLp) ≤ ‖z‖ * ‖WithLp.toLp 2 (B.mulVec z.ofLp)‖ := by
        rw [← inner_euclidean_eq_dotProduct]; exact real_inner_le_norm _ _
      have h3 : ‖WithLp.toLp 2 (B.mulVec z.ofLp)‖ ≤ LB * ‖z‖ := opNormMat_mulVec_le B z
      nlinarith only [h1, h3, norm_nonneg z]
    have hΔ'_eq : trsObj H c x' - trsObj H c xStar =
        (1 / 2) * dotProduct z.ofLp (B.mulVec z.ofLp) := by
      have hquad_id := trsObj_sub_eq_of_kkt hH hKKT x'
      rw [hB_eq, hquad_x', hx'_norm1, one_pow, sub_self, mul_zero, add_zero] at hquad_id
      exact hquad_id
    have hΔ'_le : trsObj H c x' - trsObj H c xStar ≤ (1 / 2) * Δ := by
      have hz_sq : ‖z‖ ^ 2 ≤ (3 * a + 2 * η * LB) ^ 2 * q := by
        have hsq := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
        rw [mul_pow] at hsq; exact hsq
      have hC_bound : LB * (3 * a + 2 * η * LB) ^ 2 ≤ C_jump := by
        have h1 : LB * (3 * a + 2 * η * LB) ^ 2 + 1 ≤ C_jump := le_max_right _ _
        dsimp [a] at h1 ⊢; linarith only [h1]
      have hq_nn : 0 ≤ q := sq_nonneg ‖w₂‖
      nlinarith only [hΔ'_eq, hquad_z_ub, hz_sq, hC_bound, hq_C, hLB_nn, hq_nn]
    have hmin_le : min (1 / 2) (c₀ * c_low) ≤ 1 / 2 := min_le_left _ _
    have h1 : min (1 / 2) (c₀ * c_low) * Δ ^ ((3 : ℝ) / 2) ≤ (1 / 2) * Δ :=
      mul_le_mul hmin_le hΔ_rpow_le_self (Real.rpow_nonneg hΔ_nn _) (by norm_num)
    dsimp [Δ, x'] at h1 hΔ'_le ⊢
    linarith only [h1, hΔ'_le]
  · push Not at hq_small
    suffices hstep_rpow : c_low * Δ ^ ((3 : ℝ) / 2) ≤ ‖x' - x‖ ^ 2 by
      have hmin_le : min (1 / 2) (c₀ * c_low) ≤ c₀ * c_low := min_le_right _ _
      have h1 : min (1 / 2) (c₀ * c_low) * Δ ^ ((3 : ℝ) / 2) ≤ (c₀ * c_low) * Δ ^ ((3 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hmin_le (Real.rpow_nonneg hΔ_nn _)
      have h2 := mul_le_mul_of_nonneg_left hstep_rpow hc₀.le
      rw [← mul_assoc] at h2
      dsimp [Δ, x', c₀] at h1 h2 ⊢; rw [sub_sub_sub_cancel_right]; linarith only [hdesc, h1, h2]
    have hu_sq_ge : c_u2 * Δ ≤ ‖u‖ ^ 2 := by
      have h1 : c_u2 * Δ ≤ δ ^ 2 * q := by
        dsimp [c_u2]; rw [div_mul_eq_mul_div, div_le_iff₀ hC_jump_pos]
        have hΔ_le_Cq : Δ ≤ q * C_jump := by
          have hlt := (div_lt_iff₀ hC_jump_pos).mp hq_small
          linarith only [hlt]
        calc
          δ ^ 2 * Δ ≤ δ ^ 2 * (q * C_jump) := mul_le_mul_of_nonneg_left hΔ_le_Cq (sq_nonneg δ)
          _ = δ ^ 2 * q * C_jump := by ring
      linarith only [h1, hgap_sq]
    have hu_ge_rpow : Real.sqrt c_u2 * Δ ^ ((1 : ℝ) / 2) ≤ ‖u‖ := by
      have hsq : (Real.sqrt c_u2 * Δ ^ ((1 : ℝ) / 2)) ^ 2 ≤ ‖u‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hc_u2_pos.le, ← Real.rpow_natCast (Δ ^ ((1 : ℝ) / 2)) 2,
          ← Real.rpow_mul hΔ_nn, show ((1 : ℝ) / 2) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
        exact hu_sq_ge
      nlinarith only [hsq, norm_nonneg u, Real.sqrt_nonneg c_u2,
        Real.rpow_nonneg hΔ_nn ((1 : ℝ) / 2)]
    have h_of_cB : c_B * ‖u‖ ^ 2 ≤ ‖x' - x‖ ^ 2 → c_low * Δ ^ ((3 : ℝ) / 2) ≤ ‖x' - x‖ ^ 2 := by
      intro hB_step
      have hc_low_le : c_low ≤ c_B * c_u2 := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : (c_B * c_u2) * Δ ≤ c_B * ‖u‖ ^ 2 := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hu_sq_ge hc_B_pos.le
      exact ((mul_le_mul_of_nonneg_left hΔ_rpow_le_self hc_low_pos.le).trans
        (mul_le_mul_of_nonneg_right hc_low_le hΔ_nn)).trans (h1.trans hB_step)
    have hS_ge : max 1 ‖(1 + η * lamStar) • x - η • u‖ ≤ S := by
      refine max_le (by
        dsimp [S]
        linarith [mul_nonneg (by positivity : 0 ≤ 2 * η) (add_nonneg hlam_nn hLB_nn)]) ?_
      have hu_le2 : ‖u‖ ≤ LB * 2 := hu_le.trans (mul_le_mul_of_nonneg_left
        (by linarith only [hw₂_le, hw_le16]) hLB_nn)
      calc
        ‖(1 + η * lamStar) • x - η • u‖ ≤ ‖(1 + η * lamStar) • x‖ + ‖η • u‖ := norm_sub_le _ _
        _ = (1 + η * lamStar) * ‖x‖ + η * ‖u‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
              norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
        _ ≤ (1 + η * lamStar) * 1 + η * (LB * 2) := by
            have h1 := mul_le_mul_of_nonneg_left hx_ball_norm (by positivity : 0 ≤ 1 + η * lamStar)
            have h2 := mul_le_mul_of_nonneg_left hu_le2 hη0.le
            linarith only [h1, h2]
        _ ≤ S := by dsimp [S]; linarith only [mul_nonneg hη0.le hlam_nn]
    by_cases hs_le1 : ‖(1 + η * lamStar) • x - η • u‖ ≤ 1
    · refine h_of_cB ?_
      have hlam0 : lamStar = 0 := by
        by_contra hne
        have h1 := hs_gt1_of_lam (lt_of_le_of_ne hlam_nn (Ne.symm hne))
        linarith only [h1, hs_le1]
      have hpg_eq : x' - x = -(η • u) := by
        dsimp [x']; rw [pgStep_eq_ite]; dsimp only
        rw [hs_eq, ite_eq_left hs_le1, hlam0, mul_zero, add_zero, one_smul]; abel
      rw [hpg_eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hη0, mul_pow]
      have hc_le : c_B ≤ η ^ 2 := min_le_left _ _
      exact mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖u‖)
    · push Not at hs_le1
      set sn := ‖(1 + η * lamStar) • x - η • u‖
      have hs_pos : 0 < sn := zero_lt_one.trans hs_le1
      have hsn_le_S : sn ≤ S := (le_max_right 1 _).trans hS_ge
      set α := sn⁻¹
      set a := 1 + η * lamStar
      have hx'_eq : x' = α • (a • x - η • u) := by
        dsimp [x', α, sn, a]; rw [pgStep_eq_ite]; dsimp only
        rw [hs_eq, ite_eq_right (not_le.mpr hs_le1)]
      have hx'_norm1 : ‖x'‖ = 1 := by
        have hα_pos : 0 < α := inv_pos.mpr hs_pos
        rw [hx'_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos, inv_mul_cancel₀ hs_pos.ne']
      by_cases hcase1 : |inner ℝ xStar u| ≤ (1 / 4) * ‖u‖
      · refine h_of_cB ?_
        have hdiff_ge := illCase_step_large_orth hxStar_norm1 hx_norm_ge34 hη0 hS_pos hs_pos
          hsn_le_S rfl hx'_eq hw_le16 hcase1
        have hsq := pow_le_pow_left₀ (by positivity) hdiff_ge 2
        rw [mul_pow] at hsq
        have hc_le : c_B ≤ c_orth := (min_le_right _ _).trans (min_le_left _ _)
        exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖u‖)).trans hsq
      · by_cases hball_big : κ * ‖u‖ ≤ 1 - ‖x‖ ^ 2
        · refine h_of_cB ?_
          have hball_le_diff : 1 - ‖x‖ ^ 2 ≤ 2 * ‖x' - x‖ := by
            have h1 : 1 - ‖x‖ ≤ ‖x' - x‖ := by
              have htri := norm_sub_norm_le x' x; rw [hx'_norm1] at htri; exact htri
            have h2 : 1 - ‖x‖ ^ 2 = (1 - ‖x‖) * (1 + ‖x‖) := by ring
            nlinarith only [h1, h2, hx_ball_norm, norm_nonneg x]
          have h1 : (κ / 2) * ‖u‖ ≤ ‖x' - x‖ := by linarith only [hball_big, hball_le_diff]
          have hsq := pow_le_pow_left₀ (by positivity) h1 2
          rw [mul_pow] at hsq
          have hc_le : c_B ≤ c_1 :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
          exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖u‖)).trans hsq
        push Not at hball_big
        by_cases hw1_big : κ * ‖u‖ ≤ ‖w₁‖ ^ 2
        · have hsub := illCase_step_large_minEig hH hxStar_proj0 hx_ball_norm hη0 hS_pos hs_pos
            hsn_le_S rfl hκ_pos hc_u2_pos hΔ_nn hx'_eq hw1_big hu_ge_rpow
          rcases le_total
              (((2 * η) / (5 * S)) ^ 2 * ‖u‖ ^ 2)
              ((((η / (2 * S)) ^ 2) * (κ * Real.sqrt c_u2) * c_u2) * Δ ^ ((3 : ℝ) / 2)) with
            hle | hge
          · rw [min_eq_left hle] at hsub
            have hc_le : c_B ≤ c_orth := (min_le_right _ _).trans (min_le_left _ _)
            exact h_of_cB ((mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖u‖)).trans hsub)
          · rw [min_eq_right hge] at hsub
            have hc_low_le : c_low ≤ c_w1 * c_u2 := (min_le_right _ _).trans (min_le_right _ _)
            have h1 : c_low * Δ ^ ((3 : ℝ) / 2) ≤ (c_w1 * c_u2) * Δ ^ ((3 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hc_low_le (Real.rpow_nonneg hΔ_nn _)
            exact h1.trans hsub
        · push Not at hw1_big
          refine h_of_cB ?_
          have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (by positivity) hu_ge_rpow
          have hw_le_δκ : ‖w‖ ≤ δ * κ :=
            hx_close.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
          have hw_le_δLB : ‖w‖ ≤ δ / (16 * (LB + 1)) :=
            hx_close.trans ((min_le_right _ _).trans
              ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
          have hκ_C : κ * C ≤ 1 / 8 := by
            have h1 := mul_le_mul_of_nonneg_right
              (min_le_left (1 / (8 * C)) (δ / (8 * C * (LB + 1)))) hC_pos.le
            have h2 : (1 / (8 * C)) * C = 1 / 8 := by field_simp [hC_pos.ne']
            linarith only [h1, h2]
          have hκ_CLB : κ * (C * (LB + 1)) ≤ δ / 8 := by
            have h1 := mul_le_mul_of_nonneg_right
              (min_le_right (1 / (8 * C)) (δ / (8 * C * (LB + 1))))
              (mul_nonneg hC_pos.le (by positivity : (0 : ℝ) ≤ LB + 1))
            have h2 : (δ / (8 * C * (LB + 1))) * (C * (LB + 1)) = δ / 8 := by
              field_simp [hC_pos.ne', (show LB + 1 ≠ 0 by positivity)]
            linarith only [h1, h2]
          have hdiff_ge := illCase_step_tangent hH hxStar_norm1 hxStar_proj0 hstat_B
            hx_ball_norm hx_norm_ge34 hη0 hS_pos hs_pos hsn_le_S rfl hκ_pos hx'_eq
            hw_le16 hw_le_δκ hw_le_δLB hκ_C hκ_CLB hball_big hw1_big hu_pos
          have hsq := pow_le_pow_left₀ (by positivity) hdiff_ge 2
          rw [mul_pow] at hsq
          have hc_le : c_B ≤ c_tan :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          exact (mul_le_mul_of_nonneg_right hc_le (sq_nonneg ‖u‖)).trans hsq

end IllCaseSublinearStep

/-! ### Lemma 2.2: Local Linear and Sublinear Convergence Rates -/

section JiangLiLocalRate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Local convergence rate of projected gradient on `(TRS)`** (Lemma 2.2,
Jiang and Li 2022, Theorem 5.1): given `(H, c)` and constant stepsize `η ∈ (0, 2 / L)` (`0 < L`,
`opNormMat H ≤ L`), there exists a constant `M > 0` depending only on the `(TRS)` problem data
and `η` such that for any `(PG)` sequence `seq` (`seq 0 ∈ B_n`,
`seq (k + 1) = pgStep H c η (seq k)`) converging to a global minimizer `xStar` of `(TRS)` and any
`ε > 0`, there exists an index `K : ℕ` with `seq k ∈ Metric.closedBall xStar ε` for all `k ≥ K`,
and:
- in the **ill case** (`IsIllCase H c`), for all `k ≥ K`,
  `trsObj H c (seq k) - trsOptVal H c ≤ 1 / (((k - K : ℕ) : ℝ) /`
  `(2 * M ^ 2 + (3 / 2) * Real.sqrt (trsObj H c (seq K) - trsOptVal H c)) +`
  `1 / Real.sqrt (trsObj H c (seq K) - trsOptVal H c)) ^ 2`;
- in the **well case** (`IsWellCase H c`), for all `k ≥ K`,
  `trsObj H c (seq k) - trsOptVal H c ≤`
  `(M ^ 2 / (M ^ 2 + 1)) ^ (k - K) * (trsObj H c (seq K) - trsOptVal H c)`. -/
theorem jiang_li_local_convergence_rate [Nonempty ι] {H : Matrix ι ι ℝ} (hH : H.IsHermitian)
    (c : ι → ℝ) {L η : ℝ} (hL : 0 < L) (hHL : opNormMat H ≤ L) (hη0 : 0 < η) (hηL : η < 2 / L) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {seq : ℕ → EuclideanSpace ℝ ι}, seq 0 ∈ unitBall ι →
        (∀ k : ℕ, seq (k + 1) = pgStep H c η (seq k)) →
        ∀ {xStar : EuclideanSpace ℝ ι}, IsTrsGlobalMin H c xStar →
          Tendsto seq atTop (𝓝 xStar) →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ K : ℕ,
              (∀ k ≥ K, seq k ∈ Metric.closedBall xStar ε) ∧
              (IsIllCase H c → ∀ k ≥ K,
                trsObj H c (seq k) - trsOptVal H c ≤
                  1 / (((k - K : ℕ) : ℝ) /
                    (2 * M ^ 2 + (3 / 2) * Real.sqrt (trsObj H c (seq K) - trsOptVal H c)) +
                    1 / Real.sqrt (trsObj H c (seq K) - trsOptVal H c)) ^ 2) ∧
              (IsWellCase H c → ∀ k ≥ K,
                trsObj H c (seq k) - trsOptVal H c ≤
                  (M ^ 2 / (M ^ 2 + 1)) ^ (k - K) * (trsObj H c (seq K) - trsOptVal H c)) := by
  have hbdd : BddBelow (trsObj H c '' unitBall ι) :=
    ((isCompact_unitBall ι).image (continuous_trsObj H c)).bddBelow
  by_cases hill : IsIllCase H c
  · obtain ⟨γ, ε₀, hγ_pos, hε₀_pos, hsub⟩ :=
      sublinear_step_of_isIllCase hH hL hHL hη0 hηL hill
    let M : ℝ := Real.sqrt (1 / γ) + 1
    have hM_pos : 0 < M := by positivity
    refine ⟨M, hM_pos, fun {seq} hseq0 hstep {xStar} hxStar hlim {ε} hε ↦ ?_⟩
    have hopt_eq : trsOptVal H c = trsObj H c xStar :=
      le_antisymm (csInf_le hbdd ⟨xStar, hxStar.1, rfl⟩)
        (le_csInf ⟨trsObj H c xStar, ⟨xStar, hxStar.1, rfl⟩⟩ fun _ ⟨y, hy, hyeq⟩ ↦
          hyeq ▸ hxStar.2 y hy)
    have hseq_ball : ∀ k : ℕ, seq k ∈ unitBall ι := fun k ↦
      Nat.rec hseq0 (fun n _ ↦ by rw [hstep n]; exact pgStep_mem_unitBall H c η (seq n)) k
    let Δ : ℕ → ℝ := fun k ↦ trsObj H c (seq k) - trsOptVal H c
    have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ by
      dsimp [Δ]; rw [hopt_eq]; linarith [hxStar.2 (seq k) (hseq_ball k)]
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (min ε ε₀) (lt_min hε hε₀_pos)
    refine ⟨K, fun k hk ↦ Metric.mem_closedBall.mpr
      ((hK k hk).le.trans (min_le_left _ _)), fun _ k hk ↦ ?_,
      fun hwell ↦ ((isWellCase_iff_not_isIllCase hH c).mp hwell hill).elim⟩
    have hrec_pow : ∀ j ≥ K, γ * (Δ j) ^ ((1 : ℝ) + 1 / 2) ≤ Δ j - Δ (j + 1) := by
      intro j hj
      have hj_close : ‖seq j - xStar‖ ≤ ε₀ :=
        (dist_eq_norm (seq j) xStar ▸ (hK j hj).le).trans (min_le_right _ _)
      have h1 := hsub hxStar (seq j) (hseq_ball j) hj_close
      rw [← hstep j, ← hopt_eq] at h1
      dsimp [Δ]
      rw [show (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 by norm_num]
      linarith only [h1]
    have hanch := Optimization.power_descent_le_anchored (ζ := 1 / 2) (by norm_num) hγ_pos.le
      (fun j _ ↦ hΔ_nn j) hrec_pow hk
    change Δ k ≤ 1 / (((k - K : ℕ) : ℝ) / (2 * M ^ 2 + (3 / 2) * Real.sqrt (Δ K)) +
      1 / Real.sqrt (Δ K)) ^ 2
    rcases eq_or_lt_of_le (hΔ_nn K) with hΔK0 | hΔK_pos
    · rw [← hΔK0, zero_div] at hanch
      rw [← hΔK0]
      exact hanch.trans (by positivity)
    · let sK := Real.sqrt (Δ K)
      have hsK_pos : 0 < sK := Real.sqrt_pos.mpr hΔK_pos
      have hsK_sq : sK ^ 2 = Δ K := Real.sq_sqrt hΔK_pos.le
      have hΔK_rpow : (Δ K) ^ ((1 : ℝ) / 2) = sK := (Real.sqrt_eq_rpow (Δ K)).symm
      rw [hΔK_rpow] at hanch
      let den := 2 * M ^ 2 + (3 / 2) * sK
      have hden_pos : 0 < den := by dsimp [den]; positivity
      have hM_sq_gt : 1 / γ < M ^ 2 := by
        have h1 : 0 < Real.sqrt (1 / γ) := Real.sqrt_pos.mpr (by positivity)
        have h2 : (Real.sqrt (1 / γ)) ^ 2 = 1 / γ := Real.sq_sqrt (by positivity)
        dsimp [M]; nlinarith
      have hγM : 1 ≤ (1 / 2) * γ * den := by
        have h1 : 1 ≤ M ^ 2 * γ := (div_le_iff₀ hγ_pos).mp hM_sq_gt.le
        dsimp [den]; nlinarith only [h1, hγ_pos, hsK_pos]
      have hterm_le : ((k - K : ℕ) : ℝ) / den ≤ (1 / 2) * γ * ((k - K : ℕ) : ℝ) := by
        rw [div_le_iff₀ hden_pos]
        nlinarith only [hγM, (Nat.cast_nonneg (k - K) : (0 : ℝ) ≤ (k - K : ℕ))]
      have hbase_le : ((k - K : ℕ) : ℝ) / den + 1 / sK ≤
          (1 / 2) * γ * ((k - K : ℕ) : ℝ) + 1 / sK := by linarith only [hterm_le]
      have hbase_pos : 0 < ((k - K : ℕ) : ℝ) / den + 1 / sK := by positivity
      have hsq_le : (((k - K : ℕ) : ℝ) / den + 1 / sK) ^ 2 ≤
          ((1 / 2) * γ * ((k - K : ℕ) : ℝ) + 1 / sK) ^ 2 :=
        pow_le_pow_left₀ hbase_pos.le hbase_le 2
      have hinv_le : 1 / ((1 / 2) * γ * ((k - K : ℕ) : ℝ) + 1 / sK) ^ 2 ≤
          1 / (((k - K : ℕ) : ℝ) / den + 1 / sK) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos hbase_pos) hsq_le
      have hident : Δ K / (1 + (1 / 2) * γ * sK * ((k - K : ℕ) : ℝ)) ^ (1 / ((1 : ℝ) / 2)) =
          1 / ((1 / 2) * γ * ((k - K : ℕ) : ℝ) + 1 / sK) ^ 2 := by
        rw [show (1 : ℝ) / ((1 : ℝ) / 2) = (2 : ℕ) by norm_num, Real.rpow_natCast, ← hsK_sq]
        field_simp [hsK_pos.ne']; ring
      exact hanch.trans (hident ▸ hinv_le)
  · have hwell : IsWellCase H c := (isWellCase_iff_not_isIllCase hH c).mpr hill
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_unitBall ι).exists_isMinOn (nonempty_unitBall ι)
        (continuous_trsObj H c).continuousOn
    have hx₀ : IsTrsGlobalMin H c x₀ := ⟨hx₀_mem, fun y hy ↦ hx₀_min hy⟩
    obtain ⟨lam₀, ⟨hKKT₀, _⟩, _⟩ := (isTrsGlobalMin_iff_existsUnique_kkt hH c x₀).mp hx₀
    have hex_lin : ∃ γ : ℝ, 0 < γ ∧
        ∀ {seq : ℕ → EuclideanSpace ℝ ι}, seq 0 ∈ unitBall ι →
          (∀ k : ℕ, seq (k + 1) = pgStep H c η (seq k)) →
          ∀ {xStar : EuclideanSpace ℝ ι}, IsTrsGlobalMin H c xStar →
            Tendsto seq atTop (𝓝 xStar) →
            ∀ {ε : ℝ}, 0 < ε →
              ∃ K : ℕ,
                (∀ k ≥ K, seq k ∈ Metric.closedBall xStar ε) ∧
                (∀ j ≥ K, γ * (trsObj H c (seq j) - trsObj H c xStar) ≤
                  (trsObj H c (seq j) - trsObj H c xStar) -
                    (trsObj H c (seq (j + 1)) - trsObj H c xStar)) := by
      rcases hwell with heasy | hhardI | hhardII
      · obtain ⟨γ, ε₀, hγ_pos, hε₀_pos, hlin⟩ :=
          linear_step_of_gt_neg_minEig hH hL hHL hη0 hηL hKKT₀.lam_nonneg
            (easyCase_imp_gt_neg_minEig hH heasy hx₀ hKKT₀)
        refine ⟨γ, hγ_pos, fun {seq} hseq0 hstep {xStar} hxStar hlim {ε} hε ↦ ?_⟩
        obtain ⟨lamStar, ⟨hKKT, _⟩, _⟩ :=
          (isTrsGlobalMin_iff_existsUnique_kkt hH c xStar).mp hxStar
        have hlam_eq : lamStar = lam₀ :=
          isTrsGlobalMin_unique_lam hH hxStar hKKT hx₀ hKKT₀
        have hKKT' : IsTrsKKT H c xStar lam₀ := hlam_eq ▸ hKKT
        have hseq_ball : ∀ k : ℕ, seq k ∈ unitBall ι := fun k ↦
          Nat.rec hseq0 (fun n _ ↦ by rw [hstep n]; exact pgStep_mem_unitBall H c η (seq n)) k
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (min ε ε₀) (lt_min hε hε₀_pos)
        refine ⟨K, fun k hk ↦ Metric.mem_closedBall.mpr ((hK k hk).le.trans (min_le_left _ _)),
          fun j hj ↦ ?_⟩
        have h1 := hlin hKKT' (seq j) (hseq_ball j)
          ((dist_eq_norm (seq j) xStar ▸ (hK j hj).le).trans (min_le_right _ _))
        rwa [← hstep j] at h1
      · obtain ⟨γ, ε₀, hγ_pos, hε₀_pos, hlin⟩ :=
          linear_step_of_gt_neg_minEig hH hL hHL hη0 hηL hKKT₀.lam_nonneg
            (hhardI.2 x₀ lam₀ hx₀ hKKT₀)
        refine ⟨γ, hγ_pos, fun {seq} hseq0 hstep {xStar} hxStar hlim {ε} hε ↦ ?_⟩
        obtain ⟨lamStar, ⟨hKKT, _⟩, _⟩ :=
          (isTrsGlobalMin_iff_existsUnique_kkt hH c xStar).mp hxStar
        have hlam_eq : lamStar = lam₀ :=
          isTrsGlobalMin_unique_lam hH hxStar hKKT hx₀ hKKT₀
        have hKKT' : IsTrsKKT H c xStar lam₀ := hlam_eq ▸ hKKT
        have hseq_ball : ∀ k : ℕ, seq k ∈ unitBall ι := fun k ↦
          Nat.rec hseq0 (fun n _ ↦ by rw [hstep n]; exact pgStep_mem_unitBall H c η (seq n)) k
        obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim (min ε ε₀) (lt_min hε hε₀_pos)
        refine ⟨K, fun k hk ↦ Metric.mem_closedBall.mpr ((hK k hk).le.trans (min_le_left _ _)),
          fun j hj ↦ ?_⟩
        have h1 := hlin hKKT' (seq j) (hseq_ball j)
          ((dist_eq_norm (seq j) xStar ▸ (hK j hj).le).trans (min_le_right _ _))
        rwa [← hstep j] at h1
      · obtain ⟨γ, hγ_pos, hlin⟩ :=
          linear_step_of_isHardCaseII hH hL hHL hη0 hηL hhardII
        refine ⟨γ, hγ_pos, fun {seq} hseq0 hstep {xStar} hxStar hlim {ε} hε ↦ ?_⟩
        obtain ⟨ε₀, hε₀_pos, hlin_x⟩ := hlin hxStar
        have hseq_ball : ∀ k : ℕ, seq k ∈ unitBall ι := fun k ↦
          Nat.rec hseq0 (fun n _ ↦ by rw [hstep n]; exact pgStep_mem_unitBall H c η (seq n)) k
        obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim (min ε ε₀) (lt_min hε hε₀_pos)
        refine ⟨K₀ + 1, fun k hk ↦ Metric.mem_closedBall.mpr
          ((hK₀ k (by omega)).le.trans (min_le_left _ _)), fun j hj ↦ ?_⟩
        exact hlin_x seq K₀ (fun m _ ↦ hstep m) (fun m hm ↦ ⟨hseq_ball m,
          (dist_eq_norm (seq m) xStar ▸ (hK₀ m hm).le).trans (min_le_right _ _)⟩) j hj
    obtain ⟨γ, hγ_pos, hex_K⟩ := hex_lin
    let γ' := min (1 / 2) γ
    have hγ'_pos : 0 < γ' := lt_min (by norm_num) hγ_pos
    have hγ'_le : γ' ≤ 1 / 2 := min_le_left _ _
    let M : ℝ := Real.sqrt ((1 - γ') / γ')
    have hM_pos : 0 < M := Real.sqrt_pos.mpr (div_pos (by linarith) hγ'_pos)
    have hM_sq : M ^ 2 = (1 - γ') / γ' := Real.sq_sqrt (div_nonneg (by linarith) hγ'_pos.le)
    have hratio : M ^ 2 / (M ^ 2 + 1) = 1 - γ' := by
      rw [hM_sq]; field_simp [hγ'_pos.ne']; ring
    refine ⟨M, hM_pos, fun {seq} hseq0 hstep {xStar} hxStar hlim {ε} hε ↦ ?_⟩
    have hopt_eq : trsOptVal H c = trsObj H c xStar :=
      le_antisymm (csInf_le hbdd ⟨xStar, hxStar.1, rfl⟩)
        (le_csInf ⟨trsObj H c xStar, ⟨xStar, hxStar.1, rfl⟩⟩ fun _ ⟨y, hy, hyeq⟩ ↦
          hyeq ▸ hxStar.2 y hy)
    have hseq_ball : ∀ k : ℕ, seq k ∈ unitBall ι := fun k ↦
      Nat.rec hseq0 (fun n _ ↦ by rw [hstep n]; exact pgStep_mem_unitBall H c η (seq n)) k
    let Δ : ℕ → ℝ := fun k ↦ trsObj H c (seq k) - trsOptVal H c
    have hΔ_nn : ∀ k : ℕ, 0 ≤ Δ k := fun k ↦ by
      dsimp [Δ]; rw [hopt_eq]; linarith [hxStar.2 (seq k) (hseq_ball k)]
    obtain ⟨K, hball_K, hrec_lin⟩ := hex_K hseq0 hstep hxStar hlim hε
    refine ⟨K, hball_K, fun hill' ↦ (hill hill').elim, fun _ k hk ↦ ?_⟩
    have hlin_pow := Optimization.linear_descent_le_pow (fun j _ ↦ hΔ_nn j)
      (fun j hj ↦ by
        have h1 := hrec_lin j hj
        rw [← hopt_eq] at h1
        exact (mul_le_mul_of_nonneg_right (min_le_right (1 / 2) γ) (hΔ_nn j)).trans h1) hk
    change Δ k ≤ _
    rwa [hratio]

/-- Counterexample refuting the unshifted exponent `k` printed at `TRS_Solving_0711.tex:229`:
for `H = (1)`, `c = 0`, `L = 1`, `η = 1 / 2`, and `x⁰ = 1`, all hypotheses of Lemma 2.2 hold
(`IsWellCase H c` holds, `seq k = 2⁻ᵏ → 0`, and `0` is a global minimizer), yet for every `M > 0`
and every `K > 0`, at `k = K` we have `f(x^K) - f* = (1 / 2) * 4⁻ᴷ > 0`, whereas
`(M² / (M² + 1))^K (f(x^K) - f*) < f(x^K) - f*`. -/
theorem jiang_li_local_convergence_rate_raw_exponent_false :
    let H : Matrix (Fin 1) (Fin 1) ℝ := !![1]
    let c : Fin 1 → ℝ := ![0]
    let L : ℝ := 1
    let η : ℝ := 1 / 2
    let seq := pgSeq H c η (WithLp.toLp 2 ![1])
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    H.IsHermitian ∧ 0 < L ∧ opNormMat H ≤ L ∧ 0 < η ∧ η < 2 / L ∧
      seq 0 ∈ unitBall (Fin 1) ∧ (∀ k : ℕ, seq (k + 1) = pgStep H c η (seq k)) ∧
      IsTrsGlobalMin H c xStar ∧ Tendsto seq atTop (𝓝 xStar) ∧ IsWellCase H c ∧
      ∀ M : ℝ, 0 < M → ∀ K : ℕ, 0 < K →
        ¬ (trsObj H c (seq K) - trsOptVal H c ≤
            (M ^ 2 / (M ^ 2 + 1)) ^ K * (trsObj H c (seq K) - trsOptVal H c)) := by
  intro H c L η seq xStar
  have hH : H.IsHermitian := by
    ext i j; fin_cases i; fin_cases j; simp [H]
  have hop : opNormMat H ≤ L := by
    rw [opNormMat_def, Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num [L]) fun x ↦ ?_
    change ‖(EuclideanSpace.equiv (Fin 1) ℝ).symm (H.mulVec x.ofLp)‖ ≤ L * ‖x‖
    have hmul : (EuclideanSpace.equiv (Fin 1) ℝ).symm (H.mulVec x.ofLp) = x := by
      ext i; fin_cases i; simp [H, dotProduct]
    rw [hmul, show L = 1 by rfl, one_mul]
  have hx₀_mem : seq 0 ∈ unitBall (Fin 1) := by
    rw [mem_unitBall_iff]
    have hsq : ‖seq 0‖ ^ 2 ≤ 1 := by
      rw [norm_euclidean_sq]
      simp [seq, dotProduct]
    nlinarith [norm_nonneg (seq 0)]
  have hxStar_mem : xStar ∈ unitBall (Fin 1) := by
    rw [mem_unitBall_iff, norm_zero]; exact zero_le_one
  have hxStar_gmin : IsTrsGlobalMin H c xStar := by
    refine ⟨hxStar_mem, fun y _ ↦ ?_⟩
    rw [trsObj_def, trsObj_def]
    simp [xStar, H, c, dotProduct, mulVec]
    nlinarith [sq_nonneg (y.ofLp 0)]
  have hopt : trsOptVal H c = 0 := by
    rw [trsOptVal_def]
    refine le_antisymm ?_ ?_
    · refine csInf_le ⟨0, ?_⟩ ⟨0, hxStar_mem, by simp [trsObj_def, H, c]⟩
      rintro _ ⟨y, _, rfl⟩
      rw [trsObj_def]
      simp [H, c, dotProduct, mulVec]
      nlinarith [sq_nonneg (y.ofLp 0)]
    · refine le_csInf ⟨0, ⟨0, hxStar_mem, by simp [trsObj_def, H, c]⟩⟩ ?_
      rintro _ ⟨y, _, rfl⟩
      rw [trsObj_def]
      simp [H, c, dotProduct, mulVec]
      nlinarith [sq_nonneg (y.ofLp 0)]
  have hseq_eq : ∀ k : ℕ, seq k = WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k] := by
    intro k
    induction k with
    | zero => simp [seq]
    | succ k ih =>
      rw [show seq (k + 1) = pgStep H c η (seq k) from rfl, ih]
      have hstep : WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k] -
          η • trsGrad H c (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ k]) =
          WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)] := by
        ext i; fin_cases i
        simp [trsGrad_apply, H, c, η, mulVec, dotProduct, pow_succ]
        ring
      have hmem : WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)] ∈ unitBall (Fin 1) := by
        rw [mem_unitBall_iff]
        have hpow_le : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hpow_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
        have hsq : ‖(WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)] :
            EuclideanSpace ℝ (Fin 1))‖ ^ 2 ≤ 1 := by
          rw [norm_euclidean_sq]
          simp only [dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero]
          nlinarith
        nlinarith [norm_nonneg (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)] :
          EuclideanSpace ℝ (Fin 1))]
      have hproj : Optimization.metricProj (unitBall (Fin 1))
          (WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)]) =
          WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)] := by
        let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![(1 / 2 : ℝ) ^ (k + 1)]
        have h1 := Optimization.inner_sub_metricProj_le_zero
          (nonempty_unitBall (Fin 1)) (isCompact_unitBall (Fin 1)).isClosed
          (convex_unitBall (Fin 1)) y hmem
        rw [real_inner_self_eq_norm_sq] at h1
        have hnorm0 : ‖y - Optimization.metricProj (unitBall (Fin 1)) y‖ = 0 := by
          nlinarith [norm_nonneg (y - Optimization.metricProj (unitBall (Fin 1)) y)]
        exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
      rw [pgStep_def, hstep, hproj]
  have hlim : Tendsto seq atTop (𝓝 xStar) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hpi : Tendsto (fun k : ℕ ↦ (seq k).ofLp) atTop (𝓝 xStar.ofLp) := by
      rw [tendsto_pi_nhds]
      intro i
      fin_cases i
      simpa [xStar, hseq_eq] using hpow0
    exact ((EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.tendsto _).comp hpi
  have hminEig : minEig H = 1 := by
    have hpsd : (H + (-1 : ℝ) • 1).PosSemidef := by
      have hzero : H + (-1 : ℝ) • 1 = 0 := by ext a b; fin_cases a; fin_cases b; simp [H]
      rw [hzero]; exact Matrix.PosSemidef.zero
    have hge : 1 ≤ minEig H := by
      linarith [(shifted_posSemidef_iff_ge_neg_minEig hH (-1)).mp hpsd]
    have hle : minEig H ≤ 1 :=
      (minEig_le_eigenvalues hH 0).trans
        ((abs_le.mp (eigenvalues_abs_le_opNormMat hH 0)).2.trans hop)
    exact le_antisymm hle hge
  have hwell : IsWellCase H c := by
    refine Or.inr (Or.inl ⟨⟨0, by ext i; fin_cases i; simp [c]⟩, ?_⟩)
    intro x lam _ hKKT
    rw [hminEig]
    linarith [((isTrsKKT_iff H c x lam).mp hKKT).1]
  refine ⟨hH, by norm_num [L], hop, by norm_num [η], by norm_num [L, η],
    hx₀_mem, fun _ ↦ rfl, hxStar_gmin, hlim, hwell, ?_⟩
  intro M hM K hK
  have hvalK : trsObj H c (seq K) = (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ K) ^ 2 := by
    rw [hseq_eq K, trsObj_def]
    simp [H, c, dotProduct, mulVec]
    ring
  have hgap_pos : 0 < trsObj H c (seq K) - trsOptVal H c := by
    rw [hvalK, hopt, sub_zero]
    positivity
  have hlt1 : (M ^ 2 / (M ^ 2 + 1)) ^ K < 1 := by
    refine pow_lt_one₀ (by positivity) ?_ hK.ne'
    rw [div_lt_one (by positivity)]
    linarith
  nlinarith

end JiangLiLocalRate

end Papers.arxiv_2207_05597
