/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiru Li, Yong Xia, Zi Xu, "Simultaneous
   perturbation stochastic approximation: towards one-measurement per iteration",
   arXiv:2203.03075v1, https://arxiv.org/abs/2203.03075. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2203_03075.Algorithm

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TaylorIntegral
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# SPSA1-A Gradient-Bias Bounds and Asymptotic Cubic Bias Limit

Deterministic third-order Fréchet Taylor expansion of the simultaneous perturbation smoothed
gradient `spsaDetGradAvg f c x`, the almost-sure `O(c_k^2)` bias estimate for `spsaBias`, and
the exact rescaled cubic bias limit used in the asymptotic normality analysis of SPSA1-A from
Shiru Li, Yong Xia, and Zi Xu, *Simultaneous perturbation stochastic approximation: towards
one-measurement per iteration* (arXiv:2203.03075v1).

## Main declarations

* `Papers.arxiv_2203_03075.spsaDetGradAvg_sub_gradient_eq_cubic_integral`: exact third-order
  integral remainder formula for `spsaDetGradAvg f c x - gradient f x` on `Metric.ball x₀ r`.
* `Papers.arxiv_2203_03075.norm_spsaDetGradAvg_sub_gradient_le`: deterministic `O(c^2)` bias
  bound `‖spsaDetGradAvg f c x - gradient f x‖ ≤ (M₃ * (Real.sqrt n) ^ 4 / 6) * c ^ 2`.
* `Papers.arxiv_2203_03075.spsaCubicBiasLimit`,
  `Papers.arxiv_2203_03075.tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad`: asymptotic cubic bias
  vector and convergence of `(c_k^2)⁻¹ • (spsaDetGradAvg f (c_k) (x_k) - gradient f (x_k))`.
* `Papers.arxiv_2203_03075.spsaBias_norm_le_ae`, `Papers.arxiv_2203_03075.spsaBias_bigO_sq`,
  `Papers.arxiv_2203_03075.spsaBias_bigO_sq_of_coord_bound`,
  `Papers.arxiv_2203_03075.tendsto_spsaBias_zero`,
  `Papers.arxiv_2203_03075.tendsto_inv_sq_smul_spsaBias_ae`: almost-sure quadratic bias decay
  and rescaled cubic bias convergence for SPSA1-A.

## Source correspondence

* `SPSA1-A-arxiv.tex` (arXiv:2203.03075v1):
  -  (L282–291, Appendix B proof L577–588): `norm_spsaDetGradAvg_sub_gradient_le`,
    `norm_iteratedFDeriv_three_le_of_coord_bound`, `spsaBias_norm_le_ae`, `spsaBias_bigO_sq`,
    `spsaBias_bigO_sq_of_coord_bound`, `tendsto_spsaBias_zero`.
  -  cubic bias term (L359–362, Appendix D proof L666–672): `spsaCubicBiasLimit`,
    `tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad`, `tendsto_inv_sq_smul_spsaBias_ae`.

## Formalization Notes

None in Lemma 2 or the cubic bias limit calculation (note L671 omits outer parentheses after
`-ac^2 / 6` in display formatting, whereas L361 states `-ac^2 / 6 [...]` with parentheses).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Asymptotics
open scoped BigOperators NNReal ENNReal Topology MeasureTheory ProbabilityTheory InnerProductSpace

namespace Papers.arxiv_2203_03075

/-! ### 1. First-Order Sign-Cube Cancellation and Trilinear Coordinate Expansion -/

private lemma fderiv_toLp_eq_dotProduct {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (d : Fin n → ℝ) :
    fderiv ℝ f x (WithLp.toLp 2 d) = (gradient f x).ofLp ⬝ᵥ d := by
  rw [← inner_gradient_left, PiLp.inner_apply]; simp [dotProduct, mul_comm]

private lemma avg_signVectors_fderiv_smul {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
      (fderiv ℝ f x (WithLp.toLp 2 d)) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
        gradient f x := by
  have hcongr : ∑ d ∈ signVectors n,
      (fderiv ℝ f x (WithLp.toLp 2 d)) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      ∑ d ∈ signVectors n,
        ((gradient f x).ofLp ⬝ᵥ d) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [fderiv_toLp_eq_dotProduct]
  rw [hcongr, sum_signVectors_dot_smul, inv_smul_smul₀ (by positivity)]

private lemma iteratedFDeriv_three_apply_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (z : E) (m : Fin 3 → E) :
    iteratedFDeriv ℝ 3 f z m = fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (m 0) (m 1) (m 2) := by
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl

private lemma euclidean_sum_apply {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (∑ i ∈ s, g i) j = ∑ i ∈ s, g i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

private lemma euclidean_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j; rw [euclidean_sum_apply]; simp [PiLp.single_apply]

private lemma sum_abs_coord_le_sqrt_mul_norm {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, |v i| ≤ Real.sqrt n * ‖v‖ := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin n))
    (fun _ ↦ (1 : ℝ)) (fun i ↦ |v i|)
  rw [EuclideanSpace.norm_eq]; simpa [Real.norm_eq_abs, sq_abs] using hcs

private lemma trilinear_apply_eq_sum_single {n : ℕ}
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ]
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (u v w : EuclideanSpace ℝ (Fin n)) :
    D u v w = ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
      D (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single m 1) *
        u i * v j * w m := by
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ EuclideanSpace.single i 1
  have hu : ∀ j m : Fin n, D u (e j) (e m) = ∑ i : Fin n, u i * D (e i) (e j) (e m) :=
    fun j m ↦ by
      let L1 : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ]
          (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
        ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (e j)
      let L2 : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e m)
      change (L2.comp L1) (D u) = _
      conv_lhs => rw [euclidean_eq_sum_single u]
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, map_smul, smul_eq_mul]; rfl
  have hv : ∀ m : Fin n, D u v (e m) = ∑ j : Fin n, v j * D u (e j) (e m) := fun m ↦ by
    let L : (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e m)
    change L (D u v) = _
    conv_lhs => rw [euclidean_eq_sum_single v]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, map_smul, smul_eq_mul]; rfl
  have hw : D u v w = ∑ m : Fin n, w m * D u v (e m) := by
    conv_lhs => rw [euclidean_eq_sum_single w]
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul]
  rw [hw]; simp_rw [hv, Finset.mul_sum, hu, Finset.mul_sum]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Operator-norm bound on `iteratedFDeriv ℝ 3 f z` from element-wise bounds on third partial
derivatives `|D³f(z)(e_i, e_j, e_m)| ≤ α₂`. -/
theorem norm_iteratedFDeriv_three_le_of_coord_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n)} {α₂ : ℝ} (hα₂ : 0 ≤ α₂)
    (hcoord : ∀ i j m : Fin n,
      |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) (EuclideanSpace.single m 1)| ≤ α₂) :
    ‖iteratedFDeriv ℝ 3 f z‖ ≤ α₂ * (Real.sqrt n) ^ 3 := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [Real.norm_eq_abs, iteratedFDeriv_three_apply_eq, trilinear_apply_eq_sum_single]
  calc |∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) *
          m 0 i * m 1 j * m 2 k|
      ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, α₂ * |m 0 i| * |m 1 j| * |m 2 k| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_mul, abs_mul]; have h1 := hcoord i j k; gcongr
    _ = α₂ * (∑ i : Fin n, |m 0 i|) * (∑ j : Fin n, |m 1 j|) * (∑ k : Fin n, |m 2 k|) := by
        have hk : ∀ i j : Fin n, (∑ k : Fin n, α₂ * |m 0 i| * |m 1 j| * |m 2 k|) =
            (α₂ * |m 0 i| * |m 1 j|) * ∑ k : Fin n, |m 2 k| := fun _ _ ↦
          (Finset.mul_sum _ _ _).symm
        simp_rw [hk, ← Finset.sum_mul]
        have hj : ∀ i : Fin n, (∑ j : Fin n, α₂ * |m 0 i| * |m 1 j|) =
            (α₂ * |m 0 i|) * ∑ j : Fin n, |m 1 j| := fun _ ↦ (Finset.mul_sum _ _ _).symm
        simp_rw [hj, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ α₂ * (Real.sqrt n * ‖m 0‖) * (Real.sqrt n * ‖m 1‖) * (Real.sqrt n * ‖m 2‖) := by
        have h0 := sum_abs_coord_le_sqrt_mul_norm (m 0)
        have h1 := sum_abs_coord_le_sqrt_mul_norm (m 1)
        have h2 := sum_abs_coord_le_sqrt_mul_norm (m 2)
        have hs0 : 0 ≤ ∑ i : Fin n, |m 0 i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hs1 : 0 ≤ ∑ j : Fin n, |m 1 j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        have hs2 : 0 ≤ ∑ k : Fin n, |m 2 k| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        gcongr
    _ = α₂ * (Real.sqrt n) ^ 3 * ∏ r : Fin 3, ‖m r‖ := by rw [Fin.prod_univ_three]; ring

/-! ### 2. Deterministic Cubic Taylor Expansion and `O(c^2)` Bias Bound -/

private noncomputable def cubicRayInt {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (s : ℝ) (d : Fin n → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1,
    (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + (t * s) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d)

private lemma integral_one_sub_sq : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 = 1 / 3 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s - s ^ 2 + s ^ 3 / 3) ((1 - t) ^ 2) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      convert hasDerivAt_pow 2 t using 1; ring
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
    convert (h1.sub h2).add h3 using 1; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) ^ 2).intervalIntegrable 0 1)]
  norm_num

private lemma mem_ball_add_mul_smul_signVec {n : ℕ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    {r c s : ℝ} {d : Fin n → ℝ} (hd : d ∈ signVectors n) (hs : |s| ≤ 1)
    (hx : dist x x₀ + |c| * Real.sqrt n < r) :
    x + (s * c) • WithLp.toLp 2 d ∈ Metric.ball x₀ r := by
  rw [Metric.mem_ball, dist_eq_norm, add_sub_right_comm]
  calc ‖(x - x₀) + (s * c) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖
      ≤ ‖x - x₀‖ + ‖(s * c) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖ := norm_add_le _ _
    _ = dist x x₀ + |s| * (|c| * Real.sqrt n) := by
        rw [← dist_eq_norm, norm_smul, Real.norm_eq_abs, abs_mul, norm_toLp_signVectors hd,
          mul_assoc]
    _ ≤ dist x x₀ + 1 * (|c| * Real.sqrt n) := by gcongr
    _ < r := by simpa only [one_mul] using hx

private lemma ray_taylor_three_eval {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x v : EuclideanSpace ℝ (Fin n)} (s : ℝ)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (x + (t * s) • v)) :
    f (x + s • v) =
      f x + s * fderiv ℝ f x v + (s ^ 2 / 2) * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) +
        (s ^ 3 / 2) * ∫ t in (0 : ℝ)..1,
          (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + (t * s) • v) (fun _ ↦ v) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 2) (f := f) (x := x) (y := s • v)
    (fun t ht ↦ by simpa only [mul_smul] using (hf t ht).of_le (by norm_num))
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.factorial_zero,
    Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, smul_eq_mul] at hT
  have h1 : fderiv ℝ f x (s • v) = s * fderiv ℝ f x v := by simp
  have h2 : iteratedFDeriv ℝ 2 f x (fun _ : Fin 2 ↦ s • v) =
      s ^ 2 * iteratedFDeriv ℝ 2 f x (fun _ ↦ v) := by
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ 2 f x).map_smul_univ (fun _ : Fin 2 ↦ s) (fun _ ↦ v)
  have h3 : (∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + t • s • v) (fun _ : Fin 3 ↦ s • v)) =
      s ^ 3 * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + (t * s) • v) (fun _ ↦ v) := by
    have hcongr : ∀ t : ℝ,
        (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + t • s • v) (fun _ : Fin 3 ↦ s • v) =
          s ^ 3 * ((1 - t) ^ 2 * iteratedFDeriv ℝ 3 f (x + (t * s) • v) (fun _ ↦ v)) := fun t ↦ by
      have hm : iteratedFDeriv ℝ 3 f (x + (t * s) • v) (fun _ : Fin 3 ↦ s • v) =
          s ^ 3 * iteratedFDeriv ℝ 3 f (x + (t * s) • v) (fun _ ↦ v) := by
        simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
          (iteratedFDeriv ℝ 3 f (x + (t * s) • v)).map_smul_univ (fun _ : Fin 3 ↦ s) (fun _ ↦ v)
      rw [← mul_smul, hm]; ring
    simp_rw [hcongr, intervalIntegral.integral_const_mul]
  rw [h1, h2, h3] at hT; linarith

private lemma central_diff_eq_fderiv_add_cubicRayInt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} {d : Fin n → ℝ}
    (hc : c ≠ 0)
    (hf_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (x + (t * c) • WithLp.toLp 2 d))
    (hf_neg : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 3 f (x + (t * (-c)) • WithLp.toLp 2 d)) :
    (f (x + c • WithLp.toLp 2 d) - f (x - c • WithLp.toLp 2 d)) / (2 * c) =
      fderiv ℝ f x (WithLp.toLp 2 d) +
        (c ^ 2 / 4) * (cubicRayInt f x c d + cubicRayInt f x (-c) d) := by
  have hpos := ray_taylor_three_eval c hf_pos
  have hneg := ray_taylor_three_eval (-c) hf_neg
  rw [neg_smul, ← sub_eq_add_neg] at hneg
  have hdiff : f (x + c • WithLp.toLp 2 d) - f (x - c • WithLp.toLp 2 d) =
      2 * c * fderiv ℝ f x (WithLp.toLp 2 d) +
        (c ^ 3 / 2) * (cubicRayInt f x c d + cubicRayInt f x (-c) d) := by
    dsimp only [cubicRayInt]; linarith
  rw [hdiff]; field_simp [hc]; ring

private lemma cubicRayInt_neg_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (c : ℝ) (d : Fin n → ℝ) :
    cubicRayInt f x (-c) d =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 *
          iteratedFDeriv ℝ 3 f (x - (t * c) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d) :=
  intervalIntegral.integral_congr fun t _ ↦ by rw [mul_neg, neg_smul, ← sub_eq_add_neg]

private lemma spsaDetGradAvg_sub_gradient_eq_cubicRayInt {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r c : ℝ}
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ r)) (hc : c ≠ 0)
    (hx : dist x x₀ + |c| * Real.sqrt n < r) :
    spsaDetGradAvg f c x - gradient f x =
      (c ^ 2 / (4 * 2 ^ n)) • ∑ d ∈ signVectors n,
        (cubicRayInt f x c d + cubicRayInt f x (-c) d) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) := by
  have hsum : ∑ d ∈ signVectors n,
      ((f (x + c • WithLp.toLp 2 d) - f (x - c • WithLp.toLp 2 d)) / (2 * c)) •
        (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      (∑ d ∈ signVectors n,
        (fderiv ℝ f x (WithLp.toLp 2 d)) • (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) +
      (c ^ 2 / 4) • ∑ d ∈ signVectors n,
        (cubicRayInt f x c d + cubicRayInt f x (-c) d) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hpos : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 3 f (x + (t * c) • WithLp.toLp 2 d) := fun t ht ↦
      hf.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_add_mul_smul_signVec hd (by rw [abs_of_nonneg ht.1]; exact ht.2) hx))
    have hneg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ 3 f (x + (t * (-c)) • WithLp.toLp 2 d) := fun t ht ↦
      hf.contDiffAt (Metric.isOpen_ball.mem_nhds
        (mem_ball_add_mul_smul_signVec hd (by rw [abs_of_nonneg ht.1]; exact ht.2)
          (by simpa [abs_neg] using hx)))
    rw [central_diff_eq_fderiv_add_cubicRayInt hc hpos hneg, add_smul, mul_smul]
  rw [spsaDetGradAvg_def, hsum, smul_add, avg_signVectors_fderiv_smul, add_sub_cancel_left,
    smul_smul]
  congr 1; ring

/-- Exact deterministic third-order integral representation of the SPSA smoothed-gradient bias
`spsaDetGradAvg f c x - gradient f x` on `Metric.ball x₀ r`. -/
theorem spsaDetGradAvg_sub_gradient_eq_cubic_integral {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r c : ℝ}
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ r)) (hc : c ≠ 0)
    (hx : dist x x₀ + |c| * Real.sqrt n < r) :
    spsaDetGradAvg f c x - gradient f x =
      (c ^ 2 / (4 * 2 ^ n)) • ∑ d ∈ signVectors n,
        (((∫ t in (0 : ℝ)..1,
            (1 - t) ^ 2 *
              iteratedFDeriv ℝ 3 f (x + (t * c) • WithLp.toLp 2 d)
                (fun _ ↦ WithLp.toLp 2 d)) +
          (∫ t in (0 : ℝ)..1,
            (1 - t) ^ 2 *
              iteratedFDeriv ℝ 3 f (x - (t * c) • WithLp.toLp 2 d)
                (fun _ ↦ WithLp.toLp 2 d))) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) := by
  rw [spsaDetGradAvg_sub_gradient_eq_cubicRayInt hf hc hx]
  congr 1
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [cubicRayInt_neg_eq]; rfl

private lemma abs_cubicRayInt_le {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x₀ x : EuclideanSpace ℝ (Fin n)} {r M₃ s : ℝ} {d : Fin n → ℝ}
    (hd : d ∈ signVectors n) (hf_bdd : ∀ z ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃)
    (hs_rad : dist x x₀ + |s| * Real.sqrt n < r) :
    |cubicRayInt f x s d| ≤ (1 / 3 : ℝ) * (M₃ * (Real.sqrt n) ^ 3) := by
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 *
          iteratedFDeriv ℝ 3 f (x + (t * s) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d)‖ ≤
        (1 - t) ^ 2 * (M₃ * (Real.sqrt n) ^ 3) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (1 - t))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (1 - t))
    have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht.1.le]; exact ht.2
    have hmem := mem_ball_add_mul_smul_signVec hd ht1 hs_rad
    calc |iteratedFDeriv ℝ 3 f (x + (t * s) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d)|
        = ‖iteratedFDeriv ℝ 3 f (x + (t * s) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 3 f (x + (t * s) • WithLp.toLp 2 d)‖ *
            ∏ _i : Fin 3, ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖ :=
          (iteratedFDeriv ℝ 3 f _).le_opNorm _
      _ ≤ M₃ * (Real.sqrt n) ^ 3 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_toLp_signVectors hd]
          exact mul_le_mul_of_nonneg_right (hf_bdd _ hmem) (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all volume hpt)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) ^ 2 * (M₃ * (Real.sqrt n) ^ 3)).intervalIntegrable 0 1)
  rw [Real.norm_eq_abs, intervalIntegral.integral_mul_const, integral_one_sub_sq] at hle
  exact hle

/-- Deterministic `O(c^2)` gradient-bias bound on `Metric.ball x₀ r`:
whenever `f` is `C³` on `Metric.ball x₀ r` with `‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃` and
`dist x x₀ + |c| * √n < r`, `‖spsaDetGradAvg f c x - gradient f x‖ ≤ (M₃ * (√n)^4 / 6) * c^2`. -/
theorem norm_spsaDetGradAvg_sub_gradient_le {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)} {r M₃ c : ℝ}
    (hf : ContDiffOn ℝ 3 f (Metric.ball x₀ r))
    (hf_bdd : ∀ z ∈ Metric.ball x₀ r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃)
    (hc : c ≠ 0) (hx : dist x x₀ + |c| * Real.sqrt n < r) :
    ‖spsaDetGradAvg f c x - gradient f x‖ ≤
      (M₃ * (Real.sqrt n) ^ 4 / 6) * c ^ 2 := by
  have hx_mem : x ∈ Metric.ball x₀ r :=
    Metric.mem_ball.mpr (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hx)
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg _).trans (hf_bdd x hx_mem)
  rw [spsaDetGradAvg_sub_gradient_eq_cubicRayInt hf hc hx, norm_smul,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ c ^ 2 / (4 * 2 ^ n))]
  have hsum_le : ‖∑ d ∈ signVectors n,
      (cubicRayInt f x c d + cubicRayInt f x (-c) d) •
        (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖ ≤
      (2 ^ n : ℝ) * ((2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 4) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ signVectors n,
          ‖(cubicRayInt f x c d + cubicRayInt f x (-c) d) •
            (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖
        ≤ ∑ _d ∈ signVectors n, ((2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 4) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, norm_toLp_signVectors hd]
          have h1 := abs_cubicRayInt_le hd hf_bdd hx
          have h2 := abs_cubicRayInt_le (s := -c) hd hf_bdd (by simpa [abs_neg] using hx)
          have habs : |cubicRayInt f x c d + cubicRayInt f x (-c) d| ≤
              (2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 3 := (abs_add_le _ _).trans (by linarith)
          calc |cubicRayInt f x c d + cubicRayInt f x (-c) d| * Real.sqrt n
              ≤ ((2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 3) * Real.sqrt n :=
                mul_le_mul_of_nonneg_right habs (Real.sqrt_nonneg n)
            _ = (2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 4 := by ring
      _ = (2 ^ n : ℝ) * ((2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 4) := by
          rw [Finset.sum_const, card_signVectors, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  calc (c ^ 2 / (4 * 2 ^ n)) * ‖∑ d ∈ signVectors n,
        (cubicRayInt f x c d + cubicRayInt f x (-c) d) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖
      ≤ (c ^ 2 / (4 * 2 ^ n)) * ((2 ^ n : ℝ) * ((2 / 3 : ℝ) * M₃ * (Real.sqrt n) ^ 4)) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (M₃ * (Real.sqrt n) ^ 4 / 6) * c ^ 2 := by
        have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
        field_simp [h2n]; ring

/-- Centered-ball specialization of `norm_spsaDetGradAvg_sub_gradient_le` at `x₀ = x`. -/
theorem norm_spsaDetGradAvg_sub_gradient_le_ball_self {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r M₃ c : ℝ}
    (hf : ContDiffOn ℝ 3 f (Metric.ball x r))
    (hf_bdd : ∀ z ∈ Metric.ball x r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃)
    (hc : c ≠ 0) (hcr : |c| * Real.sqrt n < r) :
    ‖spsaDetGradAvg f c x - gradient f x‖ ≤
      (M₃ * (Real.sqrt n) ^ 4 / 6) * c ^ 2 :=
  norm_spsaDetGradAvg_sub_gradient_le hf hf_bdd hc (by simpa using hcr)

/-! ### 3. Asymptotic Cubic Bias Limit (`spsaCubicBiasLimit`) -/

/-- Asymptotic cubic bias vector of SPSA / SPSA1-A at `xStar`, whose `l`-th coordinate equals
`(1 / 6) * (D³f(xStar)(e_l, e_l, e_l) + 3 ∑_{i ≠ l} D³f(xStar)(e_i, e_i, e_l))`. -/
@[expose] noncomputable def spsaCubicBiasLimit {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun l ↦
    (1 / 6 : ℝ) *
      (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
          (EuclideanSpace.single l 1) (EuclideanSpace.single l 1)
          (EuclideanSpace.single l 1) +
        3 * ∑ i ∈ Finset.univ.erase l,
          fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
            (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
            (EuclideanSpace.single l 1))

/-- Definitional formula for `spsaCubicBiasLimit`. -/
lemma spsaCubicBiasLimit_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    spsaCubicBiasLimit f xStar =
      WithLp.toLp 2 fun l ↦
        (1 / 6 : ℝ) *
          (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
              (EuclideanSpace.single l 1) (EuclideanSpace.single l 1)
              (EuclideanSpace.single l 1) +
            3 * ∑ i ∈ Finset.univ.erase l,
              fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
                (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
                (EuclideanSpace.single l 1)) :=
  rfl

/-- Coordinatewise formula for `spsaCubicBiasLimit`. -/
@[simp] lemma spsaCubicBiasLimit_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    spsaCubicBiasLimit f xStar l =
      (1 / 6 : ℝ) *
        (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
            (EuclideanSpace.single l 1) (EuclideanSpace.single l 1)
            (EuclideanSpace.single l 1) +
          3 * ∑ i ∈ Finset.univ.erase l,
            fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
              (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
              (EuclideanSpace.single l 1)) :=
  rfl

private lemma fderiv_three_swap_01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x v u w := by
  have hf1 : ContDiffAt ℝ 2 (fderiv ℝ f) x := hf.fderiv_right (m := 2) (by norm_num)
  exact congrFun (congrArg DFunLike.coe ((hf1.isSymmSndFDerivAt (by simp)).eq u v)) w

private lemma fderiv_three_swap_12 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 3 f x) (u v w : E) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u v w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u w v := by
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ f)) x :=
    ((hf.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun y ↦ fderiv ℝ (fderiv ℝ f) y v w) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fderiv ℝ f) y w v := by
    filter_upwards [hf.eventually (by simp)] with y hy
    exact ((hy.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 3)).isSymmSndFDerivAt (by simp)).eq v w
  rw [← TauCeti.fderiv_clm_apply_const_apply₂ hd2 v w u,
    ← TauCeti.fderiv_clm_apply_const_apply₂ hd2 w v u, hev.fderiv_eq]

/-- Sign-cube fourth-moment contraction of the symmetric third Fréchet derivative at `xStar`
equals `spsaCubicBiasLimit f xStar`. -/
theorem sixth_avg_signVectors_iteratedFDeriv_three_eq {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 3 f xStar) :
    (1 / 6 : ℝ) • ((2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
      (iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)) •
        (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) =
      spsaCubicBiasLimit f xStar := by
  let T : Fin n → Fin n → Fin n → ℝ := fun i j m ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ f)) xStar
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single m 1)
  ext l
  rw [spsaCubicBiasLimit_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    euclidean_sum_apply]
  have hsum_l : (∑ d ∈ signVectors n,
      ((iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)) •
        (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) l) =
      ∑ d ∈ signVectors n, d l * (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
        T i j m * d i * d j * d m) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.toLp_apply, iteratedFDeriv_three_apply_eq,
      trilinear_apply_eq_sum_single]
    change (∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n, T i j m * d i * d j * d m) * d l = _
    ring
  rw [hsum_l, sum_signVectors_mul_tensor3 T l, inv_mul_cancel_left₀ (by positivity)]
  congr 1; rw [Finset.mul_sum]
  refine congrArg (T l l l + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have h1 : T l i i = T i l i := fderiv_three_swap_01 hf _ _ _
  have h2 : T i l i = T i i l := fderiv_three_swap_12 hf _ _ _
  linarith

private lemma tendsto_cubicRayInt {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {x : ℕ → EuclideanSpace ℝ (Fin n)} {s : ℕ → ℝ}
    {d : Fin n → ℝ} (hd : d ∈ signVectors n) (hf : ContDiffAt ℝ 3 f xStar)
    (hx : Tendsto x atTop (𝓝 xStar)) (hs : Tendsto s atTop (𝓝 0)) :
    Tendsto (fun k ↦ cubicRayInt f (x k) (s k) d) atTop
      (𝓝 ((1 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d))) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hf_ball : ContDiffOn ℝ 3 f (Metric.ball xStar r) := hU_cd.mono hr_sub
  have hcont3 : ContinuousAt (iteratedFDeriv ℝ 3 f) xStar :=
    (hf.iteratedFDeriv_right (i := 3) (m := 0) (by simp)).continuousAt
  rw [Metric.tendsto_nhds]; intro ε hε
  let B : ℝ := (Real.sqrt n) ^ 3 + 1
  have hB_pos : 0 < B := by positivity
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont3 (ε / B) (div_pos hε hB_pos)
  have hδ_pos : 0 < min r δ₀ := lt_min hr_pos hδ₀_pos
  have hsum_zero : Tendsto (fun k ↦ dist (x k) xStar + |s k| * Real.sqrt n) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hx).add
      ((tendsto_zero_iff_norm_tendsto_zero.mp hs).mul_const (Real.sqrt n))
  filter_upwards [hsum_zero.eventually (gt_mem_nhds hδ_pos)] with k hk
  have hk_r : dist (x k) xStar + |s k| * Real.sqrt n < r := hk.trans_le (min_le_left _ _)
  have hk_δ₀ : dist (x k) xStar + |s k| * Real.sqrt n < δ₀ := hk.trans_le (min_le_right _ _)
  have hconst_eq : (1 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_sq]
  have hint_k : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ 2 *
        iteratedFDeriv ℝ 3 f (x k + (t * s k) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]; intro t ht
    have hmem := mem_ball_add_mul_smul_signVec hd (by rw [abs_of_nonneg ht.1]; exact ht.2) hk_r
    have hc_at : ContinuousAt (iteratedFDeriv ℝ 3 f) (x k + (t * s k) • WithLp.toLp 2 d) :=
      ((hf_ball.contDiffAt (Metric.isOpen_ball.mem_nhds hmem)).iteratedFDeriv_right
        (i := 3) (m := 0) (by simp)).continuousAt
    have hray : Continuous (fun u : ℝ ↦ x k + (u * s k) • (WithLp.toLp 2 d :
        EuclideanSpace ℝ (Fin n))) := by fun_prop
    have hcomp : ContinuousAt (fun u : ℝ ↦
        iteratedFDeriv ℝ 3 f (x k + (u * s k) • WithLp.toLp 2 d)) t :=
      ContinuousAt.comp (f := fun u : ℝ ↦ x k + (u * s k) • WithLp.toLp 2 d)
        hc_at hray.continuousAt
    exact ((by fun_prop : Continuous fun u : ℝ ↦ (1 - u) ^ 2).continuousWithinAt).mul
      (hcomp.continuousWithinAt.eval_const _)
  have hint_c : IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d))
      volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)).intervalIntegrable 0 1
  rw [cubicRayInt, dist_eq_norm, hconst_eq, ← intervalIntegral.integral_sub hint_k hint_c]
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) ^ 2 *
          iteratedFDeriv ℝ 3 f (x k + (t * s k) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d) -
        (1 - t) ^ 2 * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)‖ ≤
      (1 - t) ^ 2 * ((ε / B) * (Real.sqrt n) ^ 3) := fun t ht ↦ by
    rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (1 - t))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg (1 - t))
    have hdist_t : dist (x k + (t * s k) • WithLp.toLp 2 d) xStar < δ₀ :=
      Metric.mem_ball.mp (mem_ball_add_mul_smul_signVec hd
        (by rw [abs_of_nonneg ht.1.le]; exact ht.2) hk_δ₀)
    have hnorm_diff : ‖iteratedFDeriv ℝ 3 f (x k + (t * s k) • WithLp.toLp 2 d) -
        iteratedFDeriv ℝ 3 f xStar‖ ≤ ε / B := by
      simpa only [dist_eq_norm] using (hδ₀ hdist_t).le
    calc |iteratedFDeriv ℝ 3 f (x k + (t * s k) • WithLp.toLp 2 d) (fun _ ↦ WithLp.toLp 2 d) -
            iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)|
        = ‖(iteratedFDeriv ℝ 3 f (x k + (t * s k) • WithLp.toLp 2 d) -
            iteratedFDeriv ℝ 3 f xStar) (fun _ ↦ WithLp.toLp 2 d)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ 3 f (x k + (t * s k) • WithLp.toLp 2 d) -
            iteratedFDeriv ℝ 3 f xStar‖ *
            ∏ _i : Fin 3, ‖(WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ (ε / B) * (Real.sqrt n) ^ 3 := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, norm_toLp_signVectors hd]
          exact mul_le_mul_of_nonneg_right hnorm_diff (by positivity)
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one (ae_of_all volume hpt)
    ((by fun_prop : Continuous fun t : ℝ ↦
      (1 - t) ^ 2 * ((ε / B) * (Real.sqrt n) ^ 3)).intervalIntegrable 0 1)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_sq] at hle
  refine lt_of_le_of_lt hle ?_
  have hlt_B : (Real.sqrt n) ^ 3 < B := by dsimp [B]; linarith
  calc (1 / 3 : ℝ) * (ε / B * (Real.sqrt n) ^ 3)
      ≤ 1 * (ε / B * (Real.sqrt n) ^ 3) := by gcongr; norm_num
    _ < 1 * (ε / B * B) := by gcongr
    _ = ε := by field_simp [hB_pos.ne']

private lemma tendsto_finset_sum_aux {ι E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (s : Finset ι) {g : ι → ℕ → E} {l : ι → E}
    (h : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 (l i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, g i k) atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Exact rescaled cubic bias limit for the deterministic SPSA smoothed gradient: if `f` is
`C³` at `xStar`, `x k → xStar`, `c k → 0`, and eventually `c k ≠ 0`, then
`((c k)^2)⁻¹ • (spsaDetGradAvg f (c k) (x k) - gradient f (x k)) → spsaCubicBiasLimit f xStar`. -/
theorem tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℕ → ℝ}
    (hf : ContDiffAt ℝ 3 f xStar) (hx : Tendsto x atTop (𝓝 xStar))
    (hc : Tendsto c atTop (𝓝 0)) (hc_ne : ∀ᶠ k in atTop, c k ≠ 0) :
    Tendsto
      (fun k ↦ ((c k) ^ 2)⁻¹ • (spsaDetGradAvg f (c k) (x k) - gradient f (x k)))
      atTop (𝓝 (spsaCubicBiasLimit f xStar)) := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hf.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hf_ball : ContDiffOn ℝ 3 f (Metric.ball xStar r) := hU_cd.mono hr_sub
  have hsum_zero : Tendsto (fun k ↦ dist (x k) xStar + |c k| * Real.sqrt n) atTop (𝓝 0) := by
    simpa using (tendsto_iff_dist_tendsto_zero.mp hx).add
      ((tendsto_zero_iff_norm_tendsto_zero.mp hc).mul_const (Real.sqrt n))
  have hev_eq :
      (fun k ↦ ((c k) ^ 2)⁻¹ • (spsaDetGradAvg f (c k) (x k) - gradient f (x k))) =ᶠ[atTop]
      fun k ↦ (4 * 2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
        (cubicRayInt f (x k) (c k) d + cubicRayInt f (x k) (-c k) d) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [hc_ne, hsum_zero.eventually (gt_mem_nhds hr_pos)] with k hck hdist
    rw [spsaDetGradAvg_sub_gradient_eq_cubicRayInt hf_ball hck hdist, smul_smul]
    have hc2 : c k ^ 2 ≠ 0 := pow_ne_zero 2 hck
    congr 1; field_simp [hc2]
  refine Tendsto.congr' hev_eq.symm ?_
  rw [← sixth_avg_signVectors_iteratedFDeriv_three_eq hf]
  have hlim_sum : Tendsto
      (fun k ↦ ∑ d ∈ signVectors n,
        (cubicRayInt f (x k) (c k) d + cubicRayInt f (x k) (-c k) d) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)))
      atTop
      (𝓝 (∑ d ∈ signVectors n,
        ((2 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)))) := by
    refine tendsto_finset_sum_aux (signVectors n) fun d hd ↦ ?_
    have hadd := (tendsto_cubicRayInt hd hf hx hc).add
      (tendsto_cubicRayInt (s := fun k ↦ -c k) hd hf hx (by simpa using hc.neg))
    rw [show (1 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d) +
        (1 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d) =
        (2 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d) by ring] at hadd
    exact hadd.smul_const _
  have hscaled := hlim_sum.const_smul ((4 * 2 ^ n : ℝ)⁻¹)
  have htarget : (4 * 2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
      ((2 / 3 : ℝ) * iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)) •
        (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n)) =
      (1 / 6 : ℝ) • ((2 ^ n : ℝ)⁻¹ • ∑ d ∈ signVectors n,
        (iteratedFDeriv ℝ 3 f xStar (fun _ ↦ WithLp.toLp 2 d)) •
          (WithLp.toLp 2 d : EuclideanSpace ℝ (Fin n))) := by
    simp_rw [mul_smul, ← Finset.smul_sum, smul_smul]
    congr 1; have h2n : (2 ^ n : ℝ) ≠ 0 := by positivity
    field_simp [h2n]; ring
  rwa [htarget] at hscaled

/-- Specialization of `tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad` when `f` is `C³` on an open
ball `Metric.ball xStar r` (`0 < r`). -/
theorem tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad_of_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {c : ℕ → ℝ}
    (hr : 0 < r) (hf : ContDiffOn ℝ 3 f (Metric.ball xStar r))
    (hx : Tendsto x atTop (𝓝 xStar)) (hc : Tendsto c atTop (𝓝 0))
    (hc_ne : ∀ᶠ k in atTop, c k ≠ 0) :
    Tendsto
      (fun k ↦ ((c k) ^ 2)⁻¹ • (spsaDetGradAvg f (c k) (x k) - gradient f (x k)))
      atTop (𝓝 (spsaCubicBiasLimit f xStar)) :=
  tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))) hx hc hc_ne

/-! ### 4. Stochastic Bias Bounds and Asymptotic Limits -/

section SingleStepBias

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
  {c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
  {εPlus εMinus : ℕ → Ω → ℝ} (k : ℕ)
  (hx_meas : StronglyMeasurable[ℱ k] (xHat k)) (hg_meas : Measurable (gHat k))
  (hξ_meas : Measurable (ξ k))
  (hξ_indep : Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
  (hξ_law : P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
  (hf_plus_int : Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
  (hf_minus_int : Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
  (hε_plus_int : Integrable (εPlus k) P) (hε_minus_int : Integrable (εMinus k) P)
  (hε_cond : P[fun ω ↦ εPlus k ω - εMinus k ω |
    ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
  (hg_eq : ∀ ω, gHat k ω = spsaGradEst
    (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
    (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
  (hξHat_meas : StronglyMeasurable (ξHat k))
  (hξHat_supp : ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
  (hξHat_cond : ∀ d ∈ signVectors n,
    P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
      ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
      fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
        ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)

include hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law hf_plus_int hf_minus_int
  hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp hξHat_cond

private lemma spsaBias_ae_eq_detGradAvg_of_meas :
    spsaBias f P xHat gHat ξHat k =ᵐ[P]
      fun ω ↦ spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω) := by
  have hg_int : Integrable (gHat k) P :=
    integrable_spsaGradEst k hg_meas (ae_mem_signVectors_of_map_eq hξ_meas hξ_law)
      hf_plus_int hf_minus_int hε_plus_int hε_minus_int hg_eq
  exact spsaBias_ae_eq_detGradAvg hf_meas k hx_meas hg_meas hg_int hξ_meas hξ_indep hξ_law
    hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond

/-- Single-iteration almost-sure `O(c_k^2)` bound on `spsaBias` when `f` is `C³` with third
Fréchet derivative bounded by `M₃` on `Metric.ball (xHat k ω) r` a.s. -/
theorem spsaBias_norm_le_ae_of_ball {r M₃ : ℝ} (hc_ne : c k ≠ 0)
    (hc_rad : |c k| * Real.sqrt n < r)
    (hf_ball : ∀ᵐ ω ∂P, ContDiffOn ℝ 3 f (Metric.ball (xHat k ω) r) ∧
      ∀ z ∈ Metric.ball (xHat k ω) r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ∀ᵐ ω ∂P, ‖spsaBias f P xHat gHat ξHat k ω‖ ≤
      (M₃ * (Real.sqrt n) ^ 4 / 6) * c k ^ 2 := by
  have hbias := spsaBias_ae_eq_detGradAvg_of_meas hf_meas k hx_meas hg_meas hξ_meas hξ_indep
    hξ_law hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond
  filter_upwards [hbias, hf_ball] with ω hω ⟨hf_cd, hf_bdd⟩
  rw [hω]; exact norm_spsaDetGradAvg_sub_gradient_le_ball_self hf_cd hf_bdd hc_ne hc_rad

/-- Almost-sure `O(c_k^2)` norm bound on `spsaBias` at iteration `k ≥ K` under local `C³`
boundedness on `⋃ m ≥ K, Metric.ball (xHat m ω) r` and `|c k| * √n < r` (`c k ≠ 0`). -/
theorem spsaBias_norm_le_ae {K : ℕ} {r M₃ : ℝ} (hk : K ≤ k) (hc_ne : c k ≠ 0)
    (hc_rad : |c k| * Real.sqrt n < r)
    (hf_union : ∀ᵐ ω ∂P, ContDiffOn ℝ 3 f (⋃ m ≥ K, Metric.ball (xHat m ω) r) ∧
      ∀ z ∈ ⋃ m ≥ K, Metric.ball (xHat m ω) r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ∀ᵐ ω ∂P, ‖spsaBias f P xHat gHat ξHat k ω‖ ≤
      (M₃ * (Real.sqrt n) ^ 4 / 6) * c k ^ 2 := by
  refine spsaBias_norm_le_ae_of_ball hf_meas k hx_meas hg_meas hξ_meas hξ_indep hξ_law
    hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond hc_ne hc_rad (hf_union.mono fun ω ⟨hf_cd, hf_bdd⟩ ↦ ?_)
  have hsub : Metric.ball (xHat k ω) r ⊆ ⋃ m ≥ K, Metric.ball (xHat m ω) r :=
    fun z hz ↦ Set.mem_iUnion₂.mpr ⟨k, hk, hz⟩
  exact ⟨hf_cd.mono hsub, fun z hz ↦ hf_bdd z (hsub hz)⟩

end SingleStepBias

section SequenceBias

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ} {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : Measurable f)
  {c : ℕ → ℝ} {xHat ξ ξHat gHat : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {εPlus εMinus : ℕ → Ω → ℝ}
  (hx_meas : ∀ k, StronglyMeasurable[ℱ k] (xHat k)) (hg_meas : ∀ k, Measurable (gHat k))
  (hξ_meas : ∀ k, Measurable (ξ k))
  (hξ_indep : ∀ k, Indep (MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance) (ℱ k) P)
  (hξ_law : ∀ k, P.map (fun ω ↦ (ξ k ω).ofLp) = rademacherSignVecMeasure n)
  (hf_plus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω + c k • ξ k ω)) P)
  (hf_minus_int : ∀ k, Integrable (fun ω ↦ f (xHat k ω - c k • ξ k ω)) P)
  (hε_plus_int : ∀ k, Integrable (εPlus k) P) (hε_minus_int : ∀ k, Integrable (εMinus k) P)
  (hε_cond : ∀ k, P[fun ω ↦ εPlus k ω - εMinus k ω |
    ℱ k ⊔ MeasurableSpace.comap (fun ω ↦ (ξ k ω).ofLp) inferInstance] =ᵐ[P] 0)
  (hg_eq : ∀ k ω, gHat k ω = spsaGradEst
    (f (xHat k ω + c k • ξ k ω) + εPlus k ω)
    (f (xHat k ω - c k • ξ k ω) + εMinus k ω) (c k) (ξ k ω))
  (hξHat_meas : ∀ k, StronglyMeasurable (ξHat k))
  (hξHat_supp : ∀ k, ∀ᵐ ω ∂P, (ξHat k ω).ofLp ∈ halfSpaceSigns n (gHat k ω))
  (hξHat_cond : ∀ k, ∀ d ∈ signVectors n,
    P[fun ω' ↦ if (ξHat k ω').ofLp = d then (1 : ℝ) else 0 |
      ℱ k ⊔ MeasurableSpace.comap (gHat k) inferInstance] =ᵐ[P]
      fun ω ↦ if d ∈ halfSpaceSigns n (gHat k ω) then
        ((halfSpaceSigns n (gHat k ω)).card : ℝ)⁻¹ else 0)

include hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law hf_plus_int hf_minus_int
  hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp hξHat_cond

private lemma ae_forall_spsaBias_eq_detGradAvg :
    ∀ᵐ ω ∂P, ∀ k, spsaBias f P xHat gHat ξHat k ω =
      spsaDetGradAvg f (c k) (xHat k ω) - gradient f (xHat k ω) :=
  ae_all_iff.mpr fun k ↦ spsaBias_ae_eq_detGradAvg_of_meas hf_meas k (hx_meas k) (hg_meas k)
    (hξ_meas k) (hξ_indep k) (hξ_law k) (hf_plus_int k) (hf_minus_int k) (hε_plus_int k)
    (hε_minus_int k) (hε_cond k) (hg_eq k) (hξHat_meas k) (hξHat_supp k) (hξHat_cond k)

/-- Almost-sure `O(c_k^2)` asymptotic bias bound for SPSA1-A under local `C³` boundedness on
`⋃ m ≥ K, Metric.ball (xHat m ω) r`, `c_k → 0`, and eventually `c_k ≠ 0`. -/
theorem spsaBias_bigO_sq {K : ℕ} {r : ℝ} (hr : 0 < r)
    (hc_zero : Tendsto c atTop (𝓝 0)) (hc_ne : ∀ᶠ k in atTop, c k ≠ 0)
    (hf_union : ∀ᵐ ω ∂P, ∃ M₃ : ℝ,
      ContDiffOn ℝ 3 f (⋃ m ≥ K, Metric.ball (xHat m ω) r) ∧
      ∀ z ∈ ⋃ m ≥ K, Metric.ball (xHat m ω) r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ∀ᵐ ω ∂P, (fun k ↦ spsaBias f P xHat gHat ξHat k ω) =O[atTop] (fun k ↦ c k ^ 2) := by
  have hall_bias := ae_forall_spsaBias_eq_detGradAvg hf_meas hx_meas hg_meas hξ_meas hξ_indep
    hξ_law hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond
  have hc_rad_ev : ∀ᶠ k in atTop, |c k| * Real.sqrt n < r := by
    have hlim : Tendsto (fun k ↦ |c k| * Real.sqrt n) atTop (𝓝 0) := by
      simpa using (tendsto_zero_iff_norm_tendsto_zero.mp hc_zero).mul_const (Real.sqrt n)
    exact hlim.eventually (gt_mem_nhds hr)
  filter_upwards [hall_bias, hf_union] with ω hω_bias ⟨M₃, hf_cd, hf_bdd⟩
  refine IsBigO.of_bound (|M₃| * (Real.sqrt n) ^ 4 / 6) ?_
  filter_upwards [eventually_ge_atTop K, hc_ne, hc_rad_ev] with k hk hck hrad
  have hsub : Metric.ball (xHat k ω) r ⊆ ⋃ m ≥ K, Metric.ball (xHat m ω) r :=
    fun z hz ↦ Set.mem_iUnion₂.mpr ⟨k, hk, hz⟩
  have hb := norm_spsaDetGradAvg_sub_gradient_le_ball_self (hf_cd.mono hsub)
    (fun z hz ↦ (hf_bdd z (hsub hz)).trans (le_abs_self M₃)) hck hrad
  rw [hω_bias k, Real.norm_of_nonneg (sq_nonneg (c k))]; exact hb

/-- Element-wise third-partial variant of `spsaBias_bigO_sq`: if `f` is `C³` and its third
partial derivatives are bounded by `α₂` on `⋃ m ≥ K, Metric.ball (xHat m ω) r`, then
`spsaBias f P xHat gHat ξHat · ω =O[atTop] (c · ^ 2)` almost surely. -/
theorem spsaBias_bigO_sq_of_coord_bound {K : ℕ} {r : ℝ} (hr : 0 < r)
    (hc_zero : Tendsto c atTop (𝓝 0)) (hc_ne : ∀ᶠ k in atTop, c k ≠ 0)
    (hf_coord : ∀ᵐ ω ∂P, ∃ α₂ : ℝ, 0 ≤ α₂ ∧
      ContDiffOn ℝ 3 f (⋃ m ≥ K, Metric.ball (xHat m ω) r) ∧
      ∀ z ∈ ⋃ m ≥ K, Metric.ball (xHat m ω) r, ∀ i j m : Fin n,
        |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) (EuclideanSpace.single m 1)| ≤ α₂) :
    ∀ᵐ ω ∂P, (fun k ↦ spsaBias f P xHat gHat ξHat k ω) =O[atTop] (fun k ↦ c k ^ 2) :=
  spsaBias_bigO_sq hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law hf_plus_int hf_minus_int
    hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp hξHat_cond hr hc_zero hc_ne
    (hf_coord.mono fun _ ⟨α₂, hα₂, hf_cd, hb⟩ ↦
      ⟨α₂ * (Real.sqrt n) ^ 3, hf_cd,
        fun z hz ↦ norm_iteratedFDeriv_three_le_of_coord_bound hα₂ (hb z hz)⟩)

/-- Almost-sure convergence `spsaBias f P xHat gHat ξHat k ω → 0` as `k → ∞` when `c k → 0`. -/
theorem tendsto_spsaBias_zero {K : ℕ} {r : ℝ} (hr : 0 < r)
    (hc_zero : Tendsto c atTop (𝓝 0)) (hc_ne : ∀ᶠ k in atTop, c k ≠ 0)
    (hf_union : ∀ᵐ ω ∂P, ∃ M₃ : ℝ,
      ContDiffOn ℝ 3 f (⋃ m ≥ K, Metric.ball (xHat m ω) r) ∧
      ∀ z ∈ ⋃ m ≥ K, Metric.ball (xHat m ω) r, ‖iteratedFDeriv ℝ 3 f z‖ ≤ M₃) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ spsaBias f P xHat gHat ξHat k ω) atTop (𝓝 0) := by
  have hbigO := spsaBias_bigO_sq hf_meas hx_meas hg_meas hξ_meas hξ_indep hξ_law
    hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond hr hc_zero hc_ne hf_union
  have hc_sq : Tendsto (fun k ↦ c k ^ 2) atTop (𝓝 0) := by simpa using hc_zero.pow 2
  filter_upwards [hbigO] with ω hω using hω.trans_tendsto hc_sq

/-- Almost-sure rescaled cubic bias limit for `spsaBias`: on almost every sample path where
`xHat k ω → xStar`,
`((c k)^2)⁻¹ • spsaBias f P xHat gHat ξHat k ω → spsaCubicBiasLimit f xStar`. -/
theorem tendsto_inv_sq_smul_spsaBias_ae {xStar : EuclideanSpace ℝ (Fin n)}
    (hf_c3 : ContDiffAt ℝ 3 f xStar)
    (hc_zero : Tendsto c atTop (𝓝 0)) (hc_ne : ∀ᶠ k in atTop, c k ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ xHat k ω) atTop (𝓝 xStar) →
      Tendsto (fun k ↦ ((c k) ^ 2)⁻¹ • spsaBias f P xHat gHat ξHat k ω)
        atTop (𝓝 (spsaCubicBiasLimit f xStar)) := by
  have hall_bias := ae_forall_spsaBias_eq_detGradAvg hf_meas hx_meas hg_meas hξ_meas hξ_indep
    hξ_law hf_plus_int hf_minus_int hε_plus_int hε_minus_int hε_cond hg_eq hξHat_meas hξHat_supp
    hξHat_cond
  filter_upwards [hall_bias] with ω hω hx_conv
  exact (tendsto_inv_sq_smul_spsaDetGradAvg_sub_grad hf_c3 hx_conv hc_zero hc_ne).congr
    fun k ↦ congrArg (((c k) ^ 2)⁻¹ • ·) (hω k).symm

end SequenceBias

end Papers.arxiv_2203_03075
