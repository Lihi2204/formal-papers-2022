module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. E. Schwertner, F. N. C. Sobral, "On
   complexity constants of linear and quadratic models for derivative-free trust-region
   algorithms", arXiv:2205.11358, https://arxiv.org/abs/2205.11358. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11358.NaturalBasis

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Error Bounds for Determined Linear and Quadratic Interpolation Models

This module formalizes the local Hessian, gradient, and function-value error bounds for determined
linear and quadratic polynomial models under relaxed interpolation accuracy on Euclidean balls
(`arXiv:2205.11358v2`, Section 2), proved under standard Lean axioms.

Given a sample set $y^0, y^1, \dots, y^p \in \overline{B}(y^0, \delta) \subseteq \mathcal{X}$ on
which $\nabla f$ is $L$-Lipschitz continuous and $|m(y^j) - f(y^j)| \le \kappa \delta^2$:

1. For a linear model $m \in \mathcal{P}_n^1(\mathbb{R})$ ($p = n$) with nonsingular scaled step
   matrix $\hat{\mathbf{L}}_L$ satisfying $\|\hat{\mathbf{L}}_L^{-1}\| \le \kappa_L$, the Hessian
   vanishes and the gradient and function-value errors on $\overline{B}(y^0, \delta)$ satisfy
   explicit $O(\delta)$ and $O(\delta^2)$ bounds (`determined_linear_error_bounds`).
2. For a quadratic model $m \in \mathcal{P}_n^2(\mathbb{R})$ ($p = q = (n^2 + 3n)/2$) with
   nonsingular scaled step matrix $\hat{\mathbf{L}}_Q$ satisfying
   $\|\hat{\mathbf{L}}_Q^{-1}\| \le \kappa_Q$, the Hessian, gradient, and function-value errors on
   $\overline{B}(y^0, \delta)$ satisfy explicit $O(1)$, $O(\delta)$, and $O(\delta^2)$ bounds
   (`determined_quadratic_error_bounds`).

Note: the global lower-boundedness assumption (Assumption 2.2 in Section 2 of the paper) is used
only in global trust-region iteration complexity analyses and plays no role in the local ball error
estimates; it is therefore omitted from the theorem hypotheses here.

## Main declarations

- `determined_linear_error_bounds`
- `determined_quadratic_error_bounds`

## Source correspondence

- `arxiv_paper.tex` (`arXiv:2205.11358v2`):
  - Section 2: Assumptions 2.1–2.4 and Theorem 2.5.
-/

public section

open Finset TauCeti
open scoped Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2205_11358

section Helpers

private lemma abs_sub_inner_gradient_le_on_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ x : EuclideanSpace ℝ (Fin n)} {δ L : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L)
    (hball : Metric.closedBall y₀ δ ⊆ 𝒳)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hx : x ∈ Metric.closedBall y₀ δ) :
    |f x - f y₀ - ⟪∇ f y₀, x - y₀⟫_ℝ| ≤ (L / 2) * δ ^ 2 := by
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, y₀ + t • (x - y₀) ∈ 𝒳 := by
    intro t ht
    have hcomb : (1 - t) • y₀ + t • x = y₀ + t • (x - y₀) := by module
    rw [← hcomb]
    exact hball ((convex_closedBall y₀ δ) (Metric.mem_closedBall_self hδ.le) hx
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t))
  have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    (by norm_num : (0 : ℝ) ≤ 1) hseg hdiff hlip
  have hpt : y₀ + (1 : ℝ) • (x - y₀) = x := by simp
  rw [hpt, one_mul, one_pow, mul_one] at hrem
  have hnorm : ‖x - y₀‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hsq : ‖x - y₀‖ ^ 2 ≤ δ ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (x - y₀)]) hnorm
  exact hrem.trans (mul_le_mul_of_nonneg_left hsq (by linarith))

private lemma norm_le_sqrt_card_mul_of_abs_le {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m)} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i : Fin m, |v i| ≤ C) :
    ‖v‖ ≤ Real.sqrt m * C := by
  have hsq : ∑ i : Fin m, v i ^ 2 ≤ m * C ^ 2 := by
    calc ∑ i : Fin m, v i ^ 2
        ≤ ∑ _i : Fin m, C ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← sq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (v i)]) (hv i)
      _ = m * C ^ 2 := by simp
  rw [EuclideanSpace.norm_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  calc Real.sqrt (∑ i : Fin m, v i ^ 2)
      ≤ Real.sqrt (m * C ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt m * Real.sqrt (C ^ 2) := Real.sqrt_mul (Nat.cast_nonneg m) _
    _ = Real.sqrt m * C := by rw [Real.sqrt_sq hC]

private lemma norm_le_opNorm_inv_mul_norm_toEuclideanLin {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hunit : IsUnit A)
    (w : EuclideanSpace ℝ (Fin m)) :
    ‖w‖ ≤ ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin w‖ := by
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  have hw : w = A⁻¹.toEuclideanLin.toContinuousLinearMap (A.toEuclideanLin w) := by
    change w = (A⁻¹.toEuclideanLin ∘ₗ A.toEuclideanLin) w
    rw [← Matrix.toLpLin_mul_same, Matrix.nonsing_inv_mul A hdet, Matrix.toLpLin_one]
    rfl
  calc ‖w‖
      = ‖A⁻¹.toEuclideanLin.toContinuousLinearMap (A.toEuclideanLin w)‖ := congrArg norm hw
    _ ≤ ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin w‖ :=
        ContinuousLinearMap.le_opNorm _ _

private lemma one_le_opNorm_mul_opNorm_inv {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} (hm : 1 ≤ m) (hunit : IsUnit A) :
    1 ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ *
      ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ := by
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
  have h1 := norm_le_opNorm_inv_mul_norm_toEuclideanLin hunit e₀
  have h2 : ‖A.toEuclideanLin e₀‖ ≤ ‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖e₀‖ :=
    ContinuousLinearMap.le_opNorm A.toEuclideanLin.toContinuousLinearMap e₀
  rw [he₀, mul_one] at h2
  rw [he₀] at h1
  have hinv_nn : 0 ≤ ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ := norm_nonneg _
  calc (1 : ℝ)
      ≤ ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin e₀‖ := h1
    _ ≤ ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
          ‖A.toEuclideanLin.toContinuousLinearMap‖ :=
        mul_le_mul_of_nonneg_left h2 hinv_nn
    _ = ‖A.toEuclideanLin.toContinuousLinearMap‖ *
          ‖A⁻¹.toEuclideanLin.toContinuousLinearMap‖ := mul_comm _ _

private lemma one_le_quadDim_of_pos {n : ℕ} (hn : 0 < n) : 1 ≤ quadDim n := by
  rw [quadDim_def]
  have h4 : 4 ≤ n ^ 2 + 3 * n := by nlinarith
  omega

private lemma sum_quadIdx_natQuadVec_eq_half_inner {n : ℕ} (αQ : QuadIdx n → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    ∑ p : QuadIdx n, αQ p * natQuadVec n z p =
      (1 / 2 : ℝ) * ⟪z, (symMatOfQuadCoeff αQ).toEuclideanLin z⟫_ℝ := by
  have h1 : evalFull (0 : Fin 1 ⊕ Fin n → ℝ) αQ z =
      ∑ p : QuadIdx n, αQ p * natQuadVec n z p := by
    simp [evalFull_def]
  have h2 := congrFun (evalFull_eq_quadraticModel (0 : Fin 1 ⊕ Fin n → ℝ) αQ) z
  rw [h1, Optimization.quadraticModel_def] at h2
  have hzero : WithLp.toLp 2 (fun _ : Fin n ↦ (0 : ℝ)) = 0 := rfl
  simpa [hzero] using h2

private lemma opNorm_scaledQuadStepMatrix_le {n : ℕ}
    {y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    (hδ : 0 < δ)
    (hy : ∀ j : Fin (quadDim n + 1), y j ∈ Metric.closedBall (y 0) δ) :
    ‖(scaledQuadStepMatrix y δ).toEuclideanLin.toContinuousLinearMap‖ ≤
      Real.sqrt (3 / 2) * Real.sqrt (quadDim n) := by
  have hrow : ∀ i : Fin (quadDim n),
      ∑ k : Fin (quadDim n), scaledQuadStepMatrix y δ i k ^ 2 ≤ 3 / 2 := by
    intro i
    let z : EuclideanSpace ℝ (Fin n) := δ⁻¹ • (y (Fin.succ i) - y 0)
    have hz_norm : ‖z‖ ≤ 1 := by
      have hyi : ‖y (Fin.succ i) - y 0‖ ≤ δ := by
        simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hy (Fin.succ i))
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      calc δ⁻¹ * ‖y (Fin.succ i) - y 0‖
          ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hyi (inv_nonneg.mpr hδ.le)
        _ = 1 := inv_mul_cancel₀ hδ.ne'
    have hentry : ∀ k : Fin (quadDim n),
        scaledQuadStepMatrix y δ i k = natShiftedQuadVec n z k := by
      intro k
      rw [scaledQuadStepMatrix_eq_quadStepMatrix_scaled, quadStepMatrix_apply]
      simp [z]
    simp_rw [hentry]
    have hvec := norm_sq_natShiftedQuadVec_le z
    rw [EuclideanSpace.norm_sq_eq] at hvec
    simp only [Real.norm_eq_abs, sq_abs] at hvec
    have hz2 : ‖z‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_norm
    have hz4 : ‖z‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg z) hz_norm
    linarith
  have hsum : ∑ i : Fin (quadDim n), ∑ k : Fin (quadDim n),
      scaledQuadStepMatrix y δ i k ^ 2 ≤ (3 / 2 : ℝ) * quadDim n := by
    calc ∑ i : Fin (quadDim n), ∑ k : Fin (quadDim n), scaledQuadStepMatrix y δ i k ^ 2
        ≤ ∑ _i : Fin (quadDim n), (3 / 2 : ℝ) := Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (quadDim n : ℝ) * (3 / 2) := by simp
      _ = (3 / 2 : ℝ) * quadDim n := mul_comm _ _
  calc ‖(scaledQuadStepMatrix y δ).toEuclideanLin.toContinuousLinearMap‖
      ≤ Real.sqrt (∑ i : Fin (quadDim n), ∑ k : Fin (quadDim n),
          scaledQuadStepMatrix y δ i k ^ 2) :=
        Matrix.l2_opNorm_le_sqrt_sum_sq_entries _
    _ ≤ Real.sqrt ((3 / 2 : ℝ) * quadDim n) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (3 / 2) * Real.sqrt (quadDim n) :=
        Real.sqrt_mul (by norm_num) _

private lemma scaledQuadErrorVec_entry {n : ℕ}
    (y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (e_g : EuclideanSpace ℝ (Fin n)) (αQ : QuadIdx n → ℝ) (i : Fin (quadDim n)) :
    ((scaledQuadStepMatrix y δ).toEuclideanLin
      (WithLp.toLp 2 fun k ↦ match quadEquiv n k with
        | Sum.inl j => δ⁻¹ * e_g j
        | Sum.inr p => -αQ p)) i =
      (δ ^ 2)⁻¹ * (⟪e_g, y (Fin.succ i) - y 0⟫_ℝ -
        (1 / 2 : ℝ) * ⟪y (Fin.succ i) - y 0,
          (symMatOfQuadCoeff αQ).toEuclideanLin (y (Fin.succ i) - y 0)⟫_ℝ) := by
  let d : EuclideanSpace ℝ (Fin n) := y (Fin.succ i) - y 0
  change (scaledQuadStepMatrix y δ *ᵥ fun k ↦ match quadEquiv n k with
    | Sum.inl j => δ⁻¹ * e_g j
    | Sum.inr p => -αQ p) i = _
  rw [Matrix.mulVec, dotProduct]
  have hsum : (∑ k : Fin (quadDim n), scaledQuadStepMatrix y δ i k *
      (match quadEquiv n k with | Sum.inl j => δ⁻¹ * e_g j | Sum.inr p => -αQ p)) =
      ∑ u : Fin n ⊕ QuadIdx n,
        (match u with
          | Sum.inl j => (δ ^ 2)⁻¹ * (d j * e_g j)
          | Sum.inr p => -((δ ^ 2)⁻¹ * (αQ p * natQuadVec n d p))) := by
    refine Fintype.sum_equiv (quadEquiv n) _ _ fun k ↦ ?_
    rw [scaledQuadStepMatrix_eq_quadStepMatrix_scaled, quadStepMatrix_apply]
    have hsub : δ⁻¹ • (y (Fin.succ i) - y 0) - δ⁻¹ • (y 0 - y 0) = δ⁻¹ • d := by simp [d]
    rw [hsub, natShiftedQuadVec_def, ← inv_pow]
    dsimp only
    cases quadEquiv n k with
    | inl j =>
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    | inr p =>
      simp only [natQuadVec_def, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> ring
  rw [hsum, Fintype.sum_sum_type, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_quadIdx_natQuadVec_eq_half_inner]
  have hinner : ∑ j : Fin n, d j * e_g j = ⟪e_g, d⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [RCLike.inner_apply]
  rw [hinner]
  ring

private lemma norm_sq_scaledQuadErrorVec {n : ℕ} (δ : ℝ)
    (e_g : EuclideanSpace ℝ (Fin n)) (αQ : QuadIdx n → ℝ) :
    ‖(WithLp.toLp 2 fun k : Fin (quadDim n) ↦ match quadEquiv n k with
        | Sum.inl j => δ⁻¹ * e_g j
        | Sum.inr p => -αQ p)‖ ^ 2 =
      (δ⁻¹ * ‖e_g‖) ^ 2 + ‖WithLp.toLp 2 αQ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  have hsum : (∑ k : Fin (quadDim n),
      (match quadEquiv n k with | Sum.inl j => δ⁻¹ * e_g j | Sum.inr p => -αQ p) ^ 2) =
      ∑ u : Fin n ⊕ QuadIdx n,
        (match u with | Sum.inl j => (δ⁻¹ * e_g j) ^ 2 | Sum.inr p => αQ p ^ 2) := by
    refine Fintype.sum_equiv (quadEquiv n) _ _ fun k ↦ ?_
    cases quadEquiv n k <;> simp
  rw [hsum, Fintype.sum_sum_type]
  congr 1
  rw [mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs]
  ring

end Helpers

/-- Local Hessian, gradient, and function-value error bounds on $\overline{B}(y^0, \delta)$ for a
determined linear model $m \in \mathcal{P}_n^1(\mathbb{R})$ under $\kappa \delta^2$-accurate
interpolation and $\|\hat{\mathbf{L}}_L^{-1}\| \le \kappa_L$. -/
theorem determined_linear_error_bounds {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    {δ L κL κ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hκL : 0 < κL) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (n + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hunit : IsUnit (scaledLinearStepMatrix y δ))
    (hinv : ‖(scaledLinearStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ κL)
    (hm : m ∈ polynomialsDegLE (Fin n) 1)
    (hinterp : ∀ j : Fin (n + 1), |m (y j) - f (y j)| ≤ κ * δ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (y 0) δ) :
    ‖Optimization.gradHessian m x‖ = 0 ∧
    ‖∇ f x - ∇ m x‖ ≤ (L + (1 / 2 * L + 2 * κ) * κL * Real.sqrt n) * δ ∧
    |f x - m x| ≤ (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * κL * Real.sqrt n) * δ ^ 2 := by
  have hhess : ‖Optimization.gradHessian m x‖ = 0 := by
    rw [gradHessian_eq_zero_of_mem_polynomialsDegLE_one hm x, norm_zero]
  have hm_diff : ∀ z : EuclideanSpace ℝ (Fin n), m z - m (y 0) = ⟪∇ m (y 0), z - y 0⟫_ℝ := by
    obtain ⟨αL, rfl⟩ := exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one hm
    intro z
    simpa [symMatOfQuadCoeff_zero] using evalFull_sub_eq αL 0 (y 0) z
  let e_g : EuclideanSpace ℝ (Fin n) := ∇ f (y 0) - ∇ m (y 0)
  have hrow_le : ∀ i : Fin n,
      |((scaledLinearStepMatrix y δ).toEuclideanLin e_g) i| ≤ (1 / 2 * L + 2 * κ) * δ := by
    intro i
    let d : EuclideanSpace ℝ (Fin n) := y (Fin.succ i) - y 0
    have hentry : ((scaledLinearStepMatrix y δ).toEuclideanLin e_g) i =
        δ⁻¹ * ⟪e_g, d⟫_ℝ := by
      change (scaledLinearStepMatrix y δ *ᵥ e_g.ofLp) i = δ⁻¹ * ⟪e_g, d⟫_ℝ
      rw [Matrix.mulVec, dotProduct, PiLp.inner_apply]
      simp only [scaledLinearStepMatrix_def, scaledSubdetStepMatrix_apply, RCLike.inner_apply,
        conj_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change δ⁻¹ * (y (Fin.succ i) j - y 0 j) * e_g j = δ⁻¹ * (d j * e_g j)
      change δ⁻¹ * (y (Fin.succ i) j - y 0 j) * e_g j =
        δ⁻¹ * ((y (Fin.succ i) j - y 0 j) * e_g j)
      ring
    have hid : ⟪e_g, d⟫_ℝ = (m (y 0) - f (y 0)) - (m (y (Fin.succ i)) - f (y (Fin.succ i))) -
        (f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), d⟫_ℝ) := by
      have hm_i : m (y (Fin.succ i)) - m (y 0) = ⟪∇ m (y 0), d⟫_ℝ := hm_diff (y (Fin.succ i))
      rw [show ⟪e_g, d⟫_ℝ = ⟪∇ f (y 0), d⟫_ℝ - ⟪∇ m (y 0), d⟫_ℝ from inner_sub_left _ _ _,
        ← hm_i]
      ring
    have hrem_i : |f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), d⟫_ℝ| ≤ (L / 2) * δ ^ 2 :=
      abs_sub_inner_gradient_le_on_closedBall hδ hL hball hdiff hlip (hy (Fin.succ i))
    have habs_inner : |⟪e_g, d⟫_ℝ| ≤ (1 / 2 * L + 2 * κ) * δ ^ 2 := by
      rw [hid]
      have h1 := abs_sub (m (y 0) - f (y 0) - (m (y (Fin.succ i)) - f (y (Fin.succ i))))
        (f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), d⟫_ℝ)
      have h2 := abs_sub (m (y 0) - f (y 0)) (m (y (Fin.succ i)) - f (y (Fin.succ i)))
      linarith [hinterp 0, hinterp (Fin.succ i), hrem_i]
    rw [hentry, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
    calc δ⁻¹ * |⟪e_g, d⟫_ℝ|
        ≤ δ⁻¹ * ((1 / 2 * L + 2 * κ) * δ ^ 2) :=
          mul_le_mul_of_nonneg_left habs_inner (inv_nonneg.mpr hδ.le)
      _ = (1 / 2 * L + 2 * κ) * δ := by
          field_simp [hδ.ne']
  have hvec_le : ‖(scaledLinearStepMatrix y δ).toEuclideanLin e_g‖ ≤
      Real.sqrt n * ((1 / 2 * L + 2 * κ) * δ) :=
    norm_le_sqrt_card_mul_of_abs_le (by positivity) hrow_le
  have heg_le : ‖e_g‖ ≤ (1 / 2 * L + 2 * κ) * κL * Real.sqrt n * δ := by
    calc ‖e_g‖
        ≤ ‖(scaledLinearStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
            ‖(scaledLinearStepMatrix y δ).toEuclideanLin e_g‖ :=
          norm_le_opNorm_inv_mul_norm_toEuclideanLin hunit e_g
      _ ≤ κL * (Real.sqrt n * ((1 / 2 * L + 2 * κ) * δ)) :=
          mul_le_mul hinv hvec_le (norm_nonneg _) hκL.le
      _ = (1 / 2 * L + 2 * κ) * κL * Real.sqrt n * δ := by ring
  have hx_norm : ‖x - y 0‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
  have hy0_mem : y 0 ∈ 𝒳 := hball (Metric.mem_closedBall_self hδ.le)
  have hx_mem : x ∈ 𝒳 := hball hx
  have hgrad : ‖∇ f x - ∇ m x‖ ≤ (L + (1 / 2 * L + 2 * κ) * κL * Real.sqrt n) * δ := by
    rw [gradient_eq_of_mem_polynomialsDegLE_one hm x (y 0)]
    have hsplit : ∇ f x - ∇ m (y 0) = (∇ f x - ∇ f (y 0)) + e_g := by
      dsimp only [e_g]
      abel
    have hlip_x : ‖∇ f x - ∇ f (y 0)‖ ≤ L * δ :=
      (hlip x hx_mem (y 0) hy0_mem).trans (mul_le_mul_of_nonneg_left hx_norm hL)
    calc ‖∇ f x - ∇ m (y 0)‖
        = ‖(∇ f x - ∇ f (y 0)) + e_g‖ := congrArg norm hsplit
      _ ≤ ‖∇ f x - ∇ f (y 0)‖ + ‖e_g‖ := norm_add_le _ _
      _ ≤ L * δ + (1 / 2 * L + 2 * κ) * κL * Real.sqrt n * δ := add_le_add hlip_x heg_le
      _ = (L + (1 / 2 * L + 2 * κ) * κL * Real.sqrt n) * δ := by ring
  have hval : |f x - m x| ≤
      (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * κL * Real.sqrt n) * δ ^ 2 := by
    have hid_x : f x - m x =
        (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ) - (m (y 0) - f (y 0)) +
          ⟪e_g, x - y 0⟫_ℝ := by
      have hm_x := hm_diff x
      rw [show ⟪e_g, x - y 0⟫_ℝ = ⟪∇ f (y 0), x - y 0⟫_ℝ - ⟪∇ m (y 0), x - y 0⟫_ℝ from
        inner_sub_left _ _ _, ← hm_x]
      ring
    have hrem_x : |f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ| ≤ (L / 2) * δ ^ 2 :=
      abs_sub_inner_gradient_le_on_closedBall hδ hL hball hdiff hlip hx
    have hcs : |⟪e_g, x - y 0⟫_ℝ| ≤ (1 / 2 * L + 2 * κ) * κL * Real.sqrt n * δ ^ 2 := by
      calc |⟪e_g, x - y 0⟫_ℝ|
          ≤ ‖e_g‖ * ‖x - y 0‖ := abs_real_inner_le_norm _ _
        _ ≤ ((1 / 2 * L + 2 * κ) * κL * Real.sqrt n * δ) * δ :=
            mul_le_mul heg_le hx_norm (norm_nonneg _) (by positivity)
        _ = (1 / 2 * L + 2 * κ) * κL * Real.sqrt n * δ ^ 2 := by ring
    rw [hid_x]
    have h1 := abs_add_le
      (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ - (m (y 0) - f (y 0)))
      ⟪e_g, x - y 0⟫_ℝ
    have h2 := abs_sub (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ) (m (y 0) - f (y 0))
    linarith [hinterp 0]
  exact ⟨hhess, hgrad, hval⟩

/-- Local Hessian, gradient, and function-value error bounds on $\overline{B}(y^0, \delta)$ for a
determined quadratic model $m \in \mathcal{P}_n^2(\mathbb{R})$ under $\kappa \delta^2$-accurate
interpolation and $\|\hat{\mathbf{L}}_Q^{-1}\| \le \kappa_Q$. -/
theorem determined_quadratic_error_bounds {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)}
    {δ L κQ κ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hκQ : 0 < κQ) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (quadDim n + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hunit : IsUnit (scaledQuadStepMatrix y δ))
    (hinv : ‖(scaledQuadStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ κQ)
    (hm : m ∈ polynomialsDegLE (Fin n) 2)
    (hinterp : ∀ j : Fin (quadDim n + 1), |m (y j) - f (y j)| ≤ κ * δ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (y 0) δ) :
    ‖Optimization.gradHessian m x‖ ≤ 2 * κQ * Real.sqrt (2 * quadDim n) * (κ + L) ∧
    ‖∇ f x - ∇ m x‖ ≤ 2 * κQ * Real.sqrt (quadDim n) * (1 + Real.sqrt 2) * (κ + L) * δ ∧
    |f x - m x| ≤
      (1 / 2 * L + κ + κQ * Real.sqrt (quadDim n) * (2 + 3 * Real.sqrt 2) * (κ + L)) * δ ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, ?_, ?_⟩
    · rw [Subsingleton.elim (Optimization.gradHessian m x) 0, norm_zero]
      positivity
    · rw [Subsingleton.elim (∇ f x - ∇ m x) 0, norm_zero]
      positivity
    · rw [Subsingleton.elim x (y 0), abs_sub_comm]
      have hq0 : (quadDim 0 : ℝ) = 0 := by simp [quadDim_def]
      rw [hq0, Real.sqrt_zero]
      have h0 := hinterp 0
      have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ
      nlinarith
  · obtain ⟨αL, αQ, rfl⟩ := exists_evalFull_eq_of_mem_polynomialsDegLE_two hm
    let e_g : EuclideanSpace ℝ (Fin n) := ∇ f (y 0) - ∇ (evalFull αL αQ) (y 0)
    let w : EuclideanSpace ℝ (Fin (quadDim n)) :=
      WithLp.toLp 2 fun k ↦ match quadEquiv n k with
        | Sum.inl j => δ⁻¹ * e_g j
        | Sum.inr p => -αQ p
    have hrow_le : ∀ i : Fin (quadDim n),
        |((scaledQuadStepMatrix y δ).toEuclideanLin w) i| ≤ 2 * κ + 1 / 2 * L := by
      intro i
      let d : EuclideanSpace ℝ (Fin n) := y (Fin.succ i) - y 0
      have hentry := scaledQuadErrorVec_entry y δ e_g αQ i
      have hid : ⟪e_g, d⟫_ℝ - (1 / 2 : ℝ) * ⟪d, (symMatOfQuadCoeff αQ).toEuclideanLin d⟫_ℝ =
          (evalFull αL αQ (y 0) - f (y 0)) -
            (evalFull αL αQ (y (Fin.succ i)) - f (y (Fin.succ i))) -
            (f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), d⟫_ℝ) := by
        have hm_i := evalFull_sub_eq αL αQ (y 0) (y (Fin.succ i))
        rw [show ⟪e_g, d⟫_ℝ = ⟪∇ f (y 0), d⟫_ℝ - ⟪∇ (evalFull αL αQ) (y 0), d⟫_ℝ from
          inner_sub_left _ _ _]
        linarith
      have hrem_i : |f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), d⟫_ℝ| ≤ (L / 2) * δ ^ 2 :=
        abs_sub_inner_gradient_le_on_closedBall hδ hL hball hdiff hlip (hy (Fin.succ i))
      have habs_num : |⟪e_g, d⟫_ℝ -
          (1 / 2 : ℝ) * ⟪d, (symMatOfQuadCoeff αQ).toEuclideanLin d⟫_ℝ| ≤
          (2 * κ + 1 / 2 * L) * δ ^ 2 := by
        rw [hid]
        have h1 := abs_sub
          (evalFull αL αQ (y 0) - f (y 0) -
            (evalFull αL αQ (y (Fin.succ i)) - f (y (Fin.succ i))))
          (f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), d⟫_ℝ)
        have h2 := abs_sub (evalFull αL αQ (y 0) - f (y 0))
          (evalFull αL αQ (y (Fin.succ i)) - f (y (Fin.succ i)))
        linarith [hinterp 0, hinterp (Fin.succ i), hrem_i]
      change |((scaledQuadStepMatrix y δ).toEuclideanLin w) i| ≤ _
      rw [hentry, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hδ 2))]
      calc (δ ^ 2)⁻¹ * |⟪e_g, d⟫_ℝ -
            (1 / 2 : ℝ) * ⟪d, (symMatOfQuadCoeff αQ).toEuclideanLin d⟫_ℝ|
          ≤ (δ ^ 2)⁻¹ * ((2 * κ + 1 / 2 * L) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left habs_num (inv_nonneg.mpr (sq_nonneg δ))
        _ = 2 * κ + 1 / 2 * L := by field_simp [hδ.ne']
    have hvec_le : ‖(scaledQuadStepMatrix y δ).toEuclideanLin w‖ ≤
        Real.sqrt (quadDim n) * (2 * κ + 1 / 2 * L) :=
      norm_le_sqrt_card_mul_of_abs_le (by positivity) hrow_le
    let B_w : ℝ := κQ * Real.sqrt (quadDim n) * (2 * κ + 1 / 2 * L)
    have hBw_nn : 0 ≤ B_w := by positivity
    have hw_le : ‖w‖ ≤ B_w := by
      calc ‖w‖
          ≤ ‖(scaledQuadStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ *
              ‖(scaledQuadStepMatrix y δ).toEuclideanLin w‖ :=
            norm_le_opNorm_inv_mul_norm_toEuclideanLin hunit w
        _ ≤ κQ * (Real.sqrt (quadDim n) * (2 * κ + 1 / 2 * L)) :=
            mul_le_mul hinv hvec_le (norm_nonneg _) hκQ.le
        _ = B_w := by ring
    have hw_sq : ‖w‖ ^ 2 = (δ⁻¹ * ‖e_g‖) ^ 2 + ‖WithLp.toLp 2 αQ‖ ^ 2 :=
      norm_sq_scaledQuadErrorVec δ e_g αQ
    have hαQ_le : ‖WithLp.toLp 2 αQ‖ ≤ B_w := by
      have hsq : ‖WithLp.toLp 2 αQ‖ ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [hw_sq]
        linarith [sq_nonneg (δ⁻¹ * ‖e_g‖)]
      have hle_w : ‖WithLp.toLp 2 αQ‖ ≤ ‖w‖ := by
        simpa [abs_of_nonneg (norm_nonneg _)] using sq_le_sq.mp hsq
      exact hle_w.trans hw_le
    have heg_le : ‖e_g‖ ≤ B_w * δ := by
      have hsq : (δ⁻¹ * ‖e_g‖) ^ 2 ≤ ‖w‖ ^ 2 := by
        rw [hw_sq]
        linarith [sq_nonneg ‖WithLp.toLp 2 αQ‖]
      have hnn : 0 ≤ δ⁻¹ * ‖e_g‖ := mul_nonneg (inv_nonneg.mpr hδ.le) (norm_nonneg _)
      have hle_w : δ⁻¹ * ‖e_g‖ ≤ ‖w‖ := by
        simpa [abs_of_nonneg hnn, abs_of_nonneg (norm_nonneg w)] using sq_le_sq.mp hsq
      have hle_Bw : δ⁻¹ * ‖e_g‖ ≤ B_w := hle_w.trans hw_le
      calc ‖e_g‖
          = (δ⁻¹ * ‖e_g‖) * δ := by field_simp [hδ.ne']
        _ ≤ B_w * δ := mul_le_mul_of_nonneg_right hle_Bw hδ.le
    have hBw_le_two : B_w ≤ 2 * κQ * Real.sqrt (quadDim n) * (κ + L) := by
      have hq_nn : 0 ≤ κQ * Real.sqrt (quadDim n) := by positivity
      dsimp only [B_w]
      nlinarith
    have hhess_Bw : ‖Optimization.gradHessian (evalFull αL αQ) x‖ ≤ Real.sqrt 2 * B_w :=
      (norm_gradHessian_evalFull_le αL αQ x).trans
        (mul_le_mul_of_nonneg_left hαQ_le (Real.sqrt_nonneg 2))
    have hhess : ‖Optimization.gradHessian (evalFull αL αQ) x‖ ≤
        2 * κQ * Real.sqrt (2 * quadDim n) * (κ + L) := by
      calc ‖Optimization.gradHessian (evalFull αL αQ) x‖
          ≤ Real.sqrt 2 * B_w := hhess_Bw
        _ ≤ Real.sqrt 2 * (2 * κQ * Real.sqrt (quadDim n) * (κ + L)) :=
            mul_le_mul_of_nonneg_left hBw_le_two (Real.sqrt_nonneg 2)
        _ = 2 * κQ * (Real.sqrt 2 * Real.sqrt (quadDim n)) * (κ + L) := by ring
        _ = 2 * κQ * Real.sqrt (2 * quadDim n) * (κ + L) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have habsorb : 1 ≤ (3 / 2 : ℝ) * (κQ * Real.sqrt (quadDim n)) := by
      have h1 := one_le_opNorm_mul_opNorm_inv (one_le_quadDim_of_pos hn) hunit
      have hop := opNorm_scaledQuadStepMatrix_le hδ hy
      have hmul : ‖(scaledQuadStepMatrix y δ).toEuclideanLin.toContinuousLinearMap‖ *
          ‖(scaledQuadStepMatrix y δ)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤
          (Real.sqrt (3 / 2) * Real.sqrt (quadDim n)) * κQ :=
        mul_le_mul hop hinv (norm_nonneg _) (by positivity)
      have hsqrt_le : Real.sqrt (3 / 2) ≤ 3 / 2 :=
        Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      have hq_nn : 0 ≤ κQ * Real.sqrt (quadDim n) := by positivity
      calc (1 : ℝ)
          ≤ (Real.sqrt (3 / 2) * Real.sqrt (quadDim n)) * κQ := h1.trans hmul
        _ = Real.sqrt (3 / 2) * (κQ * Real.sqrt (quadDim n)) := by ring
        _ ≤ (3 / 2 : ℝ) * (κQ * Real.sqrt (quadDim n)) :=
            mul_le_mul_of_nonneg_right hsqrt_le hq_nn
    have hx_norm : ‖x - y 0‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
    have hy0_mem : y 0 ∈ 𝒳 := hball (Metric.mem_closedBall_self hδ.le)
    have hx_mem : x ∈ 𝒳 := hball hx
    have hgrad : ‖∇ f x - ∇ (evalFull αL αQ) x‖ ≤
        2 * κQ * Real.sqrt (quadDim n) * (1 + Real.sqrt 2) * (κ + L) * δ := by
      have hgrad_m : ∇ (evalFull αL αQ) x - ∇ (evalFull αL αQ) (y 0) =
          Optimization.gradHessian (evalFull αL αQ) x (x - y 0) := by
        rw [gradient_evalFull, gradient_evalFull, gradHessian_evalFull]
        simp only [LinearMap.coe_toContinuousLinearMap', map_sub]
        abel
      have hsplit : ∇ f x - ∇ (evalFull αL αQ) x =
          (∇ f x - ∇ f (y 0)) + e_g -
            Optimization.gradHessian (evalFull αL αQ) x (x - y 0) := by
        change ∇ f x - ∇ (evalFull αL αQ) x =
          (∇ f x - ∇ f (y 0)) + (∇ f (y 0) - ∇ (evalFull αL αQ) (y 0)) -
            Optimization.gradHessian (evalFull αL αQ) x (x - y 0)
        rw [← hgrad_m]
        abel
      have hlip_x : ‖∇ f x - ∇ f (y 0)‖ ≤ L * δ :=
        (hlip x hx_mem (y 0) hy0_mem).trans (mul_le_mul_of_nonneg_left hx_norm hL)
      have hHx_le : ‖Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖ ≤
          Real.sqrt 2 * B_w * δ := by
        calc ‖Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖
            ≤ ‖Optimization.gradHessian (evalFull αL αQ) x‖ * ‖x - y 0‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (Real.sqrt 2 * B_w) * δ :=
              mul_le_mul hhess_Bw hx_norm (norm_nonneg _) (by positivity)
          _ = Real.sqrt 2 * B_w * δ := by ring
      have hsum_raw : ‖∇ f x - ∇ (evalFull αL αQ) x‖ ≤
          (L + (1 + Real.sqrt 2) * B_w) * δ := by
        calc ‖∇ f x - ∇ (evalFull αL αQ) x‖
            = ‖(∇ f x - ∇ f (y 0)) + e_g -
                Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖ :=
              congrArg norm hsplit
          _ ≤ ‖(∇ f x - ∇ f (y 0)) + e_g‖ +
              ‖Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖ := norm_sub_le _ _
          _ ≤ ‖∇ f x - ∇ f (y 0)‖ + ‖e_g‖ +
              ‖Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ ≤ L * δ + B_w * δ + Real.sqrt 2 * B_w * δ :=
              add_le_add (add_le_add hlip_x heg_le) hHx_le
          _ = (L + (1 + Real.sqrt 2) * B_w) * δ := by ring
      have hcoef : L + (1 + Real.sqrt 2) * B_w ≤
          2 * κQ * Real.sqrt (quadDim n) * (1 + Real.sqrt 2) * (κ + L) := by
        have hL_le : L ≤ (3 / 2 : ℝ) * (κQ * Real.sqrt (quadDim n)) * L := by
          simpa using mul_le_mul_of_nonneg_right habsorb hL
        have hq_nn : 0 ≤ κQ * Real.sqrt (quadDim n) := by positivity
        have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        dsimp only [B_w]
        nlinarith
      exact hsum_raw.trans (mul_le_mul_of_nonneg_right hcoef hδ.le)
    have hval : |f x - evalFull αL αQ x| ≤
        (1 / 2 * L + κ + κQ * Real.sqrt (quadDim n) * (2 + 3 * Real.sqrt 2) * (κ + L)) *
          δ ^ 2 := by
      have hid_x : f x - evalFull αL αQ x =
          (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ) - (evalFull αL αQ (y 0) - f (y 0)) +
            ⟪e_g, x - y 0⟫_ℝ -
            (1 / 2 : ℝ) *
              ⟪x - y 0, (symMatOfQuadCoeff αQ).toEuclideanLin (x - y 0)⟫_ℝ := by
        have hm_x := evalFull_sub_eq αL αQ (y 0) x
        rw [show ⟪e_g, x - y 0⟫_ℝ =
          ⟪∇ f (y 0), x - y 0⟫_ℝ - ⟪∇ (evalFull αL αQ) (y 0), x - y 0⟫_ℝ from
          inner_sub_left _ _ _]
        linarith
      have hrem_x : |f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ| ≤ (L / 2) * δ ^ 2 :=
        abs_sub_inner_gradient_le_on_closedBall hδ hL hball hdiff hlip hx
      have hcs1 : |⟪e_g, x - y 0⟫_ℝ| ≤ B_w * δ ^ 2 := by
        calc |⟪e_g, x - y 0⟫_ℝ|
            ≤ ‖e_g‖ * ‖x - y 0‖ := abs_real_inner_le_norm _ _
          _ ≤ (B_w * δ) * δ := mul_le_mul heg_le hx_norm (norm_nonneg _) (by positivity)
          _ = B_w * δ ^ 2 := by ring
      have hcs2 : |(1 / 2 : ℝ) *
          ⟪x - y 0, (symMatOfQuadCoeff αQ).toEuclideanLin (x - y 0)⟫_ℝ| ≤
          (Real.sqrt 2 / 2) * B_w * δ ^ 2 := by
        have hH_eq : (symMatOfQuadCoeff αQ).toEuclideanLin (x - y 0) =
            Optimization.gradHessian (evalFull αL αQ) x (x - y 0) := by
          rw [gradHessian_evalFull]
          rfl
        have hH_norm : ‖Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖ ≤
            (Real.sqrt 2 * B_w) * δ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul hhess_Bw hx_norm (norm_nonneg _) (by positivity))
        rw [hH_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        calc (1 / 2 : ℝ) * |⟪x - y 0, Optimization.gradHessian (evalFull αL αQ) x (x - y 0)⟫_ℝ|
            ≤ (1 / 2 : ℝ) *
                (‖x - y 0‖ * ‖Optimization.gradHessian (evalFull αL αQ) x (x - y 0)‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (δ * ((Real.sqrt 2 * B_w) * δ)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hx_norm hH_norm (norm_nonneg _) hδ.le) (by norm_num)
          _ = (Real.sqrt 2 / 2) * B_w * δ ^ 2 := by ring
      have hraw : |f x - evalFull αL αQ x| ≤
          (1 / 2 * L + κ + (1 + Real.sqrt 2 / 2) * B_w) * δ ^ 2 := by
        rw [hid_x]
        have h1 := abs_sub
          (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ - (evalFull αL αQ (y 0) - f (y 0)) +
            ⟪e_g, x - y 0⟫_ℝ)
          ((1 / 2 : ℝ) * ⟪x - y 0, (symMatOfQuadCoeff αQ).toEuclideanLin (x - y 0)⟫_ℝ)
        have h2 := abs_add_le
          (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ - (evalFull αL αQ (y 0) - f (y 0)))
          ⟪e_g, x - y 0⟫_ℝ
        have h3 := abs_sub
          (f x - f (y 0) - ⟪∇ f (y 0), x - y 0⟫_ℝ) (evalFull αL αQ (y 0) - f (y 0))
        linarith [hinterp 0]
      have hcoef : (1 + Real.sqrt 2 / 2) * B_w ≤
          κQ * Real.sqrt (quadDim n) * (2 + 3 * Real.sqrt 2) * (κ + L) := by
        have h1 : (1 + Real.sqrt 2 / 2) * B_w ≤
            (1 + Real.sqrt 2 / 2) * (2 * κQ * Real.sqrt (quadDim n) * (κ + L)) :=
          mul_le_mul_of_nonneg_left hBw_le_two (by positivity)
        have hq_nn : 0 ≤ κQ * Real.sqrt (quadDim n) * (κ + L) := by positivity
        have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        nlinarith
      exact hraw.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ))
    exact ⟨hhess, hgrad, hval⟩

end Papers.arxiv_2205_11358
