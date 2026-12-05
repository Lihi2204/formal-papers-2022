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

public import Papers.arxiv_2205_11358.DeterminedBounds
public import Papers.arxiv_2205_11358.Poisedness
public import Papers.arxiv_2205_11358.UnderdeterminedMFN

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.Analysis.Matrix.SpectralStepsize
import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Minimum Frobenius Norm Hessian and Pseudoinverse Bounds and Combined Model Error Estimates

This module completes the error-bound analysis for relaxed minimum Frobenius norm (MFN) quadratic
interpolation models and establishes the combined geometry-explicit error estimates for determined
linear, determined quadratic, and underdetermined MFN quadratic models from Schwertner and Sobral
(`arXiv:2205.11358v1`), proved under standard Lean axioms:

1. **MFN Lagrange and model Hessian operator-norm bounds** (`mfnScaleConst`,
   `mfn_lagrangePoly_hessian_norm_le`, `mfn_hessian_norm_le`): bounds the Hessian operator norm of
   each MFN Lagrange polynomial $\ell_j$ via shift/scale invariance to the unit ball and natural
   monomial $\ell^\infty$-to-$\ell^2$ estimates, then centers $f$ by its first-order Taylor
   polynomial $g(z) = f(y^0) + \langle \nabla f(y^0), z - y^0 \rangle$ using affine reproduction of
   MFN Lagrange polynomials to bound $\lVert \nabla^2 \mathrm{m}(x) \rVert$ for any relaxed MFN
   model $\mathrm{m}(x) = \sum_j \gamma_j \ell_j(x)$.
2. **SVD right-singular-vector lower bound and MFN step-matrix pseudoinverse bound**
   (`svd_l2_opNorm_dotProduct_le`, `mfn_pseudoinverse_norm_le`): proves the singular-vector
   operator-norm inequality $\lvert \overline{v}^T w \rvert \lVert \mathbf{B} \rVert \le
   \lVert \mathbf{B} w \rVert$ from the ordered thin SVD and combines block Moore–Penrose
   pseudoinversion of $\mathbf{Q} = \mathbf{E} \hat{\mathbf{M}}_L$ with least-squares minimum-norm
   optimality to prove $\lVert \hat{\mathbf{L}}_s^\dagger \rVert \le \Lambda \sqrt{2(n + 1)}(p + 1)$
   under MFN $\Lambda$-poisedness.
3. **Combined $\Lambda$-poisedness error-bound corollaries** (`table_linear_determined_bounds`,
   `table_quadratic_determined_bounds`, `table_mfn_underdetermined_bounds`): combines the inverse
   and pseudoinverse bounds with the determined and underdetermined local error theorems to obtain
   explicit $O(\delta^2)$, $O(\delta)$, and $O(1)$ function, gradient, and Hessian bounds in terms
   of $L$, $\kappa$, $\Lambda$, $n$, $p$, $q$, and $c(\delta_{\max})$.

Note: because `0 < mfnScaleConst δ_max ≤ 1` holds for every `δ_max > 0` and
`Optimization.gradHessian` depends only on the homogeneous degree-two coefficients scaling purely
by `δ⁻²`, the Hessian and MFN combined bounds hold for every `δ > 0` and `δ_max > 0` without
requiring an explicit `δ ≤ δ_max` hypothesis; likewise, global lower-boundedness (`hip_f_limitada`)
plays no role in these local ball estimates and is omitted from the theorem hypotheses.

## Main declarations

- `mfnScaleConst`, `mfnScaleConst_def`, `mfnScaleConst_pos`, `mfnScaleConst_le_one`
- `mfn_lagrangePoly_hessian_norm_le`, `mfn_hessian_norm_le`
- `svd_l2_opNorm_dotProduct_le`, `mfn_pseudoinverse_norm_le`
- `table_linear_determined_bounds`, `table_quadratic_determined_bounds`,
  `table_mfn_underdetermined_bounds`

## Source correspondence

- `arxiv_paper.tex` (`arXiv:2205.11358v1`):
  - Section 3.1 (`\label{sec:underdetermined}`, L400–435): Theorem `\label{teo_hessiana_lim_sub}`
    (`mfnScaleConst`, `mfn_lagrangePoly_hessian_norm_le`, `mfn_hessian_norm_le`).
  - Section 3.1 (L437–536): Theorem `\label{lema_lim_matriz_quad_sub}` and
    `\eqref{pseudoinversa_bound}` (`svd_l2_opNorm_dotProduct_le`, `mfn_pseudoinverse_norm_le`).
  - Section 4 (`\label{sec:conclusions}`, L544–574): Table `\label{table_error_bounds}`
    (`table_linear_determined_bounds`, `table_quadratic_determined_bounds`,
    `table_mfn_underdetermined_bounds`).

## Formalization Notes

- In the proof of Theorem `\label{lema_lim_matriz_quad_sub}` (`arxiv_paper.tex` L497 and L508,
  `arXiv:2205.11358v1`), equations `\eqref{lema_lim_matriz_quad_sub_eq_02}` and
  `\eqref{lema_lim_matriz_quad_sub_eq_03}` write the equivalence
  $\mathbf{Q}^T (\mathbf{E}^{-T} \lambda(x)) = \overline{\phi}_L(x) \Longleftrightarrow
  \mathbf{E}^{-T} \lambda(x) = \mathbf{Q}^{\dagger T} \overline{\phi}_L(x)$ and deduce the norm
  equality $\lVert \mathbf{Q}^{\dagger T} \overline{\phi}_L(x) \rVert =
  \lVert \mathbf{E}^{-T} \lambda(x) \rVert$. In the strictly underdetermined regime $p > n$,
  $\mathbf{Q}^T \in \mathbb{R}^{(n+1) \times (p+1)}$ has a nontrivial nullspace of dimension
  $p - n$, so $\mathbf{Q}^{\dagger T} \overline{\phi}_L(x) = (\mathbf{Q}^T)^\dagger
  \overline{\phi}_L(x)$ is the unique minimum-Euclidean-norm solution of
  $\mathbf{Q}^T w = \overline{\phi}_L(x)$, whereas $\mathbf{E}^{-T} \lambda(x)$ is chosen to
  minimize the quadratic residual $\frac{1}{2} \lVert \mathbf{M}_Q^T \lambda(x) -
  \overline{\phi}_Q(x) \rVert^2$ and need not lie in $\mathrm{range}(\mathbf{Q})$. Replacing the
  asserted equality by the minimum-norm least-squares inequality
  $\lVert (\mathbf{Q}^T)^\dagger \overline{\phi}_L(x) \rVert \le
  \lVert \mathbf{E}^{-T} \lambda(x) \rVert$ (`Matrix.norm_pinv_toEuclideanLin_le`) yields the exact
  stated upper bound of Theorem `\label{lema_lim_matriz_quad_sub}` (`mfn_pseudoinverse_norm_le`)
  unchanged.
-/

@[expose] public section

noncomputable section

open Finset Set TauCeti
open scoped ComplexOrder Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2205_11358

/-! ### 1. MFN Scaling Constant and Hessian Operator-Norm Bounds -/

section MFNHessianBounds

/-- Radius scaling constant $c(\delta_{\max}) = \min\{1, 1/\delta_{\max}, 1/\delta_{\max}^2\}$
appearing in the Hessian bound for minimum Frobenius norm quadratic models. -/
def mfnScaleConst (δ_max : ℝ) : ℝ :=
  min 1 (min (1 / δ_max) (1 / δ_max ^ 2))

/-- Definitional formula for `mfnScaleConst`. -/
theorem mfnScaleConst_def (δ_max : ℝ) :
    mfnScaleConst δ_max = min 1 (min (1 / δ_max) (1 / δ_max ^ 2)) := rfl

/-- Strict positivity of `mfnScaleConst δ_max` for `0 < δ_max`. -/
lemma mfnScaleConst_pos {δ_max : ℝ} (h : 0 < δ_max) : 0 < mfnScaleConst δ_max := by
  rw [mfnScaleConst_def]
  exact lt_min zero_lt_one (lt_min (one_div_pos.mpr h) (one_div_pos.mpr (sq_pos_of_pos h)))

/-- Upper bound `mfnScaleConst δ_max ≤ 1` for every `δ_max : ℝ`. -/
lemma mfnScaleConst_le_one (δ_max : ℝ) : mfnScaleConst δ_max ≤ 1 :=
  min_le_left _ _

private lemma norm_mfnLagrangeQuadCoeff_unit_le {n p : ℕ}
    {ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} {Λ : ℝ} (hΛ : 0 < Λ)
    (hbound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
      ∀ j : Fin (p + 1), |mfnLagrangePoly ŷ j z| ≤ Λ)
    (j : Fin (p + 1)) :
    ‖WithLp.toLp 2 (mfnLagrangeQuadCoeff ŷ j)‖ ≤ 4 * Λ * Real.sqrt (quadDim n + 1) := by
  let αL : Fin 1 ⊕ Fin n → ℝ := mfnLagrangeLinearCoeff ŷ j
  let αQ : QuadIdx n → ℝ := mfnLagrangeQuadCoeff ŷ j
  let αHat : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ := Sum.elim αL αQ
  have hne : (Finset.univ : Finset ((Fin 1 ⊕ Fin n) ⊕ QuadIdx n)).Nonempty :=
    ⟨Sum.inl (Sum.inl 0), Finset.mem_univ _⟩
  let S : ℝ := Finset.sup' Finset.univ hne (fun k ↦ |αHat k|)
  obtain ⟨kMax, _, hkMax⟩ := Finset.exists_mem_eq_sup' hne (fun k ↦ |αHat k|)
  have hkMax_eq : |αHat kMax| = S := hkMax.symm
  have hS_ge : ∀ k, |αHat k| ≤ S := fun k ↦
    Finset.le_sup' (fun r ↦ |αHat r|) (Finset.mem_univ k)
  have hS_nonneg : 0 ≤ S := (abs_nonneg (αHat kMax)).trans hkMax_eq.le
  have hpoly_eq : ∀ z : EuclideanSpace ℝ (Fin n),
      (∑ k : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n, αHat k * natFullVec n z k) =
        mfnLagrangePoly ŷ j z := fun z ↦ by
    rw [Fintype.sum_sum_type, mfnLagrangePoly_apply, evalFull_def]
    rfl
  have hS_le : S ≤ 4 * Λ := by
    rcases eq_or_lt_of_le hS_nonneg with hS0 | hS_pos
    · linarith
    · have : Nonempty ((Fin 1 ⊕ Fin n) ⊕ QuadIdx n) := ⟨Sum.inl (Sum.inl 0)⟩
      let v : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ := fun k ↦ S⁻¹ * αHat k
      have hv_norm : ‖WithLp.toLp ⊤ v‖ = 1 := by
        rw [norm_toLp_top_eq_one_iff]
        refine ⟨⟨kMax, ?_⟩, fun k ↦ ?_⟩
        · dsimp only [v]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos), hkMax_eq, inv_mul_cancel₀ hS_pos.ne']
        · dsimp only [v]
          rw [abs_mul, abs_of_pos (inv_pos.mpr hS_pos)]
          exact (mul_le_mul_of_nonneg_left (hS_ge k) (inv_nonneg.mpr hS_pos.le)).trans_eq
            (inv_mul_cancel₀ hS_pos.ne')
      obtain ⟨z, hz, hz_ge⟩ := exists_mem_closedBall_abs_natFullVec_ge hv_norm
      have hv_sum : (∑ k, v k * natFullVec n z k) = S⁻¹ * mfnLagrangePoly ŷ j z := by
        rw [← hpoly_eq z, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [v, mul_assoc]
      rw [hv_sum, abs_mul, abs_of_pos (inv_pos.mpr hS_pos)] at hz_ge
      have hinv_le : 1 / 4 ≤ S⁻¹ * Λ :=
        hz_ge.trans (mul_le_mul_of_nonneg_left (hbound z hz j) (inv_nonneg.mpr hS_pos.le))
      have hmul := mul_le_mul_of_nonneg_left hinv_le (by positivity : 0 ≤ 4 * S)
      have hsimp : 4 * S * (S⁻¹ * Λ) = 4 * Λ := by
        calc 4 * S * (S⁻¹ * Λ) = 4 * (S * S⁻¹) * Λ := by ring
          _ = 4 * Λ := by rw [mul_inv_cancel₀ hS_pos.ne', mul_one]
      linarith
  have hcard_le : (Fintype.card (QuadIdx n) : ℝ) ≤ (quadDim n : ℝ) + 1 := by
    have hsum := card_sum_quadIdx n
    have hnat : Fintype.card (QuadIdx n) ≤ quadDim n + 1 := by omega
    exact_mod_cast hnat
  have hsq : ‖WithLp.toLp 2 αQ‖ ^ 2 ≤ (4 * Λ * Real.sqrt (quadDim n + 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    have hq_le : ∀ q : QuadIdx n, αQ q ^ 2 ≤ (4 * Λ) ^ 2 := fun q ↦ by
      rw [← sq_abs]
      have hqS : |αQ q| ≤ 4 * Λ := (hS_ge (Sum.inr q)).trans hS_le
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hqS
    calc ∑ q : QuadIdx n, αQ q ^ 2
        ≤ ∑ _q : QuadIdx n, (4 * Λ) ^ 2 := Finset.sum_le_sum fun q _ ↦ hq_le q
      _ = (Fintype.card (QuadIdx n) : ℝ) * (4 * Λ) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((quadDim n : ℝ) + 1) * (4 * Λ) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
      _ = (4 * Λ) ^ 2 * (Real.sqrt (quadDim n + 1)) ^ 2 := by
          rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (quadDim n : ℝ) + 1)]
          ring
      _ = (4 * Λ * Real.sqrt (quadDim n + 1)) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- Hessian operator-norm bound for the `j`-th minimum Frobenius norm Lagrange polynomial under
$\Lambda$-poisedness on $\overline{B}(y^0, \delta)$. -/
theorem mfn_lagrangePoly_hessian_norm_le {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    {δ δ_max Λ : ℝ} (hδ : 0 < δ) (hδmax : 0 < δ_max) (hΛ : 0 < Λ)
    (hpoised : IsMFNLambdaPoised y (Metric.closedBall (y 0) δ) Λ)
    (j : Fin (p + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    ‖Optimization.gradHessian (mfnLagrangePoly y j) x‖ ≤
      Real.sqrt (2 * (quadDim n + 1)) * (4 * Λ / (δ ^ 2 * mfnScaleConst δ_max ^ 2)) := by
  let ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hŷ_lambda : IsMFNLambdaPoised ŷ (Metric.closedBall 0 1) Λ :=
    (isMFNLambdaPoised_scaled_iff y hδ Λ).mp hpoised
  obtain ⟨_, hbound_ŷ⟩ := (isMFNLambdaPoised_iff_abs_mfnLagrangePoly_le ŷ _ Λ).mp hŷ_lambda
  have hQ_hat := norm_mfnLagrangeQuadCoeff_unit_le hΛ hbound_ŷ j
  have hQ_scale : mfnLagrangeQuadCoeff y j = (δ ^ 2)⁻¹ • mfnLagrangeQuadCoeff ŷ j := by
    rw [(hpoised.1.mfnLagrangePoly_scaled hδ j).1, smul_smul,
      inv_mul_cancel₀ (pow_ne_zero 2 hδ.ne'), one_smul]
  have hQ_norm : ‖WithLp.toLp 2 (mfnLagrangeQuadCoeff y j)‖ =
      (δ ^ 2)⁻¹ * ‖WithLp.toLp 2 (mfnLagrangeQuadCoeff ŷ j)‖ := by
    rw [hQ_scale]
    change ‖(δ ^ 2)⁻¹ • WithLp.toLp 2 (mfnLagrangeQuadCoeff ŷ j)‖ = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg δ))]
  have hc_pos : 0 < mfnScaleConst δ_max := mfnScaleConst_pos hδmax
  have hc_sq_le : mfnScaleConst δ_max ^ 2 ≤ 1 :=
    pow_le_one₀ hc_pos.le (mfnScaleConst_le_one δ_max)
  calc ‖Optimization.gradHessian (mfnLagrangePoly y j) x‖
      = ‖Optimization.gradHessian
          (evalFull (mfnLagrangeLinearCoeff y j) (mfnLagrangeQuadCoeff y j)) x‖ := rfl
    _ ≤ Real.sqrt 2 * ‖WithLp.toLp 2 (mfnLagrangeQuadCoeff y j)‖ :=
        norm_gradHessian_evalFull_le _ _ x
    _ = Real.sqrt 2 * ((δ ^ 2)⁻¹ * ‖WithLp.toLp 2 (mfnLagrangeQuadCoeff ŷ j)‖) := by
        rw [hQ_norm]
    _ ≤ Real.sqrt 2 * ((δ ^ 2)⁻¹ * (4 * Λ * Real.sqrt (quadDim n + 1))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hQ_hat (inv_nonneg.mpr (sq_nonneg δ)))
          (Real.sqrt_nonneg 2)
    _ = Real.sqrt (2 * (quadDim n + 1)) * (4 * Λ / δ ^ 2) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
        ring
    _ ≤ Real.sqrt (2 * (quadDim n + 1)) * (4 * Λ / (δ ^ 2 * mfnScaleConst δ_max ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        refine div_le_div_of_nonneg_left (by positivity)
          (mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hc_pos)) ?_
        calc δ ^ 2 * mfnScaleConst δ_max ^ 2
            ≤ δ ^ 2 * 1 := mul_le_mul_of_nonneg_left hc_sq_le (sq_nonneg δ)
          _ = δ ^ 2 := mul_one _

private lemma abs_taylor_first_order_le_on_ball {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ z : EuclideanSpace ℝ (Fin n)} {δ L : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hball : Metric.closedBall y₀ δ ⊆ 𝒳)
    (hz : z ∈ Metric.closedBall y₀ δ) (hdiff : ∀ w ∈ 𝒳, DifferentiableAt ℝ f w)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    |f z - f y₀ - ⟪∇ f y₀, z - y₀⟫_ℝ| ≤ (L / 2) * δ ^ 2 := by
  have hy₀ : y₀ ∈ Metric.closedBall y₀ δ := Metric.mem_closedBall_self hδ.le
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, y₀ + t • (z - y₀) ∈ 𝒳 := fun t ht ↦ by
    apply hball
    have hcomb : (1 - t) • y₀ + t • z = y₀ + t • (z - y₀) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [← hcomb]
    exact convex_closedBall y₀ δ hy₀ hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hrem := Optimization.abs_sub_inner_gradient_le_of_gradient_lipschitzOn_segment
    zero_le_one hseg hdiff hlip
  have hpoint : y₀ + (1 : ℝ) • (z - y₀) = z := by simp
  rw [hpoint, one_mul, one_pow, mul_one] at hrem
  have hdist : ‖z - y₀‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
  exact hrem.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hdist)
    (by positivity))

/-- Uniform Hessian operator-norm bound for a relaxed minimum Frobenius norm quadratic model
`relaxedMFNModel y γ` under Lipschitz-continuous $\nabla f$, $\kappa \delta^2$-accurate
interpolation, and MFN $\Lambda$-poisedness on $\overline{B}(y^0, \delta)$. -/
theorem mfn_hessian_norm_le {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    {γ : Fin (p + 1) → ℝ}
    {δ δ_max L Λ κ : ℝ}
    (hδ : 0 < δ) (hδmax : 0 < δ_max) (hL : 0 ≤ L) (hΛ : 0 < Λ) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (p + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hpoised : IsMFNLambdaPoised y (Metric.closedBall (y 0) δ) Λ)
    (hinterp : ∀ j : Fin (p + 1), |relaxedMFNModel y γ (y j) - f (y j)| ≤ κ * δ ^ 2)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖Optimization.gradHessian (relaxedMFNModel y γ) x‖ ≤
      (κ + L / 2) * (4 * Λ * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) /
        mfnScaleConst δ_max ^ 2) := by
  let αLg : Fin 1 ⊕ Fin n → ℝ :=
    Sum.elim (fun _ ↦ f (y 0) - ⟪∇ f (y 0), y 0⟫_ℝ) (fun i ↦ (∇ f (y 0)) i)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := evalFull αLg 0
  have hg_mem : g ∈ polynomialsDegLE (Fin n) 1 := evalFull_zero_quad_mem_polynomialsDegLE_one αLg
  have hg_apply : ∀ z : EuclideanSpace ℝ (Fin n),
      g z = f (y 0) + ⟪∇ f (y 0), z - y 0⟫_ℝ := fun z ↦ by
    dsimp only [g]
    rw [evalFull_def, Fintype.sum_sum_type, Fin.sum_univ_one]
    simp only [αLg, Sum.elim_inl, natLinearVec_inl, mul_one, Sum.elim_inr, natLinearVec_inr,
      Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
    rw [inner_sub_right, PiLp.inner_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    have hsum : ∑ i : Fin n, (∇ f (y 0)) i * z i = ∑ i : Fin n, z i * (∇ f (y 0)) i :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    linarith
  let γHat : Fin (p + 1) → ℝ := fun j ↦ γ j - g (y j)
  have hg_model : relaxedMFNModel y (fun j ↦ g (y j)) = g := by
    ext z
    rw [relaxedMFNModel_apply]
    have hcomm : ∑ j : Fin (p + 1), g (y j) * mfnLagrangePoly y j z =
        ∑ j : Fin (p + 1), mfnLagrangePoly y j z * g (y j) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]
    exact hpoised.1.sum_mfnLagrangePoly_mul_eq_of_mem_polynomialsDegLE_one hg_mem z
  have hH_eq : Optimization.gradHessian (relaxedMFNModel y γ) x =
      Optimization.gradHessian (relaxedMFNModel y γHat) x := by
    rw [gradHessian_relaxedMFNModel y γ x, gradHessian_relaxedMFNModel y γHat x]
    have hsplit : ∑ j : Fin (p + 1), γ j • Optimization.gradHessian (mfnLagrangePoly y j) x =
        ∑ j : Fin (p + 1), γHat j • Optimization.gradHessian (mfnLagrangePoly y j) x +
          ∑ j : Fin (p + 1), g (y j) • Optimization.gradHessian (mfnLagrangePoly y j) x := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_smul]
      congr 1
      dsimp only [γHat]
      ring
    rw [hsplit, ← gradHessian_relaxedMFNModel y (fun j ↦ g (y j)) x, hg_model,
      gradHessian_eq_zero_of_mem_polynomialsDegLE_one hg_mem x, add_zero]
  have hγHat_le : ∀ j : Fin (p + 1), |γHat j| ≤ (κ + L / 2) * δ ^ 2 := fun j ↦ by
    have hγ_int : |γ j - f (y j)| ≤ κ * δ ^ 2 := by
      simpa only [hpoised.1.relaxedMFNModel_apply_sample γ j] using hinterp j
    have hrem : |f (y j) - g (y j)| ≤ (L / 2) * δ ^ 2 := by
      have hrew : f (y j) - g (y j) = f (y j) - f (y 0) - ⟪∇ f (y 0), y j - y 0⟫_ℝ := by
        rw [hg_apply (y j)]
        ring
      rw [hrew]
      exact abs_taylor_first_order_le_on_ball hδ hL hball (hy j) hdiff hlip
    have hdecomp : γHat j = (γ j - f (y j)) + (f (y j) - g (y j)) := by
      dsimp only [γHat]
      ring
    calc |γHat j| = |(γ j - f (y j)) + (f (y j) - g (y j))| := congrArg abs hdecomp
      _ ≤ |γ j - f (y j)| + |f (y j) - g (y j)| := abs_add_le _ _
      _ ≤ κ * δ ^ 2 + (L / 2) * δ ^ 2 := add_le_add hγ_int hrem
      _ = (κ + L / 2) * δ ^ 2 := by ring
  let B_ell : ℝ :=
    Real.sqrt (2 * (quadDim n + 1)) * (4 * Λ / (δ ^ 2 * mfnScaleConst δ_max ^ 2))
  have hc_pos : 0 < mfnScaleConst δ_max := mfnScaleConst_pos hδmax
  rw [hH_eq, gradHessian_relaxedMFNModel]
  calc ‖∑ j : Fin (p + 1), γHat j • Optimization.gradHessian (mfnLagrangePoly y j) x‖
      ≤ ∑ j : Fin (p + 1), ‖γHat j • Optimization.gradHessian (mfnLagrangePoly y j) x‖ :=
        norm_sum_le _ _
    _ = ∑ j : Fin (p + 1), |γHat j| * ‖Optimization.gradHessian (mfnLagrangePoly y j) x‖ := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, Real.norm_eq_abs]
    _ ≤ ∑ _j : Fin (p + 1), ((κ + L / 2) * δ ^ 2) * B_ell := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul (hγHat_le j)
          (mfn_lagrangePoly_hessian_norm_le hδ hδmax hΛ hpoised j x)
          (norm_nonneg _) (by positivity)
    _ = ((p : ℝ) + 1) * (((κ + L / 2) * δ ^ 2) * B_ell) := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (κ + L / 2) * (4 * Λ * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) /
          mfnScaleConst δ_max ^ 2) := by
        dsimp only [B_ell]
        have hδ2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ.ne'
        have hc2 : mfnScaleConst δ_max ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
        field_simp [hδ2, hc2]

end MFNHessianBounds

/-! ### 2. SVD Right-Singular-Vector Bound and MFN Pseudoinverse Estimate -/

section MFNPseudoinverseBounds

/-- Existence of a unit right singular vector `vBar` of a nonempty real matrix `B` satisfying
`|dotProduct vBar w| * ‖B‖ ≤ ‖B w‖` in the Euclidean operator norm for all `w`. -/
theorem svd_l2_opNorm_dotProduct_le {r c : ℕ} (hr : 0 < r) (hc : 0 < c)
    (B : Matrix (Fin r) (Fin c) ℝ) :
    ∃ vBar : Fin c → ℝ, ‖WithLp.toLp 2 vBar‖ = 1 ∧
      ∀ w : Fin c → ℝ,
        |dotProduct vBar w| * ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤
          ‖B.toEuclideanLin (WithLp.toLp 2 w)‖ := by
  have hmin : 0 < min r c := Nat.lt_min.mpr ⟨hr, hc⟩
  let k₀ : Fin (min r c) := ⟨0, hmin⟩
  obtain ⟨D, hD⟩ := Matrix.exists_orderedThinSVD B
  let vBar : Fin c → ℝ := fun j ↦ D.V j k₀
  let uBar : Fin r → ℝ := fun i ↦ D.U i k₀
  have hv_norm : ‖WithLp.toLp 2 vBar‖ = 1 := by
    have hdot := hD.1.dotProduct_col_V k₀ k₀
    simp only [↓reduceIte] at hdot
    have hsq : ‖WithLp.toLp 2 vBar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simpa [dotProduct, sq] using hdot
    nlinarith [norm_nonneg (WithLp.toLp 2 vBar)]
  have hu_norm : ‖WithLp.toLp 2 uBar‖ = 1 := by
    have hdot := hD.1.dotProduct_col_U k₀ k₀
    simp only [↓reduceIte] at hdot
    have hsq : ‖WithLp.toLp 2 uBar‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      simpa [dotProduct, sq] using hdot
    nlinarith [norm_nonneg (WithLp.toLp 2 uBar)]
  have hs0 : D.s k₀ = ‖B.toEuclideanLin.toContinuousLinearMap‖ :=
    hD.singularValues_zero_eq_l2_opNorm hmin
  have hBt : Bᵀ *ᵥ uBar = D.s k₀ • vBar := hD.1.transpose_mulVec_col_U k₀
  refine ⟨vBar, hv_norm, fun w ↦ ?_⟩
  have hinner_eq : ‖B.toEuclideanLin.toContinuousLinearMap‖ * dotProduct vBar w =
      ⟪WithLp.toLp 2 uBar, B.toEuclideanLin (WithLp.toLp 2 w)⟫_ℝ := by
    have h1 : ‖B.toEuclideanLin.toContinuousLinearMap‖ * dotProduct vBar w =
        dotProduct (Bᵀ *ᵥ uBar) w := by
      rw [hBt, hs0, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct (Bᵀ *ᵥ uBar) w = dotProduct uBar (B *ᵥ w) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : dotProduct uBar (B *ᵥ w) =
        ⟪WithLp.toLp 2 uBar, B.toEuclideanLin (WithLp.toLp 2 w)⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (uBar i) ((B *ᵥ w) i)
    exact (h1.trans h2).trans h3
  calc |dotProduct vBar w| * ‖B.toEuclideanLin.toContinuousLinearMap‖
      = |‖B.toEuclideanLin.toContinuousLinearMap‖ * dotProduct vBar w| := by
          rw [mul_comm, abs_mul, abs_of_nonneg (norm_nonneg _)]
    _ = |⟪WithLp.toLp 2 uBar, B.toEuclideanLin (WithLp.toLp 2 w)⟫_ℝ| := by rw [hinner_eq]
    _ ≤ ‖WithLp.toLp 2 uBar‖ * ‖B.toEuclideanLin (WithLp.toLp 2 w)‖ :=
          abs_real_inner_le_norm _ _
    _ = ‖B.toEuclideanLin (WithLp.toLp 2 w)‖ := by rw [hu_norm, one_mul]

private def blockDiagOneMat {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun r c ↦
    Fin.cases (Fin.cases 1 (fun _ ↦ 0) c) (fun i ↦ Fin.cases 0 (fun j ↦ A i j) c) r

private lemma blockDiagOneMat_mul {n p q : ℕ}
    (A : Matrix (Fin p) (Fin n) ℝ) (G : Matrix (Fin n) (Fin q) ℝ) :
    blockDiagOneMat A * blockDiagOneMat G = blockDiagOneMat (A * G) := by
  ext r c
  rw [Matrix.mul_apply, Fin.sum_univ_succ]
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨k, rfl⟩
  · simp [blockDiagOneMat]
  · simp [blockDiagOneMat]
  · simp [blockDiagOneMat]
  · simp [blockDiagOneMat, Matrix.mul_apply]

private lemma blockDiagOneMat_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.IsHermitian) : (blockDiagOneMat M).IsHermitian := by
  refine Matrix.IsHermitian.ext fun r c ↦ ?_
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩ <;>
    rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
  · simp [blockDiagOneMat]
  · simp [blockDiagOneMat]
  · simp [blockDiagOneMat]
  · simp only [blockDiagOneMat, Matrix.of_apply, Fin.cases_succ]
    simpa using hM.apply i j

private lemma blockDiagOneMat_pinv {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    (blockDiagOneMat A).pinv = blockDiagOneMat A.pinv := by
  symm
  rw [Matrix.eq_pinv_iff_isMoorePenroseInverse, Matrix.isMoorePenroseInverse_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [blockDiagOneMat_mul, blockDiagOneMat_mul, Matrix.mul_pinv_mul_self]
  · rw [blockDiagOneMat_mul, blockDiagOneMat_mul, Matrix.pinv_mul_self_mul_pinv]
  · rw [blockDiagOneMat_mul]
    exact blockDiagOneMat_isHermitian (Matrix.isHermitian_mul_pinv A)
  · rw [blockDiagOneMat_mul]
    exact blockDiagOneMat_isHermitian (Matrix.isHermitian_pinv_mul A)

private lemma opNorm_pinv_le_blockDiagOneMat_pinv {n p : ℕ} (A : Matrix (Fin p) (Fin n) ℝ) :
    ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖(blockDiagOneMat A).pinv.toEuclideanLin.toContinuousLinearMap‖ := by
  rw [blockDiagOneMat_pinv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  let uExt : EuclideanSpace ℝ (Fin (p + 1)) := WithLp.toLp 2 (Fin.cases 0 u.ofLp)
  have huExt_norm : ‖uExt‖ = ‖u‖ := by
    have hsq : ‖uExt‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [uExt]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hmul_eq : (blockDiagOneMat A.pinv) *ᵥ uExt.ofLp = Fin.cases 0 (A.pinv *ᵥ u.ofLp) := by
    ext r
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨j, rfl⟩
    · simp [blockDiagOneMat, uExt]
    · simp [blockDiagOneMat, uExt, Matrix.mulVec, dotProduct]
  have hout_norm : ‖(blockDiagOneMat A.pinv).toEuclideanLin uExt‖ =
      ‖A.pinv.toEuclideanLin u‖ := by
    have hsq : ‖(blockDiagOneMat A.pinv).toEuclideanLin uExt‖ ^ 2 =
        ‖A.pinv.toEuclideanLin u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      change ‖((blockDiagOneMat A.pinv) *ᵥ uExt.ofLp) 0‖ ^ 2 +
        ∑ j : Fin n, ‖((blockDiagOneMat A.pinv) *ᵥ uExt.ofLp) j.succ‖ ^ 2 =
        ∑ j : Fin n, ‖(A.pinv *ᵥ u.ofLp) j‖ ^ 2
      rw [hmul_eq]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  calc ‖A.pinv.toEuclideanLin.toContinuousLinearMap u‖
      = ‖(blockDiagOneMat A.pinv).toEuclideanLin.toContinuousLinearMap uExt‖ := by
          simpa only [LinearMap.coe_toContinuousLinearMap'] using hout_norm.symm
    _ ≤ ‖(blockDiagOneMat A.pinv).toEuclideanLin.toContinuousLinearMap‖ * ‖uExt‖ :=
          ContinuousLinearMap.le_opNorm _ uExt
    _ = ‖(blockDiagOneMat A.pinv).toEuclideanLin.toContinuousLinearMap‖ * ‖u‖ := by
          rw [huExt_norm]

/-- Euclidean operator-norm bound $\lVert \hat{\mathbf{L}}_s^\dagger \rVert \le
\Lambda \sqrt{2(n + 1)}(p + 1)$ for the Moore–Penrose pseudoinverse of the scaled underdetermined
step matrix under minimum Frobenius norm $\Lambda$-poisedness on $\overline{B}(y^0, \delta)$. -/
theorem mfn_pseudoinverse_norm_le {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    {δ Λ : ℝ} (hδ : 0 < δ) (hΛ : 0 < Λ)
    (hpoised : IsMFNLambdaPoised y (Metric.closedBall (y 0) δ) Λ) :
    ‖(scaledSubdetStepMatrix y δ).pinv.toEuclideanLin.toContinuousLinearMap‖ ≤
      Λ * Real.sqrt (2 * (n + 1)) * (p + 1) := by
  let ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hŷ0 : ŷ 0 = 0 := by simp [ŷ]
  have hpoised_hat : IsMFNLambdaPoised ŷ (Metric.closedBall 0 1) Λ :=
    (isMFNLambdaPoised_scaled_iff y hδ Λ).mp hpoised
  let A : Matrix (Fin p) (Fin n) ℝ := scaledSubdetStepMatrix y δ
  have hA_eq : A = subdetStepMatrix ŷ := scaledSubdetStepMatrix_eq_subdetStepMatrix_scaled y δ
  let Q : Matrix (Fin (p + 1)) (Fin 1 ⊕ Fin n) ℝ := elemShiftMatrix p * sampleLinearMatrix ŷ
  let Q_fin : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ := Q.submatrix id (finSuccSumEquiv n)
  have hQ_fin_eq : Q_fin = blockDiagOneMat A := by
    have hQ_block : Q = shiftedLinearStepBlock ŷ := elemShiftMatrix_mul_sampleLinearMatrix ŷ
    ext r c
    dsimp only [Q_fin]
    rw [hQ_block, Matrix.submatrix_apply, id_eq]
    rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ c with rfl | ⟨j, rfl⟩
    · change (1 : ℝ) = 1
      rfl
    · change ŷ 0 j = 0
      simp [hŷ0]
    · change (0 : ℝ) = 0
      rfl
    · change subdetStepMatrix ŷ i j = A i j
      rw [hA_eq]
  have hA_le_Q : ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ ≤
      ‖Q_fin.pinv.toEuclideanLin.toContinuousLinearMap‖ := by
    rw [hQ_fin_eq]
    exact opNorm_pinv_le_blockDiagOneMat_pinv A
  let B : Matrix (Fin (p + 1)) (Fin (n + 1)) ℝ := (Q_fin.pinv)ᵀ
  have hB_eq_pinv : Q_finᵀ.pinv = B := by
    have hconj := Matrix.pinv_conjTranspose Q_fin
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hconj
  have hB_norm : ‖B.toEuclideanLin.toContinuousLinearMap‖ =
      ‖Q_fin.pinv.toEuclideanLin.toContinuousLinearMap‖ :=
    Matrix.norm_toContinuousLinearMap_toEuclideanLin_transpose Q_fin.pinv
  obtain ⟨vBar_fin, hvBar_fin_norm, hvBar_svd⟩ :=
    svd_l2_opNorm_dotProduct_le (Nat.succ_pos p) (Nat.succ_pos n) B
  let vBar : Fin 1 ⊕ Fin n → ℝ := fun u ↦ vBar_fin ((finSuccSumEquiv n).symm u)
  have hvBar_norm : ‖WithLp.toLp 2 vBar‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 vBar‖ ^ 2 = ‖WithLp.toLp 2 vBar_fin‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine (Fintype.sum_equiv (finSuccSumEquiv n) _ _ fun k ↦ ?_).symm
      dsimp only [vBar]
      rw [(finSuccSumEquiv n).symm_apply_apply]
    rw [hvBar_fin_norm] at hsq
    nlinarith [norm_nonneg (WithLp.toLp 2 vBar)]
  obtain ⟨xBar, hxBar_mem, hxBar_ge⟩ := exists_mem_closedBall_abs_linear_unit_ge hvBar_norm
  let phi_fin : Fin (n + 1) → ℝ := fun k ↦ natLinearVec n xBar (finSuccSumEquiv n k)
  have hdot_eq : dotProduct vBar_fin phi_fin =
      ∑ u : Fin 1 ⊕ Fin n, vBar u * natLinearVec n xBar u := by
    rw [dotProduct]
    refine Fintype.sum_equiv (finSuccSumEquiv n) _ _ fun k ↦ ?_
    dsimp only [phi_fin, vBar]
    rw [(finSuccSumEquiv n).symm_apply_apply]
  rw [← hdot_eq] at hxBar_ge
  obtain ⟨lam, hsol, hlam_le⟩ := hpoised_hat.2 xBar hxBar_mem
  let w₀ : Fin (p + 1) → ℝ := (elemShiftInvMatrix p)ᵀ *ᵥ lam
  have hQ_w₀ : Qᵀ *ᵥ w₀ = natLinearVec n xBar := by
    dsimp only [Q, w₀]
    rw [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.transpose_mul,
      elemShiftInvMatrix_mul, Matrix.transpose_one, Matrix.mul_one]
    exact hsol.1
  have hQfin_w₀ : Q_finᵀ.toEuclideanLin (WithLp.toLp 2 w₀) = WithLp.toLp 2 phi_fin := by
    ext k
    change (Q_finᵀ *ᵥ w₀) k = phi_fin k
    have hentry : (Q_finᵀ *ᵥ w₀) k = (Qᵀ *ᵥ w₀) (finSuccSumEquiv n k) := by
      simp [Q_fin, Matrix.mulVec, dotProduct]
    rw [hentry, hQ_w₀]
  have hls : Q_finᵀ.IsLeastSquaresSol (WithLp.toLp 2 phi_fin) (WithLp.toLp 2 w₀) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq hQfin_w₀
  have hB_phi_le_w₀ : ‖B.toEuclideanLin (WithLp.toLp 2 phi_fin)‖ ≤ ‖WithLp.toLp 2 w₀‖ := by
    rw [← hB_eq_pinv]
    exact Matrix.norm_pinv_toEuclideanLin_le hls
  have hw₀_le : ‖WithLp.toLp 2 w₀‖ ≤ Λ * Real.sqrt 2 * (p + 1) := by
    have hw₀_form : w₀ = Fin.cases (∑ j : Fin (p + 1), lam j) (fun i ↦ lam i.succ) :=
      elemShiftInvMatrix_transpose_mulVec lam
    have hsum_abs : |∑ j : Fin (p + 1), lam j| ≤ ((p : ℝ) + 1) * Λ := by
      calc |∑ j : Fin (p + 1), lam j|
          ≤ ∑ j : Fin (p + 1), |lam j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin (p + 1), Λ := Finset.sum_le_sum fun j _ ↦ hlam_le j
        _ = ((p : ℝ) + 1) * Λ := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsum_sq_head : (∑ j : Fin (p + 1), lam j) ^ 2 ≤ (((p : ℝ) + 1) * Λ) ^ 2 := by
      rw [← sq_abs]
      exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hsum_abs
    have hsum_sq_tail : ∑ i : Fin p, lam i.succ ^ 2 ≤ (p : ℝ) * Λ ^ 2 := by
      calc ∑ i : Fin p, lam i.succ ^ 2
          ≤ ∑ _i : Fin p, Λ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs]
            exact (sq_le_sq₀ (abs_nonneg _) hΛ.le).mpr (hlam_le i.succ)
        _ = (p : ℝ) * Λ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
    have hsq : ‖WithLp.toLp 2 w₀‖ ^ 2 ≤ (Λ * Real.sqrt 2 * (p + 1)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp only [hw₀_form, Fin.cases_zero, Fin.cases_succ, Real.norm_eq_abs, sq_abs]
      have hp_nn : (0 : ℝ) ≤ p := Nat.cast_nonneg p
      have hΛ2_nn : 0 ≤ Λ ^ 2 := sq_nonneg Λ
      have hpoly : (((p : ℝ) + 1) * Λ) ^ 2 + (p : ℝ) * Λ ^ 2 ≤
          2 * ((p : ℝ) + 1) ^ 2 * Λ ^ 2 := by
        nlinarith
      have hrhs : (Λ * Real.sqrt 2 * ((p : ℝ) + 1)) ^ 2 = 2 * ((p : ℝ) + 1) ^ 2 * Λ ^ 2 := by
        calc (Λ * Real.sqrt 2 * ((p : ℝ) + 1)) ^ 2
            = (Real.sqrt 2) ^ 2 * ((p : ℝ) + 1) ^ 2 * Λ ^ 2 := by ring
          _ = 2 * ((p : ℝ) + 1) ^ 2 * Λ ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hprod_le : (1 / Real.sqrt (n + 1)) * ‖B.toEuclideanLin.toContinuousLinearMap‖ ≤
      Λ * Real.sqrt 2 * (p + 1) := by
    calc (1 / Real.sqrt (n + 1)) * ‖B.toEuclideanLin.toContinuousLinearMap‖
        ≤ |dotProduct vBar_fin phi_fin| * ‖B.toEuclideanLin.toContinuousLinearMap‖ :=
          mul_le_mul_of_nonneg_right hxBar_ge (norm_nonneg _)
      _ ≤ ‖B.toEuclideanLin (WithLp.toLp 2 phi_fin)‖ := hvBar_svd phi_fin
      _ ≤ ‖WithLp.toLp 2 w₀‖ := hB_phi_le_w₀
      _ ≤ Λ * Real.sqrt 2 * (p + 1) := hw₀_le
  have hsqrt_pos : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr (by positivity)
  have hQ_le : ‖Q_fin.pinv.toEuclideanLin.toContinuousLinearMap‖ ≤
      Λ * Real.sqrt (2 * (n + 1)) * (p + 1) := by
    rw [← hB_norm]
    have hmul := mul_le_mul_of_nonneg_left hprod_le hsqrt_pos.le
    have hlhs : Real.sqrt (n + 1) *
        ((1 / Real.sqrt (n + 1)) * ‖B.toEuclideanLin.toContinuousLinearMap‖) =
        ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
      field_simp [hsqrt_pos.ne']
    have hrhs : Real.sqrt (n + 1) * (Λ * Real.sqrt 2 * (p + 1)) =
        Λ * Real.sqrt (2 * (n + 1)) * (p + 1) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    linarith
  exact hA_le_Q.trans hQ_le

end MFNPseudoinverseBounds

/-! ### 3. Combined Error-Bound Corollaries under $\Lambda$-Poisedness -/

section CombinedTableBounds

/-- Combined local function-value, gradient, and Hessian error bounds on $\overline{B}(y^0, \delta)$
for a determined linear model $m \in \mathcal{P}_n^1(\mathbb{R})$ over a $\Lambda$-poised sample
set with $\kappa \delta^2$-accurate interpolation. -/
theorem table_linear_determined_bounds {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (φ : Module.Basis (Fin (n + 1)) ℝ (polynomialsDegLE (Fin n) 1))
    {δ L Λ κ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hΛ : 0 < Λ) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (n + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hpoised : IsDetLambdaPoised
      (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y (Metric.closedBall (y 0) δ) Λ)
    (hm : m ∈ polynomialsDegLE (Fin n) 1)
    (hinterp : ∀ j : Fin (n + 1), |m (y j) - f (y j)| ≤ κ * δ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (y 0) δ) :
    |m x - f x| ≤ (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * Λ * n) * δ ^ 2 ∧
    ‖∇ m x - ∇ f x‖ ≤ (L + (1 / 2 * L + 2 * κ) * Λ * n) * δ ∧
    ‖Optimization.gradHessian m x‖ = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, ?_, ?_⟩
    · rw [Subsingleton.elim x (y 0)]
      have h0 := hinterp 0
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hnn : 0 ≤ 1 / 2 * L * δ ^ 2 := by positivity
      linarith
    · rw [Subsingleton.elim (∇ m x - ∇ f x) 0, norm_zero]
      positivity
    · rw [Subsingleton.elim (Optimization.gradHessian m x) 0, norm_zero]
  · obtain ⟨hunit, hinv⟩ := norm_inv_scaledLinearStepMatrix_le hΛ hδ φ hpoised
    have hκL : 0 < Λ * Real.sqrt n :=
      mul_pos hΛ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    obtain ⟨hhess, hgrad, hval⟩ :=
      determined_linear_error_bounds hδ hL hκL hκ hball hy hdiff hlip hunit hinv hm hinterp hx
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
    refine ⟨?_, ?_, hhess⟩
    · rw [abs_sub_comm]
      calc |f x - m x|
          ≤ (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * (Λ * Real.sqrt n) * Real.sqrt n) * δ ^ 2 := hval
        _ = (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * Λ * (Real.sqrt n * Real.sqrt n)) * δ ^ 2 := by
            ring
        _ = (1 / 2 * L + κ + (1 / 2 * L + 2 * κ) * Λ * n) * δ ^ 2 := by rw [hsq]
    · rw [norm_sub_rev]
      calc ‖∇ f x - ∇ m x‖
          ≤ (L + (1 / 2 * L + 2 * κ) * (Λ * Real.sqrt n) * Real.sqrt n) * δ := hgrad
        _ = (L + (1 / 2 * L + 2 * κ) * Λ * (Real.sqrt n * Real.sqrt n)) * δ := by ring
        _ = (L + (1 / 2 * L + 2 * κ) * Λ * n) * δ := by rw [hsq]

/-- Combined local function-value, gradient, and Hessian error bounds on $\overline{B}(y^0, \delta)$
for a determined quadratic model $m \in \mathcal{P}_n^2(\mathbb{R})$ over a $\Lambda$-poised sample
set with $\kappa \delta^2$-accurate interpolation. -/
theorem table_quadratic_determined_bounds {n : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (quadDim n + 1) → EuclideanSpace ℝ (Fin n)}
    (φ : Module.Basis (Fin (quadDim n + 1)) ℝ (polynomialsDegLE (Fin n) 2))
    {δ L Λ κ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hΛ : 0 < Λ) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (quadDim n + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hpoised : IsDetLambdaPoised
      (fun k x ↦ (φ k : EuclideanSpace ℝ (Fin n) → ℝ) x) y (Metric.closedBall (y 0) δ) Λ)
    (hm : m ∈ polynomialsDegLE (Fin n) 2)
    (hinterp : ∀ j : Fin (quadDim n + 1), |m (y j) - f (y j)| ≤ κ * δ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (y 0) δ) :
    |m x - f x| ≤
      (1 / 2 * L + κ +
        4 * Λ * Real.sqrt ((quadDim n : ℝ) * (quadDim n + 1) ^ 3) *
          (2 + 3 * Real.sqrt 2) * (κ + L)) * δ ^ 2 ∧
    ‖∇ m x - ∇ f x‖ ≤
      8 * Λ * Real.sqrt ((quadDim n : ℝ) * (quadDim n + 1) ^ 3) *
        (1 + Real.sqrt 2) * (κ + L) * δ ∧
    ‖Optimization.gradHessian m x‖ ≤
      8 * Λ * Real.sqrt (2 * (quadDim n : ℝ) * (quadDim n + 1) ^ 3) * (κ + L) := by
  obtain ⟨hunit, hinv⟩ := norm_inv_scaledQuadStepMatrix_le hΛ hδ φ hpoised
  let κQ : ℝ := 4 * Λ * Real.sqrt ((quadDim n + 1) ^ 3)
  have hκQ : 0 < κQ := by
    dsimp only [κQ]
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr (by positivity))
  obtain ⟨hhess, hgrad, hval⟩ :=
    determined_quadratic_error_bounds hδ hL hκQ hκ hball hy hdiff hlip hunit hinv hm hinterp hx
  have hsqrt1 : Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) * Real.sqrt (quadDim n) =
      Real.sqrt ((quadDim n : ℝ) * (quadDim n + 1) ^ 3) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((quadDim n : ℝ) + 1) ^ 3)]
    congr 1
    ring
  have hsqrt2 : Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) * Real.sqrt (2 * quadDim n) =
      Real.sqrt (2 * (quadDim n : ℝ) * (quadDim n + 1) ^ 3) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ ((quadDim n : ℝ) + 1) ^ 3)]
    congr 1
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_sub_comm]
    calc |f x - m x|
        ≤ (1 / 2 * L + κ + κQ * Real.sqrt (quadDim n) * (2 + 3 * Real.sqrt 2) * (κ + L)) *
            δ ^ 2 := hval
      _ = (1 / 2 * L + κ + 4 * Λ *
            (Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) * Real.sqrt (quadDim n)) *
            (2 + 3 * Real.sqrt 2) * (κ + L)) * δ ^ 2 := by
          dsimp only [κQ]
          ring
      _ = (1 / 2 * L + κ + 4 * Λ * Real.sqrt ((quadDim n : ℝ) * (quadDim n + 1) ^ 3) *
            (2 + 3 * Real.sqrt 2) * (κ + L)) * δ ^ 2 := by rw [hsqrt1]
  · rw [norm_sub_rev]
    calc ‖∇ f x - ∇ m x‖
        ≤ 2 * κQ * Real.sqrt (quadDim n) * (1 + Real.sqrt 2) * (κ + L) * δ := hgrad
      _ = 8 * Λ * (Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) * Real.sqrt (quadDim n)) *
            (1 + Real.sqrt 2) * (κ + L) * δ := by
          dsimp only [κQ]
          ring
      _ = 8 * Λ * Real.sqrt ((quadDim n : ℝ) * (quadDim n + 1) ^ 3) *
            (1 + Real.sqrt 2) * (κ + L) * δ := by rw [hsqrt1]
  · calc ‖Optimization.gradHessian m x‖
        ≤ 2 * κQ * Real.sqrt (2 * quadDim n) * (κ + L) := hhess
      _ = 8 * Λ * (Real.sqrt (((quadDim n : ℝ) + 1) ^ 3) * Real.sqrt (2 * quadDim n)) *
            (κ + L) := by
          dsimp only [κQ]
          ring
      _ = 8 * Λ * Real.sqrt (2 * (quadDim n : ℝ) * (quadDim n + 1) ^ 3) * (κ + L) := by
          rw [hsqrt2]

/-- Combined local function-value, gradient, and Hessian error bounds on $\overline{B}(y^0, \delta)$
for a relaxed minimum Frobenius norm quadratic model `relaxedMFNModel y γ` over an MFN
$\Lambda$-poised sample set with $\kappa \delta^2$-accurate interpolation. -/
theorem table_mfn_underdetermined_bounds {n p : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    {γ : Fin (p + 1) → ℝ}
    {δ δ_max L Λ κ : ℝ}
    (hδ : 0 < δ) (hδmax : 0 < δ_max) (hL : 0 ≤ L) (hΛ : 0 < Λ) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (p + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hpoised : IsMFNLambdaPoised y (Metric.closedBall (y 0) δ) Λ)
    (hinterp : ∀ j : Fin (p + 1), |relaxedMFNModel y γ (y j) - f (y j)| ≤ κ * δ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (y 0) δ) :
    |relaxedMFNModel y γ x - f x| ≤
      (1 / 2 * (L + (κ + L / 2) * Λ *
          (4 * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2)) + κ +
        2 * Λ * Real.sqrt (2 * p * (n + 1)) * (p + 1) *
          (L + κ + (κ + L / 2) * Λ *
            (3 * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2))) *
        δ ^ 2 ∧
    ‖∇ (relaxedMFNModel y γ) x - ∇ f x‖ ≤
      2 * Λ * Real.sqrt (2 * p * (n + 1)) * (p + 1) *
        (L + κ + (κ + L / 2) * Λ *
          (3 * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2)) * δ ∧
    ‖Optimization.gradHessian (relaxedMFNModel y γ) x‖ ≤
      (κ + L / 2) * Λ *
        (4 * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2) := by
  let κs : ℝ := Λ * Real.sqrt (2 * (n + 1)) * (p + 1)
  let κH : ℝ := (κ + L / 2) *
    (4 * Λ * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2)
  have hc_pos : 0 < mfnScaleConst δ_max := mfnScaleConst_pos hδmax
  have hκs : 0 < κs := by
    dsimp only [κs]
    exact mul_pos (mul_pos hΛ (Real.sqrt_pos.mpr (by positivity))) (by positivity)
  have hκH : 0 ≤ κH := by
    dsimp only [κH]
    positivity
  have hinj : Function.Injective (subdetStepMatrix y).mulVec :=
    hpoised.1.mulVec_subdetStepMatrix_injective
  have hpinv : ‖(scaledSubdetStepMatrix y δ).pinv.toEuclideanLin.toContinuousLinearMap‖ ≤ κs :=
    mfn_pseudoinverse_norm_le hδ hΛ hpoised
  have hm : relaxedMFNModel y γ ∈ polynomialsDegLE (Fin n) 2 :=
    relaxedMFNModel_mem_polynomialsDegLE y γ
  have hH_all : ∀ z ∈ Metric.closedBall (y 0) δ,
      ‖Optimization.gradHessian (relaxedMFNModel y γ) z‖ ≤ κH := fun z _ ↦
    mfn_hessian_norm_le hδ hδmax hL hΛ hκ hball hy hdiff hlip hpoised hinterp z
  obtain ⟨hval, hgrad⟩ := underdetermined_quadratic_error_bounds
    hδ hL hκs hκH hκ hball hy hdiff hlip hinj hpinv hm hH_all hinterp hx
  have hsqrt_pn : Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt p =
      Real.sqrt (2 * p * (n + 1)) := by
    rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * ((n : ℝ) + 1))]
    congr 1
    ring
  have hκs_eq : 2 * κs * Real.sqrt p =
      2 * Λ * Real.sqrt (2 * p * (n + 1)) * (p + 1) := by
    dsimp only [κs]
    calc 2 * (Λ * Real.sqrt (2 * (n + 1)) * (p + 1)) * Real.sqrt p
        = 2 * Λ * (Real.sqrt (2 * ((n : ℝ) + 1)) * Real.sqrt p) * (p + 1) := by ring
      _ = 2 * Λ * Real.sqrt (2 * p * (n + 1)) * (p + 1) := by rw [hsqrt_pn]
  have hκH_eq : κH = (κ + L / 2) * Λ *
      (4 * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2) := by
    dsimp only [κH]
    ring
  have hκH_three_quarters : 3 / 4 * κH = (κ + L / 2) * Λ *
      (3 * (p + 1) * Real.sqrt (2 * (quadDim n + 1)) / mfnScaleConst δ_max ^ 2) := by
    dsimp only [κH]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_sub_comm, ← hκH_eq, ← hκs_eq, ← hκH_three_quarters]
    exact hval
  · rw [norm_sub_rev, ← hκs_eq, ← hκH_three_quarters]
    exact hgrad
  · rw [← hκH_eq]
    exact mfn_hessian_norm_le hδ hδmax hL hΛ hκ hball hy hdiff hlip hpoised hinterp x

end CombinedTableBounds

end Papers.arxiv_2205_11358
