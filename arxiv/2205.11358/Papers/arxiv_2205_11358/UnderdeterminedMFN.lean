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

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Papers.arxiv_2205_11358.NaturalBasis

import PaperLib.Analysis.Matrix.CompactSVD
import PaperLib.NumericalAnalysis.LinearAlgebra.NumericalRank
import PaperLib.Optimization.NonlinearProgramming.MeritFunction

/-!
# Underdetermined Quadratic Models and Minimum Frobenius Norm Interpolation

This module formalizes the error analysis of underdetermined quadratic interpolation models,
minimum Frobenius norm (MFN) KKT systems, MFN Lagrange polynomials, relaxed MFN models, and MFN
$\Lambda$-poisedness from Schwertner and Sobral (`arXiv:2205.11358v2`), proved under standard Lean
axioms:

1. **Underdetermined model and gradient error bounds** (`underdetermined_quadratic_error_bounds`):
   uniform function-value and gradient error bounds on $\overline{B}(y^0, \delta)$ under
   Lipschitz-continuous $\nabla f$, full column rank of $\mathbf{L}_s$, Moore–Penrose pseudoinverse
   bound $\lVert \hat{\mathbf{L}}_s^\dagger \rVert \le \kappa_s$, Hessian bound
   $\lVert \mathbf{H} \rVert \le \kappa_H$, and relaxed interpolation error $\kappa \delta^2$.
2. **Minimum Frobenius norm KKT matrix and poisedness** (`mfnKKTMatrix`, `IsMFNPoised`):
   symmetry of $\mathbf{F}(\overline{\phi}, \mathcal{Y})$, equivalence with full column rank of
   $\mathbf{M}(\overline{\phi}_L, \mathcal{Y})$ and positive definiteness of
   $\mathbf{M}(\overline{\phi}_Q, \mathcal{Y}) \mathbf{M}(\overline{\phi}_Q, \mathcal{Y})^T$ on
   $\ker \mathbf{M}(\overline{\phi}_L, \mathcal{Y})^T$, and deduced full column rank of
   $\mathbf{L}_s$.
3. **MFN Lagrange polynomials and relaxed MFN models** (`IsMFNLagrangeCoeff`, `mfnLagrangePoly`,
   `relaxedMFNModel`): exact KKT characterization, closed-form KKT representation and uniqueness
   under MFN poisedness, Kronecker interpolation at sample points, reproduction of affine
   polynomials in `TauCeti.polynomialsDegLE (Fin n) 1`, and relaxed MFN model properties.
4. **MFN $\Lambda$-poisedness, duality, and shift/scale invariance** (`IsMFNMultiplierSol`,
   `IsMFNLambdaPoised`, `IsMFNPoised.isMFNMultiplierSol_iff_eq_mfnLagrangePoly`,
   `isMFNPoised_scaled_iff`, `isMFNLambdaPoised_scaled_iff`): KKT duality identifying the
   minimum-residual multiplier solution $\lambda_j(x)$ with $\ell_j(x)$ and invariance of MFN
   poisedness and $\Lambda$-poisedness under translation by $y^0$ and scaling by $\delta > 0$.

## Main declarations

- `underdetermined_quadratic_error_bounds`
- `mfnKKTMatrix`, `mfnKKTMatrix_isSymm`, `IsMFNPoised`
- `IsMFNPoised.mulVec_sampleLinearMatrix_injective`, `IsMFNPoised.mulVec_subdetStepMatrix_injective`
- `IsMFNPoised.posDef_on_ker_transpose`, `isMFNPoised_iff_injective_and_posDef`
- `IsMFNLagrangeCoeff`, `isMFNLagrangeCoeff_iff_exists_kkt`
- `mfnLagrangeLinearCoeff`, `mfnLagrangeQuadCoeff`, `mfnLagrangePoly`
- `IsMFNPoised.isMFNLagrangeCoeff`, `IsMFNPoised.mfnLagrangePoly_apply_sample`
- `IsMFNPoised.sum_mfnLagrangePoly_mul_eq_of_mem_polynomialsDegLE_one`, `relaxedMFNModel`
- `IsMFNMultiplierSol`, `IsMFNLambdaPoised`, `IsMFNPoised.isMFNMultiplierSol_iff_eq_mfnLagrangePoly`
- `isMFNPoised_scaled_iff`, `isMFNLambdaPoised_scaled_iff`

## Source correspondence

- `arxiv_paper.tex` (`arXiv:2205.11358v2`):
  - Section 3 (`\label{sec:underdetermined}`, L264–284): `\label{teo_limitantes_subdeterminada}`
    (`underdetermined_quadratic_error_bounds`).
  - Section 3.1 (L286–339): `\eqref{eq_definicao_alpha_mfn}`, $\mathbf{F}(\overline{\phi},
    \mathcal{Y})$ (`mfnKKTMatrix`), MFN poisedness (`IsMFNPoised`), and full-column-rank remarks
    (L310–332).
  - Section 3.1 (L365–380): `\label{def_mfn_lag_poly}` (`IsMFNLagrangeCoeff`, `mfnLagrangePoly`)
    and `\eqref{eq_relaxed_mfn_pol}` (`relaxedMFNModel`).
  - Section 3.1 (L384–393, L447–451): `\label{def_mfn_lambda_poised}` (`IsMFNMultiplierSol`,
    `IsMFNLambdaPoised`), Lagrange–multiplier duality, and shift/scale invariance.

## Formalization Notes

None in this module.
-/

@[expose] public section

noncomputable section

open Finset Set TauCeti
open scoped ComplexOrder Gradient InnerProductSpace Matrix

namespace Papers.arxiv_2205_11358

/-! ### 1. Error Bounds for General Underdetermined Quadratic Models -/

section UnderdeterminedErrorBounds

private lemma abs_taylor_remainder_closedBall {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y₀ z : EuclideanSpace ℝ (Fin n)} {δ L : ℝ}
    (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hball : Metric.closedBall y₀ δ ⊆ 𝒳)
    (hz : z ∈ Metric.closedBall y₀ δ) (hdiff : ∀ w ∈ 𝒳, DifferentiableAt ℝ f w)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖) :
    |f z - f y₀ - ⟪∇ f y₀, z - y₀⟫_ℝ| ≤ (L / 2) * δ ^ 2 := by
  have hy₀ : y₀ ∈ Metric.closedBall y₀ δ := Metric.mem_closedBall_self hδ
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
  exact hrem.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hδ).mpr hdist)
    (by positivity))

private lemma opNorm_scaledSubdetStepMatrix_le_sqrt {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} {δ : ℝ} (hδ : 0 < δ)
    (hy : ∀ j : Fin (p + 1), y j ∈ Metric.closedBall (y 0) δ) :
    ‖(scaledSubdetStepMatrix y δ).toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt p := by
  refine (Matrix.l2_opNorm_le_sqrt_sum_sq_entries (scaledSubdetStepMatrix y δ)).trans ?_
  have hrow : ∀ i : Fin p, ∑ j : Fin n, scaledSubdetStepMatrix y δ i j ^ 2 ≤ 1 := fun i ↦ by
    have hsum : ∑ j : Fin n, scaledSubdetStepMatrix y δ i j ^ 2 =
        (δ⁻¹) ^ 2 * ‖y (Fin.succ i) - y 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [scaledSubdetStepMatrix_apply, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]; ring
    have hdist : ‖y (Fin.succ i) - y 0‖ ≤ δ := by
      simpa [dist_eq_norm] using Metric.mem_closedBall.mp (hy (Fin.succ i))
    calc ∑ j : Fin n, scaledSubdetStepMatrix y δ i j ^ 2
        = (δ⁻¹) ^ 2 * ‖y (Fin.succ i) - y 0‖ ^ 2 := hsum
      _ ≤ (δ⁻¹) ^ 2 * δ ^ 2 :=
          mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) hδ.le).mpr hdist) (sq_nonneg _)
      _ = 1 := by field_simp [hδ.ne']
  have htot : ∑ i : Fin p, ∑ j : Fin n, scaledSubdetStepMatrix y δ i j ^ 2 ≤ p :=
    (Finset.sum_le_sum fun i _ ↦ hrow i).trans (by simp)
  exact Real.sqrt_le_sqrt htot

private lemma abs_four_sum_le (a b c d : ℝ) :
    |a - b + c + (1 / 2 : ℝ) * d| ≤ |a| + |b| + |c| + (1 / 2 : ℝ) * |d| := by
  calc |a - b + c + (1 / 2 : ℝ) * d|
      ≤ |a - b + c| + |(1 / 2 : ℝ) * d| := abs_add_le _ _
    _ ≤ (|a - b| + |c|) + |(1 / 2 : ℝ) * d| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (|a| + |b| + |c|) + (1 / 2 : ℝ) * |d| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        have hab : |a - b| ≤ |a| + |b| := by
          simpa only [sub_eq_add_neg, abs_neg] using abs_add_le a (-b)
        linarith
    _ = |a| + |b| + |c| + (1 / 2 : ℝ) * |d| := by ring

/-- Uniform function-value and gradient error bounds on `Metric.closedBall (y 0) δ` for an
underdetermined quadratic model `m ∈ polynomialsDegLE (Fin n) 2` approximately interpolating `f`
within `κ * δ ^ 2` when `subdetStepMatrix y` has full column rank, the pseudoinverse of
`scaledSubdetStepMatrix y δ` is bounded by `κs`, and the Hessian of `m` is bounded by `κH`. -/
theorem underdetermined_quadratic_error_bounds {n p : ℕ}
    {f m : EuclideanSpace ℝ (Fin n) → ℝ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin n))}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    {δ L κs κH κ : ℝ}
    (hδ : 0 < δ) (hL : 0 ≤ L) (hκs : 0 < κs) (hκH : 0 ≤ κH) (hκ : 0 ≤ κ)
    (hball : Metric.closedBall (y 0) δ ⊆ 𝒳)
    (hy : ∀ j : Fin (p + 1), y j ∈ Metric.closedBall (y 0) δ)
    (hdiff : ∀ z ∈ 𝒳, DifferentiableAt ℝ f z)
    (hlip : ∀ u ∈ 𝒳, ∀ v ∈ 𝒳, ‖∇ f u - ∇ f v‖ ≤ L * ‖u - v‖)
    (hinj : Function.Injective (subdetStepMatrix y).mulVec)
    (hpinv : ‖(scaledSubdetStepMatrix y δ).pinv.toEuclideanLin.toContinuousLinearMap‖ ≤ κs)
    (hm : m ∈ polynomialsDegLE (Fin n) 2)
    (hH : ∀ z ∈ Metric.closedBall (y 0) δ, ‖Optimization.gradHessian m z‖ ≤ κH)
    (hinterp : ∀ j : Fin (p + 1), |m (y j) - f (y j)| ≤ κ * δ ^ 2)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall (y 0) δ) :
    |f x - m x| ≤
      (1 / 2 * (L + κH) + κ + 2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH)) * δ ^ 2 ∧
    ‖∇ f x - ∇ m x‖ ≤ 2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH) * δ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hx0 : x = y 0 := Subsingleton.elim x (y 0)
    have hg0 : ∇ f x - ∇ m x = 0 := Subsingleton.elim _ 0
    rw [hg0, hx0, norm_zero, abs_sub_comm]
    have h0 := hinterp 0
    have hnn : 0 ≤ (1 / 2 * (L + κH) + 2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH)) * δ ^ 2 :=
      by positivity
    exact ⟨by linarith, by positivity⟩
  · obtain ⟨αL, αQ, rfl⟩ := exists_evalFull_eq_of_mem_polynomialsDegLE_two hm
    let H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      (symMatOfQuadCoeff αQ).toEuclideanLin.toContinuousLinearMap
    have hH_norm : ‖H‖ ≤ κH := by
      simpa only [H, ← gradHessian_evalFull αL αQ (y 0)] using
        hH (y 0) (Metric.mem_closedBall_self hδ.le)
    have hH_quad : ∀ d : EuclideanSpace ℝ (Fin n), ‖d‖ ≤ δ → |⟪d, H d⟫_ℝ| ≤ κH * δ ^ 2 := by
      intro d hd
      calc |⟪d, H d⟫_ℝ| ≤ ‖d‖ * ‖H d‖ := abs_real_inner_le_norm d (H d)
        _ ≤ ‖d‖ * (‖H‖ * ‖d‖) := mul_le_mul_of_nonneg_left (H.le_opNorm d) (norm_nonneg d)
        _ = ‖H‖ * ‖d‖ ^ 2 := by ring
        _ ≤ κH * δ ^ 2 :=
          mul_le_mul hH_norm ((sq_le_sq₀ (norm_nonneg d) hδ.le).mpr hd) (sq_nonneg _) hκH
    let A := scaledSubdetStepMatrix y δ
    have hinjA : Function.Injective A.mulVec := fun u v huv ↦ by
      simp only [A, scaledSubdetStepMatrix_def, Matrix.smul_mulVec] at huv
      exact hinj (smul_right_injective _ (inv_ne_zero hδ.ne') huv)
    have hpinv_left : A.pinv * A = 1 := Matrix.pinv_mul_self_eq_one_of_mulVec_injective hinjA
    have hpinv_apply : ∀ w : EuclideanSpace ℝ (Fin n),
        A.pinv.toEuclideanLin (A.toEuclideanLin w) = w := fun w ↦ by
      change Matrix.toLpLin 2 2 A.pinv (Matrix.toLpLin 2 2 A w) = w
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hpinv_left, Matrix.toLpLin_one,
        LinearMap.id_apply]
    let eg : EuclideanSpace ℝ (Fin n) := ∇ f (y 0) - ∇ (evalFull αL αQ) (y 0)
    have hAeg_entry : ∀ i : Fin p,
        |(A.toEuclideanLin eg) i| ≤ (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ := fun i ↦ by
      let di : EuclideanSpace ℝ (Fin n) := y (Fin.succ i) - y 0
      have hdi_norm : ‖di‖ ≤ δ := by
        simpa [di, dist_eq_norm] using Metric.mem_closedBall.mp (hy (Fin.succ i))
      have hentry : (A.toEuclideanLin eg) i = δ⁻¹ * ⟪eg, di⟫_ℝ := by
        change (A *ᵥ eg.ofLp) i = δ⁻¹ * ⟪eg, di⟫_ℝ
        rw [Matrix.mulVec, dotProduct, PiLp.inner_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [A, scaledSubdetStepMatrix_apply, RCLike.inner_apply, conj_trivial, di,
          PiLp.sub_apply]; ring
      have hmodel_diff := evalFull_sub_eq αL αQ (y 0) (y (Fin.succ i))
      change evalFull αL αQ (y (Fin.succ i)) - evalFull αL αQ (y 0) =
        ⟪∇ (evalFull αL αQ) (y 0), di⟫_ℝ + (1 / 2 : ℝ) * ⟪di, H di⟫_ℝ at hmodel_diff
      have hinner_eq : ⟪eg, di⟫_ℝ =
          -(f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), di⟫_ℝ) -
            (evalFull αL αQ (y (Fin.succ i)) - f (y (Fin.succ i))) +
            (evalFull αL αQ (y 0) - f (y 0)) + (1 / 2 : ℝ) * ⟪di, H di⟫_ℝ := by
        have hsub : ⟪eg, di⟫_ℝ = ⟪∇ f (y 0), di⟫_ℝ - ⟪∇ (evalFull αL αQ) (y 0), di⟫_ℝ :=
          inner_sub_left _ _ _
        linarith
      have hrem_i := abs_taylor_remainder_closedBall hδ.le hL hball (hy (Fin.succ i)) hdiff hlip
      have hint_i := hinterp (Fin.succ i)
      have hint_0 := hinterp 0
      have hH_i := hH_quad di hdi_norm
      have habs_inner : |⟪eg, di⟫_ℝ| ≤ (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ^ 2 := by
        have htri := abs_four_sum_le (-(f (y (Fin.succ i)) - f (y 0) - ⟪∇ f (y 0), di⟫_ℝ))
          (evalFull αL αQ (y (Fin.succ i)) - f (y (Fin.succ i)))
          (evalFull αL αQ (y 0) - f (y 0)) ⟪di, H di⟫_ℝ
        rw [abs_neg] at htri
        rw [hinner_eq]
        linarith
      rw [hentry, abs_mul, abs_of_pos (inv_pos.mpr hδ)]
      calc δ⁻¹ * |⟪eg, di⟫_ℝ|
          ≤ δ⁻¹ * ((2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ^ 2) :=
            mul_le_mul_of_nonneg_left habs_inner (inv_nonneg.mpr hδ.le)
        _ = (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ := by field_simp [hδ.ne']
    have hAeg_norm : ‖A.toEuclideanLin eg‖ ≤
        Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ := by
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [EuclideanSpace.norm_sq_eq]
      have hsum_le : ∑ i : Fin p, ‖(A.toEuclideanLin eg) i‖ ^ 2 ≤
          ∑ _i : Fin p, ((2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hAeg_entry i)
      have hsqp : (Real.sqrt p) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
      calc ∑ i : Fin p, ‖(A.toEuclideanLin eg) i‖ ^ 2
          ≤ p * ((2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ) ^ 2 := by simpa using hsum_le
        _ = (Real.sqrt p) ^ 2 * ((2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ) ^ 2 := by rw [hsqp]
        _ = (Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ) ^ 2 := by ring
    have heg_norm : ‖eg‖ ≤ κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ := by
      calc ‖eg‖ = ‖A.pinv.toEuclideanLin.toContinuousLinearMap (A.toEuclideanLin eg)‖ := by
            rw [LinearMap.coe_toContinuousLinearMap', hpinv_apply]
        _ ≤ ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ * ‖A.toEuclideanLin eg‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ κs * (Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ) :=
            mul_le_mul hpinv hAeg_norm (norm_nonneg _) hκs.le
        _ = κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ := by ring
    have hone_le : 1 ≤ κs * Real.sqrt p := by
      let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
      have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
      have hA_op : ‖A.toEuclideanLin.toContinuousLinearMap‖ ≤ Real.sqrt p :=
        opNorm_scaledSubdetStepMatrix_le_sqrt hδ hy
      calc (1 : ℝ) = ‖e0‖ := he0_norm.symm
        _ = ‖A.pinv.toEuclideanLin.toContinuousLinearMap
              (A.toEuclideanLin.toContinuousLinearMap e0)‖ := by
            simp only [LinearMap.coe_toContinuousLinearMap', hpinv_apply]
        _ ≤ ‖A.pinv.toEuclideanLin.toContinuousLinearMap‖ *
              (‖A.toEuclideanLin.toContinuousLinearMap‖ * ‖e0‖) :=
            (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ ≤ κs * (Real.sqrt p * 1) := by
            rw [he0_norm]
            exact mul_le_mul hpinv (mul_le_mul_of_nonneg_right hA_op zero_le_one)
              (by positivity) hκs.le
        _ = κs * Real.sqrt p := by ring
    let dx : EuclideanSpace ℝ (Fin n) := x - y 0
    have hdx_norm : ‖dx‖ ≤ δ := by simpa [dx, dist_eq_norm] using Metric.mem_closedBall.mp hx
    constructor
    · have hmodel_x := evalFull_sub_eq αL αQ (y 0) x
      change evalFull αL αQ x - evalFull αL αQ (y 0) =
        ⟪∇ (evalFull αL αQ) (y 0), dx⟫_ℝ + (1 / 2 : ℝ) * ⟪dx, H dx⟫_ℝ at hmodel_x
      have hdecomp : f x - evalFull αL αQ x =
          (f x - f (y 0) - ⟪∇ f (y 0), dx⟫_ℝ) - (evalFull αL αQ (y 0) - f (y 0)) +
            ⟪eg, dx⟫_ℝ + (1 / 2 : ℝ) * (-⟪dx, H dx⟫_ℝ) := by
        have hsub : ⟪eg, dx⟫_ℝ = ⟪∇ f (y 0), dx⟫_ℝ - ⟪∇ (evalFull αL αQ) (y 0), dx⟫_ℝ :=
          inner_sub_left _ _ _
        linarith
      have hrem_x := abs_taylor_remainder_closedBall hδ.le hL hball hx hdiff hlip
      have hint_0 := hinterp 0
      have hH_x := hH_quad dx hdx_norm
      have heg_dx : |⟪eg, dx⟫_ℝ| ≤
          κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ^ 2 := by
        calc |⟪eg, dx⟫_ℝ| ≤ ‖eg‖ * ‖dx‖ := abs_real_inner_le_norm eg dx
          _ ≤ (κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ) * δ :=
              mul_le_mul heg_norm hdx_norm (norm_nonneg _) (by positivity)
          _ = κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ^ 2 := by ring
      have htri := abs_four_sum_le (f x - f (y 0) - ⟪∇ f (y 0), dx⟫_ℝ)
        (evalFull αL αQ (y 0) - f (y 0)) ⟪eg, dx⟫_ℝ (-⟪dx, H dx⟫_ℝ)
      rw [abs_neg, ← hdecomp] at htri
      have hcoef : κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ^ 2 ≤
          2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH) * δ ^ 2 := by
        have h1 : 2 * κ + 1 / 2 * L + 1 / 2 * κH ≤ 2 * (L + κ + 3 / 4 * κH) := by linarith
        calc κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ^ 2
            = (κs * Real.sqrt p * δ ^ 2) * (2 * κ + 1 / 2 * L + 1 / 2 * κH) := by ring
          _ ≤ (κs * Real.sqrt p * δ ^ 2) * (2 * (L + κ + 3 / 4 * κH)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH) * δ ^ 2 := by ring
      linarith
    · have hgrad_m : ∇ (evalFull αL αQ) x - ∇ (evalFull αL αQ) (y 0) = H dx := by
        rw [gradient_evalFull, gradient_evalFull, add_sub_add_left_eq_sub, ← map_sub]; rfl
      have hgrad_decomp : ∇ f x - ∇ (evalFull αL αQ) x = (∇ f x - ∇ f (y 0)) + eg - H dx := by
        rw [← hgrad_m]; dsimp only [eg]; abel
      have hlip_x : ‖∇ f x - ∇ f (y 0)‖ ≤ L * δ :=
        (hlip x (hball hx) (y 0) (hball (Metric.mem_closedBall_self hδ.le))).trans
          (mul_le_mul_of_nonneg_left hdx_norm hL)
      have hH_dx : ‖H dx‖ ≤ κH * δ :=
        (H.le_opNorm dx).trans (mul_le_mul hH_norm hdx_norm (norm_nonneg _) hκH)
      have hnorm_tri : ‖∇ f x - ∇ (evalFull αL αQ) x‖ ≤ (L + κH) * δ + ‖eg‖ := by
        rw [hgrad_decomp]
        calc ‖(∇ f x - ∇ f (y 0)) + eg - H dx‖
            ≤ ‖(∇ f x - ∇ f (y 0)) + eg‖ + ‖H dx‖ := norm_sub_le _ _
          _ ≤ (‖∇ f x - ∇ f (y 0)‖ + ‖eg‖) + ‖H dx‖ := add_le_add (norm_add_le _ _) le_rfl
          _ ≤ (L + κH) * δ + ‖eg‖ := by linarith
      have hscale_LH : (L + κH) * δ ≤ κs * Real.sqrt p * (L + κH) * δ := by
        calc (L + κH) * δ = 1 * ((L + κH) * δ) := (one_mul _).symm
          _ ≤ (κs * Real.sqrt p) * ((L + κH) * δ) :=
              mul_le_mul_of_nonneg_right hone_le (by positivity)
          _ = κs * Real.sqrt p * (L + κH) * δ := by ring
      have hcomb : κs * Real.sqrt p * (L + κH) * δ +
          κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ ≤
          2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH) * δ := by
        have h1 : (L + κH) + (2 * κ + 1 / 2 * L + 1 / 2 * κH) ≤
            2 * (L + κ + 3 / 4 * κH) := by linarith
        calc κs * Real.sqrt p * (L + κH) * δ +
              κs * Real.sqrt p * (2 * κ + 1 / 2 * L + 1 / 2 * κH) * δ
            = (κs * Real.sqrt p * δ) * ((L + κH) + (2 * κ + 1 / 2 * L + 1 / 2 * κH)) := by ring
          _ ≤ (κs * Real.sqrt p * δ) * (2 * (L + κ + 3 / 4 * κH)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 2 * κs * Real.sqrt p * (L + κ + 3 / 4 * κH) * δ := by ring
      linarith

end UnderdeterminedErrorBounds

/-! ### 2. Minimum Frobenius Norm KKT Matrix and MFN Poisedness -/

section MFNKKTAndPoisedness

private lemma dotProduct_mulVec_right {r s : Type*} [Fintype r] [Fintype s]
    (M : Matrix r s ℝ) (u : r → ℝ) (v : s → ℝ) :
    dotProduct u (M *ᵥ v) = dotProduct (Mᵀ *ᵥ u) v := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Saddle-point KKT matrix $\mathbf{F}(\overline{\phi}, \mathcal{Y}) =
\begin{pmatrix} \mathbf{M}_Q \mathbf{M}_Q^T & \mathbf{M}_L \\ \mathbf{M}_L^T & 0 \end{pmatrix}$
governing existence and uniqueness of minimum Frobenius norm quadratic interpolation models. -/
def mfnKKTMatrix {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (p + 1) ⊕ (Fin 1 ⊕ Fin n)) (Fin (p + 1) ⊕ (Fin 1 ⊕ Fin n)) ℝ :=
  Matrix.fromBlocks
    (sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) (sampleLinearMatrix y)
    (sampleLinearMatrix y)ᵀ 0

/-- Definitional formula for `mfnKKTMatrix`. -/
theorem mfnKKTMatrix_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    mfnKKTMatrix y = Matrix.fromBlocks
      (sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) (sampleLinearMatrix y)
      (sampleLinearMatrix y)ᵀ 0 := rfl

/-- The minimum Frobenius norm KKT matrix `mfnKKTMatrix y` is symmetric. -/
lemma mfnKKTMatrix_isSymm {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    (mfnKKTMatrix y).IsSymm := by
  simp [Matrix.IsSymm, mfnKKTMatrix_def, Matrix.fromBlocks_transpose]

/-- Block action of `mfnKKTMatrix y` on `Sum.elim u v`. -/
lemma mfnKKTMatrix_mulVec {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (u : Fin (p + 1) → ℝ) (v : Fin 1 ⊕ Fin n → ℝ) :
    mfnKKTMatrix y *ᵥ Sum.elim u v =
      Sum.elim ((sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u + sampleLinearMatrix y *ᵥ v)
        ((sampleLinearMatrix y)ᵀ *ᵥ u) := by
  simp [mfnKKTMatrix_def, Matrix.fromBlocks_mulVec]

/-- A sample set `y` is poised in the minimum Frobenius norm sense if `mfnKKTMatrix y` is
invertible. -/
def IsMFNPoised {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsUnit (mfnKKTMatrix y)

/-- Definitional unfolding of `IsMFNPoised`. -/
theorem isMFNPoised_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    IsMFNPoised y ↔ IsUnit (mfnKKTMatrix y) := Iff.rfl

/-- Simplification characterization of `IsMFNPoised`. -/
@[simp, grind =]
theorem isMFNPoised_iff {n p : ℕ} {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} :
    IsMFNPoised y ↔ IsUnit (mfnKKTMatrix y) := Iff.rfl

/-- Under `IsMFNPoised y`, the determinant of `mfnKKTMatrix y` is a unit. -/
lemma IsMFNPoised.isUnit_det {n p : ℕ} {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsMFNPoised y) : IsUnit (mfnKKTMatrix y).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp h

/-- Left inverse identity `(mfnKKTMatrix y)⁻¹ * mfnKKTMatrix y = 1` under `IsMFNPoised y`. -/
lemma IsMFNPoised.inv_mul_self {n p : ℕ} {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsMFNPoised y) : (mfnKKTMatrix y)⁻¹ * mfnKKTMatrix y = 1 :=
  Matrix.nonsing_inv_mul _ h.isUnit_det

/-- Right inverse identity `mfnKKTMatrix y * (mfnKKTMatrix y)⁻¹ = 1` under `IsMFNPoised y`. -/
lemma IsMFNPoised.mul_inv_self {n p : ℕ} {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsMFNPoised y) : mfnKKTMatrix y * (mfnKKTMatrix y)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ h.isUnit_det

/-- Matrix-vector multiplication by `mfnKKTMatrix y` is injective when `IsMFNPoised y`. -/
lemma IsMFNPoised.mulVec_injective {n p : ℕ} {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)}
    (h : IsMFNPoised y) : Function.Injective (mfnKKTMatrix y).mulVec := fun w₁ w₂ hw ↦ by
  simpa only [Matrix.mulVec_mulVec, h.inv_mul_self, Matrix.one_mulVec] using
    congrArg (mfnKKTMatrix y)⁻¹.mulVec hw

/-- Symmetry of `(mfnKKTMatrix y)⁻¹`. -/
lemma mfnKKTMatrix_inv_isSymm {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    (mfnKKTMatrix y)⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (mfnKKTMatrix_isSymm y).eq]

/-- If `y` is poised in the MFN sense, then `sampleLinearMatrix y` has full column rank
(injective `mulVec`). -/
theorem IsMFNPoised.mulVec_sampleLinearMatrix_injective {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y) :
    Function.Injective (sampleLinearMatrix y).mulVec := by
  intro α₁ α₂ hα
  have hdiff : sampleLinearMatrix y *ᵥ (α₁ - α₂) = 0 := by
    rw [Matrix.mulVec_sub, hα, sub_self]
  have hkkt : mfnKKTMatrix y *ᵥ Sum.elim (0 : Fin (p + 1) → ℝ) (α₁ - α₂) =
      mfnKKTMatrix y *ᵥ 0 := by
    rw [mfnKKTMatrix_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, hdiff,
      Matrix.mulVec_zero]
    ext k; cases k <;> rfl
  have heq := h.mulVec_injective hkkt
  ext k
  simpa [sub_eq_zero] using congrFun heq (Sum.inr k)

/-- If `y` is poised in the MFN sense, then the underdetermined step matrix `subdetStepMatrix y`
has full column rank (injective `mulVec`). -/
theorem IsMFNPoised.mulVec_subdetStepMatrix_injective {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y) :
    Function.Injective (subdetStepMatrix y).mulVec := by
  intro u v huv
  let d : Fin n → ℝ := u - v
  have hd : subdetStepMatrix y *ᵥ d = 0 := by
    dsimp only [d]; rw [Matrix.mulVec_sub, huv, sub_self]
  let α : Fin 1 ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ -dotProduct (y 0).ofLp d) d
  have hlin0 : sampleLinearMatrix y *ᵥ α = 0 := by
    ext i
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, Pi.zero_apply]
    simp only [sampleLinearMatrix_apply, natLinearVec_inl, natLinearVec_inr, α, Sum.elim_inl,
      Sum.elim_inr, one_mul, dotProduct]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · ring
    · have hi' := congrFun hd i'
      simp only [Matrix.mulVec, dotProduct, subdetStepMatrix_apply, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib] at hi'
      linarith
  have hα0 := h.mulVec_sampleLinearMatrix_injective (hlin0.trans (Matrix.mulVec_zero _).symm)
  ext j
  simpa [α, d, sub_eq_zero] using congrFun hα0 (Sum.inr j)

/-- Quadratic form identity for `sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ`:
`dotProduct u ((M_Q * M_Qᵀ) *ᵥ u) = ∑ q, ((M_Qᵀ *ᵥ u) q) ^ 2`. -/
lemma dotProduct_sampleQuadMatrix_mul_transpose {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (u : Fin (p + 1) → ℝ) :
    dotProduct u ((sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u) =
      ∑ q : QuadIdx n, (((sampleQuadMatrix y)ᵀ *ᵥ u) q) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_right, dotProduct]
  exact Finset.sum_congr rfl fun q _ ↦ (sq _).symm

/-- If `y` is poised in the MFN sense, then `sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ` is
strictly positive definite on `ker (sampleLinearMatrix y)ᵀ.mulVec`. -/
theorem IsMFNPoised.posDef_on_ker_transpose {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y)
    {u : Fin (p + 1) → ℝ} (hker : (sampleLinearMatrix y)ᵀ *ᵥ u = 0) (hu : u ≠ 0) :
    0 < dotProduct u ((sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u) := by
  rw [dotProduct_sampleQuadMatrix_mul_transpose]
  have hnonneg : 0 ≤ ∑ q : QuadIdx n, (((sampleQuadMatrix y)ᵀ *ᵥ u) q) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne hnonneg fun hzero ↦ hu ?_
  have hMQ : (sampleQuadMatrix y)ᵀ *ᵥ u = 0 := by
    ext q
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      hzero.symm q (Finset.mem_univ q))
  have hkkt : mfnKKTMatrix y *ᵥ Sum.elim u (0 : Fin 1 ⊕ Fin n → ℝ) = mfnKKTMatrix y *ᵥ 0 := by
    rw [mfnKKTMatrix_mulVec, ← Matrix.mulVec_mulVec, hMQ, Matrix.mulVec_zero, Matrix.mulVec_zero,
      add_zero, hker, Matrix.mulVec_zero]
    ext k; cases k <;> rfl
  have heq := h.mulVec_injective hkkt
  ext i
  exact congrFun heq (Sum.inl i)

/-- Necessary and sufficient characterization of `IsMFNPoised y`: `mfnKKTMatrix y` is invertible
if and only if `sampleLinearMatrix y` has full column rank and
`sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ` is positive definite on
`ker (sampleLinearMatrix y)ᵀ.mulVec`. -/
theorem isMFNPoised_iff_injective_and_posDef {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) :
    IsMFNPoised y ↔
      Function.Injective (sampleLinearMatrix y).mulVec ∧
        ∀ u : Fin (p + 1) → ℝ, (sampleLinearMatrix y)ᵀ *ᵥ u = 0 → u ≠ 0 →
          0 < dotProduct u ((sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u) := by
  constructor
  · exact fun h ↦ ⟨h.mulVec_sampleLinearMatrix_injective, fun _ ↦ h.posDef_on_ker_transpose⟩
  · rintro ⟨hinj, hpos⟩
    have hinjF : Function.Injective (mfnKKTMatrix y).mulVec := by
      intro w₁ w₂ hw
      have hdiff : mfnKKTMatrix y *ᵥ (w₁ - w₂) = 0 := by rw [Matrix.mulVec_sub, hw, sub_self]
      let u : Fin (p + 1) → ℝ := fun i ↦ (w₁ - w₂) (Sum.inl i)
      let v : Fin 1 ⊕ Fin n → ℝ := fun k ↦ (w₁ - w₂) (Sum.inr k)
      have heq_w : w₁ - w₂ = Sum.elim u v := by ext k; cases k <;> rfl
      rw [heq_w, mfnKKTMatrix_mulVec] at hdiff
      have htop : (sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u +
          sampleLinearMatrix y *ᵥ v = 0 := funext fun i ↦ congrFun hdiff (Sum.inl i)
      have hbot : (sampleLinearMatrix y)ᵀ *ᵥ u = 0 :=
        funext fun k ↦ congrFun hdiff (Sum.inr k)
      have hu0 : u = 0 := by
        by_contra hu_ne
        have hdot0 : dotProduct u ((sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u +
            sampleLinearMatrix y *ᵥ v) = 0 := by rw [htop, dotProduct_zero]
        rw [dotProduct_add, dotProduct_mulVec_right (sampleLinearMatrix y), hbot,
          zero_dotProduct, add_zero] at hdot0
        exact (hpos u hbot hu_ne).ne' hdot0
      rw [hu0, Matrix.mulVec_zero, zero_add] at htop
      have hv0 : v = 0 := hinj (htop.trans (Matrix.mulVec_zero _).symm)
      have hsub0 : w₁ - w₂ = 0 := by rw [heq_w, hu0, hv0]; ext k; cases k <;> rfl
      exact sub_eq_zero.mp hsub0
    have hpinv := Matrix.pinv_mul_self_eq_one_of_mulVec_injective hinjF
    have hdet : (mfnKKTMatrix y).pinv.det * (mfnKKTMatrix y).det = 1 := by
      rw [← Matrix.det_mul, hpinv, Matrix.det_one]
    refine (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_)
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet

end MFNKKTAndPoisedness

/-! ### 3. MFN Lagrange Polynomials and Relaxed MFN Models -/

section MFNLagrangeAndRelaxedModels

private lemma exists_transpose_mulVec_of_dotProduct_eq_zero_on_ker {m k : Type*}
    [Fintype m] [Fintype k] (A : Matrix m k ℝ) (w : k → ℝ)
    (horth : ∀ d : k → ℝ, A *ᵥ d = 0 → dotProduct w d = 0) :
    ∃ μ : m → ℝ, Aᵀ *ᵥ μ = w := by
  classical
  refine ⟨(A.pinv)ᵀ *ᵥ w, ?_⟩
  ext j
  have hd : A *ᵥ (Pi.single j 1 - (A.pinv * A) *ᵥ Pi.single j 1) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self,
      sub_self]
  have h0 := horth _ hd
  rw [dotProduct_sub, sub_eq_zero] at h0
  have hval : dotProduct w (Pi.single j 1) = w j := by simp
  have hrhs : dotProduct w ((A.pinv * A) *ᵥ Pi.single j 1) = (Aᵀ *ᵥ ((A.pinv)ᵀ *ᵥ w)) j := by
    rw [dotProduct_mulVec_right, Matrix.transpose_mul, Matrix.mulVec_mulVec]; simp
  rw [hval, hrhs] at h0
  exact h0.symm

private lemma dotProduct_eq_zero_of_quad_min {ι : Type*} [Fintype ι] {r z : ι → ℝ}
    (hmin : ∀ t : ℝ, (1 / 2 : ℝ) * ‖WithLp.toLp 2 r‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (r + t • z)‖ ^ 2) :
    dotProduct r z = 0 := by
  have hexpand : ∀ t : ℝ, ‖WithLp.toLp 2 (r + t • z)‖ ^ 2 =
      ‖WithLp.toLp 2 r‖ ^ 2 + 2 * t * dotProduct r z + t ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 := fun t ↦ by
    simp only [EuclideanSpace.norm_sq_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs, dotProduct]
    have hpt : ∀ i : ι, (r i + t * z i) ^ 2 =
        r i ^ 2 + 2 * t * (r i * z i) + t ^ 2 * z i ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  by_cases hz : ‖WithLp.toLp 2 z‖ ^ 2 = 0
  · have hzf : z = 0 := congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))
    simp [hzf]
  · have hz_pos : 0 < ‖WithLp.toLp 2 z‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
    let t₀ : ℝ := -(dotProduct r z) / ‖WithLp.toLp 2 z‖ ^ 2
    have hle := hmin t₀
    rw [hexpand t₀] at hle
    have hsimp : 2 * t₀ * dotProduct r z + t₀ ^ 2 * ‖WithLp.toLp 2 z‖ ^ 2 =
        -(dotProduct r z) ^ 2 / ‖WithLp.toLp 2 z‖ ^ 2 := by
      dsimp only [t₀]; field_simp [hz]; ring
    have hnonneg : 0 ≤ -(dotProduct r z) ^ 2 / ‖WithLp.toLp 2 z‖ ^ 2 := by linarith
    have hdiv_nonpos : -(dotProduct r z) ^ 2 / ‖WithLp.toLp 2 z‖ ^ 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) hz_pos.le
    rcases div_eq_zero_iff.mp (le_antisymm hdiv_nonpos hnonneg) with hnum | hden
    · exact sq_eq_zero_iff.mp (by linarith)
    · exact absurd hden hz

private lemma half_norm_sq_le_of_dotProduct_eq_zero {ι : Type*} [Fintype ι]
    {a b : ι → ℝ} (horth : dotProduct a (b - a) = 0) :
    (1 / 2 : ℝ) * ‖WithLp.toLp 2 a‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 b‖ ^ 2 := by
  have hexpand : ‖WithLp.toLp 2 b‖ ^ 2 =
      ‖WithLp.toLp 2 a‖ ^ 2 + 2 * dotProduct a (b - a) + ‖WithLp.toLp 2 (b - a)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Pi.sub_apply, Real.norm_eq_abs, sq_abs, dotProduct]
    have hpt : ∀ i : ι, b i ^ 2 =
        a i ^ 2 + 2 * (a i * (b i - a i)) + (b i - a i) ^ 2 := fun _ ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand, horth, mul_zero, add_zero]
  have hnn : 0 ≤ ‖WithLp.toLp 2 (b - a)‖ ^ 2 := sq_nonneg _
  linarith

/-- Evaluation of `evalFull αL αQ` at sample point `y i` equals entry `i` of
`sampleLinearMatrix y *ᵥ αL + sampleQuadMatrix y *ᵥ αQ`. -/
lemma evalFull_apply_sample {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) (i : Fin (p + 1)) :
    evalFull αL αQ (y i) = (sampleLinearMatrix y *ᵥ αL + sampleQuadMatrix y *ᵥ αQ) i := by
  rw [evalFull_def, Pi.add_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  · exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]

/-- Variational optimality predicate for the natural-basis coefficients `(αL, αQ)` of the `j`-th
minimum Frobenius norm Lagrange polynomial on sample set `y`. -/
def IsMFNLagrangeCoeff {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (p + 1))
    (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) : Prop :=
  sampleLinearMatrix y *ᵥ αL + sampleQuadMatrix y *ᵥ αQ = Pi.single j 1 ∧
    ∀ (βL : Fin 1 ⊕ Fin n → ℝ) (βQ : QuadIdx n → ℝ),
      sampleLinearMatrix y *ᵥ βL + sampleQuadMatrix y *ᵥ βQ = Pi.single j 1 →
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 αQ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 βQ‖ ^ 2

/-- Definitional unfolding of `IsMFNLagrangeCoeff`. -/
theorem isMFNLagrangeCoeff_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) :
    IsMFNLagrangeCoeff y j αL αQ ↔
      sampleLinearMatrix y *ᵥ αL + sampleQuadMatrix y *ᵥ αQ = Pi.single j 1 ∧
        ∀ βL βQ, sampleLinearMatrix y *ᵥ βL + sampleQuadMatrix y *ᵥ βQ = Pi.single j 1 →
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 αQ‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖WithLp.toLp 2 βQ‖ ^ 2 := Iff.rfl

/-- Exact KKT characterization of `IsMFNLagrangeCoeff`: `(αL, αQ)` solves the `j`-th MFN Lagrange
problem if and only if there exists a multiplier `μ : Fin (p + 1) → ℝ` satisfying
`αQ + M_Qᵀ *ᵥ μ = 0`, `M_Lᵀ *ᵥ μ = 0`, and `M_L *ᵥ αL + M_Q *ᵥ αQ = Pi.single j 1`. -/
theorem isMFNLagrangeCoeff_iff_exists_kkt {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (p + 1))
    (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) :
    IsMFNLagrangeCoeff y j αL αQ ↔
      ∃ μ : Fin (p + 1) → ℝ,
        αQ + (sampleQuadMatrix y)ᵀ *ᵥ μ = 0 ∧
        (sampleLinearMatrix y)ᵀ *ᵥ μ = 0 ∧
        sampleLinearMatrix y *ᵥ αL + sampleQuadMatrix y *ᵥ αQ = Pi.single j 1 := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    let M : Matrix (Fin (p + 1)) ((Fin 1 ⊕ Fin n) ⊕ QuadIdx n) ℝ :=
      Matrix.of fun i k ↦ Sum.elim (sampleLinearMatrix y i) (sampleQuadMatrix y i) k
    have hM_mulVec : ∀ (dL : Fin 1 ⊕ Fin n → ℝ) (dQ : QuadIdx n → ℝ),
        M *ᵥ Sum.elim dL dQ = sampleLinearMatrix y *ᵥ dL + sampleQuadMatrix y *ᵥ dQ :=
      fun dL dQ ↦ by ext i; simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have horth : ∀ d : (Fin 1 ⊕ Fin n) ⊕ QuadIdx n → ℝ,
        M *ᵥ d = 0 → dotProduct (Sum.elim (0 : Fin 1 ⊕ Fin n → ℝ) (-αQ)) d = 0 := by
      intro d hd
      let dL : Fin 1 ⊕ Fin n → ℝ := fun k ↦ d (Sum.inl k)
      let dQ : QuadIdx n → ℝ := fun q ↦ d (Sum.inr q)
      have hd_eq : d = Sum.elim dL dQ := by ext k; cases k <;> rfl
      rw [hd_eq, hM_mulVec] at hd
      have hline : ∀ t : ℝ, (1 / 2 : ℝ) * ‖WithLp.toLp 2 αQ‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (αQ + t • dQ)‖ ^ 2 := fun t ↦ by
        apply hmin (αL + t • dL) (αQ + t • dQ)
        have hcomb : sampleLinearMatrix y *ᵥ (αL + t • dL) +
            sampleQuadMatrix y *ᵥ (αQ + t • dQ) =
            (sampleLinearMatrix y *ᵥ αL + sampleQuadMatrix y *ᵥ αQ) +
              t • (sampleLinearMatrix y *ᵥ dL + sampleQuadMatrix y *ᵥ dQ) := by
          rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
            smul_add]
          abel
        rw [hcomb, hfeas, hd, smul_zero, add_zero]
      have hdot0 := dotProduct_eq_zero_of_quad_min hline
      rw [hd_eq, dotProduct, Fintype.sum_sum_type]
      have h1 : ∑ k : Fin 1 ⊕ Fin n, (Sum.elim (0 : Fin 1 ⊕ Fin n → ℝ) (-αQ)) (Sum.inl k) *
          (Sum.elim dL dQ) (Sum.inl k) = 0 := by simp
      have h2 : ∑ q : QuadIdx n, (Sum.elim (0 : Fin 1 ⊕ Fin n → ℝ) (-αQ)) (Sum.inr q) *
          (Sum.elim dL dQ) (Sum.inr q) = -dotProduct αQ dQ := by
        simp [dotProduct, Finset.sum_neg_distrib]
      rw [h1, h2, hdot0, zero_add, neg_zero]
    obtain ⟨μ, hμ⟩ := exists_transpose_mulVec_of_dotProduct_eq_zero_on_ker M
      (Sum.elim (0 : Fin 1 ⊕ Fin n → ℝ) (-αQ)) horth
    refine ⟨μ, ?_, ?_, hfeas⟩
    · ext q
      have hq := congrFun hμ (Sum.inr q)
      simp only [M, Matrix.mulVec, Matrix.transpose_apply, Matrix.of_apply, Sum.elim_inr,
        Pi.neg_apply, dotProduct] at hq
      change αQ q + ∑ i : Fin (p + 1), sampleQuadMatrix y i q * μ i = 0
      linarith
    · ext k
      simpa [M, Matrix.mulVec, dotProduct] using congrFun hμ (Sum.inl k)
  · rintro ⟨μ, hQ, hL, hfeas⟩
    refine ⟨hfeas, fun βL βQ hβ ↦ half_norm_sq_le_of_dotProduct_eq_zero ?_⟩
    have hαQ : αQ = -((sampleQuadMatrix y)ᵀ *ᵥ μ) := eq_neg_of_add_eq_zero_left hQ
    have hdiff : sampleQuadMatrix y *ᵥ (βQ - αQ) = -(sampleLinearMatrix y *ᵥ (βL - αL)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
      ext i
      have hi := congrFun (hβ.trans hfeas.symm) i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hi ⊢
      linarith
    calc dotProduct αQ (βQ - αQ)
        = -dotProduct ((sampleQuadMatrix y)ᵀ *ᵥ μ) (βQ - αQ) := by
          rw [← neg_dotProduct, ← hαQ]
      _ = -dotProduct μ (sampleQuadMatrix y *ᵥ (βQ - αQ)) := by
          rw [← dotProduct_mulVec_right]
      _ = dotProduct μ (sampleLinearMatrix y *ᵥ (βL - αL)) := by
          rw [hdiff, dotProduct_neg, neg_neg]
      _ = dotProduct ((sampleLinearMatrix y)ᵀ *ᵥ μ) (βL - αL) :=
          dotProduct_mulVec_right _ _ _
      _ = 0 := by rw [hL, zero_dotProduct]

/-- Solution vector `(mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (Pi.single j 1) 0` of the `j`-th MFN Lagrange
KKT system. -/
def mfnKKTLagrangeSol {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) : Fin (p + 1) ⊕ (Fin 1 ⊕ Fin n) → ℝ :=
  (mfnKKTMatrix y)⁻¹ *ᵥ Sum.elim (Pi.single j 1) 0

/-- Linear natural-basis coefficient vector `(α_j)_L` of the `j`-th MFN Lagrange polynomial. -/
def mfnLagrangeLinearCoeff {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) : Fin 1 ⊕ Fin n → ℝ :=
  fun k ↦ mfnKKTLagrangeSol y j (Sum.inr k)

/-- Definitional formula for `mfnLagrangeLinearCoeff`. -/
theorem mfnLagrangeLinearCoeff_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) :
    mfnLagrangeLinearCoeff y j = fun k ↦ mfnKKTLagrangeSol y j (Sum.inr k) := rfl

/-- Quadratic natural-basis coefficient vector `(α_j)_Q` of the `j`-th MFN Lagrange polynomial. -/
def mfnLagrangeQuadCoeff {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) : QuadIdx n → ℝ :=
  (sampleQuadMatrix y)ᵀ *ᵥ fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i)

/-- Definitional formula for `mfnLagrangeQuadCoeff`. -/
theorem mfnLagrangeQuadCoeff_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) :
    mfnLagrangeQuadCoeff y j =
      (sampleQuadMatrix y)ᵀ *ᵥ fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i) := rfl

/-- The `j`-th minimum Frobenius norm Lagrange polynomial $\ell_j(x)$ associated with sample set
`y`. -/
def mfnLagrangePoly {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) : EuclideanSpace ℝ (Fin n) → ℝ :=
  evalFull (mfnLagrangeLinearCoeff y j) (mfnLagrangeQuadCoeff y j)

/-- Definitional formula for `mfnLagrangePoly`. -/
theorem mfnLagrangePoly_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) :
    mfnLagrangePoly y j = evalFull (mfnLagrangeLinearCoeff y j) (mfnLagrangeQuadCoeff y j) := rfl

/-- Pointwise evaluation formula for `mfnLagrangePoly`. -/
@[simp, grind =]
theorem mfnLagrangePoly_apply {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (j : Fin (p + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    mfnLagrangePoly y j x =
      evalFull (mfnLagrangeLinearCoeff y j) (mfnLagrangeQuadCoeff y j) x := rfl

/-- Every `mfnLagrangePoly y j` belongs to `polynomialsDegLE (Fin n) 2`. -/
lemma mfnLagrangePoly_mem_polynomialsDegLE {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (j : Fin (p + 1)) :
    mfnLagrangePoly y j ∈ polynomialsDegLE (Fin n) 2 :=
  evalFull_mem_polynomialsDegLE _ _

/-- Under `IsMFNPoised y`, `(mfnLagrangeLinearCoeff y j, mfnLagrangeQuadCoeff y j)` satisfies
`IsMFNLagrangeCoeff y j`. -/
theorem IsMFNPoised.isMFNLagrangeCoeff {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y) (j : Fin (p + 1)) :
    IsMFNLagrangeCoeff y j (mfnLagrangeLinearCoeff y j) (mfnLagrangeQuadCoeff y j) := by
  rw [isMFNLagrangeCoeff_iff_exists_kkt]
  let u : Fin (p + 1) → ℝ := fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i)
  have hsol : mfnKKTMatrix y *ᵥ Sum.elim u (mfnLagrangeLinearCoeff y j) =
      Sum.elim (Pi.single j 1) 0 := by
    have heq : Sum.elim u (mfnLagrangeLinearCoeff y j) = mfnKKTLagrangeSol y j := by
      ext k; cases k <;> rfl
    rw [heq, mfnKKTLagrangeSol, Matrix.mulVec_mulVec, h.mul_inv_self, Matrix.one_mulVec]
  rw [mfnKKTMatrix_mulVec] at hsol
  have htop : (sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u +
      sampleLinearMatrix y *ᵥ mfnLagrangeLinearCoeff y j = Pi.single j 1 :=
    funext fun i ↦ congrFun hsol (Sum.inl i)
  have hbot : (sampleLinearMatrix y)ᵀ *ᵥ u = 0 :=
    funext fun k ↦ congrFun hsol (Sum.inr k)
  refine ⟨-u, ?_, ?_, ?_⟩
  · rw [Matrix.mulVec_neg, mfnLagrangeQuadCoeff_def, add_neg_cancel]
  · rw [Matrix.mulVec_neg, hbot, neg_zero]
  · have hQu : sampleQuadMatrix y *ᵥ mfnLagrangeQuadCoeff y j =
        (sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ u := by
      rw [mfnLagrangeQuadCoeff_def, Matrix.mulVec_mulVec]
    rw [hQu, add_comm (sampleLinearMatrix y *ᵥ _) _]
    exact htop

/-- Uniqueness of the MFN Lagrange coefficient pair under `IsMFNPoised y`. -/
theorem IsMFNPoised.isMFNLagrangeCoeff_iff {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y) (j : Fin (p + 1))
    (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) :
    IsMFNLagrangeCoeff y j αL αQ ↔
      αL = mfnLagrangeLinearCoeff y j ∧ αQ = mfnLagrangeQuadCoeff y j := by
  constructor
  · intro hα
    obtain ⟨μ, hQ, hL, hfeas⟩ := (isMFNLagrangeCoeff_iff_exists_kkt y j αL αQ).mp hα
    have hαQ : αQ = (sampleQuadMatrix y)ᵀ *ᵥ (-μ) := by
      rw [Matrix.mulVec_neg]; exact eq_neg_of_add_eq_zero_left hQ
    have hkkt : mfnKKTMatrix y *ᵥ Sum.elim (-μ) αL = Sum.elim (Pi.single j 1) 0 := by
      rw [mfnKKTMatrix_mulVec]
      congr 1
      · rw [← Matrix.mulVec_mulVec, ← hαQ, add_comm (sampleQuadMatrix y *ᵥ αQ) _, hfeas]
      · rw [Matrix.mulVec_neg, hL, neg_zero]
    have hsol : mfnKKTMatrix y *ᵥ mfnKKTLagrangeSol y j = Sum.elim (Pi.single j 1) 0 := by
      rw [mfnKKTLagrangeSol, Matrix.mulVec_mulVec, h.mul_inv_self, Matrix.one_mulVec]
    have heq := h.mulVec_injective (hkkt.trans hsol.symm)
    have hμ_eq : -μ = fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i) :=
      funext fun i ↦ congrFun heq (Sum.inl i)
    exact ⟨funext fun k ↦ congrFun heq (Sum.inr k), by rw [hαQ, hμ_eq, mfnLagrangeQuadCoeff_def]⟩
  · rintro ⟨rfl, rfl⟩
    exact h.isMFNLagrangeCoeff j

/-- Kronecker interpolation property of `mfnLagrangePoly` at the sample points `y i` under
`IsMFNPoised y`. -/
theorem IsMFNPoised.mfnLagrangePoly_apply_sample {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y) (j i : Fin (p + 1)) :
    mfnLagrangePoly y j (y i) = if i = j then 1 else 0 := by
  rw [mfnLagrangePoly_apply, evalFull_apply_sample, (h.isMFNLagrangeCoeff j).1, Pi.single_apply]

/-- Linear combination identity for `evalFull`. -/
private lemma sum_mul_evalFull {n p : ℕ} (c : Fin (p + 1) → ℝ)
    (αL : Fin (p + 1) → Fin 1 ⊕ Fin n → ℝ) (αQ : Fin (p + 1) → QuadIdx n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (p + 1), c j * evalFull (αL j) (αQ j) x =
      evalFull (∑ j : Fin (p + 1), c j • αL j) (∑ j : Fin (p + 1), c j • αQ j) x := by
  simp only [evalFull_def, Finset.mul_sum, mul_add, Finset.sum_add_distrib, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm

/-- Affine reproduction property of MFN Lagrange polynomials: for every
`g ∈ polynomialsDegLE (Fin n) 1` and MFN-poised `y`,
`∑ j, mfnLagrangePoly y j x * g (y j) = g x`. -/
theorem IsMFNPoised.sum_mfnLagrangePoly_mul_eq_of_mem_polynomialsDegLE_one {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : g ∈ polynomialsDegLE (Fin n) 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin (p + 1), mfnLagrangePoly y j x * g (y j) = g x := by
  obtain ⟨βL, rfl⟩ := exists_evalFull_zero_eq_of_mem_polynomialsDegLE_one hg
  let rhs : Fin (p + 1) → ℝ := fun j ↦ evalFull βL 0 (y j)
  have hkkt_beta : mfnKKTMatrix y *ᵥ Sum.elim (0 : Fin (p + 1) → ℝ) βL =
      Sum.elim rhs (0 : Fin 1 ⊕ Fin n → ℝ) := by
    rw [mfnKKTMatrix_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add]
    congr 1
    ext i
    simpa [rhs] using (evalFull_apply_sample y βL 0 i).symm
  have hsum_sol : ∑ j : Fin (p + 1), rhs j • mfnKKTLagrangeSol y j =
      Sum.elim (0 : Fin (p + 1) → ℝ) βL := by
    apply h.mulVec_injective
    rw [hkkt_beta, Matrix.mulVec_sum]
    have hterm : ∀ j : Fin (p + 1),
        mfnKKTMatrix y *ᵥ (rhs j • mfnKKTLagrangeSol y j) =
          rhs j • Sum.elim (Pi.single j 1) (0 : Fin 1 ⊕ Fin n → ℝ) := fun j ↦ by
      rw [Matrix.mulVec_smul, mfnKKTLagrangeSol, Matrix.mulVec_mulVec, h.mul_inv_self,
        Matrix.one_mulVec]
    simp_rw [hterm]
    ext k
    cases k with
    | inl i => simp [Finset.sum_apply, Pi.single_apply]
    | inr a => simp [Finset.sum_apply]
  have hsum_L : ∑ j : Fin (p + 1), rhs j • mfnLagrangeLinearCoeff y j = βL := by
    ext k; simpa [Finset.sum_apply, mfnLagrangeLinearCoeff_def] using congrFun hsum_sol (Sum.inr k)
  have hsum_u : ∑ j : Fin (p + 1), rhs j • (fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i)) = 0 := by
    ext i; simpa [Finset.sum_apply] using congrFun hsum_sol (Sum.inl i)
  have hsum_Q : ∑ j : Fin (p + 1), rhs j • mfnLagrangeQuadCoeff y j = 0 := by
    have hmul : (sampleQuadMatrix y)ᵀ *ᵥ
        (∑ j : Fin (p + 1), rhs j • (fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i))) = 0 := by
      rw [hsum_u, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hmul
    simpa only [Matrix.mulVec_smul, ← mfnLagrangeQuadCoeff_def] using hmul
  calc ∑ j : Fin (p + 1), mfnLagrangePoly y j x * evalFull βL 0 (y j)
      = ∑ j : Fin (p + 1), rhs j * evalFull (mfnLagrangeLinearCoeff y j)
          (mfnLagrangeQuadCoeff y j) x :=
        Finset.sum_congr rfl fun j _ ↦ by rw [mfnLagrangePoly_apply, mul_comm]
    _ = evalFull βL 0 x := by rw [sum_mul_evalFull, hsum_L, hsum_Q]

/-- Relaxed minimum Frobenius norm quadratic model `m(x) = ∑ j, γ j * mfnLagrangePoly y j x`
associated with target values `γ : Fin (p + 1) → ℝ`. -/
def relaxedMFNModel {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (γ : Fin (p + 1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ j : Fin (p + 1), γ j * mfnLagrangePoly y j x

/-- Definitional formula for `relaxedMFNModel`. -/
theorem relaxedMFNModel_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (γ : Fin (p + 1) → ℝ) :
    relaxedMFNModel y γ = fun x ↦ ∑ j : Fin (p + 1), γ j * mfnLagrangePoly y j x := rfl

/-- Pointwise evaluation formula for `relaxedMFNModel`. -/
@[simp, grind =]
theorem relaxedMFNModel_apply {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (γ : Fin (p + 1) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    relaxedMFNModel y γ x = ∑ j : Fin (p + 1), γ j * mfnLagrangePoly y j x := rfl

/-- Natural-basis expansion of `relaxedMFNModel y γ` via `evalFull`. -/
theorem relaxedMFNModel_eq_evalFull {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (γ : Fin (p + 1) → ℝ) :
    relaxedMFNModel y γ =
      evalFull (∑ j : Fin (p + 1), γ j • mfnLagrangeLinearCoeff y j)
        (∑ j : Fin (p + 1), γ j • mfnLagrangeQuadCoeff y j) := by
  ext x
  exact sum_mul_evalFull γ (mfnLagrangeLinearCoeff y) (mfnLagrangeQuadCoeff y) x

/-- Every `relaxedMFNModel y γ` belongs to `polynomialsDegLE (Fin n) 2`. -/
theorem relaxedMFNModel_mem_polynomialsDegLE {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (γ : Fin (p + 1) → ℝ) :
    relaxedMFNModel y γ ∈ polynomialsDegLE (Fin n) 2 := by
  rw [relaxedMFNModel_eq_evalFull]
  exact evalFull_mem_polynomialsDegLE _ _

/-- Under `IsMFNPoised y`, `relaxedMFNModel y γ` evaluates to `γ i` at sample point `y i`. -/
theorem IsMFNPoised.relaxedMFNModel_apply_sample {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y)
    (γ : Fin (p + 1) → ℝ) (i : Fin (p + 1)) :
    relaxedMFNModel y γ (y i) = γ i := by
  rw [relaxedMFNModel_apply]
  simp only [h.mfnLagrangePoly_apply_sample, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Linearity of `Optimization.gradHessian` on `relaxedMFNModel y γ`:
`gradHessian (relaxedMFNModel y γ) x = ∑ j, γ j • gradHessian (mfnLagrangePoly y j) x`. -/
theorem gradHessian_relaxedMFNModel {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (γ : Fin (p + 1) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Optimization.gradHessian (relaxedMFNModel y γ) x =
      ∑ j : Fin (p + 1), γ j • Optimization.gradHessian (mfnLagrangePoly y j) x := by
  rw [relaxedMFNModel_eq_evalFull, gradHessian_evalFull]
  let symLin : (QuadIdx n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toFun := symMatOfQuadCoeff
      map_add' := symMatOfQuadCoeff_add
      map_smul' := symMatOfQuadCoeff_smul }
  have hmat : symMatOfQuadCoeff (∑ j : Fin (p + 1), γ j • mfnLagrangeQuadCoeff y j) =
      ∑ j : Fin (p + 1), γ j • symMatOfQuadCoeff (mfnLagrangeQuadCoeff y j) := by
    change symLin (∑ j : Fin (p + 1), γ j • mfnLagrangeQuadCoeff y j) =
      ∑ j : Fin (p + 1), γ j • symLin (mfnLagrangeQuadCoeff y j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_smul symLin (γ j) _
  rw [hmat, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ext v
  simp [mfnLagrangePoly_def, gradHessian_evalFull]

end MFNLagrangeAndRelaxedModels

/-! ### 4. MFN $\Lambda$-Poisedness, Duality, and Shift/Scale Invariance -/

section MFNLambdaPoisednessAndScaling

/-- Optimality predicate for the minimum-residual multiplier vector `lam` at `x` in the definition
of MFN $\Lambda$-poisedness. -/
def IsMFNMultiplierSol {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin (p + 1) → ℝ) : Prop :=
  (sampleLinearMatrix y)ᵀ *ᵥ lam = natLinearVec n x ∧
    ∀ nu : Fin (p + 1) → ℝ, (sampleLinearMatrix y)ᵀ *ᵥ nu = natLinearVec n x →
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sampleQuadMatrix y)ᵀ *ᵥ lam - natQuadVec n x)‖ ^ 2 ≤
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sampleQuadMatrix y)ᵀ *ᵥ nu - natQuadVec n x)‖ ^ 2

/-- Definitional unfolding of `IsMFNMultiplierSol`. -/
theorem isMFNMultiplierSol_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin (p + 1) → ℝ) :
    IsMFNMultiplierSol y x lam ↔
      (sampleLinearMatrix y)ᵀ *ᵥ lam = natLinearVec n x ∧
        ∀ nu : Fin (p + 1) → ℝ, (sampleLinearMatrix y)ᵀ *ᵥ nu = natLinearVec n x →
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sampleQuadMatrix y)ᵀ *ᵥ lam - natQuadVec n x)‖ ^ 2 ≤
            (1 / 2 : ℝ) * ‖WithLp.toLp 2 ((sampleQuadMatrix y)ᵀ *ᵥ nu - natQuadVec n x)‖ ^ 2 :=
  Iff.rfl

/-- A sample set `y` is $\Lambda$-poised on `B` in the minimum Frobenius norm sense if `y` is MFN
poised and every `x ∈ B` admits a solution `lam` of `IsMFNMultiplierSol y x lam` bounded in
$\ell^\infty$ by `Λ`. -/
def IsMFNLambdaPoised {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) (Λ : ℝ) : Prop :=
  IsMFNPoised y ∧
    ∀ x ∈ B, ∃ lam : Fin (p + 1) → ℝ,
      IsMFNMultiplierSol y x lam ∧ ∀ j : Fin (p + 1), |lam j| ≤ Λ

/-- Definitional unfolding of `IsMFNLambdaPoised`. -/
theorem isMFNLambdaPoised_def {n p : ℕ} (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) (Λ : ℝ) :
    IsMFNLambdaPoised y B Λ ↔
      IsMFNPoised y ∧
        ∀ x ∈ B, ∃ lam : Fin (p + 1) → ℝ,
          IsMFNMultiplierSol y x lam ∧ ∀ j : Fin (p + 1), |lam j| ≤ Λ := Iff.rfl

/-- Exact KKT characterization of `IsMFNMultiplierSol`: `lam` minimizes
`(1 / 2) * ‖M_Qᵀ *ᵥ nu - natQuadVec n x‖ ^ 2` subject to `M_Lᵀ *ᵥ nu = natLinearVec n x` if and
only if there exists `mu : Fin 1 ⊕ Fin n → ℝ` such that
`mfnKKTMatrix y *ᵥ Sum.elim lam mu = Sum.elim (M_Q *ᵥ natQuadVec n x) (natLinearVec n x)`. -/
theorem isMFNMultiplierSol_iff_exists_kkt {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin (p + 1) → ℝ) :
    IsMFNMultiplierSol y x lam ↔
      ∃ mu : Fin 1 ⊕ Fin n → ℝ,
        mfnKKTMatrix y *ᵥ Sum.elim lam mu =
          Sum.elim (sampleQuadMatrix y *ᵥ natQuadVec n x) (natLinearVec n x) := by
  let r : QuadIdx n → ℝ := (sampleQuadMatrix y)ᵀ *ᵥ lam - natQuadVec n x
  constructor
  · rintro ⟨hfeas, hmin⟩
    have horth : ∀ d : Fin (p + 1) → ℝ,
        (sampleLinearMatrix y)ᵀ *ᵥ d = 0 →
          dotProduct (sampleQuadMatrix y *ᵥ r) d = 0 := by
      intro d hd
      have hline : ∀ t : ℝ, (1 / 2 : ℝ) * ‖WithLp.toLp 2 r‖ ^ 2 ≤
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 (r + t • ((sampleQuadMatrix y)ᵀ *ᵥ d))‖ ^ 2 := fun t ↦ by
        have hrew : r + t • ((sampleQuadMatrix y)ᵀ *ᵥ d) =
            (sampleQuadMatrix y)ᵀ *ᵥ (lam + t • d) - natQuadVec n x := by
          dsimp only [r]; rw [Matrix.mulVec_add, Matrix.mulVec_smul]; abel
        rw [hrew]
        apply hmin (lam + t • d)
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hfeas, hd, smul_zero, add_zero]
      have hdot := dotProduct_eq_zero_of_quad_min hline
      rwa [dotProduct_mulVec_right, Matrix.transpose_transpose] at hdot
    obtain ⟨ν, hν⟩ := exists_transpose_mulVec_of_dotProduct_eq_zero_on_ker
      (sampleLinearMatrix y)ᵀ (sampleQuadMatrix y *ᵥ r) horth
    rw [Matrix.transpose_transpose] at hν
    refine ⟨-ν, ?_⟩
    rw [mfnKKTMatrix_mulVec, Matrix.mulVec_neg, hν, hfeas]
    congr 1
    dsimp only [r]
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  · rintro ⟨mu, hkkt⟩
    rw [mfnKKTMatrix_mulVec] at hkkt
    have htop : (sampleQuadMatrix y * (sampleQuadMatrix y)ᵀ) *ᵥ lam +
        sampleLinearMatrix y *ᵥ mu = sampleQuadMatrix y *ᵥ natQuadVec n x :=
      funext fun i ↦ congrFun hkkt (Sum.inl i)
    have hbot : (sampleLinearMatrix y)ᵀ *ᵥ lam = natLinearVec n x :=
      funext fun k ↦ congrFun hkkt (Sum.inr k)
    have hMQ_r : sampleQuadMatrix y *ᵥ r = -(sampleLinearMatrix y *ᵥ mu) := by
      dsimp only [r]
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      ext i
      have hi := congrFun htop i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at hi ⊢
      linarith
    refine ⟨hbot, fun nu hnu ↦ half_norm_sq_le_of_dotProduct_eq_zero ?_⟩
    have hdiff : ((sampleQuadMatrix y)ᵀ *ᵥ nu - natQuadVec n x) - r =
        (sampleQuadMatrix y)ᵀ *ᵥ (nu - lam) := by
      dsimp only [r]; rw [Matrix.mulVec_sub]; abel
    have hker : (sampleLinearMatrix y)ᵀ *ᵥ (nu - lam) = 0 := by
      rw [Matrix.mulVec_sub, hnu, hbot, sub_self]
    rw [hdiff, dotProduct_mulVec_right, Matrix.transpose_transpose, hMQ_r, neg_dotProduct,
      dotProduct_comm, dotProduct_mulVec_right, hker, zero_dotProduct, neg_zero]

/-- Lagrange–multiplier duality under `IsMFNPoised y`: `lam` solves `IsMFNMultiplierSol y x lam`
if and only if `lam j = mfnLagrangePoly y j x` for every `j : Fin (p + 1)`. -/
theorem IsMFNPoised.isMFNMultiplierSol_iff_eq_mfnLagrangePoly {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y)
    (x : EuclideanSpace ℝ (Fin n)) (lam : Fin (p + 1) → ℝ) :
    IsMFNMultiplierSol y x lam ↔ ∀ j : Fin (p + 1), lam j = mfnLagrangePoly y j x := by
  let rhs : Fin (p + 1) ⊕ (Fin 1 ⊕ Fin n) → ℝ :=
    Sum.elim (sampleQuadMatrix y *ᵥ natQuadVec n x) (natLinearVec n x)
  let w : Fin (p + 1) ⊕ (Fin 1 ⊕ Fin n) → ℝ := (mfnKKTMatrix y)⁻¹ *ᵥ rhs
  have hw_kkt : mfnKKTMatrix y *ᵥ w = rhs := by
    dsimp only [w]; rw [Matrix.mulVec_mulVec, h.mul_inv_self, Matrix.one_mulVec]
  have hw_inl : ∀ j : Fin (p + 1), w (Sum.inl j) = mfnLagrangePoly y j x := fun j ↦ by
    have hsol_kkt : mfnKKTMatrix y *ᵥ mfnKKTLagrangeSol y j =
        Sum.elim (Pi.single j 1) (0 : Fin 1 ⊕ Fin n → ℝ) := by
      rw [mfnKKTLagrangeSol, Matrix.mulVec_mulVec, h.mul_inv_self, Matrix.one_mulVec]
    have hdot1 : dotProduct (Sum.elim (Pi.single j 1) (0 : Fin 1 ⊕ Fin n → ℝ)) w =
        w (Sum.inl j) := by
      rw [dotProduct, Fintype.sum_sum_type]; simp [Pi.single_apply]
    have hdot2 : dotProduct (Sum.elim (Pi.single j 1) (0 : Fin 1 ⊕ Fin n → ℝ)) w =
        dotProduct (mfnKKTLagrangeSol y j) rhs := by
      rw [← hsol_kkt, dotProduct_comm, dotProduct_mulVec_right (mfnKKTMatrix y),
        (mfnKKTMatrix_isSymm y).eq, hw_kkt, dotProduct_comm]
    rw [← hdot1, hdot2, dotProduct, Fintype.sum_sum_type, mfnLagrangePoly_apply, evalFull_def]
    have hQ : ∑ i : Fin (p + 1), mfnKKTLagrangeSol y j (Sum.inl i) * rhs (Sum.inl i) =
        ∑ q : QuadIdx n, mfnLagrangeQuadCoeff y j q * natQuadVec n x q := by
      change dotProduct (fun i ↦ mfnKKTLagrangeSol y j (Sum.inl i))
        (sampleQuadMatrix y *ᵥ natQuadVec n x) =
        dotProduct (mfnLagrangeQuadCoeff y j) (natQuadVec n x)
      rw [dotProduct_mulVec_right, mfnLagrangeQuadCoeff_def]
    have hL : ∑ k : Fin 1 ⊕ Fin n, mfnKKTLagrangeSol y j (Sum.inr k) * rhs (Sum.inr k) =
        ∑ k : Fin 1 ⊕ Fin n, mfnLagrangeLinearCoeff y j k * natLinearVec n x k := rfl
    rw [hQ, hL, add_comm]
  rw [isMFNMultiplierSol_iff_exists_kkt]
  constructor
  · rintro ⟨mu, hmu⟩ j
    rw [← hw_inl j]
    exact congrFun (h.mulVec_injective (hmu.trans hw_kkt.symm)) (Sum.inl j)
  · intro hlam
    refine ⟨fun k ↦ w (Sum.inr k), ?_⟩
    have heq : Sum.elim lam (fun k ↦ w (Sum.inr k)) = w := by
      ext idx; cases idx with
      | inl j => rw [Sum.elim_inl, hlam j, hw_inl j]
      | inr _ => rfl
    rw [heq]; exact hw_kkt

/-- Equivalence between `IsMFNLambdaPoised y B Λ` and uniform bounding `|mfnLagrangePoly y j x| ≤ Λ`
for all `x ∈ B` and `j : Fin (p + 1)`. -/
theorem isMFNLambdaPoised_iff_abs_mfnLagrangePoly_le {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n))
    (B : Set (EuclideanSpace ℝ (Fin n))) (Λ : ℝ) :
    IsMFNLambdaPoised y B Λ ↔
      IsMFNPoised y ∧ ∀ x ∈ B, ∀ j : Fin (p + 1), |mfnLagrangePoly y j x| ≤ Λ := by
  rw [isMFNLambdaPoised_def]
  refine and_congr_right fun hpoised ↦ ⟨?_, ?_⟩
  · intro h x hx j
    obtain ⟨lam, hsol, hbound⟩ := h x hx
    rw [← (hpoised.isMFNMultiplierSol_iff_eq_mfnLagrangePoly x lam).mp hsol j]
    exact hbound j
  · intro h x hx
    exact ⟨fun j ↦ mfnLagrangePoly y j x,
      (hpoised.isMFNMultiplierSol_iff_eq_mfnLagrangePoly x _).mpr fun _ ↦ rfl, h x hx⟩

private def shiftScaleLinearCoeff {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) : Fin 1 ⊕ Fin n → ℝ
  | Sum.inl _ => evalFull αL αQ c
  | Sum.inr r => s * (∇ (evalFull αL αQ) c) r

private lemma evalFull_shiftScaleLinearCoeff {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (s : ℝ)
    (αL : Fin 1 ⊕ Fin n → ℝ) (αQ : QuadIdx n → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    evalFull (shiftScaleLinearCoeff c s αL αQ) (s ^ 2 • αQ) z =
      evalFull αL αQ (c + s • z) := by
  have hsub := evalFull_sub_eq αL αQ c (c + s • z)
  rw [add_sub_cancel_left] at hsub
  have hmodel := congrFun (evalFull_eq_quadraticModel
    (shiftScaleLinearCoeff c s αL αQ) (s ^ 2 • αQ)) z
  rw [hmodel, Optimization.quadraticModel_def, sub_zero, symMatOfQuadCoeff_smul]
  dsimp only [shiftScaleLinearCoeff]
  have hlin : ⟪WithLp.toLp 2 (fun r ↦ s * (∇ (evalFull αL αQ) c) r), z⟫_ℝ =
      ⟪∇ (evalFull αL αQ) c, s • z⟫_ℝ := by
    simp only [PiLp.inner_apply, PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad : ⟪z, ((s ^ 2 • symMatOfQuadCoeff αQ).toEuclideanLin.toContinuousLinearMap) z⟫_ℝ =
      ⟪s • z, (symMatOfQuadCoeff αQ).toEuclideanLin (s • z)⟫_ℝ := by
    rw [LinearMap.coe_toContinuousLinearMap']
    simp only [map_smul, LinearMap.smul_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real]
    ring
  rw [hlin, hquad]
  linarith

private lemma sampleLinearMatrix_transpose_mulVec_scaled_eq_zero_iff {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : δ ≠ 0) (u : Fin (p + 1) → ℝ) :
    (sampleLinearMatrix y)ᵀ *ᵥ u = 0 ↔
      (sampleLinearMatrix (fun i ↦ δ⁻¹ • (y i - y 0)))ᵀ *ᵥ u = 0 := by
  let ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hy_eq : ∀ i : Fin (p + 1), y i = y 0 + δ • ŷ i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_smul, mul_inv_cancel₀ hδ, one_smul, add_sub_cancel]
  have hŷ_eq : ∀ i : Fin (p + 1), ŷ i = -(δ⁻¹ • y 0) + δ⁻¹ • y i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_sub]; abel
  have hdot_iff : ∀ w : Fin (p + 1) → EuclideanSpace ℝ (Fin n),
      (sampleLinearMatrix w)ᵀ *ᵥ u = 0 ↔
        ∀ αL : Fin 1 ⊕ Fin n → ℝ, ∑ i : Fin (p + 1), u i * evalFull αL 0 (w i) = 0 := fun w ↦ by
    constructor
    · intro hw αL
      have hsum : ∑ i : Fin (p + 1), u i * evalFull αL 0 (w i) =
          dotProduct ((sampleLinearMatrix w)ᵀ *ᵥ u) αL := by
        simp_rw [evalFull_apply_sample w αL 0, Matrix.mulVec_zero, add_zero]
        exact dotProduct_mulVec_right (sampleLinearMatrix w) u αL
      rw [hsum, hw, zero_dotProduct]
    · intro hα
      ext k
      have hk := hα (Pi.single k 1)
      have hsum : ∑ i : Fin (p + 1), u i * evalFull (Pi.single k 1) 0 (w i) =
          ((sampleLinearMatrix w)ᵀ *ᵥ u) k := by
        simp_rw [evalFull_apply_sample w (Pi.single k 1) 0, Matrix.mulVec_zero, add_zero]
        rw [← dotProduct, dotProduct_mulVec_right]; simp
      rwa [hsum] at hk
  rw [hdot_iff y, hdot_iff ŷ]
  constructor
  · intro hy0 αL
    have heq : ∀ i : Fin (p + 1),
        evalFull αL 0 (ŷ i) = evalFull (shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ αL 0) 0 (y i) :=
      fun i ↦ by
        simpa only [smul_zero, ← hŷ_eq i] using
          (evalFull_shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ αL 0 (y i)).symm
    simp_rw [heq]; exact hy0 _
  · intro hŷ0 αL
    have heq : ∀ i : Fin (p + 1),
        evalFull αL 0 (y i) = evalFull (shiftScaleLinearCoeff (y 0) δ αL 0) 0 (ŷ i) :=
      fun i ↦ by
        simpa only [smul_zero, ← hy_eq i] using
          (evalFull_shiftScaleLinearCoeff (y 0) δ αL 0 (ŷ i)).symm
    simp_rw [heq]; exact hŷ0 _

private lemma sampleQuadMatrix_transpose_mulVec_scaled_of_ker {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) (δ : ℝ) {u : Fin (p + 1) → ℝ}
    (hker : (sampleLinearMatrix (fun i ↦ δ⁻¹ • (y i - y 0)))ᵀ *ᵥ u = 0) (h1 : δ ≠ 0) :
    (sampleQuadMatrix y)ᵀ *ᵥ u =
      δ ^ 2 • ((sampleQuadMatrix (fun i ↦ δ⁻¹ • (y i - y 0)))ᵀ *ᵥ u) := by
  let ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hy_eq : ∀ i : Fin (p + 1), y i = y 0 + δ • ŷ i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_smul, mul_inv_cancel₀ h1, one_smul, add_sub_cancel]
  ext q
  let eq_vec : QuadIdx n → ℝ := Pi.single q 1
  have hshift : ∀ i : Fin (p + 1), evalFull 0 eq_vec (y i) =
      evalFull (shiftScaleLinearCoeff (y 0) δ 0 eq_vec) (δ ^ 2 • eq_vec) (ŷ i) := fun i ↦ by
    rw [evalFull_shiftScaleLinearCoeff, ← hy_eq i]
  have hsum_y : ∑ i : Fin (p + 1), u i * evalFull 0 eq_vec (y i) =
      ((sampleQuadMatrix y)ᵀ *ᵥ u) q := by
    simp_rw [evalFull_apply_sample y 0 eq_vec, Matrix.mulVec_zero, zero_add]
    rw [← dotProduct, dotProduct_mulVec_right]; simp [eq_vec]
  have hsum_ŷ : ∑ i : Fin (p + 1),
      u i * evalFull (shiftScaleLinearCoeff (y 0) δ 0 eq_vec) (δ ^ 2 • eq_vec) (ŷ i) =
      (δ ^ 2 • ((sampleQuadMatrix ŷ)ᵀ *ᵥ u)) q := by
    simp_rw [evalFull_apply_sample ŷ _ (δ ^ 2 • eq_vec)]
    rw [← dotProduct, dotProduct_add, dotProduct_mulVec_right, dotProduct_mulVec_right, hker,
      zero_dotProduct, zero_add, dotProduct_smul, smul_eq_mul]
    simp [eq_vec]
  rw [← hsum_y, ← hsum_ŷ]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hshift i]

private lemma eq_zero_of_evalFull_zero {n : ℕ} {αL : Fin 1 ⊕ Fin n → ℝ}
    (hfun : evalFull αL 0 = evalFull 0 0) : αL = 0 := by
  have hrepr : (⟨evalFull αL 0, evalFull_zero_quad_mem_polynomialsDegLE_one αL⟩ :
      polynomialsDegLE (Fin n) 1) = 0 := by
    ext z; simpa [evalFull_def] using congrFun hfun z
  have hsum : ∑ k : Fin 1 ⊕ Fin n, αL k • natLinearBasis n k = 0 := by
    ext z
    simpa [Submodule.coe_sum, Finset.sum_apply, evalFull_def] using
      congrArg (fun f : polynomialsDegLE (Fin n) 1 ↦ (f : EuclideanSpace ℝ (Fin n) → ℝ) z) hrepr
  exact funext (Fintype.linearIndependent_iff.mp (natLinearBasis n).linearIndependent αL hsum)

/-- Shift and scale invariance of MFN poisedness: for `0 < δ`, `y` is MFN poised if and only if
the shifted and scaled sample set `fun i ↦ δ⁻¹ • (y i - y 0)` is MFN poised. -/
theorem isMFNPoised_scaled_iff {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    IsMFNPoised y ↔ IsMFNPoised (fun i ↦ δ⁻¹ • (y i - y 0)) := by
  let ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hy_eq : ∀ i : Fin (p + 1), y i = y 0 + δ • ŷ i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hŷ_eq : ∀ i : Fin (p + 1), ŷ i = -(δ⁻¹ • y 0) + δ⁻¹ • y i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_sub]; abel
  have hinj_iff : Function.Injective (sampleLinearMatrix y).mulVec ↔
      Function.Injective (sampleLinearMatrix ŷ).mulVec := by
    have hinj_eval : ∀ w : Fin (p + 1) → EuclideanSpace ℝ (Fin n),
        Function.Injective (sampleLinearMatrix w).mulVec ↔
          ∀ αL : Fin 1 ⊕ Fin n → ℝ, (∀ i, evalFull αL 0 (w i) = 0) → αL = 0 := fun w ↦ by
      constructor
      · intro hw αL hα
        refine hw (funext fun i ↦ ?_)
        have hi := evalFull_apply_sample w αL 0 i
        rw [Matrix.mulVec_zero, add_zero, hα i] at hi
        rw [← hi, Matrix.mulVec_zero, Pi.zero_apply]
      · intro hw α₁ α₂ hα
        refine sub_eq_zero.mp (hw (α₁ - α₂) fun i ↦ ?_)
        rw [evalFull_apply_sample, Matrix.mulVec_zero, add_zero, Matrix.mulVec_sub, hα,
          sub_self, Pi.zero_apply]
    rw [hinj_eval y, hinj_eval ŷ]
    constructor
    · intro hy_inj αL hα
      let βL := shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ αL 0
      have hβ0 : βL = 0 := hy_inj βL fun i ↦ by
        have h := evalFull_shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ αL 0 (y i)
        rwa [smul_zero, ← hŷ_eq i, hα i] at h
      refine eq_zero_of_evalFull_zero (funext fun z ↦ ?_)
      have h := evalFull_shiftScaleLinearCoeff (y 0) δ βL 0 z
      have hb := evalFull_shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ αL 0 (y 0 + δ • z)
      have hpt : -(δ⁻¹ • y 0) + δ⁻¹ • (y 0 + δ • z) = z := by
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hδ.ne', one_smul]; abel
      rw [smul_zero, hpt] at hb
      rw [smul_zero] at h
      rw [← hb, ← h, hβ0]
      simp [shiftScaleLinearCoeff, evalFull_def, gradient_evalFull]
    · intro hŷ_inj αL hα
      let βL := shiftScaleLinearCoeff (y 0) δ αL 0
      have hβ0 : βL = 0 := hŷ_inj βL fun i ↦ by
        have h := evalFull_shiftScaleLinearCoeff (y 0) δ αL 0 (ŷ i)
        rwa [smul_zero, ← hy_eq i, hα i] at h
      refine eq_zero_of_evalFull_zero (funext fun x ↦ ?_)
      have h := evalFull_shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ βL 0 x
      have hb := evalFull_shiftScaleLinearCoeff (y 0) δ αL 0 (-(δ⁻¹ • y 0) + δ⁻¹ • x)
      have hpt : y 0 + δ • (-(δ⁻¹ • y 0) + δ⁻¹ • x) = x := by
        simp only [smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hδ.ne', one_smul]; abel
      rw [smul_zero, hpt] at hb
      rw [smul_zero] at h
      rw [← hb, ← h, hβ0]
      simp [shiftScaleLinearCoeff, evalFull_def, gradient_evalFull]
  rw [isMFNPoised_iff_injective_and_posDef y, isMFNPoised_iff_injective_and_posDef ŷ]
  refine and_congr hinj_iff ⟨?_, ?_⟩
  · intro hpos u hker_ŷ hu
    have hker_y := (sampleLinearMatrix_transpose_mulVec_scaled_eq_zero_iff y hδ.ne' u).mpr hker_ŷ
    have hpos_y := hpos u hker_y hu
    rw [dotProduct_sampleQuadMatrix_mul_transpose,
      sampleQuadMatrix_transpose_mulVec_scaled_of_ker y δ hker_ŷ hδ.ne'] at hpos_y
    rw [dotProduct_sampleQuadMatrix_mul_transpose]
    have hfactor : (∑ q : QuadIdx n, ((δ ^ 2 • ((sampleQuadMatrix ŷ)ᵀ *ᵥ u)) q) ^ 2) =
        δ ^ 4 * ∑ q : QuadIdx n, (((sampleQuadMatrix ŷ)ᵀ *ᵥ u) q) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
    rw [hfactor] at hpos_y
    exact pos_of_mul_pos_right hpos_y (by positivity)
  · intro hpos u hker_y hu
    have hker_ŷ := (sampleLinearMatrix_transpose_mulVec_scaled_eq_zero_iff y hδ.ne' u).mp hker_y
    have hpos_ŷ := hpos u hker_ŷ hu
    rw [dotProduct_sampleQuadMatrix_mul_transpose,
      sampleQuadMatrix_transpose_mulVec_scaled_of_ker y δ hker_ŷ hδ.ne']
    rw [dotProduct_sampleQuadMatrix_mul_transpose] at hpos_ŷ
    have hfactor : (∑ q : QuadIdx n, ((δ ^ 2 • ((sampleQuadMatrix ŷ)ᵀ *ᵥ u)) q) ^ 2) =
        δ ^ 4 * ∑ q : QuadIdx n, (((sampleQuadMatrix ŷ)ᵀ *ᵥ u) q) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by simp [smul_eq_mul]; ring
    rw [hfactor]
    exact mul_pos (by positivity) hpos_ŷ

/-- Under `IsMFNPoised y` and `0 < δ`, the quadratic coefficients of the `j`-th MFN Lagrange
polynomial scale by `δ ^ 2` when shifting by `y 0` and scaling by `δ⁻¹`, and
`mfnLagrangePoly ŷ j z = mfnLagrangePoly y j (y 0 + δ • z)`. -/
theorem IsMFNPoised.mfnLagrangePoly_scaled {n p : ℕ}
    {y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)} (h : IsMFNPoised y)
    {δ : ℝ} (hδ : 0 < δ) (j : Fin (p + 1)) :
    mfnLagrangeQuadCoeff (fun i ↦ δ⁻¹ • (y i - y 0)) j =
      δ ^ 2 • mfnLagrangeQuadCoeff y j ∧
    ∀ z : EuclideanSpace ℝ (Fin n),
      mfnLagrangePoly (fun i ↦ δ⁻¹ • (y i - y 0)) j z = mfnLagrangePoly y j (y 0 + δ • z) := by
  let ŷ : Fin (p + 1) → EuclideanSpace ℝ (Fin n) := fun i ↦ δ⁻¹ • (y i - y 0)
  have hŷ : IsMFNPoised ŷ := (isMFNPoised_scaled_iff y hδ).mp h
  let αL := mfnLagrangeLinearCoeff y j
  let αQ := mfnLagrangeQuadCoeff y j
  let αLs := shiftScaleLinearCoeff (y 0) δ αL αQ
  let αQs := δ ^ 2 • αQ
  have hy_eq : ∀ i : Fin (p + 1), y i = y 0 + δ • ŷ i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
  have hŷ_eq : ∀ i : Fin (p + 1), ŷ i = -(δ⁻¹ • y 0) + δ⁻¹ • y i := fun i ↦ by
    dsimp only [ŷ]; rw [smul_sub]; abel
  have hsol_y := h.isMFNLagrangeCoeff j
  have hsol_ŷ : IsMFNLagrangeCoeff ŷ j αLs αQs := by
    refine ⟨?_, fun βLs βQs hβs ↦ ?_⟩
    · ext i
      rw [← evalFull_apply_sample, evalFull_shiftScaleLinearCoeff, ← hy_eq i,
        evalFull_apply_sample, hsol_y.1]
    · let βL := shiftScaleLinearCoeff (-(δ⁻¹ • y 0)) δ⁻¹ βLs βQs
      let βQ := (δ⁻¹) ^ 2 • βQs
      have hfeas_β : sampleLinearMatrix y *ᵥ βL + sampleQuadMatrix y *ᵥ βQ = Pi.single j 1 := by
        ext i
        rw [← evalFull_apply_sample, evalFull_shiftScaleLinearCoeff, ← hŷ_eq i,
          evalFull_apply_sample, hβs]
      have hmin_y := hsol_y.2 βL βQ hfeas_β
      have hnorm_α : ‖WithLp.toLp 2 αQs‖ ^ 2 = δ ^ 4 * ‖WithLp.toLp 2 αQ‖ ^ 2 := by
        change ‖δ ^ 2 • WithLp.toLp 2 αQ‖ ^ 2 = _
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg δ), mul_pow]; ring
      have hnorm_β : ‖WithLp.toLp 2 βQ‖ ^ 2 = (δ ^ 4)⁻¹ * ‖WithLp.toLp 2 βQs‖ ^ 2 := by
        change ‖(δ⁻¹) ^ 2 • WithLp.toLp 2 βQs‖ ^ 2 = _
        rw [norm_smul, Real.norm_of_nonneg (sq_nonneg δ⁻¹), mul_pow]
        have hp : ((δ⁻¹) ^ 2) ^ 2 = (δ ^ 4)⁻¹ := by field_simp [hδ.ne']
        rw [hp]
      rw [hnorm_β] at hmin_y
      rw [hnorm_α]
      have hmul := mul_le_mul_of_nonneg_left hmin_y (by positivity : 0 ≤ δ ^ 4)
      have hcancel : δ ^ 4 * ((1 / 2 : ℝ) * ((δ ^ 4)⁻¹ * ‖WithLp.toLp 2 βQs‖ ^ 2)) =
          (1 / 2 : ℝ) * ‖WithLp.toLp 2 βQs‖ ^ 2 := by field_simp [hδ.ne']
      linarith
  obtain ⟨hL_eq, hQ_eq⟩ := (hŷ.isMFNLagrangeCoeff_iff j αLs αQs).mp hsol_ŷ
  refine ⟨hQ_eq.symm, fun z ↦ ?_⟩
  rw [mfnLagrangePoly_apply, ← hL_eq, ← hQ_eq, evalFull_shiftScaleLinearCoeff,
    mfnLagrangePoly_apply]

/-- Shift and scale invariance of MFN $\Lambda$-poisedness: for `0 < δ`, `y` is $\Lambda$-poised in
the MFN sense on `Metric.closedBall (y 0) δ` if and only if `fun i ↦ δ⁻¹ • (y i - y 0)` is
$\Lambda$-poised in the MFN sense on `Metric.closedBall 0 1`. -/
theorem isMFNLambdaPoised_scaled_iff {n p : ℕ}
    (y : Fin (p + 1) → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) (Λ : ℝ) :
    IsMFNLambdaPoised y (Metric.closedBall (y 0) δ) Λ ↔
      IsMFNLambdaPoised (fun i ↦ δ⁻¹ • (y i - y 0)) (Metric.closedBall 0 1) Λ := by
  rw [isMFNLambdaPoised_iff_abs_mfnLagrangePoly_le,
    isMFNLambdaPoised_iff_abs_mfnLagrangePoly_le]
  constructor
  · rintro ⟨hy_poised, hbound⟩
    refine ⟨(isMFNPoised_scaled_iff y hδ).mp hy_poised, fun z hz j ↦ ?_⟩
    rw [(hy_poised.mfnLagrangePoly_scaled hδ j).2 z]
    apply hbound
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hδ.le]
    have hz1 : ‖z‖ ≤ 1 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz
    calc δ * ‖z‖ ≤ δ * 1 := mul_le_mul_of_nonneg_left hz1 hδ.le
      _ = δ := mul_one δ
  · rintro ⟨hŷ_poised, hbound⟩
    have hy_poised : IsMFNPoised y := (isMFNPoised_scaled_iff y hδ).mpr hŷ_poised
    refine ⟨hy_poised, fun x hx j ↦ ?_⟩
    let z : EuclideanSpace ℝ (Fin n) := δ⁻¹ • (x - y 0)
    have hxz : x = y 0 + δ • z := by
      dsimp only [z]; rw [smul_smul, mul_inv_cancel₀ hδ.ne', one_smul, add_sub_cancel]
    have hz_mem : z ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [z]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδ.le)]
      have hx_norm : ‖x - y 0‖ ≤ δ := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hx
      calc δ⁻¹ * ‖x - y 0‖ ≤ δ⁻¹ * δ := mul_le_mul_of_nonneg_left hx_norm (inv_nonneg.mpr hδ.le)
        _ = 1 := inv_mul_cancel₀ hδ.ne'
    rw [hxz, ← (hy_poised.mfnLagrangePoly_scaled hδ j).2 z]
    exact hbound z hz_mem j

end MFNLambdaPoisednessAndScaling

end Papers.arxiv_2205_11358
