module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Hossein Amani, Simone Bombari,
   Marco Mondelli, Rattana Pukdee, Stefano Rini, "Sharp asymptotics on the compression of
   two-layer neural networks", arXiv:2205.08199 (v1), https://arxiv.org/abs/2205.08199. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ReluGaussianKernel
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2205_08199.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Scaling Coefficient Optimization and ReLU Gaussian Kernel Expansion

Formalizes the vectorized quadratic representation of the Gaussian population $L^2$ loss, range
membership of the cross-correlation vector in the kernel Gram matrix, closed-form minimization
over the compressed output scaling coefficients, and the exact arc-cosine closed form and
Hermite/Taylor series expansion of the ReLU Gaussian kernel for `arXiv:2205.08199v1`.

## Main declarations

* `kernelMatrix_apply_eq_reluGaussianKernel`, `kernelMatrix_eq_of_reluGaussianKernel`.
* `integral_twoLayerNet_mul_twoLayerNet`, `populationLoss_eq_quadForm`.
* `dotProduct_crossCorrelationVec_eq_zero_of_mulVec_eq_zero`,
  `mem_range_toEuclideanLin_of_orth_ker`,
  `kernelMatrix_mulVec_covariancePseudoInverse_of_orth_ker`,
  `mem_range_toEuclideanLin_crossCorrelationVec`,
  `kernelMatrix_mulVec_covariancePseudoInverse_crossCorrelationVec`.
* `convexOn_populationLoss`, `hasGradientAt_populationLoss`,
  `kernelMatrix_mulVec_inv_smul_optimalScaling`, `hasGradientAt_populationLoss_optimalScaling`,
  `populationLoss_sub_optimalScaling`, `populationLoss_optimalScaling_le`,
  `isMinOn_populationLoss_optimalScaling`, `populationLoss_eq_optimalScaling_iff`,
  `populationLoss_optimalScaling_eq`.
* `kernelMatrix_apply_eq_reluArcKernel`, `reluGaussianKernel_eq_closed_form`,
  `kernelMatrix_apply_eq_closed_form`, `hasSum_reluGaussianKernel`, `hasSum_kernelMatrix_apply`,
  `summable_reluKernelCoeff_mul_inner_pow`, `reluGaussianKernel_eq_tsum`,
  `kernelMatrix_apply_eq_tsum`.

## Source correspondence

From `arxiv_version1.tex` (`arXiv:2205.08199v1`):

* `eq:vec loss` (Section II): `populationLoss_eq_quadForm`.
* Lemma `lem:optimal be`, `eq:optimal b when g fixed`, `eq:vec loss simple` (Section III):
  `convexOn_populationLoss`, `hasGradientAt_populationLoss`,
  `kernelMatrix_mulVec_inv_smul_optimalScaling`, `hasGradientAt_populationLoss_optimalScaling`,
  `populationLoss_sub_optimalScaling`, `populationLoss_optimalScaling_le`,
  `isMinOn_populationLoss_optimalScaling`, `populationLoss_eq_optimalScaling_iff`,
  `populationLoss_optimalScaling_eq`.
* Range-membership remark justifying the Moore–Penrose pseudoinverse (Section III):
  `dotProduct_crossCorrelationVec_eq_zero_of_mulVec_eq_zero`,
  `mem_range_toEuclideanLin_crossCorrelationVec`,
  `kernelMatrix_mulVec_covariancePseudoInverse_crossCorrelationVec`.
* Lemma `lem:expansion`, `eq:closed g`, `eq:expansion` (Section III):
  `kernelMatrix_apply_eq_reluArcKernel`, `reluGaussianKernel_eq_closed_form`,
  `kernelMatrix_apply_eq_closed_form`, `hasSum_reluGaussianKernel`, `hasSum_kernelMatrix_apply`,
  `reluGaussianKernel_eq_tsum`, `kernelMatrix_apply_eq_tsum`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_08199

open MeasureTheory ProbabilityTheory Matrix InnerProductSpace
open scoped InnerProductSpace RealInnerProductSpace

/-! ### Vectorized Quadratic Form of the Population Loss -/

section VectorizedLoss

/-- Identification of entries of `kernelMatrix` with `ProbabilityTheory.reluGaussianKernel`. -/
theorem kernelMatrix_apply_eq_reluGaussianKernel {d M N : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d))
    (i : Fin M) (j : Fin N) :
    kernelMatrix u v i j = ProbabilityTheory.reluGaussianKernel (u i) (v j) := by
  rw [kernelMatrix_apply, ProbabilityTheory.reluGaussianKernel_def]

/-- Matrix-level identification of `kernelMatrix` with `ProbabilityTheory.reluGaussianKernel`. -/
theorem kernelMatrix_eq_of_reluGaussianKernel {d M N : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin d)) (v : Fin N → EuclideanSpace ℝ (Fin d)) :
    kernelMatrix u v = Matrix.of fun i j ↦ ProbabilityTheory.reluGaussianKernel (u i) (v j) := by
  ext i j
  exact kernelMatrix_apply_eq_reluGaussianKernel u v i j

/-- Bilinear Gaussian $L^2$ expectation of the product of two two-layer ReLU networks. -/
theorem integral_twoLayerNet_mul_twoLayerNet {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), twoLayerNet a w x * twoLayerNet b v x
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (N : ℝ)⁻¹ * (M : ℝ)⁻¹ * (a ⬝ᵥ kernelMatrix w v *ᵥ b) := by
  have hpoint :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ twoLayerNet a w x * twoLayerNet b v x) =
        fun x ↦ (N : ℝ)⁻¹ * (M : ℝ)⁻¹ *
          ∑ i : Fin N, ∑ j : Fin M,
            (a i * b j) * (Real.relu ⟪w i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ) := by
    funext x
    simp only [twoLayerNet_apply]
    calc
      ((N : ℝ)⁻¹ * ∑ i : Fin N, a i * Real.relu ⟪w i, x⟫_ℝ) *
          ((M : ℝ)⁻¹ * ∑ j : Fin M, b j * Real.relu ⟪v j, x⟫_ℝ)
        = (N : ℝ)⁻¹ * (M : ℝ)⁻¹ *
            ((∑ i : Fin N, a i * Real.relu ⟪w i, x⟫_ℝ) *
              (∑ j : Fin M, b j * Real.relu ⟪v j, x⟫_ℝ)) := by ring
      _ = (N : ℝ)⁻¹ * (M : ℝ)⁻¹ *
            ∑ i : Fin N, ∑ j : Fin M,
              (a i * b j) * (Real.relu ⟪w i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ) := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpoint, integral_const_mul, integral_finsetSum]
  · congr 1
    calc
      ∑ i : Fin N,
          ∫ x : EuclideanSpace ℝ (Fin d),
            ∑ j : Fin M, (a i * b j) * (Real.relu ⟪w i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ)
            ∂stdGaussian (EuclideanSpace ℝ (Fin d))
        = ∑ i : Fin N, ∑ j : Fin M,
            ∫ x : EuclideanSpace ℝ (Fin d),
              (a i * b j) * (Real.relu ⟪w i, x⟫_ℝ * Real.relu ⟪v j, x⟫_ℝ)
              ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
            refine Finset.sum_congr rfl fun i _ ↦ integral_finsetSum Finset.univ fun j _ ↦ ?_
            exact (integrable_relu_inner_mul_relu_inner_stdGaussian (w i) (v j)).const_mul _
      _ = ∑ i : Fin N, ∑ j : Fin M, (a i * b j) * kernelMatrix w v i j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [integral_const_mul, kernelMatrix_apply]
      _ = a ⬝ᵥ kernelMatrix w v *ᵥ b := by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  · intro i _
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_relu_inner_mul_relu_inner_stdGaussian (w i) (v j)).const_mul _

/-- Vectorized quadratic form of the population $L^2$ loss. -/
theorem populationLoss_eq_quadForm {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w b v =
      (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) -
        2 / (M : ℝ) * (b ⬝ᵥ crossCorrelationVec a v w) +
        (M : ℝ)⁻¹ ^ 2 * (b ⬝ᵥ kernelMatrix v v *ᵥ b) := by
  have hf := memLp_two_twoLayerNet_stdGaussian a w
  have hg := memLp_two_twoLayerNet_stdGaussian b v
  have hff : Integrable (fun x ↦ twoLayerNet a w x * twoLayerNet a w x)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hf.integrable_mul hf
  have hgf : Integrable (fun x ↦ twoLayerNet b v x * twoLayerNet a w x)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hg.integrable_mul hf
  have hgg : Integrable (fun x ↦ twoLayerNet b v x * twoLayerNet b v x)
      (stdGaussian (EuclideanSpace ℝ (Fin d))) := hg.integrable_mul hg
  rw [populationLoss_def]
  have hexpand :
      (fun x : EuclideanSpace ℝ (Fin d) ↦ (twoLayerNet a w x - twoLayerNet b v x) ^ 2) =
        fun x ↦ (twoLayerNet a w x * twoLayerNet a w x -
          2 * (twoLayerNet b v x * twoLayerNet a w x)) +
          twoLayerNet b v x * twoLayerNet b v x := by
    funext x; ring
  have h1 :
      ∫ x : EuclideanSpace ℝ (Fin d),
        ((twoLayerNet a w x * twoLayerNet a w x -
          2 * (twoLayerNet b v x * twoLayerNet a w x)) +
          twoLayerNet b v x * twoLayerNet b v x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (∫ x : EuclideanSpace ℝ (Fin d),
        (twoLayerNet a w x * twoLayerNet a w x -
          2 * (twoLayerNet b v x * twoLayerNet a w x))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) +
      ∫ x : EuclideanSpace ℝ (Fin d), twoLayerNet b v x * twoLayerNet b v x
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_add (hff.sub (hgf.const_mul 2)) hgg
  have h2 :
      ∫ x : EuclideanSpace ℝ (Fin d),
        (twoLayerNet a w x * twoLayerNet a w x -
          2 * (twoLayerNet b v x * twoLayerNet a w x))
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) =
      (∫ x : EuclideanSpace ℝ (Fin d), twoLayerNet a w x * twoLayerNet a w x
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))) -
      ∫ x : EuclideanSpace ℝ (Fin d), 2 * (twoLayerNet b v x * twoLayerNet a w x)
        ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
    integral_sub hff (hgf.const_mul 2)
  rw [hexpand, h1, h2, integral_const_mul, integral_twoLayerNet_mul_twoLayerNet a w a w,
    integral_twoLayerNet_mul_twoLayerNet b v a w, integral_twoLayerNet_mul_twoLayerNet b v b v,
    crossCorrelationVec_def, dotProduct_smul, smul_eq_mul]
  ring

end VectorizedLoss

/-! ### Range Membership and Moore–Penrose Projection -/

section RangeMembership

private lemma toEuclideanLin_apply_eq {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (x : EuclideanSpace ℝ (Fin M)) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]

private lemma inner_toEuclideanLin_eq_dot {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ)
    (x y : EuclideanSpace ℝ (Fin M)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := congrFun (toEuclideanLin_apply_eq A y) i
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  exact congrArg (x.ofLp i * ·) hi

/-- Any vector in the kernel of `kernelMatrix v v` is orthogonal to `crossCorrelationVec a v w`. -/
theorem dotProduct_crossCorrelationVec_eq_zero_of_mulVec_eq_zero {d M N : ℕ}
    (a : Fin N → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin M → ℝ)
    (hk : kernelMatrix v v *ᵥ k = 0) :
    k ⬝ᵥ crossCorrelationVec a v w = 0 := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [dotProduct]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    set C : ℝ := (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a)
    set C' : ℝ := 2 / (M : ℝ) * (k ⬝ᵥ crossCorrelationVec a v w)
    have hline : ∀ η : ℝ, 0 ≤ C - η * C' := by
      intro η
      have hnonneg := populationLoss_nonneg a w (η • k) v
      rw [populationLoss_eq_quadForm] at hnonneg
      have hquad : (η • k) ⬝ᵥ kernelMatrix v v *ᵥ (η • k) = 0 := by
        rw [Matrix.mulVec_smul, hk, smul_zero, dotProduct_zero]
      rw [hquad, mul_zero, add_zero, smul_dotProduct, smul_eq_mul] at hnonneg
      linarith
    have hC'_eq : C' = 0 := by
      by_contra hC'
      have hcontra := hline ((C + 1) / C')
      rw [div_mul_cancel₀ (C + 1) hC'] at hcontra
      linarith
    have hcoeff : (2 : ℝ) / (M : ℝ) ≠ 0 := div_ne_zero two_ne_zero hM_ne
    exact (mul_eq_zero.mp hC'_eq).resolve_left hcoeff

/-- A vector orthogonal to the kernel of `kernelMatrix v v` lies in its Euclidean range. -/
theorem mem_range_toEuclideanLin_of_orth_ker {d M : ℕ}
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (u : Fin M → ℝ)
    (hu : ∀ k : Fin M → ℝ, kernelMatrix v v *ᵥ k = 0 → k ⬝ᵥ u = 0) :
    WithLp.toLp 2 u ∈ LinearMap.range (kernelMatrix v v).toEuclideanLin := by
  rw [← Submodule.orthogonal_orthogonal (LinearMap.range (kernelMatrix v v).toEuclideanLin)]
  rw [Submodule.mem_orthogonal]
  intro y hy
  have hker : kernelMatrix v v *ᵥ y.ofLp = 0 := by
    have hinner_zero :
        ⟪(kernelMatrix v v).toEuclideanLin ((kernelMatrix v v).toEuclideanLin y), y⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal _ _).mp hy _ (LinearMap.mem_range_self _ _)
    have hsq :
        ⟪(kernelMatrix v v).toEuclideanLin y, (kernelMatrix v v).toEuclideanLin y⟫_ℝ = 0 := by
      rw [inner_toEuclideanLin_eq_dot, toEuclideanLin_apply_eq, Matrix.dotProduct_mulVec,
        ← Matrix.vecMul_transpose, kernelMatrix_transpose]
      rw [real_inner_comm, inner_toEuclideanLin_eq_dot, toEuclideanLin_apply_eq] at hinner_zero
      simpa [Matrix.dotProduct_mulVec] using hinner_zero
    have hzero : (kernelMatrix v v).toEuclideanLin y = 0 := inner_self_eq_zero.mp hsq
    rw [← toEuclideanLin_apply_eq, hzero]; rfl
  have hdot : y.ofLp ⬝ᵥ u = 0 := hu y.ofLp hker
  rw [PiLp.inner_apply]
  simpa [dotProduct, mul_comm] using hdot

/-- Left-projection identity `G_{VV} (G_{VV}^+ u) = u` for vectors orthogonal to `ker G_{VV}`. -/
theorem kernelMatrix_mulVec_covariancePseudoInverse_of_orth_ker {d M : ℕ}
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (u : Fin M → ℝ)
    (hu : ∀ k : Fin M → ℝ, kernelMatrix v v *ᵥ k = 0 → k ⬝ᵥ u = 0) :
    kernelMatrix v v *ᵥ ((kernelMatrix v v).covariancePseudoInverse *ᵥ u) = u := by
  have hproj := Matrix.toEuclideanLin_mul_covariancePseudoInverse (posSemidef_kernelMatrix v)
  have hmem := mem_range_toEuclideanLin_of_orth_ker v u hu
  have happly :
      ((kernelMatrix v v) * (kernelMatrix v v).covariancePseudoInverse).toEuclideanLin
        (WithLp.toLp 2 u) = WithLp.toLp 2 u := by
    rw [hproj]
    exact Submodule.starProjection_eq_self_iff.mpr hmem
  have hofLp := congrArg WithLp.ofLp happly
  rw [toEuclideanLin_apply_eq, ← Matrix.mulVec_mulVec] at hofLp
  exact hofLp

/-- The cross-correlation vector lies in the range of `kernelMatrix v v`. -/
theorem mem_range_toEuclideanLin_crossCorrelationVec {d M N : ℕ}
    (a : Fin N → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    WithLp.toLp 2 (crossCorrelationVec a v w) ∈
      LinearMap.range (kernelMatrix v v).toEuclideanLin :=
  mem_range_toEuclideanLin_of_orth_ker v (crossCorrelationVec a v w)
    (dotProduct_crossCorrelationVec_eq_zero_of_mulVec_eq_zero a v w)

/-- Moore–Penrose projection identity `G_{VV} (G_{VV}^+ s) = s` for the cross-correlation
vector. -/
theorem kernelMatrix_mulVec_covariancePseudoInverse_crossCorrelationVec {d M N : ℕ}
    (a : Fin N → ℝ) (v : Fin M → EuclideanSpace ℝ (Fin d))
    (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    kernelMatrix v v *ᵥ ((kernelMatrix v v).covariancePseudoInverse *ᵥ crossCorrelationVec a v w) =
      crossCorrelationVec a v w :=
  kernelMatrix_mulVec_covariancePseudoInverse_of_orth_ker v (crossCorrelationVec a v w)
    (dotProduct_crossCorrelationVec_eq_zero_of_mulVec_eq_zero a v w)

end RangeMembership

/-! ### Optimal Compressed Output Scalings -/

section OptimalScaling

/-- The population loss is convex as a function of the compressed output scaling coefficients. -/
theorem convexOn_populationLoss {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (fun b : Fin M → ℝ ↦ populationLoss a w b v) := by
  refine ⟨convex_univ, fun b₁ _ b₂ _ t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  simp only [smul_eq_mul]
  rw [populationLoss_def, populationLoss_def, populationLoss_def]
  have hnet (x : EuclideanSpace ℝ (Fin d)) :
      twoLayerNet a w x - twoLayerNet (t₁ • b₁ + t₂ • b₂) v x =
        t₁ * (twoLayerNet a w x - twoLayerNet b₁ v x) +
          t₂ * (twoLayerNet a w x - twoLayerNet b₂ v x) := by
    simp only [twoLayerNet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    have h1 : t₁ * ((N : ℝ)⁻¹ * ∑ n : Fin N, a n * Real.relu ⟪w n, x⟫_ℝ) +
        t₂ * ((N : ℝ)⁻¹ * ∑ n : Fin N, a n * Real.relu ⟪w n, x⟫_ℝ) =
        (N : ℝ)⁻¹ * ∑ n : Fin N, a n * Real.relu ⟪w n, x⟫_ℝ := by
      rw [← add_mul, hsum, one_mul]
    linarith
  have hint (b : Fin M → ℝ) :
      Integrable (fun x ↦ (twoLayerNet a w x - twoLayerNet b v x) ^ 2)
        (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ((memLp_two_twoLayerNet_stdGaussian a w).sub
      (memLp_two_twoLayerNet_stdGaussian b v)).integrable_sq
  have hpoint (x : EuclideanSpace ℝ (Fin d)) :
      (twoLayerNet a w x - twoLayerNet (t₁ • b₁ + t₂ • b₂) v x) ^ 2 ≤
        t₁ * (twoLayerNet a w x - twoLayerNet b₁ v x) ^ 2 +
          t₂ * (twoLayerNet a w x - twoLayerNet b₂ v x) ^ 2 := by
    rw [hnet x]
    have hsq : 0 ≤ t₁ * t₂ *
        ((twoLayerNet a w x - twoLayerNet b₁ v x) - (twoLayerNet a w x - twoLayerNet b₂ v x)) ^ 2 :=
      mul_nonneg (mul_nonneg ht₁ ht₂) (sq_nonneg _)
    nlinarith [sq_nonneg (twoLayerNet a w x - twoLayerNet b₁ v x),
      sq_nonneg (twoLayerNet a w x - twoLayerNet b₂ v x)]
  calc
    ∫ x, (twoLayerNet a w x - twoLayerNet (t₁ • b₁ + t₂ • b₂) v x) ^ 2
        ∂stdGaussian (EuclideanSpace ℝ (Fin d))
      ≤ ∫ x, (t₁ * (twoLayerNet a w x - twoLayerNet b₁ v x) ^ 2 +
          t₂ * (twoLayerNet a w x - twoLayerNet b₂ v x) ^ 2)
          ∂stdGaussian (EuclideanSpace ℝ (Fin d)) :=
        integral_mono (hint _) (((hint b₁).const_mul t₁).add ((hint b₂).const_mul t₂)) hpoint
    _ = t₁ * ∫ x, (twoLayerNet a w x - twoLayerNet b₁ v x) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) +
          t₂ * ∫ x, (twoLayerNet a w x - twoLayerNet b₂ v x) ^ 2
            ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by
        rw [integral_add ((hint b₁).const_mul t₁) ((hint b₂).const_mul t₂),
          integral_const_mul, integral_const_mul]

/-- Exact Euclidean gradient of the population loss with respect to the output scaling vector. -/
theorem hasGradientAt_populationLoss {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin M → EuclideanSpace ℝ (Fin d))
    (b : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin M) ↦ populationLoss a w y.ofLp v)
      ((2 / (M : ℝ)) •
        ((M : ℝ)⁻¹ • (kernelMatrix v v).toEuclideanLin b -
          WithLp.toLp 2 (crossCorrelationVec a v w))) b := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let G : EuclideanSpace ℝ (Fin M) →L[ℝ] EuclideanSpace ℝ (Fin M) :=
    (kernelMatrix v v).toEuclideanLin.toContinuousLinearMap
  let sE : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 (crossCorrelationVec a v w)
  have hfun : (fun y : EuclideanSpace ℝ (Fin M) ↦ populationLoss a w y.ofLp v) =
      fun y ↦ (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) -
        2 / (M : ℝ) * ⟪sE, y⟫_ℝ + (M : ℝ)⁻¹ ^ 2 * ⟪y, G y⟫_ℝ := by
    funext y
    rw [populationLoss_eq_quadForm]
    have hs : y.ofLp ⬝ᵥ crossCorrelationVec a v w = ⟪sE, y⟫_ℝ := by
      rw [PiLp.inner_apply]
      simp [sE, dotProduct]
    have hq : y.ofLp ⬝ᵥ kernelMatrix v v *ᵥ y.ofLp = ⟪y, G y⟫_ℝ := by
      rw [show G y = (kernelMatrix v v).toEuclideanLin y from rfl,
        inner_toEuclideanLin_eq_dot]
    rw [hs, hq]
  rw [hfun]
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin M) ↦ ⟪sE, y⟫_ℝ) (innerSL ℝ sE) b :=
    (innerSL ℝ sE).hasFDerivAt
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin M) ↦ ⟪y, G y⟫_ℝ)
      ((fderivInnerCLM ℝ (b, G b)).comp ((ContinuousLinearMap.id ℝ _).prod G)) b :=
    HasFDerivAt.inner ℝ (hasFDerivAt_id b) G.hasFDerivAt
  have hcomb :=
    ((hasFDerivAt_const ((N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a)) b).sub
      (hlin.const_mul (2 / (M : ℝ)))).add (hquad.const_mul ((M : ℝ)⁻¹ ^ 2))
  convert hcomb using 1
  ext y
  have hsymm : ⟪b, G y⟫_ℝ = ⟪G b, y⟫_ℝ := by
    change ⟪b, (kernelMatrix v v).toEuclideanLin y⟫_ℝ =
      ⟪(kernelMatrix v v).toEuclideanLin b, y⟫_ℝ
    rw [inner_toEuclideanLin_eq_dot, real_inner_comm, inner_toEuclideanLin_eq_dot,
      Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, kernelMatrix_transpose]
    exact dotProduct_comm _ _
  have hcomm : ⟪y, G b⟫_ℝ = ⟪G b, y⟫_ℝ := real_inner_comm _ _
  simp only [InnerProductSpace.toDual_apply_apply, FunLike.coe_add, FunLike.coe_smul,
    ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    neg_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply,
    fderivInnerCLM_apply, innerSL_apply_apply, inner_smul_left, inner_sub_left,
    RCLike.conj_to_real, smul_eq_mul, zero_sub, hsymm, hcomm]
  change (2 / (M : ℝ)) * ((M : ℝ)⁻¹ * ⟪G b, y⟫_ℝ - ⟪sE, y⟫_ℝ) = _
  ring

/-- First-order normal equation `G_{VV} (M⁻¹ b^*) = s` for `optimalScaling`. -/
theorem kernelMatrix_mulVec_inv_smul_optimalScaling {d M N : ℕ} (a : Fin N → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) (w : Fin N → EuclideanSpace ℝ (Fin d)) :
    kernelMatrix v v *ᵥ ((M : ℝ)⁻¹ • optimalScaling a v w) = crossCorrelationVec a v w := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact Subsingleton.elim _ _
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    rw [optimalScaling_def, smul_smul, inv_mul_cancel₀ hM_ne, one_smul]
    exact kernelMatrix_mulVec_covariancePseudoInverse_crossCorrelationVec a v w

/-- The Euclidean gradient of the population loss vanishes at `optimalScaling`. -/
theorem hasGradientAt_populationLoss_optimalScaling {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin M) ↦ populationLoss a w y.ofLp v)
      0 (WithLp.toLp 2 (optimalScaling a v w)) := by
  have hgrad := hasGradientAt_populationLoss a w v (WithLp.toLp 2 (optimalScaling a v w))
  have hzero :
      (M : ℝ)⁻¹ • (kernelMatrix v v).toEuclideanLin (WithLp.toLp 2 (optimalScaling a v w)) -
        WithLp.toLp 2 (crossCorrelationVec a v w) = 0 := by
    apply sub_eq_zero.mpr
    ext i
    have hnorm := congrFun (kernelMatrix_mulVec_inv_smul_optimalScaling a v w) i
    rw [Matrix.mulVec_smul] at hnorm
    have hlin := congrFun (toEuclideanLin_apply_eq (kernelMatrix v v)
      (WithLp.toLp 2 (optimalScaling a v w))) i
    simpa [hlin] using hnorm
  rw [hzero, smul_zero] at hgrad
  exact hgrad

/-- Exact quadratic excess identity around `optimalScaling`. -/
theorem populationLoss_sub_optimalScaling {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w b v =
      populationLoss a w (optimalScaling a v w) v +
        (M : ℝ)⁻¹ ^ 2 *
          ((b - optimalScaling a v w) ⬝ᵥ kernelMatrix v v *ᵥ (b - optimalScaling a v w)) := by
  set bStar : Fin M → ℝ := optimalScaling a v w
  set δ : Fin M → ℝ := b - bStar
  have hb : b = bStar + δ := by simp [δ]
  have hsymm : bStar ⬝ᵥ kernelMatrix v v *ᵥ δ = δ ⬝ᵥ kernelMatrix v v *ᵥ bStar := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, kernelMatrix_transpose]
    exact dotProduct_comm _ _
  have hnormal :
      (M : ℝ)⁻¹ * (δ ⬝ᵥ kernelMatrix v v *ᵥ bStar) = δ ⬝ᵥ crossCorrelationVec a v w := by
    rw [← smul_eq_mul, ← dotProduct_smul, ← Matrix.mulVec_smul,
      kernelMatrix_mulVec_inv_smul_optimalScaling]
  rw [populationLoss_eq_quadForm a w b v, populationLoss_eq_quadForm a w bStar v, hb]
  simp only [add_dotProduct, Matrix.mulVec_add, dotProduct_add, hsymm]
  linear_combination 2 / (M : ℝ) * hnormal

/-- Global optimality of `optimalScaling` over all compressed output scaling vectors `b`. -/
theorem populationLoss_optimalScaling_le {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w (optimalScaling a v w) v ≤ populationLoss a w b v := by
  rw [populationLoss_sub_optimalScaling a w b v]
  have hpsd :
      0 ≤ (b - optimalScaling a v w) ⬝ᵥ kernelMatrix v v *ᵥ (b - optimalScaling a v w) := by
    simpa using (posSemidef_kernelMatrix v).dotProduct_mulVec_nonneg (b - optimalScaling a v w)
  linarith [mul_nonneg (sq_nonneg (M : ℝ)⁻¹) hpsd]

/-- `optimalScaling` is a global minimizer of `populationLoss` on `Set.univ`. -/
theorem isMinOn_populationLoss_optimalScaling {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsMinOn (fun b : Fin M → ℝ ↦ populationLoss a w b v) Set.univ (optimalScaling a v w) :=
  fun b _ ↦ populationLoss_optimalScaling_le a w b v

/-- Exact characterization of all global minimizers of `populationLoss` in `b`. -/
theorem populationLoss_eq_optimalScaling_iff {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (b : Fin M → ℝ)
    (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w b v = populationLoss a w (optimalScaling a v w) v ↔
      kernelMatrix v v *ᵥ ((M : ℝ)⁻¹ • b) = crossCorrelationVec a v w := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [Subsingleton.elim _ (crossCorrelationVec a v w)]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    have hinv_ne : (M : ℝ)⁻¹ ≠ 0 := inv_ne_zero hM_ne
    rw [populationLoss_sub_optimalScaling a w b v, add_eq_left,
      mul_eq_zero_iff_left (pow_ne_zero 2 hinv_ne)]
    have hzero_iff :
        (b - optimalScaling a v w) ⬝ᵥ kernelMatrix v v *ᵥ (b - optimalScaling a v w) = 0 ↔
          kernelMatrix v v *ᵥ (b - optimalScaling a v w) = 0 := by
      simpa using (posSemidef_kernelMatrix v).dotProduct_mulVec_zero_iff
        (x := b - optimalScaling a v w)
    rw [hzero_iff, Matrix.mulVec_sub, sub_eq_zero,
      ← kernelMatrix_mulVec_inv_smul_optimalScaling a v w, Matrix.mulVec_smul, Matrix.mulVec_smul]
    exact ⟨fun h ↦ by rw [h], fun h ↦ by
      simpa [smul_smul, mul_inv_cancel₀ hM_ne] using congrArg ((M : ℝ) • ·) h⟩

/-- Exact closed-form optimal population loss after minimizing over `b`. -/
theorem populationLoss_optimalScaling_eq {d N M : ℕ} (a : Fin N → ℝ)
    (w : Fin N → EuclideanSpace ℝ (Fin d)) (v : Fin M → EuclideanSpace ℝ (Fin d)) :
    populationLoss a w (optimalScaling a v w) v =
      (N : ℝ)⁻¹ ^ 2 * (a ⬝ᵥ kernelMatrix w w *ᵥ a) -
        crossCorrelationVec a v w ⬝ᵥ
          (kernelMatrix v v).covariancePseudoInverse *ᵥ crossCorrelationVec a v w := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [populationLoss_eq_quadForm]
    simp [dotProduct]
  · have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    set G := kernelMatrix v v
    set s := crossCorrelationVec a v w
    have hpinv_dot : (G.covariancePseudoInverse *ᵥ s) ⬝ᵥ s =
        s ⬝ᵥ G.covariancePseudoInverse *ᵥ s :=
      dotProduct_comm _ _
    have hGs : G *ᵥ (G.covariancePseudoInverse *ᵥ s) = s :=
      kernelMatrix_mulVec_covariancePseudoInverse_crossCorrelationVec a v w
    have hlin : optimalScaling a v w ⬝ᵥ s = (M : ℝ) * (s ⬝ᵥ G.covariancePseudoInverse *ᵥ s) := by
      rw [optimalScaling_def, smul_dotProduct, smul_eq_mul, hpinv_dot]
    have hquad :
        optimalScaling a v w ⬝ᵥ G *ᵥ optimalScaling a v w =
          (M : ℝ) ^ 2 * (s ⬝ᵥ G.covariancePseudoInverse *ᵥ s) := by
      rw [optimalScaling_def, Matrix.mulVec_smul, hGs, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hpinv_dot, sq, mul_assoc]
    rw [populationLoss_eq_quadForm, hlin, hquad]
    field_simp [hM_ne]
    ring

end OptimalScaling

/-! ### Closed Form and Hermite Expansion of the ReLU Gaussian Kernel -/

section KernelExpansion

private lemma inner_mem_Icc_of_norm_eq_one {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ⟪u, v⟫_ℝ ∈ Set.Icc (-1 : ℝ) 1 := by
  have habs : |⟪u, v⟫_ℝ| ≤ 1 := by
    calc |⟪u, v⟫_ℝ| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      _ = 1 := by rw [hu, hv, mul_one]
  exact abs_le.mp habs

/-- Entries of `kernelMatrix` for unit-norm weight vectors equal `Real.reluArcKernel`. -/
theorem kernelMatrix_apply_eq_reluArcKernel {d M N : ℕ}
    {u : Fin M → EuclideanSpace ℝ (Fin d)} {v : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin M} {j : Fin N} (hu : ‖u i‖ = 1) (hv : ‖v j‖ = 1) :
    kernelMatrix u v i j = Real.reluArcKernel ⟪u i, v j⟫_ℝ := by
  rw [kernelMatrix_apply_eq_reluGaussianKernel,
    ProbabilityTheory.reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one hu hv]

/-- Closed-form arc-cosine expression for `ProbabilityTheory.reluGaussianKernel` on unit
vectors. -/
theorem reluGaussianKernel_eq_closed_form {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ProbabilityTheory.reluGaussianKernel u v =
      (Real.sqrt (1 - ⟪u, v⟫_ℝ ^ 2) + ⟪u, v⟫_ℝ * (Real.pi - Real.arccos ⟪u, v⟫_ℝ)) /
        (2 * Real.pi) := by
  rw [ProbabilityTheory.reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one hu hv,
    Real.reluArcKernel_def]

/-- Closed-form arc-cosine expression for entries of `kernelMatrix` on unit-norm weights. -/
theorem kernelMatrix_apply_eq_closed_form {d M N : ℕ}
    {u : Fin M → EuclideanSpace ℝ (Fin d)} {v : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin M} {j : Fin N} (hu : ‖u i‖ = 1) (hv : ‖v j‖ = 1) :
    kernelMatrix u v i j =
      (Real.sqrt (1 - ⟪u i, v j⟫_ℝ ^ 2) +
          ⟪u i, v j⟫_ℝ * (Real.pi - Real.arccos ⟪u i, v j⟫_ℝ)) /
        (2 * Real.pi) := by
  rw [kernelMatrix_apply_eq_reluGaussianKernel, reluGaussianKernel_eq_closed_form hu hv]

/-- `HasSum` form of the Hermite/Taylor expansion of `ProbabilityTheory.reluGaussianKernel` on
unit vectors. -/
theorem hasSum_reluGaussianKernel {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    HasSum (fun k : ℕ ↦ Real.reluKernelCoeff (k + 1) * ⟪u, v⟫_ℝ ^ (2 * (k + 1)))
      (ProbabilityTheory.reluGaussianKernel u v -
        (1 / (2 * Real.pi) + 1 / 4 * ⟪u, v⟫_ℝ)) := by
  rw [ProbabilityTheory.reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one hu hv]
  exact Real.hasSum_reluArcKernel_Icc (inner_mem_Icc_of_norm_eq_one hu hv)

/-- `HasSum` form of the Hermite/Taylor expansion for entries of `kernelMatrix` on unit-norm
weights. -/
theorem hasSum_kernelMatrix_apply {d M N : ℕ}
    {u : Fin M → EuclideanSpace ℝ (Fin d)} {v : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin M} {j : Fin N} (hu : ‖u i‖ = 1) (hv : ‖v j‖ = 1) :
    HasSum (fun k : ℕ ↦ Real.reluKernelCoeff (k + 1) * ⟪u i, v j⟫_ℝ ^ (2 * (k + 1)))
      (kernelMatrix u v i j - (1 / (2 * Real.pi) + 1 / 4 * ⟪u i, v j⟫_ℝ)) := by
  rw [kernelMatrix_apply_eq_reluGaussianKernel]
  exact hasSum_reluGaussianKernel hu hv

/-- Summability of the even-order Taylor series terms for unit vectors. -/
theorem summable_reluKernelCoeff_mul_inner_pow {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Summable (fun k : ℕ ↦ Real.reluKernelCoeff (k + 1) * ⟪u, v⟫_ℝ ^ (2 * (k + 1))) :=
  (hasSum_reluGaussianKernel hu hv).summable

/-- Hermite/Taylor series expansion of `ProbabilityTheory.reluGaussianKernel` on unit vectors. -/
theorem reluGaussianKernel_eq_tsum {d : ℕ} {u v : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ProbabilityTheory.reluGaussianKernel u v =
      1 / (2 * Real.pi) + 1 / 4 * ⟪u, v⟫_ℝ +
        ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪u, v⟫_ℝ ^ (2 * (k + 1)) := by
  rw [ProbabilityTheory.reluGaussianKernel_eq_reluArcKernel_of_norm_eq_one hu hv]
  exact Real.reluArcKernel_eq_tsum_of_mem_Icc (inner_mem_Icc_of_norm_eq_one hu hv)

/-- Hermite/Taylor series expansion for entries of `kernelMatrix` on unit-norm weights. -/
theorem kernelMatrix_apply_eq_tsum {d M N : ℕ}
    {u : Fin M → EuclideanSpace ℝ (Fin d)} {v : Fin N → EuclideanSpace ℝ (Fin d)}
    {i : Fin M} {j : Fin N} (hu : ‖u i‖ = 1) (hv : ‖v j‖ = 1) :
    kernelMatrix u v i j =
      1 / (2 * Real.pi) + 1 / 4 * ⟪u i, v j⟫_ℝ +
        ∑' k : ℕ, Real.reluKernelCoeff (k + 1) * ⟪u i, v j⟫_ℝ ^ (2 * (k + 1)) := by
  rw [kernelMatrix_apply_eq_reluGaussianKernel]
  exact reluGaussianKernel_eq_tsum hu hv

end KernelExpansion

end Papers.arxiv_2205_08199

end
