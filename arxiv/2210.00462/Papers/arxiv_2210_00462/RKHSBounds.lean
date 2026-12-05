module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukang Sun, Peter Richtárik, "Improved
   Stein Variational Gradient Descent with Importance Weights", arXiv:2210.00462 (v1),
   https://arxiv.org/abs/2210.00462. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00462.Defs
public import Papers.arxiv_2210_00462.MatrixLogDet

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# RKHS Bounds, Stein Fisher Representation, and Lipschitz Vector Fields

Pointwise, Fréchet-derivative, Jacobian Frobenius, and global Lipschitz bounds for the kernelized
Wasserstein gradient $s$ and the truncated population-limit $\beta$-SVGD vector field $g_n$ in
*Improved Stein Variational Gradient Descent with Importance Weights* (`arXiv:2210.00462v1`,
Lukang Sun and Peter Richtárik), proved under standard Lean axioms.

## Main declarations

* `norm_fderiv_le_frobeniusNorm_jacobianMatrix`: operator-norm bound via the Jacobian Frobenius
  norm.
* `norm_rkhsKernel_le`, `rkhsKernel_diag_le_sq`: pointwise and diagonal kernel bounds
  $|k(x, y)| \le B^2$ and $k(x, x) \le B^2$ under Assumption 2.
* `rkhsComponent`, `rkhsComponent_def`, `rkhsComponent_apply`: RKHS component representation
  $s_i = \int \partial_{y_i}\log(\rho/\pi)(y)\, k(y, \cdot)\, d\rho(y) \in \mathcal{H}_0$.
* `integrable_steinIntegrand_of_integrable_logRatioGrad`,
  `norm_sq_bochner_sum_eq_steinFisherInfo`, `steinFisherInfo_nonneg`: Hilbert-norm identity
  $\sum_i \|s_i\|_{\mathcal{H}_0}^2 = I_{\mathrm{Stein}}(\rho \mid \pi) \ge 0$.
* `norm_kernelizedWassersteinGrad_le`, `hasFDerivAt_kernelizedWassersteinGrad`,
  `differentiable_kernelizedWassersteinGrad`,
  `frobeniusNorm_jacobian_kernelizedWassersteinGrad_le`,
  `lipschitzWith_kernelizedWassersteinGrad`: pointwise, Jacobian Frobenius, and global Lipschitz
  bounds $B\sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)}$ for $s$.
* `lipschitzWith_min_of_grad_bound`, `contDiff_importanceWeight`, `norm_popLimitVecField_le`,
  `lipschitzWith_popLimitVecField`: $C^1$ regularity of importance weights, global Lipschitz
  continuity of truncated weights, and pointwise / global Lipschitz bounds on $g_n$.

## Source correspondence

* `iclr2023_conference.tex:143`: spectral operator norm bound $\|B\|_{op} \le \|B\|_F$.
* `iclr2023_conference.tex:769-793` (`\label{eq:uiui}`): RKHS pointwise bound
  $\|s(x)\| \le B \sqrt{I_{\mathrm{Stein}}}$, Jacobian Frobenius bound
  $\|\nabla s(x)\|_F \le B \sqrt{I_{\mathrm{Stein}}}$, and global Lipschitz bound
  $(C + M) B \sqrt{I_{\mathrm{Stein}}}$ on $g_n$.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2210_00462

/-! ### Matrix Norms and RKHS Pointwise / Jacobian Frobenius Bounds -/

section MatrixAndRKHS

/-- The operator norm of the Fréchet derivative `fderiv ℝ v x` is bounded above by the Frobenius
norm of `jacobianMatrix v x`. -/
theorem norm_fderiv_le_frobeniusNorm_jacobianMatrix {d : ℕ}
    (v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ v x‖ ≤ frobeniusNorm (jacobianMatrix v x) := by
  refine (le_of_eq ?_).trans (l2OpNorm_le_frobeniusNorm (jacobianMatrix v x))
  rw [l2OpNorm_eq_norm_toEuclideanLin]
  congr 1
  apply ContinuousLinearMap.ext
  intro u
  apply PiLp.ext
  intro i
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toEuclideanLin_eq_toLin_orthonormal]
  have hmat :
      Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (jacobianMatrix v x) =
        (fderiv ℝ v x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
    rw [jacobianMatrix_def, Matrix.toLin_toMatrix]
  rw [hmat]
  rfl

/-- Pointwise bound `|rkhsKernel H₀ x y| ≤ B ^ 2` under Assumption 2. -/
theorem norm_rkhsKernel_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B) (x y : EuclideanSpace ℝ (Fin d)) :
    |rkhsKernel H₀ x y| ≤ B ^ 2 := by
  obtain ⟨hB0, _, hker_bd, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  rw [rkhsKernel_eq_inner]
  calc |⟪RKHS.kerFun H₀ y 1, RKHS.kerFun H₀ x 1⟫_ℝ|
      ≤ ‖RKHS.kerFun H₀ y 1‖ * ‖RKHS.kerFun H₀ x 1‖ := abs_real_inner_le_norm _ _
    _ ≤ B * B := mul_le_mul (hker_bd y) (hker_bd x) (norm_nonneg _) hB0.le
    _ = B ^ 2 := (sq B).symm

/-- Diagonal kernel bound `rkhsKernel H₀ x x ≤ B ^ 2` under Assumption 2. -/
theorem rkhsKernel_diag_le_sq {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B) (x : EuclideanSpace ℝ (Fin d)) :
    rkhsKernel H₀ x x ≤ B ^ 2 :=
  (le_abs_self _).trans (norm_rkhsKernel_le hH x x)

/-- The $i$-th component of `kernelizedWassersteinGrad (rkhsKernel H₀) ρ π` in the scalar RKHS
`H₀`: $s_i = \int \partial_{y_i}\log(\rho/\pi)(y)\, k(y, \cdot)\, d\rho(y) \in \mathcal{H}_0$. -/
noncomputable def rkhsComponent {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) : H₀ :=
  ∫ y, logRatioGrad ρ π y i • RKHS.kerFun H₀ y 1 ∂(densityMeasure ρ)

/-- Definitional unfolding of `rkhsComponent`. -/
theorem rkhsComponent_def {d : ℕ} (H₀ : Type*)
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    (ρ π : EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin d) :
    rkhsComponent H₀ ρ π i =
      ∫ y, logRatioGrad ρ π y i • RKHS.kerFun H₀ y 1 ∂(densityMeasure ρ) := (rfl)

private lemma integrable_rkhsComponent_integrand {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ)) (i : Fin d) :
    Integrable (fun y ↦ logRatioGrad ρ π y i • RKHS.kerFun H₀ y 1) (densityMeasure ρ) := by
  obtain ⟨_, hker_c1, hker_bd, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  have hmeas_coord :
      AEStronglyMeasurable (fun y ↦ logRatioGrad ρ π y i) (densityMeasure ρ) :=
    (EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable hlog.aestronglyMeasurable
  refine (hlog.norm.mul_const B).mono'
    (hmeas_coord.smul hker_c1.continuous.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (logRatioGrad ρ π y) i)
    (hker_bd y) (norm_nonneg _) (norm_nonneg _)

private lemma integrable_kernelizedGrad_integrand {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ rkhsKernel H₀ x y • logRatioGrad ρ π y) (densityMeasure ρ) := by
  obtain ⟨_, hker_c1, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  have hker_cont : Continuous (fun y ↦ rkhsKernel H₀ x y) := by
    simp_rw [rkhsKernel_eq_inner]
    exact hker_c1.continuous.inner continuous_const
  refine (hlog.norm.const_mul (B ^ 2)).mono'
    (hker_cont.aestronglyMeasurable.smul hlog.aestronglyMeasurable) ?_
  filter_upwards with y
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_rkhsKernel_le hH x y) (norm_nonneg _)

private lemma norm_fderiv_kerFun_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ] {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun H₀ z 1) x‖ ≤ B := by
  obtain ⟨hB0, _, _, hker_deriv⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  let φ : EuclideanSpace ℝ (Fin d) → H₀ := fun z ↦ RKHS.kerFun H₀ z 1
  refine ContinuousLinearMap.opNorm_le_bound _ hB0.le fun v ↦ ?_
  have hv : v = ∑ j : Fin d, v j • EuclideanSpace.basisFun (Fin d) ℝ j := by
    simpa [EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr v).symm
  have happly : fderiv ℝ φ x v =
      ∑ j : Fin d, v j • fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j) := by
    conv_lhs => rw [hv]
    simp [map_sum, map_smul]
  rw [happly]
  have hle : ‖∑ j : Fin d, v j • fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ≤
      ∑ j : Fin d, |v j| * ‖fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by rw [norm_smul, Real.norm_eq_abs])
  refine hle.trans ?_
  rw [← Real.sqrt_sq (mul_nonneg hB0.le (norm_nonneg v))]
  refine Real.le_sqrt_of_sq_le ?_
  calc (∑ j : Fin d, |v j| * ‖fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)‖) ^ 2
      ≤ (∑ j : Fin d, |v j| ^ 2) *
          (∑ j : Fin d, ‖fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ ‖v‖ ^ 2 * B ^ 2 := by
        have hvn : ∑ j : Fin d, |v j| ^ 2 = ‖v‖ ^ 2 := by
          simp [EuclideanSpace.real_norm_sq_eq, sq_abs]
        rw [hvn]
        exact mul_le_mul_of_nonneg_left (hker_deriv x) (sq_nonneg _)
    _ = (B * ‖v‖) ^ 2 := by ring

/-- Point evaluation of `rkhsComponent H₀ ρ π i` at `x` equals the `i`-th coordinate of
`kernelizedWassersteinGrad (rkhsKernel H₀) ρ π x`. -/
theorem rkhsComponent_apply {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (i : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    rkhsComponent H₀ ρ π i x =
      kernelizedWassersteinGrad (rkhsKernel H₀) ρ π x i := by
  have hcomp := integrable_rkhsComponent_integrand hH hlog i
  have hgrad := integrable_kernelizedGrad_integrand hH hlog x
  rw [rkhsComponent_def, ← RKHS.eval_apply (H := H₀) (x := x),
    ← ContinuousLinearMap.integral_comp_comm (RKHS.eval H₀ x) hcomp,
    kernelizedWassersteinGrad_def]
  change ∫ y, (RKHS.eval H₀ x) (logRatioGrad ρ π y i • RKHS.kerFun H₀ y 1)
      ∂(densityMeasure ρ) =
    (EuclideanSpace.proj i)
      (∫ y, rkhsKernel H₀ x y • logRatioGrad ρ π y ∂(densityMeasure ρ))
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i) hgrad]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  simp [rkhsKernel_eq_kerFun, mul_comm]

/-- Product-space integrability of `steinIntegrand (rkhsKernel H₀) ρ π` against
`(densityMeasure ρ).prod (densityMeasure ρ)` from `L¹(densityMeasure ρ)` integrability of
`logRatioGrad ρ π`. -/
theorem integrable_steinIntegrand_of_integrable_logRatioGrad {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ)) :
    Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        steinIntegrand (rkhsKernel H₀) ρ π p.1 p.2)
      ((densityMeasure ρ).prod (densityMeasure ρ)) := by
  have := hρ.isProbabilityMeasure
  obtain ⟨_, hker_c1, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  have hker_cont : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      rkhsKernel H₀ p.1 p.2) := by
    simp_rw [rkhsKernel_eq_inner]
    exact (hker_c1.continuous.comp continuous_snd).inner (hker_c1.continuous.comp continuous_fst)
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        steinIntegrand (rkhsKernel H₀) ρ π p.1 p.2)
      ((densityMeasure ρ).prod (densityMeasure ρ)) := by
    simp_rw [steinIntegrand_def]
    exact hker_cont.aestronglyMeasurable.mul
      ((hlog.aestronglyMeasurable.comp_fst).inner (hlog.aestronglyMeasurable.comp_snd))
  refine ((hlog.norm.mul_prod hlog.norm).const_mul (B ^ 2)).mono' hmeas
    (ae_of_all _ fun p ↦ ?_)
  rw [steinIntegrand_def, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (norm_rkhsKernel_le hH p.1 p.2) (abs_real_inner_le_norm _ _)
    (abs_nonneg _) (sq_nonneg _)

/-- The squared Hilbert norm of the RKHS representation `(rkhsComponent H₀ ρ π i)_{i}` equals the
Stein Fisher information `steinFisherInfo (rkhsKernel H₀) ρ π`. -/
theorem norm_sq_bochner_sum_eq_steinFisherInfo {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ)) :
    ∑ i : Fin d, ‖rkhsComponent H₀ ρ π i‖ ^ 2 =
      steinFisherInfo (rkhsKernel H₀) ρ π := by
  have := hρ.isProbabilityMeasure
  obtain ⟨_, hker_c1, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  let μ := densityMeasure ρ
  have hcomp_eq : ∀ i : Fin d, ‖rkhsComponent H₀ ρ π i‖ ^ 2 =
      ∫ x, ∫ y,
        rkhsKernel H₀ x y * (logRatioGrad ρ π x i * logRatioGrad ρ π y i) ∂μ ∂μ := by
    intro i
    rw [← real_inner_self_eq_norm_sq]
    have hsi := integrable_rkhsComponent_integrand hH hlog i
    have hcomm : ⟪∫ x, logRatioGrad ρ π x i • RKHS.kerFun H₀ x 1 ∂μ,
        rkhsComponent H₀ ρ π i⟫_ℝ =
        ∫ x, ⟪logRatioGrad ρ π x i • RKHS.kerFun H₀ x 1,
          rkhsComponent H₀ ρ π i⟫_ℝ ∂μ := by
      rw [real_inner_comm]
      change (innerSL ℝ (rkhsComponent H₀ ρ π i))
        (∫ x, logRatioGrad ρ π x i • RKHS.kerFun H₀ x 1 ∂μ) = _
      rw [← ContinuousLinearMap.integral_comp_comm
        (innerSL ℝ (rkhsComponent H₀ ρ π i)) hsi]
      exact integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _)
    have hrhs : rkhsComponent H₀ ρ π i =
        ∫ x, logRatioGrad ρ π x i • RKHS.kerFun H₀ x 1 ∂μ := rkhsComponent_def _ _ _ _
    rw [show ⟪rkhsComponent H₀ ρ π i, rkhsComponent H₀ ρ π i⟫_ℝ =
      ⟪∫ x, logRatioGrad ρ π x i • RKHS.kerFun H₀ x 1 ∂μ, rkhsComponent H₀ ρ π i⟫_ℝ from by
      rw [← hrhs], hcomm]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [inner_smul_left, RCLike.conj_to_real, RKHS.kerFun_inner,
      rkhsComponent_apply hH hlog i x, kernelizedWassersteinGrad_def,
      RCLike.inner_apply, conj_trivial, mul_one]
    have hcoord : (∫ y, rkhsKernel H₀ x y • logRatioGrad ρ π y ∂μ) i =
        (EuclideanSpace.proj i) (∫ y, rkhsKernel H₀ x y • logRatioGrad ρ π y ∂μ) := rfl
    rw [hcoord, ← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i)
      (integrable_kernelizedGrad_integrand hH hlog x), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]
    ring
  simp_rw [hcomp_eq]
  have hint_comp : ∀ i : Fin d, Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        rkhsKernel H₀ p.1 p.2 * (logRatioGrad ρ π p.1 i * logRatioGrad ρ π p.2 i))
      (μ.prod μ) := by
    intro i
    have hker_cont : Continuous
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          rkhsKernel H₀ p.1 p.2) := by
      simp_rw [rkhsKernel_eq_inner]
      exact (hker_c1.continuous.comp continuous_snd).inner
        (hker_c1.continuous.comp continuous_fst)
    have hmeas : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          rkhsKernel H₀ p.1 p.2 * (logRatioGrad ρ π p.1 i * logRatioGrad ρ π p.2 i))
        (μ.prod μ) :=
      hker_cont.aestronglyMeasurable.mul
        (((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
          hlog.aestronglyMeasurable.comp_fst).mul
          ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
            hlog.aestronglyMeasurable.comp_snd))
    refine ((hlog.norm.mul_prod hlog.norm).const_mul (B ^ 2)).mono' hmeas
      (ae_of_all _ fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (norm_rkhsKernel_le hH p.1 p.2)
      (mul_le_mul
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (logRatioGrad ρ π p.1) i)
        (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (logRatioGrad ρ π p.2) i)
        (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
  have hint_outer : ∀ i : Fin d, Integrable
      (fun x ↦ ∫ y,
        rkhsKernel H₀ x y * (logRatioGrad ρ π x i * logRatioGrad ρ π y i) ∂μ) μ :=
    fun i ↦ (hint_comp i).integral_prod_left
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_outer i, steinFisherInfo_def]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hint_inner : ∀ i : Fin d, Integrable
      (fun y ↦ rkhsKernel H₀ x y * (logRatioGrad ρ π x i * logRatioGrad ρ π y i)) μ := by
    intro i
    refine ((hlog.norm.const_mul (B ^ 2 * |logRatioGrad ρ π x i|)).mono' ?_
      (ae_of_all _ fun y ↦ ?_))
    · have hker : Continuous (fun y ↦ rkhsKernel H₀ x y) := by
        simp_rw [rkhsKernel_eq_inner]
        exact hker_c1.continuous.inner continuous_const
      exact hker.aestronglyMeasurable.mul (aestronglyMeasurable_const.mul
        ((EuclideanSpace.proj i).continuous.comp_aestronglyMeasurable
          hlog.aestronglyMeasurable))
    · rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |rkhsKernel H₀ x y| * (|logRatioGrad ρ π x i| * |logRatioGrad ρ π y i|)
          ≤ B ^ 2 * (|logRatioGrad ρ π x i| * ‖logRatioGrad ρ π y‖) :=
            mul_le_mul (norm_rkhsKernel_le hH x y)
              (mul_le_mul_of_nonneg_left
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (logRatioGrad ρ π y) i)
                (abs_nonneg _))
              (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)
        _ = B ^ 2 * |logRatioGrad ρ π x i| * ‖logRatioGrad ρ π y‖ := by ring
  rw [← MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_inner i]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  simp_rw [← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Nonnegativity of `steinFisherInfo (rkhsKernel H₀) ρ π` under Assumption 2 and
`L¹(densityMeasure ρ)` integrability of `logRatioGrad ρ π`. -/
theorem steinFisherInfo_nonneg {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ)) :
    0 ≤ steinFisherInfo (rkhsKernel H₀) ρ π := by
  rw [← norm_sq_bochner_sum_eq_steinFisherInfo hρ hH hlog]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Pointwise norm bound on the kernelized Wasserstein gradient (`iclr2023_conference.tex:770`):
$\|s(x)\| \le B \sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)}$. -/
theorem norm_kernelizedWassersteinGrad_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖kernelizedWassersteinGrad (rkhsKernel H₀) ρ π x‖ ≤
      B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by
  obtain ⟨hB0, _, hker_bd, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hB0.le (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin d, (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π x i) ^ 2
      = ∑ i : Fin d, (rkhsComponent H₀ ρ π i x) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [rkhsComponent_apply hH hlog i x]
    _ = ∑ i : Fin d, ⟪rkhsComponent H₀ ρ π i, RKHS.kerFun H₀ x 1⟫_ℝ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RKHS.inner_kerFun, RCLike.inner_apply, conj_trivial, one_mul]
    _ ≤ ∑ i : Fin d, ‖rkhsComponent H₀ ρ π i‖ ^ 2 * ‖RKHS.kerFun H₀ x 1‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← mul_pow]
        exact sq_le_sq.2 (by
          simpa [abs_mul] using abs_real_inner_le_norm
            (rkhsComponent H₀ ρ π i) (RKHS.kerFun H₀ x 1))
    _ ≤ ∑ i : Fin d, ‖rkhsComponent H₀ ρ π i‖ ^ 2 * B ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hker_bd x) 2) (sq_nonneg _)
    _ = B ^ 2 * steinFisherInfo (rkhsKernel H₀) ρ π := by
        rw [← Finset.sum_mul, mul_comm, norm_sq_bochner_sum_eq_steinFisherInfo hρ hH hlog]
    _ = (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (steinFisherInfo_nonneg hρ hH hlog)]

/-- Integral representation and Fréchet differentiability of `kernelizedWassersteinGrad`
under Assumption 2 and `L¹(densityMeasure ρ)` integrability of `logRatioGrad ρ π`. -/
theorem hasFDerivAt_kernelizedWassersteinGrad {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (x : EuclideanSpace ℝ (Fin d)) :
    let F' : EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      fun y ↦ ((innerSL ℝ (RKHS.kerFun H₀ y 1)).comp
        (fderiv ℝ (fun z ↦ RKHS.kerFun H₀ z 1) x)).smulRight (logRatioGrad ρ π y)
    Integrable F' (densityMeasure ρ) ∧
      HasFDerivAt (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π)
        (∫ y, F' y ∂(densityMeasure ρ)) x := by
  obtain ⟨hB0, hker_c1, hker_bd, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  let φ : EuclideanSpace ℝ (Fin d) → H₀ := fun z ↦ RKHS.kerFun H₀ z 1
  have hφ_diff : Differentiable ℝ φ := hker_c1.differentiable one_ne_zero
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z y ↦ rkhsKernel H₀ z y • logRatioGrad ρ π y
  let F' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    fun z y ↦ ((innerSL ℝ (φ y)).comp (fderiv ℝ φ z)).smulRight (logRatioGrad ρ π y)
  have hF_meas : ∀ z, AEStronglyMeasurable (F z) (densityMeasure ρ) := fun z ↦
    (integrable_kernelizedGrad_integrand hH hlog z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' x) (densityMeasure ρ) := by
    have h1 : Continuous (fun y ↦ (innerSL ℝ (φ y)).comp (fderiv ℝ φ x)) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d)) H₀ ℝ).flip
        (fderiv ℝ φ x)).continuous.comp
        ((innerSL ℝ : H₀ →L[ℝ] StrongDual ℝ H₀).continuous.comp hker_c1.continuous)
    have hsmul : Continuous
        (fun p : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
          p.1.smulRight p.2) :=
      ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
        (EuclideanSpace ℝ (Fin d)) |>.continuous₂
    exact hsmul.comp_aestronglyMeasurable
      (h1.aestronglyMeasurable.prodMk hlog.aestronglyMeasurable)
  have h_bound : ∀ y z, ‖F' z y‖ ≤ B ^ 2 * ‖logRatioGrad ρ π y‖ := fun y z ↦ by
    refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc ‖(innerSL ℝ (φ y)).comp (fderiv ℝ φ z)‖
        ≤ ‖innerSL ℝ (φ y)‖ * ‖fderiv ℝ φ z‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖φ y‖ * B := mul_le_mul (by rw [innerSL_apply_norm])
          (norm_fderiv_kerFun_le hH z) (norm_nonneg _) (norm_nonneg _)
      _ ≤ B * B := mul_le_mul_of_nonneg_right (hker_bd y) hB0.le
      _ = B ^ 2 := (sq B).symm
  have h_diff : ∀ y z, HasFDerivAt (F · y) (F' z y) z := fun y z ↦ by
    have hk : HasFDerivAt (fun w ↦ rkhsKernel H₀ w y)
        ((innerSL ℝ (φ y)).comp (fderiv ℝ φ z)) z := by
      simp_rw [rkhsKernel_eq_inner]
      exact (innerSL ℝ (φ y)).hasFDerivAt.comp z (hφ_diff z).hasFDerivAt
    exact hk.smul_const (logRatioGrad ρ π y)
  have hres := hasFDerivAt_integral_of_dominated_loc_of_lip (Metric.ball_mem_nhds x zero_lt_one)
    (Filter.Eventually.of_forall hF_meas) (integrable_kernelizedGrad_integrand hH hlog x) hF'_meas
    (ae_of_all _ fun y ↦
      (convex_ball x 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
        (fun z _ ↦ (h_diff y z).hasFDerivWithinAt) fun z _ ↦ by
          rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs]
          exact (h_bound y z).trans (le_abs_self _))
    (hlog.norm.const_mul (B ^ 2)) (ae_of_all _ fun y ↦ h_diff y x)
  have heq : (fun z ↦ ∫ y, F z y ∂(densityMeasure ρ)) =
      kernelizedWassersteinGrad (rkhsKernel H₀) ρ π := by
    ext z i
    rw [kernelizedWassersteinGrad_def]
  rw [heq] at hres
  exact hres

/-- Global Fréchet differentiability of `kernelizedWassersteinGrad (rkhsKernel H₀) ρ π` under
Assumption 2 and `L¹(densityMeasure ρ)` integrability of `logRatioGrad ρ π`. -/
theorem differentiable_kernelizedWassersteinGrad {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ)) :
    Differentiable ℝ (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π) := fun x ↦
  (hasFDerivAt_kernelizedWassersteinGrad hH hlog x).2.differentiableAt

private lemma jacobianMatrix_kernelizedWassersteinGrad_apply {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    jacobianMatrix (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π) x i j =
      ⟪rkhsComponent H₀ ρ π i,
        fderiv ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ RKHS.kerFun H₀ z 1) x
          (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ := by
  let φ : EuclideanSpace ℝ (Fin d) → H₀ := fun z ↦ RKHS.kerFun H₀ z 1
  obtain ⟨hint, hfd⟩ := hasFDerivAt_kernelizedWassersteinGrad hH hlog x
  rw [jacobianMatrix_apply, hfd.fderiv,
    ContinuousLinearMap.integral_apply hint (EuclideanSpace.basisFun (Fin d) ℝ j)]
  change (EuclideanSpace.proj i)
      (∫ y, (((innerSL ℝ (φ y)).comp (fderiv ℝ φ x)).smulRight
        (logRatioGrad ρ π y)) (EuclideanSpace.basisFun (Fin d) ℝ j) ∂(densityMeasure ρ)) = _
  rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i)
    (hint.apply_continuousLinearMap _)]
  have hinner_eq :
      ⟪rkhsComponent H₀ ρ π i,
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ =
      ∫ y, ⟪logRatioGrad ρ π y i • φ y,
        fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ ∂(densityMeasure ρ) := by
    rw [rkhsComponent_def, real_inner_comm]
    change (innerSL ℝ (fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)))
      (∫ y, logRatioGrad ρ π y i • φ y ∂(densityMeasure ρ)) = _
    rw [← ContinuousLinearMap.integral_comp_comm _
      (integrable_rkhsComponent_integrand hH hlog i)]
    exact integral_congr_ae (ae_of_all _ fun y ↦ real_inner_comm _ _)
  rw [hinner_eq]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [φ]
  rw [inner_smul_left, RCLike.conj_to_real, RKHS.kerFun_inner, RCLike.inner_apply,
    conj_trivial, mul_one]
  simp only [EuclideanSpace.coe_proj, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, PiLp.smul_apply, smul_eq_mul]
  rw [RKHS.kerFun_inner, RCLike.inner_apply, conj_trivial, mul_one, mul_comm]

/-- Jacobian Frobenius norm bound (`iclr2023_conference.tex:773-780`):
$\|\nabla s(x)\|_F \le B \sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)}$. -/
theorem frobeniusNorm_jacobian_kernelizedWassersteinGrad_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (x : EuclideanSpace ℝ (Fin d)) :
    frobeniusNorm (jacobianMatrix (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π) x) ≤
      B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by
  obtain ⟨hB0, _, _, hker_deriv⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  rw [frobeniusNorm_eq_sqrt_sum_sq]
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg hB0.le (Real.sqrt_nonneg _), ?_⟩
  let φ : EuclideanSpace ℝ (Fin d) → H₀ := fun z ↦ RKHS.kerFun H₀ z 1
  calc ∑ i : Fin d, ∑ j : Fin d,
        jacobianMatrix (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π) x i j ^ 2
      = ∑ i : Fin d, ∑ j : Fin d,
          ⟪rkhsComponent H₀ ρ π i,
            fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)⟫_ℝ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [jacobianMatrix_kernelizedWassersteinGrad_apply hH hlog x i j]
    _ ≤ ∑ i : Fin d, ∑ j : Fin d,
          ‖rkhsComponent H₀ ρ π i‖ ^ 2 *
            ‖fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← mul_pow]
          exact sq_le_sq.2 (by simpa [abs_mul] using abs_real_inner_le_norm _ _)
    _ = (∑ i : Fin d, ‖rkhsComponent H₀ ρ π i‖ ^ 2) *
          (∑ j : Fin d, ‖fderiv ℝ φ x (EuclideanSpace.basisFun (Fin d) ℝ j)‖ ^ 2) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ steinFisherInfo (rkhsKernel H₀) ρ π * B ^ 2 := by
        rw [norm_sq_bochner_sum_eq_steinFisherInfo hρ hH hlog]
        exact mul_le_mul_of_nonneg_left (hker_deriv x) (steinFisherInfo_nonneg hρ hH hlog)
    _ = (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (steinFisherInfo_nonneg hρ hH hlog), mul_comm]

/-- Global Lipschitz bound on `kernelizedWassersteinGrad (rkhsKernel H₀) ρ π` with constant
`B * √(steinFisherInfo (rkhsKernel H₀) ρ π)`. -/
theorem lipschitzWith_kernelizedWassersteinGrad {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ)) :
    LipschitzWith
      (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)).toNNReal
      (kernelizedWassersteinGrad (rkhsKernel H₀) ρ π) := by
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  have hdiff := differentiable_kernelizedWassersteinGrad hH hlog
  rw [← lipschitzOnWith_univ]
  refine convex_univ.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ ↦ (hdiff x).hasFDerivAt.hasFDerivWithinAt) fun x _ ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _
    (mul_nonneg hB0.le (Real.sqrt_nonneg _))]
  exact (norm_fderiv_le_frobeniusNorm_jacobianMatrix _ x).trans
    (frobeniusNorm_jacobian_kernelizedWassersteinGrad_le hρ hH hlog x)

end MatrixAndRKHS

/-! ### Global Lipschitz Bound on Truncated Weights and Population-Limit Vector Field -/

section TruncatedWeightAndVecField

/-- Any $C^1$ scalar function `w` whose gradient has norm at most `C` on `{x | w x ≤ M}` yields
a globally `C`-Lipschitz truncated function `x ↦ min (w x) M`. -/
theorem lipschitzWith_min_of_grad_bound {d : ℕ}
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ContDiff ℝ 1 w)
    {M C : ℝ} (hC0 : 0 ≤ C) (hgrad : ∀ x, w x ≤ M → ‖gradient w x‖ ≤ C) :
    LipschitzWith C.toNNReal (fun x ↦ min (w x) M) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal C hC0]
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ min (w z) M
  change dist (h x) (h y) ≤ C * dist x y
  wlog hxy : h x ≤ h y generalizing x y
  · rw [dist_comm, dist_comm x y]; exact this y x (not_le.1 hxy).le
  rcases hxy.eq_or_lt with heq | hlt
  · simp [heq, mul_nonneg hC0 dist_nonneg]
  have hx_lt_M : w x < M := by
    have h1 : h x < M := lt_of_lt_of_le hlt (min_le_right _ _)
    by_contra hnot; push Not at hnot; linarith [min_eq_right hnot]
  have hx_eq : h x = w x := min_eq_left hx_lt_M.le
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ x + t • (y - x)
  let u : ℝ → ℝ := w ∘ γ
  have hu_diff : ∀ t : ℝ, HasDerivAt u ⟪gradient w (γ t), y - x⟫_ℝ t := fun t ↦
    ((hw.differentiable one_ne_zero (γ t)).hasGradientAt.hasFDerivAt).comp_hasDerivAt t
      (by simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | M ≤ u t}
  have hb : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hmvt_on : ∀ b ∈ Icc (0 : ℝ) 1, (∀ t ∈ Ico 0 b, t ∉ S) →
      ‖u b - u 0‖ ≤ C * ‖y - x‖ * (b - 0) := fun b hb1 hfree ↦
    norm_image_sub_le_of_norm_deriv_le_segment' (f := u)
      (f' := fun t ↦ ⟪gradient w (γ t), y - x⟫_ℝ) (a := 0) (b := b) (C := C * ‖y - x‖)
      (fun t _ ↦ (hu_diff t).hasDerivWithinAt) (fun t ht ↦ by
        have hw_le : w (γ t) ≤ M := by
          by_contra hnot; push Not at hnot
          exact hfree t ht ⟨⟨ht.1, ht.2.le.trans hb1.2⟩, hnot.le⟩
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hgrad (γ t) hw_le) (norm_nonneg _)))
      b (right_mem_Icc.2 hb1.1)
  rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hxy)]
  by_cases hS : S.Nonempty
  · have hS_closed : IsClosed S :=
      isClosed_Icc.inter (isClosed_Ici.preimage (hw.continuous.comp (by fun_prop)))
    let t₀ := sInf S
    have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS hb
    have hmvt := hmvt_on t₀ ht₀_mem.1 (fun t ht htS ↦ not_lt_of_ge (csInf_le hb htS) ht.2)
    have hu0 : u 0 = h x := by simp [u, γ, hx_eq]
    calc h y - h x ≤ u t₀ - u 0 := by linarith [min_le_right (w y) M, ht₀_mem.2]
      _ ≤ ‖u t₀ - u 0‖ := le_abs_self _
      _ ≤ C * ‖y - x‖ * (t₀ - 0) := hmvt
      _ ≤ C * ‖y - x‖ * 1 :=
          mul_le_mul_of_nonneg_left (by linarith [ht₀_mem.1.2]) (mul_nonneg hC0 (norm_nonneg _))
      _ = C * dist x y := by rw [mul_one, dist_eq_norm, norm_sub_rev]
  · rw [not_nonempty_iff_eq_empty] at hS
    have hmvt := hmvt_on 1 (right_mem_Icc.2 zero_le_one)
      (fun t _ htS ↦ by rw [hS] at htS; exact htS)
    have hu1 : u 1 = w y := by simp [u, γ]
    have hu0 : u 0 = h x := by simp [u, γ, hx_eq]
    have hy_eq : h y = w y := min_eq_left (by
      by_contra hnot; push Not at hnot
      have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.2 zero_le_one, by simpa [hu1] using hnot.le⟩
      rw [hS] at h1S; exact h1S)
    calc h y - h x = u 1 - u 0 := by rw [hy_eq, hu1, hu0]
      _ ≤ ‖u 1 - u 0‖ := le_abs_self _
      _ ≤ C * ‖y - x‖ * (1 - 0) := hmvt
      _ = C * dist x y := by rw [sub_zero, mul_one, dist_eq_norm, norm_sub_rev]

/-- Smoothness (`C^1`) of the importance weight `x ↦ (π x / ρ x) ^ β` for strictly positive
$C^1$ densities `ρ` and `π`. -/
theorem contDiff_importanceWeight {d : ℕ} {ρ π : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π) (β : ℝ) :
    ContDiff ℝ 1 (fun x ↦ (π x / ρ x) ^ β) := by
  obtain ⟨hρ_c1, hρ_pos, _⟩ := (isSmoothProbDensity_def ρ).mp hρ
  obtain ⟨hπ_c1, hπ_pos, _⟩ := (isSmoothProbDensity_def π).mp hπ
  exact (hπ_c1.div hρ_c1 fun x ↦ (hρ_pos x).ne').rpow_const_of_ne
    fun x ↦ (div_pos (hπ_pos x) (hρ_pos x)).ne'

/-- Pointwise norm bound on `popLimitVecField (rkhsKernel H₀) ρ π β M x`
(`iclr2023_conference.tex:782`):
$\|g_n(x)\| \le M B \sqrt{I_{\mathrm{Stein}}(\rho \mid \pi)}$. -/
theorem norm_popLimitVecField_le {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hM : 0 < M) (x : EuclideanSpace ℝ (Fin d)) :
    ‖popLimitVecField (rkhsKernel H₀) ρ π β M x‖ ≤
      M * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) := by
  obtain ⟨_, hρ_pos, _⟩ := (isSmoothProbDensity_def ρ).mp hρ
  obtain ⟨_, hπ_pos, _⟩ := (isSmoothProbDensity_def π).mp hπ
  rw [popLimitVecField_def, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (le_min (Real.rpow_nonneg (div_pos (hπ_pos x) (hρ_pos x)).le _) hM.le),
    mul_assoc]
  exact mul_le_mul (min_le_right _ _) (norm_kernelizedWassersteinGrad_le hρ hH hlog x)
    (norm_nonneg _) hM.le

/-- Global Lipschitz bound on `popLimitVecField (rkhsKernel H₀) ρ π β M` with constant
`(C + M) * B * √(steinFisherInfo (rkhsKernel H₀) ρ π)`. -/
theorem lipschitzWith_popLimitVecField {d : ℕ} {H₀ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀] [CompleteSpace H₀]
    [RKHS ℝ H₀ (EuclideanSpace ℝ (Fin d)) ℝ]
    {ρ π : EuclideanSpace ℝ (Fin d) → ℝ} {β M B C : ℝ}
    (hρ : IsSmoothProbDensity ρ) (hπ : IsSmoothProbDensity π)
    (hH : IsKernelBoundedDeriv H₀ B)
    (hlog : Integrable (logRatioGrad ρ π) (densityMeasure ρ))
    (hw : HasTruncatedWeightGradBound ρ π β M C) (hM : 0 < M) :
    LipschitzWith
      ((C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)).toNNReal
      (popLimitVecField (rkhsKernel H₀) ρ π β M) := by
  obtain ⟨_, hρ_pos, _⟩ := (isSmoothProbDensity_def ρ).mp hρ
  obtain ⟨_, hπ_pos, _⟩ := (isSmoothProbDensity_def π).mp hπ
  obtain ⟨hB0, _, _, _⟩ := (isKernelBoundedDeriv_def H₀ B).mp hH
  obtain ⟨hC0, hgrad_bd⟩ := (hasTruncatedWeightGradBound_def ρ π β M C).mp hw
  have hm_lip :=
    lipschitzWith_min_of_grad_bound (contDiff_importanceWeight hρ hπ β) hC0 hgrad_bd
  have hs_lip := lipschitzWith_kernelizedWassersteinGrad hρ hH hlog
  have hK_nonneg : 0 ≤ (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) :=
    mul_nonneg (mul_nonneg (add_nonneg hC0 hM.le) hB0.le) (Real.sqrt_nonneg _)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.coe_toNNReal _ hK_nonneg]
  simp only [dist_eq_norm, popLimitVecField_def]
  let m : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ min ((π z / ρ z) ^ β) M
  let s := kernelizedWassersteinGrad (rkhsKernel H₀) ρ π
  have hsplit : m x • s x - m y • s y = (m x - m y) • s x + m y • (s x - s y) := by
    rw [sub_smul, smul_sub]; abel
  calc ‖m x • s x - m y • s y‖
      = ‖(m x - m y) • s x + m y • (s x - s y)‖ := by rw [hsplit]
    _ ≤ ‖(m x - m y) • s x‖ + ‖m y • (s x - s y)‖ := norm_add_le _ _
    _ = |m x - m y| * ‖s x‖ + |m y| * ‖s x - s y‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ (C * ‖x - y‖) * (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π)) +
          M * (B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) * ‖x - y‖) := by
        refine add_le_add ?_ ?_
        · refine mul_le_mul ?_ (norm_kernelizedWassersteinGrad_le hρ hH hlog x)
            (norm_nonneg _) (mul_nonneg hC0 (norm_nonneg _))
          have h1 := hm_lip.dist_le_mul x y
          rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC0] at h1
        · refine mul_le_mul ?_ ?_ (norm_nonneg _) hM.le
          · rw [abs_of_nonneg
              (le_min (Real.rpow_nonneg (div_pos (hπ_pos y) (hρ_pos y)).le _) hM.le)]
            exact min_le_right _ _
          · have h1 := hs_lip.dist_le_mul x y
            rwa [dist_eq_norm, dist_eq_norm,
              Real.coe_toNNReal _ (mul_nonneg hB0.le (Real.sqrt_nonneg _))] at h1
    _ = (C + M) * B * Real.sqrt (steinFisherInfo (rkhsKernel H₀) ρ π) * ‖x - y‖ := by ring

end TruncatedWeightAndVecField

end Papers.arxiv_2210_00462
