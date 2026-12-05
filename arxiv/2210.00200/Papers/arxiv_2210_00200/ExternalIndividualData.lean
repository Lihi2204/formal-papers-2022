module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenjie Hu, Ruoyu Wang, Wei Li, Wang Miao,
   "Semiparametric Efficient Fusion of Individual Data and Summary Statistics", arXiv:2210.00200
   (v7), https://arxiv.org/abs/2210.00200. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_00200.EfficiencyBound

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Sum

/-!
# Section 3.2: External Individual Data Efficiency Bound (`arXiv:2210.00200v7`)

This module formalizes Theorem 3 (`\label{individual external}`, `EFusion.tex` lines 469–485;
`Supp-EFusion.tex` lines 245–468) of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao,
*"Semiparametric Efficient Fusion of Individual Data and Summary Statistics"*
(`arXiv:2210.00200v7`), using standard Lean axioms:

## Main definitions
- `individualExternalEfficiencyBound`: the semiparametric efficiency bound $B_{\mathrm{ind}}$
  for $\tau$ when individual-level data are available in both internal and external studies.
- `twoSampleBlockFisherInfo`, `twoSampleTargetJacobian`, `twoSampleConstraintJacobian`,
  `twoSampleConstraintProjection`: parametric submodel block Fisher information and constrained
  projection under Assumption 2 ($\beta_0(P_0) = \beta_1(P_1)$).
- `IsTransportabilityConstrainedTangent`, `IsTwoSampleTangentGradient`: the constrained two-sample
  tangent space and tangent-gradient characterization.
- `twoSampleEfficientInternalInfluence`, `twoSampleEfficientExternalInfluence`: the efficient
  two-sample influence pair $(\psi_0^{\mathrm{eff}}, \psi_1^{\mathrm{eff}})$.
- `twoSampleSignalSeq`, `twoSampleResidualSeq`, `IsTwoSampleAsymptoticallyLinear`,
  `IsTwoSampleRAL`: two-sample empirical influence decomposition and RAL estimator classes.

## Main results
- `twoSampleConstrainedFisherVariance_eq`: exact parametric constrained Fisher inverse identity
  (`Supp-EFusion.tex` lines 307–364).
- `twoSampleCov_eq_individualExternalEfficiencyBound_add`,
  `posSemidef_twoSampleCov_sub_individualExternalEfficiencyBound`,
  `twoSampleCov_eq_individualExternalEfficiencyBound_iff`: Hilbert-space Pythagorean decomposition,
  semiparametric efficiency bound, and uniqueness of the efficient two-sample influence pair
  (Theorem 3, `EFusion.tex` lines 471–477).
- `tendstoInDistribution_twoSampleConvolution`, `tendstoInDistribution_twoSampleEfficient`:
  two-sample semiparametric convolution theorem and attainment (`Supp-EFusion.tex` lines 450–464).
- `posSemidef_dataFusedEfficiencyBound_sub_individualExternal`,
  `individualExternalEfficiencyBound_eq_dataFused_of_efficient_external`,
  `tendsto_dataFusedEfficiencyBound_sub_individualExternal_atTop`: benchmark comparison between
  summary-statistics fusion and external individual data (`EFusion.tex` lines 478–485).
- `exists_individualExternal_nonvacuity_witness`: non-vacuity and strict Loewner gap witness on
  symmetric Bernoulli laws.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. External-Individual Efficiency Bound & Parametric Constrained Projection -/

section ParametricConstrainedProjection

variable {𝒵 𝒲 I J K₀ K₁ : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]

/-- Semiparametric efficiency bound for $\tau$ when individual-level data are observed in both
internal and external studies (`\label{individual external}`, `EFusion.tex` eq.
`\eqref{bound ind}`):
$B_{\mathrm{ind}} = E_{P_0}(\phi_{\mathrm{e}}\phi_{\mathrm{e}}^\top) -
E_{P_0}(\phi_{\mathrm{e}}(\eta_{\mathrm{e}}^{\mathrm{I}})^\top)
\{\Sigma_{1,\mathrm{e}}/\rho + E_{P_0}(\eta_{\mathrm{e}}^{\mathrm{I}}
(\eta_{\mathrm{e}}^{\mathrm{I}})^\top)\}^{-1}
E_{P_0}(\phi_{\mathrm{e}}(\eta_{\mathrm{e}}^{\mathrm{I}})^\top)^\top$,
where $\Sigma_{1,\mathrm{e}} = E_{P_1}(\eta_{\mathrm{e}}\eta_{\mathrm{e}}^\top)$ is the external
efficiency bound for $\beta$. -/
noncomputable def individualExternalEfficiencyBound [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (ρ : ℝ) : Matrix I I ℝ :=
  l2CovMatrix P₀ φ_eff -
    l2InnerMatrix P₀ φ_eff η_int_eff *
      (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff)⁻¹ *
      (l2InnerMatrix P₀ φ_eff η_int_eff)ᵀ

/-- `individualExternalEfficiencyBound` equals `dataFusedEfficiencyBound` evaluated at the external
efficiency bound $\Sigma_{1,\mathrm{e}} = E_{P_1}(\eta_{\mathrm{e}}\eta_{\mathrm{e}}^\top)$. -/
theorem individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (ρ : ℝ) :
    individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ =
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_int_eff)
        (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ := by
  rfl

/-- Positive semidefiniteness of `individualExternalEfficiencyBound`. -/
theorem posSemidef_individualExternalEfficiencyBound [Finite I] [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef) :
    (individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ).PosSemidef := by
  rw [individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound]
  exact posSemidef_dataFusedEfficiencyBound P₀ φ_eff η_int_eff
    (posSemidef_l2CovMatrix P₁ η_ext_eff) hρ hD

/-- Two-sample block Fisher information matrix
$\tilde{I}_\theta = \mathrm{diag}(J_{\theta_0}, \rho H_{\theta_1})$
(`Supp-EFusion.tex` lines 272–275). -/
def twoSampleBlockFisherInfo (J_θ₀ : Matrix K₀ K₀ ℝ) (H_θ₁ : Matrix K₁ K₁ ℝ) (ρ : ℝ) :
    Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ :=
  Matrix.fromBlocks J_θ₀ 0 0 (ρ • H_θ₁)

/-- Joint parameter Jacobian $\dot{\tau}(\theta) = (\dot{\tau}(\theta_0), 0)$
(`Supp-EFusion.tex` line 249). -/
def twoSampleTargetJacobian (dτ₀ : Matrix I K₀ ℝ) : Matrix I (K₀ ⊕ K₁) ℝ :=
  Matrix.of fun i ↦ Sum.elim (dτ₀ i) 0

/-- Assumption 2 constraint Jacobian $B = (\dot{\beta}_0(\theta_0), -\dot{\beta}_1(\theta_1))$
(`Supp-EFusion.tex` line 307). -/
def twoSampleConstraintJacobian (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) :
    Matrix J (K₀ ⊕ K₁) ℝ :=
  Matrix.of fun j ↦ Sum.elim (dβ₀ j) (-dβ₁ j)

/-- Constrained projection matrix
$A = B^\top (B \tilde{I}_\theta^{-1} B^\top)^{-1} B \tilde{I}_\theta^{-1}$
(`Supp-EFusion.tex` line 307). -/
noncomputable def twoSampleConstraintProjection [Fintype K₀] [DecidableEq K₀]
    [Fintype K₁] [DecidableEq K₁] [Fintype J] [DecidableEq J]
    (J_θ₀ : Matrix K₀ K₀ ℝ) (H_θ₁ : Matrix K₁ K₁ ℝ) (ρ : ℝ)
    (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) : Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ :=
  let I_tilde := twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ
  let B_con := twoSampleConstraintJacobian dβ₀ dβ₁
  B_conᵀ * (B_con * I_tilde⁻¹ * B_conᵀ)⁻¹ * B_con * I_tilde⁻¹

private lemma inv_eq_of_mul_eq_one_local {α : Type*} [Fintype α] [DecidableEq α]
    {A B : Matrix α α ℝ} (h : A * B = 1) : A⁻¹ = B := by
  have hu : IsUnit A.det := IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h, Matrix.det_one])
  rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

/-- The block Fisher information $\tilde{I}_\theta = \mathrm{diag}(J_{\theta_0}, \rho H_{\theta_1})$
is positive definite whenever $J_{\theta_0} \succ 0$, $H_{\theta_1} \succ 0$, and $\rho > 0$. -/
theorem posDef_twoSampleBlockFisherInfo [Finite K₀] [Finite K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ) :
    (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ).PosDef := by
  have := Fintype.ofFinite K₀
  have := Fintype.ofFinite K₁
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · ext (a | a) (b | b)
    · simpa [twoSampleBlockFisherInfo, Matrix.conjTranspose_apply] using
        congrFun (congrFun hJ.isHermitian a) b
    · simp [twoSampleBlockFisherInfo, Matrix.conjTranspose_apply]
    · simp [twoSampleBlockFisherInfo, Matrix.conjTranspose_apply]
    · have hHab : H_θ₁ b a = H_θ₁ a b := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.isHermitian a) b
      simp [twoSampleBlockFisherInfo, Matrix.conjTranspose_apply, hHab]
  · let x₀ : K₀ → ℝ := x ∘ Sum.inl
    let x₁ : K₁ → ℝ := x ∘ Sum.inr
    have hsplit : star x ⬝ᵥ (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ).mulVec x =
        star x₀ ⬝ᵥ J_θ₀.mulVec x₀ + ρ * (star x₁ ⬝ᵥ H_θ₁.mulVec x₁) := by
      simp only [twoSampleBlockFisherInfo, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        star_trivial, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Matrix.smul_apply, smul_eq_mul, x₀, x₁,
        Function.comp_apply, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
    rw [hsplit]
    have h0_nn : 0 ≤ star x₀ ⬝ᵥ J_θ₀.mulVec x₀ := hJ.posSemidef.dotProduct_mulVec_nonneg x₀
    have h1_nn : 0 ≤ ρ * (star x₁ ⬝ᵥ H_θ₁.mulVec x₁) :=
      mul_nonneg hρ.le (hH.posSemidef.dotProduct_mulVec_nonneg x₁)
    by_cases hx₀ : x₀ = 0
    · have hx₁ : x₁ ≠ 0 := by
        intro h1
        apply hx
        ext (k₀ | k₁)
        · exact congrFun hx₀ k₀
        · exact congrFun h1 k₁
      exact add_pos_of_nonneg_of_pos h0_nn
        (mul_pos hρ ((Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 hx₁))
    · exact add_pos_of_pos_of_nonneg
        ((Matrix.posDef_iff_dotProduct_mulVec.mp hJ).2 hx₀) h1_nn

/-- Block inverse formula
$\tilde{I}_\theta^{-1} = \mathrm{diag}(J_{\theta_0}^{-1}, \rho^{-1} H_{\theta_1}^{-1})$. -/
theorem twoSampleBlockFisherInfo_inv [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ) :
    (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹ =
      Matrix.fromBlocks J_θ₀⁻¹ 0 0 (ρ⁻¹ • H_θ₁⁻¹) := by
  refine inv_eq_of_mul_eq_one_local ?_
  simp only [twoSampleBlockFisherInfo, Matrix.fromBlocks_multiply, Matrix.mul_zero,
    Matrix.zero_mul, add_zero, zero_add,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hJ.det_pos.ne'),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_zero, inv_mul_cancel₀ hρ.ne', one_smul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hH.det_pos.ne'), Matrix.fromBlocks_one]

/-- Parametric constraint variance matrix identity (`Supp-EFusion.tex` line 356):
$B \tilde{I}_\theta^{-1} B^\top =
\dot{\beta}_0 J_{\theta_0}^{-1} \dot{\beta}_0^\top +
\rho^{-1} \dot{\beta}_1 H_{\theta_1}^{-1} \dot{\beta}_1^\top$. -/
theorem twoSampleConstraintJacobian_mul_inv_mul_transpose
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) :
    twoSampleConstraintJacobian dβ₀ dβ₁ * (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹ *
        (twoSampleConstraintJacobian dβ₀ dβ₁)ᵀ =
      dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ + ρ⁻¹ • (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) := by
  rw [twoSampleBlockFisherInfo_inv hJ hH hρ]
  ext j₁ j₂
  simp only [twoSampleConstraintJacobian, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.neg_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  exact Finset.sum_congr rfl fun k₂ _ ↦ by ring

private lemma twoSampleTargetJacobian_mul_inv_inl
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (i : I) (k₀ : K₀) :
    (twoSampleTargetJacobian (K₁ := K₁) dτ₀ * (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹) i
      (Sum.inl k₀) = (dτ₀ * J_θ₀⁻¹) i k₀ := by
  rw [twoSampleBlockFisherInfo_inv hJ hH hρ]
  simp [twoSampleTargetJacobian, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma twoSampleTargetJacobian_mul_inv_inr
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (i : I) (k₁ : K₁) :
    (twoSampleTargetJacobian (K₁ := K₁) dτ₀ * (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹) i
      (Sum.inr k₁) = 0 := by
  rw [twoSampleBlockFisherInfo_inv hJ hH hρ]
  simp [twoSampleTargetJacobian, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma twoSampleTargetJacobian_mul_inv_mul_constraint_transpose
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) :
    twoSampleTargetJacobian dτ₀ * (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹ *
        (twoSampleConstraintJacobian dβ₀ dβ₁)ᵀ =
      dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp_rw [twoSampleTargetJacobian_mul_inv_inl hJ hH hρ,
    twoSampleTargetJacobian_mul_inv_inr hJ hH hρ]
  simp [twoSampleConstraintJacobian, Matrix.mul_apply]

private lemma twoSampleConstraintJacobian_mul_inv_inl
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) (j : J) (k₀ : K₀) :
    (twoSampleConstraintJacobian dβ₀ dβ₁ * (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹) j
      (Sum.inl k₀) = (dβ₀ * J_θ₀⁻¹) j k₀ := by
  rw [twoSampleBlockFisherInfo_inv hJ hH hρ]
  simp [twoSampleConstraintJacobian, Matrix.mul_apply, Fintype.sum_sum_type]

private lemma twoSampleConstraintJacobian_mul_inv_inr
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) (j : J) (k₁ : K₁) :
    (twoSampleConstraintJacobian dβ₀ dβ₁ * (twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ)⁻¹) j
      (Sum.inr k₁) = -(ρ⁻¹ • (dβ₁ * H_θ₁⁻¹)) j k₁ := by
  rw [twoSampleBlockFisherInfo_inv hJ hH hρ]
  simp only [twoSampleConstraintJacobian, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_add,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma twoSampleConstrainedScoreWeight_expand
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁] [Fintype J] [DecidableEq J]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) :
    let I_tilde := twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ
    let B_con := twoSampleConstraintJacobian dβ₀ dβ₁
    let A_proj := twoSampleConstraintProjection J_θ₀ H_θ₁ ρ dβ₀ dβ₁
    let M_param := fusionGainMatrix (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)
      (dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ) (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) ρ
    twoSampleTargetJacobian (K₁ := K₁) dτ₀ * ((1 : Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ) - A_projᵀ) *
        I_tilde⁻¹ =
      twoSampleTargetJacobian (K₁ := K₁) dτ₀ * I_tilde⁻¹ - M_param * (B_con * I_tilde⁻¹) := by
  intro I_tilde B_con A_proj M_param
  have hI_pd : I_tilde.PosDef := posDef_twoSampleBlockFisherInfo hJ hH hρ
  have hI_inv_symm : (I_tilde⁻¹)ᵀ = I_tilde⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp hI_pd.posSemidef.inv.isHermitian
  have hD_symm : (B_con * I_tilde⁻¹ * B_conᵀ)ᵀ = B_con * I_tilde⁻¹ * B_conᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hI_inv_symm,
      Matrix.mul_assoc]
  have hD_inv_symm : ((B_con * I_tilde⁻¹ * B_conᵀ)⁻¹)ᵀ = (B_con * I_tilde⁻¹ * B_conᵀ)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hD_symm]
  have hA_tr : A_projᵀ = I_tilde⁻¹ * B_conᵀ * (B_con * I_tilde⁻¹ * B_conᵀ)⁻¹ * B_con := by
    dsimp only [A_proj, twoSampleConstraintProjection]
    change (B_conᵀ * (B_con * I_tilde⁻¹ * B_conᵀ)⁻¹ * B_con * I_tilde⁻¹)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hI_inv_symm, hD_inv_symm]
    simp only [Matrix.mul_assoc]
  have hD_eq : B_con * I_tilde⁻¹ * B_conᵀ =
      ρ⁻¹ • (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) + dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ := by
    rw [twoSampleConstraintJacobian_mul_inv_mul_transpose hJ hH hρ, add_comm]
  rw [Matrix.mul_sub (twoSampleTargetJacobian (K₁ := K₁) dτ₀) 1 A_projᵀ, Matrix.mul_one,
    Matrix.sub_mul, hA_tr]
  congr 1
  calc twoSampleTargetJacobian (K₁ := K₁) dτ₀ *
        (I_tilde⁻¹ * B_conᵀ * (B_con * I_tilde⁻¹ * B_conᵀ)⁻¹ * B_con) * I_tilde⁻¹
      = (twoSampleTargetJacobian (K₁ := K₁) dτ₀ * I_tilde⁻¹ * B_conᵀ) *
          (B_con * I_tilde⁻¹ * B_conᵀ)⁻¹ * (B_con * I_tilde⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = M_param * (B_con * I_tilde⁻¹) := by
        dsimp only [M_param]
        rw [twoSampleTargetJacobian_mul_inv_mul_constraint_transpose hJ hH hρ, hD_eq,
          fusionGainMatrix_def]

/-- Left-block (`K₀`, internal score) splitting of $\dot{\tau}(\theta)(I - A^\top)\tilde{I}^{-1}$
(`Supp-EFusion.tex` line 360). -/
theorem twoSampleConstrainedScoreWeight_inl
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁] [Fintype J] [DecidableEq J]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ)
    (i : I) (k₀ : K₀) :
    let I_tilde := twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ
    let A_proj := twoSampleConstraintProjection J_θ₀ H_θ₁ ρ dβ₀ dβ₁
    let M_param := fusionGainMatrix (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)
      (dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ) (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) ρ
    (twoSampleTargetJacobian (K₁ := K₁) dτ₀ * ((1 : Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ) - A_projᵀ) *
        I_tilde⁻¹) i (Sum.inl k₀) =
      (dτ₀ * J_θ₀⁻¹ - M_param * dβ₀ * J_θ₀⁻¹) i k₀ := by
  intro I_tilde A_proj M_param
  rw [twoSampleConstrainedScoreWeight_expand hJ hH hρ]
  simp only [Matrix.sub_apply, twoSampleTargetJacobian_mul_inv_inl hJ hH hρ]
  congr 1
  rw [Matrix.mul_assoc M_param dβ₀ J_θ₀⁻¹, Matrix.mul_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [twoSampleConstraintJacobian_mul_inv_inl hJ hH hρ]

/-- Right-block (`K₁`, external score) splitting of $\dot{\tau}(\theta)(I - A^\top)\tilde{I}^{-1}$
(`Supp-EFusion.tex` line 361). -/
theorem twoSampleConstrainedScoreWeight_inr
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁] [Fintype J] [DecidableEq J]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ)
    (i : I) (k₁ : K₁) :
    let I_tilde := twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ
    let A_proj := twoSampleConstraintProjection J_θ₀ H_θ₁ ρ dβ₀ dβ₁
    let M_param := fusionGainMatrix (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)
      (dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ) (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) ρ
    (twoSampleTargetJacobian (K₁ := K₁) dτ₀ * ((1 : Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ) - A_projᵀ) *
        I_tilde⁻¹) i (Sum.inr k₁) =
      (ρ⁻¹ • (M_param * dβ₁ * H_θ₁⁻¹)) i k₁ := by
  intro I_tilde A_proj M_param
  rw [twoSampleConstrainedScoreWeight_expand hJ hH hρ]
  simp only [Matrix.sub_apply, twoSampleTargetJacobian_mul_inv_inr hJ hH hρ, zero_sub]
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.mul_assoc M_param dβ₁ H_θ₁⁻¹, Matrix.mul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [twoSampleConstraintJacobian_mul_inv_inr hJ hH hρ, Matrix.smul_apply, smul_eq_mul]
  dsimp only [M_param]; ring

/-- Parametric constrained Fisher inverse variance identity (`Supp-EFusion.tex` lines 319, 453):
$\dot{\tau}(\theta)(I - A^\top)\tilde{I}_\theta^{-1}\dot{\tau}(\theta)^\top =
\dot{\tau}_0 J_{\theta_0}^{-1} \dot{\tau}_0^\top -
(\dot{\tau}_0 J_{\theta_0}^{-1} \dot{\beta}_0^\top)
(\rho^{-1}\dot{\beta}_1 H_{\theta_1}^{-1} \dot{\beta}_1^\top +
\dot{\beta}_0 J_{\theta_0}^{-1} \dot{\beta}_0^\top)^{-1}
(\dot{\tau}_0 J_{\theta_0}^{-1} \dot{\beta}_0^\top)^\top$. -/
theorem twoSampleConstrainedFisherVariance_eq
    [Fintype K₀] [DecidableEq K₀] [Fintype K₁] [DecidableEq K₁] [Fintype J] [DecidableEq J]
    {J_θ₀ : Matrix K₀ K₀ ℝ} {H_θ₁ : Matrix K₁ K₁ ℝ} {ρ : ℝ}
    (hJ : J_θ₀.PosDef) (hH : H_θ₁.PosDef) (hρ : 0 < ρ)
    (dτ₀ : Matrix I K₀ ℝ) (dβ₀ : Matrix J K₀ ℝ) (dβ₁ : Matrix J K₁ ℝ) :
    let I_tilde := twoSampleBlockFisherInfo J_θ₀ H_θ₁ ρ
    let A_proj := twoSampleConstraintProjection J_θ₀ H_θ₁ ρ dβ₀ dβ₁
    twoSampleTargetJacobian (K₁ := K₁) dτ₀ * ((1 : Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ) - A_projᵀ) *
        I_tilde⁻¹ * (twoSampleTargetJacobian (K₁ := K₁) dτ₀)ᵀ =
      dτ₀ * J_θ₀⁻¹ * dτ₀ᵀ -
        (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ) *
          (ρ⁻¹ • (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) + dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ)⁻¹ *
          (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)ᵀ := by
  intro I_tilde A_proj
  set M_param := fusionGainMatrix (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)
    (dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ) (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) ρ
  have hJ_inv_symm : (J_θ₀⁻¹)ᵀ = J_θ₀⁻¹ :=
    Matrix.isHermitian_iff_isSymm.mp hJ.posSemidef.inv.isHermitian
  have htr : (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)ᵀ = dβ₀ * J_θ₀⁻¹ * dτ₀ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hJ_inv_symm,
      Matrix.mul_assoc]
  have hstep : (dτ₀ * J_θ₀⁻¹ - M_param * dβ₀ * J_θ₀⁻¹) * dτ₀ᵀ =
      dτ₀ * J_θ₀⁻¹ * dτ₀ᵀ - (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ) *
        (ρ⁻¹ • (dβ₁ * H_θ₁⁻¹ * dβ₁ᵀ) + dβ₀ * J_θ₀⁻¹ * dβ₀ᵀ)⁻¹ * (dτ₀ * J_θ₀⁻¹ * dβ₀ᵀ)ᵀ := by
    rw [Matrix.sub_mul, htr, Matrix.mul_assoc M_param dβ₀ J_θ₀⁻¹,
      Matrix.mul_assoc M_param (dβ₀ * J_θ₀⁻¹) dτ₀ᵀ]
    dsimp only [M_param]; rw [fusionGainMatrix_def]
  rw [← hstep]; ext i₁ i₂
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hzero : ∀ k₁ : K₁,
      (twoSampleTargetJacobian (K₁ := K₁) dτ₀ * ((1 : Matrix (K₀ ⊕ K₁) (K₀ ⊕ K₁) ℝ) - A_projᵀ) *
        I_tilde⁻¹) i₁ (Sum.inr k₁) * (twoSampleTargetJacobian (K₁ := K₁) dτ₀)ᵀ (Sum.inr k₁) i₂ =
      0 := fun k₁ ↦ by simp [twoSampleTargetJacobian]
  simp_rw [hzero, Finset.sum_const_zero, add_zero]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k₀ _ ↦ ?_
  rw [twoSampleConstrainedScoreWeight_inl hJ hH hρ dτ₀ dβ₀ dβ₁ i₁ k₀]
  simp [twoSampleTargetJacobian, M_param]

end ParametricConstrainedProjection

/-! ### 2. Two-Sample Constrained Tangent Space, RAL Estimators & Theorem 3 -/

section TwoSampleEfficiencyAndConvolution

variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- Transportability-constrained two-sample tangent space under Assumption 2
($\beta_0(P_0) = \beta_1(P_1)$): score pairs $(g_0, g_1)$ in
$\mathcal{T}(\mathcal{P}_0, P_0) \times \mathcal{T}(\mathcal{P}_1, P_1)$ satisfying
$\langle \eta_{\mathrm{e}}^{\mathrm{I}}, g_0 \rangle_{P_0} =
\langle \eta_{\mathrm{e}}, g_1 \rangle_{P_1}$. -/
def IsTransportabilityConstrainedTangent
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (g₀ : Lp ℝ 2 P₀) (g₁ : Lp ℝ 2 P₁) : Prop :=
  g₀ ∈ semiparametricTangentSpace 𝒫₀ P₀ ∧
    g₁ ∈ semiparametricTangentSpace 𝒫₁ P₁ ∧
    ∀ j : J, ⟪η_int_eff j, g₀⟫_ℝ = ⟪η_ext_eff j, g₁⟫_ℝ

/-- Coupled DQM submodel paths preserving Assumption 2 (`IsUnbiasedSummary`) yield scores in the
transportability-constrained tangent space. -/
theorem isTransportabilityConstrainedTangent_of_coupled_dqm [Fintype J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {P₀_path : ℝ → Measure 𝒵} {P₁_path : ℝ → Measure 𝒲}
    {g₀ : Lp ℝ 2 P₀} {g₁ : Lp ℝ 2 P₁}
    {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁}
    (hg₀ : HasModelDQMScoreAt 𝒫₀ P₀_path P₀ g₀) (hg₁ : HasModelDQMScoreAt 𝒫₁ P₁_path P₁ g₁)
    (hη₀ : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_int_eff)
    (hη₁ : IsCanonicalGradientAt 𝒫₁ β₁ P₁ η_ext_eff)
    (h_unb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (h_unb_path : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnbiasedSummary β₀ β₁ (P₀_path t) (P₁_path t)) :
    IsTransportabilityConstrainedTangent 𝒫₀ 𝒫₁ P₀ P₁ η_int_eff η_ext_eff g₀ g₁ :=
  ⟨mem_semiparametricTangentSpace_of_mem_tangentSet hg₀.mem_tangentSet,
    mem_semiparametricTangentSpace_of_mem_tangentSet hg₁.mem_tangentSet,
    inner_canonicalGradient_eq_of_coupled_dqm hg₀ hg₁ hη₀ hη₁ h_unb₀ h_unb_path⟩

/-- Two-sample semiparametric tangent-gradient condition: $(\psi_0, \psi_1)$ are zero-mean $L^2$
influence functions whose $\rho$-weighted inner product with every constrained tangent pair
$(g_0, g_1)$ recovers the pathwise derivative $\dot{\tau}_{P_0}(g_0)$. -/
def IsTwoSampleTangentGradient [Fintype I]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁) (ρ : ℝ)
    (ψ₀ : I → Lp ℝ 2 P₀) (ψ₁ : I → Lp ℝ 2 P₁) : Prop :=
  IsPathwiseDifferentiableAt 𝒫₀ τ P₀ ∧
    (∀ i, ψ₀ i ∈ zeroMeanL2 P₀) ∧
    (∀ i, ψ₁ i ∈ zeroMeanL2 P₁) ∧
    ∀ g₀ g₁ (h : IsTransportabilityConstrainedTangent 𝒫₀ 𝒫₁ P₀ P₁ η_int_eff η_ext_eff g₀ g₁),
      ∀ i : I, ⟪ψ₀ i, g₀⟫_ℝ + ρ * ⟪ψ₁ i, g₁⟫_ℝ = (pathwiseDerivative 𝒫₀ τ P₀ ⟨g₀, h.1⟩).ofLp i

/-- Efficient internal influence function $\psi_0^{\mathrm{eff}} =
\phi_{\mathrm{e}} - M \eta_{\mathrm{e}}^{\mathrm{I}}$ in Theorem 3 (`Supp-EFusion.tex`
line 379). -/
noncomputable def twoSampleEfficientInternalInfluence [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (ρ : ℝ) : I → Lp ℝ 2 P₀ :=
  efficientFusedInternalInfluence P₀ φ_eff η_int_eff (l2CovMatrix P₁ η_ext_eff) ρ

/-- Efficient external influence function $\psi_1^{\mathrm{eff}} = \rho^{-1} M \eta_{\mathrm{e}}$
in Theorem 3 (`Supp-EFusion.tex` line 379). -/
noncomputable def twoSampleEfficientExternalInfluence [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (ρ : ℝ) : I → Lp ℝ 2 P₁ :=
  fun i ↦ ∑ j : J,
    (ρ⁻¹ * fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
      (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ i j) • η_ext_eff j

/-- Coordinate evaluation of `twoSampleEfficientInternalInfluence`. -/
theorem twoSampleEfficientInternalInfluence_apply [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (ρ : ℝ) (i : I) :
    twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ i =
      φ_eff i - ∑ j : J,
        fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
          (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ i j • η_int_eff j := by
  exact efficientFusedInternalInfluence_apply P₀ φ_eff η_int_eff (l2CovMatrix P₁ η_ext_eff) ρ i

/-- Coordinate evaluation of `twoSampleEfficientExternalInfluence`. -/
theorem twoSampleEfficientExternalInfluence_apply [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (ρ : ℝ) (i : I) :
    twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ i =
      ∑ j : J,
        (ρ⁻¹ * fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
          (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ i j) • η_ext_eff j := by
  rfl

/-- Zero-mean preservation of `twoSampleEfficientInternalInfluence`. -/
theorem twoSampleEfficientInternalInfluence_mem_zeroMeanL2 [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} [IsFiniteMeasure P₀] (P₁ : Measure 𝒲)
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} (η_ext_eff : J → Lp ℝ 2 P₁) (ρ : ℝ)
    (hφ : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη₀ : ∀ j, η_int_eff j ∈ zeroMeanL2 P₀) (i : I) :
    twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ i ∈ zeroMeanL2 P₀ := by
  exact efficientFusedInternalInfluence_mem_zeroMeanL2 (l2CovMatrix P₁ η_ext_eff) ρ hφ hη₀ i

/-- Zero-mean preservation of `twoSampleEfficientExternalInfluence`. -/
theorem twoSampleEfficientExternalInfluence_mem_zeroMeanL2 [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) {P₁ : Measure 𝒲} [IsFiniteMeasure P₁]
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) {η_ext_eff : J → Lp ℝ 2 P₁} (ρ : ℝ)
    (hη₁ : ∀ j, η_ext_eff j ∈ zeroMeanL2 P₁) (i : I) :
    twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ i ∈ zeroMeanL2 P₁ := by
  exact Submodule.sum_mem _ fun j _ ↦ (zeroMeanL2 P₁).smul_mem _ (hη₁ j)

/-- The efficient two-sample influence pair $(\psi_0^{\mathrm{eff}}, \psi_1^{\mathrm{eff}})$
lies in the transportability-constrained tangent space. -/
theorem isTransportabilityConstrainedTangent_twoSampleEfficient [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁} {ρ : ℝ}
    (hφ_tan : ∀ i, φ_eff i ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₀_tan : ∀ j, η_int_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₁_tan : ∀ j, η_ext_eff j ∈ semiparametricTangentSpace 𝒫₁ P₁)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef) (i : I) :
    IsTransportabilityConstrainedTangent 𝒫₀ 𝒫₁ P₀ P₁ η_int_eff η_ext_eff
      (twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ i)
      (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ i) := by
  set M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
    (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · rw [twoSampleEfficientInternalInfluence_apply]
    exact (semiparametricTangentSpace 𝒫₀ P₀).sub_mem (hφ_tan i)
      (Submodule.sum_mem _ fun j _ ↦ (semiparametricTangentSpace 𝒫₀ P₀).smul_mem _ (hη₀_tan j))
  · rw [twoSampleEfficientExternalInfluence_apply]
    exact Submodule.sum_mem _ fun j _ ↦ (semiparametricTangentSpace 𝒫₁ P₁).smul_mem _ (hη₁_tan j)
  · have hMD : M * (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff) =
        l2InnerMatrix P₀ φ_eff η_int_eff := by
      dsimp only [M]
      rw [fusionGainMatrix_def, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'), Matrix.mul_one]
    have hMD_ik := congrFun (congrFun hMD i) k
    rw [Matrix.mul_apply] at hMD_ik
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, l2CovMatrix_apply,
      l2InnerMatrix_apply, mul_add, Finset.sum_add_distrib] at hMD_ik
    rw [twoSampleEfficientInternalInfluence_apply, twoSampleEfficientExternalInfluence_apply,
      inner_sub_right, inner_sum, inner_sum]
    simp only [inner_smul_right]
    have h1 : ⟪η_int_eff k, φ_eff i⟫_ℝ = ⟪φ_eff i, η_int_eff k⟫_ℝ := real_inner_comm _ _
    have h2 : ∑ j : J, M i j * ⟪η_int_eff k, η_int_eff j⟫_ℝ =
        ∑ j : J, M i j * ⟪η_int_eff j, η_int_eff k⟫_ℝ :=
      Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]
    have h3 : ∑ j : J, ρ⁻¹ * M i j * ⟪η_ext_eff k, η_ext_eff j⟫_ℝ =
        ∑ j : J, M i j * (ρ⁻¹ * ⟪η_ext_eff j, η_ext_eff k⟫_ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_comm]; ring
    rw [h1, h2, h3, ← hMD_ik]; ring

/-- The efficient two-sample influence pair $(\psi_0^{\mathrm{eff}}, \psi_1^{\mathrm{eff}})$
satisfies the two-sample tangent-gradient condition `IsTwoSampleTangentGradient`. -/
theorem isTwoSampleTangentGradient_twoSampleEfficient [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁} {ρ : ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀) (hφ : IsGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη₀ : ∀ j, η_int_eff j ∈ zeroMeanL2 P₀) (hη₁ : ∀ j, η_ext_eff j ∈ zeroMeanL2 P₁)
    (hρ : ρ ≠ 0) :
    IsTwoSampleTangentGradient 𝒫₀ 𝒫₁ τ P₀ P₁ η_int_eff η_ext_eff ρ
      (twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ)
      (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) := by
  refine ⟨hτ,
    twoSampleEfficientInternalInfluence_mem_zeroMeanL2 P₁ η_ext_eff ρ hφ.1 hη₀,
    twoSampleEfficientExternalInfluence_mem_zeroMeanL2 P₀ φ_eff η_int_eff ρ hη₁,
    fun g₀ g₁ hcon i ↦ ?_⟩
  rw [twoSampleEfficientInternalInfluence_apply, twoSampleEfficientExternalInfluence_apply,
    inner_sub_left, sum_inner, sum_inner, Finset.mul_sum]
  simp only [inner_smul_left, RCLike.conj_to_real]
  have hcancel :
      ∑ j : J, ρ * (ρ⁻¹ * fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
          (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ i j *
        ⟪η_ext_eff j, g₁⟫_ℝ) =
      ∑ j : J, fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
          (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ i j *
        ⟪η_int_eff j, g₀⟫_ℝ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [← hcon.2.2 j, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
  rw [hcancel, sub_add_cancel, hφ.2.pathwiseDerivative_eq, gradientOperator_apply_apply]

/-- Weighted covariance identity for the efficient two-sample influence pair:
$E_{P_0}(\psi_0^{\mathrm{eff}}(\psi_0^{\mathrm{eff}})^\top) +
\rho E_{P_1}(\psi_1^{\mathrm{eff}}(\psi_1^{\mathrm{eff}})^\top) = B_{\mathrm{ind}}$. -/
theorem l2CovMatrix_twoSampleEfficient_eq [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    {ρ : ℝ} (hρ : ρ ≠ 0)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef) :
    l2CovMatrix P₀ (twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) +
        ρ • l2CovMatrix P₁
          (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) =
      individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ := by
  set M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_int_eff)
    (l2CovMatrix P₀ η_int_eff) (l2CovMatrix P₁ η_ext_eff) ρ
  have hcov₁ :
      ρ • l2CovMatrix P₁ (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) =
        ρ⁻¹ • (M * l2CovMatrix P₁ η_ext_eff * Mᵀ) := by
    ext i₁ i₂
    simp only [Matrix.smul_apply, smul_eq_mul, l2CovMatrix_apply,
      twoSampleEfficientExternalInfluence_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
    have hρ_id : ρ * (ρ⁻¹ * ρ⁻¹) = ρ⁻¹ := by rw [← mul_assoc, mul_inv_cancel₀ hρ, one_mul]
    calc ρ * (ρ⁻¹ * M i₂ j₁ * (ρ⁻¹ * M i₁ j₂ * ⟪η_ext_eff j₂, η_ext_eff j₁⟫_ℝ))
        = (ρ * (ρ⁻¹ * ρ⁻¹)) * (M i₁ j₂ * ⟪η_ext_eff j₂, η_ext_eff j₁⟫_ℝ * M i₂ j₁) := by ring
      _ = ρ⁻¹ * (M i₁ j₂ * ⟪η_ext_eff j₂, η_ext_eff j₁⟫_ℝ * M i₂ j₁) := by rw [hρ_id]
  rw [hcov₁, twoSampleEfficientInternalInfluence, efficientFusedInternalInfluence_def,
    l2CovMatrix_dataFusedLinearInfluence, dataFusedRALCov_fusionGainMatrix_eq P₀ φ_eff η_int_eff hD,
    individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound]

private lemma twoSample_weighted_inner_sub_eq_zero [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁} {ρ : ℝ}
    {ψ₀ : I → Lp ℝ 2 P₀} {ψ₁ : I → Lp ℝ 2 P₁}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη₀_tan : ∀ j, η_int_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₁_tan : ∀ j, η_ext_eff j ∈ semiparametricTangentSpace 𝒫₁ P₁)
    (hρ : ρ ≠ 0)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hψ : IsTwoSampleTangentGradient 𝒫₀ 𝒫₁ τ P₀ P₁ η_int_eff η_ext_eff ρ ψ₀ ψ₁)
    (i₁ i₂ : I) :
    let ψ₀_eff := twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
    let ψ₁_eff := twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
    ⟪(ψ₀ - ψ₀_eff) i₁, ψ₀_eff i₂⟫_ℝ + ρ * ⟪(ψ₁ - ψ₁_eff) i₁, ψ₁_eff i₂⟫_ℝ = 0 := by
  intro ψ₀_eff ψ₁_eff
  have hcon := isTransportabilityConstrainedTangent_twoSampleEfficient
    hφ.1 hη₀_tan hη₁_tan hD i₂
  have hη₀_zero : ∀ j, η_int_eff j ∈ zeroMeanL2 P₀ := fun j ↦
    semiparametricTangentSpace_le_zeroMeanL2 𝒫₀ P₀ (hη₀_tan j)
  have hη₁_zero : ∀ j, η_ext_eff j ∈ zeroMeanL2 P₁ := fun j ↦
    semiparametricTangentSpace_le_zeroMeanL2 𝒫₁ P₁ (hη₁_tan j)
  have heff := isTwoSampleTangentGradient_twoSampleEfficient (𝒫₁ := 𝒫₁)
    hψ.1 hφ.isGradientAt hη₀_zero hη₁_zero hρ
  have h1 := hψ.2.2.2 (ψ₀_eff i₂) (ψ₁_eff i₂) hcon i₁
  have h2 := heff.2.2.2 (ψ₀_eff i₂) (ψ₁_eff i₂) hcon i₁
  simp only [Pi.sub_apply, inner_sub_left]
  linarith

/-- **Pythagorean variance decomposition in $L^2(P_0) \oplus_\rho L^2(P_1)$ (Theorem 3 core)**:
for any two-sample tangent gradient $(\psi_0, \psi_1)$,
$E_{P_0}(\psi_0\psi_0^\top) + \rho E_{P_1}(\psi_1\psi_1^\top) =
B_{\mathrm{ind}} + E_{P_0}((\psi_0 - \psi_0^{\mathrm{eff}})(\psi_0 - \psi_0^{\mathrm{eff}})^\top)
+ \rho E_{P_1}((\psi_1 - \psi_1^{\mathrm{eff}})(\psi_1 - \psi_1^{\mathrm{eff}})^\top)$. -/
theorem twoSampleCov_eq_individualExternalEfficiencyBound_add
    [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁} {ρ : ℝ}
    {ψ₀ : I → Lp ℝ 2 P₀} {ψ₁ : I → Lp ℝ 2 P₁}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη₀_tan : ∀ j, η_int_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₁_tan : ∀ j, η_ext_eff j ∈ semiparametricTangentSpace 𝒫₁ P₁)
    (hρ : ρ ≠ 0)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hψ : IsTwoSampleTangentGradient 𝒫₀ 𝒫₁ τ P₀ P₁ η_int_eff η_ext_eff ρ ψ₀ ψ₁) :
    let ψ₀_eff := twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
    let ψ₁_eff := twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
    l2CovMatrix P₀ ψ₀ + ρ • l2CovMatrix P₁ ψ₁ =
      individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ +
        (l2CovMatrix P₀ (ψ₀ - ψ₀_eff) + ρ • l2CovMatrix P₁ (ψ₁ - ψ₁_eff)) := by
  intro ψ₀_eff ψ₁_eff
  rw [← l2CovMatrix_twoSampleEfficient_eq P₀ P₁ φ_eff η_int_eff η_ext_eff hρ hD]
  ext i₁ i₂
  have horth₁ := twoSample_weighted_inner_sub_eq_zero hφ hη₀_tan hη₁_tan hρ hD hψ i₁ i₂
  have horth₂ := twoSample_weighted_inner_sub_eq_zero hφ hη₀_tan hη₁_tan hρ hD hψ i₂ i₁
  have hdec₀ (i : I) : ψ₀ i = ψ₀_eff i + (ψ₀ - ψ₀_eff) i := by simp
  have hdec₁ (i : I) : ψ₁ i = ψ₁_eff i + (ψ₁ - ψ₁_eff) i := by simp
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, l2CovMatrix_apply]
  rw [hdec₀ i₁, hdec₀ i₂, hdec₁ i₁, hdec₁ i₂,
    inner_add_left, inner_add_right, inner_add_right,
    inner_add_left, inner_add_right, inner_add_right]
  have hcomm₀ : ⟪ψ₀_eff i₁, (ψ₀ - ψ₀_eff) i₂⟫_ℝ = ⟪(ψ₀ - ψ₀_eff) i₂, ψ₀_eff i₁⟫_ℝ :=
    real_inner_comm _ _
  have hcomm₁ : ⟪ψ₁_eff i₁, (ψ₁ - ψ₁_eff) i₂⟫_ℝ = ⟪(ψ₁ - ψ₁_eff) i₂, ψ₁_eff i₁⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm₀, hcomm₁]
  dsimp only [ψ₀_eff, ψ₁_eff] at horth₁ horth₂ ⊢
  linarith

/-- **Theorem 3 (Semiparametric Efficiency Bound with External Individual Data, `EFusion.tex`
lines 471–477)**:
for any two-sample tangent gradient $(\psi_0, \psi_1)$,
$E_{P_0}(\psi_0\psi_0^\top) + \rho E_{P_1}(\psi_1\psi_1^\top) \succeq B_{\mathrm{ind}}$. -/
theorem posSemidef_twoSampleCov_sub_individualExternalEfficiencyBound
    [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁} {ρ : ℝ}
    {ψ₀ : I → Lp ℝ 2 P₀} {ψ₁ : I → Lp ℝ 2 P₁}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη₀_tan : ∀ j, η_int_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₁_tan : ∀ j, η_ext_eff j ∈ semiparametricTangentSpace 𝒫₁ P₁)
    (hρ : 0 < ρ)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hψ : IsTwoSampleTangentGradient 𝒫₀ 𝒫₁ τ P₀ P₁ η_int_eff η_ext_eff ρ ψ₀ ψ₁) :
    (l2CovMatrix P₀ ψ₀ + ρ • l2CovMatrix P₁ ψ₁ -
      individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ).PosSemidef := by
  rw [twoSampleCov_eq_individualExternalEfficiencyBound_add hφ hη₀_tan hη₁_tan hρ.ne' hD hψ,
    add_sub_cancel_left]
  exact (posSemidef_l2CovMatrix P₀ _).add ((posSemidef_l2CovMatrix P₁ _).smul hρ.le)

/-- **Theorem 3 attainment uniqueness**: equality in the external-individual efficiency bound holds
if and only if $\psi_0 = \psi_0^{\mathrm{eff}}$ and $\psi_1 = \psi_1^{\mathrm{eff}}$. -/
theorem twoSampleCov_eq_individualExternalEfficiencyBound_iff
    [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁} {ρ : ℝ}
    {ψ₀ : I → Lp ℝ 2 P₀} {ψ₁ : I → Lp ℝ 2 P₁}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη₀_tan : ∀ j, η_int_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₁_tan : ∀ j, η_ext_eff j ∈ semiparametricTangentSpace 𝒫₁ P₁)
    (hρ : 0 < ρ)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hψ : IsTwoSampleTangentGradient 𝒫₀ 𝒫₁ τ P₀ P₁ η_int_eff η_ext_eff ρ ψ₀ ψ₁) :
    l2CovMatrix P₀ ψ₀ + ρ • l2CovMatrix P₁ ψ₁ =
        individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ ↔
      ψ₀ = twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ ∧
        ψ₁ = twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ := by
  set ψ₀_eff := twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
  set ψ₁_eff := twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
  rw [twoSampleCov_eq_individualExternalEfficiencyBound_add hφ hη₀_tan hη₁_tan hρ.ne' hD hψ,
    add_eq_left]
  refine ⟨fun hsum ↦ ?_, fun ⟨h0, h1⟩ ↦ by
    rw [h0, h1, sub_self, sub_self, (l2CovMatrix_eq_zero_iff P₀ 0).mpr rfl,
      (l2CovMatrix_eq_zero_iff P₁ 0).mpr rfl, smul_zero, add_zero]⟩
  refine ⟨?_, ?_⟩
  · ext i : 1
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    have hi := congrFun (congrFun hsum i) i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      l2CovMatrix_apply, Pi.sub_apply] at hi
    have h0_nn : 0 ≤ ⟪ψ₀ i - ψ₀_eff i, ψ₀ i - ψ₀_eff i⟫_ℝ := real_inner_self_nonneg
    have h1_nn : 0 ≤ ρ * ⟪ψ₁ i - ψ₁_eff i, ψ₁ i - ψ₁_eff i⟫_ℝ :=
      mul_nonneg hρ.le real_inner_self_nonneg
    linarith
  · ext i : 1
    rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
    have hi := congrFun (congrFun hsum i) i
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      l2CovMatrix_apply, Pi.sub_apply] at hi
    have h0_nn : 0 ≤ ⟪ψ₀ i - ψ₀_eff i, ψ₀ i - ψ₀_eff i⟫_ℝ := real_inner_self_nonneg
    have h1_nn : 0 ≤ ⟪ψ₁ i - ψ₁_eff i, ψ₁ i - ψ₁_eff i⟫_ℝ := real_inner_self_nonneg
    have hρ1 : ρ * ⟪ψ₁ i - ψ₁_eff i, ψ₁ i - ψ₁_eff i⟫_ℝ = 0 := by nlinarith
    exact (mul_eq_zero.mp hρ1).resolve_left hρ.ne'

/-- Scaled two-sample efficient signal sequence
$R_n = n^{1/2}\{n^{-1}\sum_{i=1}^n \psi_0^{\mathrm{eff}}(Z_i) +
n^{-1}\sum_{k=1}^m \psi_1^{\mathrm{eff}}(W_k)\}$ (`Supp-EFusion.tex` lines 379, 457). -/
noncomputable def twoSampleSignalSeq [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (m : ℕ → ℕ) (ρ : ℝ)
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (W : (n : ℕ) → Ω n → Fin (m n) → 𝒲)
    (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ I :=
  √(n : ℝ) • (dataFusedEmpiricalInfluence P₀ (Z n ω)
      (twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) +
    ((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ (W n ω)
      (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ))

/-- Scaled two-sample residual sequence $\Delta_n = \sqrt{n}(T_n - \tau(P_0)) - R_n$
(`Supp-EFusion.tex` line 457). -/
noncomputable def twoSampleResidualSeq [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (m : ℕ → ℕ) (ρ : ℝ)
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (W : (n : ℕ) → Ω n → Fin (m n) → 𝒲)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ I :=
  √(n : ℝ) • (T n ω - τ P₀) -
    twoSampleSignalSeq P₀ P₁ φ_eff η_int_eff η_ext_eff m ρ Z W n ω

omit [(n : ℕ) → MeasurableSpace (Ω n)] in
/-- Additive decomposition $\Delta_n + R_n = \sqrt{n}(T_n - \tau(P_0))$. -/
theorem twoSampleResidualSeq_add_twoSampleSignalSeq [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (m : ℕ → ℕ) (ρ : ℝ)
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (W : (n : ℕ) → Ω n → Fin (m n) → 𝒲)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (n : ℕ) (ω : Ω n) :
    twoSampleResidualSeq P₀ P₁ τ φ_eff η_int_eff η_ext_eff m ρ Z W T n ω +
        twoSampleSignalSeq P₀ P₁ φ_eff η_int_eff η_ext_eff m ρ Z W n ω =
      √(n : ℝ) • (T n ω - τ P₀) := by
  rw [twoSampleResidualSeq]
  exact sub_add_cancel _ _

/-- Two-sample asymptotic linearity:
$\sqrt{n}\{T_n - \tau(P_0) - n^{-1}\sum_{i=1}^n \psi_0(Z_i) -
n^{-1}\sum_{k=1}^m \psi_1(W_k)\} \xrightarrow{P} 0$. -/
def IsTwoSampleAsymptoticallyLinear [Fintype I]
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (τ : Measure 𝒵 → EuclideanSpace ℝ I) (m : ℕ → ℕ)
    (ℙn : (n : ℕ) → Measure (Ω n))
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (W : (n : ℕ) → Ω n → Fin (m n) → 𝒲)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (ψ₀ : I → Lp ℝ 2 P₀) (ψ₁ : I → Lp ℝ 2 P₁) : Prop :=
  (∀ i, ψ₀ i ∈ zeroMeanL2 P₀) ∧
    (∀ i, ψ₁ i ∈ zeroMeanL2 P₁) ∧
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ (ℙn n).real {ω | ε ≤
        ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀ -
          ((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁)‖})
        atTop (𝓝 0)

/-- Two-sample regular and asymptotically linear (RAL) estimator class for Theorem 3. -/
def IsTwoSampleRAL [Fintype I]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (m : ℕ → ℕ) (ρ : ℝ) (ℙn : (n : ℕ) → Measure (Ω n))
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (W : (n : ℕ) → Ω n → Fin (m n) → 𝒲)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (ψ₀ : I → Lp ℝ 2 P₀) (ψ₁ : I → Lp ℝ 2 P₁) : Prop :=
  IsTwoSampleTangentGradient 𝒫₀ 𝒫₁ τ P₀ P₁ η_int_eff η_ext_eff ρ ψ₀ ψ₁ ∧
    IsTwoSampleAsymptoticallyLinear P₀ P₁ τ m ℙn Z W T ψ₀ ψ₁

private lemma measurable_scaled_empiricalInfluence [Finite I] {𝒳 : Type*} [MeasurableSpace 𝒳]
    {P : Measure 𝒳} (k : ℕ) (c : ℝ) (ψ : I → Lp ℝ 2 P) :
    Measurable (fun z : Fin k → 𝒳 ↦ c • dataFusedEmpiricalInfluence P z ψ) := by
  have h_eq : (fun z : Fin k → 𝒳 ↦ c • dataFusedEmpiricalInfluence P z ψ) =
      fun z ↦ toLp 2 (fun i : I ↦ c * ((k : ℝ)⁻¹ * ∑ r : Fin k, ψ i (z r))) := by
    ext z i; simp [PiLp.smul_apply, dataFusedEmpiricalInfluence_apply]
  rw [h_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine (measurable_const_mul c).comp ((measurable_const_mul (k : ℝ)⁻¹).comp ?_)
  exact Finset.measurable_sum Finset.univ fun r _ ↦
    (Lp.stronglyMeasurable (ψ i)).measurable.comp (measurable_pi_apply r)

private lemma tendsto_atTop_of_ratio_pos {m : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ)) :
    Tendsto m atTop atTop := by
  have hhalf : 0 < ρ / 2 := half_pos hρ
  have hev : ∀ᶠ n : ℕ in atTop, ρ / 2 < (m n : ℝ) / (n : ℝ) :=
    hratio.eventually (lt_mem_nhds (half_lt_self hρ))
  have hreal : Tendsto (fun n : ℕ ↦ (m n : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_natCast_atTop_atTop.const_mul_atTop hhalf)
    filter_upwards [hev, eventually_ge_atTop 1] with n hn h1
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h1
    exact ((lt_div_iff₀ hn_pos).mp hn).le.trans_eq (by ring)
  rw [Filter.tendsto_atTop_atTop] at hreal ⊢
  intro b
  obtain ⟨N, hN⟩ := hreal (b : ℝ)
  exact ⟨N, fun n hn ↦ Nat.cast_le.mp (hN n hn)⟩

private lemma tendstoInDistribution_sqrt_n_externalInfluence
    [Fintype I] [DecidableEq I] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {m : ℕ → ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (hratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ))
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {W : (n : ℕ) → Ω n → Fin (m n) → 𝒲}
    (hW_indep : ∀ n, iIndepFun (fun k : Fin (m n) ↦ fun ω ↦ W n ω k) (ℙn n))
    (hW_meas : ∀ n (k : Fin (m n)), AEMeasurable (fun ω ↦ W n ω k) (ℙn n))
    (hW_ident : ∀ n (k : Fin (m n)), (ℙn n).map (fun ω ↦ W n ω k) = P₁)
    {ψ₁ : I → Lp ℝ 2 P₁} (hψ₁ : ∀ i, ψ₁ i ∈ zeroMeanL2 P₁) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) •
        dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (ρ • l2CovMatrix P₁ ψ₁)) := by
  let Q : (k : ℕ) → Measure (Fin k → 𝒲) := fun k ↦ Measure.pi fun _ : Fin k ↦ P₁
  have hCLT_Q : TendstoInDistribution
      (fun (k : ℕ) (w : Fin k → 𝒲) ↦ √(k : ℝ) • dataFusedEmpiricalInfluence P₁ w ψ₁)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q
      (multivariateGaussian 0 (l2CovMatrix P₁ ψ₁)) :=
    tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence
      (fun k ↦ iIndepFun_pi fun _ ↦ aemeasurable_id)
      (fun k j ↦ (measurable_pi_apply j).aemeasurable)
      (fun k j ↦ (measurePreserving_eval (fun _ : Fin k ↦ P₁) j).map_eq) hψ₁
  have hW_aem (n : ℕ) : AEMeasurable (W n) (ℙn n) := aemeasurable_pi_iff.mpr (hW_meas n)
  have hW_map (n : ℕ) : (ℙn n).map (W n) = Q (m n) := by
    have hpi := (iIndepFun_iff_map_fun_eq_pi_map (hW_meas n)).mp (hW_indep n)
    have hfun : (fun ω k ↦ W n ω k) = W n := rfl
    rw [hfun] at hpi
    rw [hpi]; dsimp only [Q]; congr 1; funext k; exact hW_ident n k
  have hCLT_m : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(m n : ℝ) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₁ ψ₁)) := by
    have hmeas (n : ℕ) :
        AEMeasurable (fun ω ↦ √(m n : ℝ) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁) (ℙn n) :=
      (measurable_scaled_empiricalInfluence (m n) √(m n : ℝ) ψ₁).comp_aemeasurable (hW_aem n)
    refine ⟨hmeas, aemeasurable_id, ?_⟩
    have ht := hCLT_Q.tendsto.comp (tendsto_atTop_of_ratio_pos hρ hratio)
    refine ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (Q (m n)).map (fun w ↦ √(m n : ℝ) • dataFusedEmpiricalInfluence P₁ w ψ₁) =
      (ℙn n).map (fun ω ↦ √(m n : ℝ) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁)
    rw [← hW_map n, AEMeasurable.map_map_of_aemeasurable
      (measurable_scaled_empiricalInfluence (m n) √(m n : ℝ) ψ₁).aemeasurable (hW_aem n)]
    rfl
  have hsqrt_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have hinv_sqrt_lim : Tendsto (fun n : ℕ ↦ (√((m n : ℝ) / (n : ℝ)))⁻¹) atTop (𝓝 (√ρ)⁻¹) :=
    ((Real.continuous_sqrt.tendsto ρ).comp hratio).inv₀ hsqrt_pos.ne'
  let s : (n : ℕ) → Ω n → ℝ := fun n _ ↦ (√((m n : ℝ) / (n : ℝ)))⁻¹
  have hsc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |s n ω - (√ρ)⁻¹|}) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, {ω : Ω n | ε ≤ |s n ω - (√ρ)⁻¹|} = ∅ := by
      filter_upwards [hinv_sqrt_lim.eventually (Metric.ball_mem_nhds (√ρ)⁻¹ hε)] with n hn
      ext ω; simp only [s, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      simpa [Real.dist_eq] using hn
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with n hn; rw [hn, measureReal_empty]
  have h_inv := hCLT_m.inv_smul_of_tendsto_measure_abs_sub_ge
    (inv_ne_zero hsqrt_pos.ne') (fun _ ↦ aemeasurable_const) hsc
  have h_eq : ∀ᶠ n in atTop,
      (fun ω ↦ (s n ω)⁻¹ • (√(m n : ℝ) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁)) =ᵐ[ℙn n]
      fun ω ↦ √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) •
        dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁) := by
    filter_upwards [hratio.eventually (lt_mem_nhds hρ), eventually_ge_atTop 1] with n hn h1
    refine Eventually.of_forall fun ω ↦ ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h1
    have hsqrt_n_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    change ((√((m n : ℝ) / (n : ℝ)))⁻¹)⁻¹ •
        (√(m n : ℝ) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁) =
      √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁)
    rw [inv_inv, smul_smul, smul_smul]
    congr 1
    rw [Real.sqrt_div (Nat.cast_nonneg (m n)), div_mul_eq_mul_div,
      Real.mul_self_sqrt (Nat.cast_nonneg (m n))]
    field_simp [hsqrt_n_ne]
    rw [Real.sq_sqrt hn_pos.le]
  have h_congr := h_inv.congr'
    (fun n ↦ (measurable_scaled_empiricalInfluence (m n)
      (√(n : ℝ) * ((m n : ℝ) / (n : ℝ))) ψ₁).comp_aemeasurable (hW_aem n) |>.congr
      (Eventually.of_forall fun ω ↦ by rw [smul_smul]; rfl))
    h_eq EventuallyEq.rfl
  have hmap : (multivariateGaussian 0 (l2CovMatrix P₁ ψ₁)).map
        (fun ω' : EuclideanSpace ℝ I ↦ ((√ρ)⁻¹)⁻¹ • id ω') =
      (multivariateGaussian 0 (ρ • l2CovMatrix P₁ ψ₁)).map id := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ I) (posSemidef_l2CovMatrix P₁ ψ₁) 0 (√ρ)
    simp only [id_eq, inv_inv, zero_add, smul_zero, Real.sq_sqrt hρ.le, Measure.map_id] at h1 ⊢
    exact h1
  have hpm : (⟨(multivariateGaussian 0 (l2CovMatrix P₁ ψ₁)).map
        (fun ω' : EuclideanSpace ℝ I ↦ ((√ρ)⁻¹)⁻¹ • id ω'), inferInstance⟩ :
        ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(multivariateGaussian 0 (ρ • l2CovMatrix P₁ ψ₁)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨h_congr.forall_aemeasurable, aemeasurable_id, hpm ▸ h_congr.tendsto⟩

private lemma ae_comp_of_ae_map_eq_local {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure α} {Q : Measure β} {f : α → β} (hf : AEMeasurable f P) (hmap : P.map f = Q)
    {g₁ g₂ : β → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (hg : g₁ =ᵐ[Q] g₂) :
    (fun a ↦ g₁ (f a)) =ᵐ[P] fun a ↦ g₂ (f a) := by
  have hs : MeasurableSet {b : β | g₁ b ≠ g₂ b} := by
    have heq : {b : β | g₁ b ≠ g₂ b} = (fun b ↦ g₁ b - g₂ b) ⁻¹' ({0}ᶜ : Set ℝ) := by
      ext b; simp [sub_eq_zero]
    rw [heq]; exact (hg₁.sub hg₂) (measurableSet_singleton 0).compl
  rw [Filter.EventuallyEq, ae_iff]
  change P (f ⁻¹' {b : β | g₁ b ≠ g₂ b}) = 0
  rw [← Measure.map_apply_of_aemeasurable hf hs, hmap]
  exact ae_iff.mp hg

/-- Asymptotic normality of `twoSampleSignalSeq`: $R_n \xrightarrow{d} N(0, B_{\mathrm{ind}})$
(`Supp-EFusion.tex` line 453). -/
theorem tendstoInDistribution_twoSampleSignalSeq [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁}
    {m : ℕ → ℕ} {ρ : ℝ} {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {W : (n : ℕ) → Ω n → Fin (m n) → 𝒲}
    (hφ : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη₀ : ∀ j, η_int_eff j ∈ zeroMeanL2 P₀)
    (hη₁ : ∀ j, η_ext_eff j ∈ zeroMeanL2 P₁)
    (hρ : 0 < ρ) (hratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ))
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hW_indep : ∀ n, iIndepFun (fun k : Fin (m n) ↦ fun ω ↦ W n ω k) (ℙn n))
    (hW_meas : ∀ n (k : Fin (m n)), AEMeasurable (fun ω ↦ W n ω k) (ℙn n))
    (hW_ident : ∀ n (k : Fin (m n)), (ℙn n).map (fun ω ↦ W n ω k) = P₁)
    (hZW_indep : ∀ n, IndepFun (Z n) (W n) (ℙn n)) :
    TendstoInDistribution (twoSampleSignalSeq P₀ P₁ φ_eff η_int_eff η_ext_eff m ρ Z W)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0
        (individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ)) := by
  let ψ₀_eff := twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
  let ψ₁_eff := twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
  have hA := tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence
    hZ_indep hZ_meas hZ_ident
    (twoSampleEfficientInternalInfluence_mem_zeroMeanL2 P₁ η_ext_eff ρ hφ hη₀)
  have hB := tendstoInDistribution_sqrt_n_externalInfluence hρ hratio
    hW_indep hW_meas hW_ident
    (twoSampleEfficientExternalInfluence_mem_zeroMeanL2 P₀ φ_eff η_int_eff ρ hη₁)
  have hInd (n : ℕ) :
      IndepFun (fun ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀_eff)
        (fun ω ↦ √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) •
          dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁_eff)) (ℙn n) := by
    have hmeasW : Measurable (fun w : Fin (m n) → 𝒲 ↦
        √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ w ψ₁_eff)) := by
      simpa only [smul_smul] using
        measurable_scaled_empiricalInfluence (m n) (√(n : ℝ) * ((m n : ℝ) / (n : ℝ))) ψ₁_eff
    exact (hZW_indep n).comp (measurable_scaled_empiricalInfluence n √(n : ℝ) ψ₀_eff) hmeasW
  have hSum := tendstoInDistribution_add_multivariateGaussian_of_indepFun
    (posSemidef_l2CovMatrix P₀ ψ₀_eff) ((posSemidef_l2CovMatrix P₁ ψ₁_eff).smul hρ.le)
    hA hB hInd
  rw [add_zero, l2CovMatrix_twoSampleEfficient_eq P₀ P₁ φ_eff η_int_eff η_ext_eff hρ.ne' hD] at hSum
  have heq (n : ℕ) (ω : Ω n) :
      √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀_eff +
        √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁_eff) =
      twoSampleSignalSeq P₀ P₁ φ_eff η_int_eff η_ext_eff m ρ Z W n ω := by
    rw [twoSampleSignalSeq, smul_add]
  exact hSum.congr' (fun n ↦ (hSum.forall_aemeasurable n).congr (Eventually.of_forall (heq n)))
    (Eventually.of_forall fun n ↦ Eventually.of_forall (heq n)) EventuallyEq.rfl

/-- **Two-Sample Semiparametric Convolution Theorem (`Supp-EFusion.tex` lines 450–464)**:
for any two-sample RAL estimator $T_n$, $(\Delta_n, R_n)$ converges jointly in distribution to
independent components $\nu_\Delta \times N(0, B_{\mathrm{ind}})$, and
$\sqrt{n}(T_n - \tau(P_0)) \xrightarrow{d} N(0, B_{\mathrm{ind}}) * \nu_\Delta$ with covariance
$\mathrm{cov}(N(0, B_{\mathrm{ind}}) * \nu_\Delta) = B_{\mathrm{ind}} + \mathrm{cov}(\nu_\Delta)
\succeq B_{\mathrm{ind}}$. -/
theorem tendstoInDistribution_twoSampleConvolution [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁}
    {m : ℕ → ℕ} {ρ : ℝ} {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {W : (n : ℕ) → Ω n → Fin (m n) → 𝒲}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {ψ₀ : I → Lp ℝ 2 P₀} {ψ₁ : I → Lp ℝ 2 P₁}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη₀_tan : ∀ j, η_int_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hη₁_tan : ∀ j, η_ext_eff j ∈ semiparametricTangentSpace 𝒫₁ P₁)
    (hρ : 0 < ρ) (hratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ))
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hW_indep : ∀ n, iIndepFun (fun k : Fin (m n) ↦ fun ω ↦ W n ω k) (ℙn n))
    (hW_meas : ∀ n (k : Fin (m n)), AEMeasurable (fun ω ↦ W n ω k) (ℙn n))
    (hW_ident : ∀ n (k : Fin (m n)), (ℙn n).map (fun ω ↦ W n ω k) = P₁)
    (hZW_indep : ∀ n, IndepFun (Z n) (W n) (ℙn n))
    (hT : ∀ n, AEMeasurable (T n) (ℙn n))
    (hRAL : IsTwoSampleRAL 𝒫₀ 𝒫₁ P₀ P₁ τ η_int_eff η_ext_eff m ρ ℙn Z W T ψ₀ ψ₁) :
    let B_ind := individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
    ∃ (ν_Δ : Measure (EuclideanSpace ℝ I)) (_ : IsProbabilityMeasure ν_Δ),
      TendstoInDistribution (fun n ω ↦
        (twoSampleResidualSeq P₀ P₁ τ φ_eff η_int_eff η_ext_eff m ρ Z W T n ω,
          twoSampleSignalSeq P₀ P₁ φ_eff η_int_eff η_ext_eff m ρ Z W n ω))
        atTop (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I →
          EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
        (ν_Δ.prod (multivariateGaussian 0 B_ind)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
        ((multivariateGaussian 0 B_ind).conv ν_Δ) ∧
      MemLp id 2 ((multivariateGaussian 0 B_ind).conv ν_Δ) ∧
      MemLp id 2 ν_Δ ∧
      TauCeti.covMatrix ((multivariateGaussian 0 B_ind).conv ν_Δ) =
        B_ind + TauCeti.covMatrix ν_Δ ∧
      (TauCeti.covMatrix ((multivariateGaussian 0 B_ind).conv ν_Δ) - B_ind).PosSemidef := by
  intro B_ind
  let ψ₀_eff := twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
  let ψ₁_eff := twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ
  let ψ₀_stack : I ⊕ I → Lp ℝ 2 P₀ := Sum.elim (ψ₀ - ψ₀_eff) ψ₀_eff
  let ψ₁_stack : I ⊕ I → Lp ℝ 2 P₁ := Sum.elim (ψ₁ - ψ₁_eff) ψ₁_eff
  have hη₀_zero : ∀ j, η_int_eff j ∈ zeroMeanL2 P₀ := fun j ↦
    semiparametricTangentSpace_le_zeroMeanL2 𝒫₀ P₀ (hη₀_tan j)
  have hη₁_zero : ∀ j, η_ext_eff j ∈ zeroMeanL2 P₁ := fun j ↦
    semiparametricTangentSpace_le_zeroMeanL2 𝒫₁ P₁ (hη₁_tan j)
  have hψ₀_eff_zero : ∀ i, ψ₀_eff i ∈ zeroMeanL2 P₀ :=
    twoSampleEfficientInternalInfluence_mem_zeroMeanL2 P₁ η_ext_eff ρ hφ.isGradientAt.1 hη₀_zero
  have hψ₁_eff_zero : ∀ i, ψ₁_eff i ∈ zeroMeanL2 P₁ :=
    twoSampleEfficientExternalInfluence_mem_zeroMeanL2 P₀ φ_eff η_int_eff ρ hη₁_zero
  have hψ₀_stack_zero : ∀ k, ψ₀_stack k ∈ zeroMeanL2 P₀ := fun k ↦ by
    rcases k with i | i
    · exact (zeroMeanL2 P₀).sub_mem (hRAL.2.1 i) (hψ₀_eff_zero i)
    · exact hψ₀_eff_zero i
  have hψ₁_stack_zero : ∀ k, ψ₁_stack k ∈ zeroMeanL2 P₁ := fun k ↦ by
    rcases k with i | i
    · exact (zeroMeanL2 P₁).sub_mem (hRAL.2.2.1 i) (hψ₁_eff_zero i)
    · exact hψ₁_eff_zero i
  let A_B : (n : ℕ) → Ω n → EuclideanSpace ℝ (I ⊕ I) :=
    fun n ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀_stack
  let U : (n : ℕ) → Ω n → EuclideanSpace ℝ (I ⊕ I) :=
    fun n ω ↦ √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁_stack)
  have hAB := tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence
    hZ_indep hZ_meas hZ_ident hψ₀_stack_zero
  have hU := tendstoInDistribution_sqrt_n_externalInfluence
    hρ hratio hW_indep hW_meas hW_ident hψ₁_stack_zero
  have hIndep (n : ℕ) : IndepFun (A_B n) (U n) (ℙn n) := by
    have hmeasW : Measurable (fun w : Fin (m n) → 𝒲 ↦
        √(n : ℝ) • (((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ w ψ₁_stack)) := by
      simpa only [smul_smul] using
        measurable_scaled_empiricalInfluence (m n) (√(n : ℝ) * ((m n : ℝ) / (n : ℝ))) ψ₁_stack
    exact (hZW_indep n).comp (measurable_scaled_empiricalInfluence n √(n : ℝ) ψ₀_stack) hmeasW
  let P_L : Matrix I (I ⊕ I) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr _ => 0
  let P_R : Matrix I (I ⊕ I) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl _ => 0
    | Sum.inr i' => if i = i' then 1 else 0
  have h_cross :
      (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ₀_stack (Sum.inl i₁) (Sum.inr i₂)) +
        P_L * (ρ • l2CovMatrix P₁ ψ₁_stack) * P_Rᵀ = 0 := by
    ext i₁ i₂
    simp only [Matrix.add_apply, Matrix.of_apply, Matrix.zero_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, P_L, P_R, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero, zero_add, l2CovMatrix_apply,
      ψ₀_stack, ψ₁_stack, Sum.elim_inl, Sum.elim_inr]
    exact twoSample_weighted_inner_sub_eq_zero hφ hη₀_tan hη₁_tan hρ.ne' hD hRAL.1 i₁ i₂
  have hJoint := tendstoInDistribution_convolution_joint_gaussian
    (posSemidef_l2CovMatrix P₀ ψ₀_stack)
    ((posSemidef_l2CovMatrix P₁ ψ₁_stack).smul hρ.le) hAB hU hIndep P_L P_R h_cross
  dsimp only at hJoint
  let S_AA_eff := (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ₀_stack (Sum.inl i₁) (Sum.inl i₂)) +
    P_L * (ρ • l2CovMatrix P₁ ψ₁_stack) * P_Lᵀ
  let B_mat := (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ₀_stack (Sum.inr i₁) (Sum.inr i₂)) +
    P_R * (ρ • l2CovMatrix P₁ ψ₁_stack) * P_Rᵀ
  have hB_mat : B_mat = B_ind := by
    dsimp only [B_ind]
    rw [← l2CovMatrix_twoSampleEfficient_eq P₀ P₁ φ_eff η_int_eff η_ext_eff hρ.ne' hD]
    ext i₁ i₂
    simp only [B_mat, P_R, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add, l2CovMatrix_apply,
      ψ₀_stack, ψ₁_stack, Sum.elim_inr]
    rfl
  have hS_AA_psd : S_AA_eff.PosSemidef := by
    have heq : S_AA_eff = l2CovMatrix P₀ (ψ₀ - ψ₀_eff) + ρ • l2CovMatrix P₁ (ψ₁ - ψ₁_eff) := by
      ext i₁ i₂
      simp only [S_AA_eff, P_L, Matrix.add_apply, Matrix.of_apply, Matrix.mul_apply,
        Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
        ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, add_zero,
        l2CovMatrix_apply, ψ₀_stack, ψ₁_stack, Sum.elim_inl]
    rw [heq]
    exact (posSemidef_l2CovMatrix P₀ _).add ((posSemidef_l2CovMatrix P₁ _).smul hρ.le)
  let ν_Δ : Measure (EuclideanSpace ℝ I) := multivariateGaussian 0 S_AA_eff
  have hPair_AB : TendstoInDistribution
      (fun n ω ↦ (P_L.toEuclideanLin (A_B n ω) + P_L.toEuclideanLin (U n ω),
        P_R.toEuclideanLin (A_B n ω) + P_R.toEuclideanLin (U n ω))) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
      (ν_Δ.prod (multivariateGaussian 0 B_ind)) := by
    dsimp only [ν_Δ, S_AA_eff, P_L, P_R]
    rw [← hB_mat]
    exact hJoint.1
  let S_seq := twoSampleSignalSeq P₀ P₁ φ_eff η_int_eff η_ext_eff m ρ Z W
  let Δ_seq := twoSampleResidualSeq P₀ P₁ τ φ_eff η_int_eff η_ext_eff m ρ Z W T
  let R_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ I := fun n ω ↦
    √(n : ℝ) • ((dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀ -
        dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀_eff) +
      ((m n : ℝ) / (n : ℝ)) • (dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁ -
        dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁_eff))
  have hB_eq (n : ℕ) (ω : Ω n) :
      P_R.toEuclideanLin (A_B n ω) + P_R.toEuclideanLin (U n ω) = S_seq n ω := by
    ext i
    simp only [P_R, A_B, U, S_seq, twoSampleSignalSeq, PiLp.add_apply, PiLp.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, dataFusedEmpiricalInfluence_apply, ψ₀_stack, ψ₁_stack,
      Sum.elim_inr, smul_eq_mul]
    dsimp only [ψ₀_eff, ψ₁_eff]; ring
  have hS_aem (n : ℕ) : AEMeasurable (S_seq n) (ℙn n) :=
    (measurable_snd.comp_aemeasurable (hPair_AB.forall_aemeasurable n)).congr
      (Eventually.of_forall (hB_eq n))
  have hΔ_aem (n : ℕ) : AEMeasurable (Δ_seq n) (ℙn n) :=
    (((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := τ P₀))).measurable)).comp_aemeasurable
        (hT n)).sub (hS_aem n)
  have hAE_A (n : ℕ) :
      (fun ω ↦ P_L.toEuclideanLin (A_B n ω) + P_L.toEuclideanLin (U n ω)) =ᵐ[ℙn n] R_seq n := by
    have hpt₀ (k : Fin n) (i : I) :
        (fun ω ↦ (ψ₀ - ψ₀_eff) i (Z n ω k)) =ᵐ[ℙn n]
          fun ω ↦ ψ₀ i (Z n ω k) - ψ₀_eff i (Z n ω k) :=
      ae_comp_of_ae_map_eq_local (hZ_meas n k) (hZ_ident n k)
        (Lp.stronglyMeasurable ((ψ₀ - ψ₀_eff) i)).measurable
        ((Lp.stronglyMeasurable (ψ₀ i)).measurable.sub
          (Lp.stronglyMeasurable (ψ₀_eff i)).measurable)
        (Lp.coeFn_sub (ψ₀ i) (ψ₀_eff i))
    have hpt₁ (k : Fin (m n)) (i : I) :
        (fun ω ↦ (ψ₁ - ψ₁_eff) i (W n ω k)) =ᵐ[ℙn n]
          fun ω ↦ ψ₁ i (W n ω k) - ψ₁_eff i (W n ω k) :=
      ae_comp_of_ae_map_eq_local (hW_meas n k) (hW_ident n k)
        (Lp.stronglyMeasurable ((ψ₁ - ψ₁_eff) i)).measurable
        ((Lp.stronglyMeasurable (ψ₁ i)).measurable.sub
          (Lp.stronglyMeasurable (ψ₁_eff i)).measurable)
        (Lp.coeFn_sub (ψ₁ i) (ψ₁_eff i))
    have hall₀ : ∀ᵐ ω ∂(ℙn n), ∀ (k : Fin n) (i : I),
        (ψ₀ - ψ₀_eff) i (Z n ω k) = ψ₀ i (Z n ω k) - ψ₀_eff i (Z n ω k) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hpt₀ k i
    have hall₁ : ∀ᵐ ω ∂(ℙn n), ∀ (k : Fin (m n)) (i : I),
        (ψ₁ - ψ₁_eff) i (W n ω k) = ψ₁ i (W n ω k) - ψ₁_eff i (W n ω k) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hpt₁ k i
    filter_upwards [hall₀, hall₁] with ω hω₀ hω₁
    ext i
    simp only [P_L, A_B, U, R_seq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, dataFusedEmpiricalInfluence_apply, ψ₀_stack, ψ₁_stack,
      Sum.elim_inl, smul_eq_mul]
    have hsum₀ : ∑ k : Fin n, (ψ₀ - ψ₀_eff) i (Z n ω k) =
        ∑ k : Fin n, ψ₀ i (Z n ω k) - ∑ k : Fin n, ψ₀_eff i (Z n ω k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hω₀ k i
    have hsum₁ : ∑ k : Fin (m n), (ψ₁ - ψ₁_eff) i (W n ω k) =
        ∑ k : Fin (m n), ψ₁ i (W n ω k) - ∑ k : Fin (m n), ψ₁_eff i (W n ω k) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ hω₁ k i
    rw [hsum₀, hsum₁]; ring
  have hR_aem (n : ℕ) : AEMeasurable (R_seq n) (ℙn n) :=
    (measurable_fst.comp_aemeasurable (hPair_AB.forall_aemeasurable n)).congr (hAE_A n)
  have hPair_RS : TendstoInDistribution (fun n ω ↦ (R_seq n ω, S_seq n ω)) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
      (ν_Δ.prod (multivariateGaussian 0 B_ind)) :=
    hPair_AB.congr' (fun n ↦ (hR_aem n).prodMk (hS_aem n))
      (Eventually.of_forall fun n ↦ (hAE_A n).mono fun ω hω ↦ Prod.ext hω (hB_eq n ω))
      EventuallyEq.rfl
  have hPair_ΔS : TendstoInDistribution (fun n ω ↦ (Δ_seq n ω, S_seq n ω)) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
      (ν_Δ.prod (multivariateGaussian 0 B_ind)) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hPair_RS
      (fun n ↦ (hΔ_aem n).prodMk (hS_aem n)) fun ε hε ↦ (hRAL.2.2.2 ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq]
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
    have hv :
        √(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ₀ -
            ((m n : ℝ) / (n : ℝ)) • dataFusedEmpiricalInfluence P₁ (W n ω) ψ₁) =
          Δ_seq n ω - R_seq n ω := by
      dsimp only [Δ_seq, R_seq, twoSampleResidualSeq, twoSampleSignalSeq, ψ₀_eff, ψ₁_eff]
      rw [← smul_sub, ← smul_sub, smul_sub ((m n : ℝ) / (n : ℝ))]
      congr 1; abel
    rw [hv]
  have hSum_conv : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      ((multivariateGaussian 0 B_ind).conv ν_Δ) := by
    have hcomp := hPair_ΔS.continuous_comp (continuous_add (M := EuclideanSpace ℝ I))
    have hmap : (ν_Δ.prod (multivariateGaussian 0 B_ind)).map
        (fun p : EuclideanSpace ℝ I × EuclideanSpace ℝ I ↦ p.1 + p.2) =
        ((multivariateGaussian 0 B_ind).conv ν_Δ).map id := by
      rw [Measure.map_id, ← Measure.conv, measure_conv_comm]
    have hpm : (⟨(ν_Δ.prod (multivariateGaussian 0 B_ind)).map (fun p ↦ p.1 + p.2),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I)) =
        ⟨((multivariateGaussian 0 B_ind).conv ν_Δ).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hmap
    refine ⟨fun (n : ℕ) ↦ ((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := τ P₀))).measurable)).comp_aemeasurable
        (hT n), aemeasurable_id, ?_⟩
    have ht := hpm ▸ hcomp.tendsto
    refine ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((ℙn n).map (fun ω ↦ Δ_seq n ω + S_seq n ω)) =
      (ℙn n).map (fun ω ↦ √(n : ℝ) • (T n ω - τ P₀))
    congr 1; funext ω
    exact twoSampleResidualSeq_add_twoSampleSignalSeq P₀ P₁ τ φ_eff η_int_eff η_ext_eff
      m ρ Z W T n ω
  have hB_psd : B_ind.PosSemidef :=
    posSemidef_individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff hρ hD
  have hconv_eq : (multivariateGaussian 0 B_ind).conv ν_Δ =
      multivariateGaussian 0 (B_ind + S_AA_eff) := by
    simpa only [add_zero] using
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hB_psd hS_AA_psd
  have hconv_lp : MemLp id 2 ((multivariateGaussian 0 B_ind).conv ν_Δ) := by
    rw [hconv_eq]
    exact (IsGaussian.hasGaussianLaw_id
      (μ := multivariateGaussian 0 (B_ind + S_AA_eff))).memLp_two
  obtain ⟨hν_lp, hcov, hpsd, -⟩ :=
    covMatrix_eq_efficiencyBound_add_of_convolution hB_psd rfl hconv_lp
  exact ⟨ν_Δ, inferInstance, hPair_ΔS, hSum_conv, hconv_lp, hν_lp, hcov, hpsd⟩

/-- Attainment of the external-individual efficiency bound $B_{\mathrm{ind}}$ by any estimator
asymptotically linear with the efficient two-sample influence pair
$(\psi_0^{\mathrm{eff}}, \psi_1^{\mathrm{eff}})$. -/
theorem tendstoInDistribution_twoSampleEfficient [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {φ_eff : I → Lp ℝ 2 P₀} {η_int_eff : J → Lp ℝ 2 P₀} {η_ext_eff : J → Lp ℝ 2 P₁}
    {m : ℕ → ℕ} {ρ : ℝ} {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {W : (n : ℕ) → Ω n → Fin (m n) → 𝒲}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    (hφ : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη₀ : ∀ j, η_int_eff j ∈ zeroMeanL2 P₀)
    (hη₁ : ∀ j, η_ext_eff j ∈ zeroMeanL2 P₁)
    (hρ : 0 < ρ) (hratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ))
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hW_indep : ∀ n, iIndepFun (fun k : Fin (m n) ↦ fun ω ↦ W n ω k) (ℙn n))
    (hW_meas : ∀ n (k : Fin (m n)), AEMeasurable (fun ω ↦ W n ω k) (ℙn n))
    (hW_ident : ∀ n (k : Fin (m n)), (ℙn n).map (fun ω ↦ W n ω k) = P₁)
    (hZW_indep : ∀ n, IndepFun (Z n) (W n) (ℙn n))
    (hT : ∀ n, AEMeasurable (T n) (ℙn n))
    (hAL : IsTwoSampleAsymptoticallyLinear P₀ P₁ τ m ℙn Z W T
      (twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ)
      (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0
        (individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ)) := by
  have hS := tendstoInDistribution_twoSampleSignalSeq hφ hη₀ hη₁ hρ hratio hD
    hZ_indep hZ_meas hZ_ident hW_indep hW_meas hW_ident hZW_indep
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hS
    (fun n ↦ ((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := τ P₀))).measurable)).comp_aemeasurable (hT n))
    fun ε hε ↦ (hAL.2.2 ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm]
  rw [twoSampleSignalSeq, ← smul_sub, sub_sub]

end TwoSampleEfficiencyAndConvolution

/-! ### 3. Benchmark Comparison with Summary-Statistics Efficiency Bound -/

section BenchmarkComparison

variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Fintype J] [DecidableEq J]

/-- **Benchmark dominance (`EFusion.tex` lines 478–480)**: since $\Sigma_{1,\mathrm{e}} \preceq
\Sigma_1$ for any external RAL summary statistic $\tilde{\beta}$, the efficiency bound with
external individual data never exceeds the summary-statistics efficiency bound:
$B_{\mathrm{ind}} \preceq B$. -/
theorem posSemidef_dataFusedEfficiencyBound_sub_individualExternal [Finite I]
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    {S₁ : Matrix J J ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    (hD : (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef)
    (hS₁ : (S₁ - l2CovMatrix P₁ η_ext_eff).PosSemidef) :
    (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_int_eff)
        (l2CovMatrix P₀ η_int_eff) S₁ ρ -
      individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ).PosSemidef := by
  rw [individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound]
  exact posSemidef_dataFusedEfficiencyBound_mono_extCov
    (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_int_eff) hρ hD hS₁

/-- **Zero efficiency loss for efficient external summaries (`EFusion.tex` lines 481–483)**:
when $\Sigma_1 = \Sigma_{1,\mathrm{e}}$, integrating the summary statistic achieves the same
efficiency bound as observing external individual data. -/
theorem individualExternalEfficiencyBound_eq_dataFused_of_efficient_external
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    {S₁ : Matrix J J ℝ} (ρ : ℝ) (hS₁ : S₁ = l2CovMatrix P₁ η_ext_eff) :
    individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ =
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_int_eff)
        (l2CovMatrix P₀ η_int_eff) S₁ ρ := by
  rw [hS₁, individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound]

/-- **Vanishing efficiency loss as $\rho \to +\infty$ (`EFusion.tex` line 485)**:
the gap $B - B_{\mathrm{ind}}$ between summary-statistics fusion and external individual data
converges to $0$ as the external-to-internal sample-size ratio $\rho \to +\infty$. -/
theorem tendsto_dataFusedEfficiencyBound_sub_individualExternal_atTop
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (φ_eff : I → Lp ℝ 2 P₀) (η_int_eff : J → Lp ℝ 2 P₀) (η_ext_eff : J → Lp ℝ 2 P₁)
    (S₁ : Matrix J J ℝ) (hβ : (l2CovMatrix P₀ η_int_eff).PosDef) :
    Tendsto (fun ρ : ℝ ↦
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_int_eff)
        (l2CovMatrix P₀ η_int_eff) S₁ ρ -
      individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) atTop (𝓝 0) := by
  have h1 := tendsto_dataFusedEfficiencyBound_atTop (l2CovMatrix P₀ φ_eff)
    (l2InnerMatrix P₀ φ_eff η_int_eff) S₁ hβ
  have h2 := tendsto_dataFusedEfficiencyBound_atTop (l2CovMatrix P₀ φ_eff)
    (l2InnerMatrix P₀ φ_eff η_int_eff) (l2CovMatrix P₁ η_ext_eff) hβ
  simpa only [individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound, sub_self] using
    h1.sub h2

end BenchmarkComparison

/-! ### 4. Genuine Non-Vacuity & Strict Loewner Dominance Witness -/

section NonVacuityWitness

/-- **Non-vacuity and strict efficiency-gap witness for Theorem 3**: on `Bool` with symmetric
Bernoulli law $P_0 = P_1$, canonical gradients $\phi_{\mathrm{e}} = \eta_{\mathrm{e}}^{\mathrm{I}}
= \eta_{\mathrm{e}}$ of the Rademacher mean functional, $\rho = 1$, and an inefficient external
summary covariance $\Sigma_1 = 2 \Sigma_{1,\mathrm{e}} \succ \Sigma_{1,\mathrm{e}}$, all
hypotheses of Theorem 3 hold and the summary-vs.-individual efficiency gap
$B - B_{\mathrm{ind}} = \frac{1}{6} I_1 \succ 0$ is strictly positive definite. -/
theorem exists_individualExternal_nonvacuity_witness :
    ∃ (P₀ P₁ : Measure Bool) (_ : IsProbabilityMeasure P₀) (_ : IsProbabilityMeasure P₁)
      (τ β₀ β₁ : Measure Bool → EuclideanSpace ℝ (Fin 1))
      (φ_eff η_int_eff : Fin 1 → Lp ℝ 2 P₀) (η_ext_eff : Fin 1 → Lp ℝ 2 P₁)
      (S₁ : Matrix (Fin 1) (Fin 1) ℝ) (ρ : ℝ),
      0 < ρ ∧
      IsCanonicalGradientAt (probMeasureModel Bool) τ P₀ φ_eff ∧
      IsCanonicalGradientAt (probMeasureModel Bool) β₀ P₀ η_int_eff ∧
      IsCanonicalGradientAt (probMeasureModel Bool) β₁ P₁ η_ext_eff ∧
      IsUnbiasedSummary β₀ β₁ P₀ P₁ ∧
      (ρ⁻¹ • l2CovMatrix P₁ η_ext_eff + l2CovMatrix P₀ η_int_eff).PosDef ∧
      IsTwoSampleTangentGradient (probMeasureModel Bool) (probMeasureModel Bool) τ P₀ P₁
        η_int_eff η_ext_eff ρ
        (twoSampleEfficientInternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ)
        (twoSampleEfficientExternalInfluence P₀ P₁ φ_eff η_int_eff η_ext_eff ρ) ∧
      (S₁ - l2CovMatrix P₁ η_ext_eff).PosDef ∧
      (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_int_eff)
        (l2CovMatrix P₀ η_int_eff) S₁ ρ -
        individualExternalEfficiencyBound P₀ P₁ φ_eff η_int_eff η_ext_eff ρ).PosDef := by
  let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := isProbabilityMeasure_symmBernoulliBool
  have h2t : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hint (g : Bool → ℝ) : ∫ b, g b ∂P = (2 : ℝ)⁻¹ * (g true + g false) := by
    rw [integral_add_measure (Integrable.of_finite.smul_measure h2t)
      (Integrable.of_finite.smul_measure h2t),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp; ring
  let f : Bool → ℝ := fun b ↦ if b then 1 else -1
  have hf_meas : Measurable f := measurable_of_finite f
  have hf_bdd (b : Bool) : |f b| ≤ 1 := by cases b <;> simp [f]
  have hf_lp : MemLp f 2 P := MemLp.of_bound hf_meas.aestronglyMeasurable 1
    (ae_of_all _ fun b ↦ by rw [Real.norm_eq_abs]; exact hf_bdd b)
  let u : Lp ℝ 2 P := (zeroMeanL2 P).starProjection (hf_lp.toLp f)
  have hf_mean : ∫ b, f b ∂P = 0 := by rw [hint]; norm_num [f]
  have hu_eq : u = hf_lp.toLp f := Submodule.starProjection_eq_self_iff.mpr
    (mem_zeroMeanL2_iff.mpr ((integral_congr_ae hf_lp.coeFn_toLp).trans hf_mean))
  have huu : ⟪u, u⟫_ℝ = 1 := by
    rw [hu_eq, L2.inner_def]
    have hpt : (fun b ↦ ⟪(hf_lp.toLp f) b, (hf_lp.toLp f) b⟫_ℝ) =ᵐ[P] fun b ↦ f b * f b := by
      filter_upwards [hf_lp.coeFn_toLp] with b hb
      rw [hb, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hpt, hint]; norm_num [f]
  let τ : Measure Bool → EuclideanSpace ℝ (Fin 1) := meanFunctional1 f
  let φ : Fin 1 → Lp ℝ 2 P := fun _ ↦ u
  have hcan : IsCanonicalGradientAt (probMeasureModel Bool) τ P φ :=
    isCanonicalGradientAt_meanFunctional1 hf_meas ⟨1, hf_bdd⟩ hf_lp
  have hcov : l2CovMatrix P φ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp only [φ, l2CovMatrix_apply, Matrix.one_apply_eq]; exact huu
  have hinner : l2InnerMatrix P φ φ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := hcov
  let S₁ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hD : ((1 : ℝ)⁻¹ • l2CovMatrix P φ + l2CovMatrix P φ).PosDef := by
    rw [hcov, inv_one, one_smul]
    exact Matrix.PosDef.one.add Matrix.PosDef.one
  have htg : IsTwoSampleTangentGradient (probMeasureModel Bool) (probMeasureModel Bool) τ P P
      φ φ 1
      (twoSampleEfficientInternalInfluence P P φ φ φ 1)
      (twoSampleEfficientExternalInfluence P P φ φ φ 1) :=
    isTwoSampleTangentGradient_twoSampleEfficient hcan.isGradientAt.2.isPathwiseDifferentiableAt
      hcan.isGradientAt hcan.isGradientAt.1 hcan.isGradientAt.1 one_ne_zero
  have hS₁_diff : (S₁ - l2CovMatrix P φ).PosDef := by
    rw [hcov]
    have h1 : S₁ - (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
      ext i j; fin_cases i; fin_cases j; simp [S₁]; norm_num
    rw [h1]; exact Matrix.PosDef.one
  have hgap :
      (dataFusedEfficiencyBound (l2CovMatrix P φ) (l2InnerMatrix P φ φ) (l2CovMatrix P φ) S₁ 1 -
        individualExternalEfficiencyBound P P φ φ φ 1).PosDef := by
    have hval :
        dataFusedEfficiencyBound (l2CovMatrix P φ) (l2InnerMatrix P φ φ) (l2CovMatrix P φ) S₁ 1 -
          individualExternalEfficiencyBound P P φ φ φ 1 =
        ((6 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      have hinv2 : ((1 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1)⁻¹ =
          (2 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        inv_eq_of_mul_eq_one_local (by ext i j; fin_cases i; fin_cases j; simp; norm_num)
      have hinv3 : ((1 : ℝ)⁻¹ • S₁ + (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
          (3 : ℝ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
        inv_eq_of_mul_eq_one_local (by ext i j; fin_cases i; fin_cases j; simp [S₁]; norm_num)
      rw [individualExternalEfficiencyBound_eq_dataFusedEfficiencyBound,
        dataFusedEfficiencyBound_def, dataFusedEfficiencyBound_def, hcov, hinner, hinv2, hinv3]
      ext i j; fin_cases i; fin_cases j; simp; norm_num
    rw [hval]; exact Matrix.PosDef.one.smul (by norm_num)
  exact ⟨P, P, hP, hP, τ, τ, τ, φ, φ, φ, S₁, 1, zero_lt_one, hcan, hcan, hcan, rfl,
    hD, htg, hS₁_diff, hgap⟩

end NonVacuityWitness

end Papers.arxiv_2210_00200
