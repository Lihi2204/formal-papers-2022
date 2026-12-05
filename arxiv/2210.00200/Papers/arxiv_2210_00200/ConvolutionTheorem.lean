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

public import Papers.arxiv_2210_00200.ClassicSemiparametric
public import Papers.arxiv_2210_00200.DataFusedRAL
public import Papers.arxiv_2210_00200.GaussianFusionCLT

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2210_00200.FusedCharacterization
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Sum
import TauCeti.Topology.Instances.Matrix

/-!
# Section 3.2: Semiparametric Data-Fused Convolution Theorem (`arXiv:2210.00200v7`)

This module formalizes Theorem 1 (`\label{convolution}`, `EFusion.tex:427–450`, proof in
`Supp-EFusion.tex:25–240`) of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao, *"Semiparametric
Efficient Fusion of Individual Data and Summary Statistics"* (`arXiv:2210.00200v7`): the optimal
internal fused influence, completion of squares for the fusion gain matrix, asymptotic linear
representation and vanishing cross-covariance of $(\Delta_n, S_n)$, and the Hájek-type convolution
decomposition for data-fused RAL estimators.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. Optimal Fused Influence and Theorem 1 (Convolution Theorem) -/
section ConvolutionTheorem
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵] {Ω : ℕ → Type*} [Fintype J] [DecidableEq J]
variable (P₀ : Measure 𝒵) (τ : Measure 𝒵 → EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J)
  (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ)
  (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
  (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
/-- Optimal internal fused influence $\psi_{\mathrm{eff}}$ in Theorem 1
(`EFusion.tex:427–450`). -/
noncomputable def efficientFusedInternalInfluence : I → Lp ℝ 2 P₀ :=
  dataFusedLinearInfluence P₀ φ_eff
    (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ) η_eff
/-- Definitional unfolding of `efficientFusedInternalInfluence`. -/
lemma efficientFusedInternalInfluence_def :
    efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ = dataFusedLinearInfluence P₀ φ_eff
      (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ) η_eff := by rfl
/-- Coordinate evaluation of `efficientFusedInternalInfluence`. -/
theorem efficientFusedInternalInfluence_apply (i : I) :
    efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ i = φ_eff i - ∑ j : J,
      fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ i j •
        η_eff j := by rfl
/-- Zero-mean preservation for `efficientFusedInternalInfluence`. -/
theorem efficientFusedInternalInfluence_mem_zeroMeanL2 {P₀ : Measure 𝒵} [IsFiniteMeasure P₀]
    {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀} (S₁ : Matrix J J ℝ) (ρ : ℝ)
    (hφ : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀) (i : I) :
    efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ i ∈ zeroMeanL2 P₀ :=
  dataFusedLinearInfluence_mem_zeroMeanL2 _ hφ hη i
/-- Tangent-gradient characterization (`IsDataFusedTangentGradient`) of the optimal fused
influence pair. -/
theorem isDataFusedTangentGradient_efficientFusedInternalInfluence [Fintype I]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    (S₁ : Matrix J J ℝ) (ρ : ℝ) (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀)
    (hφ : IsGradientAt 𝒫₀ τ P₀ φ_eff) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀) :
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff
      (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ)
      (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ) :=
  (isDataFusedTangentGradient_dataFusedLinearInfluence_iff_isGradientAt hτ hφ.1 hη).mpr hφ
private theorem fusionGainMatrix_mul_add_eq (S_τβ : Matrix I J ℝ) {S_ββ S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hD : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    fusionGainMatrix S_τβ S_ββ S₁ ρ * (ρ⁻¹ • S₁ + S_ββ) = S_τβ := by
  rw [fusionGainMatrix_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'), Matrix.mul_one]
private theorem add_mul_fusionGainMatrix_transpose_eq (S_τβ : Matrix I J ℝ)
    {S_ββ S₁ : Matrix J J ℝ} {ρ : ℝ} (hD : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    (ρ⁻¹ • S₁ + S_ββ) * (fusionGainMatrix S_τβ S_ββ S₁ ρ)ᵀ = S_τβᵀ := by
  rw [← Matrix.isHermitian_iff_isSymm.mp hD.isHermitian, ← Matrix.transpose_mul,
    fusionGainMatrix_mul_add_eq S_τβ hD]
/-- Completion of squares for the fusion gain matrix $M$. -/
theorem completion_of_squares_fusionGainMatrix (S_τβ : Matrix I J ℝ) {S_ββ S₁ : Matrix J J ℝ}
    {ρ : ℝ} (hD : (ρ⁻¹ • S₁ + S_ββ).PosDef) (ξ : Matrix I J ℝ) :
    ξ * (ρ⁻¹ • S₁ + S_ββ) * ξᵀ - ξ * S_τβᵀ - S_τβ * ξᵀ =
      (ξ - fusionGainMatrix S_τβ S_ββ S₁ ρ) * (ρ⁻¹ • S₁ + S_ββ) *
        (ξ - fusionGainMatrix S_τβ S_ββ S₁ ρ)ᵀ - S_τβ * (ρ⁻¹ • S₁ + S_ββ)⁻¹ * S_τβᵀ := by
  set D := ρ⁻¹ • S₁ + S_ββ; set M := fusionGainMatrix S_τβ S_ββ S₁ ρ
  have hMD := fusionGainMatrix_mul_add_eq S_τβ hD
  have hDMt := add_mul_fusionGainMatrix_transpose_eq S_τβ hD
  have hMDMt : M * D * Mᵀ = S_τβ * D⁻¹ * S_τβᵀ := by
    rw [hMD]; dsimp only [M]; rw [fusionGainMatrix_def, Matrix.transpose_mul,
      Matrix.isHermitian_iff_isSymm.mp hD.posSemidef.inv.isHermitian, Matrix.mul_assoc]
  calc ξ * D * ξᵀ - ξ * S_τβᵀ - S_τβ * ξᵀ
    _ = ξ * D * ξᵀ - ξ * (D * Mᵀ) - (M * D) * ξᵀ + M * D * Mᵀ - S_τβ * D⁻¹ * S_τβᵀ := by
        rw [hMDMt, hMD, hDMt, add_sub_cancel_right]
    _ = (ξ - M) * D * (ξ - M)ᵀ - S_τβ * D⁻¹ * S_τβᵀ := by
        rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
          Matrix.mul_assoc ξ D Mᵀ]; abel
/-- Evaluating `dataFusedRALCov` at $(\phi_{\mathrm{eff}}, M)$ yields `dataFusedEfficiencyBound`. -/
theorem dataFusedRALCov_fusionGainMatrix_eq {S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) : dataFusedRALCov P₀ φ_eff η_eff S₁ ρ
        (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ) =
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ := by
  set S_τβ := l2InnerMatrix P₀ φ_eff η_eff; set S_ββ := l2CovMatrix P₀ η_eff
  set M := fusionGainMatrix S_τβ S_ββ S₁ ρ
  have hcomb : M * S_ββ * Mᵀ + ρ⁻¹ • (M * S₁ * Mᵀ) = M * (ρ⁻¹ • S₁ + S_ββ) * Mᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_comm]
  calc dataFusedRALCov P₀ φ_eff η_eff S₁ ρ M
    _ = l2CovMatrix P₀ φ_eff + (M * (ρ⁻¹ • S₁ + S_ββ) * Mᵀ - M * S_τβᵀ - S_τβ * Mᵀ) := by
        rw [dataFusedRALCov_def, ← l2InnerMatrix_transpose P₀ φ_eff η_eff, ← hcomb]; abel
    _ = dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) S_τβ S_ββ S₁ ρ := by
        rw [completion_of_squares_fusionGainMatrix S_τβ hD M, sub_self, Matrix.zero_mul,
          Matrix.zero_mul, zero_sub, ← sub_eq_add_neg, dataFusedEfficiencyBound_def]
/-- Scaled efficient fused signal sequence $S_n$ in Theorem 1
(`\label{convolution}`, `EFusion.tex:427–450`). -/
noncomputable def convolutionSignalSeq (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ I :=
  √(n : ℝ) • (dataFusedEmpiricalInfluence P₀ (Z n ω)
      (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) +
    (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ).toEuclideanLin
      (β_tilde n ω - β))
/-- Pointwise evaluation of `convolutionSignalSeq`. -/
theorem convolutionSignalSeq_apply (n : ℕ) (ω : Ω n) :
    convolutionSignalSeq P₀ β φ_eff η_eff S₁ ρ Z β_tilde n ω =
      √(n : ℝ) • (dataFusedEmpiricalInfluence P₀ (Z n ω)
          (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) +
        (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff)
          (l2CovMatrix P₀ η_eff) S₁ ρ).toEuclideanLin (β_tilde n ω - β)) := by rfl
/-- Scaled estimation residual sequence $\Delta_n$ in Theorem 1 (`EFusion.tex:427–450`). -/
noncomputable def convolutionResidualSeq (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ I :=
  √(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω)
      (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) -
    (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ).toEuclideanLin
      (β_tilde n ω - β))
/-- Pointwise evaluation of `convolutionResidualSeq`. -/
theorem convolutionResidualSeq_apply (n : ℕ) (ω : Ω n) :
    convolutionResidualSeq P₀ τ β φ_eff η_eff S₁ ρ Z β_tilde T n ω =
      √(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω)
          (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) -
        (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff)
          (l2CovMatrix P₀ η_eff) S₁ ρ).toEuclideanLin (β_tilde n ω - β)) := by rfl
/-- Theorem 1 additive error decomposition: $\Delta_n + S_n = \sqrt{n}(T_n - \tau(P_0))$. -/
theorem convolutionResidualSeq_add_convolutionSignalSeq (n : ℕ) (ω : Ω n) :
    convolutionResidualSeq P₀ τ β φ_eff η_eff S₁ ρ Z β_tilde T n ω +
        convolutionSignalSeq P₀ β φ_eff η_eff S₁ ρ Z β_tilde n ω = √(n : ℝ) • (T n ω - τ P₀) := by
  rw [convolutionResidualSeq_apply, convolutionSignalSeq_apply, ← smul_add]; congr 1; abel
/-- Theorem 1 asymptotic linear representation of $\Delta_n$
(`EFusion.tex:427–450`, `Supp-EFusion.tex:25–240`). -/
theorem tendsto_measureReal_convolutionResidualSeq_representation [Fintype I]
    [∀ n, MeasurableSpace (Ω n)] {𝒲 : Type*} [MeasurableSpace 𝒲] {𝒫₀ : Set (Measure 𝒵)}
    {𝒫₁ : Set (Measure 𝒲)} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    [IsProbabilityMeasure P₁] {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {η_eff : J → Lp ℝ 2 P₀} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ} {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀) (hη : IsGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁) (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hDense : HasDenseCoupledLANSubmodels 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde)
    (hRAL : IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ γ ξ) :
    let φ_eff := canonicalGradient 𝒫₀ τ P₀
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
    ∃ φ : I → Lp ℝ 2 P₀, IsGradientAt 𝒫₀ τ P₀ φ ∧ ψ = dataFusedLinearInfluence P₀ φ ξ η_eff ∧
      ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
        ‖convolutionResidualSeq P₀ τ (β₀ P₀) φ_eff η_eff S₁ ρ Z β_tilde T n ω -
          √(n : ℝ) • ((dataFusedEmpiricalInfluence P₀ (Z n ω)
                (dataFusedLinearInfluence P₀ φ ξ η_eff) - dataFusedEmpiricalInfluence P₀ (Z n ω)
                (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ)) +
            (ξ - M).toEuclideanLin (β_tilde n ω - β₀ P₀))‖}) atTop (𝓝 0) := by
  intro φ_eff M
  obtain ⟨φ, hφ_grad, hψ_eq, hrep⟩ :=
    tendsto_measureReal_dataFusedRAL_representation hτ hη hExt hUnb₀ hβ hDense hRAL
  refine ⟨φ, hφ_grad, hψ_eq, fun ε hε ↦ (hrep ε hε).congr fun n ↦ ?_⟩; congr 1; ext ω
  have hsub_lin :
      ξ.toEuclideanLin (β_tilde n ω - β₀ P₀) - M.toEuclideanLin (β_tilde n ω - β₀ P₀) =
        (ξ - M).toEuclideanLin (β_tilde n ω - β₀ P₀) := by
    ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  have h_eq : T n ω - τ P₀ -
        dataFusedEmpiricalInfluence P₀ (Z n ω) (dataFusedLinearInfluence P₀ φ ξ η_eff) -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀) =
      (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω)
          (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) -
        M.toEuclideanLin (β_tilde n ω - β₀ P₀)) -
      ((dataFusedEmpiricalInfluence P₀ (Z n ω) (dataFusedLinearInfluence P₀ φ ξ η_eff) -
        dataFusedEmpiricalInfluence P₀ (Z n ω)
          (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ)) +
        (ξ - M).toEuclideanLin (β_tilde n ω - β₀ P₀)) := by rw [← hsub_lin]; abel
  simp only [mem_ofPred_eq, convolutionResidualSeq_apply, ← smul_sub]
  dsimp only [M, φ_eff] at h_eq ⊢; rw [h_eq]
omit [DecidableEq J] in
private lemma l2InnerMatrix_dataFusedLinearInfluence (P₀ : Measure 𝒵)
    (φ₁ φ₂ : I → Lp ℝ 2 P₀) (ξ₁ ξ₂ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) :
    l2InnerMatrix P₀ (dataFusedLinearInfluence P₀ φ₁ ξ₁ η_eff)
        (dataFusedLinearInfluence P₀ φ₂ ξ₂ η_eff) =
      l2InnerMatrix P₀ φ₁ φ₂ - l2InnerMatrix P₀ φ₁ η_eff * ξ₂ᵀ -
        ξ₁ * l2InnerMatrix P₀ η_eff φ₂ + ξ₁ * l2CovMatrix P₀ η_eff * ξ₂ᵀ := by
  ext i₁ i₂
  simp only [l2InnerMatrix_apply, l2CovMatrix_apply, dataFusedLinearInfluence_apply,
    inner_sub_left, inner_sub_right, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
    Matrix.transpose_apply, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have h1 : (∑ x : J, ∑ x_1 : J, ξ₂ i₂ x * (ξ₁ i₁ x_1 * ⟪η_eff x_1, η_eff x⟫_ℝ)) =
      ∑ x : J, ∑ x_1 : J, ξ₁ i₁ x_1 * ⟪η_eff x_1, η_eff x⟫_ℝ * ξ₂ i₂ x :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ x : J, ξ₂ i₂ x * ⟪φ₁ i₁, η_eff x⟫_ℝ) = ∑ x : J, ⟪φ₁ i₁, η_eff x⟫_ℝ * ξ₂ i₂ x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2]; ring
private lemma canonicalGradient_mem_semiparametricTangentSpace [Fintype I]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] (i : I) :
    canonicalGradient 𝒫₀ τ P₀ i ∈ semiparametricTangentSpace 𝒫₀ P₀ := by
  classical
  by_cases hdiff : IsPathwiseDifferentiableAt 𝒫₀ τ P₀
  · exact hdiff.isCanonicalGradientAt_canonicalGradient.1 i
  · rw [canonicalGradient_def, dite_eq_right hdiff, Pi.zero_apply]; exact Submodule.zero_mem _
/-- Theorem 1 asymptotic cross-covariance vanishing between $\Delta_n$ and $S_n$
(`EFusion.tex:427–450`, `Supp-EFusion.tex:25–240`). -/
theorem convolution_crossCov_eq_zero [Fintype I]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {φ : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀} {S₁ : Matrix J J ℝ}
    {ρ : ℝ} (hφ : IsGradientAt 𝒫₀ τ P₀ φ)
    (hη_tan : ∀ j, η_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) (ξ : Matrix I J ℝ) :
    let φ_eff := canonicalGradient 𝒫₀ τ P₀
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
    l2InnerMatrix P₀ (dataFusedLinearInfluence P₀ (φ - φ_eff) (ξ - M) η_eff)
        (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) + ρ⁻¹ • ((ξ - M) * S₁ * Mᵀ) = 0 := by
  intro φ_eff M
  have horth_φ : l2InnerMatrix P₀ (φ - φ_eff) φ_eff = 0 := by
    ext i₁ i₂; rw [l2InnerMatrix_apply, Pi.sub_apply, Matrix.zero_apply]
    exact Submodule.inner_left_of_mem_orthogonal
      (canonicalGradient_mem_semiparametricTangentSpace i₂)
      (hφ.sub_canonicalGradient_mem_orthogonal i₁)
  have horth_η : l2InnerMatrix P₀ (φ - φ_eff) η_eff = 0 := by
    ext i j; rw [l2InnerMatrix_apply, Pi.sub_apply, Matrix.zero_apply]
    exact Submodule.inner_left_of_mem_orthogonal (hη_tan j)
      (hφ.sub_canonicalGradient_mem_orthogonal i)
  rw [efficientFusedInternalInfluence_def, l2InnerMatrix_dataFusedLinearInfluence, horth_φ, horth_η,
    Matrix.zero_mul, sub_zero, zero_sub, ← l2InnerMatrix_transpose P₀ φ_eff η_eff]
  calc -((ξ - M) * (l2InnerMatrix P₀ φ_eff η_eff)ᵀ) +
        (ξ - M) * l2CovMatrix P₀ η_eff * Mᵀ + ρ⁻¹ • ((ξ - M) * S₁ * Mᵀ)
    _ = (ξ - M) * ((ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff) * Mᵀ - (l2InnerMatrix P₀ φ_eff η_eff)ᵀ) := by
        rw [Matrix.mul_sub, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc]; abel
    _ = 0 := by rw [add_mul_fusionGainMatrix_transpose_eq _ hD, sub_self, Matrix.mul_zero]
/-- Theorem 1 convolution variance bound (`\label{convolution}`, `EFusion.tex:427–450`). -/
theorem covMatrix_eq_efficiencyBound_add_of_convolution [Fintype I] [DecidableEq I]
    {B : Matrix I I ℝ} (hB : B.PosSemidef) {M_lim ν : Measure (EuclideanSpace ℝ I)}
    [IsProbabilityMeasure ν] (hconv : M_lim = (multivariateGaussian 0 B).conv ν)
    (hM_lp : MemLp id 2 M_lim) : MemLp id 2 ν ∧ TauCeti.covMatrix M_lim = B + TauCeti.covMatrix ν ∧
      (TauCeti.covMatrix M_lim - B).PosSemidef ∧
      (M_lim = multivariateGaussian 0 B ↔ ν = Measure.dirac 0) := by
  obtain ⟨hν_lp, hcov, hpsd⟩ :=
    ProbabilityTheory.memLp_two_and_covMatrix_of_hajek_convolution hB hconv hM_lp
  exact ⟨hν_lp, hcov, hpsd, ProbabilityTheory.hajek_efficiency_iff_dirac_zero B hconv⟩
omit [Fintype J] [DecidableEq J] in
private lemma measurable_dataFusedEmpiricalInfluence_eb [Finite I] {P₀ : Measure 𝒵} (n : ℕ)
    (ψ : I → Lp ℝ 2 P₀) :
    Measurable (fun z : Fin n → 𝒵 ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ z ψ) := by
  have h_eq : (fun z : Fin n → 𝒵 ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ z ψ) =
      fun z ↦ toLp 2 (fun i : I ↦ √(n : ℝ) * ((n : ℝ)⁻¹ * ∑ k : Fin n, ψ i (z k))) := by
    ext z i; simp [PiLp.smul_apply, dataFusedEmpiricalInfluence_apply]
  rw [h_eq]
  refine (PiLp.continuous_toLp 2 (fun _ : I ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr fun i ↦ ?_)
  refine (measurable_const_mul √(n : ℝ)).comp ((measurable_const_mul (n : ℝ)⁻¹).comp ?_)
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    (Lp.stronglyMeasurable (ψ i)).measurable.comp (measurable_pi_apply k)
omit [Fintype J] [DecidableEq J] in
private lemma ae_comp_of_ae_map_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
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
/-- **Theorem 1 (Convolution theorem, `EFusion.tex:427–450`,
`Supp-EFusion.tex:25–240`)**:
for any data-fused RAL estimator $T_n(\tilde{\beta})$, $(\Delta_n, S_n)$ converges jointly in
distribution to independent laws $\nu_\Delta \times N(0, B)$, $\sqrt{n}(T_n - \tau(P_0))$
converges in distribution to $N(0, B) * \nu_\Delta$ with finite second moment and covariance
decomposition $\mathrm{cov}(N(0, B) * \nu_\Delta) = B + \mathrm{cov}(\nu_\Delta) \succeq B$, and
$M_{\mathrm{law}} = N(0, B) * \nu_\Delta$. -/
theorem tendstoInDistribution_convolution_theorem [Fintype I] [DecidableEq I]
    [∀ n, MeasurableSpace (Ω n)] {𝒲 : Type*} [MeasurableSpace 𝒲] {𝒫₀ : Set (Measure 𝒵)}
    {𝒫₁ : Set (Measure 𝒲)} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    [IsProbabilityMeasure P₁] {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {η_eff : J → Lp ℝ 2 P₀} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ} {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀) (hη : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n)) (hT : ∀ n, AEMeasurable (T n) (ℙn n))
    (hDense : HasDenseCoupledLANSubmodels 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde)
    (hRAL : IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ γ ξ)
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) :
    let φ_eff := canonicalGradient 𝒫₀ τ P₀
    let B := dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
      (l2CovMatrix P₀ η_eff) S₁ ρ
    ∃ (ν_Δ : Measure (EuclideanSpace ℝ I)) (_ : IsProbabilityMeasure ν_Δ),
      TendstoInDistribution (fun n ω ↦
        (convolutionResidualSeq P₀ τ (β₀ P₀) φ_eff η_eff S₁ ρ Z β_tilde T n ω,
          convolutionSignalSeq P₀ (β₀ P₀) φ_eff η_eff S₁ ρ Z β_tilde n ω))
        atTop (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I →
          EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn (ν_Δ.prod (multivariateGaussian 0 B)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn ((multivariateGaussian 0 B).conv ν_Δ) ∧
      MemLp id 2 ((multivariateGaussian 0 B).conv ν_Δ) ∧
      MemLp id 2 ν_Δ ∧
      TauCeti.covMatrix ((multivariateGaussian 0 B).conv ν_Δ) = B + TauCeti.covMatrix ν_Δ ∧
      (TauCeti.covMatrix ((multivariateGaussian 0 B).conv ν_Δ) - B).PosSemidef ∧
      (TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn M_law →
          M_law = (multivariateGaussian 0 B).conv ν_Δ) := by
  intro φ_eff B
  let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
  obtain ⟨φ, hφ_grad, -, hrep⟩ := tendsto_measureReal_convolutionResidualSeq_representation
    hτ hη.isGradientAt hExt hUnb₀ hβ hDense hRAL
  have hφ_eff_can : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff :=
    hτ.isCanonicalGradientAt_canonicalGradient
  let ψ_eff : I → Lp ℝ 2 P₀ := efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ
  let ψ_lin : I → Lp ℝ 2 P₀ := dataFusedLinearInfluence P₀ φ ξ η_eff
  let ψ_diff : I → Lp ℝ 2 P₀ := dataFusedLinearInfluence P₀ (φ - φ_eff) (ξ - M) η_eff
  let ψ_stack : I ⊕ I → Lp ℝ 2 P₀ := Sum.elim ψ_diff ψ_eff
  have hψ_stack_zero : ∀ k, ψ_stack k ∈ zeroMeanL2 P₀ := fun k ↦ by
    rcases k with i | i
    · exact dataFusedLinearInfluence_mem_zeroMeanL2 (ξ - M)
        (fun r ↦ (zeroMeanL2 P₀).sub_mem (hφ_grad.1 r) (hφ_eff_can.isGradientAt.1 r))
        hη.isGradientAt.1 i
    · exact efficientFusedInternalInfluence_mem_zeroMeanL2 S₁ ρ hφ_eff_can.isGradientAt.1
        hη.isGradientAt.1 i
  let A_B : (n : ℕ) → Ω n → EuclideanSpace ℝ (I ⊕ I) :=
    fun n ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ_stack
  let U : (n : ℕ) → Ω n → EuclideanSpace ℝ J := fun n ω ↦ √(n : ℝ) • (β_tilde n ω - β₀ P₀)
  have hAB : TendstoInDistribution A_B atTop
      (id : EuclideanSpace ℝ (I ⊕ I) → EuclideanSpace ℝ (I ⊕ I)) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ ψ_stack)) :=
    tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence hZ_indep hZ_meas hZ_ident
      hψ_stack_zero
  have hU : TendstoInDistribution U atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 (ρ⁻¹ • S₁)) := by
    simpa only [U, isUnbiasedSummary_iff.mp hUnb₀] using
      tendstoInDistribution_sqrt_n_externalSummary hExt hβ
  have hIndep (n : ℕ) : IndepFun (A_B n) (U n) (ℙn n) :=
    (hZ_indep_ext n).comp (measurable_dataFusedEmpiricalInfluence_eb n ψ_stack)
      ((continuous_const_smul √(n : ℝ)).measurable.comp
        (continuous_id.sub (continuous_const (y := β₀ P₀))).measurable)
  have h_cross :
      (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ_stack (Sum.inl i₁) (Sum.inr i₂)) +
        (ξ - M) * (ρ⁻¹ • S₁) * Mᵀ = 0 := by
    have h1 : (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ_stack (Sum.inl i₁) (Sum.inr i₂)) =
        l2InnerMatrix P₀ ψ_diff ψ_eff := by
      ext i₁ i₂; simp [ψ_stack, l2CovMatrix_apply, l2InnerMatrix_apply]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    exact convolution_crossCov_eq_zero hφ_grad hη.1 hD ξ
  have hJoint := tendstoInDistribution_convolution_joint_gaussian
    (posSemidef_l2CovMatrix P₀ ψ_stack)
    (hExt.posSemidef.smul (inv_nonneg.mpr hExt.rho_pos.le)) hAB hU hIndep (ξ - M) M h_cross
  dsimp only at hJoint
  let P_L : Matrix I (I ⊕ I) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr _ => 0
  let P_R : Matrix I (I ⊕ I) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl _ => 0
    | Sum.inr i' => if i = i' then 1 else 0
  let S_AA_eff := (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ_stack (Sum.inl i₁) (Sum.inl i₂)) +
    (ξ - M) * (ρ⁻¹ • S₁) * (ξ - M)ᵀ
  let B_mat := (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ_stack (Sum.inr i₁) (Sum.inr i₂)) +
    M * (ρ⁻¹ • S₁) * Mᵀ
  have hB_mat : B_mat = B := by
    have h1 : (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ_stack (Sum.inr i₁) (Sum.inr i₂)) =
        l2CovMatrix P₀ ψ_eff := by
      ext i₁ i₂; simp [ψ_stack, l2CovMatrix_apply]
    dsimp only [B_mat]
    rw [h1, Matrix.mul_smul, Matrix.smul_mul]
    change l2CovMatrix P₀ (efficientFusedInternalInfluence P₀ φ_eff η_eff S₁ ρ) +
      ρ⁻¹ • (M * S₁ * Mᵀ) = B
    rw [efficientFusedInternalInfluence_def, l2CovMatrix_dataFusedLinearInfluence,
      dataFusedRALCov_fusionGainMatrix_eq P₀ φ_eff η_eff hD]
  have hS_AA_psd : S_AA_eff.PosSemidef := by
    have h1 : (Matrix.of fun i₁ i₂ ↦ l2CovMatrix P₀ ψ_stack (Sum.inl i₁) (Sum.inl i₂)) =
        l2CovMatrix P₀ ψ_diff := by
      ext i₁ i₂; simp [ψ_stack, l2CovMatrix_apply]
    dsimp only [S_AA_eff]; rw [h1]
    exact (posSemidef_l2CovMatrix P₀ ψ_diff).add
      (posSemidef_mul_mul_transpose (hExt.posSemidef.smul (inv_nonneg.mpr hExt.rho_pos.le))
        (ξ - M))
  let ν_Δ : Measure (EuclideanSpace ℝ I) := multivariateGaussian 0 S_AA_eff
  have hPair_AB : TendstoInDistribution
      (fun n ω ↦ (P_L.toEuclideanLin (A_B n ω) + (ξ - M).toEuclideanLin (U n ω),
        P_R.toEuclideanLin (A_B n ω) + M.toEuclideanLin (U n ω))) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
      (ν_Δ.prod (multivariateGaussian 0 B)) := by
    dsimp only [ν_Δ, S_AA_eff, P_L, P_R]
    rw [← hB_mat]
    exact hJoint.1
  let S_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ I :=
    convolutionSignalSeq P₀ (β₀ P₀) φ_eff η_eff S₁ ρ Z β_tilde
  let Δ_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ I :=
    convolutionResidualSeq P₀ τ (β₀ P₀) φ_eff η_eff S₁ ρ Z β_tilde T
  let R_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ I := fun n ω ↦
    √(n : ℝ) • ((dataFusedEmpiricalInfluence P₀ (Z n ω) ψ_lin -
        dataFusedEmpiricalInfluence P₀ (Z n ω) ψ_eff) +
      (ξ - M).toEuclideanLin (β_tilde n ω - β₀ P₀))
  have hB_eq (n : ℕ) (ω : Ω n) :
      P_R.toEuclideanLin (A_B n ω) + M.toEuclideanLin (U n ω) = S_seq n ω := by
    ext i
    simp only [P_R, A_B, U, S_seq, convolutionSignalSeq_apply, PiLp.add_apply, PiLp.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, zero_add, ite_mul, one_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, dataFusedEmpiricalInfluence_apply, ψ_stack, Sum.elim_inr,
      smul_eq_mul, LinearMap.map_smul]
    dsimp only [ψ_eff, M]; ring
  have hS_aem (n : ℕ) : AEMeasurable (S_seq n) (ℙn n) :=
    (measurable_snd.comp_aemeasurable (hPair_AB.forall_aemeasurable n)).congr
      (Eventually.of_forall (hB_eq n))
  have hΔ_aem (n : ℕ) : AEMeasurable (Δ_seq n) (ℙn n) := by
    have h_eq : (fun ω ↦ √(n : ℝ) • (T n ω - τ P₀) - S_seq n ω) = Δ_seq n := funext fun ω ↦ by
      rw [← convolutionResidualSeq_add_convolutionSignalSeq P₀ τ (β₀ P₀) φ_eff η_eff S₁ ρ Z
        β_tilde T n ω, add_sub_cancel_right]
    rw [← h_eq]
    exact (((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := τ P₀))).measurable)).comp_aemeasurable
        (hT n)).sub (hS_aem n)
  have hψ_diff_eq (i : I) : ψ_diff i = ψ_lin i - ψ_eff i := by
    simp only [ψ_diff, ψ_lin, ψ_eff, efficientFusedInternalInfluence_apply,
      dataFusedLinearInfluence_apply, Pi.sub_apply, Matrix.sub_apply, sub_smul,
      Finset.sum_sub_distrib]
    abel
  have hAE_A (n : ℕ) :
      (fun ω ↦ P_L.toEuclideanLin (A_B n ω) + (ξ - M).toEuclideanLin (U n ω)) =ᵐ[ℙn n]
        R_seq n := by
    have hpt (k : Fin n) (i : I) :
        (fun ω ↦ ψ_diff i (Z n ω k)) =ᵐ[ℙn n] fun ω ↦ ψ_lin i (Z n ω k) - ψ_eff i (Z n ω k) := by
      have hae : (ψ_diff i : 𝒵 → ℝ) =ᵐ[P₀] fun z ↦ ψ_lin i z - ψ_eff i z := by
        rw [hψ_diff_eq i]; exact Lp.coeFn_sub (ψ_lin i) (ψ_eff i)
      exact ae_comp_of_ae_map_eq (hZ_meas n k) (hZ_ident n k)
        (Lp.stronglyMeasurable (ψ_diff i)).measurable
        ((Lp.stronglyMeasurable (ψ_lin i)).measurable.sub
          (Lp.stronglyMeasurable (ψ_eff i)).measurable) hae
    have hall : ∀ᵐ ω ∂(ℙn n), ∀ (k : Fin n) (i : I),
        ψ_diff i (Z n ω k) = ψ_lin i (Z n ω k) - ψ_eff i (Z n ω k) :=
      ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun i ↦ hpt k i
    filter_upwards [hall] with ω hω
    ext i
    simp only [P_L, A_B, U, R_seq, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      Finset.sum_const_zero, add_zero, dataFusedEmpiricalInfluence_apply, ψ_stack, Sum.elim_inl,
      smul_eq_mul]
    have hsum : ∑ k : Fin n, ψ_diff i (Z n ω k) =
        ∑ k : Fin n, ψ_lin i (Z n ω k) - ∑ k : Fin n, ψ_eff i (Z n ω k) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ hω k i
    have hmul_sum : ∑ x : J,
        (ξ - M) i x * (√(n : ℝ) * ((β_tilde n ω).ofLp x - (β₀ P₀).ofLp x)) =
        √(n : ℝ) * ∑ x : J, (ξ - M) i x * ((β_tilde n ω).ofLp x - (β₀ P₀).ofLp x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, hmul_sum]; ring
  have hR_aem (n : ℕ) : AEMeasurable (R_seq n) (ℙn n) :=
    (measurable_fst.comp_aemeasurable (hPair_AB.forall_aemeasurable n)).congr (hAE_A n)
  have hPair_RS : TendstoInDistribution (fun n ω ↦ (R_seq n ω, S_seq n ω)) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
      (ν_Δ.prod (multivariateGaussian 0 B)) :=
    hPair_AB.congr' (fun n ↦ (hR_aem n).prodMk (hS_aem n))
      (Eventually.of_forall fun n ↦ (hAE_A n).mono fun ω hω ↦ Prod.ext hω (hB_eq n ω))
      EventuallyEq.rfl
  have hPair_ΔS : TendstoInDistribution (fun n ω ↦ (Δ_seq n ω, S_seq n ω)) atTop
      (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I → EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn
      (ν_Δ.prod (multivariateGaussian 0 B)) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hPair_RS
      (fun n ↦ (hΔ_aem n).prodMk (hS_aem n)) fun ε hε ↦ (hrep ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq]
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm]
  have hSum_conv : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn ((multivariateGaussian 0 B).conv ν_Δ) := by
    have hcomp := hPair_ΔS.continuous_comp (continuous_add (M := EuclideanSpace ℝ I))
    have hmap : (ν_Δ.prod (multivariateGaussian 0 B)).map (fun p : EuclideanSpace ℝ I ×
        EuclideanSpace ℝ I ↦ p.1 + p.2) = ((multivariateGaussian 0 B).conv ν_Δ).map id := by
      rw [Measure.map_id, ← Measure.conv, measure_conv_comm]
    have hpm : (⟨(ν_Δ.prod (multivariateGaussian 0 B)).map (fun p ↦ p.1 + p.2),
        inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ I)) =
        ⟨((multivariateGaussian 0 B).conv ν_Δ).map id, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective hmap
    refine ⟨fun (n : ℕ) ↦ ((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := τ P₀))).measurable)).comp_aemeasurable
        (hT n), aemeasurable_id, ?_⟩
    have h_eq (n : ℕ) (ω : Ω n) : Δ_seq n ω + S_seq n ω = √(n : ℝ) • (T n ω - τ P₀) :=
      convolutionResidualSeq_add_convolutionSignalSeq P₀ τ (β₀ P₀) φ_eff η_eff S₁ ρ Z β_tilde T
        n ω
    have ht := hpm ▸ hcomp.tendsto
    refine ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change ((ℙn n).map (fun ω ↦ Δ_seq n ω + S_seq n ω)) =
      (ℙn n).map (fun ω ↦ √(n : ℝ) • (T n ω - τ P₀))
    simp_rw [h_eq n]
  have hB_psd : B.PosSemidef := by
    rw [show B = dataFusedRALCov P₀ φ_eff η_eff S₁ ρ M from
      (dataFusedRALCov_fusionGainMatrix_eq P₀ φ_eff η_eff hD).symm]
    exact posSemidef_dataFusedRALCov P₀ φ_eff η_eff hExt.posSemidef hExt.rho_pos M
  have hconv_eq : (multivariateGaussian 0 B).conv ν_Δ =
      multivariateGaussian 0 (B + S_AA_eff) := by
    simpa only [add_zero] using
      TauCeti.Probability.multivariateGaussian_conv_multivariateGaussian 0 0 hB_psd hS_AA_psd
  have hconv_lp : MemLp id 2 ((multivariateGaussian 0 B).conv ν_Δ) := by
    rw [hconv_eq]
    exact (IsGaussian.hasGaussianLaw_id (μ := multivariateGaussian 0 (B + S_AA_eff))).memLp_two
  obtain ⟨hν_lp, hcov, hpsd, -⟩ :=
    covMatrix_eq_efficiencyBound_add_of_convolution hB_psd rfl hconv_lp
  refine ⟨ν_Δ, inferInstance, hPair_ΔS, hSum_conv, hconv_lp, hν_lp, hcov, hpsd, fun hM ↦ ?_⟩
  have heq := tendsto_nhds_unique hM.tendsto hSum_conv.tendsto
  have hmap : M_law.map id = ((multivariateGaussian 0 B).conv ν_Δ).map id :=
    congrArg ProbabilityMeasure.toMeasure heq
  rwa [Measure.map_id, Measure.map_id] at hmap
end ConvolutionTheorem


end Papers.arxiv_2210_00200
