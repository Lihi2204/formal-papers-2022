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

public import PaperLib.Statistics.Asymptotic.Contiguity.Basic
public import PaperLib.Statistics.Asymptotic.LocalAsymptoticNormality
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.Basic
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Mathlib.Probability.Moments.Covariance
public import Papers.arxiv_2210_00200.ClassicSemiparametric

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2210_00200.GaussianFusionCLT
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Data-Fused Regular and Asymptotically Linear Estimators and the Efficiency Paradox

Section 3.1 of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao, *Semiparametric Efficient Fusion of
Individual Data and Summary Statistics* (`arXiv:2210.00200v7`, `EFusion.tex` lines 305–420):
Assumptions 1–2, Definition 2 (`IsDataFusedRegular`, `IsDataFusedAsymptoticallyLinear`,
`IsDataFusedRAL`), `dataFusedRALCov` / `dataFusedRALCovPaperDisplay`, plug-in variance
(`EFusion.tex:382–383`), Supplement Example S2 (`\label{semisupervised}`,
`Supp-EFusion.tex:1152–1174`), and shared fusion core (`fusionGainMatrix`,
`dataFusedEfficiencyBound`, `dataFusedEfficientEstimator`).
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal
namespace Papers.arxiv_2210_00200

/-! ### 1. Assumptions 1 and 2, Fused Semiparametric Model, and Score Coupling -/
section Assumptions
variable {𝒵 𝒲 J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
/-- **Assumption 1** (`\label{beta}`, `EFusion.tex:311–316`): `β_tilde` is asymptotically normal at
rate `√(m n)` around `β₁` with covariance `S₁`, `S₁_hat` is consistent, and `m n / n → ρ > 0`. -/
def ExternalSummaryAssumption [Fintype J] [DecidableEq J] (m : ℕ → ℕ) (ρ : ℝ)
    (β₁ : EuclideanSpace ℝ J) (S₁ : Matrix J J ℝ) (ℙn : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙn n)] (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ) : Prop :=
  0 < ρ ∧ S₁.PosSemidef ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) ∧
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁)) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) ∧
    ∀ j₁ j₂ : J, ∀ ε > 0,
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0)
/-- Definitional unfolding of `ExternalSummaryAssumption`. -/
lemma externalSummaryAssumption_def [Fintype J] [DecidableEq J] (m : ℕ → ℕ) (ρ : ℝ)
    (β₁ : EuclideanSpace ℝ J) (S₁ : Matrix J J ℝ) (ℙn : (n : ℕ) → Measure (Ω n))
    [∀ n, IsProbabilityMeasure (ℙn n)] (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ) :
    ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat =
      (0 < ρ ∧ S₁.PosSemidef ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁)) atTop
          (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) ∧
        ∀ j₁ j₂ : J, ∀ ε > 0,
          Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0)) := by
  rfl
/-- Unfolding equivalence for `ExternalSummaryAssumption`. -/
theorem externalSummaryAssumption_iff [Fintype J] [DecidableEq J] {m : ℕ → ℕ} {ρ : ℝ}
    {β₁ : EuclideanSpace ℝ J} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ} :
    ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat ↔
      0 < ρ ∧ S₁.PosSemidef ∧ Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁)) atTop
          (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) ∧
        ∀ j₁ j₂ : J, ∀ ε > 0,
          Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0) :=
  by rfl
namespace ExternalSummaryAssumption
variable [Fintype J] [DecidableEq J] {m : ℕ → ℕ} {ρ : ℝ} {β₁ : EuclideanSpace ℝ J}
  {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
  {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
/-- Positivity `0 < ρ` of the limiting external-to-internal sample-size ratio. -/
theorem rho_pos (h : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat) : 0 < ρ := by exact h.1
/-- Positive semidefiniteness of the external asymptotic covariance matrix `S₁`. -/
theorem posSemidef (h : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat) : S₁.PosSemidef :=
  by exact h.2.1
/-- Sample-size ratio convergence `(m n : ℝ) / (n : ℝ) → ρ`. -/
theorem tendsto_ratio (h : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ) := by exact h.2.2.1
/-- Distributional convergence `√(m n) • (β_tilde n - β₁) →_d N(0, S₁)`. -/
theorem tendstoInDistribution_sqrt_m (h : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁)) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 S₁) := by
  exact h.2.2.2.1
/-- Entrywise consistency in probability of the external covariance estimator `S₁_hat`. -/
theorem tendsto_cov_est (h : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat)
    (j₁ j₂ : J) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |S₁_hat n ω j₁ j₂ - S₁ j₁ j₂|}) atTop (𝓝 0) :=
  by exact h.2.2.2.2 j₁ j₂ ε hε
end ExternalSummaryAssumption
/-- Under `ExternalSummaryAssumption`, rescaling the external summary fluctuation by `√n` yields
convergence in distribution to `multivariateGaussian 0 (ρ⁻¹ • S₁)`. -/
theorem tendstoInDistribution_sqrt_n_externalSummary [Fintype J] [DecidableEq J] {m : ℕ → ℕ}
    {ρ : ℝ} {β₁ : EuclideanSpace ℝ J} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    (h : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat)
    (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (β_tilde n ω - β₁)) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn (multivariateGaussian 0 (ρ⁻¹ • S₁)) := by
  have hsqrt_pos : 0 < √ρ := Real.sqrt_pos.mpr h.rho_pos
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / (n : ℝ))) atTop (𝓝 (√ρ)) :=
    (Real.continuous_sqrt.tendsto ρ).comp h.tendsto_ratio
  let s : (n : ℕ) → Ω n → ℝ := fun n _ ↦ √((m n : ℝ) / (n : ℝ))
  have hsc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ |s n ω - √ρ|}) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, {ω : Ω n | ε ≤ |s n ω - √ρ|} = ∅ := by
      filter_upwards [hsqrt_lim.eventually (Metric.ball_mem_nhds (√ρ) hε)] with n hn
      ext ω; simp only [s, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      simpa [Real.dist_eq] using hn
    refine tendsto_const_nhds.congr' ?_; filter_upwards [hev] with n hn; rw [hn, measureReal_empty]
  have h_inv := h.tendstoInDistribution_sqrt_m.inv_smul_of_tendsto_measure_abs_sub_ge
    hsqrt_pos.ne' (fun _ ↦ aemeasurable_const) hsc
  have h_eq : ∀ᶠ n in atTop, (fun ω ↦ (s n ω)⁻¹ • (√(m n : ℝ) • (β_tilde n ω - β₁))) =ᵐ[ℙn n]
      fun ω ↦ √(n : ℝ) • (β_tilde n ω - β₁) := by
    filter_upwards [h.tendsto_ratio.eventually (lt_mem_nhds h.rho_pos)] with n hn
    refine Eventually.of_forall fun ω ↦ ?_
    have hmn_ne : (m n : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hn
    have hsqrt_m_ne : √(m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero fun hm0 ↦ hmn_ne (by simp [hm0])))).ne'
    change (√((m n : ℝ) / (n : ℝ)))⁻¹ • √(m n : ℝ) • (β_tilde n ω - β₁) =
      √(n : ℝ) • (β_tilde n ω - β₁)
    rw [Real.sqrt_div (Nat.cast_nonneg (m n)), inv_div, smul_smul, div_mul_cancel₀ _ hsqrt_m_ne]
  have h_congr := h_inv.congr'
    (fun n ↦ (measurable_const_smul (√(n : ℝ))).comp_aemeasurable ((hβ n).sub_const β₁))
    h_eq EventuallyEq.rfl
  have hmap : (multivariateGaussian 0 S₁).map (fun ω' : EuclideanSpace ℝ J ↦ (√ρ)⁻¹ • id ω') =
      (multivariateGaussian 0 (ρ⁻¹ • S₁)).map id := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ J) h.posSemidef 0 (√ρ)⁻¹
    simp only [id_eq, zero_add, smul_zero, inv_pow, Real.sq_sqrt h.rho_pos.le,
      Measure.map_id] at h1 ⊢; exact h1
  have hpm : (⟨(multivariateGaussian 0 S₁).map (fun ω' : EuclideanSpace ℝ J ↦ (√ρ)⁻¹ • id ω'),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ J)) =
      ⟨(multivariateGaussian 0 (ρ⁻¹ • S₁)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨h_congr.forall_aemeasurable, aemeasurable_id, hpm ▸ h_congr.tendsto⟩
/-- **Assumption 2** (`\label{well defined}`, `EFusion.tex:318–320`):
$\beta(P_0) = \beta(P_1)$. -/
@[expose]
def IsUnbiasedSummary (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁ : Measure 𝒲) : Prop := β₀ P₀ = β₁ P₁
/-- Definitional equality for `IsUnbiasedSummary`. -/
lemma isUnbiasedSummary_def (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁ : Measure 𝒲) :
    IsUnbiasedSummary β₀ β₁ P₀ P₁ = (β₀ P₀ = β₁ P₁) := by rfl
/-- Unfolding equivalence for `IsUnbiasedSummary`. -/
@[simp, grind =]
theorem isUnbiasedSummary_iff {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} {P₁ : Measure 𝒲} :
    IsUnbiasedSummary β₀ β₁ P₀ P₁ ↔ β₀ P₀ = β₁ P₁ := by rfl
/-- The coupled data-fusion semiparametric model (`EFusion.tex:336`). -/
def fusedSemiparametricModel (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) :
    Set (Measure 𝒵 × Measure 𝒲) := {P ∈ 𝒫₀ ×ˢ 𝒫₁ | IsUnbiasedSummary β₀ β₁ P.1 P.2}
/-- Definitional equality for `fusedSemiparametricModel`. -/
lemma fusedSemiparametricModel_def (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) :
    fusedSemiparametricModel 𝒫₀ 𝒫₁ β₀ β₁ = {P ∈ 𝒫₀ ×ˢ 𝒫₁ | IsUnbiasedSummary β₀ β₁ P.1 P.2} := by
  rfl
/-- Membership characterization for `fusedSemiparametricModel`. -/
@[grind =]
theorem mem_fusedSemiparametricModel_iff {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P : Measure 𝒵 × Measure 𝒲} :
    P ∈ fusedSemiparametricModel 𝒫₀ 𝒫₁ β₀ β₁ ↔ P.1 ∈ 𝒫₀ ∧ P.2 ∈ 𝒫₁ ∧ β₀ P.1 = β₁ P.2 := by
  simp [fusedSemiparametricModel, and_assoc]
/-- **Tangent score coupling identity along coupled DQM submodels** preserving Assumption 2. -/
theorem gradientOperator_eq_of_coupled_dqm [Fintype J] {𝒫₀ : Set (Measure 𝒵)}
    {𝒫₁ : Set (Measure 𝒲)} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁] {P₀_path : ℝ → Measure 𝒵}
    {P₁_path : ℝ → Measure 𝒲} {g₀ : Lp ℝ 2 P₀} {g₁ : Lp ℝ 2 P₁}
    {η_eff : J → Lp ℝ 2 P₀} {η₁_eff : J → Lp ℝ 2 P₁}
    (hg₀ : HasModelDQMScoreAt 𝒫₀ P₀_path P₀ g₀) (hg₁ : HasModelDQMScoreAt 𝒫₁ P₁_path P₁ g₁)
    (hη₀ : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff) (hη₁ : IsCanonicalGradientAt 𝒫₁ β₁ P₁ η₁_eff)
    (h_unb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (h_unb_path : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnbiasedSummary β₀ β₁ (P₀_path t) (P₁_path t)) :
    gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) η_eff
        ⟨g₀, mem_semiparametricTangentSpace_of_mem_tangentSet hg₀.mem_tangentSet⟩ =
      gradientOperator P₁ (semiparametricTangentSpace 𝒫₁ P₁) η₁_eff
        ⟨g₁, mem_semiparametricTangentSpace_of_mem_tangentSet hg₁.mem_tangentSet⟩ := by
  have h_eq : (fun t : ℝ ↦ t⁻¹ • (β₀ (P₀_path t) - β₀ P₀)) =ᶠ[𝓝[≠] 0]
      fun t : ℝ ↦ t⁻¹ • (β₁ (P₁_path t) - β₁ P₁) := by
    filter_upwards [h_unb_path] with t ht
    rw [isUnbiasedSummary_iff.mp ht, isUnbiasedSummary_iff.mp h_unb₀]
  exact tendsto_nhds_unique ((hη₀.2 P₀_path g₀ hg₀).congr' h_eq) (hη₁.2 P₁_path g₁ hg₁)
/-- Coordinatewise $L^2$ inner-product coupling identity `⟪η_eff j, g₀⟫_ℝ = ⟪η₁_eff j, g₁⟫_ℝ`. -/
theorem inner_canonicalGradient_eq_of_coupled_dqm [Fintype J] {𝒫₀ : Set (Measure 𝒵)}
    {𝒫₁ : Set (Measure 𝒲)} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁] {P₀_path : ℝ → Measure 𝒵}
    {P₁_path : ℝ → Measure 𝒲} {g₀ : Lp ℝ 2 P₀} {g₁ : Lp ℝ 2 P₁}
    {η_eff : J → Lp ℝ 2 P₀} {η₁_eff : J → Lp ℝ 2 P₁}
    (hg₀ : HasModelDQMScoreAt 𝒫₀ P₀_path P₀ g₀) (hg₁ : HasModelDQMScoreAt 𝒫₁ P₁_path P₁ g₁)
    (hη₀ : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff) (hη₁ : IsCanonicalGradientAt 𝒫₁ β₁ P₁ η₁_eff)
    (h_unb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (h_unb_path : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnbiasedSummary β₀ β₁ (P₀_path t) (P₁_path t))
    (j : J) : ⟪η_eff j, g₀⟫_ℝ = ⟪η₁_eff j, g₁⟫_ℝ := by
  simpa only [gradientOperator_apply_apply] using congrArg (fun v : EuclideanSpace ℝ J ↦ v.ofLp j)
    (gradientOperator_eq_of_coupled_dqm hg₀ hg₁ hη₀ hη₁ h_unb₀ h_unb_path)
end Assumptions

/-! ### 2. Definition 2: Data-Fused Regular and Asymptotically Linear Estimators -/
section DataFusedRALDefs
variable {𝒵 𝒲 I J K : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
/-- Empirical average $n^{-1} \sum_{k=1}^n \psi(Z_k)$ of `ψ : I → Lp ℝ 2 P₀` on `Z : Fin n → 𝒵`. -/
@[expose]
noncomputable def dataFusedEmpiricalInfluence {n : ℕ} (P₀ : Measure 𝒵) (Z : Fin n → 𝒵)
    (ψ : I → Lp ℝ 2 P₀) : EuclideanSpace ℝ I := (n : ℝ)⁻¹ • ∑ k : Fin n, toLp 2 fun i ↦ ψ i (Z k)
/-- Definitional unfolding of `dataFusedEmpiricalInfluence`. -/
lemma dataFusedEmpiricalInfluence_def {n : ℕ} (P₀ : Measure 𝒵) (Z : Fin n → 𝒵)
    (ψ : I → Lp ℝ 2 P₀) :
    dataFusedEmpiricalInfluence P₀ Z ψ = (n : ℝ)⁻¹ • ∑ k : Fin n, toLp 2 fun i ↦ ψ i (Z k) := by rfl
/-- Coordinate evaluation of `dataFusedEmpiricalInfluence`. -/
@[simp, grind =]
theorem dataFusedEmpiricalInfluence_apply {n : ℕ} (P₀ : Measure 𝒵) (Z : Fin n → 𝒵)
    (ψ : I → Lp ℝ 2 P₀) (i : I) :
    (dataFusedEmpiricalInfluence P₀ Z ψ).ofLp i = (n : ℝ)⁻¹ * ∑ k : Fin n, ψ i (Z k) := by
  simp [dataFusedEmpiricalInfluence, PiLp.smul_apply]
/-- **Varying-Space i.i.d. Multivariate CLT** for `dataFusedEmpiricalInfluence`. -/
theorem tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence
    [Fintype I] [DecidableEq I] {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    {ψ : I → Lp ℝ 2 P₀} (hψ : ∀ i, ψ i ∈ zeroMeanL2 P₀) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ ψ)) := by
  have h := tendstoInDistribution_sqrt_n_internalInfluenceSum
    (Z := fun n k ω ↦ Z n ω k) hZ_indep hZ_meas hZ_ident hψ
  have heq : ∀ n (ω : Ω n), √(n : ℝ) • internalInfluenceSum (fun n k ω ↦ Z n ω k) ψ n ω =
      √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ := fun n ω ↦ by
    ext i; simp [internalInfluenceSum_apply, dataFusedEmpiricalInfluence_apply]
  exact h.congr' (fun n ↦ (h.forall_aemeasurable n).congr (ae_of_all _ (heq n)))
    (Eventually.of_forall fun n ↦ ae_of_all _ (heq n)) EventuallyEq.rfl
/-- **Tangent-gradient characterization equation** (`\label{characterization,complex}`,
Proposition 1): $\tau$ is pathwise differentiable at $P_0$ and
$\langle \psi, g\rangle + \xi \langle \eta_{\mathrm{eff}}, g\rangle = \dot{\tau}_{P_0}(g)$ on
`semiparametricTangentSpace 𝒫₀ P₀`. -/
@[expose]
def IsDataFusedTangentGradient [Fintype I] [Fintype J] [DecidableEq J] (𝒫₀ : Set (Measure 𝒵))
    (τ : Measure 𝒵 → EuclideanSpace ℝ I) (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    (η_eff : J → Lp ℝ 2 P₀) (ψ : I → Lp ℝ 2 P₀) (ξ : Matrix I J ℝ) : Prop :=
  IsPathwiseDifferentiableAt 𝒫₀ τ P₀ ∧
    ∀ g : semiparametricTangentSpace 𝒫₀ P₀,
      gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ g +
        ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) η_eff g) =
        pathwiseDerivative 𝒫₀ τ P₀ g
/-- Definitional equality for `IsDataFusedTangentGradient`. -/
lemma isDataFusedTangentGradient_def [Fintype I] [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (τ : Measure 𝒵 → EuclideanSpace ℝ I) (P₀ : Measure 𝒵)
    [IsProbabilityMeasure P₀] (η_eff : J → Lp ℝ 2 P₀) (ψ : I → Lp ℝ 2 P₀) (ξ : Matrix I J ℝ) :
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ ξ =
      (IsPathwiseDifferentiableAt 𝒫₀ τ P₀ ∧
        ∀ g : semiparametricTangentSpace 𝒫₀ P₀,
          gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ g +
            ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) η_eff g) =
            pathwiseDerivative 𝒫₀ τ P₀ g) := by rfl
/-- Unfolding equivalence for `IsDataFusedTangentGradient`. -/
theorem isDataFusedTangentGradient_iff [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {η_eff : J → Lp ℝ 2 P₀} {ψ : I → Lp ℝ 2 P₀} {ξ : Matrix I J ℝ} :
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ ξ ↔
      IsPathwiseDifferentiableAt 𝒫₀ τ P₀ ∧
        ∀ g : semiparametricTangentSpace 𝒫₀ P₀,
          gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ g +
            ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) η_eff g) =
            pathwiseDerivative 𝒫₀ τ P₀ g := by rfl
/-- Coupled score-shift identity `⟨ψ, g₀⟩ + ξ ⟨η₁_eff, g₁⟩ = pathwiseDerivative 𝒫₀ τ P₀ g₀`. -/
theorem IsDataFusedTangentGradient.coupled_score_shift_eq [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {P₀_path : ℝ → Measure 𝒵} {P₁_path : ℝ → Measure 𝒲} {g₀ : Lp ℝ 2 P₀} {g₁ : Lp ℝ 2 P₁}
    {η_eff : J → Lp ℝ 2 P₀} {η₁_eff : J → Lp ℝ 2 P₁} {ψ : I → Lp ℝ 2 P₀} {ξ : Matrix I J ℝ}
    (htg : IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ ξ)
    (hg₀ : HasModelDQMScoreAt 𝒫₀ P₀_path P₀ g₀) (hg₁ : HasModelDQMScoreAt 𝒫₁ P₁_path P₁ g₁)
    (hη₀ : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff) (hη₁ : IsCanonicalGradientAt 𝒫₁ β₁ P₁ η₁_eff)
    (h_unb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (h_unb_path : ∀ᶠ t in 𝓝[≠] (0 : ℝ), IsUnbiasedSummary β₀ β₁ (P₀_path t) (P₁_path t)) :
    gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ
        ⟨g₀, mem_semiparametricTangentSpace_of_mem_tangentSet hg₀.mem_tangentSet⟩ +
      ξ.toEuclideanLin (gradientOperator P₁ (semiparametricTangentSpace 𝒫₁ P₁) η₁_eff
        ⟨g₁, mem_semiparametricTangentSpace_of_mem_tangentSet hg₁.mem_tangentSet⟩) =
      pathwiseDerivative 𝒫₀ τ P₀
        ⟨g₀, mem_semiparametricTangentSpace_of_mem_tangentSet hg₀.mem_tangentSet⟩ := by
  rw [← gradientOperator_eq_of_coupled_dqm hg₀ hg₁ hη₀ hη₁ h_unb₀ h_unb_path]
  exact htg.2 ⟨g₀, mem_semiparametricTangentSpace_of_mem_tangentSet hg₀.mem_tangentSet⟩
/-- **Definition 2(i) on a parametric submodel** (`\label{RAL estimator}`, `EFusion.tex:339–345`):
`√n • (T n - τ (P₀_param (θ_seq n)))` converges in distribution to fixed law `M_law` along every
local parameter sequence `√n • (θ_seq n - θ₀) → h` in a coupled submodel through `(P₀, P₁)`. -/
@[expose]
def IsDataFusedRegularOnSubmodel [Fintype I]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲)) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (ℙn_param : (n : ℕ) → EuclideanSpace ℝ K → Measure (Ω n))
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
    (P₀_param : EuclideanSpace ℝ K → Measure 𝒵) (P₁_param : EuclideanSpace ℝ K → Measure 𝒲)
    (θ₀ : EuclideanSpace ℝ K) (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M_law : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M_law] : Prop :=
  P₀_param θ₀ = P₀ ∧ P₁_param θ₀ = P₁ ∧
    (∀ᶠ θ in 𝓝 θ₀, (P₀_param θ, P₁_param θ) ∈ fusedSemiparametricModel 𝒫₀ 𝒫₁ β₀ β₁) ∧
    ∀ (h : EuclideanSpace ℝ K) (θ_seq : ℕ → EuclideanSpace ℝ K),
      Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - θ₀)) atTop (𝓝 h) →
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ (P₀_param (θ_seq n)))) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (fun n ↦ ℙn_param n (θ_seq n)) M_law
/-- Definitional equality for `IsDataFusedRegularOnSubmodel`. -/
lemma isDataFusedRegularOnSubmodel_def [Fintype I]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲)) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    (ℙn_param : (n : ℕ) → EuclideanSpace ℝ K → Measure (Ω n))
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
    (P₀_param : EuclideanSpace ℝ K → Measure 𝒵) (P₁_param : EuclideanSpace ℝ K → Measure 𝒲)
    (θ₀ : EuclideanSpace ℝ K) (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M_law : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M_law] :
    IsDataFusedRegularOnSubmodel 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ ℙn_param P₀_param P₁_param θ₀ T M_law =
      (P₀_param θ₀ = P₀ ∧ P₁_param θ₀ = P₁ ∧
        (∀ᶠ θ in 𝓝 θ₀, (P₀_param θ, P₁_param θ) ∈ fusedSemiparametricModel 𝒫₀ 𝒫₁ β₀ β₁) ∧
        ∀ (h : EuclideanSpace ℝ K) (θ_seq : ℕ → EuclideanSpace ℝ K),
          Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - θ₀)) atTop (𝓝 h) →
          TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ (P₀_param (θ_seq n))))
            atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
            (fun n ↦ ℙn_param n (θ_seq n)) M_law) := by rfl
/-- A 1-dimensional coupled parametric submodel through `(P₀, P₁)` in `fusedSemiparametricModel`
with internal DQM score `g₀`, internal LAN, independent regular external `β_tilde`, and local
contiguity. -/
structure IsCoupledLANSubmodel [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (m : ℕ → ℕ) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n))
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
    (P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵)
    (P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲) (g₀ : Lp ℝ 2 P₀) : Prop where
  base_prob : ∀ n, ℙn_param n 0 = ℙn n
  base_P₀ : P₀_param 0 = P₀
  base_P₁ : P₁_param 0 = P₁
  model_nhds : ∀ᶠ θ in 𝓝 (0 : EuclideanSpace ℝ (Fin 1)),
    (P₀_param θ, P₁_param θ) ∈ fusedSemiparametricModel 𝒫₀ 𝒫₁ β₀ β₁
  dqm : HasModelDQMScoreAt 𝒫₀ (fun t : ℝ ↦ P₀_param (toLp 2 ![t])) P₀ g₀
  Z_meas : ∀ n θ, AEMeasurable (Z n) (ℙn_param n θ)
  Z_iid : ∀ n θ, (ℙn_param n θ).map (Z n) = Measure.pi fun _ : Fin n ↦ P₀_param θ
  internal_lan : ∀ [∀ n θ, IsProbabilityMeasure ((ℙn_param n θ).map (Z n))],
    ∃ Λ_int : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → (Fin n → 𝒵) → ℝ,
      HasLAN atTop (fun n θ ↦ (ℙn_param n θ).map (Z n)) 0 (fun n ↦ √(n : ℝ))
        (fun n z ↦ toLp 2 ![(√(n : ℝ))⁻¹ * ∑ k : Fin n, g₀ (z k)]) Λ_int
        (Matrix.of ![![⟪g₀, g₀⟫_ℝ]])
  indep_local : ∀ (h : EuclideanSpace ℝ (Fin 1)) (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)),
    Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h) →
    ∀ n, IndepFun (Z n) (β_tilde n) (ℙn_param n (θ_seq n))
  ext_meas_local : ∀ (h : EuclideanSpace ℝ (Fin 1)) (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)),
    Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h) →
    ∀ n, AEMeasurable (β_tilde n) (ℙn_param n (θ_seq n))
  ext_regular : ∀ (h : EuclideanSpace ℝ (Fin 1)) (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)),
    Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h) →
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(m n : ℝ) • (β_tilde n ω - β₁ (P₁_param (θ_seq n)))) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) (fun n ↦ ℙn_param n (θ_seq n))
      (multivariateGaussian 0 S₁)
  contiguous_local : ∀ (h : EuclideanSpace ℝ (Fin 1)) (θ_seq : ℕ → EuclideanSpace ℝ (Fin 1)),
    Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h) →
    IsContiguous atTop (fun n ↦ ℙn_param n (θ_seq n)) ℙn
/-- Tangent-richness condition for `(𝒫₀, 𝒫₁, β₀, β₁)`: a generating subset `𝒢` of
`semiparametricTangentSpace 𝒫₀ P₀` whose span is dense is realized by coupled 1D LAN submodels. -/
@[expose]
def HasDenseCoupledLANSubmodels [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (m : ℕ → ℕ) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J) : Prop :=
  ∃ 𝒢 : Set (Lp ℝ 2 P₀),
    semiparametricTangentSpace 𝒫₀ P₀ ≤ (Submodule.span ℝ 𝒢).topologicalClosure ∧
    ∀ g₀ ∈ 𝒢, ∃ (ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n))
      (_ : ∀ n θ, IsProbabilityMeasure (ℙn_param n θ))
      (P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵)
      (P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲),
      IsCoupledLANSubmodel 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde ℙn_param P₀_param P₁_param g₀
/-- **Definition 2(i)** (`\label{RAL estimator}`, `EFusion.tex:339–345`): distributional regularity
of a data-fused estimator `T` with limit law `M_law` across every coupled 1D LAN submodel in
`fusedSemiparametricModel 𝒫₀ 𝒫₁ β₀ β₁`. -/
@[expose]
def IsDataFusedRegular [Fintype I] [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲)) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (m : ℕ → ℕ) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M_law : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M_law] : Prop :=
  ∀ (ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n))
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
    (P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵)
    (P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲) (g₀ : Lp ℝ 2 P₀),
    IsCoupledLANSubmodel 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde ℙn_param P₀_param P₁_param g₀ →
    IsDataFusedRegularOnSubmodel 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ ℙn_param P₀_param P₁_param 0 T M_law
/-- Definitional equality for `IsDataFusedRegular`. -/
lemma isDataFusedRegular_def [Fintype I] [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲)) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (m : ℕ → ℕ) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M_law : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M_law] :
    IsDataFusedRegular 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde T M_law =
      ∀ (ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n))
        [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
        (P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵)
        (P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲) (g₀ : Lp ℝ 2 P₀),
        IsCoupledLANSubmodel 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde ℙn_param P₀_param P₁_param g₀ →
        IsDataFusedRegularOnSubmodel 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ ℙn_param P₀_param P₁_param 0 T M_law :=
  by rfl
/-- **Definition 2(ii)** (`\label{RAL estimator}`, `EFusion.tex:348–350`): asymptotic linearity of a
data-fused estimator `T_n` with internal influence `ψ`, external map `γ`, and Jacobian `ξ`. -/
@[expose]
def IsDataFusedAsymptoticallyLinear [Fintype I] [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β : EuclideanSpace ℝ J) (ℙn : (n : ℕ) → Measure (Ω n)) (Z : (n : ℕ) → Ω n → Fin n → 𝒵)
    (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J) (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (ψ : I → Lp ℝ 2 P₀) (γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I) (ξ : Matrix I J ℝ) : Prop :=
  (∀ i, ψ i ∈ zeroMeanL2 P₀) ∧ (l2CovMatrix P₀ ψ).PosDef ∧
    HasFDerivAt γ (LinearMap.toContinuousLinearMap ξ.toEuclideanLin) β ∧ γ β = 0 ∧
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
        γ (β_tilde n ω))‖}) atTop (𝓝 0)
/-- Definitional equality for `IsDataFusedAsymptoticallyLinear`. -/
lemma isDataFusedAsymptoticallyLinear_def [Fintype I] [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β : EuclideanSpace ℝ J) (ℙn : (n : ℕ) → Measure (Ω n)) (Z : (n : ℕ) → Ω n → Fin n → 𝒵)
    (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J) (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (ψ : I → Lp ℝ 2 P₀) (γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I) (ξ : Matrix I J ℝ) :
    IsDataFusedAsymptoticallyLinear P₀ τ β ℙn Z β_tilde T ψ γ ξ =
      ((∀ i, ψ i ∈ zeroMeanL2 P₀) ∧ (l2CovMatrix P₀ ψ).PosDef ∧
        HasFDerivAt γ (LinearMap.toContinuousLinearMap ξ.toEuclideanLin) β ∧ γ β = 0 ∧
        ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
          ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
            γ (β_tilde n ω))‖}) atTop (𝓝 0)) := by rfl
/-- Unfolding equivalence for `IsDataFusedAsymptoticallyLinear`. -/
theorem isDataFusedAsymptoticallyLinear_iff [Fintype I] [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β : EuclideanSpace ℝ J} {ℙn : (n : ℕ) → Measure (Ω n)} {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ} :
    IsDataFusedAsymptoticallyLinear P₀ τ β ℙn Z β_tilde T ψ γ ξ ↔
      (∀ i, ψ i ∈ zeroMeanL2 P₀) ∧ (l2CovMatrix P₀ ψ).PosDef ∧
        HasFDerivAt γ (LinearMap.toContinuousLinearMap ξ.toEuclideanLin) β ∧ γ β = 0 ∧
        ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
          ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
            γ (β_tilde n ω))‖}) atTop (𝓝 0) := by rfl
/-- **Definition 2(iii)** (`\label{RAL estimator}`, `EFusion.tex:351`): a data-fused estimator
sequence `T` is **regular and asymptotically linear (RAL)** if it is both regular and
asymptotically linear. -/
@[expose]
def IsDataFusedRAL [Fintype I] [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (m : ℕ → ℕ) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M_law : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M_law]
    (ψ : I → Lp ℝ 2 P₀) (γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I) (ξ : Matrix I J ℝ) : Prop :=
  IsDataFusedRegular 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde T M_law ∧
    IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde T ψ γ ξ
/-- Definitional equality for `IsDataFusedRAL`. -/
lemma isDataFusedRAL_def [Fintype I] [Fintype J] [DecidableEq J]
    (𝒫₀ : Set (Measure 𝒵)) (𝒫₁ : Set (Measure 𝒲))
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] (P₁ : Measure 𝒲) [IsProbabilityMeasure P₁]
    (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
    (m : ℕ → ℕ) (S₁ : Matrix J J ℝ)
    (ℙn : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (ℙn n)]
    (Z : (n : ℕ) → Ω n → Fin n → 𝒵) (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M_law : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M_law]
    (ψ : I → Lp ℝ 2 P₀) (γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I) (ξ : Matrix I J ℝ) :
    IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ γ ξ =
      (IsDataFusedRegular 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde T M_law ∧
        IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde T ψ γ ξ) := by rfl
/-- Unfolding equivalence for `IsDataFusedRAL`. -/
theorem isDataFusedRAL_iff [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {m : ℕ → ℕ} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ} :
    IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ γ ξ ↔
      IsDataFusedRegular 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde T M_law ∧
        IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde T ψ γ ξ := by rfl
/-- Every internal-only gradient `ψ` (`ξ = 0`) satisfies `IsDataFusedTangentGradient`. -/
theorem isDataFusedTangentGradient_of_isGradientAt [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] (η_eff : J → Lp ℝ 2 P₀)
    {ψ : I → Lp ℝ 2 P₀} (hψ : IsGradientAt 𝒫₀ τ P₀ ψ) :
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ (0 : Matrix I J ℝ) := by
  exact ⟨hψ.2.isPathwiseDifferentiableAt, fun g ↦ by rw [hψ.2.pathwiseDerivative_eq]; simp⟩
/-- Every internal-only regular estimator (`IsRegularInternalEstimator` on each coupled submodel)
is `IsDataFusedRegular` (`EFusion.tex:357–358`). -/
theorem isDataFusedRegular_of_internal [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {m : ℕ → ℕ} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    (h_int : ∀ (ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n))
      [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
      (P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵)
      (P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲) (g₀ : Lp ℝ 2 P₀),
      IsCoupledLANSubmodel 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde ℙn_param P₀_param P₁_param g₀ →
      IsRegularInternalEstimator ℙn_param P₀_param τ 0 T M_law) :
    IsDataFusedRegular 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde T M_law := by
  exact fun ℙn_param _ P₀_param P₁_param g₀ hsub ↦
    ⟨hsub.base_P₀, hsub.base_P₁, hsub.model_nhds, h_int ℙn_param P₀_param P₁_param g₀ hsub⟩
/-- Every internal-only asymptotically linear estimator (`γ = 0`, `ξ = 0`) is data-fused
asymptotically linear (`EFusion.tex:360–361`). -/
theorem isDataFusedAsymptoticallyLinear_of_internal [Fintype I] [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    (β : EuclideanSpace ℝ J) {ℙn : (n : ℕ) → Measure (Ω n)}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I} {ψ : I → Lp ℝ 2 P₀}
    (hψ_zero : ∀ i, ψ i ∈ zeroMeanL2 P₀) (hψ_pos : (l2CovMatrix P₀ ψ).PosDef)
    (h_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ)‖}) atTop (𝓝 0)) :
    IsDataFusedAsymptoticallyLinear P₀ τ β ℙn Z β_tilde T ψ (fun _ ↦ 0) (0 : Matrix I J ℝ) := by
  refine ⟨hψ_zero, hψ_pos, ?_, rfl, fun ε hε ↦ by simpa only [sub_zero] using h_lin ε hε⟩
  simpa only [map_zero] using hasFDerivAt_const (0 : EuclideanSpace ℝ I) β
/-- The class of data-fused RAL estimators contains all internal-only RAL estimators
(`EFusion.tex:362`). -/
theorem isDataFusedRAL_of_internal [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {m : ℕ → ℕ} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} (β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J)
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law] {ψ : I → Lp ℝ 2 P₀}
    (h_int : ∀ (ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n))
      [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
      (P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵)
      (P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲) (g₀ : Lp ℝ 2 P₀),
      IsCoupledLANSubmodel 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde ℙn_param P₀_param P₁_param g₀ →
      IsRegularInternalEstimator ℙn_param P₀_param τ 0 T M_law)
    (hψ_zero : ∀ i, ψ i ∈ zeroMeanL2 P₀) (hψ_pos : (l2CovMatrix P₀ ψ).PosDef)
    (h_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ)‖}) atTop (𝓝 0)) :
    IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ (fun _ ↦ 0)
      (0 : Matrix I J ℝ) := by
  exact ⟨isDataFusedRegular_of_internal h_int,
    isDataFusedAsymptoticallyLinear_of_internal (β₀ P₀) β_tilde hψ_zero hψ_pos h_lin⟩
end DataFusedRALDefs

/-! ### 3. Linear Influence Structure and Proposition 1 Covariance Algebra -/
section Proposition1CovAndAlgebra
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵]
/-- Internal influence component $\psi(Z) = \phi(Z) - \xi \eta_{\mathrm{eff}}(Z)$ in Eq. (1). -/
@[expose]
noncomputable def dataFusedLinearInfluence [Fintype J] (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀)
    (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) : I → Lp ℝ 2 P₀ :=
  fun i ↦ φ i - ∑ j : J, ξ i j • η_eff j
/-- Definitional unfolding of `dataFusedLinearInfluence`. -/
lemma dataFusedLinearInfluence_def [Fintype J] (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀)
    (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) :
    dataFusedLinearInfluence P₀ φ ξ η_eff = fun i ↦ φ i - ∑ j : J, ξ i j • η_eff j := by rfl
/-- Coordinate evaluation of `dataFusedLinearInfluence`. -/
theorem dataFusedLinearInfluence_apply [Fintype J] (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀)
    (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) (i : I) :
    dataFusedLinearInfluence P₀ φ ξ η_eff i = φ i - ∑ j : J, ξ i j • η_eff j := by rfl
/-- Algebraic inversion of `dataFusedLinearInfluence`. -/
@[simp]
theorem dataFusedLinearInfluence_add_smul [Fintype J] (P₀ : Measure 𝒵) (ψ : I → Lp ℝ 2 P₀)
    (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) :
    dataFusedLinearInfluence P₀ (fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j) ξ η_eff = ψ := by
  ext i : 1; simp [dataFusedLinearInfluence]
/-- Zero-mean preservation for `dataFusedLinearInfluence P₀ φ ξ η_eff`. -/
theorem dataFusedLinearInfluence_mem_zeroMeanL2 [Fintype J] {P₀ : Measure 𝒵} [IsFiniteMeasure P₀]
    {φ : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀} (ξ : Matrix I J ℝ)
    (hφ : ∀ i, φ i ∈ zeroMeanL2 P₀) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀) (i : I) :
    dataFusedLinearInfluence P₀ φ ξ η_eff i ∈ zeroMeanL2 P₀ := by
  exact (zeroMeanL2 P₀).sub_mem (hφ i)
    ((zeroMeanL2 P₀).sum_mem fun j _ ↦ (zeroMeanL2 P₀).smul_mem (ξ i j) (hη j))
/-- Exact symmetric asymptotic covariance matrix of a data-fused RAL estimator with `φ` and `ξ`. -/
@[expose]
noncomputable def dataFusedRALCov [Fintype J] (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) : Matrix I I ℝ :=
  l2CovMatrix P₀ φ + ξ * l2CovMatrix P₀ η_eff * ξᵀ -
    ξ * l2InnerMatrix P₀ η_eff φ - l2InnerMatrix P₀ φ η_eff * ξᵀ + ρ⁻¹ • (ξ * S₁ * ξᵀ)
/-- Definitional unfolding of `dataFusedRALCov`. -/
lemma dataFusedRALCov_def [Fintype J] (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) :
    dataFusedRALCov P₀ φ η_eff S₁ ρ ξ =
      l2CovMatrix P₀ φ + ξ * l2CovMatrix P₀ η_eff * ξᵀ -
        ξ * l2InnerMatrix P₀ η_eff φ - l2InnerMatrix P₀ φ η_eff * ξᵀ + ρ⁻¹ • (ξ * S₁ * ξᵀ) := by rfl
/-- The paper's displayed asymptotic variance formula in Proposition 1 (`EFusion.tex:373`). -/
noncomputable def dataFusedRALCovPaperDisplay [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ)
    (ξ : Matrix I J ℝ) : Matrix I I ℝ :=
  l2CovMatrix P₀ φ + ξ * l2CovMatrix P₀ η_eff * ξᵀ -
    (2 : ℝ) • (ξ * l2InnerMatrix P₀ η_eff φ) + ρ⁻¹ • (ξ * S₁ * ξᵀ)
/-- Definitional unfolding of `dataFusedRALCovPaperDisplay`. -/
lemma dataFusedRALCovPaperDisplay_def [Fintype J] (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) :
    dataFusedRALCovPaperDisplay P₀ φ η_eff S₁ ρ ξ =
      l2CovMatrix P₀ φ + ξ * l2CovMatrix P₀ η_eff * ξᵀ -
        (2 : ℝ) • (ξ * l2InnerMatrix P₀ η_eff φ) + ρ⁻¹ • (ξ * S₁ * ξᵀ) := by rfl
/-- Linearity of `gradientOperator` on shifted tuples `i ↦ ψ i + ∑ j, ξ i j • η_eff j`. -/
theorem gradientOperator_add_smul_eq [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (T : Submodule ℝ (Lp ℝ 2 P₀)) (ψ : I → Lp ℝ 2 P₀) (ξ : Matrix I J ℝ)
    (η_eff : J → Lp ℝ 2 P₀) (g : T) :
    gradientOperator P₀ T (fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j) g =
      gradientOperator P₀ T ψ g + ξ.toEuclideanLin (gradientOperator P₀ T η_eff g) := by
  ext i; simp [gradientOperator_apply_apply, inner_add_left, sum_inner, inner_smul_left,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- `IsGradientAt` on `ψ + ξ η_eff` holds iff `IsDataFusedTangentGradient` holds. -/
theorem isGradientAt_add_smul_iff_isDataFusedTangentGradient [Fintype I] [Fintype J] [DecidableEq J]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {η_eff : J → Lp ℝ 2 P₀} {ψ : I → Lp ℝ 2 P₀} {ξ : Matrix I J ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀)
    (hψ : ∀ i, ψ i ∈ zeroMeanL2 P₀) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀) :
    IsGradientAt 𝒫₀ τ P₀ (fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j) ↔
      IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ ξ := by
  have hφ_zero : ∀ i, ψ i + ∑ j : J, ξ i j • η_eff j ∈ zeroMeanL2 P₀ := fun i ↦
    (zeroMeanL2 P₀).add_mem (hψ i)
      ((zeroMeanL2 P₀).sum_mem fun j _ ↦ (zeroMeanL2 P₀).smul_mem (ξ i j) (hη j))
  refine ⟨fun hgrad ↦ ⟨hτ, fun g ↦ ?_⟩, fun hreg ↦ ⟨hφ_zero, ?_⟩⟩
  · rw [← gradientOperator_add_smul_eq, hgrad.2.pathwiseDerivative_eq]
  · have hop : gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
        (fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j) = pathwiseDerivative 𝒫₀ τ P₀ := by
      ext g i
      have hi := congrArg (fun v : EuclideanSpace ℝ I ↦ v.ofLp i)
        (gradientOperator_add_smul_eq P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ξ η_eff g)
      have hj := congrArg (fun v : EuclideanSpace ℝ I ↦ v.ofLp i) (hreg.2 g)
      exact hi.trans hj
    rw [hop]; exact hτ.hasPathwiseDerivativeAt
/-- Dual form of `isGradientAt_add_smul_iff_isDataFusedTangentGradient` for
`dataFusedLinearInfluence`. -/
theorem isDataFusedTangentGradient_dataFusedLinearInfluence_iff_isGradientAt
    [Fintype I] [Fintype J] [DecidableEq J] {𝒫₀ : Set (Measure 𝒵)}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {η_eff : J → Lp ℝ 2 P₀} {φ : I → Lp ℝ 2 P₀} {ξ : Matrix I J ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀)
    (hφ : ∀ i, φ i ∈ zeroMeanL2 P₀) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀) :
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff (dataFusedLinearInfluence P₀ φ ξ η_eff) ξ ↔
      IsGradientAt 𝒫₀ τ P₀ φ := by
  have h_inv : (fun i ↦ dataFusedLinearInfluence P₀ φ ξ η_eff i +
      ∑ j : J, ξ i j • η_eff j) = φ := by ext i : 1; simp [dataFusedLinearInfluence]
  simpa only [h_inv] using (isGradientAt_add_smul_iff_isDataFusedTangentGradient (ξ := ξ) hτ
    (dataFusedLinearInfluence_mem_zeroMeanL2 ξ hφ hη) hη).symm
/-- Transpose symmetry of `l2InnerMatrix`: `(l2InnerMatrix P₀ u v)ᵀ = l2InnerMatrix P₀ v u`. -/
theorem l2InnerMatrix_transpose (P₀ : Measure 𝒵) (u : I → Lp ℝ 2 P₀) (v : J → Lp ℝ 2 P₀) :
    (l2InnerMatrix P₀ u v)ᵀ = l2InnerMatrix P₀ v u := by
  ext j i; simp [l2InnerMatrix_apply, real_inner_comm]
/-- Exact $L^2(P_0)$ covariance expansion of `dataFusedLinearInfluence P₀ φ ξ η_eff`. -/
theorem l2CovMatrix_dataFusedLinearInfluence_eq [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (ξ : Matrix I J ℝ) (η_eff : J → Lp ℝ 2 P₀) :
    l2CovMatrix P₀ (dataFusedLinearInfluence P₀ φ ξ η_eff) =
      l2CovMatrix P₀ φ + ξ * l2CovMatrix P₀ η_eff * ξᵀ -
        ξ * l2InnerMatrix P₀ η_eff φ - l2InnerMatrix P₀ φ η_eff * ξᵀ := by
  ext i₁ i₂
  simp only [l2CovMatrix_apply, dataFusedLinearInfluence_apply, inner_sub_left, inner_sub_right,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    l2InnerMatrix_apply, mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_sub_distrib]
  have h1 : (∑ x : J, ∑ x_1 : J, ξ i₂ x * (ξ i₁ x_1 * ⟪η_eff x_1, η_eff x⟫_ℝ)) =
      ∑ x : J, ∑ x_1 : J, ξ i₁ x_1 * ⟪η_eff x_1, η_eff x⟫_ℝ * ξ i₂ x :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : (∑ x : J, ξ i₂ x * ⟪φ i₁, η_eff x⟫_ℝ) = ∑ x : J, ⟪φ i₁, η_eff x⟫_ℝ * ξ i₂ x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [h1, h2]; ring
/-- **Proposition 1, Component 3 (Exact covariance decomposition)** into `dataFusedRALCov`. -/
theorem l2CovMatrix_dataFusedLinearInfluence [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) :
    l2CovMatrix P₀ (dataFusedLinearInfluence P₀ φ ξ η_eff) + ρ⁻¹ • (ξ * S₁ * ξᵀ) =
      dataFusedRALCov P₀ φ η_eff S₁ ρ ξ := by
  rw [dataFusedRALCov_def, l2CovMatrix_dataFusedLinearInfluence_eq]
/-- `dataFusedRALCov P₀ φ η_eff S₁ ρ ξ` is symmetric (`IsHermitian`) whenever `S₁` is symmetric. -/
theorem isHermitian_dataFusedRALCov [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) {S₁ : Matrix J J ℝ} (hS₁ : S₁.IsHermitian)
    (ρ : ℝ) (ξ : Matrix I J ℝ) : (dataFusedRALCov P₀ φ η_eff S₁ ρ ξ).IsHermitian := by
  rw [← l2CovMatrix_dataFusedLinearInfluence]; refine (isHermitian_l2CovMatrix P₀ _).add ?_
  ext i₁ i₂
  simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply, Matrix.mul_apply,
    Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ ?_
  have hsymm : S₁ j₂ j₁ = S₁ j₁ j₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS₁ j₁) j₂
  rw [hsymm]; ring
/-- `dataFusedRALCov P₀ φ η_eff S₁ ρ ξ` is positive semidefinite when `S₁.PosSemidef` and
`0 < ρ`. -/
theorem posSemidef_dataFusedRALCov [Finite I] [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) {S₁ : Matrix J J ℝ} (hS₁ : S₁.PosSemidef)
    {ρ : ℝ} (hρ : 0 < ρ) (ξ : Matrix I J ℝ) : (dataFusedRALCov P₀ φ η_eff S₁ ρ ξ).PosSemidef := by
  rw [← l2CovMatrix_dataFusedLinearInfluence]
  exact (posSemidef_l2CovMatrix P₀ _).add
    ((posSemidef_mul_mul_transpose hS₁ ξ).smul (inv_nonneg.mpr hρ.le))
/-- Exact difference between `dataFusedRALCov` and `dataFusedRALCovPaperDisplay`. -/
theorem dataFusedRALCov_sub_paperDisplay_eq [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) :
    dataFusedRALCov P₀ φ η_eff S₁ ρ ξ - dataFusedRALCovPaperDisplay P₀ φ η_eff S₁ ρ ξ =
      ξ * l2InnerMatrix P₀ η_eff φ - (ξ * l2InnerMatrix P₀ η_eff φ)ᵀ := by
  have htr : (ξ * l2InnerMatrix P₀ η_eff φ)ᵀ = l2InnerMatrix P₀ φ η_eff * ξᵀ := by
    rw [Matrix.transpose_mul, l2InnerMatrix_transpose]
  ext i₁ i₂; simp only [dataFusedRALCov_def, dataFusedRALCovPaperDisplay_def, htr, Matrix.sub_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
/-- **Proposition 1, Component 4a**: `dataFusedRALCov` equals `dataFusedRALCovPaperDisplay` iff
`ξ * l2InnerMatrix P₀ η_eff φ` is symmetric. -/
theorem dataFusedRALCov_eq_paperDisplay_iff [Fintype J] (P₀ : Measure 𝒵)
    (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) :
    dataFusedRALCov P₀ φ η_eff S₁ ρ ξ = dataFusedRALCovPaperDisplay P₀ φ η_eff S₁ ρ ξ ↔
      (ξ * l2InnerMatrix P₀ η_eff φ).IsSymm := by
  rw [← sub_eq_zero, dataFusedRALCov_sub_paperDisplay_eq, sub_eq_zero, Matrix.IsSymm, eq_comm]
/-- When `[Subsingleton I]` ($p = 1$), `dataFusedRALCov` equals `dataFusedRALCovPaperDisplay`. -/
theorem dataFusedRALCov_eq_paperDisplay_of_subsingleton [Subsingleton I] [Fintype J]
    (P₀ : Measure 𝒵) (φ : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀)
    (S₁ : Matrix J J ℝ) (ρ : ℝ) (ξ : Matrix I J ℝ) :
    dataFusedRALCov P₀ φ η_eff S₁ ρ ξ = dataFusedRALCovPaperDisplay P₀ φ η_eff S₁ ρ ξ := by
  rw [dataFusedRALCov_eq_paperDisplay_iff]
  ext i₁ i₂; rw [Subsingleton.elim i₁ i₂, Matrix.transpose_apply]
end Proposition1CovAndAlgebra

/-! ### 4. Plug-in Estimator (`EFusion.tex:382–391`) and Supplement Example S2 -/
section PlugInAndExample2
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵] [Fintype J] [DecidableEq J]
/-- The plug-in regression matrix $A = E(\phi_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)
\{E(\eta_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)\}^{-1}$ (`EFusion.tex:382`). -/
noncomputable def plugInGainMatrix (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) : Matrix I J ℝ :=
  l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹
/-- Definitional unfolding of `plugInGainMatrix`. -/
lemma plugInGainMatrix_def (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) :
    plugInGainMatrix P₀ φ_eff η_eff =
      l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹ := by rfl
/-- Asymptotic covariance matrix of $T_n^{\mathrm{eff}}(\tilde{\beta})$
(`EFusion.tex:382–383`). -/
noncomputable def plugInAsymptoticCov (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) : Matrix I I ℝ :=
  l2CovMatrix P₀ φ_eff +
    plugInGainMatrix P₀ φ_eff η_eff * (ρ⁻¹ • S₁ - l2CovMatrix P₀ η_eff) *
      (plugInGainMatrix P₀ φ_eff η_eff)ᵀ
/-- Definitional unfolding of `plugInAsymptoticCov`. -/
lemma plugInAsymptoticCov_def (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) :
    plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ =
      l2CovMatrix P₀ φ_eff +
        plugInGainMatrix P₀ φ_eff η_eff * (ρ⁻¹ • S₁ - l2CovMatrix P₀ η_eff) *
          (plugInGainMatrix P₀ φ_eff η_eff)ᵀ := by rfl
/-- The plug-in cross-term matrix $A E(\eta_{\mathrm{eff}}\phi_{\mathrm{eff}}^\T)$ is symmetric. -/
theorem isSymm_plugInGainMatrix_mul_l2InnerMatrix (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) :
    (plugInGainMatrix P₀ φ_eff η_eff * l2InnerMatrix P₀ η_eff φ_eff).IsSymm := by
  have hS : (l2CovMatrix P₀ η_eff)ᵀ = l2CovMatrix P₀ η_eff := l2InnerMatrix_transpose P₀ η_eff η_eff
  rw [Matrix.IsSymm, plugInGainMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, hS, l2InnerMatrix_transpose, l2InnerMatrix_transpose,
    Matrix.mul_assoc]
/-- Quadratic identity $A E(\eta_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T) A^\T =
A E(\eta_{\mathrm{eff}}\phi_{\mathrm{eff}}^\T)$ when `(l2CovMatrix P₀ η_eff).PosDef`. -/
theorem plugInGainMatrix_mul_l2CovMatrix_mul_transpose (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (hη : (l2CovMatrix P₀ η_eff).PosDef) :
    plugInGainMatrix P₀ φ_eff η_eff * l2CovMatrix P₀ η_eff *
        (plugInGainMatrix P₀ φ_eff η_eff)ᵀ =
      plugInGainMatrix P₀ φ_eff η_eff * l2InnerMatrix P₀ η_eff φ_eff := by
  have hS : (l2CovMatrix P₀ η_eff)ᵀ = l2CovMatrix P₀ η_eff := l2InnerMatrix_transpose P₀ η_eff η_eff
  have hinv : (l2CovMatrix P₀ η_eff)⁻¹ * l2CovMatrix P₀ η_eff = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hη.det_pos.ne')
  calc
    plugInGainMatrix P₀ φ_eff η_eff * l2CovMatrix P₀ η_eff *
        (plugInGainMatrix P₀ φ_eff η_eff)ᵀ
      = l2InnerMatrix P₀ φ_eff η_eff * ((l2CovMatrix P₀ η_eff)⁻¹ * l2CovMatrix P₀ η_eff) *
          ((l2CovMatrix P₀ η_eff)⁻¹ * l2InnerMatrix P₀ η_eff φ_eff) := by
        rw [plugInGainMatrix_def, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hS,
          l2InnerMatrix_transpose]; simp only [Matrix.mul_assoc]
    _ = plugInGainMatrix P₀ φ_eff η_eff * l2InnerMatrix P₀ η_eff φ_eff := by
        rw [hinv, Matrix.mul_one, ← Matrix.mul_assoc, plugInGainMatrix_def]
/-- **Derivation of the plug-in asymptotic variance (`EFusion.tex:382–383`)** from
`dataFusedRALCov`. -/
theorem dataFusedRALCov_plugIn_eq (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ) (hη : (l2CovMatrix P₀ η_eff).PosDef) :
    dataFusedRALCov P₀ φ_eff η_eff S₁ ρ (plugInGainMatrix P₀ φ_eff η_eff) =
      plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ := by
  have hAA := plugInGainMatrix_mul_l2CovMatrix_mul_transpose P₀ φ_eff η_eff hη
  have hsymm : l2InnerMatrix P₀ φ_eff η_eff * (plugInGainMatrix P₀ φ_eff η_eff)ᵀ =
      plugInGainMatrix P₀ φ_eff η_eff * l2InnerMatrix P₀ η_eff φ_eff := by
    calc
      l2InnerMatrix P₀ φ_eff η_eff * (plugInGainMatrix P₀ φ_eff η_eff)ᵀ =
          (plugInGainMatrix P₀ φ_eff η_eff * l2InnerMatrix P₀ η_eff φ_eff)ᵀ := by
        rw [Matrix.transpose_mul, l2InnerMatrix_transpose]
      _ = plugInGainMatrix P₀ φ_eff η_eff * l2InnerMatrix P₀ η_eff φ_eff :=
        isSymm_plugInGainMatrix_mul_l2InnerMatrix P₀ φ_eff η_eff
  rw [dataFusedRALCov_def, plugInAsymptoticCov_def, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_smul, Matrix.smul_mul, hsymm, ← hAA]; abel
/-- `dataFusedRALCovPaperDisplay` at `plugInGainMatrix` also equals `plugInAsymptoticCov`. -/
theorem dataFusedRALCovPaperDisplay_plugIn_eq (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (ρ : ℝ)
    (hη : (l2CovMatrix P₀ η_eff).PosDef) :
    dataFusedRALCovPaperDisplay P₀ φ_eff η_eff S₁ ρ (plugInGainMatrix P₀ φ_eff η_eff) =
      plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ := by
  rw [← (dataFusedRALCov_eq_paperDisplay_iff P₀ φ_eff η_eff S₁ ρ _).mpr
    (isSymm_plugInGainMatrix_mul_l2InnerMatrix P₀ φ_eff η_eff)]
  exact dataFusedRALCov_plugIn_eq P₀ φ_eff η_eff S₁ ρ hη
/-- **Implication 1 ($\rho \to +\infty$, `EFusion.tex:384–386`)**: convergence to the known-$\beta$
efficiency bound. -/
theorem tendsto_plugInAsymptoticCov_atTop (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) :
    Tendsto (fun ρ : ℝ ↦ plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ) atTop
      (𝓝 (l2CovMatrix P₀ φ_eff -
        plugInGainMatrix P₀ φ_eff η_eff * l2CovMatrix P₀ η_eff *
          (plugInGainMatrix P₀ φ_eff η_eff)ᵀ)) := by
  refine tendsto_pi_nhds.mpr fun i₁ ↦ tendsto_pi_nhds.mpr fun i₂ ↦ ?_
  let A := plugInGainMatrix P₀ φ_eff η_eff
  have h_eq (ρ : ℝ) : plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ i₁ i₂ =
      (l2CovMatrix P₀ φ_eff - A * l2CovMatrix P₀ η_eff * Aᵀ) i₁ i₂ +
        ρ⁻¹ * (A * S₁ * Aᵀ) i₁ i₂ := by
    have hm : plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ =
        (l2CovMatrix P₀ φ_eff - A * l2CovMatrix P₀ η_eff * Aᵀ) + ρ⁻¹ • (A * S₁ * Aᵀ) := by
      rw [plugInAsymptoticCov_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul]; abel
    rw [hm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [h_eq]
  simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.mul_const ((A * S₁ * Aᵀ) i₁ i₂))
/-- **Implication 2 ($\rho \to 0^+$, `EFusion.tex:387–388`)**: divergence to $+\infty$. -/
theorem tendsto_plugInAsymptoticCov_nhdsGT_zero (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (i : I)
    (hpos : 0 < (plugInGainMatrix P₀ φ_eff η_eff * S₁ *
      (plugInGainMatrix P₀ φ_eff η_eff)ᵀ) i i) :
    Tendsto (fun ρ : ℝ ↦ plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ i i) (𝓝[>] 0) atTop := by
  let A := plugInGainMatrix P₀ φ_eff η_eff
  have h_eq (ρ : ℝ) : plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ i i =
      (l2CovMatrix P₀ φ_eff - A * l2CovMatrix P₀ η_eff * Aᵀ) i i +
        ρ⁻¹ * (A * S₁ * Aᵀ) i i := by
    have hm : plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ =
        (l2CovMatrix P₀ φ_eff - A * l2CovMatrix P₀ η_eff * Aᵀ) + ρ⁻¹ • (A * S₁ * Aᵀ) := by
      rw [plugInAsymptoticCov_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
        Matrix.smul_mul]; abel
    rw [hm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp_rw [h_eq]
  exact tendsto_const_nhds.add_atTop (tendsto_inv_nhdsGT_zero.atTop_mul_const hpos)
/-- **Implication 3a (Efficiency paradox in Loewner order, `EFusion.tex:389–391`)**. -/
theorem posSemidef_plugInAsymptoticCov_sub_internal [Finite I] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) {S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hdiff : (ρ⁻¹ • S₁ - l2CovMatrix P₀ η_eff).PosSemidef) :
    (plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ - l2CovMatrix P₀ φ_eff).PosSemidef := by
  rw [plugInAsymptoticCov_def, add_sub_cancel_left]
  exact posSemidef_mul_mul_transpose hdiff (plugInGainMatrix P₀ φ_eff η_eff)
/-- **Implication 3b (Strict diagonal efficiency loss, `EFusion.tex:389–391`)**. -/
theorem exists_lt_plugInAsymptoticCov_diag_of_posDef (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) {S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hdiff : (ρ⁻¹ • S₁ - l2CovMatrix P₀ η_eff).PosDef)
    (hA : plugInGainMatrix P₀ φ_eff η_eff ≠ 0) :
    ∃ i : I, l2CovMatrix P₀ φ_eff i i < plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ i i := by
  set A := plugInGainMatrix P₀ φ_eff η_eff; set D := ρ⁻¹ • S₁ - l2CovMatrix P₀ η_eff
  have h_ex : ∃ i j, A i j ≠ 0 := by by_contra! h0; exact hA (Matrix.ext h0)
  obtain ⟨i, j, hij⟩ := h_ex; refine ⟨i, ?_⟩; let v : J → ℝ := fun k ↦ A i k
  have hv : v ≠ 0 := fun hv0 ↦ hij (congrFun hv0 j)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hdiff).2 hv
  have h_quad : star v ⬝ᵥ D.mulVec v = (A * D * Aᵀ) i i := by
    simp only [v, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
      star_trivial, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [plugInAsymptoticCov_def, Matrix.add_apply, lt_add_iff_pos_right, ← h_quad]; exact hpos
/-- **Implication 3c (Strict covariance inequality under the efficiency paradox,
`EFusion.tex:389`)**. -/
theorem plugInAsymptoticCov_ne_internal_of_posDef (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) {S₁ : Matrix J J ℝ} {ρ : ℝ}
    (hdiff : (ρ⁻¹ • S₁ - l2CovMatrix P₀ η_eff).PosDef)
    (hA : plugInGainMatrix P₀ φ_eff η_eff ≠ 0) :
    plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ ≠ l2CovMatrix P₀ φ_eff := by
  obtain ⟨i, hi⟩ := exists_lt_plugInAsymptoticCov_diag_of_posDef P₀ φ_eff η_eff hdiff hA
  intro heq; exact hi.ne' (congrFun (congrFun heq i) i)
/-- **Supplement Example S2** (`\label{semisupervised}`, `Supp-EFusion.tex:1152–1174`):
semi-supervised plug-in estimator. -/
noncomputable def semiSupervisedPlugInEstimator {n : ℕ} (Y X : Fin n → ℝ)
    (α_hat β_tilde : ℝ) : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - α_hat * (X i - β_tilde))
/-- Definitional unfolding of `semiSupervisedPlugInEstimator`. -/
lemma semiSupervisedPlugInEstimator_def {n : ℕ} (Y X : Fin n → ℝ) (α_hat β_tilde : ℝ) :
    semiSupervisedPlugInEstimator Y X α_hat β_tilde =
      (n : ℝ)⁻¹ * ∑ i : Fin n, (Y i - α_hat * (X i - β_tilde)) := by rfl
/-- Sample-mean decomposition of `semiSupervisedPlugInEstimator` when `n ≠ 0`. -/
theorem semiSupervisedPlugInEstimator_eq_mean_sub {n : ℕ} (hn : n ≠ 0) (Y X : Fin n → ℝ)
    (α_hat β_tilde : ℝ) :
    semiSupervisedPlugInEstimator Y X α_hat β_tilde =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Y i - α_hat * ((n : ℝ)⁻¹ * ∑ i : Fin n, X i - β_tilde) := by
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rw [semiSupervisedPlugInEstimator_def]
  simp only [sub_eq_add_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hnR]
/-- **Supplement Example S2** (`\label{semisupervised}`, `Supp-EFusion.tex:1159–1160`):
semi-supervised plug-in asymptotic variance. -/
noncomputable def semiSupervisedPlugInVar (varY varX covXY ρ : ℝ) : ℝ :=
  varY - (1 - 1 / ρ) * covXY ^ 2 * varX⁻¹
/-- Definitional unfolding of `semiSupervisedPlugInVar`. -/
lemma semiSupervisedPlugInVar_def (varY varX covXY ρ : ℝ) :
    semiSupervisedPlugInVar varY varX covXY ρ = varY - (1 - 1 / ρ) * covXY ^ 2 * varX⁻¹ := by rfl
/-- **Supplement Example S2 variance specialization** (`\label{semisupervised}`,
`Supp-EFusion.tex:1152–1174`) of `plugInAsymptoticCov` for $I = J = \mathrm{Unit}$. -/
theorem plugInAsymptoticCov_unit_eq_semiSupervisedPlugInVar (P₀ : Measure 𝒵)
    (φ_eff η_eff : Unit → Lp ℝ 2 P₀) (S₁ : Matrix Unit Unit ℝ)
    (varY varX covXY ρ : ℝ) (hvarY : l2CovMatrix P₀ φ_eff () () = varY)
    (hvarX : l2CovMatrix P₀ η_eff () () = varX)
    (hcovXY : l2InnerMatrix P₀ φ_eff η_eff () () = covXY)
    (hS₁ : S₁ () () = varX) (hvarX_ne : varX ≠ 0) :
    plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ () () =
      semiSupervisedPlugInVar varY varX covXY ρ := by
  have hinv : (l2CovMatrix P₀ η_eff)⁻¹ () () = varX⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_unique, PUnit.default_eq_unit, hvarX,
      Matrix.adjugate_subsingleton, Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv]
  simp only [plugInAsymptoticCov_def, plugInGainMatrix_def, semiSupervisedPlugInVar_def,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Fintype.sum_unique, smul_eq_mul, hvarY, hvarX, hcovXY, hS₁, hinv, one_div]
  field_simp [hvarX_ne]; ring
/-- **Supplement Example S2 efficiency paradox threshold** (`\label{semisupervised}`,
`Supp-EFusion.tex:1161`): `varY < semiSupervisedPlugInVar` iff `ρ < 1 ∧ covXY ≠ 0`. -/
theorem lt_semiSupervisedPlugInVar_iff {varY varX covXY ρ : ℝ}
    (hvarX : 0 < varX) (hρ : 0 < ρ) :
    varY < semiSupervisedPlugInVar varY varX covXY ρ ↔ ρ < 1 ∧ covXY ≠ 0 := by
  rw [semiSupervisedPlugInVar_def]
  have h_rewrite : varY - (1 - 1 / ρ) * covXY ^ 2 * varX⁻¹ =
      varY + (1 / ρ - 1) * (covXY ^ 2 * varX⁻¹) := by ring
  rw [h_rewrite, lt_add_iff_pos_right]
  have h_one_div : 0 < 1 / ρ - 1 ↔ ρ < 1 := by rw [sub_pos, lt_div_iff₀ hρ, one_mul]
  refine ⟨fun hpos ↦ ?_, fun ⟨hρ1, hcov⟩ ↦
    mul_pos (h_one_div.mpr hρ1) (mul_pos (sq_pos_of_ne_zero hcov) (inv_pos.mpr hvarX))⟩
  have h_cov_ne : covXY ≠ 0 := fun h0 ↦ by simp [h0] at hpos
  have h_fac_pos : 0 < covXY ^ 2 * varX⁻¹ :=
    mul_pos (sq_pos_of_ne_zero h_cov_ne) (inv_pos.mpr hvarX)
  exact ⟨h_one_div.mp ((mul_pos_iff_of_pos_right h_fac_pos).mp hpos), h_cov_ne⟩
/-- For $L^2(P_0)$ observables `f₁, f₂ : 𝒵 → ℝ`, the inner product of their zero-mean orthogonal
projections equals `cov[f₁, f₂; P₀]`. -/
theorem inner_starProjection_zeroMeanL2_eq_covariance {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {f₁ f₂ : 𝒵 → ℝ} (hf₁ : MemLp f₁ 2 P₀) (hf₂ : MemLp f₂ 2 P₀) :
    ⟪(zeroMeanL2 P₀).starProjection (hf₁.toLp f₁),
        (zeroMeanL2 P₀).starProjection (hf₂.toLp f₂)⟫_ℝ = cov[f₁, f₂; P₀] := by
  let μ₁ := ∫ x, f₁ x ∂P₀
  let μ₂ := ∫ x, f₂ x ∂P₀
  have hm₁ : ∫ x, (hf₁.toLp f₁) x ∂P₀ = μ₁ := integral_congr_ae hf₁.coeFn_toLp
  have hm₂ : ∫ x, (hf₂.toLp f₂) x ∂P₀ = μ₂ := integral_congr_ae hf₂.coeFn_toLp
  let c₁ : Lp ℝ 2 P₀ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top P₀ Set.univ) (1 : ℝ)
  have hc₁ : (c₁ : 𝒵 → ℝ) =ᵐ[P₀] fun _ ↦ (1 : ℝ) :=
    (indicatorConstLp_coeFn).trans (ae_of_all _ fun _ ↦ by simp)
  have hp₁ : ((zeroMeanL2 P₀).starProjection (hf₁.toLp f₁) : 𝒵 → ℝ) =ᵐ[P₀]
      fun z ↦ f₁ z - μ₁ := by
    rw [starProjection_zeroMeanL2_apply, hm₁]
    change (((hf₁.toLp f₁ - μ₁ • c₁ : Lp ℝ 2 P₀) : 𝒵 → ℝ)) =ᵐ[P₀] fun z ↦ f₁ z - μ₁
    filter_upwards [Lp.coeFn_sub (hf₁.toLp f₁) (μ₁ • c₁), Lp.coeFn_smul μ₁ c₁,
      hf₁.coeFn_toLp, hc₁] with z hz1 hz2 hz3 hz4
    rw [hz1, Pi.sub_apply, hz2, Pi.smul_apply, smul_eq_mul, hz3, hz4, mul_one]
  have hp₂ : ((zeroMeanL2 P₀).starProjection (hf₂.toLp f₂) : 𝒵 → ℝ) =ᵐ[P₀]
      fun z ↦ f₂ z - μ₂ := by
    rw [starProjection_zeroMeanL2_apply, hm₂]
    change (((hf₂.toLp f₂ - μ₂ • c₁ : Lp ℝ 2 P₀) : 𝒵 → ℝ)) =ᵐ[P₀] fun z ↦ f₂ z - μ₂
    filter_upwards [Lp.coeFn_sub (hf₂.toLp f₂) (μ₂ • c₁), Lp.coeFn_smul μ₂ c₁,
      hf₂.coeFn_toLp, hc₁] with z hz1 hz2 hz3 hz4
    rw [hz1, Pi.sub_apply, hz2, Pi.smul_apply, smul_eq_mul, hz3, hz4, mul_one]
  rw [L2.inner_def]
  have hint_eq : (fun z ↦ ⟪((zeroMeanL2 P₀).starProjection (hf₁.toLp f₁)) z,
        ((zeroMeanL2 P₀).starProjection (hf₂.toLp f₂)) z⟫_ℝ) =ᵐ[P₀]
      fun z ↦ f₁ z * f₂ z - μ₁ * f₂ z - f₁ z * μ₂ + μ₁ * μ₂ := by
    filter_upwards [hp₁, hp₂] with z h1 h2
    rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring
  rw [integral_congr_ae hint_eq]
  have hf₁_int : Integrable f₁ P₀ := hf₁.integrable one_le_two
  have hf₂_int : Integrable f₂ P₀ := hf₂.integrable one_le_two
  have hprod_int : Integrable (fun z ↦ f₁ z * f₂ z) P₀ := hf₁.integrable_mul hf₂
  have h1_int : Integrable (fun z ↦ f₁ z * f₂ z - μ₁ * f₂ z) P₀ :=
    hprod_int.sub (hf₂_int.const_mul μ₁)
  have hsub_int : Integrable (fun z ↦ f₁ z * f₂ z - μ₁ * f₂ z - f₁ z * μ₂) P₀ :=
    h1_int.sub (hf₁_int.mul_const μ₂)
  have hI0 : ∫ z, (f₁ z * f₂ z - μ₁ * f₂ z - f₁ z * μ₂ + μ₁ * μ₂) ∂P₀ =
      (∫ z, (f₁ z * f₂ z - μ₁ * f₂ z - f₁ z * μ₂) ∂P₀) + ∫ _ : 𝒵, μ₁ * μ₂ ∂P₀ :=
    integral_add hsub_int (integrable_const (μ₁ * μ₂))
  have hI1 : ∫ z, (f₁ z * f₂ z - μ₁ * f₂ z - f₁ z * μ₂) ∂P₀ =
      (∫ z, (f₁ z * f₂ z - μ₁ * f₂ z) ∂P₀) - ∫ z, f₁ z * μ₂ ∂P₀ :=
    integral_sub h1_int (hf₁_int.mul_const μ₂)
  have hI2 : ∫ z, (f₁ z * f₂ z - μ₁ * f₂ z) ∂P₀ =
      (∫ z, f₁ z * f₂ z ∂P₀) - ∫ z, μ₁ * f₂ z ∂P₀ :=
    integral_sub hprod_int (hf₂_int.const_mul μ₁)
  rw [hI0, hI1, hI2, integral_const_mul, integral_mul_const, integral_const,
    measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, covariance_eq_sub hf₁ hf₂]
  change (∫ z, f₁ z * f₂ z ∂P₀ - μ₁ * μ₂ - μ₁ * μ₂ + μ₁ * μ₂) =
    ∫ z, f₁ z * f₂ z ∂P₀ - μ₁ * μ₂
  ring
/-- For an $L^2(P_0)$ observable `f : 𝒵 → ℝ`, `‖(zeroMeanL2 P₀).starProjection (hf.toLp f)‖^2 =
Var[f; P₀]`. -/
theorem inner_starProjection_zeroMeanL2_self_eq_variance {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {f : 𝒵 → ℝ} (hf : MemLp f 2 P₀) :
    ⟪(zeroMeanL2 P₀).starProjection (hf.toLp f),
        (zeroMeanL2 P₀).starProjection (hf.toLp f)⟫_ℝ = Var[f; P₀] := by
  rw [inner_starProjection_zeroMeanL2_eq_covariance hf hf, covariance_eq_sub hf hf,
    variance_eq_sub hf]
  simp only [Pi.mul_apply, Pi.pow_apply, sq]
/-- **Supplement Example S2 variance specialization** (`\label{semisupervised}`,
`Supp-EFusion.tex:1152–1174`) of `plugInAsymptoticCov` for `Fin 1`. -/
theorem plugInAsymptoticCov_fin1_eq_semiSupervisedPlugInVar (P₀ : Measure 𝒵)
    (φ_eff η_eff : Fin 1 → Lp ℝ 2 P₀) (S₁ : Matrix (Fin 1) (Fin 1) ℝ)
    (varY varX covXY ρ : ℝ) (hvarY : l2CovMatrix P₀ φ_eff 0 0 = varY)
    (hvarX : l2CovMatrix P₀ η_eff 0 0 = varX)
    (hcovXY : l2InnerMatrix P₀ φ_eff η_eff 0 0 = covXY)
    (hS₁ : S₁ 0 0 = varX) (hvarX_ne : varX ≠ 0) :
    plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ 0 0 =
      semiSupervisedPlugInVar varY varX covXY ρ := by
  have hinv : (l2CovMatrix P₀ η_eff)⁻¹ 0 0 = varX⁻¹ := by
    rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one, hvarX, Matrix.adjugate_fin_one,
      Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv]
  simp only [plugInAsymptoticCov_def, plugInGainMatrix_def, semiSupervisedPlugInVar_def,
    Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, Fintype.sum_unique, Fin.default_eq_zero, smul_eq_mul, hvarY, hvarX,
    hcovXY, hS₁, hinv, one_div]
  field_simp [hvarX_ne]; ring
/-- **Supplement Example S2 ($L^2(P_0)$ link,
`Supp-EFusion.tex:1152–1174`)**: for bounded measurable `(X, Y)` on `𝒵` with external marginal
`P₁ = P₀.map X`, the canonical gradients `(φ_eff, η_eff)` of `(E[Y], E[X])` satisfy
`IsUnbiasedSummary` and yield `plugInAsymptoticCov = semiSupervisedPlugInVar` in terms of
`Var[Y; P₀]`, `Var[X; P₀]`, `cov[X, Y; P₀]`. -/
theorem plugInAsymptoticCov_semiSupervised_eq_semiSupervisedPlugInVar {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {X Y : 𝒵 → ℝ} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_bdd : ∃ C, ∀ z, |X z| ≤ C) (hY_bdd : ∃ C, ∀ z, |Y z| ≤ C)
    (hvarX : Var[X; P₀] ≠ 0) (ρ : ℝ) :
    let hX_lp : MemLp X 2 P₀ := let ⟨C, hC⟩ := hX_bdd; MemLp.of_bound
      hX_meas.aestronglyMeasurable C (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
    let hY_lp : MemLp Y 2 P₀ := let ⟨C, hC⟩ := hY_bdd; MemLp.of_bound
      hY_meas.aestronglyMeasurable C (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hC z)
    let φ_eff : Fin 1 → Lp ℝ 2 P₀ := fun _ ↦ (zeroMeanL2 P₀).starProjection (hY_lp.toLp Y)
    let η_eff : Fin 1 → Lp ℝ 2 P₀ := fun _ ↦ (zeroMeanL2 P₀).starProjection (hX_lp.toLp X)
    let S₁ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![Var[X; P₀]]]
    IsCanonicalGradientAt (probMeasureModel 𝒵) (meanFunctional1 Y) P₀ φ_eff ∧
      IsCanonicalGradientAt (probMeasureModel 𝒵) (meanFunctional1 X) P₀ η_eff ∧
      IsUnbiasedSummary (meanFunctional1 X) (meanFunctional1 id) P₀ (P₀.map X) ∧
      plugInAsymptoticCov P₀ φ_eff η_eff S₁ ρ 0 0 =
        semiSupervisedPlugInVar (Var[Y; P₀]) (Var[X; P₀]) (cov[X, Y; P₀]) ρ := by
  intro hX_lp hY_lp φ_eff η_eff S₁
  have hτ_can : IsCanonicalGradientAt (probMeasureModel 𝒵) (meanFunctional1 Y) P₀ φ_eff :=
    isCanonicalGradientAt_meanFunctional1 hY_meas hY_bdd hY_lp
  have hβ_can : IsCanonicalGradientAt (probMeasureModel 𝒵) (meanFunctional1 X) P₀ η_eff :=
    isCanonicalGradientAt_meanFunctional1 hX_meas hX_bdd hX_lp
  have hunb : IsUnbiasedSummary (meanFunctional1 X) (meanFunctional1 id) P₀ (P₀.map X) := by
    ext i; simp only [meanFunctional1_apply]
    exact (integral_map hX_meas.aemeasurable aestronglyMeasurable_id).symm
  refine ⟨hτ_can, hβ_can, hunb, plugInAsymptoticCov_fin1_eq_semiSupervisedPlugInVar P₀ φ_eff η_eff
    S₁ (Var[Y; P₀]) (Var[X; P₀]) (cov[X, Y; P₀]) ρ ?_ ?_ ?_ rfl hvarX⟩
  · simpa only [l2CovMatrix_apply] using inner_starProjection_zeroMeanL2_self_eq_variance hY_lp
  · simpa only [l2CovMatrix_apply] using inner_starProjection_zeroMeanL2_self_eq_variance hX_lp
  · simpa only [l2InnerMatrix_apply, covariance_comm] using
      inner_starProjection_zeroMeanL2_eq_covariance hY_lp hX_lp
end PlugInAndExample2

/-! ### 5. Shared Core Fusion Matrices and Data-Fused Efficient Estimator for Sections 3.2–3.3 -/
section SharedCoreFusion
variable {I J : Type*} [Fintype J] [DecidableEq J]
/-- Optimal fusion gain matrix $M = \Sigma_{\tau\beta}(\Sigma_1/\rho + \Sigma_{\beta\beta})^{-1}$
in Theorem 1 (`\label{convolution}`, `EFusion.tex:439`). -/
@[expose]
noncomputable def fusionGainMatrix (S_τβ : Matrix I J ℝ) (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) :
    Matrix I J ℝ := S_τβ * (ρ⁻¹ • S₁ + S_ββ)⁻¹
/-- Definitional unfolding of `fusionGainMatrix`. -/
lemma fusionGainMatrix_def (S_τβ : Matrix I J ℝ) (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) :
    fusionGainMatrix S_τβ S_ββ S₁ ρ = S_τβ * (ρ⁻¹ • S₁ + S_ββ)⁻¹ := by rfl
/-- Entrywise evaluation of `fusionGainMatrix`. -/
@[grind =]
theorem fusionGainMatrix_apply (S_τβ : Matrix I J ℝ) (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ)
    (i : I) (j : J) :
    fusionGainMatrix S_τβ S_ββ S₁ ρ i j =
      ∑ k : J, S_τβ i k * (ρ⁻¹ • S₁ + S_ββ)⁻¹ k j := by rfl
/-- Semiparametric data-fused efficiency bound matrix $B$ in Equation (2)
(`\label{efficiency bound}`, `EFusion.tex:455–459`). -/
@[expose]
noncomputable def dataFusedEfficiencyBound (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) : Matrix I I ℝ :=
  S_ττ - S_τβ * (ρ⁻¹ • S₁ + S_ββ)⁻¹ * S_τβᵀ
/-- Definitional unfolding of `dataFusedEfficiencyBound`. -/
lemma dataFusedEfficiencyBound_def (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) :
    dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ =
      S_ττ - S_τβ * (ρ⁻¹ • S₁ + S_ββ)⁻¹ * S_τβᵀ := by rfl
/-- Factorization of `dataFusedEfficiencyBound` through `fusionGainMatrix`. -/
theorem dataFusedEfficiencyBound_eq_sub_fusionGainMatrix_mul (S_ττ : Matrix I I ℝ)
    (S_τβ : Matrix I J ℝ) (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) :
    dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ =
      S_ττ - fusionGainMatrix S_τβ S_ββ S₁ ρ * S_τβᵀ := by rfl
/-- Entrywise evaluation of `dataFusedEfficiencyBound`. -/
@[grind =]
theorem dataFusedEfficiencyBound_apply (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    (S_ββ S₁ : Matrix J J ℝ) (ρ : ℝ) (i₁ i₂ : I) :
    dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ i₁ i₂ =
      S_ττ i₁ i₂ - (S_τβ * (ρ⁻¹ • S₁ + S_ββ)⁻¹ * S_τβᵀ) i₁ i₂ := by rfl
/-- Data-fused semiparametric efficient estimator $\hat{\tau}_{\mathrm{eff}}$ in Equation (5)
(`\label{efficient}`, `EFusion.tex:544–549`). -/
@[expose]
noncomputable def dataFusedEfficientEstimator (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ J) (S_τβ_hat : Matrix I J ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) : EuclideanSpace ℝ I :=
  τ_int - (fusionGainMatrix S_τβ_hat S_ββ_hat S₁_hat ρ).toEuclideanLin (β_int - β_tilde)
/-- Definitional unfolding of `dataFusedEfficientEstimator`. -/
lemma dataFusedEfficientEstimator_def (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ J) (S_τβ_hat : Matrix I J ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) :
    dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      τ_int - (fusionGainMatrix S_τβ_hat S_ββ_hat S₁_hat ρ).toEuclideanLin (β_int - β_tilde) := by
  rfl
/-- Coordinate evaluation of `dataFusedEfficientEstimator`. -/
@[simp, grind =]
theorem dataFusedEfficientEstimator_apply (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ J) (S_τβ_hat : Matrix I J ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (i : I) :
    (dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ).ofLp i =
      τ_int.ofLp i -
        ∑ j : J, fusionGainMatrix S_τβ_hat S_ββ_hat S₁_hat ρ i j *
          (β_int.ofLp j - β_tilde.ofLp j) := by
  simp [dataFusedEfficientEstimator, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
end SharedCoreFusion
end Papers.arxiv_2210_00200
