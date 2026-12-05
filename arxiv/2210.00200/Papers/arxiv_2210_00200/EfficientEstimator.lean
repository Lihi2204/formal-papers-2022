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

public import Papers.arxiv_2210_00200.EfficientEstimatorCore

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2210_00200.FusedCharacterization
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Section 3.3: Semiparametric Data-Fused Efficient Estimation (`arXiv:2210.00200v7`)

Formalizes Theorem 5 (`\label{efficient estimator}`, `EFusion.tex` lines 552–555): asymptotic
linear expansion, asymptotic normality, and Theorem 2 efficiency-bound attainment for
`dataFusedEfficientEstimator`.
-/

public section
open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal
namespace Papers.arxiv_2210_00200
section Theorem3EfficientEstimator
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙn : (n : ℕ) → Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵} {P₁ : Measure 𝒲}
  {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
  {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {φ φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
  {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
  {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
  {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S_τβ : Matrix I J ℝ}
  {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
  {S_ββ S₁ Ω_work : Matrix J J ℝ}
/-- Difference CLT $\sqrt{n}(\hat{\beta}_{\mathrm{eff}}^{\mathrm{int}} - \beta_0(P_0)) -
\sqrt{n}(\tilde{\beta} - \beta_{\mathrm{ext}}) \xrightarrow{d}
N(0, \Sigma_{\beta\beta} + \rho^{-1}\Sigma_1)$. -/
theorem tendstoInDistribution_sqrt_n_beta_int_sub_beta_tilde [Fintype J] [DecidableEq J]
    [IsProbabilityMeasure P₀] {β_ext : EuclideanSpace ℝ J}
    (hAssump1 : ExternalSummaryAssumption m ρ β_ext S₁ ℙn β_tilde S₁_hat)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (β_int n ω - β₀ P₀) - √(n : ℝ) • (β_tilde n ω - β_ext))
      atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ η_eff + ρ⁻¹ • S₁)) := by
  have hH :=
    tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence hZ_indep hZ_meas hZ_ident hη_mem
  have hU := tendstoInDistribution_sqrt_n_externalSummary hAssump1 hβ_meas
  have hInd (n : ℕ) : IndepFun (fun ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)
      (fun ω ↦ √(n : ℝ) • (β_tilde n ω - β_ext)) (ℙn n) :=
    (hZ_indep_ext n).comp (measurable_dataFusedEmpiricalInfluence n η_eff)
      ((continuous_const_smul √(n : ℝ)).measurable.comp
        ((continuous_id.sub (continuous_const (y := β_ext))).measurable))
  have hcomb := tendstoInDistribution_matrix_add_of_indepFun (posSemidef_l2CovMatrix P₀ η_eff)
    (hAssump1.posSemidef.smul (inv_nonneg.mpr hAssump1.rho_pos.le)) (1 : Matrix J J ℝ)
    (-(1 : Matrix J J ℝ)) hH hU hInd
  have hcov : (1 : Matrix J J ℝ) * l2CovMatrix P₀ η_eff * (1 : Matrix J J ℝ)ᵀ +
      -(1 : Matrix J J ℝ) * (ρ⁻¹ • S₁) * (-(1 : Matrix J J ℝ))ᵀ =
      l2CovMatrix P₀ η_eff + ρ⁻¹ • S₁ := by
    simp only [Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_neg,
      Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  have hcomb' : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff -
        √(n : ℝ) • (β_tilde n ω - β_ext))
      atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ η_eff + ρ⁻¹ • S₁)) := by
    rw [hcov, map_zero, map_zero, add_zero] at hcomb
    refine hcomb.congr' (fun n ↦ (hH.forall_aemeasurable n).sub (hU.forall_aemeasurable n))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, map_neg, Matrix.toLpLin_one,
      LinearMap.neg_apply, LinearMap.id_coe, id_eq, ← sub_eq_add_neg]
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hcomb'
    (fun n ↦ (((hβ_int_meas n).sub_const (β₀ P₀)).const_smul √(n : ℝ)).sub
      (((hβ_meas n).sub_const β_ext).const_smul √(n : ℝ))) fun ε hε ↦ ?_
  refine (h_β_lin ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← smul_sub]
/-- Under unbiasedness (`IsUnbiasedSummary β₀ β₁ P₀ P₁`),
$\sqrt{n}(\hat{\beta}_{\mathrm{eff}}^{\mathrm{int}} - \tilde{\beta}) \xrightarrow{d}
N(0, \Sigma_{\beta\beta} + \rho^{-1}\Sigma_1)$. -/
theorem tendstoInDistribution_sqrt_n_beta_int_sub_beta_tilde_of_isUnbiasedSummary
    [Fintype J] [DecidableEq J] [IsProbabilityMeasure P₀]
    (hAssump1 : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hAssump2 : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (β_int n ω - β_tilde n ω))
      atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ η_eff + ρ⁻¹ • S₁)) := by
  have h := tendstoInDistribution_sqrt_n_beta_int_sub_beta_tilde hAssump1 hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  rw [(isUnbiasedSummary_iff.mp hAssump2).symm] at h
  refine h.congr' (fun n ↦ ((hβ_int_meas n).sub (hβ_meas n)).const_smul √(n : ℝ))
    (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [← smul_sub, sub_sub_sub_cancel_right]
/-- Asymptotic linear expansion of $\hat{\tau}_{\mathrm{eff}}$ (Theorem 5 proof,
`EFusion.tex:552–555`, `Supp-EFusion.tex:472–480`). -/
theorem tendsto_measureReal_dataFusedEfficientEstimator_linear_expansion [Fintype I] [Fintype J]
    [DecidableEq J] [IsProbabilityMeasure P₀]
    (hAssump1 : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hAssump2 : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (hM_meas : ∀ n, AEMeasurable
      (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n))
    (hM_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ i j -
        fusionGainMatrix S_τβ S_ββ S₁ ρ i j|}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀ - (dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff -
          (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin
            (dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)) -
        (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin (β_tilde n ω - β₀ P₀))‖})
      atTop (𝓝 0) := by
  have h_diff_dist := tendstoInDistribution_sqrt_n_beta_int_sub_beta_tilde hAssump1 hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  rw [(isUnbiasedSummary_iff.mp hAssump2).symm] at h_diff_dist
  set M := fusionGainMatrix S_τβ S_ββ S₁ ρ
  let ML : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I := M.toEuclideanLin.toContinuousLinearMap
  have h1 := h_τ_lin (ε / 3) (by positivity); have hC_pos : 0 < ‖ML‖ + 1 := by positivity
  have h2 := h_β_lin (ε / (3 * (‖ML‖ + 1))) (by positivity)
  have h3 := tendsto_measureReal_sub_toEuclideanLin_of_tendsto_entrywise h_diff_dist hM_meas
    hM_prob (ε := ε / 3) (by positivity)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using (h1.add h2).add h3)
  refine (measureReal_mono fun ω hω ↦ ?_).trans ((measureReal_union_le _ _).trans (add_le_add
    (measureReal_union_le _ _) le_rfl))
  simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hlt
  set τ_hat := dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
    (S_ββ_hat n ω) (S₁_hat n ω) ρ
  set M_hat := fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ
  set Φ := dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff
  set Η := dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff
  set R₁ := √(n : ℝ) • (τ_int n ω - τ P₀ - Φ)
  set R₂ := √(n : ℝ) • (β_int n ω - β₀ P₀ - Η)
  set R₃ := (M_hat - M).toEuclideanLin
    (√(n : ℝ) • (β_int n ω - β₀ P₀) - √(n : ℝ) • (β_tilde n ω - β₀ P₀))
  have h_ident : √(n : ℝ) • (τ_hat - τ P₀ - (Φ - M.toEuclideanLin Η) -
      M.toEuclideanLin (β_tilde n ω - β₀ P₀)) = R₁ - M.toEuclideanLin R₂ - R₃ := by
    dsimp only [τ_hat, M_hat, R₁, R₂, R₃]
    rw [← smul_sub (√(n : ℝ)) (β_int n ω - β₀ P₀) (β_tilde n ω - β₀ P₀), LinearMap.map_smul,
      LinearMap.map_smul, ← smul_sub, ← smul_sub]
    congr 1; rw [dataFusedEfficientEstimator_sub_eq _ _ _ _ (β₀ P₀) _ S_τβ _ _ S_ββ S₁,
      LinearMap.map_sub M.toEuclideanLin (β_int n ω - β₀ P₀)]; abel
  have h_eq_c : (‖ML‖ + 1) * (ε / (3 * (‖ML‖ + 1))) = ε / 3 := by field_simp [hC_pos.ne']
  have hM_R₂ : ‖M.toEuclideanLin R₂‖ < ε / 3 := (ML.le_opNorm R₂).trans_lt
    (by nlinarith [norm_nonneg R₂, mul_lt_mul_of_pos_left hlt.1.2 hC_pos])
  rw [h_ident] at hω
  linarith [hω, (norm_sub_le (R₁ - M.toEuclideanLin R₂) R₃).trans
    (add_le_add (norm_sub_le _ _) le_rfl), hlt.1.1, hM_R₂, hlt.2]
/-- **Theorem 5 (`\label{efficient estimator}`, `EFusion.tex:552–555`,
`Supp-EFusion.tex:472–480`)**:
$\sqrt{n}(\hat{\tau}_{\mathrm{eff}, n} - \tau(P_0)) \xrightarrow{d} N(0, B)$. -/
theorem tendstoInDistribution_dataFusedEfficientEstimator [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] [IsProbabilityMeasure P₀]
    (hAssump1 : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hAssump2 : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    (hM_meas : ∀ n, AEMeasurable
      (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n))
    (h_eff_meas : ∀ n, AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω)
      (β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  set M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
  let ψ := dataFusedLinearInfluence P₀ φ_eff M η_eff
  have hPD := posDef_inv_smul_add_of_posSemidef_of_posDef hAssump1.rho_pos hAssump1.posSemidef
    hS_ββ_pos
  have hM_prob := fun i j {ε : ℝ} (hε : 0 < ε) ↦ tendsto_measureReal_fusionGainMatrix_sub_ge hPD
    h_τβ_prob h_ββ_prob (fun j₁ j₂ _ hδ ↦ hAssump1.tendsto_cov_est j₁ j₂ hδ) i j hε
  have h_lin_raw := tendstoInDistribution_dataFusedLinear_of_indep hZ_indep hZ_meas hZ_ident
    hZ_indep_ext hAssump1 hAssump2 hβ_meas (dataFusedLinearInfluence_mem_zeroMeanL2 M hφ_mem hη_mem)
    M
  rw [l2CovMatrix_dataFusedLinearInfluence,
    dataFusedRALCov_fusionGainMatrix_eq_dataFusedEfficiencyBound P₀ φ_eff η_eff hPD] at h_lin_raw
  have h_lin_meas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) •
      ((dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff -
          M.toEuclideanLin (dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)) +
        M.toEuclideanLin (β_tilde n ω - β₀ P₀))) (ℙn n) := by
    have hZ_n : AEMeasurable (Z n) (ℙn n) := aemeasurable_pi_iff.mpr (hZ_meas n)
    have hφ_m : AEMeasurable (fun ω ↦ dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff) (ℙn n) :=
      (measurable_dataFusedEmpiricalInfluence_raw n φ_eff).comp_aemeasurable hZ_n
    have hη_m : AEMeasurable (fun ω ↦ dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff) (ℙn n) :=
      (measurable_dataFusedEmpiricalInfluence_raw n η_eff).comp_aemeasurable hZ_n
    exact ((hφ_m.sub (M.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      hη_m)).add (M.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp_aemeasurable
      ((hβ_meas n).sub_const (β₀ P₀)))).const_smul √(n : ℝ)
  have h_lin_ae : ∀ᶠ (n : ℕ) in atTop,
      (fun ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ +
        M.toEuclideanLin (√(n : ℝ) • (β_tilde n ω - β₀ P₀))) =ᵐ[ℙn n]
      fun ω ↦ √(n : ℝ) • ((dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff -
          M.toEuclideanLin (dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)) +
        M.toEuclideanLin (β_tilde n ω - β₀ P₀)) := by
    refine Eventually.of_forall fun n ↦ ?_
    filter_upwards [dataFusedEmpiricalInfluence_dataFusedLinearInfluence_ae hZ_meas hZ_ident
      φ_eff M η_eff n] with ω hω
    rw [hω, LinearMap.map_smul, ← smul_add]
  have h_lin_clt := h_lin_raw.congr' h_lin_meas h_lin_ae EventuallyEq.rfl
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_lin_clt
    (fun n ↦ ((h_eff_meas n).sub_const (τ P₀)).const_smul √(n : ℝ)) fun ε hε ↦ ?_
  refine (tendsto_measureReal_dataFusedEfficientEstimator_linear_expansion hAssump1 hAssump2 hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_τ_lin h_β_lin hM_meas
    (fun i j _ hδ ↦ hM_prob i j hδ) hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, dist_eq_norm, ← smul_sub, sub_add_eq_sub_sub]
  dsimp only [M]; rfl
/-- Resolution of the efficiency paradox (`EFusion.tex:561`): internal covariance dominates $B$. -/
theorem posSemidef_l2CovMatrix_sub_dataFusedEfficiencyBound [Fintype I] [Fintype J] [DecidableEq
    J] [IsProbabilityMeasure P₀] {𝒫₀ : Set (Measure 𝒵)} (hφ : IsGradientAt 𝒫₀ τ P₀ φ) (hφ_eff :
    IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff) (hS : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) :
    (l2CovMatrix P₀ φ - dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff
    η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ).PosSemidef := by
  let S_ττ := l2CovMatrix P₀ φ_eff
  let B := dataFusedEfficiencyBound S_ττ (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
  have h1 := hφ.posSemidef_l2CovMatrix_sub_of_isCanonicalGradientAt hφ_eff
  have h2 : (S_ττ - B).PosSemidef := by
    dsimp only [B]; rw [dataFusedEfficiencyBound_def, sub_sub_cancel]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hS.inv.posSemidef.mul_mul_conjTranspose_same (l2InnerMatrix P₀ φ_eff η_eff)
  have h_decomp : l2CovMatrix P₀ φ - B = (l2CovMatrix P₀ φ - S_ττ) + (S_ττ - B) := by abel
  rw [h_decomp]; exact h1.add h2
/-- **Theorem 2 attainment**: when $\phi_{\mathrm{eff}}$ and $\eta_{\mathrm{eff}}$ are canonical
gradients, the data-fused efficient estimator $\hat{\tau}_{\mathrm{eff}}$ attains the
semiparametric data-fused efficiency bound $B$ of Theorem 2. -/
theorem dataFusedEfficientEstimator_attains_efficiencyBound [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] [IsProbabilityMeasure P₀] {𝒫₀ : Set (Measure 𝒵)}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff) (hη : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hAssump1 : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hAssump2 : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    (hM_meas : ∀ n, AEMeasurable
      (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n))
    (h_eff_meas : ∀ n, AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω)
      (β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n)) :
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
    let ψ := dataFusedLinearInfluence P₀ φ_eff M η_eff
    let B := dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
      (l2CovMatrix P₀ η_eff) S₁ ρ
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ M ∧
      ((l2CovMatrix P₀ ψ).PosDef →
        IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde
          (fun n ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω)
            (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)
          ψ (fun b ↦ M.toEuclideanLin (b - β₀ P₀)) M) ∧
      dataFusedRALCov P₀ φ_eff η_eff S₁ ρ M = B ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
        (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω) (S_τβ_hat n ω)
          (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
        atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn (multivariateGaussian 0 B) := by
  intro M ψ B
  have hPD := posDef_inv_smul_add_of_posSemidef_of_posDef hAssump1.rho_pos hAssump1.posSemidef
    hS_ββ_pos
  have hM_prob := fun i j {ε : ℝ} (hε : 0 < ε) ↦ tendsto_measureReal_fusionGainMatrix_sub_ge hPD
    h_τβ_prob h_ββ_prob (fun j₁ j₂ _ hδ ↦ hAssump1.tendsto_cov_est j₁ j₂ hδ) i j hε
  have h_tg : IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ M :=
    (isDataFusedTangentGradient_dataFusedLinearInfluence_iff_isGradientAt
      hφ.2.isPathwiseDifferentiableAt hφ.isGradientAt.1 hη.isGradientAt.1).mpr hφ.isGradientAt
  have h_al : (l2CovMatrix P₀ ψ).PosDef →
      IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde
        (fun n ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)
        ψ (fun b ↦ M.toEuclideanLin (b - β₀ P₀)) M := by
    intro hψ_pos
    have hL : HasFDerivAt (fun b : EuclideanSpace ℝ J ↦ M.toEuclideanLin (b - β₀ P₀))
        (LinearMap.toContinuousLinearMap M.toEuclideanLin) (β₀ P₀) :=
      HasFDerivAtFilter.of_isLittleOTVS <|
        (Asymptotics.IsLittleOTVS.zero _ _).congr_left fun p ↦ by
          simp only [LinearMap.coe_toContinuousLinearMap', ← map_sub,
            sub_sub_sub_cancel_right, sub_self, Pi.zero_apply]
    refine ⟨dataFusedLinearInfluence_mem_zeroMeanL2 M hφ.isGradientAt.1 hη.isGradientAt.1,
      hψ_pos, hL, by simp only [sub_self, map_zero], fun ε hε ↦ ?_⟩
    refine (tendsto_measureReal_dataFusedEfficientEstimator_linear_expansion hAssump1 hAssump2
      hη.isGradientAt.1 hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_τ_lin h_β_lin
      hM_meas (fun i j _ hδ ↦ hM_prob i j hδ) hε).congr fun n ↦ ?_
    refine measureReal_congr ?_
    filter_upwards [dataFusedEmpiricalInfluence_dataFusedLinearInfluence_ae hZ_meas hZ_ident
      φ_eff M η_eff n] with ω hω
    dsimp only [ψ]; simp only [hω]; dsimp only [M]; rfl
  exact ⟨h_tg, h_al,
    dataFusedRALCov_fusionGainMatrix_eq_dataFusedEfficiencyBound P₀ φ_eff η_eff hPD,
    tendstoInDistribution_dataFusedEfficientEstimator hAssump1 hAssump2 hS_ββ_pos hφ.isGradientAt.1
      hη.isGradientAt.1 hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_τ_lin h_β_lin
      h_τβ_prob h_ββ_prob hM_meas h_eff_meas⟩
end Theorem3EfficientEstimator

end Papers.arxiv_2210_00200
