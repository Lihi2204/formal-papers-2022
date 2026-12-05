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

public import Papers.arxiv_2210_00200.AdaptiveFusionAsymptotics

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Papers.arxiv_2210_00200.EfficientEstimator
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Section 4 (Part II): Oracle CLT, Theorem 6, Variance Consistency, Tuning, and Local Bias

This module completes the formalization of Section 4 (`EFusion.tex` lines 674–719;
`Supp-EFusion.tex` lines 483–521 and 1275–1308) of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao,
*"Semiparametric Efficient Fusion of Individual Data and Summary Statistics"*
(`arXiv:2210.00200v7`):
1. **End-to-End Theorem 6 (`\label{adaptive fusion}`, `EFusion.tex` lines 684–688) and Variance
   Consistency (`EFusion.tex` lines 693–695)**: measurability bridges, oracle asymptotic normality
   `tendstoInDistribution_oracleEfficientEstimator`, probability equivalence
   $\sqrt{n}(\hat{\tau}_{\mathrm{adf}} - \hat{\tau}_{\mathrm{orc}}) \xrightarrow{P} 0$,
   end-to-end asymptotic normality
   $\sqrt{n}(\hat{\tau}_{\mathrm{adf}} - \tau(P_0)) \xrightarrow{d} N(0, B^{\mathcal{A}})$,
   and entrywise consistency of `adaptiveEfficiencyBoundEst` toward `oracleEfficiencyBound`
   directly from primitive assumptions.
2. **Tuning Parameter Schedule (`EFusion.tex` line 703), Algorithm 1 Cross-Validation
   (`\label{algo: tuning}`, `EFusion.tex` lines 706–719), and Local Bias Regimes
   (`EFusion.tex` lines 722–724; `Supp-EFusion.tex` lines 1275–1308)**: `adaptivePowerLawLambda`
   (including the default $\alpha = 4$, $\lambda_n = c\sqrt{n}$ schedule), `crossValidationError`
   and `exists_crossValidation_minimizer`, sub-root-$n$ invariance, and non-negligible $n^{-1/2}$
   local bias mean shift.

All results are proved under standard Lean axioms.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. End-to-End Theorem 6: Measurability Bridges, Oracle CLT, and Adaptive Fusion CLT -/
section Theorem6AdaptiveFusion

variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma continuous_restrictSubvector {J : Type*} (A : Set J) :
    Continuous (restrictSubvector A) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
    (continuous_apply j.1).comp (PiLp.continuous_ofLp 2 _))

private lemma aemeasurable_restrictSubvector {J Ω_n : Type*} [Finite J] [MeasurableSpace Ω_n]
    {P : Measure Ω_n} (A : Set J) {g : Ω_n → EuclideanSpace ℝ J} (hg : AEMeasurable g P) :
    AEMeasurable (fun ω ↦ restrictSubvector A (g ω)) P := by
  let _ : Finite ↥A := Subtype.finite
  exact (continuous_restrictSubvector A).measurable.comp_aemeasurable hg

private lemma aemeasurable_restrictCols {I J Ω_n : Type*} [MeasurableSpace Ω_n] {P : Measure Ω_n}
    (A : Set J) {g : Ω_n → Matrix I J ℝ} (hg : AEMeasurable g P) :
    AEMeasurable (fun ω ↦ restrictCols A (g ω)) P := by
  let g' := hg.mk g
  refine ⟨fun ω ↦ restrictCols A (g' ω), Matrix.measurable_iff.mpr fun i j ↦
    (Matrix.measurable_apply (i := i) (j := j.1)).comp hg.measurable_mk, ?_⟩
  filter_upwards [hg.ae_eq_mk] with ω hω
  rw [hω]

private lemma aemeasurable_restrictPrincipal {J Ω_n : Type*} [MeasurableSpace Ω_n]
    {P : Measure Ω_n} (A : Set J) {g : Ω_n → Matrix J J ℝ} (hg : AEMeasurable g P) :
    AEMeasurable (fun ω ↦ restrictPrincipal A (g ω)) P := by
  let g' := hg.mk g
  refine ⟨fun ω ↦ restrictPrincipal A (g' ω), Matrix.measurable_iff.mpr fun i j ↦
    (Matrix.measurable_apply (i := i.1) (j := j.1)).comp hg.measurable_mk, ?_⟩
  filter_upwards [hg.ae_eq_mk] with ω hω
  rw [hω]

private lemma l2CovMatrix_restrictSubvector {J : Type*} (P₀ : Measure 𝒵) (A : Set J)
    (η_eff : J → Lp ℝ 2 P₀) :
    l2CovMatrix P₀ (fun j : ↥A ↦ η_eff j.1) = restrictPrincipal A (l2CovMatrix P₀ η_eff) := by
  ext j₁ j₂; simp [l2CovMatrix_apply, restrictPrincipal_apply]

private lemma l2InnerMatrix_restrictSubvector {I J : Type*} (P₀ : Measure 𝒵) (A : Set J)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) :
    l2InnerMatrix P₀ φ_eff (fun j : ↥A ↦ η_eff j.1) =
      restrictCols A (l2InnerMatrix P₀ φ_eff η_eff) := by
  ext i j; simp [l2InnerMatrix_apply, restrictCols_apply]

/-- `AEMeasurable` bridge for `fusionGainMatrix` from `AEMeasurable` plug-in matrices. -/
theorem aemeasurable_fusionGainMatrix [Fintype J] [DecidableEq J] {Ω_n : Type*}
    [MeasurableSpace Ω_n] {P : Measure Ω_n} {S_τβ_hat : Ω_n → Matrix I J ℝ}
    {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ} {ρ : ℝ}
    (hS_τβ : AEMeasurable S_τβ_hat P) (hS_ββ : AEMeasurable S_ββ_hat P)
    (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ fusionGainMatrix (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ) P := by
  let Sτβ' := hS_τβ.mk S_τβ_hat; let Sββ' := hS_ββ.mk S_ββ_hat; let S₁' := hS₁.mk S₁_hat
  let f (ω : Ω_n) : Matrix I J ℝ := fusionGainMatrix (Sτβ' ω) (Sββ' ω) (S₁' ω) ρ
  have hf_meas : Measurable f := by
    have hD : Measurable (fun ω ↦ ρ⁻¹ • S₁' ω + Sββ' ω) := Matrix.measurable_iff.mpr fun j₁ j₂ ↦
      (((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hS₁.measurable_mk).const_mul ρ⁻¹).add
        ((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hS_ββ.measurable_mk)
    have hV : Measurable (fun ω ↦ (ρ⁻¹ • S₁' ω + Sββ' ω)⁻¹) :=
      TauCeti.measurable_matrix_inv.comp hD
    exact Matrix.measurable_iff.mpr fun i k ↦ Finset.measurable_sum Finset.univ fun j _ ↦
      ((Matrix.measurable_apply (i := i) (j := j)).comp hS_τβ.measurable_mk).mul
        ((Matrix.measurable_apply (i := j) (j := k)).comp hV)
  refine ⟨f, hf_meas, ?_⟩
  filter_upwards [hS_τβ.ae_eq_mk, hS_ββ.ae_eq_mk, hS₁.ae_eq_mk] with ω h1 h2 h3
  dsimp only [f]; rw [h1, h2, h3]

/-- `AEMeasurable` bridge for `dataFusedEfficientEstimator` from `AEMeasurable` inputs. -/
theorem aemeasurable_dataFusedEfficientEstimator [Finite I] [Fintype J] [DecidableEq J]
    {Ω_n : Type*} [MeasurableSpace Ω_n] {P : Measure Ω_n}
    {τ_int : Ω_n → EuclideanSpace ℝ I} {β_int β_tilde : Ω_n → EuclideanSpace ℝ J}
    {S_τβ_hat : Ω_n → Matrix I J ℝ} {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ} {ρ : ℝ}
    (hτ : AEMeasurable τ_int P) (hβ_int : AEMeasurable β_int P) (hβ_tilde : AEMeasurable β_tilde P)
    (hS_τβ : AEMeasurable S_τβ_hat P) (hS_ββ : AEMeasurable S_ββ_hat P)
    (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int ω) (β_int ω) (β_tilde ω)
      (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ) P := by
  classical
  cases nonempty_fintype I
  have hM := aemeasurable_fusionGainMatrix hS_τβ hS_ββ hS₁ (ρ := ρ)
  let M' := hM.mk _; let bi' := hβ_int.mk β_int; let bt' := hβ_tilde.mk β_tilde
  have hlin_meas : Measurable (fun ω ↦ (M' ω).toEuclideanLin (bi' ω - bt' ω)) := by
    have h_eq : (fun ω ↦ (M' ω).toEuclideanLin (bi' ω - bt' ω)) = fun ω ↦
        toLp 2 fun i : I ↦ ∑ j : J, M' ω i j * (bi' ω - bt' ω).ofLp j := by
      ext ω i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [h_eq]
    have hv : Measurable (fun ω ↦ bi' ω - bt' ω) := hβ_int.measurable_mk.sub hβ_tilde.measurable_mk
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hM.measurable_mk).mul
          (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp hv))
  have hlin_ae : AEMeasurable (fun ω ↦ (fusionGainMatrix (S_τβ_hat ω) (S_ββ_hat ω)
      (S₁_hat ω) ρ).toEuclideanLin (β_int ω - β_tilde ω)) P := by
    refine ⟨_, hlin_meas, ?_⟩
    filter_upwards [hM.ae_eq_mk, hβ_int.ae_eq_mk, hβ_tilde.ae_eq_mk] with ω h1 h2 h3
    rw [h1, h2, h3]
  exact (hτ.sub hlin_ae).congr (ae_of_all _ fun ω ↦
    (dataFusedEfficientEstimator_def _ _ _ _ _ _ _).symm)

/-- `AEMeasurable` bridge for `oracleEfficientEstimator` from `AEMeasurable` inputs. -/
theorem aemeasurable_oracleEfficientEstimator [Finite I] [Fintype J] {Ω_n : Type*}
    [MeasurableSpace Ω_n] {P : Measure Ω_n} (β₀ : Measure 𝒵 → EuclideanSpace ℝ J)
    (β₁ : Measure 𝒲 → EuclideanSpace ℝ J) (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
    {τ_int : Ω_n → EuclideanSpace ℝ I} {β_int β_tilde : Ω_n → EuclideanSpace ℝ J}
    {S_τβ_hat : Ω_n → Matrix I J ℝ} {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ} {ρ : ℝ}
    (hτ : AEMeasurable τ_int P) (hβ_int : AEMeasurable β_int P) (hβ_tilde : AEMeasurable β_tilde P)
    (hS_τβ : AEMeasurable S_τβ_hat P) (hS_ββ : AEMeasurable S_ββ_hat P)
    (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ oracleEfficientEstimator β₀ β₁ P₀ P₁ (τ_int ω) (β_int ω) (β_tilde ω)
      (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ) P := by
  let A := unbiasedSummarySet β₀ β₁ P₀ P₁
  let _ : Fintype ↥A := @Fintype.ofFinite ↥A Subtype.finite
  let _ : DecidableEq ↥A := Classical.typeDecidableEq ↥A
  exact (aemeasurable_dataFusedEfficientEstimator hτ (aemeasurable_restrictSubvector A hβ_int)
    (aemeasurable_restrictSubvector A hβ_tilde) (aemeasurable_restrictCols A hS_τβ)
    (aemeasurable_restrictPrincipal A hS_ββ) (aemeasurable_restrictPrincipal A hS₁)
    (ρ := ρ)).congr (ae_of_all _ fun ω ↦ (subsetEfficientEstimator_def A _ _ _ _ _ _ _).symm)

/-- **Oracle estimator asymptotic normality**: $\sqrt{n}(\hat{\tau}_{\mathrm{orc}} - \tau(P_0))
\xrightarrow{d} N(0, B^{\mathcal{A}})$ derived from primitive assumptions by restricting Theorem 5
(`EFusion.tex` lines 552–555) to the transportable summary index set $\mathcal{A}$
(`EFusion.tex` lines 668–670). -/
theorem tendstoInDistribution_oracleEfficientEstimator [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ}
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (oracleEfficientEstimator β₀ β₁ P₀ P₁ (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (oracleEfficiencyBound β₀ β₁ P₀ P₁ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  let A : Set J := unbiasedSummarySet β₀ β₁ P₀ P₁
  let _ : Fintype ↥A := @Fintype.ofFinite ↥A Subtype.finite
  let _ : DecidableEq ↥A := Classical.typeDecidableEq ↥A
  have hExt_A := externalSummaryAssumption_restrictSubvector A hExt
  have hUnb_A : IsUnbiasedSummary (fun P ↦ restrictSubvector A (β₀ P))
      (fun P ↦ restrictSubvector A (β₁ P)) P₀ P₁ :=
    isUnbiasedSummary_iff.mpr (restrictSubvector_unbiasedSummarySet_eq β₀ β₁ P₀ P₁).symm
  have hS_A : (l2CovMatrix P₀ (fun j : ↥A ↦ η_eff j.1)).PosDef := by
    rw [l2CovMatrix_restrictSubvector]; exact posDef_restrictPrincipal hS_ββ_pos
  have hInd_A (n : ℕ) : IndepFun (Z n) (fun ω ↦ restrictSubvector A (β_tilde n ω)) (ℙn n) :=
    (hZ_indep_ext n).comp measurable_id (continuous_restrictSubvector A).measurable
  have hM_meas (n : ℕ) : AEMeasurable (fun ω ↦ fusionGainMatrix (restrictCols A (S_τβ_hat n ω))
      (restrictPrincipal A (S_ββ_hat n ω)) (restrictPrincipal A (S₁_hat n ω)) ρ) (ℙn n) :=
    aemeasurable_fusionGainMatrix (aemeasurable_restrictCols A (hS_τβ_meas n))
      (aemeasurable_restrictPrincipal A (hS_ββ_meas n))
      (aemeasurable_restrictPrincipal A (hS₁_meas n))
  have h_eff_meas (n : ℕ) : AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int n ω)
      (restrictSubvector A (β_int n ω)) (restrictSubvector A (β_tilde n ω))
      (restrictCols A (S_τβ_hat n ω)) (restrictPrincipal A (S_ββ_hat n ω))
      (restrictPrincipal A (S₁_hat n ω)) ρ) (ℙn n) :=
    aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n)
      (aemeasurable_restrictSubvector A (hβ_int_meas n))
      (aemeasurable_restrictSubvector A (hβ_meas n)) (aemeasurable_restrictCols A (hS_τβ_meas n))
      (aemeasurable_restrictPrincipal A (hS_ββ_meas n))
      (aemeasurable_restrictPrincipal A (hS₁_meas n))
  have hCLTa := tendstoInDistribution_dataFusedEfficientEstimator
    (β₀ := fun P ↦ restrictSubvector A (β₀ P)) (β₁ := fun P ↦ restrictSubvector A (β₁ P))
    (η_eff := fun j : ↥A ↦ η_eff j.1)
    hExt_A hUnb_A hS_A hφ_mem (fun j ↦ hη_mem j.1) hZ_indep hZ_meas hZ_ident hInd_A
    (fun n ↦ aemeasurable_restrictSubvector A (hβ_meas n))
    (fun n ↦ aemeasurable_restrictSubvector A (hβ_int_meas n))
    h_τ_lin (tendsto_measureReal_restrictSubvector_lin A h_β_lin)
    (fun i j ε hε ↦ by simpa [l2InnerMatrix_restrictSubvector] using h_τβ_prob i j.1 ε hε)
    (fun j₁ j₂ ε hε ↦ by simpa [l2CovMatrix_restrictSubvector] using h_ββ_prob j₁.1 j₂.1 ε hε)
    hM_meas h_eff_meas
  rw [l2InnerMatrix_restrictSubvector, l2CovMatrix_restrictSubvector] at hCLTa
  have h_orc : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (subsetEfficientEstimator A (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (subsetEfficiencyBound A (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
    simpa only [subsetEfficientEstimator_def, subsetEfficiencyBound_def] using hCLTa
  exact h_orc

private lemma abs_ofLp_le_norm {K : Type*} [Fintype K] (v : EuclideanSpace ℝ K) (k : K) :
    |v.ofLp k| ≤ ‖v‖ := by
  refine (abs_le_of_sq_le_sq' ?_ (norm_nonneg v)).2
  rw [PiLp.norm_sq_eq_of_L2]
  simpa using Finset.single_le_sum (f := fun m : K ↦ ‖v.ofLp m‖ ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)

private lemma tight_sqrt_n_beta_diff_of_assumptions [Fintype J] [DecidableEq J]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {η_eff : J → Lp ℝ 2 P₀} {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ}
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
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
    ∀ δ > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀) - √(n : ℝ) • (β_tilde n ω - β₁ P₁)‖} < δ := by
  have hΔ := tendstoInDistribution_sqrt_n_beta_int_sub_beta_tilde hExt hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  intro δ hδ
  obtain ⟨R, hR1, hR_ev⟩ := eventually_measureReal_norm_ge_lt_of_tendstoInDistribution hΔ hδ
  exact ⟨R, by linarith, hR_ev⟩

private lemma adaptiveWeight_consistency_of_tight [Fintype J] {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵} {P₁ : Measure 𝒲}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {lam : ℕ → ℝ} {α : ℝ}
    (h_tight : ∀ δ > 0, ∃ R : ℝ, 0 < R ∧ ∀ᶠ n in atTop, (ℙn n).real {ω | R ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀) - √(n : ℝ) • (β_tilde n ω - β₁ P₁)‖} < δ)
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n) (hlam_top : Tendsto lam atTop atTop)
    (hlam_rate : Tendsto (fun n : ℕ ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0)) :
    (∀ j ∈ unbiasedSummarySet β₀ β₁ P₀ P₁, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω |
      ε ≤ |adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j - 1|}) atTop (𝓝 0)) ∧
    (∀ j ∉ unbiasedSummarySet β₀ β₁ P₀ P₁, Tendsto (fun n ↦ (ℙn n).real {ω |
      adaptiveWeight (lam n) α (β_int n ω) (β_tilde n ω) j ≠ 0}) atTop (𝓝 0)) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · refine tendsto_measureReal_adaptiveWeight_one_of_root_n hα hlam_nn
      (by simpa only [neg_div] using hlam_rate) fun δ hδ ↦ ?_
    obtain ⟨R, hR, hR_ev⟩ := h_tight δ hδ
    refine ⟨R, hR, ?_⟩
    filter_upwards [hR_ev] with n hn
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have hcoord : √(n : ℝ) * |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j| =
        |(√(n : ℝ) • (β_int n ω - β₀ P₀) - √(n : ℝ) • (β_tilde n ω - β₁ P₁)).ofLp j| := by
      have hhj : (β₀ P₀).ofLp j = (β₁ P₁).ofLp j := mem_unbiasedSummarySet_iff.mp hj
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hhj]
      rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), sub_sub_sub_cancel_right,
        abs_sub_comm]
    exact hω.trans (hcoord ▸ abs_ofLp_le_norm _ j)
  · set d_j : ℝ := |(β₁ P₁).ofLp j - (β₀ P₀).ofLp j|
    have hd_j : 0 < d_j := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm (by simpa using hj)))
    refine tendsto_measureReal_adaptiveWeight_eq_zero_of_gap (d := fun _ ↦ d_j) hα
      (hlam_top.eventually_gt_atTop 0) (Eventually.of_forall fun _ ↦ hd_j)
      (hlam_top.atTop_mul_const (Real.rpow_pos_of_pos hd_j α)) ?_
    have hinv_sqrt : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hvan := tendsto_measureReal_norm_smul_ge_zero_of_tight hinv_sqrt h_tight (half_pos hd_j)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hvan
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [mem_ofPred_eq] at hω ⊢
    have hsimp : ((√(n : ℝ))⁻¹ • (√(n : ℝ) • (β_int n ω - β₀ P₀) -
        √(n : ℝ) • (β_tilde n ω - β₁ P₁))).ofLp j =
        ((β₁ P₁).ofLp j - (β₀ P₀).ofLp j) - ((β_tilde n ω).ofLp j - (β_int n ω).ofLp j) := by
      rw [← smul_sub, inv_smul_smul₀ hsqrt_ne]
      simp only [PiLp.sub_apply]; ring
    have htri : d_j ≤ |(β_tilde n ω).ofLp j - (β_int n ω).ofLp j| +
        |((β₁ P₁).ofLp j - (β₀ P₀).ofLp j) - ((β_tilde n ω).ofLp j - (β_int n ω).ofLp j)| := by
      simpa only [d_j, add_sub_cancel] using abs_add_le ((β_tilde n ω).ofLp j - (β_int n ω).ofLp j)
        (((β₁ P₁).ofLp j - (β₀ P₀).ofLp j) - ((β_tilde n ω).ofLp j - (β_int n ω).ofLp j))
    have hle : d_j / 2 ≤ |((√(n : ℝ))⁻¹ • (√(n : ℝ) • (β_int n ω - β₀ P₀) -
        √(n : ℝ) • (β_tilde n ω - β₁ P₁))).ofLp j| := by
      rw [hsimp]; linarith
    exact hle.trans (abs_ofLp_le_norm _ j)

/-- **Theorem 6, Part 1 (`\label{adaptive fusion}`, `EFusion.tex` lines 684–688;
`Supp-EFusion.tex` lines 483–521) from primitive assumptions**:
$\sqrt{n}(\hat{\tau}_{\mathrm{adf}} - \hat{\tau}_{\mathrm{orc}}) \xrightarrow{P} 0$. -/
theorem tendsto_measureReal_sqrt_n_adaptiveFusion_sub_oracle_of_assumptions [Fintype I] [Fintype J]
    [DecidableEq J] {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ} {lam : ℕ → ℝ} {α : ℝ}
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n) (hlam_top : Tendsto lam atTop atTop)
    (hlam_rate : Tendsto (fun n : ℕ ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        oracleEfficientEstimator β₀ β₁ P₀ P₁ (τ_int n ω) (β_int n ω) (β_tilde n ω)
          (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)‖}) atTop (𝓝 0) := by
  let A : Set J := unbiasedSummarySet β₀ β₁ P₀ P₁
  let _ : Fintype ↥A := @Fintype.ofFinite ↥A Subtype.finite
  have hD₀ : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef :=
    posDef_inv_smul_add_of_posSemidef_of_posDef hExt.rho_pos hExt.posSemidef hS_ββ_pos
  have h_tight_diff := tight_sqrt_n_beta_diff_of_assumptions hExt hη_mem hZ_indep hZ_meas
    hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  obtain ⟨ha_in, ha_out⟩ :=
    adaptiveWeight_consistency_of_tight h_tight_diff hα hlam_nn hlam_top hlam_rate
  have h_tight_A : ∀ δ > 0, ∃ M > 0, ∀ᶠ n in atTop,
      (ℙn n).real {ω | M ≤ ‖√(n : ℝ) • restrictSubvector A (β_int n ω - β_tilde n ω)‖} < δ := by
    intro δ hδ
    obtain ⟨R, hR, hR_ev⟩ := h_tight_diff δ hδ
    refine ⟨R, hR, ?_⟩
    filter_upwards [hR_ev] with n hn
    refine lt_of_le_of_lt (measureReal_mono fun ω hω ↦ ?_) hn
    simp only [mem_ofPred_eq] at hω ⊢
    have hvec : √(n : ℝ) • restrictSubvector A (β_int n ω - β_tilde n ω) =
        restrictSubvector A (√(n : ℝ) • (β_int n ω - β₀ P₀) -
          √(n : ℝ) • (β_tilde n ω - β₁ P₁)) := by
      ext ⟨j, hj⟩
      have hhj : (β₀ P₀).ofLp j = (β₁ P₁).ofLp j := mem_unbiasedSummarySet_iff.mp hj
      simp only [PiLp.smul_apply, PiLp.sub_apply, restrictSubvector_apply, smul_eq_mul, hhj]
      ring
    rw [hvec] at hω
    exact hω.trans (norm_restrictSubvector_le A _)
  exact tendsto_measureReal_sqrt_n_adaptiveFusionEstimator_sub_subset (W := A) hD₀ ha_in ha_out
    h_τβ_prob h_ββ_prob (fun j₁ j₂ _ hε ↦ hExt.tendsto_cov_est j₁ j₂ hε) h_tight_A

/-- **Theorem 6, Part 2 (`\label{adaptive fusion}`, `EFusion.tex` lines 684–688) from primitive
assumptions**: $\sqrt{n}(\hat{\tau}_{\mathrm{adf}} - \tau(P_0)) \xrightarrow{d}
N(0, B^{\mathcal{A}})$ with zero smuggled selection, oracle, or measurability hypotheses. -/
theorem tendstoInDistribution_adaptiveFusionEstimator_of_assumptions [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ} {lam : ℕ → ℝ} {α : ℝ}
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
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
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n) (hlam_top : Tendsto lam atTop atTop)
    (hlam_rate : Tendsto (fun n : ℕ ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (oracleEfficiencyBound β₀ β₁ P₀ P₁ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  have h_orc := tendstoInDistribution_oracleEfficientEstimator hExt hS_ββ_pos hφ_mem hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hτ_int_meas hβ_meas hβ_int_meas hS_τβ_meas hS_ββ_meas
    hS₁_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob
  have h_eq := tendsto_measureReal_sqrt_n_adaptiveFusion_sub_oracle_of_assumptions (τ_int := τ_int)
    hExt hS_ββ_pos hη_mem hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
    h_τβ_prob h_ββ_prob hα hlam_nn hlam_top hlam_rate
  have h_meas (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) •
      (adaptiveFusionEstimator (lam n) α (τ_int n ω) (β_int n ω) (β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀)) (ℙn n) :=
    ((aemeasurable_adaptiveFusionEstimator (hτ_int_meas n) (hβ_int_meas n) (hβ_meas n)
      (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)).sub_const (τ P₀)).const_smul √(n : ℝ)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_orc h_meas fun ε hε ↦ ?_
  refine (h_eq ε hε).congr fun n ↦ ?_
  congr 1; ext ω
  simp only [mem_ofPred_eq, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right]

/-- **Continuous asymptotic variance estimator consistency (`EFusion.tex` lines 693–695)**:
under the primitive assumptions of Theorem 6 plus consistency of $\widehat{\Sigma}_{\phi\phi}$,
`adaptiveEfficiencyBoundEst` converges entrywise in probability to `oracleEfficiencyBound`. -/
theorem tendsto_measureReal_adaptiveEfficiencyBoundEst_of_assumptions [Fintype J] [DecidableEq J]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {β_int β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_ττ_hat : (n : ℕ) → Ω n → Matrix I I ℝ}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ} {lam : ℕ → ℝ} {α : ℝ}
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_ττ_prob : ∀ i₁ i₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ττ_hat n ω i₁ i₂ - l2CovMatrix P₀ φ_eff i₁ i₂|}) atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0))
    (hα : 0 < α) (hlam_nn : ∀ n, 0 ≤ lam n) (hlam_top : Tendsto lam atTop atTop)
    (hlam_rate : Tendsto (fun n : ℕ ↦ lam n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0)) :
    ∀ i₁ i₂ : I, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |adaptiveEfficiencyBoundEst (lam n) α (S_ττ_hat n ω) (S_τβ_hat n ω)
          (S_ββ_hat n ω) (S₁_hat n ω) ρ (β_int n ω) (β_tilde n ω) i₁ i₂ -
        oracleEfficiencyBound β₀ β₁ P₀ P₁ (l2CovMatrix P₀ φ_eff)
          (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ i₁ i₂|})
      atTop (𝓝 0) := by
  have hD₀ : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef :=
    posDef_inv_smul_add_of_posSemidef_of_posDef hExt.rho_pos hExt.posSemidef hS_ββ_pos
  have h_tight_diff := tight_sqrt_n_beta_diff_of_assumptions hExt hη_mem hZ_indep hZ_meas
    hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_β_lin
  obtain ⟨ha_in, ha_out⟩ :=
    adaptiveWeight_consistency_of_tight h_tight_diff hα hlam_nn hlam_top hlam_rate
  intro i₁ i₂ ε hε
  exact tendsto_measureReal_adaptiveEfficiencyBoundEst_sub_subset
    (W := unbiasedSummarySet β₀ β₁ P₀ P₁) hD₀ ha_in ha_out h_ττ_prob h_τβ_prob h_ββ_prob
    (fun j₁ j₂ _ hδ ↦ hExt.tendsto_cov_est j₁ j₂ hδ) i₁ i₂ hε

end Theorem6AdaptiveFusion

/-! ### 2. Tuning Parameter Schedule, Algorithm 1 Cross-Validation, and Local Bias Regimes -/
section TuningAndLocalBias

variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

private lemma norm_toLp_le_sum_abs {K : Type*} [Fintype K] (x : EuclideanSpace ℝ K) :
    ‖x‖ ≤ ∑ k : K, |x.ofLp k| := by
  refine (abs_le_of_sq_le_sq' ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2
  rw [PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.single_le_sum (f := fun m : K ↦ |x.ofLp k| * |x.ofLp m|)
    (fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)

private lemma norm_toEuclideanLin_le_sum_abs {K L : Type*} [Fintype K] [Fintype L] [DecidableEq L]
    (A : Matrix K L ℝ) (c : EuclideanSpace ℝ L) :
    ‖A.toEuclideanLin c‖ ≤ (∑ k : K, ∑ l : L, |A k l|) * ‖c‖ := by
  refine (norm_toLp_le_sum_abs _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ ↦ ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_ofLp_le_norm c l) (abs_nonneg _)

/-- Power-law tuning parameter schedule $\lambda_n = c n^w$ (`EFusion.tex` line 703). -/
@[expose] noncomputable def adaptivePowerLawLambda (c w : ℝ) (n : ℕ) : ℝ := c * (n : ℝ) ^ w

/-- Non-negativity of `adaptivePowerLawLambda` for $c \ge 0$. -/
theorem adaptivePowerLawLambda_nonneg {c : ℝ} (hc : 0 ≤ c) (w : ℝ) (n : ℕ) :
    0 ≤ adaptivePowerLawLambda c w n :=
  mul_nonneg hc (Real.rpow_nonneg (Nat.cast_nonneg n) w)

/-- **First Theorem 6 tuning rate (`EFusion.tex` lines 685 and 703)**: for $c > 0$ and $w > 0$,
$\lambda_n = c n^w \to +\infty$. -/
theorem tendsto_adaptivePowerLawLambda_atTop {c w : ℝ} (hc : 0 < c) (hw : 0 < w) :
    Tendsto (adaptivePowerLawLambda c w) atTop atTop :=
  ((tendsto_rpow_atTop hw).comp tendsto_natCast_atTop_atTop).const_mul_atTop hc

/-- **Second Theorem 6 tuning rate (`EFusion.tex` lines 685 and 703)**: for $w < \alpha / 2$,
$(c n^w) n^{-\alpha / 2} \to 0$. -/
theorem tendsto_adaptivePowerLawLambda_mul_rpow_neg_half (c : ℝ) {w α : ℝ} (hw : w < α / 2) :
    Tendsto (fun n : ℕ ↦ adaptivePowerLawLambda c w n * (n : ℝ) ^ (-(α / 2))) atTop (𝓝 0) := by
  have hmul : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-(α / 2 - w))) atTop (𝓝 (c * 0)) :=
    tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop (sub_pos.mpr hw)).comp
      tendsto_natCast_atTop_atTop)
  rw [mul_zero] at hmul; refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [adaptivePowerLawLambda, mul_assoc, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
  congr 2; ring

/-- **Default v7 tuning parameter schedule (`EFusion.tex` line 703)**: setting $\alpha = 4$ and
$\lambda_n = c n^{1/2} = c \sqrt{n}$ ($c > 0$) satisfies all rate requirements of Theorem 6
($0 \le \lambda_n$, $\lambda_n \to +\infty$, and $\lambda_n n^{-4/2} \to 0$). -/
theorem adaptivePowerLawLambda_default_schedule {c : ℝ} (hc : 0 < c) :
    (∀ n : ℕ, adaptivePowerLawLambda c ((1 : ℝ) / 2) n = c * √(n : ℝ)) ∧
      (∀ n : ℕ, 0 ≤ adaptivePowerLawLambda c ((1 : ℝ) / 2) n) ∧
      Tendsto (adaptivePowerLawLambda c ((1 : ℝ) / 2)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ adaptivePowerLawLambda c ((1 : ℝ) / 2) n *
        (n : ℝ) ^ (-((4 : ℝ) / 2))) atTop (𝓝 0) :=
  ⟨fun n ↦ by rw [adaptivePowerLawLambda, Real.sqrt_eq_rpow],
    fun n ↦ adaptivePowerLawLambda_nonneg hc.le _ n,
    tendsto_adaptivePowerLawLambda_atTop hc (by norm_num),
    tendsto_adaptivePowerLawLambda_mul_rpow_neg_half c (α := 4) (by norm_num)⟩

/-- **Asymptotic local bias regime 1 ($b_n = c n^{-\gamma}$ with $\gamma > 1/2$,
`Supp-EFusion.tex` lines 1287–1306)**. -/
theorem tendsto_sqrt_n_smul_powerLawBias [Finite J] (c : EuclideanSpace ℝ J) {γ : ℝ}
    (hγ : (1 : ℝ) / 2 < γ) : Tendsto (fun n : ℕ ↦ √(n : ℝ) • ((n : ℝ) ^ (-γ) • c)) atTop (𝓝 0) := by
  cases nonempty_fintype J
  have hscalar : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(γ - (1 : ℝ) / 2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.mpr hγ)).comp tendsto_natCast_atTop_atTop
  have h_smul : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (-(γ - (1 : ℝ) / 2))) • c) atTop
      (𝓝 ((0 : ℝ) • c)) := hscalar.smul_const c
  rw [zero_smul] at h_smul; refine h_smul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [smul_smul, Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.mpr hn)]
  congr 2; ring

/-- **Asymptotic local bias regime 2 ($b_n = n^{-1/2} c$, `EFusion.tex` lines 722–724;
`Supp-EFusion.tex` lines 1287–1289)**. -/
theorem sqrt_n_smul_dataFusedAsymptoticBias_inv_sqrt [Fintype J] [DecidableEq J] {n : ℕ}
    (hn : 0 < n) (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ)
    (c : EuclideanSpace ℝ J) :
    √(n : ℝ) • dataFusedAsymptoticBias S_τβ_hat S_ββ_hat S₁_hat ρ ((√(n : ℝ))⁻¹ • c) =
      dataFusedAsymptoticBias S_τβ_hat S_ββ_hat S₁_hat ρ c := by
  rw [dataFusedAsymptoticBias_def, map_smul, smul_inv_smul₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
    hn)).ne', ← dataFusedAsymptoticBias_def]

section CrossValidation

variable [Fintype I] {K : ℕ} (τ_test : Fin K → EuclideanSpace ℝ I)
  (τ_adf_train : ℝ → Fin K → EuclideanSpace ℝ I) (c : ℝ)

/-- **$K$-fold cross-validation prediction error $\mathrm{CV}(c)$ (Algorithm 1, `EFusion.tex`
lines 706–719)**:
$\mathrm{CV}(c) = \frac{1}{K} \sum_{k=1}^K \|\hat{\tau}_{\mathrm{e},(k)}^{\mathrm{I}} -
\hat{\tau}_{\mathrm{adf},(k)}^{(c)}\|^2$. -/
@[expose] noncomputable def crossValidationError : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, ‖τ_test k - τ_adf_train c k‖ ^ 2

/-- Definitional unfolding of `crossValidationError`. -/
theorem crossValidationError_def :
    crossValidationError τ_test τ_adf_train c =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ‖τ_test k - τ_adf_train c k‖ ^ 2 := rfl

/-- Non-negativity of `crossValidationError`. -/
theorem crossValidationError_nonneg : 0 ≤ crossValidationError τ_test τ_adf_train c :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg K)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Exact zero characterization of `crossValidationError` for $K \ne 0$. -/
theorem crossValidationError_eq_zero_iff (hK : K ≠ 0) :
    crossValidationError τ_test τ_adf_train c = 0 ↔ ∀ k : Fin K, τ_test k = τ_adf_train c k := by
  rw [crossValidationError_def, mul_eq_zero, or_iff_right (inv_ne_zero (Nat.cast_ne_zero.mpr hK)),
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp only [Finset.mem_univ, forall_true_left, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]

/-- **Algorithm 1 minimizer existence (`\label{algo: tuning}`, `EFusion.tex` lines 714–717)**:
for any nonempty finite candidate set $\mathcal{C} \subset \mathbb{R}$, there exists
$c_* \in \mathcal{C}$ attaining the minimum cross-validation error. -/
theorem exists_crossValidation_minimizer {𝒞 : Finset ℝ} (h𝒞 : 𝒞.Nonempty) :
    ∃ c_star ∈ 𝒞, ∀ c ∈ 𝒞,
      crossValidationError τ_test τ_adf_train c_star ≤ crossValidationError τ_test τ_adf_train c :=
  Finset.exists_min_image 𝒞 (crossValidationError τ_test τ_adf_train) h𝒞

end CrossValidation

/-- **Asymptotic local bias regime 1 (`Supp-EFusion.tex` lines 1301–1306)**: sub-root-$n$ bias
preserves $N(0, B)$. -/
theorem tendstoInDistribution_dataFusedEfficientEstimator_of_subroot_bias
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {τ₀ : EuclideanSpace ℝ I} {B : Matrix I I ℝ} {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde_unb : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {b_seq : ℕ → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {ρ : ℝ}
    (h_unb_clt : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn (multivariateGaussian 0 B))
    (h_bias_decay : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • dataFusedAsymptoticBias (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ
        (b_seq n)‖}) atTop (𝓝 0))
    (h_meas : ∀ n, AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω)
      (β_tilde_unb n ω + b_seq n) (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω + b_seq n)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn (multivariateGaussian 0 B) := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge h_unb_clt (fun n ↦ ((h_meas n).sub_const
    τ₀).const_smul √(n : ℝ)) fun ε hε ↦ ?_
  refine (h_bias_decay ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm, dataFusedEfficientEstimator_add_bias,
    ← smul_sub, add_sub_right_comm, sub_self, zero_add]

/-- **End-to-end local bias regime 1 (`Supp-EFusion.tex` lines 1301–1306)**: under primitive
assumptions, a power-law local bias $b_n = n^{-\gamma} c$ with $\gamma > 1/2$ preserves the
asymptotic $N(0, B)$ law of `dataFusedEfficientEstimator`. -/
theorem tendstoInDistribution_dataFusedEfficientEstimator_of_powerLawBias
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde_unb : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ} (c : EuclideanSpace ℝ J) {γ : ℝ} (hγ : (1 : ℝ) / 2 < γ)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde_unb S₁_hat)
    (hUnb : IsUnbiasedSummary β₀ β₁ P₀ P₁) (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde_unb n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde_unb n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω + (n : ℝ) ^ (-γ) • c)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ)) := by
  have hM_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)
        (ℙn n) :=
    aemeasurable_fusionGainMatrix (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)
  have h_eff_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n) :=
    aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_meas n) (hβ_meas n)
      (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)
  have h_unb := tendstoInDistribution_dataFusedEfficientEstimator hExt hUnb hS_ββ_pos hφ_mem hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob
    hM_meas h_eff_meas
  refine tendstoInDistribution_dataFusedEfficientEstimator_of_subroot_bias h_unb (fun ε hε ↦ ?_)
    fun n ↦ aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_meas n)
      ((hβ_meas n).add_const _) (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)
  set M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
  have hPD := posDef_inv_smul_add_of_posSemidef_of_posDef hExt.rho_pos hExt.posSemidef hS_ββ_pos
  have hM_prob (p : I × J) : Tendsto (fun n ↦ (ℙn n).real {ω | 1 ≤
      |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|})
      atTop (𝓝 0) :=
    tendsto_measureReal_fusionGainMatrix_sub_ge hPD h_τβ_prob h_ββ_prob
      (fun j₁ j₂ _ hδ ↦ hExt.tendsto_cov_est j₁ j₂ hδ) p.1 p.2 zero_lt_one
  let C_M : ℝ := (∑ i : I, ∑ j : J, (|M i j| + 1)) + 1
  have hCM_pos : 0 < C_M :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) zero_lt_one
  have hv_lim : Tendsto (fun n : ℕ ↦ ‖√(n : ℝ) • ((n : ℝ) ^ (-γ) • c)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sqrt_n_smul_powerLawBias c hγ)
  have hv_ev : ∀ᶠ n : ℕ in atTop, C_M * ‖√(n : ℝ) • ((n : ℝ) ^ (-γ) • c)‖ < ε := by
    have hv_lim' : Tendsto (fun n : ℕ ↦ C_M * ‖√(n : ℝ) • ((n : ℝ) ^ (-γ) • c)‖) atTop
        (𝓝 0) := by
      simpa using hv_lim.const_mul C_M
    exact hv_lim'.eventually (gt_mem_nhds hε)
  have hsum : Tendsto (fun n ↦ ∑ p : I × J, (ℙn n).real {ω | 1 ≤
      |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|})
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset (I × J)) fun p _ ↦ hM_prob p
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hv_ev] with n hvn
  calc (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) • dataFusedAsymptoticBias (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ ((n : ℝ) ^ (-γ) • c)‖}
      ≤ (ℙn n).real (⋃ p : I × J, {ω | 1 ≤ |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [mem_ofPred_eq, Set.mem_iUnion] at hω ⊢
        by_contra! hlt
        set M_hat := fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ
        have hM_sum : ∑ i : I, ∑ j : J, |M_hat i j| ≤ C_M := by
          have hle : ∑ i : I, ∑ j : J, |M_hat i j| ≤ ∑ i : I, ∑ j : J, (|M i j| + 1) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              have htri : |M_hat i j| ≤ |M_hat i j - M i j| + |M i j| := by
                simpa [sub_add_cancel] using abs_add_le (M_hat i j - M i j) (M i j)
              linarith [hlt (i, j)]
          linarith [show (∑ i : I, ∑ j : J, (|M i j| + 1)) ≤ C_M by dsimp only [C_M]; linarith]
        have hlin : √(n : ℝ) • dataFusedAsymptoticBias (S_τβ_hat n ω) (S_ββ_hat n ω)
            (S₁_hat n ω) ρ ((n : ℝ) ^ (-γ) • c) =
            M_hat.toEuclideanLin (√(n : ℝ) • ((n : ℝ) ^ (-γ) • c)) := by
          rw [dataFusedAsymptoticBias_def]
          exact (map_smul M_hat.toEuclideanLin _ _).symm
        have hnorm : ‖M_hat.toEuclideanLin (√(n : ℝ) • ((n : ℝ) ^ (-γ) • c))‖ ≤
            C_M * ‖√(n : ℝ) • ((n : ℝ) ^ (-γ) • c)‖ :=
          (norm_toEuclideanLin_le_sum_abs M_hat _).trans
            (mul_le_mul_of_nonneg_right hM_sum (norm_nonneg _))
        rw [hlin] at hω
        linarith
    _ ≤ ∑ p : I × J, (ℙn n).real {ω | 1 ≤ |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|} := measureReal_iUnion_fintype_le _

/-- **End-to-end local bias regime 2 (`EFusion.tex` lines 722–724; `Supp-EFusion.tex`
lines 1287–1289)**: under primitive assumptions, a root-$n$ local bias $b_n = n^{-1/2} c$ shifts
the limiting distribution of `dataFusedEfficientEstimator` from $N(0, B)$ to $N(M c, B)$. -/
theorem tendstoInDistribution_dataFusedEfficientEstimator_of_inv_sqrt_bias [Fintype I]
    [DecidableEq I] [Fintype J] [DecidableEq J] {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : ℕ → ℕ} {ρ : ℝ}
    {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int β_tilde_unb : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I J ℝ} {S_ββ_hat S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {S₁ : Matrix J J ℝ} (c : EuclideanSpace ℝ J)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde_unb S₁_hat)
    (hUnb : IsUnbiasedSummary β₀ β₁ P₀ P₁) (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde_unb n) (ℙn n))
    (hτ_int_meas : ∀ n, AEMeasurable (τ_int n) (ℙn n))
    (hβ_meas : ∀ n, AEMeasurable (β_tilde_unb n) (ℙn n))
    (hβ_int_meas : ∀ n, AEMeasurable (β_int n) (ℙn n))
    (hS_τβ_meas : ∀ n, AEMeasurable (S_τβ_hat n) (ℙn n))
    (hS_ββ_meas : ∀ n, AEMeasurable (S_ββ_hat n) (ℙn n))
    (hS₁_meas : ∀ n, AEMeasurable (S₁_hat n) (ℙn n))
    (h_τ_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (τ_int n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) φ_eff)‖})
      atTop (𝓝 0))
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (β_int n ω - β₀ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖})
      atTop (𝓝 0))
    (h_τβ_prob : ∀ i j, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_τβ_hat n ω i j - l2InnerMatrix P₀ φ_eff η_eff i j|}) atTop (𝓝 0))
    (h_ββ_prob : ∀ j₁ j₂, ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      |S_ββ_hat n ω j₁ j₂ - l2CovMatrix P₀ η_eff j₁ j₂|}) atTop (𝓝 0)) :
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
    let B := dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
      (l2CovMatrix P₀ η_eff) S₁ ρ
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω)
        (β_tilde_unb n ω + (√(n : ℝ))⁻¹ • c) (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian (M.toEuclideanLin c) B) := by
  intro M B
  have hM_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ)
        (ℙn n) :=
    aemeasurable_fusionGainMatrix (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)
  have h_eff_meas (n : ℕ) :
      AEMeasurable (fun ω ↦ dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ) (ℙn n) :=
    aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_meas n) (hβ_meas n)
      (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)
  have h_unb := tendstoInDistribution_dataFusedEfficientEstimator hExt hUnb hS_ββ_pos hφ_mem hη_mem
    hZ_indep hZ_meas hZ_ident hZ_indep_ext hβ_meas hβ_int_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob
    hM_meas h_eff_meas
  have hPD := posDef_inv_smul_add_of_posSemidef_of_posDef hExt.rho_pos hExt.posSemidef hS_ββ_pos
  have hB_psd : B.PosSemidef := by
    dsimp only [B]
    rw [← dataFusedRALCov_fusionGainMatrix_eq_dataFusedEfficiencyBound P₀ φ_eff η_eff hPD]
    exact posSemidef_dataFusedRALCov P₀ φ_eff η_eff hExt.posSemidef hExt.rho_pos M
  have hshift_raw :=
    h_unb.continuous_comp (continuous_id.add (continuous_const (y := M.toEuclideanLin c)))
  have hmap : (multivariateGaussian 0 B).map (fun x ↦ x + M.toEuclideanLin c) =
      multivariateGaussian (M.toEuclideanLin c) B := by
    simpa [one_mul, mul_one] using
      TauCeti.Probability.map_affine_multivariateGaussian 0 hB_psd (1 : Matrix I I ℝ)
        (M.toEuclideanLin c)
  have hpm : (⟨(multivariateGaussian 0 B).map (fun x ↦ x + M.toEuclideanLin c), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(multivariateGaussian (M.toEuclideanLin c) B).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans Measure.map_id.symm)
  have hshift : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω) (S_τβ_hat n ω)
        (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) + M.toEuclideanLin c)
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian (M.toEuclideanLin c) B) :=
    ⟨hshift_raw.forall_aemeasurable, aemeasurable_id, hpm ▸ hshift_raw.tendsto⟩
  have h_meas_shift (n : ℕ) : AEMeasurable (fun ω ↦ √(n : ℝ) •
      (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω)
        (β_tilde_unb n ω + (√(n : ℝ))⁻¹ • c) (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ -
        τ P₀)) (ℙn n) :=
    ((aemeasurable_dataFusedEfficientEstimator (hτ_int_meas n) (hβ_int_meas n)
      ((hβ_meas n).add_const _) (hS_τβ_meas n) (hS_ββ_meas n) (hS₁_meas n)).sub_const
      (τ P₀)).const_smul √(n : ℝ)
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hshift h_meas_shift fun ε hε ↦ ?_
  let K : ℝ := (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * (‖c‖ + 1) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := ε / K
  have hδ_pos : 0 < δ := div_pos hε hK_pos
  have hsum : Tendsto (fun n ↦ ∑ p : I × J, (ℙn n).real {ω | δ ≤
      |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|})
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum (Finset.univ : Finset (I × J)) fun p _ ↦
        tendsto_measureReal_fusionGainMatrix_sub_ge hPD h_τβ_prob h_ββ_prob
          (fun j₁ j₂ _ hδ' ↦ hExt.tendsto_cov_est j₁ j₂ hδ') p.1 p.2 hδ_pos
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with n hn
  calc (ℙn n).real {ω | ε ≤ dist (√(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω)
          (β_int n ω) (β_tilde_unb n ω + (√(n : ℝ))⁻¹ • c) (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ - τ P₀))
          (√(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω)
            (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) + M.toEuclideanLin c)}
      ≤ (ℙn n).real (⋃ p : I × J, {ω | δ ≤ |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|}) := by
        refine measureReal_mono fun ω hω ↦ ?_
        simp only [mem_ofPred_eq, Set.mem_iUnion, dist_eq_norm] at hω ⊢
        by_contra! hlt
        set M_hat := fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ
        have hdiff : √(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω)
              (β_tilde_unb n ω + (√(n : ℝ))⁻¹ • c) (S_τβ_hat n ω) (S_ββ_hat n ω)
              (S₁_hat n ω) ρ - τ P₀) -
            (√(n : ℝ) • (dataFusedEfficientEstimator (τ_int n ω) (β_int n ω) (β_tilde_unb n ω)
              (S_τβ_hat n ω) (S_ββ_hat n ω) (S₁_hat n ω) ρ - τ P₀) + M.toEuclideanLin c) =
            (M_hat - M).toEuclideanLin c := by
          rw [dataFusedEfficientEstimator_add_bias, add_sub_right_comm, smul_add,
            sqrt_n_smul_dataFusedAsymptoticBias_inv_sqrt hn, add_sub_add_left_eq_sub,
            dataFusedAsymptoticBias_def, map_sub, LinearMap.sub_apply]
        have hsum_abs : ∑ i : I, ∑ j : J, |M_hat i j - M i j| ≤
            (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * δ := by
          have hle : ∑ i : I, ∑ j : J, |M_hat i j - M i j| ≤ ∑ _i : I, ∑ _j : J, δ :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ (hlt (i, j)).le
          simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hle
        have hnorm : ‖(M_hat - M).toEuclideanLin c‖ ≤
            ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * δ) * ‖c‖ :=
          (norm_toEuclideanLin_le_sum_abs (M_hat - M) c).trans
            (mul_le_mul_of_nonneg_right hsum_abs (norm_nonneg c))
        have hbound : ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * δ) * ‖c‖ < ε := by
          have hltK : (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * ‖c‖ < K := by
            have h1 : (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * ‖c‖ ≤
                (Fintype.card I : ℝ) * (Fintype.card J : ℝ) * (‖c‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            dsimp only [K]; linarith
          calc ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * δ) * ‖c‖
              = δ * ((Fintype.card I : ℝ) * (Fintype.card J : ℝ) * ‖c‖) := by ring
            _ < δ * K := mul_lt_mul_of_pos_left hltK hδ_pos
            _ = ε := div_mul_cancel₀ ε hK_pos.ne'
        rw [hdiff] at hω
        linarith
    _ ≤ ∑ p : I × J, (ℙn n).real {ω | δ ≤ |fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω)
          (S₁_hat n ω) ρ p.1 p.2 - M p.1 p.2|} := measureReal_iUnion_fintype_le _

end TuningAndLocalBias

end Papers.arxiv_2210_00200
