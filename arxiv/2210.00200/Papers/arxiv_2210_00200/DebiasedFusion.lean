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

public import Papers.arxiv_2210_00200.DataFusedRAL
public import Papers.arxiv_2210_00200.GaussianFusionCLT

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Section 4: Population Heterogeneity and Continuous Hadamard-Weighted Adaptive Fusion

This module formalizes Section 4 (`EFusion.tex` lines 655–696; `Supp-EFusion.tex` lines 483–521)
of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao, *"Semiparametric Efficient Fusion of Individual
Data and Summary Statistics"* (`arXiv:2210.00200v7`):
1. **Population Heterogeneity, Asymptotic Bias, Transportable Set $\mathcal{A}$, and Oracle
   Estimator (`EFusion.tex` lines 657–673)**.
2. **Continuous Hadamard-Weighted Adaptive Fusion (`EFusion.tex` lines 674–695)**:
   `adaptiveWeightSq`, `adaptiveWeight`, `adaptiveWeightDiag`, `adaptiveHadamardFactor`,
   `hadamardProd`, `adaptiveDenominator`, `adaptiveFusionGainMatrix`, `adaptiveFusionEstimator`,
   and `adaptiveEfficiencyBoundEst`.
3. **Positive Definiteness, Continuity, and Measurability (`EFusion.tex` line 673)**.

All results are proved under standard Lean axioms.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. Population Heterogeneity, Asymptotic Bias, Transportable Set $\mathcal{A}$, and Oracle -/
section UnbiasedSetAndScalarBias
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
  (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
  (P₀ : Measure 𝒵) (P₁ : Measure 𝒲)
/-- **External summary heterogeneity vector $h = \beta(P_1) - \beta(P_0)$
(`EFusion.tex` line 662)**. -/
@[expose] noncomputable def externalSummaryBias : EuclideanSpace ℝ J := β₁ P₁ - β₀ P₀
/-- Definitional unfolding of `externalSummaryBias`. -/
theorem externalSummaryBias_def : externalSummaryBias β₀ β₁ P₀ P₁ = β₁ P₁ - β₀ P₀ := rfl
/-- Coordinate evaluation of `externalSummaryBias`. -/
@[simp, grind =] theorem externalSummaryBias_apply (j : J) :
    (externalSummaryBias β₀ β₁ P₀ P₁).ofLp j = (β₁ P₁).ofLp j - (β₀ P₀).ofLp j := rfl
/-- `externalSummaryBias` vanishes if and only if `IsUnbiasedSummary` holds. -/
theorem externalSummaryBias_eq_zero_iff {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} {P₁ : Measure 𝒲} :
    externalSummaryBias β₀ β₁ P₀ P₁ = 0 ↔ IsUnbiasedSummary β₀ β₁ P₀ P₁ := by
  rw [externalSummaryBias_def, sub_eq_zero, eq_comm, isUnbiasedSummary_iff]
/-- **Transportable external summary index set $\mathcal{A}$ (`EFusion.tex` line 668)**. -/
@[expose] def unbiasedSummarySet : Set J := {j : J | (β₀ P₀).ofLp j = (β₁ P₁).ofLp j}
/-- Membership in `unbiasedSummarySet`. -/
@[simp, grind =] theorem mem_unbiasedSummarySet_iff {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} {P₁ : Measure 𝒲} {j : J} :
    j ∈ unbiasedSummarySet β₀ β₁ P₀ P₁ ↔ (β₀ P₀).ofLp j = (β₁ P₁).ofLp j := Iff.rfl
/-- Characterization of `unbiasedSummarySet` via zero coordinates of `externalSummaryBias`. -/
theorem mem_unbiasedSummarySet_iff_bias_eq_zero {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} {P₁ : Measure 𝒲} {j : J} :
    j ∈ unbiasedSummarySet β₀ β₁ P₀ P₁ ↔ (externalSummaryBias β₀ β₁ P₀ P₁).ofLp j = 0 := by
  rw [mem_unbiasedSummarySet_iff, externalSummaryBias_apply, sub_eq_zero, eq_comm]
/-- Subvector restriction $v_A \in \mathbb{R}^A$ to $A \subseteq J$. -/
@[expose] noncomputable def restrictSubvector (A : Set J) (v : EuclideanSpace ℝ J) :
    EuclideanSpace ℝ ↥A := toLp 2 (fun j : ↥A ↦ v.ofLp j.1)
/-- Coordinate evaluation of `restrictSubvector`. -/
@[simp, grind =] theorem restrictSubvector_apply (A : Set J) (v : EuclideanSpace ℝ J) (j : ↥A) :
    (restrictSubvector A v).ofLp j = v.ofLp j.1 := rfl
/-- Column submatrix restriction $S_{\tau\beta}|_A : \mathrm{Matrix}\ I\ A\ \mathbb{R}$. -/
@[expose] def restrictCols (A : Set J) (S_τβ : Matrix I J ℝ) : Matrix I ↥A ℝ :=
  fun i j ↦ S_τβ i j.1
/-- Entrywise evaluation of `restrictCols`. -/
@[simp, grind =] theorem restrictCols_apply (A : Set J) (S_τβ : Matrix I J ℝ) (i : I) (j : ↥A) :
    restrictCols A S_τβ i j = S_τβ i j.1 := rfl
/-- Principal submatrix restriction $S|_{A \times A} : \mathrm{Matrix}\ A\ A\ \mathbb{R}$. -/
@[expose] def restrictPrincipal (A : Set J) (S : Matrix J J ℝ) : Matrix ↥A ↥A ℝ :=
  fun j₁ j₂ ↦ S j₁.1 j₂.1
/-- Entrywise evaluation of `restrictPrincipal`. -/
@[simp, grind =] theorem restrictPrincipal_apply (A : Set J) (S : Matrix J J ℝ) (j₁ j₂ : ↥A) :
    restrictPrincipal A S j₁ j₂ = S j₁.1 j₂.1 := rfl
/-- On the transportable set $\mathcal{A}$, $\beta(P_1)|_{\mathcal{A}} =
\beta(P_0)|_{\mathcal{A}}$. -/
theorem restrictSubvector_unbiasedSummarySet_eq :
    restrictSubvector (unbiasedSummarySet β₀ β₁ P₀ P₁) (β₁ P₁) =
      restrictSubvector (unbiasedSummarySet β₀ β₁ P₀ P₁) (β₀ P₀) := by
  ext ⟨j, hj⟩; exact hj.symm
/-- On the transportable set $\mathcal{A}$, the restricted heterogeneity vector vanishes. -/
@[simp] theorem restrictSubvector_unbiasedSummarySet_bias_eq_zero :
    restrictSubvector (unbiasedSummarySet β₀ β₁ P₀ P₁) (externalSummaryBias β₀ β₁ P₀ P₁) = 0 := by
  ext ⟨j, hj⟩; simp [mem_unbiasedSummarySet_iff.mp hj]
/-- Scalar fusion gain multiplier $M(\rho) = \sigma_{\tau\beta} / (\sigma_1 / \rho +
\sigma_{\beta\beta})$ (`EFusion.tex` lines 660–662). -/
@[expose] noncomputable def scalarFusionGain (σ_τβ σ_ββ σ₁ ρ : ℝ) : ℝ := σ_τβ / (σ₁ / ρ + σ_ββ)
/-- Scalar asymptotic bias $M(\rho) h$ (`EFusion.tex` lines 660–662). -/
@[expose] noncomputable def scalarAsymptoticBias (σ_τβ σ_ββ σ₁ ρ b_star : ℝ) : ℝ :=
  scalarFusionGain σ_τβ σ_ββ σ₁ ρ * b_star
/-- As $\rho \to +\infty$, `scalarFusionGain σ_τβ σ_ββ σ₁ ρ` converges to `σ_τβ / σ_ββ`. -/
theorem tendsto_scalarFusionGain_atTop {σ_τβ σ_ββ σ₁ : ℝ} (hβ : σ_ββ ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ scalarFusionGain σ_τβ σ_ββ σ₁ ρ) atTop (𝓝 (σ_τβ / σ_ββ)) := by
  have hden : Tendsto (fun ρ : ℝ ↦ σ₁ / ρ + σ_ββ) atTop (𝓝 (0 + σ_ββ)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at hden; exact tendsto_const_nhds.div hden hβ
/-- As $\rho \to +\infty$, `scalarAsymptoticBias` converges to `(σ_τβ / σ_ββ) * b_star`. -/
theorem tendsto_scalarAsymptoticBias_atTop {σ_τβ σ_ββ σ₁ b_star : ℝ} (hβ : σ_ββ ≠ 0) :
    Tendsto (fun ρ : ℝ ↦ scalarAsymptoticBias σ_τβ σ_ββ σ₁ ρ b_star) atTop
      (𝓝 ((σ_τβ / σ_ββ) * b_star)) := (tendsto_scalarFusionGain_atTop hβ).mul_const b_star
/-- **Bias amplification property** under heterogeneity (`EFusion.tex` lines 660–662). -/
theorem biasParadox_amplification {σ_τβ σ_ββ σ₁ b_star K : ℝ} (hβ_pos : 0 < σ_ββ)
    (hβ_small : σ_ββ < |σ_τβ * b_star| / (max K 0 + 1)) :
    ∀ᶠ ρ : ℝ in atTop, K < |scalarAsymptoticBias σ_τβ σ_ββ σ₁ ρ b_star| := by
  have h1 : max K 0 + 1 < |(σ_τβ / σ_ββ) * b_star| := by
    rw [div_mul_eq_mul_div, abs_div, abs_of_pos hβ_pos]
    exact (lt_div_iff₀ hβ_pos).mpr (by linarith [(lt_div_iff₀ (by positivity)).mp hβ_small])
  exact ((continuous_abs.tendsto _).comp (tendsto_scalarAsymptoticBias_atTop
    hβ_pos.ne')).eventually (lt_mem_nhds (by linarith [le_max_left K 0]))
end UnbiasedSetAndScalarBias

section OracleBoundsAndEstimators
variable {𝒵 𝒲 I J : Type*} [MeasurableSpace 𝒵] [MeasurableSpace 𝒲] [Fintype J]
  (β₀ : Measure 𝒵 → EuclideanSpace ℝ J) (β₁ : Measure 𝒲 → EuclideanSpace ℝ J)
  (P₀ : Measure 𝒵) (P₁ : Measure 𝒲) (A : Set J) (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
  (S_ββ S₁ : Matrix J J ℝ) (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
  (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ)
/-- **Subset efficiency bound $B^A$ (`EFusion.tex` line 670)**. -/
noncomputable def subsetEfficiencyBound : Matrix I I ℝ :=
  @dataFusedEfficiencyBound I ↥A (@Fintype.ofFinite ↥A Subtype.finite)
    (Classical.typeDecidableEq ↥A) S_ττ (restrictCols A S_τβ) (restrictPrincipal A S_ββ)
    (restrictPrincipal A S₁) ρ
/-- Definitional unfolding of `subsetEfficiencyBound`. -/
theorem subsetEfficiencyBound_def :
    subsetEfficiencyBound A S_ττ S_τβ S_ββ S₁ ρ =
      @dataFusedEfficiencyBound I ↥A (@Fintype.ofFinite ↥A Subtype.finite)
        (Classical.typeDecidableEq ↥A) S_ττ (restrictCols A S_τβ) (restrictPrincipal A S_ββ)
        (restrictPrincipal A S₁) ρ := by
  unfold subsetEfficiencyBound; rfl
/-- **Subset data-fused efficient estimator $\hat{\tau}_{\mathrm{e}}^A$
(`EFusion.tex` lines 669–670)**. -/
noncomputable def subsetEfficientEstimator : EuclideanSpace ℝ I :=
  @dataFusedEfficientEstimator I ↥A (@Fintype.ofFinite ↥A Subtype.finite)
    (Classical.typeDecidableEq ↥A) τ_int (restrictSubvector A β_int)
    (restrictSubvector A β_tilde) (restrictCols A S_τβ_hat) (restrictPrincipal A S_ββ_hat)
    (restrictPrincipal A S₁_hat) ρ
/-- Definitional unfolding of `subsetEfficientEstimator`. -/
theorem subsetEfficientEstimator_def :
    subsetEfficientEstimator A τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      @dataFusedEfficientEstimator I ↥A (@Fintype.ofFinite ↥A Subtype.finite)
        (Classical.typeDecidableEq ↥A) τ_int (restrictSubvector A β_int)
        (restrictSubvector A β_tilde) (restrictCols A S_τβ_hat) (restrictPrincipal A S_ββ_hat)
        (restrictPrincipal A S₁_hat) ρ := by
  unfold subsetEfficientEstimator; rfl
/-- **Oracle efficiency bound $B^{\mathcal{A}}$ (`EFusion.tex` line 670)**. -/
@[expose] noncomputable def oracleEfficiencyBound : Matrix I I ℝ :=
  subsetEfficiencyBound (unbiasedSummarySet β₀ β₁ P₀ P₁) S_ττ S_τβ S_ββ S₁ ρ
/-- **Oracle data-fused estimator $\hat{\tau}_{\mathrm{orc}}$ (`EFusion.tex` line 670)**. -/
@[expose] noncomputable def oracleEfficientEstimator : EuclideanSpace ℝ I :=
  subsetEfficientEstimator (unbiasedSummarySet β₀ β₁ P₀ P₁) τ_int β_int β_tilde S_τβ_hat
    S_ββ_hat S₁_hat ρ
/-- When $A = \emptyset$, `subsetEfficiencyBound` reduces to $S_{\tau\tau}$. -/
@[simp] theorem subsetEfficiencyBound_empty :
    subsetEfficiencyBound (∅ : Set J) S_ττ S_τβ S_ββ S₁ ρ = S_ττ := by
  ext i₁ i₂; simp [subsetEfficiencyBound_def, dataFusedEfficiencyBound_apply, Matrix.mul_apply]
/-- When $A = \emptyset$, `subsetEfficientEstimator` reduces to
$\hat{\tau}_{\mathrm{e}}^{\mathrm{I}}$. -/
@[simp] theorem subsetEfficientEstimator_empty :
    subsetEfficientEstimator (∅ : Set J) τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ =
      τ_int := by
  ext i; simp [subsetEfficientEstimator_def, dataFusedEfficientEstimator_apply]
end OracleBoundsAndEstimators

section AsymptoticBias
variable {I J : Type*} [Fintype J] [DecidableEq J] (S_τβ : Matrix I J ℝ)
  (S_ββ S₁ : Matrix J J ℝ) (τ_int τ₀ : EuclideanSpace ℝ I)
  (β_int β_tilde β_tilde_unb : EuclideanSpace ℝ J) (S_τβ_hat : Matrix I J ℝ)
  (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (b_star : EuclideanSpace ℝ J)
/-- **Asymptotic bias of $\hat{\tau}_{\mathrm{e}}$ (`EFusion.tex` lines 660–662)**: $M h$. -/
noncomputable def dataFusedAsymptoticBias : EuclideanSpace ℝ I :=
  (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin b_star
/-- Definitional unfolding of `dataFusedAsymptoticBias`. -/
theorem dataFusedAsymptoticBias_def :
    dataFusedAsymptoticBias S_τβ S_ββ S₁ ρ b_star =
      (fusionGainMatrix S_τβ S_ββ S₁ ρ).toEuclideanLin b_star := by
  unfold dataFusedAsymptoticBias; rfl
/-- Coordinate evaluation of `dataFusedAsymptoticBias`. -/
@[simp, grind =] theorem dataFusedAsymptoticBias_apply (i : I) :
    (dataFusedAsymptoticBias S_τβ S_ββ S₁ ρ b_star).ofLp i =
      ∑ j : J, fusionGainMatrix S_τβ S_ββ S₁ ρ i j * b_star.ofLp j := by
  simp [dataFusedAsymptoticBias, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
/-- Zero heterogeneity vector produces zero asymptotic bias in $\hat{\tau}_{\mathrm{e}}$. -/
@[simp] theorem dataFusedAsymptoticBias_zero : dataFusedAsymptoticBias S_τβ S_ββ S₁ ρ 0 = 0 := by
  simp [dataFusedAsymptoticBias]
/-- **Exact bias-shift decomposition of $\hat{\tau}_{\mathrm{e}}$
(`EFusion.tex` lines 660–662)**. -/
theorem dataFusedEfficientEstimator_add_bias :
    dataFusedEfficientEstimator τ_int β_int (β_tilde_unb + b_star) S_τβ_hat S_ββ_hat S₁_hat ρ =
      dataFusedEfficientEstimator τ_int β_int β_tilde_unb S_τβ_hat S_ββ_hat S₁_hat ρ +
        dataFusedAsymptoticBias S_τβ_hat S_ββ_hat S₁_hat ρ b_star := by
  rw [dataFusedEfficientEstimator_def, dataFusedEfficientEstimator_def,
    dataFusedAsymptoticBias_def, sub_add_eq_sub_sub β_int β_tilde_unb b_star, map_sub]; abel
/-- **Estimation error decomposition of $\hat{\tau}_{\mathrm{e}} - \tau(P_0)$
(`EFusion.tex` lines 660–662)**. -/
theorem dataFusedEfficientEstimator_sub_target_decomp :
    dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ - τ₀ =
      (dataFusedEfficientEstimator τ_int β_int (β_tilde - b_star) S_τβ_hat S_ββ_hat S₁_hat ρ -
        τ₀) + dataFusedAsymptoticBias S_τβ_hat S_ββ_hat S₁_hat ρ b_star := by
  have h := dataFusedEfficientEstimator_add_bias τ_int β_int (β_tilde - b_star) S_τβ_hat
    S_ββ_hat S₁_hat ρ b_star
  rw [sub_add_cancel] at h; rw [h]; abel
end AsymptoticBias

section PrincipalAndSpectral
/-- Principal submatrix of a positive-definite real matrix is positive definite. -/
theorem posDef_restrictPrincipal {J : Type*} {A : Set J} {S : Matrix J J ℝ} (hS : S.PosDef) :
    (restrictPrincipal A S).PosDef := hS.submatrix Subtype.val_injective
/-- Spectral lower bound for a positive-definite real matrix: there exists `μ > 0` such that
`μ * ∑ j, (v j) ^ 2 ≤ v ⬝ᵥ W₀ *ᵥ v` for all `v : J → ℝ`. -/
theorem exists_pos_smul_sum_sq_le_dotProduct_mulVec {J : Type*} [Fintype J] [Nonempty J]
    {W₀ : Matrix J J ℝ} (hW₀ : W₀.PosDef) :
    ∃ μ > 0, ∀ v : J → ℝ, μ * ∑ j : J, (v j) ^ 2 ≤ v ⬝ᵥ W₀ *ᵥ v := by
  classical
  have h_herm : W₀.IsHermitian := hW₀.isHermitian
  let lam : J → ℝ := h_herm.eigenvalues
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  refine ⟨μ, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ hW₀.eigenvalues_pos j,
    fun v ↦ ?_⟩
  let U : Matrix J J ℝ := (h_herm.eigenvectorUnitary : Matrix J J ℝ); let w : J → ℝ := Uᵀ *ᵥ v
  have hU_mul : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self h_herm.eigenvectorUnitary
  have hW_eq : W₀ = U * diagonal lam * Uᵀ := by
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h_herm.spectral_theorem
  have hquad : v ⬝ᵥ W₀ *ᵥ v = ∑ j : J, lam j * (w j) ^ 2 := by
    rw [hW_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    change v ⬝ᵥ U *ᵥ (diagonal lam *ᵥ w) = _
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnorm : ∑ j : J, (v j) ^ 2 = ∑ j : J, (w j) ^ 2 := by
    have hw_dot : w ⬝ᵥ w = v ⬝ᵥ v := by
      rw [show w ⬝ᵥ w = (v ᵥ* U) ⬝ᵥ (Uᵀ *ᵥ v) by simp [w, Matrix.mulVec_transpose],
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU_mul, Matrix.one_mulVec]
    simpa [dotProduct, sq] using hw_dot.symm
  rw [hnorm, hquad, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le lam (Finset.mem_univ j)) (sq_nonneg _)
/-- Restricting `ExternalSummaryAssumption` to a coordinate subset `A : Set J` via
`restrictSubvector A` and `restrictPrincipal A`. -/
theorem externalSummaryAssumption_restrictSubvector {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)] {J : Type*} [Fintype J]
    [DecidableEq J] (A : Set J) [Fintype ↥A] [DecidableEq ↥A] {m : ℕ → ℕ} {ρ : ℝ}
    {β₁ : EuclideanSpace ℝ J} {S₁ : Matrix J J ℝ} {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    (hExt : ExternalSummaryAssumption m ρ β₁ S₁ ℙn β_tilde S₁_hat) :
    ExternalSummaryAssumption m ρ (restrictSubvector A β₁) (restrictPrincipal A S₁) ℙn
      (fun n ω ↦ restrictSubvector A (β_tilde n ω))
      (fun n ω ↦ restrictPrincipal A (S₁_hat n ω)) := by
  let R_A : Matrix ↥A J ℝ := Matrix.of fun j k ↦ if j.1 = k then 1 else 0
  have hR_apply (v : EuclideanSpace ℝ J) : R_A.toEuclideanLin v = restrictSubvector A v := by
    ext j; simp [R_A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, restrictSubvector_apply]
  have hR_cov : R_A * S₁ * R_Aᵀ = restrictPrincipal A S₁ := by
    ext j₁ j₂; simp [R_A, Matrix.mul_apply, restrictPrincipal_apply]
  have hcomp := tendstoInDistribution_toEuclideanLin_multivariateGaussian hExt.posSemidef R_A
    hExt.tendstoInDistribution_sqrt_m
  simp only [map_zero, hR_cov] at hcomp
  have h_eq : (fun n ω ↦ R_A.toEuclideanLin (√(m n : ℝ) • (β_tilde n ω - β₁))) =
      fun n ω ↦ √(m n : ℝ) • (restrictSubvector A (β_tilde n ω) - restrictSubvector A β₁) :=
    funext fun n ↦ funext fun ω ↦ by
      ext j; simp only [hR_apply, restrictSubvector_apply, PiLp.smul_apply, PiLp.sub_apply]
  rw [h_eq] at hcomp
  exact externalSummaryAssumption_iff.mpr ⟨hExt.rho_pos, hExt.posSemidef.submatrix Subtype.val,
    hExt.tendsto_ratio, hcomp, fun j₁ j₂ _ hε ↦ hExt.tendsto_cov_est j₁.1 j₂.1 hε⟩
/-- Restriction of a Euclidean vector to a coordinate subset does not increase norm. -/
theorem norm_restrictSubvector_le {J : Type*} [Fintype J] (A : Set J) [Fintype ↥A]
    (v : EuclideanSpace ℝ J) : ‖restrictSubvector A v‖ ≤ ‖v‖ := by
  classical
  have hsq : ‖restrictSubvector A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; simp_rw [restrictSubvector_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ A)) (p := (· ∈ A)) (fun _ ↦ by simp)
      (fun j ↦ ‖v.ofLp j‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ sq_nonneg _)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2
/-- Restriction of an asymptotically linear internal estimator to `A : Set J` preserves
asymptotic linearity on `EuclideanSpace ℝ ↥A`. -/
theorem tendsto_measureReal_restrictSubvector_lin {𝒵 J : Type*} [MeasurableSpace 𝒵]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] [Fintype J] (A : Set J) [Fintype ↥A] {P₀ : Measure 𝒵}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {η_eff : J → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {β_int : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    (h_β_lin : ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) • (β_int n ω - β₀ P₀ -
      dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)‖}) atTop (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤ ‖√(n : ℝ) • (restrictSubvector A (β_int n ω)
      - restrictSubvector A (β₀ P₀) -
      dataFusedEmpiricalInfluence P₀ (Z n ω) (fun j : ↥A ↦ η_eff j.1))‖}) atTop (𝓝 0) := by
  intro ε hε
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (h_β_lin ε hε)
  simp only [mem_ofPred_eq] at hω ⊢
  have heq : √(n : ℝ) • (restrictSubvector A (β_int n ω) - restrictSubvector A (β₀ P₀) -
      dataFusedEmpiricalInfluence P₀ (Z n ω) (fun j : ↥A ↦ η_eff j.1)) =
      restrictSubvector A (√(n : ℝ) • (β_int n ω - β₀ P₀ -
        dataFusedEmpiricalInfluence P₀ (Z n ω) η_eff)) := by
    ext j; simp [restrictSubvector_apply, dataFusedEmpiricalInfluence_apply]
  rw [heq] at hω; exact hω.trans (norm_restrictSubvector_le A _)
end PrincipalAndSpectral

/-! ### 2. Continuous Hadamard-Weighted Adaptive Fusion Definitions (`EFusion.tex` lines 674–695) -/
section AdaptiveFusionDefs
variable {I J : Type*}

/-- Squared adaptive weight $\hat{a}_j^2 = \max\{0, 1 - \lambda |\tilde{\beta}_j -
\hat{\beta}_{\mathrm{e}, j}^{\mathrm{I}}|^\alpha\}$ (`EFusion.tex` line 675). -/
@[expose] noncomputable def adaptiveWeightSq (lam α : ℝ)
    (β_int β_tilde : EuclideanSpace ℝ J) (j : J) : ℝ :=
  max 0 (1 - lam * |β_tilde.ofLp j - β_int.ofLp j| ^ α)

/-- Explicit formula for `adaptiveWeightSq`. -/
theorem adaptiveWeightSq_eq_max (lam α : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    adaptiveWeightSq lam α β_int β_tilde j =
      max 0 (1 - lam * |β_tilde.ofLp j - β_int.ofLp j| ^ α) := rfl

/-- `adaptiveWeightSq` is always nonnegative. -/
theorem adaptiveWeightSq_nonneg (lam α : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    0 ≤ adaptiveWeightSq lam α β_int β_tilde j := le_max_left 0 _

/-- When `0 ≤ lam`, `adaptiveWeightSq` is bounded above by `1`. -/
theorem adaptiveWeightSq_le_one {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ)
    (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    adaptiveWeightSq lam α β_int β_tilde j ≤ 1 := by
  refine max_le zero_le_one ?_
  linarith [mul_nonneg hlam (Real.rpow_nonneg (abs_nonneg (β_tilde.ofLp j - β_int.ofLp j)) α)]

/-- Deviation of `adaptiveWeightSq` from `1` is bounded by `lam * |β_tilde_j - β_int_j| ^ α`. -/
theorem abs_adaptiveWeightSq_sub_one_le {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ)
    (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    |adaptiveWeightSq lam α β_int β_tilde j - 1| ≤ lam * |β_tilde.ofLp j - β_int.ofLp j| ^ α := by
  rw [abs_of_nonpos (sub_nonpos.mpr (adaptiveWeightSq_le_one hlam α β_int β_tilde j)), neg_sub]
  have h : 1 - lam * |β_tilde.ofLp j - β_int.ofLp j| ^ α ≤
      adaptiveWeightSq lam α β_int β_tilde j :=
    le_max_right (0 : ℝ) _
  linarith

/-- Continuous adaptive weight $\hat{a}_j = \sqrt{\hat{a}_j^2} \in [0, 1]$
(`EFusion.tex` lines 675–676). -/
@[expose] noncomputable def adaptiveWeight (lam α : ℝ)
    (β_int β_tilde : EuclideanSpace ℝ J) (j : J) : ℝ :=
  Real.sqrt (adaptiveWeightSq lam α β_int β_tilde j)

/-- `adaptiveWeight` is always nonnegative. -/
theorem adaptiveWeight_nonneg (lam α : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    0 ≤ adaptiveWeight lam α β_int β_tilde j := Real.sqrt_nonneg _

/-- When `0 ≤ lam`, `adaptiveWeight` is bounded above by `1`. -/
theorem adaptiveWeight_le_one {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ)
    (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    adaptiveWeight lam α β_int β_tilde j ≤ 1 := by
  rw [adaptiveWeight, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt (adaptiveWeightSq_le_one hlam α β_int β_tilde j)

/-- Squaring `adaptiveWeight` recovers `adaptiveWeightSq`. -/
@[simp] theorem adaptiveWeight_sq (lam α : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    (adaptiveWeight lam α β_int β_tilde j) ^ 2 = adaptiveWeightSq lam α β_int β_tilde j :=
  Real.sq_sqrt (adaptiveWeightSq_nonneg lam α β_int β_tilde j)

/-- Characterization of when `adaptiveWeight` vanishes identically. -/
theorem adaptiveWeight_eq_zero_iff (lam α : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    adaptiveWeight lam α β_int β_tilde j = 0 ↔
      1 ≤ lam * |β_tilde.ofLp j - β_int.ofLp j| ^ α := by
  rw [adaptiveWeight, Real.sqrt_eq_zero (adaptiveWeightSq_nonneg lam α β_int β_tilde j),
    adaptiveWeightSq, max_eq_left_iff, sub_nonpos]

/-- For `0 ≤ lam`, `|adaptiveWeight - 1| ≤ |adaptiveWeightSq - 1|`. -/
theorem abs_adaptiveWeight_sub_one_le {lam : ℝ} (hlam : 0 ≤ lam) (α : ℝ)
    (β_int β_tilde : EuclideanSpace ℝ J) (j : J) :
    |adaptiveWeight lam α β_int β_tilde j - 1| ≤
      |adaptiveWeightSq lam α β_int β_tilde j - 1| := by
  have h1 := adaptiveWeight_nonneg lam α β_int β_tilde j
  have h2 := adaptiveWeight_le_one hlam α β_int β_tilde j
  have h3 := adaptiveWeightSq_le_one hlam α β_int β_tilde j
  rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos (sub_nonpos.mpr h3), neg_sub, neg_sub,
    ← adaptiveWeight_sq]
  nlinarith

/-- Diagonal squared-weight matrix $\widehat{A} = \mathrm{diag}(\hat{a}_1^2, \dots, \hat{a}_q^2)$
(`EFusion.tex` line 676). -/
@[expose] def adaptiveWeightDiag [DecidableEq J] (a : J → ℝ) : Matrix J J ℝ :=
  Matrix.diagonal fun j ↦ (a j) ^ 2

/-- Diagonal entry of `adaptiveWeightDiag`. -/
@[simp] theorem adaptiveWeightDiag_apply_eq [DecidableEq J] (a : J → ℝ) (j : J) :
    adaptiveWeightDiag a j j = (a j) ^ 2 := by simp [adaptiveWeightDiag]

/-- Off-diagonal entry of `adaptiveWeightDiag`. -/
@[simp] theorem adaptiveWeightDiag_apply_ne [DecidableEq J] (a : J → ℝ) {j k : J} (hjk : j ≠ k) :
    adaptiveWeightDiag a j k = 0 := by simp [adaptiveWeightDiag, hjk]

/-- Right multiplication by `adaptiveWeightDiag` scales column `j` by `(a j) ^ 2`. -/
theorem mul_adaptiveWeightDiag_apply [Fintype J] [DecidableEq J] (S : Matrix I J ℝ)
    (a : J → ℝ) (i : I) (j : J) :
    (S * adaptiveWeightDiag a) i j = S i j * (a j) ^ 2 := by
  simp [adaptiveWeightDiag, Matrix.mul_diagonal]

/-- Hadamard modulation matrix $I - \widehat{A} + \hat{a}\hat{a}^\top$
(`EFusion.tex` line 678). -/
@[expose] def adaptiveHadamardFactor [DecidableEq J] (a : J → ℝ) : Matrix J J ℝ :=
  1 - adaptiveWeightDiag a + Matrix.of fun j k ↦ a j * a k

/-- Diagonal entries of `adaptiveHadamardFactor` equal `1`. -/
@[simp] theorem adaptiveHadamardFactor_apply_diag [DecidableEq J] (a : J → ℝ) (j : J) :
    adaptiveHadamardFactor a j j = 1 := by simp [adaptiveHadamardFactor, adaptiveWeightDiag, sq]

/-- Off-diagonal entries of `adaptiveHadamardFactor` equal `a j * a k`. -/
@[simp] theorem adaptiveHadamardFactor_apply_ne [DecidableEq J] (a : J → ℝ) {j k : J}
    (hjk : j ≠ k) : adaptiveHadamardFactor a j k = a j * a k := by
  simp [adaptiveHadamardFactor, adaptiveWeightDiag, hjk]

/-- Symmetry of `adaptiveHadamardFactor`. -/
theorem isSymm_adaptiveHadamardFactor [DecidableEq J] (a : J → ℝ) :
    (adaptiveHadamardFactor a).IsSymm := by
  ext j k; by_cases hjk : j = k
  · subst hjk; simp
  · simp [Matrix.transpose_apply, hjk, Ne.symm hjk, mul_comm]

/-- Entrywise Hadamard product $A \odot B$ of two matrices (`EFusion.tex` line 678). -/
@[expose] def hadamardProd (A B : Matrix J J ℝ) : Matrix J J ℝ :=
  Matrix.of fun j k ↦ A j k * B j k

/-- Entrywise evaluation of `hadamardProd`. -/
@[simp] theorem hadamardProd_apply (A B : Matrix J J ℝ) (j k : J) :
    hadamardProd A B j k = A j k * B j k := rfl

/-- The Hadamard product of two symmetric matrices is symmetric. -/
theorem isSymm_hadamardProd {A B : Matrix J J ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    (hadamardProd A B).IsSymm := by
  ext j k
  simp only [Matrix.transpose_apply, hadamardProd_apply, hA.apply, hB.apply]

/-- Adaptive fusion denominator $(I - \widehat{A} + \hat{a}\hat{a}^\top) \odot
(\widehat{\Sigma}_1/\rho + \widehat{\Sigma}_{\eta\eta})$ (`EFusion.tex` line 678). -/
@[expose] noncomputable def adaptiveDenominator [DecidableEq J] (a : J → ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) : Matrix J J ℝ :=
  hadamardProd (adaptiveHadamardFactor a) (ρ⁻¹ • S₁_hat + S_ββ_hat)

/-- Entrywise evaluation of `adaptiveDenominator`. -/
@[simp] theorem adaptiveDenominator_apply [DecidableEq J] (a : J → ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (j k : J) :
    adaptiveDenominator a S_ββ_hat S₁_hat ρ j k =
      adaptiveHadamardFactor a j k * (ρ⁻¹ • S₁_hat + S_ββ_hat) j k := rfl

/-- Adaptive fusion gain matrix $\widehat{\Sigma}_{\phi\eta}\widehat{A}\{(I - \widehat{A} +
\hat{a}\hat{a}^\top) \odot (\widehat{\Sigma}_1/\rho + \widehat{\Sigma}_{\eta\eta})\}^{-1}$
(`EFusion.tex` line 678). -/
@[expose] noncomputable def adaptiveFusionGainMatrix [Fintype J] [DecidableEq J] (a : J → ℝ)
    (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) : Matrix I J ℝ :=
  S_τβ_hat * adaptiveWeightDiag a * (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹

/-- Matrix-product expansion of `adaptiveFusionGainMatrix`. -/
theorem adaptiveFusionGainMatrix_eq_mul [Fintype J] [DecidableEq J] (a : J → ℝ)
    (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) :
    adaptiveFusionGainMatrix a S_τβ_hat S_ββ_hat S₁_hat ρ =
      S_τβ_hat * adaptiveWeightDiag a * (adaptiveDenominator a S_ββ_hat S₁_hat ρ)⁻¹ := rfl

/-- **Continuous Hadamard-weighted adaptive fusion estimator $\hat{\tau}_{\mathrm{adf}}$**
(Equation `\label{adaptive fusion formula}`, `EFusion.tex` line 678). -/
@[expose] noncomputable def adaptiveFusionEstimator [Fintype J] [DecidableEq J] (lam α : ℝ)
    (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
    (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) : EuclideanSpace ℝ I :=
  τ_int - (adaptiveFusionGainMatrix (adaptiveWeight lam α β_int β_tilde)
    S_τβ_hat S_ββ_hat S₁_hat ρ).toEuclideanLin (β_int - β_tilde)

/-- Coordinate evaluation of `adaptiveFusionEstimator`. -/
theorem adaptiveFusionEstimator_apply [Fintype J] [DecidableEq J] (lam α : ℝ)
    (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
    (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (i : I) :
    (adaptiveFusionEstimator lam α τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ).ofLp i =
      τ_int.ofLp i - ∑ j : J, adaptiveFusionGainMatrix (adaptiveWeight lam α β_int β_tilde)
        S_τβ_hat S_ββ_hat S₁_hat ρ i j * (β_int.ofLp j - β_tilde.ofLp j) := by
  simp [adaptiveFusionEstimator, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

/-- **Adaptive asymptotic variance estimator $\widehat{B}_{\mathrm{adf}}$**
(`EFusion.tex` line 694). -/
@[expose] noncomputable def adaptiveEfficiencyBoundEst [Fintype J] [DecidableEq J] (lam α : ℝ)
    (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ)
    (ρ : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) : Matrix I I ℝ :=
  S_ττ_hat - S_τβ_hat * adaptiveWeightDiag (adaptiveWeight lam α β_int β_tilde) *
    (adaptiveDenominator (adaptiveWeight lam α β_int β_tilde) S_ββ_hat S₁_hat ρ)⁻¹ *
    adaptiveWeightDiag (adaptiveWeight lam α β_int β_tilde) * S_τβ_hatᵀ

/-- Matrix expansion of `adaptiveEfficiencyBoundEst`. -/
theorem adaptiveEfficiencyBoundEst_eq_sub [Fintype J] [DecidableEq J] (lam α : ℝ)
    (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ)
    (ρ : ℝ) (β_int β_tilde : EuclideanSpace ℝ J) :
    adaptiveEfficiencyBoundEst lam α S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ β_int β_tilde =
      S_ττ_hat - S_τβ_hat * adaptiveWeightDiag (adaptiveWeight lam α β_int β_tilde) *
        (adaptiveDenominator (adaptiveWeight lam α β_int β_tilde) S_ββ_hat S₁_hat ρ)⁻¹ *
        adaptiveWeightDiag (adaptiveWeight lam α β_int β_tilde) * S_τβ_hatᵀ := rfl
end AdaptiveFusionDefs

/-! ### 3. Positive Definiteness, Continuity, and Measurability -/
section PosDefContinuityMeasurability
variable {I J : Type*}

/-- Exact quadratic-form decomposition for the Hadamard product with `adaptiveHadamardFactor`. -/
theorem dotProduct_mulVec_hadamardProd_adaptiveHadamardFactor [Fintype J] [DecidableEq J]
    (a : J → ℝ) (M : Matrix J J ℝ) (v : J → ℝ) :
    v ⬝ᵥ hadamardProd (adaptiveHadamardFactor a) M *ᵥ v =
      ∑ j : J, (1 - (a j) ^ 2) * M j j * (v j) ^ 2 +
        (fun j ↦ a j * v j) ⬝ᵥ M *ᵥ (fun j ↦ a j * v j) := by
  have hentry (j k : J) :
      adaptiveHadamardFactor a j k = (if j = k then 1 - (a j) ^ 2 else 0) + a j * a k := by
    by_cases hjk : j = k
    · subst hjk; simp [sq]
    · simp [hjk]
  simp only [dotProduct, Matrix.mulVec, hadamardProd, Matrix.of_apply, hentry, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hdiag : ∑ k : J, v j * ((if j = k then 1 - (a j) ^ 2 else 0) * M j k * v k) =
      (1 - (a j) ^ 2) * M j j * (v j) ^ 2 := by
    rw [Finset.sum_eq_single j]
    · simp [sq]; ring
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [← hdiag, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Diagonal entries of a real positive definite matrix are strictly positive. -/
theorem posDef_diag_pos {M : Matrix J J ℝ} (hM : M.PosDef) (j : J) : 0 < M j j :=
  hM.diag_pos

/-- For `a : J → [0, 1]` and `M.PosDef`, `(I - A + a aᵀ) ⊙ M` is positive definite. -/
theorem posDef_hadamardProd_adaptiveHadamardFactor [Finite J] [DecidableEq J]
    {a : J → ℝ} (ha : ∀ j : J, 0 ≤ a j ∧ a j ≤ 1) {M : Matrix J J ℝ} (hM : M.PosDef) :
    (hadamardProd (adaptiveHadamardFactor a) M).PosDef := by
  cases nonempty_fintype J
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v hv ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm]
    exact isSymm_hadamardProd (isSymm_adaptiveHadamardFactor a)
      (Matrix.isHermitian_iff_isSymm.mp hM.isHermitian)
  · rw [star_trivial, dotProduct_mulVec_hadamardProd_adaptiveHadamardFactor]
    have hdiag_nn (j : J) : 0 ≤ (1 - (a j) ^ 2) * M j j * (v j) ^ 2 :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr (by nlinarith [(ha j).1, (ha j).2]))
        (posDef_diag_pos hM j).le) (sq_nonneg _)
    have hsum_nn : 0 ≤ ∑ j : J, (1 - (a j) ^ 2) * M j j * (v j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ hdiag_nn j
    have hquad_nn : 0 ≤ (fun j ↦ a j * v j) ⬝ᵥ M *ᵥ (fun j ↦ a j * v j) := by
      simpa [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg (fun j ↦ a j * v j)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv
    by_cases ha1 : a j₀ = 1
    · have hav_ne : (fun j ↦ a j * v j) ≠ 0 := fun h0 ↦ by
        have := congrFun h0 j₀; simp only [ha1, one_mul, Pi.zero_apply] at this; exact hj₀ this
      have hquad_pos : 0 < (fun j ↦ a j * v j) ⬝ᵥ M *ᵥ (fun j ↦ a j * v j) := by
        simpa [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hav_ne
      linarith
    · have hterm_pos : 0 < (1 - (a j₀) ^ 2) * M j₀ j₀ * (v j₀) ^ 2 :=
        mul_pos (mul_pos (by nlinarith [(ha j₀).1, lt_of_le_of_ne (ha j₀).2 ha1])
          (posDef_diag_pos hM j₀)) (sq_pos_of_ne_zero hj₀)
      have hsum_pos : 0 < ∑ j : J, (1 - (a j) ^ 2) * M j j * (v j) ^ 2 :=
        lt_of_lt_of_le hterm_pos (Finset.single_le_sum (fun j _ ↦ hdiag_nn j) (Finset.mem_univ j₀))
      linarith

/-- Positive definiteness of `adaptiveDenominator` whenever `a_j ∈ [0, 1]` and
`ρ⁻¹ • S₁_hat + S_ββ_hat` is positive definite. -/
theorem posDef_adaptiveDenominator [Finite J] [DecidableEq J] {a : J → ℝ}
    (ha : ∀ j : J, 0 ≤ a j ∧ a j ≤ 1) {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ}
    (hM : (ρ⁻¹ • S₁_hat + S_ββ_hat).PosDef) :
    (adaptiveDenominator a S_ββ_hat S₁_hat ρ).PosDef :=
  posDef_hadamardProd_adaptiveHadamardFactor ha hM

/-- Matrix inversion is continuous at any real positive definite matrix. -/
theorem continuousAt_matrix_inv_of_posDef [Fintype J] [DecidableEq J] {M : Matrix J J ℝ}
    (hM : M.PosDef) : ContinuousAt (Inv.inv : Matrix J J ℝ → Matrix J J ℝ) M :=
  continuousAt_matrix_inv M (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hM.det_pos.ne')

/-- Continuity at a point for rectangular real matrix multiplication. -/
theorem continuousAt_matrix_mul {X m n p : Type*} [TopologicalSpace X] [Fintype n]
    {A : X → Matrix m n ℝ} {B : X → Matrix n p ℝ} {x : X}
    (hA : ContinuousAt A x) (hB : ContinuousAt B x) :
    ContinuousAt (fun y ↦ A y * B y) x :=
  continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun k ↦ by
    simp only [Matrix.mul_apply]
    exact tendsto_finsetSum Finset.univ fun j _ ↦
      continuous_mul.continuousAt.comp
        (((continuous_apply_apply i j).continuousAt.comp hA).prodMk
          ((continuous_apply_apply j k).continuousAt.comp hB))

/-- Continuity of the squared-weight diagonal matrix `adaptiveWeightDiag`. -/
theorem continuous_adaptiveWeightDiag [DecidableEq J] :
    Continuous (adaptiveWeightDiag (J := J)) := by
  refine continuous_matrix fun j k ↦ ?_
  by_cases hjk : j = k
  · subst hjk
    simpa [adaptiveWeightDiag, Function.comp_def] using (continuous_pow 2).comp (continuous_apply j)
  · simpa [adaptiveWeightDiag, hjk] using continuous_const

/-- Continuity of the Hadamard weight factor `adaptiveHadamardFactor`. -/
theorem continuous_adaptiveHadamardFactor [DecidableEq J] :
    Continuous (adaptiveHadamardFactor (J := J)) := by
  refine continuous_matrix fun j k ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simpa [adaptiveHadamardFactor_apply_diag] using continuous_const
  · simpa [adaptiveHadamardFactor_apply_ne _ hjk, Function.comp_def] using
      continuous_mul.comp ((continuous_apply j).prodMk (continuous_apply k))

/-- Continuity of the entrywise Hadamard product `hadamardProd`. -/
theorem continuous_hadamardProd :
    Continuous (fun p : Matrix J J ℝ × Matrix J J ℝ ↦ hadamardProd p.1 p.2) :=
  continuous_matrix fun j k ↦
    ((continuous_apply_apply j k).comp continuous_fst).mul
      ((continuous_apply_apply j k).comp continuous_snd)

private lemma continuous_adaptiveWeight {lam α : ℝ} (hα : 0 < α) :
    Continuous (fun p : EuclideanSpace ℝ J × EuclideanSpace ℝ J ↦
      adaptiveWeight lam α p.1 p.2) := by
  refine continuous_pi fun j ↦ Real.continuous_sqrt.comp ?_
  have hdiff : Continuous (fun p : EuclideanSpace ℝ J × EuclideanSpace ℝ J ↦
      |p.2.ofLp j - p.1.ofLp j|) :=
    continuous_abs.comp
      (((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)).sub
        ((continuous_apply j).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)))
  exact continuous_const.max (continuous_const.sub
    (continuous_const.mul ((Real.continuous_rpow_const hα.le).comp hdiff)))

private abbrev AdapEstArg (I J : Type*) :=
  EuclideanSpace ℝ I × EuclideanSpace ℝ J × EuclideanSpace ℝ J ×
    Matrix I J ℝ × Matrix J J ℝ × Matrix J J ℝ

/-- **Continuity of the adaptive fusion estimator (`EFusion.tex` line 673)**: for fixed `0 ≤ lam`,
`0 < α`, and `ρ`, `adaptiveFusionEstimator` is continuous at every point where
`ρ⁻¹ • S₁_hat + S_ββ_hat` is positive definite. -/
theorem continuousAt_adaptiveFusionEstimator [Fintype J] [DecidableEq J]
    {lam α ρ : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α)
    {p : EuclideanSpace ℝ I × EuclideanSpace ℝ J × EuclideanSpace ℝ J ×
      Matrix I J ℝ × Matrix J J ℝ × Matrix J J ℝ}
    (hPos : (ρ⁻¹ • p.2.2.2.2.2 + p.2.2.2.2.1).PosDef) :
    ContinuousAt (fun q : EuclideanSpace ℝ I × EuclideanSpace ℝ J × EuclideanSpace ℝ J ×
        Matrix I J ℝ × Matrix J J ℝ × Matrix J J ℝ ↦
      adaptiveFusionEstimator lam α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ) p := by
  let a_fn (q : AdapEstArg I J) := adaptiveWeight lam α q.2.1 q.2.2.1
  have ha_cont : Continuous a_fn := (continuous_adaptiveWeight hα).comp
    ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd)))
  have hSτβ_cont : Continuous (fun q : AdapEstArg I J ↦ q.2.2.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have hSββ_cont : Continuous (fun q : AdapEstArg I J ↦ q.2.2.2.2.1) := continuous_fst.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  have hS₁_cont : Continuous (fun q : AdapEstArg I J ↦ q.2.2.2.2.2) := continuous_snd.comp
    (continuous_snd.comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  let D_fn (q : AdapEstArg I J) := adaptiveDenominator (a_fn q) q.2.2.2.2.1 q.2.2.2.2.2 ρ
  have hD_cont : Continuous D_fn :=
    continuous_hadamardProd.comp ((continuous_adaptiveHadamardFactor.comp ha_cont).prodMk
      ((hS₁_cont.const_smul ρ⁻¹).add hSββ_cont))
  have hDp_pos : (D_fn p).PosDef :=
    posDef_adaptiveDenominator (fun j ↦ ⟨adaptiveWeight_nonneg _ _ _ _ j,
      adaptiveWeight_le_one hlam _ _ _ j⟩) hPos
  have hM_cont : ContinuousAt
      (fun q : AdapEstArg I J ↦ adaptiveFusionGainMatrix (a_fn q) q.2.2.2.1 q.2.2.2.2.1
        q.2.2.2.2.2 ρ) p :=
    continuousAt_matrix_mul
      (continuousAt_matrix_mul hSτβ_cont.continuousAt
        (continuous_adaptiveWeightDiag.comp ha_cont).continuousAt)
      ((continuousAt_matrix_inv_of_posDef hDp_pos).comp (f := D_fn) hD_cont.continuousAt)
  have hdiff_cont : Continuous (fun q : AdapEstArg I J ↦ q.2.1 - q.2.2.1) :=
    (continuous_fst.comp continuous_snd).sub
      (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have h_sub_eq : (fun q : AdapEstArg I J ↦
      adaptiveFusionEstimator lam α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ) =
      fun q ↦ toLp 2 fun i : I ↦ q.1.ofLp i -
        ∑ j : J, adaptiveFusionGainMatrix (a_fn q) q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ i j *
          (q.2.1 - q.2.2.1).ofLp j := by
    ext q i; simp [adaptiveFusionEstimator_apply, a_fn]
  rw [h_sub_eq]
  exact (PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i ↦
    (((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)).continuousAt).sub
      (tendsto_finsetSum Finset.univ fun j _ ↦
        continuous_mul.continuousAt.comp
          (((continuous_apply_apply i j).continuousAt.comp hM_cont).prodMk
            (((continuous_apply j).comp
              ((PiLp.continuous_ofLp 2 _).comp hdiff_cont)).continuousAt))))

/-- **Continuity on the positive-definite domain (`EFusion.tex` line 673)**. -/
theorem continuousOn_adaptiveFusionEstimator [Fintype J] [DecidableEq J]
    {lam α ρ : ℝ} (hlam : 0 ≤ lam) (hα : 0 < α) :
    ContinuousOn (fun q : EuclideanSpace ℝ I × EuclideanSpace ℝ J × EuclideanSpace ℝ J ×
        Matrix I J ℝ × Matrix J J ℝ × Matrix J J ℝ ↦
      adaptiveFusionEstimator lam α q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2 ρ)
      {q | (ρ⁻¹ • q.2.2.2.2.2 + q.2.2.2.2.1).PosDef} :=
  fun _ hp ↦ (continuousAt_adaptiveFusionEstimator hlam hα hp).continuousWithinAt

/-- `AEMeasurable` bridge for `adaptiveWeight`. -/
theorem aemeasurable_adaptiveWeight {Ω_n : Type*} [MeasurableSpace Ω_n]
    {P : Measure Ω_n} {lam α : ℝ} {β_int β_tilde : Ω_n → EuclideanSpace ℝ J}
    (hβ_int : AEMeasurable β_int P) (hβ_tilde : AEMeasurable β_tilde P) :
    AEMeasurable (fun ω ↦ adaptiveWeight lam α (β_int ω) (β_tilde ω)) P := by
  let bi' := hβ_int.mk β_int; let bt' := hβ_tilde.mk β_tilde
  have hf_meas : Measurable (fun ω ↦ adaptiveWeight lam α (bi' ω) (bt' ω)) := by
    refine Measurable.of_eval fun j ↦ Real.continuous_sqrt.measurable.comp ?_
    have hdiff : Measurable (fun ω ↦ |(bt' ω).ofLp j - (bi' ω).ofLp j|) :=
      continuous_abs.measurable.comp
        ((((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (J → ℝ))).comp
            hβ_tilde.measurable_mk).sub
          (((measurable_pi_apply j).comp (WithLp.measurable_ofLp 2 (J → ℝ))).comp
            hβ_int.measurable_mk))
    exact measurable_const.max (measurable_const.sub (measurable_const.mul (hdiff.pow_const α)))
  refine ⟨_, hf_meas, ?_⟩
  filter_upwards [hβ_int.ae_eq_mk, hβ_tilde.ae_eq_mk] with ω h1 h2; rw [h1, h2]

/-- `AEMeasurable` bridge for `adaptiveFusionGainMatrix`. -/
theorem aemeasurable_adaptiveFusionGainMatrix [Fintype J] [DecidableEq J] {Ω_n : Type*}
    [MeasurableSpace Ω_n] {P : Measure Ω_n} {a : Ω_n → J → ℝ}
    {S_τβ_hat : Ω_n → Matrix I J ℝ} {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ} {ρ : ℝ}
    (ha : AEMeasurable a P) (hS_τβ : AEMeasurable S_τβ_hat P)
    (hS_ββ : AEMeasurable S_ββ_hat P) (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ adaptiveFusionGainMatrix (a ω) (S_τβ_hat ω) (S_ββ_hat ω)
      (S₁_hat ω) ρ) P := by
  let a' := ha.mk a; let Sτβ' := hS_τβ.mk S_τβ_hat
  let Sββ' := hS_ββ.mk S_ββ_hat; let S₁' := hS₁.mk S₁_hat
  have hf_meas : Measurable (fun ω ↦
      adaptiveFusionGainMatrix (a' ω) (Sτβ' ω) (Sββ' ω) (S₁' ω) ρ) := by
    have hA := continuous_adaptiveWeightDiag.measurable.comp ha.measurable_mk
    have hF := continuous_adaptiveHadamardFactor.measurable.comp ha.measurable_mk
    have hM : Measurable (fun ω ↦ ρ⁻¹ • S₁' ω + Sββ' ω) := Matrix.measurable_iff.mpr fun j₁ j₂ ↦
      (((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hS₁.measurable_mk).const_mul ρ⁻¹).add
        ((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hS_ββ.measurable_mk)
    have hD : Measurable (fun ω ↦ adaptiveDenominator (a' ω) (Sββ' ω) (S₁' ω) ρ) :=
      Matrix.measurable_iff.mpr fun j₁ j₂ ↦
        ((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hF).mul
          ((Matrix.measurable_apply (i := j₁) (j := j₂)).comp hM)
    exact TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hS_τβ.measurable_mk.prodMk hA)).prodMk
        (TauCeti.measurable_matrix_inv.comp hD))
  refine ⟨_, hf_meas, ?_⟩
  filter_upwards [ha.ae_eq_mk, hS_τβ.ae_eq_mk, hS_ββ.ae_eq_mk, hS₁.ae_eq_mk] with ω h1 h2 h3 h4
  rw [h1, h2, h3, h4]

/-- `AEMeasurable` bridge for `adaptiveFusionEstimator`. -/
theorem aemeasurable_adaptiveFusionEstimator [Finite I] [Fintype J] [DecidableEq J] {Ω_n : Type*}
    [MeasurableSpace Ω_n] {P : Measure Ω_n} {lam α ρ : ℝ}
    {τ_int : Ω_n → EuclideanSpace ℝ I} {β_int β_tilde : Ω_n → EuclideanSpace ℝ J}
    {S_τβ_hat : Ω_n → Matrix I J ℝ} {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ}
    (hτ : AEMeasurable τ_int P) (hβ_int : AEMeasurable β_int P) (hβ_tilde : AEMeasurable β_tilde P)
    (hS_τβ : AEMeasurable S_τβ_hat P) (hS_ββ : AEMeasurable S_ββ_hat P)
    (hS₁ : AEMeasurable S₁_hat P) :
    AEMeasurable (fun ω ↦ adaptiveFusionEstimator lam α (τ_int ω) (β_int ω) (β_tilde ω)
      (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ) P := by
  classical
  cases nonempty_fintype I
  have ha := aemeasurable_adaptiveWeight (lam := lam) (α := α) hβ_int hβ_tilde
  have hM := aemeasurable_adaptiveFusionGainMatrix ha hS_τβ hS_ββ hS₁ (ρ := ρ)
  let M' := hM.mk _; let bi' := hβ_int.mk β_int; let bt' := hβ_tilde.mk β_tilde
  have hlin_meas : Measurable (fun ω ↦ (M' ω).toEuclideanLin (bi' ω - bt' ω)) := by
    have h_eq : (fun ω ↦ (M' ω).toEuclideanLin (bi' ω - bt' ω)) = fun ω ↦
        toLp 2 fun i : I ↦ ∑ j : J, M' ω i j * (bi' ω - bt' ω).ofLp j := by
      ext ω i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [h_eq]
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        ((Matrix.measurable_apply (i := i) (j := j)).comp hM.measurable_mk).mul
          (((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
            (hβ_int.measurable_mk.sub hβ_tilde.measurable_mk)))
  have hlin_ae : AEMeasurable (fun ω ↦ (adaptiveFusionGainMatrix
      (adaptiveWeight lam α (β_int ω) (β_tilde ω)) (S_τβ_hat ω) (S_ββ_hat ω)
      (S₁_hat ω) ρ).toEuclideanLin (β_int ω - β_tilde ω)) P := by
    refine ⟨_, hlin_meas, ?_⟩
    filter_upwards [hM.ae_eq_mk, hβ_int.ae_eq_mk, hβ_tilde.ae_eq_mk] with ω h1 h2 h3
    rw [h1, h2, h3]
  exact hτ.sub hlin_ae

/-- `AEMeasurable` bridge for `adaptiveEfficiencyBoundEst`. -/
theorem aemeasurable_adaptiveEfficiencyBoundEst [Fintype J] [DecidableEq J] {Ω_n : Type*}
    [MeasurableSpace Ω_n] {P : Measure Ω_n} {lam α ρ : ℝ}
    {S_ττ_hat : Ω_n → Matrix I I ℝ} {S_τβ_hat : Ω_n → Matrix I J ℝ}
    {S_ββ_hat S₁_hat : Ω_n → Matrix J J ℝ} {β_int β_tilde : Ω_n → EuclideanSpace ℝ J}
    (hS_ττ : AEMeasurable S_ττ_hat P) (hS_τβ : AEMeasurable S_τβ_hat P)
    (hS_ββ : AEMeasurable S_ββ_hat P) (hS₁ : AEMeasurable S₁_hat P)
    (hβ_int : AEMeasurable β_int P) (hβ_tilde : AEMeasurable β_tilde P) :
    AEMeasurable (fun ω ↦ adaptiveEfficiencyBoundEst lam α (S_ττ_hat ω) (S_τβ_hat ω)
      (S_ββ_hat ω) (S₁_hat ω) ρ (β_int ω) (β_tilde ω)) P := by
  have ha := aemeasurable_adaptiveWeight (lam := lam) (α := α) hβ_int hβ_tilde
  have hM := aemeasurable_adaptiveFusionGainMatrix ha hS_τβ hS_ββ hS₁ (ρ := ρ)
  let M' := hM.mk _; let a' := ha.mk _; let Sττ' := hS_ττ.mk S_ττ_hat
  let Sτβ' := hS_τβ.mk S_τβ_hat
  have hf_meas : Measurable (fun ω ↦ Sττ' ω - M' ω * adaptiveWeightDiag (a' ω) * (Sτβ' ω)ᵀ) := by
    have hA := continuous_adaptiveWeightDiag.measurable.comp ha.measurable_mk
    have hT : Measurable (fun ω ↦ (Sτβ' ω)ᵀ) := Matrix.measurable_iff.mpr fun j i ↦
      (Matrix.measurable_apply (i := i) (j := j)).comp hS_τβ.measurable_mk
    have hMAT := TauCeti.measurable_matrix_mul.comp
      ((TauCeti.measurable_matrix_mul.comp (hM.measurable_mk.prodMk hA)).prodMk hT)
    exact Matrix.measurable_iff.mpr fun i₁ i₂ ↦
      ((Matrix.measurable_apply (i := i₁) (j := i₂)).comp hS_ττ.measurable_mk).sub
        ((Matrix.measurable_apply (i := i₁) (j := i₂)).comp hMAT)
  refine ⟨_, hf_meas, ?_⟩
  filter_upwards [hS_ττ.ae_eq_mk, hM.ae_eq_mk, ha.ae_eq_mk, hS_τβ.ae_eq_mk] with ω h1 h2 h3 h4
  change S_ττ_hat ω - adaptiveFusionGainMatrix (adaptiveWeight lam α (β_int ω) (β_tilde ω))
      (S_τβ_hat ω) (S_ββ_hat ω) (S₁_hat ω) ρ *
      adaptiveWeightDiag (adaptiveWeight lam α (β_int ω) (β_tilde ω)) * (S_τβ_hat ω)ᵀ = _
  rw [h1, h2, h3, h4]
end PosDefContinuityMeasurability

end Papers.arxiv_2210_00200
