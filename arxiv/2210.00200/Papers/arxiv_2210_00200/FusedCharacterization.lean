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

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Asymptotic.Contiguity.LeCamThird
import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
import Papers.arxiv_2210_00200.GaussianFusionCLT
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Proposition 1: Characterization and Asymptotic Normality of Data-Fused RAL Estimators

Non-circular proof of Proposition 1 (`\label{characterization,complex}`, `EFusion.tex` lines
365–376 of `arXiv:2210.00200v7`) via Le Cam's Third Lemma along coupled 1D LAN submodels, together
with asymptotic normality of data-fused RAL estimators and the `Bool × Bool` canonical-gradient
counterexample for the off-diagonal discrepancy in the displayed variance formula (see
`README.md`, `## Formalization Notes`).
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal RealInnerProductSpace
namespace Papers.arxiv_2210_00200

section Proposition1
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
/-- **Proposition 1, Component 2a (Delta-method linearization of $\gamma(\tilde{\beta})$)**. -/
theorem tendsto_measureReal_gamma_sub_linear_externalSummary [Fintype I] [Fintype J]
    [DecidableEq J] {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {β : EuclideanSpace ℝ J}
    {Z_lim : Ω' → EuclideanSpace ℝ J} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I}
    {ξ : Matrix I J ℝ}
    (hβ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (β_tilde n ω - β))
      atTop Z_lim ℙn P')
    (hγ_fderiv : HasFDerivAt γ (LinearMap.toContinuousLinearMap ξ.toEuclideanLin) β)
    (hγ_zero : γ β = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (ℙn n).real
      {ω | ε ≤ ‖√(n : ℝ) • (γ (β_tilde n ω) - ξ.toEuclideanLin (β_tilde n ω - β))‖})
      atTop (𝓝 0) := by
  have hr : Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine (tendsto_measureReal_norm_smul_sub_fderiv_ge hr hβ_dist hγ_fderiv hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, hγ_zero, sub_zero,
    LinearMap.coe_toContinuousLinearMap', map_smul, ← smul_sub]
/-- Linearizing `γ(β_tilde)` under `IsDataFusedAsymptoticallyLinear`, `ExternalSummaryAssumption`,
and `IsUnbiasedSummary` alone. -/
theorem tendsto_measureReal_linear_rep_of_isDataFusedAL [Fintype I] [Fintype J] [DecidableEq J]
    {𝒲 : Type*} [MeasurableSpace 𝒲] {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {P₁ : Measure 𝒲} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I} {ψ : I → Lp ℝ 2 P₀}
    {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ}
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁) (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (hAL : IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde T ψ γ ξ) :
    ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
      ‖√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀))‖}) atTop (𝓝 0) := by
  intro ε hε
  have hβ_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (β_tilde n ω - β₀ P₀))
      atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 (ρ⁻¹ • S₁)) :=
    (isUnbiasedSummary_iff.mp hUnb₀).symm ▸ tendstoInDistribution_sqrt_n_externalSummary hExt hβ
  have h1 := hAL.2.2.2.2 (ε / 2) (half_pos hε)
  have h2 := tendsto_measureReal_gamma_sub_linear_externalSummary hβ_dist
    hAL.2.2.1 hAL.2.2.2.1 (half_pos hε)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using h1.add h2)
  have hsub : {ω : Ω n | ε ≤ ‖√(n : ℝ) • (T n ω - τ P₀ -
        dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀))‖} ⊆
      {ω : Ω n | ε / 2 ≤ ‖√(n : ℝ) • (T n ω - τ P₀ -
        dataFusedEmpiricalInfluence P₀ (Z n ω) ψ - γ (β_tilde n ω))‖} ∪
      {ω : Ω n | ε / 2 ≤ ‖√(n : ℝ) • (γ (β_tilde n ω) -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀))‖} := fun ω hω ↦ by
    simp only [mem_ofPred_eq, mem_union] at hω ⊢; by_contra! hlt
    have hsplit : √(n : ℝ) • (T n ω - τ P₀ -
          dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
          ξ.toEuclideanLin (β_tilde n ω - β₀ P₀)) =
        √(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ - γ (β_tilde n ω)) +
          √(n : ℝ) • (γ (β_tilde n ω) - ξ.toEuclideanLin (β_tilde n ω - β₀ P₀)) := by
      rw [← smul_add]; congr 1; abel
    have hnorm := norm_add_le
      (√(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ - γ (β_tilde n ω)))
      (√(n : ℝ) • (γ (β_tilde n ω) - ξ.toEuclideanLin (β_tilde n ω - β₀ P₀)))
    rw [← hsplit] at hnorm; linarith [hω, hnorm, hlt.1, hlt.2]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
private lemma measurable_dataFusedEmpiricalInfluence [Finite I] {P₀ : Measure 𝒵} (n : ℕ)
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
/-- Joint asymptotic normality of the linear influence sum + `ξ (β_tilde - β₀ P₀)`. -/
theorem tendstoInDistribution_dataFusedLinear_of_indep [Fintype I] [DecidableEq I] [Fintype J]
    [DecidableEq J] {𝒲 : Type*} [MeasurableSpace 𝒲] {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {P₁ : Measure 𝒲} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ}
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁) (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    {ψ : I → Lp ℝ 2 P₀} (hψ : ∀ i, ψ i ∈ zeroMeanL2 P₀) (ξ : Matrix I J ℝ) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ +
        ξ.toEuclideanLin (√(n : ℝ) • (β_tilde n ω - β₀ P₀))) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (l2CovMatrix P₀ ψ + ρ⁻¹ • (ξ * S₁ * ξᵀ))) := by
  have hA := tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence hZ_indep hZ_meas hZ_ident hψ
  have hB : TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (β_tilde n ω - β₀ P₀))
      atTop (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) ℙn
      (multivariateGaussian 0 (ρ⁻¹ • S₁)) :=
    (isUnbiasedSummary_iff.mp hUnb₀).symm ▸ tendstoInDistribution_sqrt_n_externalSummary hExt hβ
  have hInd (n : ℕ) : IndepFun (fun ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ)
      (fun ω ↦ √(n : ℝ) • (β_tilde n ω - β₀ P₀)) (ℙn n) :=
    (hZ_indep_ext n).comp (measurable_dataFusedEmpiricalInfluence n ψ)
      ((continuous_const_smul √(n : ℝ)).measurable.comp
        ((continuous_id.sub (continuous_const (y := β₀ P₀))).measurable))
  have hM := tendstoInDistribution_matrix_add_of_indepFun (posSemidef_l2CovMatrix P₀ ψ)
    (hExt.posSemidef.smul (inv_nonneg.mpr hExt.rho_pos.le)) (1 : Matrix I I ℝ) ξ hA hB hInd
  simpa only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, map_zero, add_zero, Matrix.one_mul,
    Matrix.transpose_one, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] using hM
private lemma tendstoInDistribution_sqrt_n_of_sqrt_m [Fintype J] [DecidableEq J]
    {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ} {Q : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (Q n)] {W : (n : ℕ) → Ω n → EuclideanSpace ℝ J}
    {c : ℕ → EuclideanSpace ℝ J} (hρ : 0 < ρ) (hS₁ : S₁.PosSemidef)
    (hratio : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 ρ))
    (hW : ∀ n, AEMeasurable (W n) (Q n))
    (h_dist : TendstoInDistribution (fun (n : ℕ) ω ↦ √(m n : ℝ) • (W n ω - c n)) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) Q (multivariateGaussian 0 S₁)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (W n ω - c n)) atTop
      (id : EuclideanSpace ℝ J → EuclideanSpace ℝ J) Q (multivariateGaussian 0 (ρ⁻¹ • S₁)) := by
  have hsqrt_pos : 0 < √ρ := Real.sqrt_pos.mpr hρ
  have hsqrt_lim : Tendsto (fun n : ℕ ↦ √((m n : ℝ) / (n : ℝ))) atTop (𝓝 (√ρ)) :=
    (Real.continuous_sqrt.tendsto ρ).comp hratio
  let s : (n : ℕ) → Ω n → ℝ := fun n _ ↦ √((m n : ℝ) / (n : ℝ))
  have hsc (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (Q n).real {ω | ε ≤ |s n ω - √ρ|}) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, {ω : Ω n | ε ≤ |s n ω - √ρ|} = ∅ := by
      filter_upwards [hsqrt_lim.eventually (Metric.ball_mem_nhds (√ρ) hε)] with n hn
      ext ω; simp only [s, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
      simpa [Real.dist_eq] using hn
    refine tendsto_const_nhds.congr' ?_; filter_upwards [hev] with n hn; rw [hn, measureReal_empty]
  have h_inv := h_dist.inv_smul_of_tendsto_measure_abs_sub_ge
    hsqrt_pos.ne' (fun _ ↦ aemeasurable_const) hsc
  have h_eq : ∀ᶠ n in atTop, (fun ω ↦ (s n ω)⁻¹ • (√(m n : ℝ) • (W n ω - c n))) =ᵐ[Q n]
      fun ω ↦ √(n : ℝ) • (W n ω - c n) := by
    filter_upwards [hratio.eventually (lt_mem_nhds hρ)] with n hn
    refine Eventually.of_forall fun ω ↦ ?_
    have hmn_ne : (m n : ℝ) ≠ 0 := fun h0 ↦ by simp [h0] at hn
    have hsqrt_m_ne : √(m n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
      (Nat.pos_of_ne_zero fun hm0 ↦ hmn_ne (by simp [hm0])))).ne'
    change (√((m n : ℝ) / (n : ℝ)))⁻¹ • √(m n : ℝ) • (W n ω - c n) = √(n : ℝ) • (W n ω - c n)
    rw [Real.sqrt_div (Nat.cast_nonneg (m n)), inv_div, smul_smul, div_mul_cancel₀ _ hsqrt_m_ne]
  have h_congr := h_inv.congr'
    (fun n ↦ ((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := c n))).measurable)).comp_aemeasurable (hW n))
    h_eq EventuallyEq.rfl
  have hmap : (multivariateGaussian 0 S₁).map (fun ω' : EuclideanSpace ℝ J ↦ (√ρ)⁻¹ • id ω') =
      (multivariateGaussian 0 (ρ⁻¹ • S₁)).map id := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ J) hS₁ 0 (√ρ)⁻¹
    simp only [id_eq, zero_add, smul_zero, inv_pow, Real.sq_sqrt hρ.le,
      Measure.map_id] at h1 ⊢; exact h1
  have hpm : (⟨(multivariateGaussian 0 S₁).map (fun ω' : EuclideanSpace ℝ J ↦ (√ρ)⁻¹ • id ω'),
      inferInstance⟩ : ProbabilityMeasure (EuclideanSpace ℝ J)) =
      ⟨(multivariateGaussian 0 (ρ⁻¹ • S₁)).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  exact ⟨h_congr.forall_aemeasurable, aemeasurable_id, hpm ▸ h_congr.tendsto⟩
private lemma tendstoInDistribution_add_tendsto_const [Fintype I] [DecidableEq I]
    {Q : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (Q n)]
    {X : (n : ℕ) → Ω n → EuclideanSpace ℝ I} {c : ℕ → EuclideanSpace ℝ I}
    {μ d : EuclideanSpace ℝ I} {S : Matrix I I ℝ} (hS : S.PosSemidef)
    (hX : TendstoInDistribution X atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q
      (multivariateGaussian μ S))
    (hc : Tendsto c atTop (𝓝 d)) :
    TendstoInDistribution (fun n ω ↦ X n ω + c n) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q (multivariateGaussian (μ + d) S) := by
  have hXd := hX.continuous_comp (continuous_id.add (continuous_const (y := d)))
  have hmap : (multivariateGaussian μ S).map (fun x : EuclideanSpace ℝ I ↦ x + d) =
      (multivariateGaussian (μ + d) S).map id := by
    have h1 := TauCeti.Probability.map_add_smul_multivariateGaussian μ hS d 1
    simp only [one_smul, one_pow] at h1
    have h2 : (fun z : EuclideanSpace ℝ I ↦ d + z) = fun x ↦ x + d := funext fun x ↦ add_comm d x
    rw [Measure.map_id, ← h2, add_comm μ d]; exact h1
  have hpm : (⟨(multivariateGaussian μ S).map (fun x ↦ x + d), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ I)) =
      ⟨(multivariateGaussian (μ + d) S).map id, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective hmap
  have hXd' : TendstoInDistribution (fun n ω ↦ X n ω + d) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q (multivariateGaussian (μ + d) S) :=
    ⟨hXd.forall_aemeasurable, aemeasurable_id, hpm ▸ hXd.tendsto⟩
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hXd'
    (fun n ↦ (continuous_id.add (continuous_const (y := c n))).measurable.comp_aemeasurable
      (hX.forall_aemeasurable n)) fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, {ω : Ω n | ε ≤ dist (X n ω + c n) (X n ω + d)} = ∅ := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds d hε)] with n hn
    ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, dist_eq_norm,
      add_sub_add_left_eq_sub]
    simpa [dist_eq_norm] using hn
  refine tendsto_const_nhds.congr' ?_; filter_upwards [hev] with n hn; rw [hn, measureReal_empty]
private lemma map_comp_aemeasurable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) (f : α → β) (g : β → γ)
    (hf : AEMeasurable f μ) (hg : Measurable g) : (μ.map f).map g = μ.map (fun a ↦ g (f a)) := by
  ext s hs
  rw [Measure.map_apply hg hs, Measure.map_apply_of_aemeasurable hf (hg hs)]
  exact (Measure.map_apply_of_aemeasurable (hg.comp_aemeasurable hf) hs).symm
/-- **Proposition 1, Le Cam Third Lemma Core**: along any coupled 1D LAN submodel with score `g₀`,
a data-fused RAL estimator satisfies the tangent-gradient equation at `g₀`. -/
theorem gradientOperator_add_smul_eq_pathwiseDerivative_of_coupledLANSubmodel
    [Fintype I] [Fintype J] [DecidableEq J] {𝒲 : Type*} [MeasurableSpace 𝒲]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    {η_eff : J → Lp ℝ 2 P₀} {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I}
    {ξ : Matrix I J ℝ} (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀)
    (hη : IsGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hReg : IsDataFusedRegular 𝒫₀ 𝒫₁ τ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde T M_law)
    (hAL : IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde T ψ γ ξ)
    {ℙn_param : (n : ℕ) → EuclideanSpace ℝ (Fin 1) → Measure (Ω n)}
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)]
    {P₀_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒵}
    {P₁_param : EuclideanSpace ℝ (Fin 1) → Measure 𝒲} {g₀ : Lp ℝ 2 P₀}
    (hsub : IsCoupledLANSubmodel 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde
      ℙn_param P₀_param P₁_param g₀) :
    let hg₀ : g₀ ∈ semiparametricTangentSpace 𝒫₀ P₀ :=
      mem_semiparametricTangentSpace_of_mem_tangentSet hsub.dqm.mem_tangentSet
    gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
        (fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j) ⟨g₀, hg₀⟩ =
      pathwiseDerivative 𝒫₀ τ P₀ ⟨g₀, hg₀⟩ := by
  intro hg₀
  classical
  let h_dir : EuclideanSpace ℝ (Fin 1) := toLp 2 ![1]
  let θ_seq : ℕ → EuclideanSpace ℝ (Fin 1) := fun n ↦ (√(n : ℝ))⁻¹ • h_dir
  let Q : (n : ℕ) → Measure (Ω n) := fun n ↦ ℙn_param n (θ_seq n)
  let P_Z : (n : ℕ) → Measure (Fin n → 𝒵) := fun n ↦ (ℙn_param n 0).map (Z n)
  let Q_Z : (n : ℕ) → Measure (Fin n → 𝒵) := fun n ↦ (ℙn_param n (θ_seq n)).map (Z n)
  have hPZ_prob : ∀ n θ, IsProbabilityMeasure ((ℙn_param n θ).map (Z n)) := fun n θ ↦
    ⟨by rw [Measure.map_apply_of_aemeasurable (hsub.Z_meas n θ) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hPZ_pi (n : ℕ) : P_Z n = Measure.pi fun _ : Fin n ↦ P₀ := by
    dsimp [P_Z]; rw [hsub.Z_iid n 0, hsub.base_P₀]
  have hPZ_indep (n : ℕ) : iIndepFun (fun (k : Fin n) (z : Fin n → 𝒵) ↦ z k) (P_Z n) := by
    rw [hPZ_pi n]; exact iIndepFun_pi fun _ ↦ aemeasurable_id
  have hPZ_meas (n : ℕ) (k : Fin n) : AEMeasurable (fun z : Fin n → 𝒵 ↦ z k) (P_Z n) :=
    (measurable_pi_apply k).aemeasurable
  have hPZ_ident (n : ℕ) (k : Fin n) : (P_Z n).map (fun z : Fin n → 𝒵 ↦ z k) = P₀ := by
    rw [hPZ_pi n, (measurePreserving_eval (fun _ : Fin n ↦ P₀) k).map_eq]
  have hθ_rate : Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - 0)) atTop (𝓝 h_dir) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hsqrt_ne : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    dsimp [θ_seq]; rw [sub_zero, smul_inv_smul₀ hsqrt_ne]
  have hθ_zero_rate : Tendsto (fun n : ℕ ↦ √(n : ℝ) • ((0 : EuclideanSpace ℝ (Fin 1)) - 0))
      atTop (𝓝 0) := by simp
  have hinv_sqrt_zero : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hinv_sqrt_nhdsWithin : Tendsto (fun n : ℕ ↦ (√(n : ℝ))⁻¹) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hinv_sqrt_zero,
      (eventually_ge_atTop 1).mono fun n hn ↦ inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr
        hn)).ne'⟩
  have hθ_toLp (n : ℕ) : toLp 2 ![(√(n : ℝ))⁻¹] = θ_seq n := by
    ext i; fin_cases i; simp [θ_seq, h_dir]
  have hθ_lim : Tendsto θ_seq atTop (𝓝 0) := by
    simpa [zero_smul] using hinv_sqrt_zero.smul_const h_dir
  have h_unb_seq : ∀ᶠ n in atTop, β₀ (P₀_param (θ_seq n)) = β₁ (P₁_param (θ_seq n)) := by
    filter_upwards [hθ_lim.eventually hsub.model_nhds] with n hn
    exact (mem_fusedSemiparametricModel_iff.mp hn).2.2
  have hdτ_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) • (τ (P₀_param (θ_seq n)) - τ P₀)) atTop
      (𝓝 (pathwiseDerivative 𝒫₀ τ P₀ ⟨g₀, hg₀⟩)) := by
    have hpath := (hτ.hasPathwiseDerivativeAt _ g₀ hsub.dqm).comp hinv_sqrt_nhdsWithin
    refine hpath.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, inv_inv, hθ_toLp n]
  have hdβ_lim : Tendsto (fun n : ℕ ↦ √(n : ℝ) • (β₁ (P₁_param (θ_seq n)) - β₀ P₀)) atTop
      (𝓝 (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) η_eff ⟨g₀, hg₀⟩)) := by
    have hpath := (hη.2 _ g₀ hsub.dqm).comp hinv_sqrt_nhdsWithin
    refine hpath.congr' ?_
    filter_upwards [eventually_ge_atTop 1, h_unb_seq] with n hn hunb
    simp only [Function.comp_apply, inv_inv, hθ_toLp n, hunb]
  have hξ_dβ_lim : Tendsto (fun n : ℕ ↦
        ξ.toEuclideanLin (√(n : ℝ) • (β₁ (P₁_param (θ_seq n)) - β₀ P₀))) atTop
      (𝓝 (ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
        η_eff ⟨g₀, hg₀⟩))) :=
    (ξ.toEuclideanLin.toContinuousLinearMap.continuous.tendsto _).comp hdβ_lim
  let S_total : Matrix I I ℝ := l2CovMatrix P₀ ψ + ρ⁻¹ • (ξ * S₁ * ξᵀ)
  have hS_psd : S_total.PosSemidef :=
    (posSemidef_l2CovMatrix P₀ ψ).add
      ((posSemidef_mul_mul_transpose hExt.posSemidef ξ).smul (inv_nonneg.mpr hExt.rho_pos.le))
  let X_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ I := fun n ω ↦ √(n : ℝ) • (T n ω - τ P₀)
  let Y_seq : (n : ℕ) → Ω n → EuclideanSpace ℝ I := fun n ω ↦
    √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ +
      ξ.toEuclideanLin (√(n : ℝ) • (β_tilde n ω - β₀ P₀))
  have hReg_sub := hReg ℙn_param P₀_param P₁_param g₀ hsub
  have hReg_0 := hReg_sub.2.2.2 0 (fun _ ↦ 0) hθ_zero_rate
  have hReg_Q := hReg_sub.2.2.2 h_dir θ_seq hθ_rate
  have hX_0_dist : TendstoInDistribution X_seq atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn M_law := by
    have hReg_0' := hReg_0
    simp_rw [hsub.base_prob, hsub.base_P₀] at hReg_0'
    exact hReg_0'
  have h_lin_0_dist : TendstoInDistribution Y_seq atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn (multivariateGaussian 0 S_total) := by
    have hZ_indep0 : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n) := fun n ↦ by
      have hm_meas : ∀ k : Fin n, Measurable (fun z : Fin n → 𝒵 ↦ z k) := measurable_pi_apply
      rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
      intro s sets hsets
      have hmeas_pre (i : Fin n) (hi : i ∈ s) :
          MeasurableSet ((fun z : Fin n → 𝒵 ↦ z i) ⁻¹' sets i) :=
        (hm_meas i) (hsets i hi)
      have h_lhs : (ℙn n) (⋂ i ∈ s, (fun ω ↦ Z n ω i) ⁻¹' sets i) =
          (P_Z n) (⋂ i ∈ s, (fun z : Fin n → 𝒵 ↦ z i) ⁻¹' sets i) := by
        dsimp only [P_Z]
        have h_set : MeasurableSet (⋂ i ∈ s, (fun z : Fin n → 𝒵 ↦ z i) ⁻¹' sets i) :=
          MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun hi ↦ hmeas_pre i hi
        rw [← hsub.base_prob n, Measure.map_apply_of_aemeasurable (hsub.Z_meas n 0) h_set,
          Set.preimage_iInter₂]
        rfl
      have h_rhs (i : Fin n) (hi : i ∈ s) :
          (ℙn n) ((fun ω ↦ Z n ω i) ⁻¹' sets i) =
            (P_Z n) ((fun z : Fin n → 𝒵 ↦ z i) ⁻¹' sets i) := by
        dsimp only [P_Z]
        rw [← hsub.base_prob n, Measure.map_apply_of_aemeasurable (hsub.Z_meas n 0)
          (hmeas_pre i hi)]
        rfl
      rw [h_lhs, Finset.prod_congr rfl fun i hi ↦ h_rhs i hi]
      exact (iIndepFun_iff_measure_inter_preimage_eq_mul.mp (hPZ_indep n)) s hsets
    have hZ_meas0 : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n) := fun n k ↦
      (measurable_pi_apply k).comp_aemeasurable (hsub.base_prob n ▸ hsub.Z_meas n 0)
    have hZ_ident0 : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀ := fun n k ↦ by
      rw [← hsub.base_prob n, ← map_comp_aemeasurable _ _ _ (hsub.Z_meas n 0)
        (measurable_pi_apply k)]
      exact hPZ_ident n k
    have hZ_indep_ext0 : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n) := fun n ↦
      hsub.base_prob n ▸ hsub.indep_local 0 (fun _ ↦ 0) hθ_zero_rate n
    have hβ_meas0 : ∀ n, AEMeasurable (β_tilde n) (ℙn n) := fun n ↦
      hsub.base_prob n ▸ hsub.ext_meas_local 0 (fun _ ↦ 0) hθ_zero_rate n
    exact tendstoInDistribution_dataFusedLinear_of_indep hZ_indep0 hZ_meas0 hZ_ident0 hZ_indep_ext0
      hExt hUnb₀ hβ_meas0 hAL.1 ξ
  have hβ_meas0 : ∀ n, AEMeasurable (β_tilde n) (ℙn n) := fun n ↦
    hsub.base_prob n ▸ hsub.ext_meas_local 0 (fun _ ↦ 0) hθ_zero_rate n
  have hR_0 := tendsto_measureReal_linear_rep_of_isDataFusedAL hExt hUnb₀ hβ_meas0 hAL
  have hX_0_gauss : TendstoInDistribution X_seq atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn (multivariateGaussian 0 S_total) := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge h_lin_0_dist
      hX_0_dist.forall_aemeasurable fun ε hε ↦ (hR_0 ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq]; rw [dist_eq_norm]
    dsimp only [X_seq, Y_seq]
    have h_v : √(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀)) =
        √(n : ℝ) • (T n ω - τ P₀) -
          (√(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ +
            ξ.toEuclideanLin (√(n : ℝ) • (β_tilde n ω - β₀ P₀))) := by
      rw [LinearMap.map_smul, ← smul_add, ← smul_sub]; congr 1; abel
    rw [h_v]
  have hM_eq : M_law = multivariateGaussian 0 S_total := by
    have heq := tendsto_nhds_unique hX_0_dist.tendsto hX_0_gauss.tendsto
    have hmap : M_law.map id = (multivariateGaussian 0 S_total).map id :=
      congrArg ProbabilityMeasure.toMeasure heq
    rwa [Measure.map_id, Measure.map_id] at hmap
  have hX_Q_aem (n : ℕ) : AEMeasurable (X_seq n) (Q n) := by
    have heq : X_seq n = fun ω ↦ √(n : ℝ) • (T n ω - τ (P₀_param (θ_seq n))) +
        √(n : ℝ) • (τ (P₀_param (θ_seq n)) - τ P₀) := by
      ext ω; dsimp only [X_seq]; rw [← smul_add, sub_add_sub_cancel]
    rw [heq]
    exact (continuous_id.add (continuous_const (y := √(n : ℝ) • (τ (P₀_param (θ_seq n)) -
      τ P₀)))).measurable.comp_aemeasurable (hReg_Q.forall_aemeasurable n)
  have hX_Q_path1 : TendstoInDistribution X_seq atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q
      (multivariateGaussian (pathwiseDerivative 𝒫₀ τ P₀ ⟨g₀, hg₀⟩) S_total) := by
    have hReg_Q' : TendstoInDistribution (fun (n : ℕ) ω ↦
          √(n : ℝ) • (T n ω - τ (P₀_param (θ_seq n)))) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q (multivariateGaussian 0 S_total) := by
      simpa only [hM_eq] using hReg_Q
    have hsum := tendstoInDistribution_add_tendsto_const hS_psd hReg_Q' hdτ_lim
    simp only [zero_add] at hsum
    refine hsum.congr' hX_Q_aem (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
      EventuallyEq.rfl
    dsimp only [X_seq]; rw [← smul_add, sub_add_sub_cancel]
  let ψ_stack : I ⊕ Fin 1 → Lp ℝ 2 P₀ := Sum.elim ψ (fun _ ↦ g₀)
  have hψ_stack : ∀ k, ψ_stack k ∈ zeroMeanL2 P₀ := fun k ↦ by
    rcases k with i | _
    · exact hAL.1 i
    · exact hsub.dqm.2.mem_zeroMeanL2
  let Δ_stack : (n : ℕ) → (Fin n → 𝒵) → EuclideanSpace ℝ (I ⊕ Fin 1) :=
    fun n z ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ z ψ_stack
  have hΔ_PZ : TendstoInDistribution Δ_stack atTop
      (id : EuclideanSpace ℝ (I ⊕ Fin 1) → EuclideanSpace ℝ (I ⊕ Fin 1)) P_Z
      (multivariateGaussian 0 (l2CovMatrix P₀ ψ_stack)) :=
    tendstoInDistribution_sqrt_n_dataFusedEmpiricalInfluence hPZ_indep hPZ_meas hPZ_ident hψ_stack
  obtain ⟨Λ_int, hLAN⟩ := hsub.internal_lan
  let h_stack : EuclideanSpace ℝ (I ⊕ Fin 1) := toLp 2 (Sum.elim 0 (fun _ : Fin 1 ↦ (1 : ℝ)))
  let R_seq : (n : ℕ) → (Fin n → 𝒵) → ℝ := fun n z ↦
    Λ_int n h_dir z - (⟪h_dir, toLp 2 ![(√(n : ℝ))⁻¹ * ∑ k : Fin n, g₀ (z k)]⟫ -
      (1 / 2) * ⟪h_dir, (Matrix.of ![![⟪g₀, g₀⟫_ℝ]]).toEuclideanLin h_dir⟫)
  have hQz_eq (n : ℕ) : (ℙn_param n (0 + (√(n : ℝ))⁻¹ • h_dir)).map (Z n) = Q_Z n := by
    rw [zero_add]
  have hΛ_exp : ∀ᶠ n in atTop, ∀ z : Fin n → 𝒵,
      Λ_int n h_dir z = ⟪h_stack, Δ_stack n z⟫ - ⟪h_stack, (0 : EuclideanSpace ℝ (I ⊕ Fin 1))⟫ -
        ⟪h_stack, (l2CovMatrix P₀ ψ_stack).toEuclideanLin h_stack⟫ / 2 + R_seq n z := by
    filter_upwards [eventually_ge_atTop 1] with n hn z
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have h_in1 : ⟪h_stack, Δ_stack n z⟫ =
        ⟪h_dir, toLp 2 ![(√(n : ℝ))⁻¹ * ∑ k : Fin n, g₀ (z k)]⟫ := by
      simp only [h_stack, h_dir, Δ_stack, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        star_trivial, Fintype.sum_sum_type, Fintype.sum_unique, Fin.default_eq_zero,
        PiLp.smul_apply, dataFusedEmpiricalInfluence_apply, smul_eq_mul,
        Matrix.cons_val_zero, ψ_stack, Sum.elim_inr]
      have hsqrt_eq : √(n : ℝ) * (n : ℝ)⁻¹ = (√(n : ℝ))⁻¹ := by
        field_simp [hn_pos.ne']
        rw [Real.sq_sqrt hn_pos.le]
      rw [← mul_assoc, hsqrt_eq]; simp
    have h_in2 : ⟪h_stack, (l2CovMatrix P₀ ψ_stack).toEuclideanLin h_stack⟫ =
        ⟪h_dir, (Matrix.of ![![⟪g₀, g₀⟫_ℝ]]).toEuclideanLin h_dir⟫ := by
      simp only [h_stack, h_dir, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
        Matrix.toLpLin_apply, Matrix.mulVec, Fintype.sum_sum_type, Fintype.sum_unique,
        Fin.default_eq_zero, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, zero_add, Matrix.cons_val_zero,
        l2CovMatrix_apply, ψ_stack, Matrix.of_apply]
    simp only [R_seq, h_in1, h_in2, inner_zero_right, sub_zero]; ring
  have hR_prob : ∀ ε > 0, Tendsto (fun n ↦ (P_Z n).real {z | ε ≤ |R_seq n z|}) atTop (𝓝 0) :=
    fun ε hε ↦ hLAN.tendsto_remainder h_dir hε
  have hac : ∀ᶠ n in atTop, Q_Z n ≪ P_Z n := by
    filter_upwards [hLAN.eventually_ac h_dir] with n hn; simpa only [hQz_eq n] using hn
  have hrn : ∀ᶠ n in atTop, (fun z ↦ ((Q_Z n).rnDeriv (P_Z n) z).toReal) =ᵐ[P_Z n]
      fun z ↦ Real.exp (Λ_int n h_dir z) := by
    filter_upwards [hLAN.eventually_rnDeriv h_dir] with n hn; simpa only [hQz_eq n] using hn
  have hΔ_shift := tendstoInDistribution_multivariateGaussian_shift_of_linear_expansion
    (hI := posSemidef_l2CovMatrix P₀ ψ_stack) hΔ_PZ
    (HasLaw.id (μ := multivariateGaussian 0 (l2CovMatrix P₀ ψ_stack)))
    (HasLaw.id (μ := multivariateGaussian (0 + (l2CovMatrix P₀ ψ_stack).toEuclideanLin h_stack)
      (l2CovMatrix P₀ ψ_stack)))
    (fun n ↦ (measurable_dataFusedEmpiricalInfluence n ψ_stack).aemeasurable)
    (hLAN.aemeasurable_llr h_dir) hΛ_exp hR_prob hac hrn
  have hΔ_Q : TendstoInDistribution (fun n ω ↦ Δ_stack n (Z n ω)) atTop
      (id : EuclideanSpace ℝ (I ⊕ Fin 1) → EuclideanSpace ℝ (I ⊕ Fin 1)) Q
      (multivariateGaussian ((l2CovMatrix P₀ ψ_stack).toEuclideanLin h_stack)
        (l2CovMatrix P₀ ψ_stack)) := by
    have hmeas_Q (n : ℕ) : AEMeasurable (fun ω ↦ Δ_stack n (Z n ω)) (Q n) :=
      (measurable_dataFusedEmpiricalInfluence n ψ_stack).comp_aemeasurable
        (hsub.Z_meas n (θ_seq n))
    refine ⟨hmeas_Q, aemeasurable_id, ?_⟩
    have ht := hΔ_shift.tendsto
    rw [zero_add] at ht
    refine ht.congr fun n ↦ ProbabilityMeasure.toMeasure_injective ?_
    change (Q_Z n).map (Δ_stack n) = (Q n).map (fun ω ↦ Δ_stack n (Z n ω))
    exact map_comp_aemeasurable (Q n) (Z n) (Δ_stack n)
      (hsub.Z_meas n (θ_seq n)) (measurable_dataFusedEmpiricalInfluence n ψ_stack)
  let P_L : Matrix I (I ⊕ Fin 1) ℝ := Matrix.of fun i k ↦ match k with
    | Sum.inl i' => if i = i' then 1 else 0
    | Sum.inr _ => 0
  have hPL_Δ := tendstoInDistribution_toEuclideanLin_multivariateGaussian
    (posSemidef_l2CovMatrix P₀ ψ_stack) P_L hΔ_Q
  have hPL_mean : P_L.toEuclideanLin ((l2CovMatrix P₀ ψ_stack).toEuclideanLin h_stack) =
      gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ⟨g₀, hg₀⟩ := by
    ext i
    simp only [P_L, h_stack, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, Fintype.sum_unique, ite_mul, one_mul, mul_one, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, zero_add, l2CovMatrix_apply, ψ_stack, Sum.elim_inl, Sum.elim_inr,
      gradientOperator_apply_apply]
  have hPL_cov : P_L * l2CovMatrix P₀ ψ_stack * P_Lᵀ = l2CovMatrix P₀ ψ := by
    ext i₁ i₂
    simp only [P_L, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fintype.sum_sum_type, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, add_zero, Finset.sum_const_zero,
      l2CovMatrix_apply, ψ_stack, Sum.elim_inl]
  have hA_Q : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q
      (multivariateGaussian
        (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ⟨g₀, hg₀⟩)
        (l2CovMatrix P₀ ψ)) := by
    rw [hPL_mean, hPL_cov] at hPL_Δ
    refine hPL_Δ.congr' (fun n ↦ (measurable_dataFusedEmpiricalInfluence n ψ).comp_aemeasurable
      (hsub.Z_meas n (θ_seq n))) (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_)
      EventuallyEq.rfl
    ext i
    simp only [P_L, Δ_stack, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_sum_type, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const_zero, add_zero, PiLp.smul_apply,
      dataFusedEmpiricalInfluence_apply, ψ_stack, Sum.elim_inl]
  have hB_Q := tendstoInDistribution_sqrt_n_of_sqrt_m hExt.rho_pos hExt.posSemidef
    hExt.tendsto_ratio (hsub.ext_meas_local h_dir θ_seq hθ_rate)
    (hsub.ext_regular h_dir θ_seq hθ_rate)
  have hInd_Q (n : ℕ) : IndepFun (fun ω ↦ √(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ)
      (fun ω ↦ √(n : ℝ) • (β_tilde n ω - β₁ (P₁_param (θ_seq n)))) (Q n) :=
    (hsub.indep_local h_dir θ_seq hθ_rate n).comp (measurable_dataFusedEmpiricalInfluence n ψ)
      ((continuous_const_smul √(n : ℝ)).measurable.comp
        ((continuous_id.sub (continuous_const (y := β₁ (P₁_param (θ_seq n))))).measurable))
  have hAB_Q := tendstoInDistribution_matrix_add_of_indepFun (posSemidef_l2CovMatrix P₀ ψ)
    (hExt.posSemidef.smul (inv_nonneg.mpr hExt.rho_pos.le)) (1 : Matrix I I ℝ) ξ hA_Q hB_Q hInd_Q
  simp only [Matrix.toLpLin_one, LinearMap.id_coe, id_eq, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, map_zero, add_zero] at hAB_Q
  have hY_Q : TendstoInDistribution Y_seq atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q
      (multivariateGaussian
        (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ⟨g₀, hg₀⟩ +
          ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
            η_eff ⟨g₀, hg₀⟩)) S_total) := by
    have hsum := tendstoInDistribution_add_tendsto_const hS_psd hAB_Q hξ_dβ_lim
    refine hsum.congr' (fun n ↦ ((hA_Q.forall_aemeasurable n).add
      ((ξ.toEuclideanLin.toContinuousLinearMap.continuous.measurable.comp
        ((continuous_const_smul √(n : ℝ)).measurable.comp ((continuous_id.sub
          (continuous_const (y := β₀ P₀))).measurable))).comp_aemeasurable
        (hsub.ext_meas_local h_dir θ_seq hθ_rate n))))
      (Eventually.of_forall fun n ↦ ae_of_all _ fun ω ↦ ?_) EventuallyEq.rfl
    dsimp only [Y_seq]; rw [add_assoc, ← map_add, ← smul_add, sub_add_sub_cancel]
  have hR_Q (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n ↦ (Q n).real {ω | ε ≤ dist (X_seq n ω) (Y_seq n ω)}) atTop (𝓝 0) := by
    have hcont := hsub.contiguous_local h_dir θ_seq hθ_rate
    refine hcont.tendsto_measureReal_dist_ge_of_aemeasurable
      hX_0_dist.forall_aemeasurable h_lin_0_dist.forall_aemeasurable ?_
    refine (hR_0 ε hε).congr fun n ↦ ?_
    congr 1; ext ω; simp only [mem_ofPred_eq]; rw [dist_eq_norm]
    dsimp only [X_seq, Y_seq]
    have h_v : √(n : ℝ) • (T n ω - τ P₀ - dataFusedEmpiricalInfluence P₀ (Z n ω) ψ -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀)) =
        √(n : ℝ) • (T n ω - τ P₀) -
          (√(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω) ψ +
            ξ.toEuclideanLin (√(n : ℝ) • (β_tilde n ω - β₀ P₀))) := by
      rw [LinearMap.map_smul, ← smul_add, ← smul_sub]; congr 1; abel
    rw [h_v]
  have hX_Q_path2 : TendstoInDistribution X_seq atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) Q
      (multivariateGaussian
        (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ⟨g₀, hg₀⟩ +
          ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
            η_eff ⟨g₀, hg₀⟩)) S_total) :=
    tendstoInDistribution_of_tendsto_measure_dist_ge hY_Q hX_Q_aem hR_Q
  have hgauss_eq :
      multivariateGaussian
          (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ⟨g₀, hg₀⟩ +
            ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
              η_eff ⟨g₀, hg₀⟩)) S_total =
        multivariateGaussian (pathwiseDerivative 𝒫₀ τ P₀ ⟨g₀, hg₀⟩) S_total := by
    have heq := tendsto_nhds_unique hX_Q_path2.tendsto hX_Q_path1.tendsto
    have hmap :
        (multivariateGaussian
          (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀) ψ ⟨g₀, hg₀⟩ +
            ξ.toEuclideanLin (gradientOperator P₀ (semiparametricTangentSpace 𝒫₀ P₀)
              η_eff ⟨g₀, hg₀⟩)) S_total).map id =
          (multivariateGaussian (pathwiseDerivative 𝒫₀ τ P₀ ⟨g₀, hg₀⟩) S_total).map id :=
      congrArg ProbabilityMeasure.toMeasure heq
    rwa [Measure.map_id, Measure.map_id] at hmap
  have hmean := congrArg (fun ν : Measure (EuclideanSpace ℝ I) ↦ ∫ x, x ∂ν) hgauss_eq
  rw [integral_id_multivariateGaussian, integral_id_multivariateGaussian] at hmean
  rw [gradientOperator_add_smul_eq]
  exact hmean
/-- **Proposition 1, Component 1b**: lifting the tangent-gradient equation across a dense
collection of coupled 1D LAN submodels gives `IsDataFusedTangentGradient`. -/
theorem isDataFusedTangentGradient_of_isDataFusedRAL [Fintype I] [Fintype J]
    [DecidableEq J] {𝒲 : Type*} [MeasurableSpace 𝒲] {𝒫₀ : Set (Measure 𝒵)}
    {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
    {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    {η_eff : J → Lp ℝ 2 P₀} {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I}
    {ξ : Matrix I J ℝ} (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀)
    (hη : IsGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hDense : HasDenseCoupledLANSubmodels 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde)
    (hRAL : IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ γ ξ) :
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ ξ := by
  classical
  obtain ⟨𝒢, h𝒢_dense, h𝒢_sub⟩ := hDense
  let T₀ := semiparametricTangentSpace 𝒫₀ P₀
  let L₁ : T₀ →L[ℝ] EuclideanSpace ℝ I :=
    gradientOperator P₀ T₀ (fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j)
  let L₂ : T₀ →L[ℝ] EuclideanSpace ℝ I := pathwiseDerivative 𝒫₀ τ P₀
  have h𝒢_T₀ : ∀ g₀ ∈ 𝒢, g₀ ∈ T₀ := fun g₀ hg₀ ↦ by
    obtain ⟨_, _, _, _, hsub⟩ := h𝒢_sub g₀ hg₀
    exact mem_semiparametricTangentSpace_of_mem_tangentSet hsub.dqm.mem_tangentSet
  have h𝒢_eq : ∀ g₀ (hg₀ : g₀ ∈ 𝒢), L₁ ⟨g₀, h𝒢_T₀ g₀ hg₀⟩ = L₂ ⟨g₀, h𝒢_T₀ g₀ hg₀⟩ :=
    fun g₀ hg₀ ↦ by
      obtain ⟨ℙn_param, hprob, P₀_param, P₁_param, hsub⟩ := h𝒢_sub g₀ hg₀
      exact gradientOperator_add_smul_eq_pathwiseDerivative_of_coupledLANSubmodel hτ hη hExt
        hUnb₀ hRAL.1 hRAL.2 hsub
  have hspan_eq : ∀ g ∈ Submodule.span ℝ 𝒢, ∀ hg : g ∈ T₀, L₁ ⟨g, hg⟩ = L₂ ⟨g, hg⟩ := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => intro _; exact h𝒢_eq x hx
    | zero =>
      intro _; have hz : (⟨0, T₀.zero_mem⟩ : T₀) = 0 := rfl
      rw [hz, map_zero, map_zero]
    | add x y hx hy ihx ihy =>
      have hxT : x ∈ T₀ := Submodule.span_le.mpr h𝒢_T₀ hx
      have hyT : y ∈ T₀ := Submodule.span_le.mpr h𝒢_T₀ hy
      intro _; have hadd : (⟨x + y, T₀.add_mem hxT hyT⟩ : T₀) = ⟨x, hxT⟩ + ⟨y, hyT⟩ := rfl
      rw [hadd, map_add, map_add, ihx hxT, ihy hyT]
    | smul a x hx ihx =>
      have hxT : x ∈ T₀ := Submodule.span_le.mpr h𝒢_T₀ hx
      intro _; have hsm : (⟨a • x, T₀.smul_mem a hxT⟩ : T₀) = a • ⟨x, hxT⟩ := rfl
      rw [hsm, map_smul, map_smul, ihx hxT]
  refine ⟨hτ, fun g ↦ ?_⟩
  have hg_cl : (g : Lp ℝ 2 P₀) ∈ closure (Submodule.span ℝ 𝒢 : Set (Lp ℝ 2 P₀)) :=
    h𝒢_dense g.2
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hg_cl
  have hu_T₀ : ∀ n, u n ∈ T₀ := fun n ↦ Submodule.span_le.mpr h𝒢_T₀ (hu_mem n)
  let u_sub : ℕ → T₀ := fun n ↦ ⟨u n, hu_T₀ n⟩
  have hu_sub_lim : Tendsto u_sub atTop (𝓝 g) := tendsto_subtype_rng.mpr hu_lim
  have hev : (fun n ↦ L₁ (u_sub n)) = fun n ↦ L₂ (u_sub n) := funext fun n ↦
    hspan_eq (u n) (hu_mem n) (hu_T₀ n)
  have ht1 : Tendsto (fun n ↦ L₁ (u_sub n)) atTop (𝓝 (L₁ g)) := (L₁.continuous.tendsto g).comp
    hu_sub_lim
  have ht2 : Tendsto (fun n ↦ L₂ (u_sub n)) atTop (𝓝 (L₂ g)) := (L₂.continuous.tendsto g).comp
    hu_sub_lim
  have heq := tendsto_nhds_unique (ht1.congr fun n ↦ congrFun hev n) ht2
  simpa only [L₁, gradientOperator_add_smul_eq] using heq
/-- **Proposition 1, Component 2b (Equation (1) asymptotic linear representation)** given
`IsDataFusedTangentGradient` and `IsDataFusedAsymptoticallyLinear`. -/
theorem tendsto_measureReal_dataFusedRAL_representation_of_tangentGradient
    [Fintype I] [Fintype J] [DecidableEq J] {𝒲 : Type*} [MeasurableSpace 𝒲]
    {𝒫₀ : Set (Measure 𝒵)} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {η_eff : J → Lp ℝ 2 P₀}
    {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁) (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n))
    (htg : IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ ξ)
    (hAL : IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z β_tilde T ψ γ ξ) :
    ∃ φ : I → Lp ℝ 2 P₀, IsGradientAt 𝒫₀ τ P₀ φ ∧
      ψ = dataFusedLinearInfluence P₀ φ ξ η_eff ∧
      ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
        ‖√(n : ℝ) • (T n ω - τ P₀ -
          dataFusedEmpiricalInfluence P₀ (Z n ω) (dataFusedLinearInfluence P₀ φ ξ η_eff) -
          ξ.toEuclideanLin (β_tilde n ω - β₀ P₀))‖}) atTop (𝓝 0) := by
  let φ : I → Lp ℝ 2 P₀ := fun i ↦ ψ i + ∑ j : J, ξ i j • η_eff j
  have hφ_grad : IsGradientAt 𝒫₀ τ P₀ φ :=
    (isGradientAt_add_smul_iff_isDataFusedTangentGradient hτ hAL.1 hη).mpr htg
  have hψ_eq : ψ = dataFusedLinearInfluence P₀ φ ξ η_eff :=
    (dataFusedLinearInfluence_add_smul P₀ ψ ξ η_eff).symm
  refine ⟨φ, hφ_grad, hψ_eq, fun ε hε ↦ ?_⟩; rw [← hψ_eq]
  exact tendsto_measureReal_linear_rep_of_isDataFusedAL hExt hUnb₀ hβ hAL ε hε
/-- **Proposition 1 (`\label{characterization}`, `EFusion.tex:365–376`, Eq. (1))**: every
data-fused RAL estimator admits a representation $T_n(\tilde{\beta}) = \tau + n^{-1}\sum_{i=1}^n
\{\phi(Z_i) - \xi \eta_{\mathrm{eff}}(Z_i)\} + \xi(\tilde{\beta} - \beta) + o_p(n^{-1/2})$ with
$\phi$ an internal influence function for $\tau$. -/
theorem tendsto_measureReal_dataFusedRAL_representation [Fintype I] [Fintype J]
    [DecidableEq J] {𝒲 : Type*} [MeasurableSpace 𝒲] {𝒫₀ : Set (Measure 𝒵)}
    {𝒫₁ : Set (Measure 𝒲)} {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ J} {β₁ : Measure 𝒲 → EuclideanSpace ℝ J}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁]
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
    ∃ φ : I → Lp ℝ 2 P₀, IsGradientAt 𝒫₀ τ P₀ φ ∧
      ψ = dataFusedLinearInfluence P₀ φ ξ η_eff ∧
      ∀ ε > 0, Tendsto (fun n ↦ (ℙn n).real {ω | ε ≤
        ‖√(n : ℝ) • (T n ω - τ P₀ -
          dataFusedEmpiricalInfluence P₀ (Z n ω) (dataFusedLinearInfluence P₀ φ ξ η_eff) -
          ξ.toEuclideanLin (β_tilde n ω - β₀ P₀))‖}) atTop (𝓝 0) :=
  tendsto_measureReal_dataFusedRAL_representation_of_tangentGradient hτ hη.1 hExt hUnb₀ hβ
    (isDataFusedTangentGradient_of_isDataFusedRAL hτ hη hExt hUnb₀ hDense hRAL) hRAL.2
/-- **Proposition 1 (Full Asymptotic Normality,
`EFusion.tex:365–376`)**: $\sqrt{n}(T_n(\tilde{\beta}) - \tau(P_0)) \xrightarrow{d}
N(0, \mathrm{dataFusedRALCov})$. -/
theorem tendstoInDistribution_dataFusedRAL [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {𝒲 : Type*} [MeasurableSpace 𝒲] {𝒫₀ : Set (Measure 𝒵)} {𝒫₁ : Set (Measure 𝒲)}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ J}
    {β₁ : Measure 𝒲 → EuclideanSpace ℝ J} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {P₁ : Measure 𝒲} [IsProbabilityMeasure P₁] {η_eff : J → Lp ℝ 2 P₀}
    {m : ℕ → ℕ} {ρ : ℝ} {S₁ : Matrix J J ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → Ω n → EuclideanSpace ℝ J} {S₁_hat : (n : ℕ) → Ω n → Matrix J J ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M_law : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M_law]
    {ψ : I → Lp ℝ 2 P₀} {γ : EuclideanSpace ℝ J → EuclideanSpace ℝ I} {ξ : Matrix I J ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀) (hη : IsGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ExternalSummaryAssumption m ρ (β₁ P₁) S₁ ℙn β_tilde S₁_hat)
    (hUnb₀ : IsUnbiasedSummary β₀ β₁ P₀ P₁)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (β_tilde n) (ℙn n))
    (hβ : ∀ n, AEMeasurable (β_tilde n) (ℙn n)) (hT : ∀ n, AEMeasurable (T n) (ℙn n))
    (hDense : HasDenseCoupledLANSubmodels 𝒫₀ 𝒫₁ β₀ β₁ P₀ P₁ m S₁ ℙn Z β_tilde)
    (hRAL : IsDataFusedRAL 𝒫₀ 𝒫₁ P₀ P₁ τ β₀ β₁ m S₁ ℙn Z β_tilde T M_law ψ γ ξ) :
    ∃ φ : I → Lp ℝ 2 P₀, IsGradientAt 𝒫₀ τ P₀ φ ∧
      ψ = dataFusedLinearInfluence P₀ φ ξ η_eff ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
        (multivariateGaussian 0 (dataFusedRALCov P₀ φ η_eff S₁ ρ ξ)) := by
  obtain ⟨φ, hφ_grad, hψ_eq, hrep⟩ := tendsto_measureReal_dataFusedRAL_representation
    hτ hη hExt hUnb₀ hβ hDense hRAL
  refine ⟨φ, hφ_grad, hψ_eq, ?_⟩
  have hlin := tendstoInDistribution_dataFusedLinear_of_indep hZ_indep hZ_meas hZ_ident hZ_indep_ext
    hExt hUnb₀ hβ (dataFusedLinearInfluence_mem_zeroMeanL2 ξ hφ_grad.1 hη.1) ξ
  rw [l2CovMatrix_dataFusedLinearInfluence] at hlin
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hlin
    (fun n ↦ ((continuous_const_smul √(n : ℝ)).measurable.comp
      ((continuous_id.sub (continuous_const (y := τ P₀))).measurable)).comp_aemeasurable
      (hT n)) fun ε hε ↦ ?_
  refine (hrep ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq]; rw [dist_eq_norm]
  have h_v : √(n : ℝ) • (T n ω - τ P₀ -
        dataFusedEmpiricalInfluence P₀ (Z n ω) (dataFusedLinearInfluence P₀ φ ξ η_eff) -
        ξ.toEuclideanLin (β_tilde n ω - β₀ P₀)) =
      √(n : ℝ) • (T n ω - τ P₀) -
        (√(n : ℝ) • dataFusedEmpiricalInfluence P₀ (Z n ω)
          (dataFusedLinearInfluence P₀ φ ξ η_eff) +
        ξ.toEuclideanLin (√(n : ℝ) • (β_tilde n ω - β₀ P₀))) := by
    rw [LinearMap.map_smul, ← smul_add, ← smul_sub]; congr 1; abel
  rw [h_v]
private lemma integral_symmBernoulliBool_prod (h : Bool × Bool → ℝ) :
    let P_bool : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac false
    ∫ z, h z ∂(P_bool.prod P_bool) =
      (4 : ℝ)⁻¹ * (h (true, true) + h (true, false) + h (false, true) + h (false, false)) := by
  intro P_bool
  have : IsProbabilityMeasure P_bool := isProbabilityMeasure_symmBernoulliBool
  have h2t : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hint_bool (g : Bool → ℝ) :
      ∫ b, g b ∂P_bool = (2 : ℝ)⁻¹ * (g true + g false) := by
    rw [integral_add_measure (Integrable.of_finite.smul_measure h2t)
      (Integrable.of_finite.smul_measure h2t),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp; ring
  rw [integral_prod h Integrable.of_finite]
  simp_rw [hint_bool]; ring
/-- **Proposition 1, Component 4b ($p = 2, q = 1$ counterexample for Formalization Notes)**: on
`Bool × Bool` with product symmetric Bernoulli law $P_0$, nonsingular canonical gradients
$(\phi, \eta_{\mathrm{eff}})$ and nonsingular `ψ` satisfy `dataFusedRALCov ≠
dataFusedRALCovPaperDisplay` and `¬ (dataFusedRALCovPaperDisplay ...).IsSymm`
(`EFusion.tex`, line 373, `arXiv:2210.00200v7`). -/
theorem exists_dataFusedRALCov_ne_paperDisplay_fin2 :
    ∃ (P₀ : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P₀)
      (τ : Measure (Bool × Bool) → EuclideanSpace ℝ (Fin 2))
      (β₀ : Measure (Bool × Bool) → EuclideanSpace ℝ (Fin 1))
      (φ : Fin 2 → Lp ℝ 2 P₀) (η_eff : Fin 1 → Lp ℝ 2 P₀) (ξ : Matrix (Fin 2) (Fin 1) ℝ),
      IsCanonicalGradientAt (probMeasureModel (Bool × Bool)) τ P₀ φ ∧
      IsCanonicalGradientAt (probMeasureModel (Bool × Bool)) β₀ P₀ η_eff ∧
      (l2CovMatrix P₀ φ).PosDef ∧ (l2CovMatrix P₀ η_eff).PosDef ∧
      (l2CovMatrix P₀ (dataFusedLinearInfluence P₀ φ ξ η_eff)).PosDef ∧
      dataFusedRALCov P₀ φ η_eff (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ξ ≠
        dataFusedRALCovPaperDisplay P₀ φ η_eff (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ξ ∧
      ¬ (dataFusedRALCovPaperDisplay P₀ φ η_eff (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 ξ).IsSymm := by
  let P_bool : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.dirac true +
    (2⁻¹ : ℝ≥0∞) • Measure.dirac false
  have hP_bool : IsProbabilityMeasure P_bool := isProbabilityMeasure_symmBernoulliBool
  let P₀ : Measure (Bool × Bool) := P_bool.prod P_bool
  have hP₀ : IsProbabilityMeasure P₀ := inferInstance
  let f₀ : Bool × Bool → ℝ := fun z ↦ if z.1 then 1 else -1
  let f₁ : Bool × Bool → ℝ := fun z ↦ if z.2 then 1 else -1
  have hf₀_meas : Measurable f₀ := measurable_of_finite f₀
  have hf₁_meas : Measurable f₁ := measurable_of_finite f₁
  have hf₀_bdd (z : Bool × Bool) : |f₀ z| ≤ 1 := by rcases z with ⟨_ | _, _⟩ <;> simp [f₀]
  have hf₁_bdd (z : Bool × Bool) : |f₁ z| ≤ 1 := by rcases z with ⟨_, _ | _⟩ <;> simp [f₁]
  have hf₀_lp : MemLp f₀ 2 P₀ := MemLp.of_bound hf₀_meas.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf₀_bdd z)
  have hf₁_lp : MemLp f₁ 2 P₀ := MemLp.of_bound hf₁_meas.aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hf₁_bdd z)
  let u₀ : Lp ℝ 2 P₀ := (zeroMeanL2 P₀).starProjection (hf₀_lp.toLp f₀)
  let u₁ : Lp ℝ 2 P₀ := (zeroMeanL2 P₀).starProjection (hf₁_lp.toLp f₁)
  have hf₀_mean : ∫ z, f₀ z ∂P₀ = 0 := by rw [integral_symmBernoulliBool_prod]; norm_num [f₀]
  have hf₁_mean : ∫ z, f₁ z ∂P₀ = 0 := by rw [integral_symmBernoulliBool_prod]; norm_num [f₁]
  have hu₀_eq : u₀ = hf₀_lp.toLp f₀ := Submodule.starProjection_eq_self_iff.mpr
    (mem_zeroMeanL2_iff.mpr ((integral_congr_ae hf₀_lp.coeFn_toLp).trans hf₀_mean))
  have hu₁_eq : u₁ = hf₁_lp.toLp f₁ := Submodule.starProjection_eq_self_iff.mpr
    (mem_zeroMeanL2_iff.mpr ((integral_congr_ae hf₁_lp.coeFn_toLp).trans hf₁_mean))
  have hu₀₀ : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [hu₀_eq, L2.inner_def]
    have hint : (fun z ↦ ⟪(hf₀_lp.toLp f₀) z, (hf₀_lp.toLp f₀) z⟫_ℝ) =ᵐ[P₀]
        fun z ↦ f₀ z * f₀ z := by
      filter_upwards [hf₀_lp.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hint, integral_symmBernoulliBool_prod]; norm_num [f₀]
  have hu₁₁ : ⟪u₁, u₁⟫_ℝ = 1 := by
    rw [hu₁_eq, L2.inner_def]
    have hint : (fun z ↦ ⟪(hf₁_lp.toLp f₁) z, (hf₁_lp.toLp f₁) z⟫_ℝ) =ᵐ[P₀]
        fun z ↦ f₁ z * f₁ z := by
      filter_upwards [hf₁_lp.coeFn_toLp] with z hz
      rw [hz, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hint, integral_symmBernoulliBool_prod]; norm_num [f₁]
  have hu₀₁ : ⟪u₀, u₁⟫_ℝ = 0 := by
    rw [hu₀_eq, hu₁_eq, L2.inner_def]
    have hint : (fun z ↦ ⟪(hf₀_lp.toLp f₀) z, (hf₁_lp.toLp f₁) z⟫_ℝ) =ᵐ[P₀]
        fun z ↦ f₁ z * f₀ z := by
      filter_upwards [hf₀_lp.coeFn_toLp, hf₁_lp.coeFn_toLp] with z hz0 hz1
      rw [hz0, hz1, RCLike.inner_apply, conj_trivial]
    rw [integral_congr_ae hint, integral_symmBernoulliBool_prod]; norm_num [f₀, f₁]
  let τ : Measure (Bool × Bool) → EuclideanSpace ℝ (Fin 2) :=
    fun Q ↦ toLp 2 ![∫ z, f₀ z ∂Q, ∫ z, f₁ z ∂Q]
  let β₀ : Measure (Bool × Bool) → EuclideanSpace ℝ (Fin 1) := meanFunctional1 f₀
  let φ : Fin 2 → Lp ℝ 2 P₀ := ![u₀, u₁]
  let η_eff : Fin 1 → Lp ℝ 2 P₀ := ![u₀]
  let ξ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![0], ![1]]
  have hβ_can : IsCanonicalGradientAt (probMeasureModel (Bool × Bool)) β₀ P₀ η_eff := by
    convert isCanonicalGradientAt_meanFunctional1 hf₀_meas ⟨1, hf₀_bdd⟩ hf₀_lp using 1
    ext j; fin_cases j; rfl
  have hτ_can : IsCanonicalGradientAt (probMeasureModel (Bool × Bool)) τ P₀ φ := by
    have h0 := isCanonicalGradientAt_meanFunctional1 hf₀_meas ⟨1, hf₀_bdd⟩ hf₀_lp
    have h1 := isCanonicalGradientAt_meanFunctional1 hf₁_meas ⟨1, hf₁_bdd⟩ hf₁_lp
    let E₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.of ![![1], ![0]] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap
    let E₁ : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (Matrix.of ![![0], ![1]] : Matrix (Fin 2) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap
    have hτ_eq : τ = fun Q ↦ E₀ (meanFunctional1 f₀ Q) + E₁ (meanFunctional1 f₁ Q) := by
      ext Q i; fin_cases i <;>
        simp [τ, E₀, E₁, Matrix.toLpLin_apply, dotProduct, meanFunctional1_apply]
    have hφ_mem : ∀ i, φ i ∈ semiparametricTangentSpace (probMeasureModel (Bool × Bool)) P₀ :=
      fun i ↦ by fin_cases i <;> [exact h0.1 0; exact h1.1 0]
    refine ⟨hφ_mem, ?_⟩
    have hgrad_eq :
        gradientOperator P₀ (semiparametricTangentSpace (probMeasureModel (Bool × Bool)) P₀)
          φ = E₀.comp (gradientOperator P₀ _ (fun _ : Fin 1 ↦ u₀)) +
        E₁.comp (gradientOperator P₀ _ (fun _ : Fin 1 ↦ u₁)) := by
      ext g i; fin_cases i <;>
        simp [φ, E₀, E₁, Matrix.toLpLin_apply, dotProduct, gradientOperator_apply_apply]
    rw [hτ_eq, hgrad_eq]
    exact (h0.2.clm_comp E₀).add (h1.2.clm_comp E₁)
  have hφ_cov : l2CovMatrix P₀ φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> dsimp only
    · rw [l2CovMatrix_apply]; change ⟪u₀, u₀⟫_ℝ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0
      rw [Matrix.one_apply_eq]; exact hu₀₀
    · rw [l2CovMatrix_apply]; change ⟪u₀, u₁⟫_ℝ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1
      rw [Matrix.one_apply_ne (by decide)]; exact hu₀₁
    · rw [l2CovMatrix_apply]; change ⟪u₁, u₀⟫_ℝ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0
      rw [Matrix.one_apply_ne (by decide), real_inner_comm]; exact hu₀₁
    · rw [l2CovMatrix_apply]; change ⟪u₁, u₁⟫_ℝ = (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
      rw [Matrix.one_apply_eq]; exact hu₁₁
  have hη_cov : l2CovMatrix P₀ η_eff = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp only [η_eff, l2CovMatrix_apply, Matrix.one_apply_eq]
    exact hu₀₀
  have hψ_pd : (l2CovMatrix P₀ (dataFusedLinearInfluence P₀ φ ξ η_eff)).PosDef := by
    have hM : l2CovMatrix P₀ (dataFusedLinearInfluence P₀ φ ξ η_eff) =
        !![(1 : ℝ), -1; -1, 2] := by
      have h₁₀ : ⟪u₁, u₀⟫_ℝ = 0 := by rw [real_inner_comm, hu₀₁]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, dataFusedLinearInfluence_apply, φ, η_eff, ξ,
          l2CovMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fintype.sum_unique, zero_smul, sub_zero,
          one_smul, inner_sub_left, inner_sub_right]
      · exact hu₀₀
      · rw [hu₀₁, hu₀₀]; norm_num
      · rw [h₁₀, hu₀₀]; norm_num
      · rw [hu₁₁, hu₀₁, h₁₀, hu₀₀]; norm_num
    rw [hM, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : x 0 * (1 * x 0 + (-1) * x 1) + x 1 * ((-1) * x 0 + 2 * x 1) =
        (x 0 - x 1) ^ 2 + (x 1) ^ 2 := by ring
    rw [hsq]
    rcases hx_ne with h0 | h1
    · by_cases h1' : x 1 = 0
      · simp [h1', sq_pos_of_ne_zero h0]
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1')
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h1)
  have h10 : (ξ * l2InnerMatrix P₀ η_eff φ) 1 0 = 1 := by
    simp only [Matrix.mul_apply, l2InnerMatrix_apply, ξ, φ, η_eff, Fintype.sum_unique,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hu₀₀, one_mul]
  have h01 : (ξ * l2InnerMatrix P₀ η_eff φ) 0 1 = 0 := by
    simp only [Matrix.mul_apply, l2InnerMatrix_apply, ξ, φ, η_eff, Fintype.sum_unique,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hu₀₁, zero_mul]
  have hM_not_symm : ¬ (ξ * l2InnerMatrix P₀ η_eff φ).IsSymm := fun hsymm ↦ by
    have heq := congrFun (congrFun hsymm 0) 1
    rw [Matrix.transpose_apply, h10, h01] at heq; norm_num at heq
  have h_ne : dataFusedRALCov P₀ φ η_eff 1 1 ξ ≠ dataFusedRALCovPaperDisplay P₀ φ η_eff 1 1 ξ :=
    mt (dataFusedRALCov_eq_paperDisplay_iff P₀ φ η_eff 1 1 ξ).mp hM_not_symm
  have h_disp_not_symm : ¬ (dataFusedRALCovPaperDisplay P₀ φ η_eff 1 1 ξ).IsSymm :=
    fun hdisp_symm ↦ by
      have hcov_symm : (dataFusedRALCov P₀ φ η_eff 1 1 ξ).IsSymm := by
        simpa [Matrix.isHermitian_iff_isSymm] using
          isHermitian_dataFusedRALCov P₀ φ η_eff Matrix.PosSemidef.one.isHermitian 1 ξ
      have hdiff_symm := hcov_symm.sub hdisp_symm
      rw [dataFusedRALCov_sub_paperDisplay_eq] at hdiff_symm
      have heq := congrFun (congrFun hdiff_symm 0) 1
      simp only [Matrix.transpose_apply, Matrix.sub_apply, h10, h01, sub_zero, zero_sub] at heq
      norm_num at heq
  exact ⟨P₀, hP₀, τ, β₀, φ, η_eff, ξ, hτ_can, hβ_can, hφ_cov.symm ▸ Matrix.PosDef.one,
    hη_cov.symm ▸ Matrix.PosDef.one, hψ_pd, h_ne, h_disp_not_symm⟩
end Proposition1
end Papers.arxiv_2210_00200
