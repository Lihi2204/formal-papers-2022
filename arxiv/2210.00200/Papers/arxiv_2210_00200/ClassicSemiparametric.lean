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

public import PaperLib.Statistics.Asymptotic.HajekConvolution.Efficiency
public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky

/-!
# Section 2: The Classic Semiparametric Theory (`arXiv:2210.00200v7`, `EFusion.tex` lines 223–304)
This module formalizes Section 2 of Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao,
*"Semiparametric Efficient Fusion of Individual Data and Summary Statistics"*
(`arXiv:2210.00200v7`):
1. **Definition 1 (`\label{classical estimator}`, `EFusion.tex` lines 231–236)**:
   `IsRegularInternalEstimator`, `internalInfluenceSum`, `IsAsymptoticallyLinearInternal`, and
   `IsRALInternalEstimator`.
2. **Cramér–Rao Bound, Semiparametric Efficiency Bound, and Known-$\beta$ Influence
   (`EFusion.tex` lines 242–255, 284–288)**: `parametricCramerRaoBound`, `knownBetaGainMatrix`,
   `knownBetaInfluence`, and `knownBetaEfficiencyBound`.
-/

public section
open Filter Matrix MeasureTheory ProbabilityTheory Real Set WithLp
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2210_00200

/-! ### 1. Definition 1: Regular, Asymptotically Linear, and RAL Internal Estimators -/

section ClassicalEstimator

variable {K I 𝒵 : Type*} [MeasurableSpace 𝒵] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
/-- **Definition 1, Part 1 (`\label{classical estimator}`, `EFusion.tex:231–232`)**: regularity
of an internal estimator sequence `T` along all local parameter sequences
`√n • (θ_seq n - θ₀) → h`. -/
@[expose]
def IsRegularInternalEstimator [Fintype I] (ℙn_param : (n : ℕ) → EuclideanSpace ℝ K → Measure (Ω n))
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)] (P₀_param : EuclideanSpace ℝ K → Measure 𝒵)
    (τ : Measure 𝒵 → EuclideanSpace ℝ I) (θ₀ : EuclideanSpace ℝ K)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I)
    (M : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M] : Prop :=
  ∀ (h : EuclideanSpace ℝ K) (θ_seq : ℕ → EuclideanSpace ℝ K),
    Tendsto (fun n : ℕ ↦ √(n : ℝ) • (θ_seq n - θ₀)) atTop (𝓝 h) →
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ (P₀_param (θ_seq n)))) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) (fun n : ℕ ↦ ℙn_param n (θ_seq n)) M
/-- Bridge from `IsRegularInternalEstimator` to `ProbabilityTheory.IsLocallyRegularEstimator` along
local rays `θ_seq n = θ₀ + (√n)⁻¹ • h` at rate `r n = √n`. -/
theorem IsRegularInternalEstimator.isLocallyRegularEstimator [Fintype I]
    {ℙn_param : (n : ℕ) → EuclideanSpace ℝ K → Measure (Ω n)}
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)] {P₀_param : EuclideanSpace ℝ K → Measure 𝒵}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {θ₀ : EuclideanSpace ℝ K}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {M : Measure (EuclideanSpace ℝ I)} [IsProbabilityMeasure M]
    (hReg : IsRegularInternalEstimator ℙn_param P₀_param τ θ₀ T M) :
    IsLocallyRegularEstimator atTop ℙn_param θ₀ (fun n : ℕ ↦ √(n : ℝ)) (τ ∘ P₀_param) T M := by
  intro h; refine hReg h (fun n ↦ θ₀ + (√(n : ℝ))⁻¹ • h) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [add_sub_cancel_left, smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hn))]
omit [∀ n, MeasurableSpace (Ω n)] in
/-- The empirical average `n⁻¹ • ∑ j : Fin n, φ(Z_j)` of an internal influence tuple `φ`. -/
@[expose]
noncomputable def internalInfluenceSum {P₀ : Measure 𝒵}
    (Z : (n : ℕ) → Fin n → Ω n → 𝒵) (φ : I → Lp ℝ 2 P₀) (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ I :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, (EuclideanSpace.equiv I ℝ).symm (fun i ↦ φ i (Z n j ω))
omit [∀ n, MeasurableSpace (Ω n)] in
/-- Coordinate evaluation of `internalInfluenceSum`. -/
@[simp, grind =] theorem internalInfluenceSum_apply {P₀ : Measure 𝒵} (Z : (n : ℕ) → Fin n → Ω n → 𝒵)
    (φ : I → Lp ℝ 2 P₀) (n : ℕ) (ω : Ω n) (i : I) :
    (internalInfluenceSum Z φ n ω).ofLp i = (n : ℝ)⁻¹ * ∑ j : Fin n, φ i (Z n j ω) := by
  simp [internalInfluenceSum]
/-- **Definition 1, Part 2 (`\label{classical estimator}`, `EFusion.tex:233–234`)**: asymptotic
linearity of an internal estimator sequence `T` with influence function `φ : I → Lp ℝ 2 P₀`. -/
@[expose]
def IsAsymptoticallyLinearInternal [Fintype I] (ℙn : (n : ℕ) → Measure (Ω n)) (P₀ : Measure 𝒵)
    [IsProbabilityMeasure P₀] (Z : (n : ℕ) → Fin n → Ω n → 𝒵) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I) (φ : I → Lp ℝ 2 P₀) : Prop :=
  (∀ i, φ i ∈ zeroMeanL2 P₀) ∧ (l2CovMatrix P₀ φ).PosDef ∧ ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ ↦ (ℙn n).real
      {ω | ε ≤ ‖√(n : ℝ) • (T n ω - τ P₀ - internalInfluenceSum Z φ n ω)‖}) atTop (𝓝 0)
/-- Unfolding equivalence for `IsAsymptoticallyLinearInternal`. -/
theorem isAsymptoticallyLinearInternal_iff [Fintype I] {ℙn : (n : ℕ) → Measure (Ω n)}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {Z : (n : ℕ) → Fin n → Ω n → 𝒵}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {φ : I → Lp ℝ 2 P₀} : IsAsymptoticallyLinearInternal ℙn P₀ Z τ T φ ↔
      (∀ i, φ i ∈ zeroMeanL2 P₀) ∧ (l2CovMatrix P₀ φ).PosDef ∧ ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ (ℙn n).real
          {ω | ε ≤ ‖√(n : ℝ) • (T n ω - τ P₀ - internalInfluenceSum Z φ n ω)‖}) atTop (𝓝 0) :=
  by rfl
/-- **Definition 1, Part 3 (`\label{classical estimator}`, `EFusion.tex:235–236`)**: an internal
estimator sequence `T` is **regular and asymptotically linear (RAL)** if it is both regular and
asymptotically linear. -/
def IsRALInternalEstimator [Fintype I] (ℙn_param : (n : ℕ) → EuclideanSpace ℝ K → Measure (Ω n))
    [∀ n θ, IsProbabilityMeasure (ℙn_param n θ)] (P₀_param : EuclideanSpace ℝ K → Measure 𝒵)
    (θ₀ : EuclideanSpace ℝ K) [IsProbabilityMeasure (P₀_param θ₀)]
    (Z : (n : ℕ) → Fin n → Ω n → 𝒵) (τ : Measure 𝒵 → EuclideanSpace ℝ I)
    (T : (n : ℕ) → Ω n → EuclideanSpace ℝ I) (φ : I → Lp ℝ 2 (P₀_param θ₀))
    (M : Measure (EuclideanSpace ℝ I)) [IsProbabilityMeasure M] : Prop :=
  IsRegularInternalEstimator ℙn_param P₀_param τ θ₀ T M ∧
    IsAsymptoticallyLinearInternal (fun n ↦ ℙn_param n θ₀) (P₀_param θ₀) Z τ T φ
/-- **Asymptotic normality of asymptotically linear internal estimators (Definition 1)**. -/
theorem IsAsymptoticallyLinearInternal.tendstoInDistribution [Fintype I] [DecidableEq I]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {Z : (n : ℕ) → Fin n → Ω n → 𝒵}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {φ : I → Lp ℝ 2 P₀} (hAL : IsAsymptoticallyLinearInternal ℙn P₀ Z τ T φ)
    (hT : ∀ n, AEMeasurable (T n) (ℙn n)) (hCLT : TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • internalInfluenceSum Z φ n ω) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
      ℙn (multivariateGaussian 0 (l2CovMatrix P₀ φ))) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
      (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I)
      ℙn (multivariateGaussian 0 (l2CovMatrix P₀ φ)) := by
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hCLT
    (fun n ↦ ((hT n).sub_const (τ P₀)).const_smul √(n : ℝ)) fun ε hε ↦
      (hAL.2.2 ε hε).congr fun n ↦ ?_
  congr 1; ext ω; simp only [mem_ofPred_eq, dist_eq_norm, ← smul_sub]
end ClassicalEstimator

/-! ### 2. Cramér–Rao Bound, Semiparametric Efficiency Bound, and Known-$\beta$ Influence -/

section CramerRaoAndKnownBeta

variable {𝒵 I J K : Type*} [MeasurableSpace 𝒵]
/-- **Parametric Cramér–Rao lower bound (`EFusion.tex:242–243`)**:
$V_\theta = J_\tau I_\theta^{-1} J_\tau^\T$. -/
noncomputable def parametricCramerRaoBound [Fintype K] [DecidableEq K]
    (J_τ : Matrix I K ℝ) (I_θ : Matrix K K ℝ) : Matrix I I ℝ := J_τ * I_θ⁻¹ * J_τᵀ
/-- Definitional unfolding of `parametricCramerRaoBound`. -/
theorem parametricCramerRaoBound_def [Fintype K] [DecidableEq K]
    (J_τ : Matrix I K ℝ) (I_θ : Matrix K K ℝ) :
    parametricCramerRaoBound J_τ I_θ = J_τ * I_θ⁻¹ * J_τᵀ := by rfl
/-- `parametricCramerRaoBound J_τ I_θ` is positive semidefinite when `I_θ.PosDef`. -/
theorem posSemidef_parametricCramerRaoBound [Fintype K] [DecidableEq K]
    (J_τ : Matrix I K ℝ) {I_θ : Matrix K K ℝ} (hI : I_θ.PosDef) :
    (parametricCramerRaoBound J_τ I_θ).PosSemidef := by
  simpa [parametricCramerRaoBound] using hI.posSemidef.inv.mul_mul_conjTranspose_same J_τ
/-- **Known-$\beta$ projection gain matrix (`EFusion.tex:284–286`)**. -/
noncomputable def knownBetaGainMatrix [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) : Matrix I J ℝ :=
  l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹
/-- Definitional unfolding of `knownBetaGainMatrix`. -/
theorem knownBetaGainMatrix_def [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) : knownBetaGainMatrix P₀ φ_eff η_eff =
      l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹ := by rfl
/-- **Known-$\beta$ efficient influence function (Bickel et al. 1993, Section 3.2 Example 3,
`EFusion.tex:284–286`)**: $\phi_{\mathrm{eff}} - E(\phi_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)
\{E(\eta_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)\}^{-1}\eta_{\mathrm{eff}}$. -/
noncomputable def knownBetaInfluence [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) : I → Lp ℝ 2 P₀ :=
  fun i ↦ φ_eff i - ∑ j : J, knownBetaGainMatrix P₀ φ_eff η_eff i j • η_eff j
/-- Coordinate evaluation of `knownBetaInfluence`. -/
theorem knownBetaInfluence_apply [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (i : I) : knownBetaInfluence P₀ φ_eff η_eff i =
      φ_eff i - ∑ j : J, knownBetaGainMatrix P₀ φ_eff η_eff i j • η_eff j := by rfl
/-- **Known-$\beta$ semiparametric efficiency bound (`EFusion.tex:284–288`)**. -/
noncomputable def knownBetaEfficiencyBound [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) : Matrix I I ℝ :=
  l2CovMatrix P₀ φ_eff -
    l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹ * (l2InnerMatrix P₀ φ_eff η_eff)ᵀ
/-- Definitional unfolding of `knownBetaEfficiencyBound`. -/
theorem knownBetaEfficiencyBound_def [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) :
    knownBetaEfficiencyBound P₀ φ_eff η_eff = l2CovMatrix P₀ φ_eff -
      l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹ * (l2InnerMatrix P₀ φ_eff η_eff)ᵀ :=
  by rfl
/-- `knownBetaEfficiencyBound` as `l2CovMatrix` minus `parametricCramerRaoBound`. -/
theorem knownBetaEfficiencyBound_eq_sub_parametricCramerRaoBound [Fintype J] [DecidableEq J]
    (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) :
    knownBetaEfficiencyBound P₀ φ_eff η_eff = l2CovMatrix P₀ φ_eff -
      parametricCramerRaoBound (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) := by rfl
/-- Zero-mean preservation of `knownBetaInfluence P₀ φ_eff η_eff` in `zeroMeanL2 P₀`. -/
theorem knownBetaInfluence_mem_zeroMeanL2 [Fintype J] [DecidableEq J] {P₀ : Measure 𝒵}
    [IsFiniteMeasure P₀] {φ_eff : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀}
    (hφ : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη : ∀ j, η_eff j ∈ zeroMeanL2 P₀) (i : I) :
    knownBetaInfluence P₀ φ_eff η_eff i ∈ zeroMeanL2 P₀ := by
  rw [knownBetaInfluence_apply]
  exact (zeroMeanL2 P₀).sub_mem (hφ i)
    (Submodule.sum_mem _ fun j _ ↦ (zeroMeanL2 P₀).smul_mem _ (hη j))
/-- Exact $L^2(P_0)$-orthogonality of `knownBetaInfluence P₀ φ_eff η_eff` to `η_eff`. -/
theorem l2InnerMatrix_knownBetaInfluence_right [Fintype J] [DecidableEq J] {P₀ : Measure 𝒵}
    (φ_eff : I → Lp ℝ 2 P₀) {η_eff : J → Lp ℝ 2 P₀} (hη : (l2CovMatrix P₀ η_eff).PosDef) :
    l2InnerMatrix P₀ (knownBetaInfluence P₀ φ_eff η_eff) η_eff = 0 := by
  have hmul : (l2CovMatrix P₀ η_eff)⁻¹ * l2CovMatrix P₀ η_eff = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hη.det_pos.ne')
  ext i k
  rw [l2InnerMatrix_apply, knownBetaInfluence_apply, inner_sub_left, sum_inner, Matrix.zero_apply]
  have hsum : ∑ j : J, ⟪knownBetaGainMatrix P₀ φ_eff η_eff i j • η_eff j, η_eff k⟫_ℝ =
      (knownBetaGainMatrix P₀ φ_eff η_eff * l2CovMatrix P₀ η_eff) i k := by
    simp only [inner_smul_left, RCLike.conj_to_real, Matrix.mul_apply, l2CovMatrix_apply]
  rw [hsum, knownBetaGainMatrix_def, Matrix.mul_assoc, hmul, Matrix.mul_one,
    l2InnerMatrix_apply, sub_self]
/-- Pointwise $L^2(P_0)$-orthogonality `⟪knownBetaInfluence P₀ φ_eff η_eff i, η_eff j⟫_ℝ = 0`. -/
theorem inner_knownBetaInfluence_eq_zero [Fintype J] [DecidableEq J] {P₀ : Measure 𝒵}
    (φ_eff : I → Lp ℝ 2 P₀) {η_eff : J → Lp ℝ 2 P₀} (hη : (l2CovMatrix P₀ η_eff).PosDef)
    (i : I) (j : J) : ⟪knownBetaInfluence P₀ φ_eff η_eff i, η_eff j⟫_ℝ = 0 := by
  simpa [l2InnerMatrix_apply] using
    congrFun (congrFun (l2InnerMatrix_knownBetaInfluence_right φ_eff hη) i) j
/-- **Covariance matrix of the known-$\beta$ efficient influence function
(`EFusion.tex:284–288`)**. -/
theorem l2CovMatrix_knownBetaInfluence [Fintype J] [DecidableEq J] {P₀ : Measure 𝒵}
    (φ_eff : I → Lp ℝ 2 P₀) {η_eff : J → Lp ℝ 2 P₀} (hη : (l2CovMatrix P₀ η_eff).PosDef) :
    l2CovMatrix P₀ (knownBetaInfluence P₀ φ_eff η_eff) =
      knownBetaEfficiencyBound P₀ φ_eff η_eff := by
  let proj : I → Lp ℝ 2 P₀ := fun i ↦ ∑ j : J, knownBetaGainMatrix P₀ φ_eff η_eff i j • η_eff j
  have horth : ∀ i₁ i₂, ⟪knownBetaInfluence P₀ φ_eff η_eff i₁, proj i₂⟫_ℝ = 0 := fun i₁ i₂ ↦ by
    dsimp only [proj]; rw [inner_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [inner_smul_right, inner_knownBetaInfluence_eq_zero φ_eff hη i₁ j, mul_zero]
  have hadd : knownBetaInfluence P₀ φ_eff η_eff + proj = φ_eff := by
    ext i : 1; simp [proj, knownBetaInfluence_apply]
  have hpyth := l2CovMatrix_add_of_inner_eq_zero P₀ horth; rw [hadd] at hpyth
  have hcov_proj : l2CovMatrix P₀ proj = l2InnerMatrix P₀ φ_eff η_eff *
      (l2CovMatrix P₀ η_eff)⁻¹ * (l2InnerMatrix P₀ φ_eff η_eff)ᵀ := by
    have hmul : (l2CovMatrix P₀ η_eff)⁻¹ * l2CovMatrix P₀ η_eff = 1 :=
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hη.det_pos.ne')
    have hsymm_inv : ((l2CovMatrix P₀ η_eff)⁻¹)ᵀ = (l2CovMatrix P₀ η_eff)⁻¹ :=
      Matrix.isHermitian_iff_isSymm.mp hη.posSemidef.inv.isHermitian
    have hmat : knownBetaGainMatrix P₀ φ_eff η_eff *
        (l2CovMatrix P₀ η_eff * (knownBetaGainMatrix P₀ φ_eff η_eff)ᵀ) =
        l2InnerMatrix P₀ φ_eff η_eff * (l2CovMatrix P₀ η_eff)⁻¹ *
          (l2InnerMatrix P₀ φ_eff η_eff)ᵀ := by
      rw [← Matrix.mul_assoc, knownBetaGainMatrix_def, Matrix.transpose_mul, hsymm_inv,
        Matrix.mul_assoc (l2InnerMatrix P₀ φ_eff η_eff), hmul, Matrix.mul_one, Matrix.mul_assoc]
    rw [← hmat]; ext i₁ i₂; dsimp only [proj]; rw [l2CovMatrix_apply, sum_inner, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [inner_sum, Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, l2CovMatrix_apply,
      Matrix.transpose_apply]; ring
  rw [knownBetaEfficiencyBound_def, ← hcov_proj, hpyth, add_sub_cancel_right]
/-- **Loewner variance reduction under known $\beta$ (`EFusion.tex:288`)**. -/
theorem posSemidef_l2CovMatrix_sub_knownBetaEfficiencyBound [Fintype J] [DecidableEq J]
    {P₀ : Measure 𝒵} (φ_eff : I → Lp ℝ 2 P₀) {η_eff : J → Lp ℝ 2 P₀}
    (hη : (l2CovMatrix P₀ η_eff).PosDef) :
    (l2CovMatrix P₀ φ_eff - knownBetaEfficiencyBound P₀ φ_eff η_eff).PosSemidef := by
  rw [knownBetaEfficiencyBound_def, sub_sub_cancel]
  exact posSemidef_parametricCramerRaoBound (l2InnerMatrix P₀ φ_eff η_eff) hη
/-- **Cauchy–Schwarz / Schur complement Cramér–Rao bound for any influence function
(`EFusion.tex:249–253`)**. -/
theorem posSemidef_l2CovMatrix_sub_parametricCramerRaoBound [Finite I] [Fintype K] [DecidableEq K]
    {P₀ : Measure 𝒵} (φ : I → Lp ℝ 2 P₀) {S_θ : K → Lp ℝ 2 P₀} (hS : (l2CovMatrix P₀ S_θ).PosDef) :
    (l2CovMatrix P₀ φ -
      parametricCramerRaoBound (l2InnerMatrix P₀ φ S_θ) (l2CovMatrix P₀ S_θ)).PosSemidef := by
  rw [← knownBetaEfficiencyBound_eq_sub_parametricCramerRaoBound,
    ← l2CovMatrix_knownBetaInfluence φ hS]
  exact posSemidef_l2CovMatrix P₀ (knownBetaInfluence P₀ φ S_θ)
/-- For any gradient `φ` of `τ` at `P₀` relative to `𝒫₀` and any score tuple `S_θ` in
`semiparametricTangentSpace 𝒫₀ P₀`, `l2InnerMatrix P₀ φ S_θ` equals
`l2InnerMatrix P₀ (canonicalGradient 𝒫₀ τ P₀) S_θ`. -/
theorem IsGradientAt.l2InnerMatrix_eq_canonicalGradient [Fintype I] {𝒫₀ : Set (Measure 𝒵)}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {φ : I → Lp ℝ 2 P₀} (hφ : IsGradientAt 𝒫₀ τ P₀ φ) {S_θ : K → Lp ℝ 2 P₀}
    (hS_mem : ∀ k, S_θ k ∈ semiparametricTangentSpace 𝒫₀ P₀) :
    l2InnerMatrix P₀ φ S_θ = l2InnerMatrix P₀ (canonicalGradient 𝒫₀ τ P₀) S_θ := by
  ext i k; rw [l2InnerMatrix_apply, l2InnerMatrix_apply, ← sub_eq_zero, ← inner_sub_left]
  exact Submodule.inner_left_of_mem_orthogonal (hS_mem k)
    (hφ.sub_canonicalGradient_mem_orthogonal i)
/-- **Semiparametric efficiency bound dominates every parametric submodel Cramér–Rao bound
(`EFusion.tex:252–254`)**. -/
theorem posSemidef_efficiencyCovariance_sub_parametricCramerRaoBound
    [Fintype I] [Fintype K] [DecidableEq K] (𝒫₀ : Set (Measure 𝒵))
    (τ : Measure 𝒵 → EuclideanSpace ℝ I) (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀]
    {S_θ : K → Lp ℝ 2 P₀} (hS : (l2CovMatrix P₀ S_θ).PosDef) :
    (efficiencyCovariance 𝒫₀ τ P₀ - parametricCramerRaoBound
      (l2InnerMatrix P₀ (canonicalGradient 𝒫₀ τ P₀) S_θ) (l2CovMatrix P₀ S_θ)).PosSemidef := by
  rw [efficiencyCovariance_def]
  exact posSemidef_l2CovMatrix_sub_parametricCramerRaoBound (canonicalGradient 𝒫₀ τ P₀) hS
/-- **Attainment of the semiparametric efficiency bound on a full-tangent parametric model
(`EFusion.tex:252–255`)**: when `semiparametricTangentSpace 𝒫₀ P₀` is contained in
`Submodule.span ℝ (Set.range S_θ)`, `efficiencyCovariance 𝒫₀ τ P₀` equals the parametric
Cramér–Rao bound. -/
theorem efficiencyCovariance_eq_parametricCramerRaoBound_of_le_span
    [Fintype I] [Fintype K] [DecidableEq K] {𝒫₀ : Set (Measure 𝒵)}
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {S_θ : K → Lp ℝ 2 P₀} (hS : (l2CovMatrix P₀ S_θ).PosDef)
    (hspan : semiparametricTangentSpace 𝒫₀ P₀ ≤ Submodule.span ℝ (Set.range S_θ)) :
    efficiencyCovariance 𝒫₀ τ P₀ = parametricCramerRaoBound
      (l2InnerMatrix P₀ (canonicalGradient 𝒫₀ τ P₀) S_θ) (l2CovMatrix P₀ S_θ) := by
  let φ_eff := canonicalGradient 𝒫₀ τ P₀
  have hφ_mem : ∀ i, φ_eff i ∈ semiparametricTangentSpace 𝒫₀ P₀ := fun i ↦ by classical
    by_cases hdiff : IsPathwiseDifferentiableAt 𝒫₀ τ P₀
    · exact hdiff.isCanonicalGradientAt_canonicalGradient.1 i
    · dsimp only [φ_eff]; rw [canonicalGradient_def, dite_eq_right hdiff, Pi.zero_apply]
      exact Submodule.zero_mem _
  have hres_zero : knownBetaInfluence P₀ φ_eff S_θ = 0 := funext fun i ↦ by
    have hmem_span : knownBetaInfluence P₀ φ_eff S_θ i ∈ Submodule.span ℝ (Set.range S_θ) := by
      rw [knownBetaInfluence_apply]
      exact Submodule.sub_mem _ (hspan (hφ_mem i))
        (Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
    have hinner_zero : ∀ y ∈ Submodule.span ℝ (Set.range S_θ),
        ⟪knownBetaInfluence P₀ φ_eff S_θ i, y⟫_ℝ = 0 := fun y hy ↦ Submodule.span_induction
        (by rintro _ ⟨k, rfl⟩; exact inner_knownBetaInfluence_eq_zero _ hS i k)
        (inner_zero_right _) (fun u v _ _ hu hv ↦ by rw [inner_add_right, hu, hv, add_zero])
        (fun c u _ hu ↦ by rw [inner_smul_right, hu, mul_zero]) hy
    exact inner_self_eq_zero.mp (hinner_zero _ hmem_span)
  rw [← sub_eq_zero, efficiencyCovariance_def,
    ← knownBetaEfficiencyBound_eq_sub_parametricCramerRaoBound,
    ← l2CovMatrix_knownBetaInfluence φ_eff hS, hres_zero, (l2CovMatrix_eq_zero_iff P₀ 0).mpr rfl]
end CramerRaoAndKnownBeta


end Papers.arxiv_2210_00200
