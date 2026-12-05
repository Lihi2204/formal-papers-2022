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

public import PaperLib.Statistics.Semiparametric.CanonicalGradient.EfficientScore
public import Papers.arxiv_2210_00200.ClassicSemiparametric
public import Papers.arxiv_2210_00200.DataFusedRAL
public import Papers.arxiv_2210_00200.EfficiencyBound
public import Papers.arxiv_2210_00200.EfficientEstimator
public import Papers.arxiv_2210_00200.FusedCharacterization
public import Papers.arxiv_2210_00200.GaussianFusionCLT

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Section 3.2: Multi-Source External Summary Fusion (Theorem 4)

Formalization of Section 3.2 (`EFusion.tex` lines 510–519, Theorem 4 `\label{multi-source}`) for
Wenjie Hu, Ruoyu Wang, Wei Li, and Wang Miao, *"Semiparametric Efficient Fusion of Individual Data
and Summary Statistics"* (`arXiv:2210.00200v7`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Multi-source stacked summary vectors (`multiSourceVecStack`, `multiSourceBetaStack`),
   block-diagonal external covariance (`multiSourceExternalCov`), efficiency bound
   (`multiSourceEfficiencyBound`), efficient estimator (`multiSourceEfficientEstimator`),
   and product-study model (`multiSourceProductModel`, `multiSourceProductFunctional`).
2. End-to-end **Theorem 4** (`tendstoInDistribution_multiSource_sqrt_n`,
   `externalSummaryAssumption_multiSource`, `tendstoInDistribution_multiSource_convolution`,
   `tendstoInDistribution_multiSourceEfficientEstimator`,
   `multiSourceEfficientEstimator_attains_efficiencyBound`, and
   `posSemidef_dataFusedRALCov_sub_multiSourceEfficiencyBound`).
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 1. Multi-Source Stacking, Covariance, Estimator, and Efficiency Bound Definitions -/

section MultiSourceDefs

variable {𝒮 : Type*} {J : 𝒮 → Type*}

/-- Stacked Euclidean vector combining per-study summary vectors `(β s)_{s ∈ 𝒮}` into
`EuclideanSpace ℝ (Σ s : 𝒮, J s)`. -/
noncomputable def multiSourceVecStack (β : (s : 𝒮) → EuclideanSpace ℝ (J s)) :
    EuclideanSpace ℝ (Σ s : 𝒮, J s) :=
  toLp 2 fun p : Σ s : 𝒮, J s ↦ (β p.1).ofLp p.2

/-- Definitional unfolding of `multiSourceVecStack`. -/
theorem multiSourceVecStack_def (β : (s : 𝒮) → EuclideanSpace ℝ (J s)) :
    multiSourceVecStack β = toLp 2 fun p : Σ s : 𝒮, J s ↦ (β p.1).ofLp p.2 := by rfl

/-- Coordinate evaluation of `multiSourceVecStack`. -/
@[simp, grind =]
theorem multiSourceVecStack_apply (β : (s : 𝒮) → EuclideanSpace ℝ (J s)) (p : Σ s : 𝒮, J s) :
    (multiSourceVecStack β).ofLp p = (β p.1).ofLp p.2 := by rfl

/-- Stacked external summary estimator sequence `(β_tilde n s ω)_{s ∈ 𝒮}` in
`EuclideanSpace ℝ (Σ s : 𝒮, J s)`. -/
noncomputable def multiSourceBetaStack {Ω : ℕ → Type*}
    (β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s))
    (n : ℕ) (ω : Ω n) : EuclideanSpace ℝ (Σ s : 𝒮, J s) :=
  toLp 2 fun p : Σ s : 𝒮, J s ↦ (β_tilde n p.1 ω).ofLp p.2

/-- Definitional unfolding of `multiSourceBetaStack`. -/
theorem multiSourceBetaStack_def {Ω : ℕ → Type*}
    (β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)) (n : ℕ) (ω : Ω n) :
    multiSourceBetaStack β_tilde n ω =
      toLp 2 fun p : Σ s : 𝒮, J s ↦ (β_tilde n p.1 ω).ofLp p.2 := by rfl

/-- Coordinate evaluation of `multiSourceBetaStack`. -/
@[simp, grind =]
theorem multiSourceBetaStack_apply {Ω : ℕ → Type*}
    (β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s))
    (n : ℕ) (ω : Ω n) (p : Σ s : 𝒮, J s) :
    (multiSourceBetaStack β_tilde n ω).ofLp p = (β_tilde n p.1 ω).ofLp p.2 := by rfl

/-- **Block-diagonal external summary covariance matrix $\Sigma_{\mathrm{ext}}$ in Theorem 4
(`\label{multi-source}`, `EFusion.tex:510–519`)**:
$\mathrm{diag}(\Sigma_1/\rho_1, \dots, \Sigma_S/\rho_S)$. -/
noncomputable def multiSourceExternalCov [DecidableEq 𝒮]
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) :
    Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ :=
  Matrix.blockDiagonal' (fun s ↦ (ρ s)⁻¹ • S_ext s)

/-- Definitional unfolding of `multiSourceExternalCov`. -/
theorem multiSourceExternalCov_def [DecidableEq 𝒮]
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) :
    multiSourceExternalCov S_ext ρ = Matrix.blockDiagonal' (fun s ↦ (ρ s)⁻¹ • S_ext s) := by rfl

/-- Same-study block entry of `multiSourceExternalCov`. -/
@[simp, grind =]
theorem multiSourceExternalCov_apply_same [DecidableEq 𝒮]
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) (s : 𝒮) (j₁ j₂ : J s) :
    multiSourceExternalCov S_ext ρ ⟨s, j₁⟩ ⟨s, j₂⟩ = (ρ s)⁻¹ * S_ext s j₁ j₂ := by
  simp [multiSourceExternalCov_def, Matrix.blockDiagonal'_apply]

/-- Cross-study block entry of `multiSourceExternalCov` vanishes for $s_1 \ne s_2$. -/
theorem multiSourceExternalCov_apply_of_ne [DecidableEq 𝒮]
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) {s₁ s₂ : 𝒮} (hne : s₁ ≠ s₂)
    (j₁ : J s₁) (j₂ : J s₂) :
    multiSourceExternalCov S_ext ρ ⟨s₁, j₁⟩ ⟨s₂, j₂⟩ = 0 := by
  rw [multiSourceExternalCov_def]; exact Matrix.blockDiagonal'_apply_ne _ j₁ j₂ hne

/-- Positive semidefiniteness of `multiSourceExternalCov` when each $\Sigma_s \succeq 0$ and
$\rho_s > 0$. -/
theorem posSemidef_multiSourceExternalCov [DecidableEq 𝒮] [Finite 𝒮] [∀ s, Finite (J s)]
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ}
    (hS : ∀ s, (S_ext s).PosSemidef) (hρ : ∀ s, 0 < ρ s) :
    (multiSourceExternalCov S_ext ρ).PosSemidef := by
  cases nonempty_fintype 𝒮; have := fun s ↦ Fintype.ofFinite (J s)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext ⟨s₁, j₁⟩ ⟨s₂, j₂⟩; by_cases hs : s₁ = s₂
    · subst hs; have h_herm : S_ext s₁ j₂ j₁ = S_ext s₁ j₁ j₂ := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hS s₁).isHermitian j₁) j₂
      simp [Matrix.conjTranspose_apply, multiSourceExternalCov_apply_same, h_herm]
    · simp [multiSourceExternalCov_apply_of_ne S_ext ρ hs,
        multiSourceExternalCov_apply_of_ne S_ext ρ (Ne.symm hs)]
  · have h_sum : star x ⬝ᵥ (multiSourceExternalCov S_ext ρ).mulVec x = ∑ s : 𝒮, (ρ s)⁻¹ *
        (star (fun j : J s ↦ x ⟨s, j⟩) ⬝ᵥ (S_ext s).mulVec (fun j : J s ↦ x ⟨s, j⟩)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_sigma, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₁ _ ↦ ?_; rw [Finset.sum_comm, Finset.sum_eq_single s₁]
      · exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by
          rw [multiSourceExternalCov_apply_same]; ring
      · exact fun s₂ _ hs₂ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [multiSourceExternalCov_apply_of_ne S_ext ρ (Ne.symm hs₂), zero_mul, mul_zero]
      · exact fun hs₁ ↦ False.elim (hs₁ (Finset.mem_univ s₁))
    exact h_sum ▸ Finset.sum_nonneg fun s _ ↦
      mul_nonneg (inv_nonneg.mpr (hρ s).le) ((hS s).dotProduct_mulVec_nonneg fun j ↦ x ⟨s, j⟩)

/-- Product statistical model on `(s : 𝒮) → 𝒲 s` whose $s$-th marginal lies in `𝒫_ext s`. -/
def multiSourceProductModel {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    (𝒫_ext : (s : 𝒮) → Set (Measure (𝒲 s))) : Set (Measure ((s : 𝒮) → 𝒲 s)) :=
  {Q | ∀ s, Q.map (Function.eval s) ∈ 𝒫_ext s}

/-- Definitional unfolding of `multiSourceProductModel`. -/
theorem multiSourceProductModel_def {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    (𝒫_ext : (s : 𝒮) → Set (Measure (𝒲 s))) :
    multiSourceProductModel 𝒫_ext = {Q | ∀ s, Q.map (Function.eval s) ∈ 𝒫_ext s} := by rfl

/-- Membership characterization for `multiSourceProductModel`. -/
theorem mem_multiSourceProductModel_iff {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    {𝒫_ext : (s : 𝒮) → Set (Measure (𝒲 s))} {Q : Measure ((s : 𝒮) → 𝒲 s)} :
    Q ∈ multiSourceProductModel 𝒫_ext ↔ ∀ s, Q.map (Function.eval s) ∈ 𝒫_ext s := by rfl

/-- Stacked summary functional across the marginal laws of a multi-source product measure. -/
noncomputable def multiSourceProductFunctional {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    (β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s))
    (Q : Measure ((s : 𝒮) → 𝒲 s)) : EuclideanSpace ℝ (Σ s : 𝒮, J s) :=
  multiSourceVecStack fun s ↦ β_ext s (Q.map (Function.eval s))

/-- Definitional unfolding of `multiSourceProductFunctional`. -/
theorem multiSourceProductFunctional_def {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    (β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s))
    (Q : Measure ((s : 𝒮) → 𝒲 s)) :
    multiSourceProductFunctional β_ext Q =
      multiSourceVecStack fun s ↦ β_ext s (Q.map (Function.eval s)) := by rfl

/-- Coordinate evaluation of `multiSourceProductFunctional`. -/
@[simp, grind =]
theorem multiSourceProductFunctional_apply {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    (β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s))
    (Q : Measure ((s : 𝒮) → 𝒲 s)) (p : Σ s : 𝒮, J s) :
    (multiSourceProductFunctional β_ext Q).ofLp p =
      (β_ext p.1 (Q.map (Function.eval p.1))).ofLp p.2 := by
  rw [multiSourceProductFunctional_def, multiSourceVecStack_apply]

/-- Evaluation of `multiSourceProductFunctional` on a product probability measure `Measure.pi`. -/
theorem multiSourceProductFunctional_pi [Fintype 𝒮] {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    (β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s))
    (P_ext : (s : 𝒮) → Measure (𝒲 s)) [∀ s, IsProbabilityMeasure (P_ext s)] :
    multiSourceProductFunctional β_ext (Measure.pi P_ext) =
      multiSourceVecStack fun s ↦ β_ext s (P_ext s) := by
  ext p; simp only [multiSourceProductFunctional_apply, multiSourceVecStack_apply]
  rw [(measurePreserving_eval P_ext p.1).map_eq]

variable {I : Type*} [DecidableEq 𝒮] [Fintype 𝒮] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]

/-- **Theorem 4 (`\label{multi-source}`, `EFusion.tex:510–519`)**: multi-source semiparametric
data-fused efficiency bound $E(\phi_{\mathrm{eff}}\phi_{\mathrm{eff}}^\T) -
E(\phi_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)\{\Sigma_{\mathrm{ext}} +
E(\eta_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)\}^{-1}
E(\phi_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)^\T$. -/
noncomputable def multiSourceEfficiencyBound (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ)
    (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I (Σ s : 𝒮, J s) ℝ)
    (S_ββ : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ) : Matrix I I ℝ :=
  S_ττ - S_τβ * (multiSourceExternalCov S_ext ρ + S_ββ)⁻¹ * S_τβᵀ

/-- Definitional unfolding of `multiSourceEfficiencyBound`. -/
theorem multiSourceEfficiencyBound_def (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ)
    (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I (Σ s : 𝒮, J s) ℝ)
    (S_ββ : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ) :
    multiSourceEfficiencyBound S_ext ρ S_ττ S_τβ S_ββ =
      S_ττ - S_τβ * (multiSourceExternalCov S_ext ρ + S_ββ)⁻¹ * S_τβᵀ := by rfl

/-- Entrywise evaluation of `multiSourceEfficiencyBound`. -/
theorem multiSourceEfficiencyBound_apply (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ)
    (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I (Σ s : 𝒮, J s) ℝ)
    (S_ββ : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ) (i₁ i₂ : I) :
    multiSourceEfficiencyBound S_ext ρ S_ττ S_τβ S_ββ i₁ i₂ =
      S_ττ i₁ i₂ - (S_τβ * (multiSourceExternalCov S_ext ρ + S_ββ)⁻¹ * S_τβᵀ) i₁ i₂ := by rfl

/-- Reduction of `multiSourceEfficiencyBound` to `dataFusedEfficiencyBound` with $\rho = 1$. -/
theorem multiSourceEfficiencyBound_eq_dataFusedEfficiencyBound
    (S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) (S_ττ : Matrix I I ℝ)
    (S_τβ : Matrix I (Σ s : 𝒮, J s) ℝ) (S_ββ : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ) :
    multiSourceEfficiencyBound S_ext ρ S_ττ S_τβ S_ββ =
      dataFusedEfficiencyBound S_ττ S_τβ S_ββ (multiSourceExternalCov S_ext ρ) 1 := by
  simp [multiSourceEfficiencyBound_def, dataFusedEfficiencyBound_def]

/-- **Multi-source data-fused efficient estimator $\hat{\tau}_{\mathrm{eff}}$ in Theorem 4
(`\label{multi-source}`, `EFusion.tex:510–519`)**. -/
noncomputable def multiSourceEfficientEstimator (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ (Σ s : 𝒮, J s)) (S_τβ_hat : Matrix I (Σ s : 𝒮, J s) ℝ)
    (S_ββ_hat : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ)
    (S_ext_hat : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) : EuclideanSpace ℝ I :=
  dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat
    (multiSourceExternalCov S_ext_hat ρ) 1

/-- Definitional unfolding of `multiSourceEfficientEstimator`. -/
theorem multiSourceEfficientEstimator_def (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ (Σ s : 𝒮, J s)) (S_τβ_hat : Matrix I (Σ s : 𝒮, J s) ℝ)
    (S_ββ_hat : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ)
    (S_ext_hat : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) :
    multiSourceEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S_ext_hat ρ =
      dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat
        (multiSourceExternalCov S_ext_hat ρ) 1 := by rfl

/-- Coordinate evaluation of `multiSourceEfficientEstimator`. -/
theorem multiSourceEfficientEstimator_apply (τ_int : EuclideanSpace ℝ I)
    (β_int β_tilde : EuclideanSpace ℝ (Σ s : 𝒮, J s)) (S_τβ_hat : Matrix I (Σ s : 𝒮, J s) ℝ)
    (S_ββ_hat : Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ)
    (S_ext_hat : (s : 𝒮) → Matrix (J s) (J s) ℝ) (ρ : 𝒮 → ℝ) (i : I) :
    (multiSourceEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S_ext_hat ρ).ofLp i =
      τ_int.ofLp i - ∑ j : Σ s : 𝒮, J s,
        fusionGainMatrix S_τβ_hat S_ββ_hat (multiSourceExternalCov S_ext_hat ρ) 1 i j *
          (β_int.ofLp j - β_tilde.ofLp j) := by
  simp [multiSourceEfficientEstimator_def, dataFusedEfficientEstimator_apply]

end MultiSourceDefs

/-! ### 2. End-to-End Theorem 4: Multi-Source External Summary Fusion -/

section Theorem4MultiSource

variable {𝒵 I 𝒮 : Type*} [MeasurableSpace 𝒵] [Fintype 𝒮] [DecidableEq 𝒮]
  {J : 𝒮 → Type*} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]

omit [DecidableEq 𝒮] [Fintype 𝒮] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)] in
private lemma continuous_multiSourceVecStack :
    Continuous (multiSourceVecStack :
      ((s : 𝒮) → EuclideanSpace ℝ (J s)) → EuclideanSpace ℝ (Σ s : 𝒮, J s)) := by
  rw [show (multiSourceVecStack :
      ((s : 𝒮) → EuclideanSpace ℝ (J s)) → EuclideanSpace ℝ (Σ s : 𝒮, J s)) =
      fun β ↦ toLp 2 fun p : Σ s : 𝒮, J s ↦ (β p.1).ofLp p.2 by
    ext β p; exact multiSourceVecStack_apply β p]
  exact (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun p ↦
    ((continuous_apply p.2).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_apply p.1)

/-- **Theorem 4 Loewner optimality (`\label{multi-source}`, `EFusion.tex:510–519`)**: every
data-fused RAL covariance dominates `multiSourceEfficiencyBound`. -/
theorem posSemidef_dataFusedRALCov_sub_multiSourceEfficiencyBound [Fintype I]
    {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {φ φ_eff : I → Lp ℝ 2 P₀} {η_eff : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀}
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ρ : 𝒮 → ℝ} (hφ : IsGradientAt 𝒫₀ τ P₀ φ)
    (hφ_eff : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff)
    (hη_mem : ∀ k, η_eff k ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hV : (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_eff).PosDef)
    (ξ : Matrix I (Σ s : 𝒮, J s) ℝ) :
    (dataFusedRALCov P₀ φ η_eff (multiSourceExternalCov S_ext ρ) 1 ξ -
      multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff)).PosSemidef := by
  set V := multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_eff
  set S_τβ := l2InnerMatrix P₀ φ_eff η_eff; set M := S_τβ * V⁻¹
  have hcr : l2InnerMatrix P₀ φ η_eff = S_τβ := by
    rw [IsGradientAt.l2InnerMatrix_eq_canonicalGradient hφ hη_mem, ← hφ_eff.eq_canonicalGradient]
  have hct : l2InnerMatrix P₀ η_eff φ = S_τβᵀ := by rw [← l2InnerMatrix_transpose, hcr]
  have hVu : IsUnit V.det := isUnit_iff_ne_zero.mpr hV.det_pos.ne'
  have hVs : (V⁻¹)ᵀ = V⁻¹ := Matrix.isHermitian_iff_isSymm.mp hV.posSemidef.inv.isHermitian
  have hMV : M * V = S_τβ := by
    dsimp [M]; rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hVu, Matrix.mul_one]
  have hVMt : V * Mᵀ = S_τβᵀ := by
    dsimp [M]; rw [Matrix.transpose_mul, hVs, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hVu, Matrix.one_mul]
  have hd : dataFusedRALCov P₀ φ η_eff (multiSourceExternalCov S_ext ρ) 1 ξ -
      multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff) S_τβ (l2CovMatrix P₀ η_eff) =
      (l2CovMatrix P₀ φ - l2CovMatrix P₀ φ_eff) + (ξ - M) * V * (ξ - M)ᵀ := by
    rw [dataFusedRALCov_def, multiSourceEfficiencyBound_def, hcr, hct, Matrix.sub_mul,
      Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc ξ V Mᵀ, hMV, hVMt,
      show S_τβ * Mᵀ = S_τβ * V⁻¹ * S_τβᵀ by
        dsimp [M]; rw [Matrix.transpose_mul, hVs, Matrix.mul_assoc]]
    dsimp [V]; rw [Matrix.mul_add, Matrix.add_mul, inv_one, one_smul]; abel
  rw [hd]
  exact (hφ.posSemidef_l2CovMatrix_sub_of_isCanonicalGradientAt hφ_eff).add
    (posSemidef_mul_mul_transpose hV.posSemidef (ξ - M))

/-- **Theorem 4, Multi-Source Joint External CLT (`\label{multi-source}`,
`EFusion.tex:510–519`)**: independent per-study external summary statistics satisfying
`ExternalSummaryAssumption` converge jointly at rate $\sqrt{n}$ to
$N(0, \Sigma_{\mathrm{ext}})$. -/
theorem tendstoInDistribution_multiSource_sqrt_n {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)] {m : 𝒮 → ℕ → ℕ} {ρ : 𝒮 → ℝ}
    {β_ext : (s : 𝒮) → EuclideanSpace ℝ (J s)} {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ}
    {β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S_ext_hat : (n : ℕ) → Ω n → (s : 𝒮) → Matrix (J s) (J s) ℝ}
    (hExt : ∀ s, ExternalSummaryAssumption (m s) (ρ s) (β_ext s) (S_ext s) ℙn
      (fun n ω ↦ β_tilde n s ω) (fun n ω ↦ S_ext_hat n ω s))
    (h_indep : ∀ n, iIndepFun (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n s, AEMeasurable (β_tilde n s) (ℙn n)) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ √(n : ℝ) • (multiSourceBetaStack β_tilde n ω - multiSourceVecStack β_ext))
      atTop (id : EuclideanSpace ℝ (Σ s : 𝒮, J s) → EuclideanSpace ℝ (Σ s : 𝒮, J s)) ℙn
      (multivariateGaussian 0 (multiSourceExternalCov S_ext ρ)) := by
  let X : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s) :=
    fun n s ω ↦ √(n : ℝ) • (β_tilde n s ω - β_ext s)
  have hS : ∀ s, ((ρ s)⁻¹ • S_ext s).PosSemidef := fun s ↦
    (hExt s).posSemidef.smul (inv_nonneg.mpr (hExt s).rho_pos.le)
  have hX_indep : ∀ n, iIndepFun (X n) (ℙn n) := fun n ↦
    (h_indep n).comp (fun s y ↦ √(n : ℝ) • (y - β_ext s)) fun s ↦
      (continuous_const_smul √(n : ℝ)).measurable.comp
        (continuous_id.sub (continuous_const (y := β_ext s))).measurable
  have hX_dist : ∀ s, TendstoInDistribution (fun n ω ↦ X n s ω) atTop
      (id : EuclideanSpace ℝ (J s) → EuclideanSpace ℝ (J s)) ℙn
      (multivariateGaussian 0 ((ρ s)⁻¹ • S_ext s)) := fun s ↦
    tendstoInDistribution_sqrt_n_externalSummary (hExt s) (fun n ↦ hβ_meas n s)
  have h_stack := tendstoInDistribution_sigma_multivariateGaussian_of_iIndepFun hS hX_indep hX_dist
  have h_eq : (fun (n : ℕ) ω ↦ toLp 2 fun p : Σ s : 𝒮, J s ↦ (X n p.1 ω).ofLp p.2) =
      fun (n : ℕ) ω ↦
        √(n : ℝ) • (multiSourceBetaStack β_tilde n ω - multiSourceVecStack β_ext) :=
    funext₂ fun n ω ↦ by
      ext p; simp only [X, PiLp.smul_apply, PiLp.sub_apply, multiSourceBetaStack_apply,
        multiSourceVecStack_apply, smul_eq_mul]
  rwa [h_eq, ← multiSourceExternalCov_def S_ext ρ] at h_stack

/-- **Theorem 4 Lifting Lemma (`\label{multi-source}`, `EFusion.tex:510–519`)**: independent
per-study `ExternalSummaryAssumption` conditions combine into a single `ExternalSummaryAssumption`
with sample size $n$, ratio $\rho = 1$, stacked target, and block-diagonal covariance
`multiSourceExternalCov S_ext ρ`. -/
theorem externalSummaryAssumption_multiSource {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)] {m : 𝒮 → ℕ → ℕ} {ρ : 𝒮 → ℝ}
    {β_ext : (s : 𝒮) → EuclideanSpace ℝ (J s)} {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ}
    {β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S_ext_hat : (n : ℕ) → Ω n → (s : 𝒮) → Matrix (J s) (J s) ℝ}
    (hExt : ∀ s, ExternalSummaryAssumption (m s) (ρ s) (β_ext s) (S_ext s) ℙn
      (fun n ω ↦ β_tilde n s ω) (fun n ω ↦ S_ext_hat n ω s))
    (h_indep : ∀ n, iIndepFun (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n s, AEMeasurable (β_tilde n s) (ℙn n)) :
    ExternalSummaryAssumption (fun n ↦ n) 1 (multiSourceVecStack β_ext)
      (multiSourceExternalCov S_ext ρ) ℙn (multiSourceBetaStack β_tilde)
      (fun n ω ↦ multiSourceExternalCov (S_ext_hat n ω) ρ) := by
  refine externalSummaryAssumption_iff.mpr ⟨zero_lt_one,
    posSemidef_multiSourceExternalCov (fun s ↦ (hExt s).posSemidef) (fun s ↦ (hExt s).rho_pos),
    ?_, tendstoInDistribution_multiSource_sqrt_n hExt h_indep hβ_meas, ?_⟩
  · refine tendsto_const_nhds.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    dsimp only; exact (div_self (Nat.cast_pos.mpr hn).ne').symm
  · rintro ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ ε hε
    by_cases hs : s₁ = s₂
    · subst hs; have hρ_pos : 0 < ρ s₁ := (hExt s₁).rho_pos
      refine ((hExt s₁).tendsto_cov_est k₁ k₂ (mul_pos hρ_pos hε)).congr fun n ↦ ?_
      congr 1; ext ω; simp only [mem_ofPred_eq, multiSourceExternalCov_apply_same]
      rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hρ_pos), inv_mul_eq_div,
        le_div_iff₀' hρ_pos]
    · refine tendsto_const_nhds.congr fun n ↦ ?_
      rw [show {ω : Ω n | ε ≤ |multiSourceExternalCov (S_ext_hat n ω) ρ ⟨s₁, k₁⟩ ⟨s₂, k₂⟩ -
          multiSourceExternalCov S_ext ρ ⟨s₁, k₁⟩ ⟨s₂, k₂⟩|} = ∅ from Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq, multiSourceExternalCov_apply_of_ne _ _ hs, sub_self, abs_zero,
          mem_empty_iff_false, iff_false, not_le]; exact hε, measureReal_empty]

private lemma multiSource_lifting_prep {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {ℙn : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (ℙn n)] {𝒲 : 𝒮 → Type*}
    [∀ s, MeasurableSpace (𝒲 s)] {P_ext : (s : 𝒮) → Measure (𝒲 s)}
    [∀ s, IsProbabilityMeasure (P_ext s)] {β₀ : Measure 𝒵 → EuclideanSpace ℝ (Σ s : 𝒮, J s)}
    {β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s)} {P₀ : Measure 𝒵}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : 𝒮 → ℕ → ℕ} {ρ : 𝒮 → ℝ}
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ}
    {β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S_ext_hat : (n : ℕ) → Ω n → (s : 𝒮) → Matrix (J s) (J s) ℝ}
    (hExt : ∀ s, ExternalSummaryAssumption (m s) (ρ s) (β_ext s (P_ext s)) (S_ext s) ℙn
      (fun n ω ↦ β_tilde n s ω) (fun n ω ↦ S_ext_hat n ω s))
    (h_indep : ∀ n, iIndepFun (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n s, AEMeasurable (β_tilde n s) (ℙn n))
    (hUnb₀ : β₀ P₀ = multiSourceVecStack fun s ↦ β_ext s (P_ext s))
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (fun ω s ↦ β_tilde n s ω) (ℙn n)) :
    ExternalSummaryAssumption (fun n ↦ n) 1 (multiSourceProductFunctional β_ext (Measure.pi P_ext))
        (multiSourceExternalCov S_ext ρ) ℙn (multiSourceBetaStack β_tilde)
        (fun n ω ↦ multiSourceExternalCov (S_ext_hat n ω) ρ) ∧
      IsUnbiasedSummary β₀ (multiSourceProductFunctional β_ext) P₀ (Measure.pi P_ext) ∧
      (∀ n, IndepFun (Z n) (multiSourceBetaStack β_tilde n) (ℙn n)) ∧
      ∀ n, AEMeasurable (multiSourceBetaStack β_tilde n) (ℙn n) :=
  ⟨by rw [multiSourceProductFunctional_pi]
      exact externalSummaryAssumption_multiSource hExt h_indep hβ_meas,
   hUnb₀.trans (multiSourceProductFunctional_pi β_ext P_ext).symm,
   fun n ↦ (hZ_indep_ext n).comp measurable_id continuous_multiSourceVecStack.measurable,
   fun n ↦ continuous_multiSourceVecStack.measurable.comp_aemeasurable
     (aemeasurable_pi_iff.mpr fun s ↦ hβ_meas n s)⟩

/-- **Theorem 4 (`\label{multi-source}`, `EFusion.tex:510–519`)**: convolution theorem for
multi-source external summary fusion, establishing the joint convolution decomposition, asymptotic
distribution, and Loewner efficiency bound `multiSourceEfficiencyBound`. -/
theorem tendstoInDistribution_multiSource_convolution [Fintype I] [DecidableEq I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    {𝒫₀ : Set (Measure 𝒵)} {𝒫_ext : (s : 𝒮) → Set (Measure (𝒲 s))} {P₀ : Measure 𝒵}
    [IsProbabilityMeasure P₀] {P_ext : (s : 𝒮) → Measure (𝒲 s)}
    [∀ s, IsProbabilityMeasure (P_ext s)] {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ (Σ s : 𝒮, J s)}
    {β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s)}
    {η_eff : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀} {m : 𝒮 → ℕ → ℕ} {ρ : 𝒮 → ℝ}
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {Z : (n : ℕ) → Ω n → Fin n → 𝒵}
    {β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S_ext_hat : (n : ℕ) → Ω n → (s : 𝒮) → Matrix (J s) (J s) ℝ}
    {T : (n : ℕ) → Ω n → EuclideanSpace ℝ I} {M_law : Measure (EuclideanSpace ℝ I)}
    [IsProbabilityMeasure M_law] {ψ : I → Lp ℝ 2 P₀}
    {γ : EuclideanSpace ℝ (Σ s : 𝒮, J s) → EuclideanSpace ℝ I} {ξ : Matrix I (Σ s : 𝒮, J s) ℝ}
    (hτ : IsPathwiseDifferentiableAt 𝒫₀ τ P₀) (hη : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ∀ s, ExternalSummaryAssumption (m s) (ρ s) (β_ext s (P_ext s)) (S_ext s) ℙn
      (fun n ω ↦ β_tilde n s ω) (fun n ω ↦ S_ext_hat n ω s))
    (h_indep : ∀ n, iIndepFun (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n s, AEMeasurable (β_tilde n s) (ℙn n))
    (hUnb₀ : β₀ P₀ = multiSourceVecStack fun s ↦ β_ext s (P_ext s))
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (fun ω s ↦ β_tilde n s ω) (ℙn n))
    (hT : ∀ n, AEMeasurable (T n) (ℙn n))
    (hDense : HasDenseCoupledLANSubmodels 𝒫₀ (multiSourceProductModel 𝒫_ext) β₀
      (multiSourceProductFunctional β_ext) P₀ (Measure.pi P_ext) (fun n ↦ n)
      (multiSourceExternalCov S_ext ρ) ℙn Z (multiSourceBetaStack β_tilde))
    (hRAL : IsDataFusedRAL 𝒫₀ (multiSourceProductModel 𝒫_ext) P₀ (Measure.pi P_ext) τ β₀
      (multiSourceProductFunctional β_ext) (fun n ↦ n) (multiSourceExternalCov S_ext ρ)
      ℙn Z (multiSourceBetaStack β_tilde) T M_law ψ γ ξ)
    (hD : (multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_eff).PosDef) :
    let φ_eff := canonicalGradient 𝒫₀ τ P₀
    let B := multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
      (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff)
    ∃ (ν_Δ : Measure (EuclideanSpace ℝ I)) (_ : IsProbabilityMeasure ν_Δ),
      TendstoInDistribution (fun n ω ↦
        (convolutionResidualSeq P₀ τ (β₀ P₀) φ_eff η_eff (multiSourceExternalCov S_ext ρ) 1 Z
          (multiSourceBetaStack β_tilde) T n ω,
          convolutionSignalSeq P₀ (β₀ P₀) φ_eff η_eff (multiSourceExternalCov S_ext ρ) 1 Z
            (multiSourceBetaStack β_tilde) n ω))
        atTop (id : EuclideanSpace ℝ I × EuclideanSpace ℝ I →
          EuclideanSpace ℝ I × EuclideanSpace ℝ I) ℙn (ν_Δ.prod (multivariateGaussian 0 B)) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn ((multivariateGaussian 0 B).conv ν_Δ) ∧
      MemLp id 2 ((multivariateGaussian 0 B).conv ν_Δ) ∧ MemLp id 2 ν_Δ ∧
      TauCeti.covMatrix ((multivariateGaussian 0 B).conv ν_Δ) = B + TauCeti.covMatrix ν_Δ ∧
      (TauCeti.covMatrix ((multivariateGaussian 0 B).conv ν_Δ) - B).PosSemidef ∧
      (TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) • (T n ω - τ P₀)) atTop
        (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn M_law →
          M_law = (multivariateGaussian 0 B).conv ν_Δ) := by
  intro φ_eff B
  obtain ⟨hExt_m, hUnb_m, hZ_indep_m, hβ_m⟩ :=
    multiSource_lifting_prep hExt h_indep hβ_meas hUnb₀ hZ_indep_ext
  have hD' : ((1 : ℝ)⁻¹ • multiSourceExternalCov S_ext ρ + l2CovMatrix P₀ η_eff).PosDef := by
    simpa only [inv_one, one_smul] using hD
  simpa only [B, ← multiSourceEfficiencyBound_eq_dataFusedEfficiencyBound] using
    tendstoInDistribution_convolution_theorem hτ hη hExt_m hUnb_m hZ_indep hZ_meas hZ_ident
      hZ_indep_m hβ_m hT hDense hRAL hD'

/-- **Theorem 4 (`\label{multi-source}`, `EFusion.tex:510–519`)**: asymptotic normality of the
multi-source data-fused efficient estimator $\hat{\tau}_{\mathrm{eff}}$ with covariance
`multiSourceEfficiencyBound`. -/
theorem tendstoInDistribution_multiSourceEfficientEstimator [Fintype I] [DecidableEq I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {P_ext : (s : 𝒮) → Measure (𝒲 s)}
    [∀ s, IsProbabilityMeasure (P_ext s)] {τ : Measure 𝒵 → EuclideanSpace ℝ I}
    {β₀ : Measure 𝒵 → EuclideanSpace ℝ (Σ s : 𝒮, J s)}
    {β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s)}
    {φ_eff : I → Lp ℝ 2 P₀} {η_eff : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : 𝒮 → ℕ → ℕ} {ρ : 𝒮 → ℝ}
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int : (n : ℕ) → Ω n → EuclideanSpace ℝ (Σ s : 𝒮, J s)}
    {β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I (Σ s : 𝒮, J s) ℝ}
    {S_ββ_hat : (n : ℕ) → Ω n → Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ}
    {S_ext_hat : (n : ℕ) → Ω n → (s : 𝒮) → Matrix (J s) (J s) ℝ}
    (hExt : ∀ s, ExternalSummaryAssumption (m s) (ρ s) (β_ext s (P_ext s)) (S_ext s) ℙn
      (fun n ω ↦ β_tilde n s ω) (fun n ω ↦ S_ext_hat n ω s))
    (h_indep : ∀ n, iIndepFun (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n s, AEMeasurable (β_tilde n s) (ℙn n))
    (hUnb₀ : β₀ P₀ = multiSourceVecStack fun s ↦ β_ext s (P_ext s))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hφ_mem : ∀ i, φ_eff i ∈ zeroMeanL2 P₀) (hη_mem : ∀ j, η_eff j ∈ zeroMeanL2 P₀)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (fun ω s ↦ β_tilde n s ω) (ℙn n))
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
    (hM_meas : ∀ n, AEMeasurable (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω)
      (multiSourceExternalCov (S_ext_hat n ω) ρ) 1) (ℙn n))
    (h_eff_meas : ∀ n, AEMeasurable (fun ω ↦ multiSourceEfficientEstimator (τ_int n ω) (β_int n ω)
      (multiSourceBetaStack β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S_ext_hat n ω) ρ)
      (ℙn n)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
      (multiSourceEfficientEstimator (τ_int n ω) (β_int n ω) (multiSourceBetaStack β_tilde n ω)
        (S_τβ_hat n ω) (S_ββ_hat n ω) (S_ext_hat n ω) ρ - τ P₀))
      atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn
      (multivariateGaussian 0 (multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
        (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff))) := by
  obtain ⟨hExt_m, hUnb_m, hZ_indep_m, hβ_m⟩ :=
    multiSource_lifting_prep hExt h_indep hβ_meas hUnb₀ hZ_indep_ext
  simpa only [← multiSourceEfficientEstimator_def,
    ← multiSourceEfficiencyBound_eq_dataFusedEfficiencyBound] using
    tendstoInDistribution_dataFusedEfficientEstimator hExt_m hUnb_m hS_ββ_pos hφ_mem hη_mem hZ_indep
      hZ_meas hZ_ident hZ_indep_m hβ_m hβ_int_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob hM_meas
      h_eff_meas

/-- **Theorem 4 (`\label{multi-source}`, `EFusion.tex:510–519`) bound attainment**: when
$\phi_{\mathrm{eff}}$ and $\eta_{\mathrm{eff}}$ are canonical gradients,
`multiSourceEfficientEstimator` satisfies the tangent-gradient equation, is asymptotically linear
(when $\mathrm{Cov}(\psi) \succ 0$), and attains `multiSourceEfficiencyBound`. -/
theorem multiSourceEfficientEstimator_attains_efficiencyBound [Fintype I] [DecidableEq I]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {𝒲 : 𝒮 → Type*} [∀ s, MeasurableSpace (𝒲 s)]
    {𝒫₀ : Set (Measure 𝒵)} {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀]
    {P_ext : (s : 𝒮) → Measure (𝒲 s)} [∀ s, IsProbabilityMeasure (P_ext s)]
    {τ : Measure 𝒵 → EuclideanSpace ℝ I} {β₀ : Measure 𝒵 → EuclideanSpace ℝ (Σ s : 𝒮, J s)}
    {β_ext : (s : 𝒮) → Measure (𝒲 s) → EuclideanSpace ℝ (J s)}
    {φ_eff : I → Lp ℝ 2 P₀} {η_eff : (Σ s : 𝒮, J s) → Lp ℝ 2 P₀}
    {Z : (n : ℕ) → Ω n → Fin n → 𝒵} {m : 𝒮 → ℕ → ℕ} {ρ : 𝒮 → ℝ}
    {S_ext : (s : 𝒮) → Matrix (J s) (J s) ℝ} {ℙn : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (ℙn n)] {τ_int : (n : ℕ) → Ω n → EuclideanSpace ℝ I}
    {β_int : (n : ℕ) → Ω n → EuclideanSpace ℝ (Σ s : 𝒮, J s)}
    {β_tilde : (n : ℕ) → (s : 𝒮) → Ω n → EuclideanSpace ℝ (J s)}
    {S_τβ_hat : (n : ℕ) → Ω n → Matrix I (Σ s : 𝒮, J s) ℝ}
    {S_ββ_hat : (n : ℕ) → Ω n → Matrix (Σ s : 𝒮, J s) (Σ s : 𝒮, J s) ℝ}
    {S_ext_hat : (n : ℕ) → Ω n → (s : 𝒮) → Matrix (J s) (J s) ℝ}
    (hφ : IsCanonicalGradientAt 𝒫₀ τ P₀ φ_eff) (hη : IsCanonicalGradientAt 𝒫₀ β₀ P₀ η_eff)
    (hExt : ∀ s, ExternalSummaryAssumption (m s) (ρ s) (β_ext s (P_ext s)) (S_ext s) ℙn
      (fun n ω ↦ β_tilde n s ω) (fun n ω ↦ S_ext_hat n ω s))
    (h_indep : ∀ n, iIndepFun (β_tilde n) (ℙn n))
    (hβ_meas : ∀ n s, AEMeasurable (β_tilde n s) (ℙn n))
    (hUnb₀ : β₀ P₀ = multiSourceVecStack fun s ↦ β_ext s (P_ext s))
    (hS_ββ_pos : (l2CovMatrix P₀ η_eff).PosDef)
    (hZ_indep : ∀ n, iIndepFun (fun k : Fin n ↦ fun ω ↦ Z n ω k) (ℙn n))
    (hZ_meas : ∀ n (k : Fin n), AEMeasurable (fun ω ↦ Z n ω k) (ℙn n))
    (hZ_ident : ∀ n (k : Fin n), (ℙn n).map (fun ω ↦ Z n ω k) = P₀)
    (hZ_indep_ext : ∀ n, IndepFun (Z n) (fun ω s ↦ β_tilde n s ω) (ℙn n))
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
    (hM_meas : ∀ n, AEMeasurable (fun ω ↦ fusionGainMatrix (S_τβ_hat n ω) (S_ββ_hat n ω)
      (multiSourceExternalCov (S_ext_hat n ω) ρ) 1) (ℙn n))
    (h_eff_meas : ∀ n, AEMeasurable (fun ω ↦ multiSourceEfficientEstimator (τ_int n ω) (β_int n ω)
      (multiSourceBetaStack β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S_ext_hat n ω) ρ)
      (ℙn n)) :
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff)
      (multiSourceExternalCov S_ext ρ) 1
    let ψ := dataFusedLinearInfluence P₀ φ_eff M η_eff
    let B := multiSourceEfficiencyBound S_ext ρ (l2CovMatrix P₀ φ_eff)
      (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff)
    IsDataFusedTangentGradient 𝒫₀ τ P₀ η_eff ψ M ∧
      ((l2CovMatrix P₀ ψ).PosDef →
        IsDataFusedAsymptoticallyLinear P₀ τ (β₀ P₀) ℙn Z (multiSourceBetaStack β_tilde)
          (fun n ω ↦ multiSourceEfficientEstimator (τ_int n ω) (β_int n ω)
            (multiSourceBetaStack β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S_ext_hat n ω) ρ)
          ψ (fun b ↦ M.toEuclideanLin (b - β₀ P₀)) M) ∧
      dataFusedRALCov P₀ φ_eff η_eff (multiSourceExternalCov S_ext ρ) 1 M = B ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ √(n : ℝ) •
        (multiSourceEfficientEstimator (τ_int n ω) (β_int n ω)
          (multiSourceBetaStack β_tilde n ω) (S_τβ_hat n ω) (S_ββ_hat n ω) (S_ext_hat n ω) ρ -
          τ P₀))
        atTop (id : EuclideanSpace ℝ I → EuclideanSpace ℝ I) ℙn (multivariateGaussian 0 B) := by
  intro M ψ B
  obtain ⟨hExt_m, hUnb_m, hZ_indep_m, hβ_m⟩ :=
    multiSource_lifting_prep hExt h_indep hβ_meas hUnb₀ hZ_indep_ext
  simpa only [← multiSourceEfficientEstimator_def,
    ← multiSourceEfficiencyBound_eq_dataFusedEfficiencyBound] using
    dataFusedEfficientEstimator_attains_efficiencyBound hφ hη hExt_m hUnb_m hS_ββ_pos hZ_indep
      hZ_meas hZ_ident hZ_indep_m hβ_m hβ_int_meas h_τ_lin h_β_lin h_τβ_prob h_ββ_prob hM_meas
      h_eff_meas

end Theorem4MultiSource


end Papers.arxiv_2210_00200
