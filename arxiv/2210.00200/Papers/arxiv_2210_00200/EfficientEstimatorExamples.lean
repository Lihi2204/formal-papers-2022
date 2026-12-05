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

public import Papers.arxiv_2210_00200.CausalATEExample
public import Papers.arxiv_2210_00200.EfficientEstimator

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Section 3.3 Confidence Density, IVW, Example 2, and Example S3 (`arXiv:2210.00200v7`)

Formalizes the joint internal covariance block matrix $\Sigma$ and working matrix $\Omega$, the
scalar inverse-variance weighted (IVW) reduction when $\beta = \tau$, Proposition 3
(`\label{CD estimator}`, Equation (6), `EFusion.tex:615–634`) on
confidence-density optimization, Example 2 (`\label{causal2}`, `EFusion.tex:641–651`, including
the scalar-$V^\T V$ discrepancy counterexample), and Example S3 (`\label{mean}`,
`Supp-EFusion.tex:1176–1181`).
-/

public section
open Filter Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 2. Joint Internal Covariance Block Matrix $\Sigma$ and Working Covariance Matrix $\Omega$ -/
section JointBlockAndWorkingMatrix
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵] (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
  (S_ββ : Matrix J J ℝ) {S₁ Ω_work : Matrix J J ℝ} {ρ : ℝ}
/-- Joint internal asymptotic covariance block matrix $\Sigma$ (`EFusion.tex:580–586`). -/
def jointInternalCovBlock : Matrix (I ⊕ J) (I ⊕ J) ℝ := Matrix.fromBlocks S_ττ S_τβ S_τβᵀ S_ββ
/-- Definitional unfolding of `jointInternalCovBlock`. -/
lemma jointInternalCovBlock_def : jointInternalCovBlock S_ττ S_τβ S_ββ = Matrix.fromBlocks S_ττ
    S_τβ S_τβᵀ S_ββ := by rfl
/-- Top-left `(Sum.inl i₁, Sum.inl i₂)` block evaluation of `jointInternalCovBlock`. -/
@[simp, grind =] theorem jointInternalCovBlock_inl_inl (i₁ i₂ : I) : jointInternalCovBlock S_ττ
    S_τβ S_ββ (Sum.inl i₁) (Sum.inl i₂) = S_ττ i₁ i₂ := by rfl
/-- Top-right `(Sum.inl i, Sum.inr j)` block evaluation of `jointInternalCovBlock`. -/
@[simp, grind =] theorem jointInternalCovBlock_inl_inr (i : I) (j : J) : jointInternalCovBlock
    S_ττ S_τβ S_ββ (Sum.inl i) (Sum.inr j) = S_τβ i j := by rfl
/-- Bottom-left `(Sum.inr j, Sum.inl i)` block evaluation of `jointInternalCovBlock`. -/
@[simp, grind =] theorem jointInternalCovBlock_inr_inl (j : J) (i : I) : jointInternalCovBlock
    S_ττ S_τβ S_ββ (Sum.inr j) (Sum.inl i) = S_τβ i j := by rfl
/-- Bottom-right `(Sum.inr j₁, Sum.inr j₂)` block evaluation of `jointInternalCovBlock`. -/
@[simp, grind =] theorem jointInternalCovBlock_inr_inr (j₁ j₂ : J) : jointInternalCovBlock S_ττ
    S_τβ S_ββ (Sum.inr j₁) (Sum.inr j₂) = S_ββ j₁ j₂ := by rfl
/-- Positive semidefiniteness of the excess covariance of $\hat{\tau}_{\mathrm{eff}}(\Omega)$. -/
theorem posSemidef_dataFusedRALCov_workingMatrix_sub_efficiencyBound [Finite I] [Fintype J]
    [DecidableEq J] (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (Ω_work :
    Matrix J J ℝ) (hPD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) : (dataFusedRALCov P₀ φ_eff
    η_eff S₁ ρ (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) Ω_work ρ) -
    dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀
    η_eff) S₁ ρ).PosSemidef := by
  rw [dataFusedRALCov_sub_dataFusedEfficiencyBound_eq P₀ φ_eff η_eff _ hPD]
  exact posSemidef_mul_mul_transpose hPD.posSemidef _
private lemma fusionGainMatrix_mul_right [Fintype J] [DecidableEq J] (S_τβ : Matrix I J ℝ)
    (hPD : (ρ⁻¹ • Ω_work + S_ββ).PosDef) :
    fusionGainMatrix S_τβ S_ββ Ω_work ρ * (ρ⁻¹ • Ω_work + S_ββ) = S_τβ ∧
      (ρ⁻¹ • Ω_work + S_ββ) * (fusionGainMatrix S_τβ S_ββ Ω_work ρ)ᵀ = S_τβᵀ := by
  have hsymm := Matrix.isHermitian_iff_isSymm.mp hPD.posSemidef.inv.isHermitian
  have hdet := isUnit_iff_ne_zero.mpr hPD.det_pos.ne'
  refine ⟨by rw [fusionGainMatrix_def, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
    Matrix.mul_one], ?_⟩
  rw [fusionGainMatrix_def, Matrix.transpose_mul, hsymm, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
/-- Covariance difference between $\hat{\tau}_{\mathrm{eff}}(\Omega)$ and internal estimator. -/
theorem dataFusedRALCov_workingMatrix_sub_internal_eq [Fintype J] [DecidableEq J] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ) (hΩ_PD : (ρ⁻¹ • Ω_work +
    l2CovMatrix P₀ η_eff).PosDef) : dataFusedRALCov P₀ φ_eff η_eff S₁ ρ (fusionGainMatrix
    (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) Ω_work ρ) - l2CovMatrix P₀ φ_eff =
    fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) Ω_work ρ * (ρ⁻¹ • S₁ -
    (2 * ρ⁻¹) • Ω_work - l2CovMatrix P₀ η_eff) * (fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff)
    (l2CovMatrix P₀ η_eff) Ω_work ρ)ᵀ := by
  set S_τβ := l2InnerMatrix P₀ φ_eff η_eff; set S_ββ := l2CovMatrix P₀ η_eff
  set D_Ω := ρ⁻¹ • Ω_work + S_ββ; set M_Ω := fusionGainMatrix S_τβ S_ββ Ω_work ρ
  obtain ⟨hM_D, hD_Mt⟩ := fusionGainMatrix_mul_right S_ββ S_τβ hΩ_PD
  have h_mid : S_ββ - D_Ω - D_Ω + ρ⁻¹ • S₁ = ρ⁻¹ • S₁ - (2 * ρ⁻¹) • Ω_work - S_ββ := by
    dsimp only [D_Ω]; ext j₁ j₂
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have h_dist : M_Ω * (S_ββ - D_Ω - D_Ω + ρ⁻¹ • S₁) * M_Ωᵀ = M_Ω * S_ββ * M_Ωᵀ - M_Ω * (D_Ω *
      M_Ωᵀ) - (M_Ω * D_Ω) * M_Ωᵀ + ρ⁻¹ • (M_Ω * S₁ * M_Ωᵀ) := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc M_Ω D_Ω M_Ωᵀ]
  rw [← h_mid, h_dist, dataFusedRALCov_def, (l2InnerMatrix_transpose P₀ φ_eff η_eff).symm, hD_Mt,
    hM_D]; abel
/-- Re-emergence of the efficiency paradox under a misspecified working matrix $\Omega$. -/
theorem posSemidef_dataFusedRALCov_workingMatrix_sub_internal [Finite I] [Fintype J] [DecidableEq
    J] (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (hΩ_PD : (ρ⁻¹ • Ω_work +
    l2CovMatrix P₀ η_eff).PosDef) (h_misspec : (ρ⁻¹ • S₁ - (2 * ρ⁻¹) • Ω_work - l2CovMatrix P₀
    η_eff).PosSemidef) : (dataFusedRALCov P₀ φ_eff η_eff S₁ ρ (fusionGainMatrix (l2InnerMatrix P₀
    φ_eff η_eff) (l2CovMatrix P₀ η_eff) Ω_work ρ) - l2CovMatrix P₀ φ_eff).PosSemidef := by
  rw [dataFusedRALCov_workingMatrix_sub_internal_eq P₀ φ_eff η_eff S₁ hΩ_PD]
  exact posSemidef_mul_mul_transpose h_misspec _
end JointBlockAndWorkingMatrix
/-! ### 3. Inverse-Variance Weighted (IVW) Estimator Reduction when $\beta = \tau$ -/
section IVWReduction
private lemma matrix_unit_add_smul_inv_apply (S₁ S_ββ : Matrix Unit Unit ℝ) (s₁ s_β ρ : ℝ) (h_S₁ :
    S₁ () () = s₁) (h_ββ : S_ββ () () = s_β) : (ρ⁻¹ • S₁ + S_ββ)⁻¹ () () = (ρ⁻¹ * s₁ + s_β)⁻¹ :=
    by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_unique, PUnit.default_eq_unit,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h_S₁, h_ββ, Matrix.adjugate_subsingleton,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv]
/-- Scalar inverse-variance weighted (IVW) estimator (`EFusion.tex` line 597). -/
noncomputable def inverseVarianceWeightedEstimator (τ_int β_tilde v_int v_ext : ℝ) : ℝ :=
  (τ_int / v_int + β_tilde / v_ext) / (1 / v_int + 1 / v_ext)
/-- Definitional unfolding of `inverseVarianceWeightedEstimator`. -/
lemma inverseVarianceWeightedEstimator_def (τ_int β_tilde v_int v_ext : ℝ) :
    inverseVarianceWeightedEstimator τ_int β_tilde v_int v_ext = (τ_int / v_int + β_tilde / v_ext)
    / (1 / v_int + 1 / v_ext) := by rfl
/-- Scalar IVW reduction of `dataFusedEfficientEstimator` when $\beta = \tau$
(`EFusion.tex:597–602`). -/
theorem dataFusedEfficientEstimator_unit_eq_inverseVarianceWeightedEstimator (τ_int β_tilde :
    EuclideanSpace ℝ Unit) (S_τβ_hat S_ββ_hat S₁_hat : Matrix Unit Unit ℝ) (s_int_sq s₁_sq ρ : ℝ)
    (h_τβ : S_τβ_hat () () = s_int_sq) (h_ββ : S_ββ_hat () () = s_int_sq) (h_S₁ : S₁_hat () () =
    s₁_sq) (hs_int : s_int_sq ≠ 0) (hs₁ : s₁_sq ≠ 0) (hρ : ρ ≠ 0) (hsum : ρ⁻¹ * s₁_sq + s_int_sq ≠
    0) : (dataFusedEfficientEstimator τ_int τ_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ).ofLp () =
    inverseVarianceWeightedEstimator (τ_int.ofLp ()) (β_tilde.ofLp ()) s_int_sq (s₁_sq / ρ) := by
  have hinv := matrix_unit_add_smul_inv_apply S₁_hat S_ββ_hat s₁_sq s_int_sq ρ h_S₁ h_ββ
  simp only [dataFusedEfficientEstimator_apply, fusionGainMatrix_apply,
    inverseVarianceWeightedEstimator_def, Fintype.sum_unique, PUnit.default_eq_unit, h_τβ, hinv]
  have h_ext : s₁_sq / ρ ≠ 0 := div_ne_zero hs₁ hρ
  have h_one := mul_inv_cancel₀ (a := s_int_sq * ρ + s₁_sq) fun h0 ↦ hsum
    (by linear_combination ρ⁻¹ * h0 - s_int_sq * inv_mul_cancel₀ hρ)
  field_simp [hs_int, hs₁, hρ, hsum, h_ext]; linear_combination -τ_int.ofLp () * h_one
/-- Scalar IVW reduction of `dataFusedEfficiencyBound` when $\beta = \tau$. -/
theorem dataFusedEfficiencyBound_unit_eq_inv_add (S_ττ S_τβ S_ββ S₁ : Matrix Unit Unit ℝ)
    (σ_int_sq σ₁_sq ρ : ℝ) (h_ττ : S_ττ () () = σ_int_sq) (h_τβ : S_τβ () () = σ_int_sq) (h_ββ :
    S_ββ () () = σ_int_sq) (h_S₁ : S₁ () () = σ₁_sq) (hσ_int : σ_int_sq ≠ 0) (hσ₁ : σ₁_sq ≠ 0) (hρ
    : ρ ≠ 0) (hsum : ρ⁻¹ * σ₁_sq + σ_int_sq ≠ 0) : dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ ()
    () = (1 / σ_int_sq + ρ / σ₁_sq)⁻¹ := by
  have hinv := matrix_unit_add_smul_inv_apply S₁ S_ββ σ₁_sq σ_int_sq ρ h_S₁ h_ββ
  simp only [dataFusedEfficiencyBound_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Fintype.sum_unique, h_ττ, h_τβ, hinv]
  have h_one := mul_inv_cancel₀ (a := σ_int_sq * ρ + σ₁_sq) fun h0 ↦ hsum
    (by linear_combination ρ⁻¹ * h0 - σ_int_sq * inv_mul_cancel₀ hρ)
  field_simp [hσ_int, hσ₁, hρ, hsum]; linear_combination -h_one
end IVWReduction
/-! ### 4. Proposition 3 and Equation (6): Confidence Density Quadratic Optimization -/
section Proposition4Woodbury
variable {I J : Type*} [Fintype J] [DecidableEq J] (τ_int : EuclideanSpace ℝ I)
  (β_int β_tilde : EuclideanSpace ℝ J) {S_ττ_hat : Matrix I I ℝ} {S_ββ_hat S₁_hat : Matrix J J ℝ}
  {ρ : ℝ}
/-- Internal conditional covariance (Schur complement) $S_{\tau|\beta}$
(Equation (6), `EFusion.tex:615–634`). -/
noncomputable def internalSchurComplement (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ) (S_ββ :
    Matrix J J ℝ) : Matrix I I ℝ := S_ττ - S_τβ * S_ββ⁻¹ * S_τβᵀ
/-- Definitional unfolding of `internalSchurComplement`. -/
lemma internalSchurComplement_def (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ) (S_ββ : Matrix J J
    ℝ) : internalSchurComplement S_ττ S_τβ S_ββ = S_ττ - S_τβ * S_ββ⁻¹ * S_τβᵀ := by rfl
private lemma mulVec_dotProduct_eq_dotProduct_transpose_mulVec {m n : Type*} [Fintype m] [Fintype
    n] (G : Matrix m n ℝ) (b : n → ℝ) (w : m → ℝ) : (G *ᵥ b) ⬝ᵥ w = b ⬝ᵥ (Gᵀ *ᵥ w) := by
  rw [dotProduct_comm, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose]
private lemma sum_elim_dotProduct_sum_elim {m n : Type*} [Fintype m] [Fintype n] (a c : m → ℝ) (b
    d : n → ℝ) : Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d := by simp [dotProduct]
/-- Optimal confidence-density calibrated summary parameter $\hat{\beta}_{\mathrm{CD}}$. -/
noncomputable def confidenceDensityBeta (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) :
    EuclideanSpace ℝ J := ((S_ββ_hat⁻¹ + (ρ⁻¹ • S₁_hat)⁻¹)⁻¹).toEuclideanLin
      ((S_ββ_hat⁻¹).toEuclideanLin β_int + ((ρ⁻¹ • S₁_hat)⁻¹).toEuclideanLin β_tilde)
/-- Definitional unfolding of `confidenceDensityBeta`. -/
lemma confidenceDensityBeta_def (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) : confidenceDensityBeta
    β_int β_tilde S_ββ_hat S₁_hat ρ = ((S_ββ_hat⁻¹ + (ρ⁻¹ • S₁_hat)⁻¹)⁻¹).toEuclideanLin
    ((S_ββ_hat⁻¹).toEuclideanLin β_int + ((ρ⁻¹ • S₁_hat)⁻¹).toEuclideanLin β_tilde) := by rfl
private lemma matrix_inv_add_inv_eq {A B : Matrix J J ℝ} (hA : IsUnit A.det) (hB : IsUnit B.det)
    (hBA : IsUnit (B + A).det) : (A⁻¹ + B⁻¹)⁻¹ = A * (B + A)⁻¹ * B := by
  have h_fac : A⁻¹ + B⁻¹ = B⁻¹ * (B + A) * A⁻¹ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.nonsing_inv_mul B hB, Matrix.one_mul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one]
  refine Matrix.inv_eq_right_inv ?_
  calc (A⁻¹ + B⁻¹) * (A * (B + A)⁻¹ * B) = B⁻¹ * (B + A) * (A⁻¹ * A) * (B + A)⁻¹ * B := by
        rw [h_fac]; simp only [Matrix.mul_assoc]
    _ = B⁻¹ * ((B + A) * (B + A)⁻¹) * B := by
        rw [Matrix.nonsing_inv_mul A hA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Matrix.mul_nonsing_inv (B + A) hBA, Matrix.mul_one, Matrix.nonsing_inv_mul B hB]
/-- Calibration difference representation of `confidenceDensityBeta`. -/
theorem confidenceDensityBeta_eq_sub (h_ββ : S_ββ_hat.PosDef) (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ)
    : confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ = β_int - (S_ββ_hat * (ρ⁻¹ • S₁_hat +
    S_ββ_hat)⁻¹).toEuclideanLin (β_int - β_tilde) := by
  set A := S_ββ_hat; set B := ρ⁻¹ • S₁_hat; have hB_PD : B.PosDef := h_S₁.smul (inv_pos.mpr hρ)
  have hA := isUnit_iff_ne_zero.mpr h_ββ.det_pos.ne'
  have hB := isUnit_iff_ne_zero.mpr hB_PD.det_pos.ne'
  have hBA := isUnit_iff_ne_zero.mpr (hB_PD.add h_ββ).det_pos.ne'
  have hR : (A⁻¹ + B⁻¹)⁻¹ * B⁻¹ = A * (B + A)⁻¹ := by
    rw [matrix_inv_add_inv_eq hA hB hBA, Matrix.mul_assoc, Matrix.mul_nonsing_inv B hB,
      Matrix.mul_one]
  have hL : (A⁻¹ + B⁻¹)⁻¹ * A⁻¹ = 1 - A * (B + A)⁻¹ := eq_sub_iff_add_eq.mpr <| by
    rw [add_comm A⁻¹ B⁻¹, matrix_inv_add_inv_eq hB hA (add_comm B A ▸ hBA), add_comm A B,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA, Matrix.mul_one, ← Matrix.add_mul,
      Matrix.mul_nonsing_inv (B + A) hBA]
  refine WithLp.ofLp_injective 2 ?_
  change (A⁻¹ + B⁻¹)⁻¹ *ᵥ (A⁻¹ *ᵥ β_int.ofLp + B⁻¹ *ᵥ β_tilde.ofLp) =
    β_int.ofLp - (A * (B + A)⁻¹) *ᵥ (β_int.ofLp - β_tilde.ofLp)
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hL, hR, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_sub]; abel
/-- Matrix Woodbury / resolvent identity for `confidenceDensityBeta`. -/
theorem woodbury_fusionGainMatrix_confidenceDensityBeta (S_τβ_hat : Matrix I J ℝ) (h_ββ :
    S_ββ_hat.PosDef) (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ) : (S_τβ_hat * S_ββ_hat⁻¹).toEuclideanLin
    (β_int - confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ) = (fusionGainMatrix S_τβ_hat
    S_ββ_hat S₁_hat ρ).toEuclideanLin (β_int - β_tilde) := by
  rw [confidenceDensityBeta_eq_sub β_int β_tilde h_ββ h_S₁ hρ, sub_sub_cancel]
  have h_inv_mul : S_ββ_hat⁻¹ * S_ββ_hat = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h_ββ.det_pos.ne')
  refine WithLp.ofLp_injective 2 ?_
  change (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ ((S_ββ_hat * (ρ⁻¹ • S₁_hat + S_ββ_hat)⁻¹) *ᵥ
    (β_int.ofLp - β_tilde.ofLp)) = (S_τβ_hat * (ρ⁻¹ • S₁_hat + S_ββ_hat)⁻¹) *ᵥ
    (β_int.ofLp - β_tilde.ofLp)
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc S_τβ_hat, ← Matrix.mul_assoc S_ββ_hat⁻¹, h_inv_mul,
    Matrix.one_mul]
/-- Representation of `dataFusedEfficientEstimator` via `confidenceDensityBeta`. -/
theorem dataFusedEfficientEstimator_eq_sub_confidenceDensityBeta (S_τβ_hat : Matrix I J ℝ) (h_ββ :
    S_ββ_hat.PosDef) (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ) : dataFusedEfficientEstimator τ_int β_int
    β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ = τ_int - (S_τβ_hat * S_ββ_hat⁻¹).toEuclideanLin (β_int -
    confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ) := by
  rw [dataFusedEfficientEstimator_def, woodbury_fusionGainMatrix_confidenceDensityBeta β_int
    β_tilde S_τβ_hat h_ββ h_S₁ hρ]
private lemma confidenceDensity_dτ_eq_zero (S_τβ_hat : Matrix I J ℝ) (h_ββ : S_ββ_hat.PosDef)
    (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ) : (τ_int.ofLp - (dataFusedEfficientEstimator τ_int β_int
    β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ).ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ (β_int.ofLp -
    (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ).ofLp) = 0 := by
  rw [dataFusedEfficientEstimator_eq_sub_confidenceDensityBeta τ_int β_int β_tilde S_τβ_hat h_ββ
    h_S₁ hρ]; ext i; simp [Matrix.toLpLin_apply]
private lemma confidenceDensity_foc (h_ββ : S_ββ_hat.PosDef) (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ) :
    let β_CD := (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ).ofLp
    S_ββ_hat⁻¹ *ᵥ (β_int.ofLp - β_CD) + (ρ⁻¹ • S₁_hat)⁻¹ *ᵥ (β_tilde.ofLp - β_CD) = 0 := by
  dsimp only; set A := S_ββ_hat; set B := ρ⁻¹ • S₁_hat
  have hP : (A⁻¹ + B⁻¹) * (A⁻¹ + B⁻¹)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (h_ββ.inv.add (h_S₁.smul (inv_pos.mpr hρ)).inv).det_pos.ne')
  have h_mul : (A⁻¹ + B⁻¹) *ᵥ (confidenceDensityBeta β_int β_tilde A S₁_hat ρ).ofLp = A⁻¹ *ᵥ
      β_int.ofLp + B⁻¹ *ᵥ β_tilde.ofLp := by
    rw [confidenceDensityBeta_def]
    change (A⁻¹ + B⁻¹) *ᵥ ((A⁻¹ + B⁻¹)⁻¹ *ᵥ (A⁻¹ *ᵥ β_int.ofLp + B⁻¹ *ᵥ β_tilde.ofLp)) = _
    rw [Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, sub_add_sub_comm, ← Matrix.add_mulVec, h_mul, sub_self]
omit [DecidableEq J] in
private lemma quad_sub_eq_of_isSymm {P : Matrix J J ℝ} (hP : Pᵀ = P) (u e : J → ℝ) : (u - e) ⬝ᵥ P
    *ᵥ (u - e) - u ⬝ᵥ P *ᵥ u = e ⬝ᵥ P *ᵥ e - 2 * (e ⬝ᵥ P *ᵥ u) := by
  have hsymm : u ⬝ᵥ P *ᵥ e = e ⬝ᵥ P *ᵥ u := by
    rw [dotProduct_comm u, mulVec_dotProduct_eq_dotProduct_transpose_mulVec, hP]
  simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hsymm]; ring
omit [DecidableEq J] in
private lemma eq_zero_of_dotProduct_mulVec_le_zero {M : Matrix J J ℝ} (hM : M.PosDef) {v : J → ℝ}
    (hv : v ⬝ᵥ M *ᵥ v ≤ 0) : v = 0 := by
  by_contra hne; have hpos : 0 < v ⬝ᵥ M *ᵥ v := by
    simpa only [star_trivial] using (Matrix.posDef_iff_dotProduct_mulVec.mp hM).2 hne
  linarith
end Proposition4Woodbury

section Proposition4ConfidenceDensity
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
  {S_ττ_hat : Matrix I I ℝ} {S_ββ_hat S₁_hat : Matrix J J ℝ} {ρ : ℝ}
/-- Confidence-density quadratic objective $Q(\tau, \beta)$ in Equation (6)
(`\label{IVW}`, `EFusion.tex:615–634`). -/
noncomputable def confidenceDensityObjective (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (τ : EuclideanSpace ℝ I)
    (β : EuclideanSpace ℝ J) : ℝ :=
  let u := Sum.elim (τ_int.ofLp - τ.ofLp) (β_int.ofLp - β.ofLp); let w := β_tilde.ofLp - β.ofLp
  u ⬝ᵥ (jointInternalCovBlock S_ττ_hat S_τβ_hat S_ββ_hat)⁻¹ *ᵥ u + w ⬝ᵥ (ρ⁻¹ • S₁_hat)⁻¹ *ᵥ w
/-- Definitional unfolding of `confidenceDensityObjective`. -/
lemma confidenceDensityObjective_def (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J ℝ) (S_ββ_hat
    S₁_hat : Matrix J J ℝ) (ρ : ℝ) (τ : EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J) :
    confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β =
    Sum.elim (τ_int.ofLp - τ.ofLp) (β_int.ofLp - β.ofLp) ⬝ᵥ (jointInternalCovBlock S_ττ_hat
    S_τβ_hat S_ββ_hat)⁻¹ *ᵥ Sum.elim (τ_int.ofLp - τ.ofLp) (β_int.ofLp - β.ofLp) + (β_tilde.ofLp -
    β.ofLp) ⬝ᵥ (ρ⁻¹ • S₁_hat)⁻¹ *ᵥ (β_tilde.ofLp - β.ofLp) := by rfl
/-- Schur-complement block decomposition of the confidence-density objective $Q(\tau, \beta)$. -/
noncomputable def confidenceDensitySchurObjective (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J
    ℝ) (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (τ : EuclideanSpace ℝ I)
    (β : EuclideanSpace ℝ J) : ℝ :=
  let dτ : I → ℝ := (τ_int.ofLp - τ.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ (β_int.ofLp - β.ofLp)
  let dβ : J → ℝ := β_int.ofLp - β.ofLp; let w : J → ℝ := β_tilde.ofLp - β.ofLp
  dτ ⬝ᵥ (internalSchurComplement S_ττ_hat S_τβ_hat S_ββ_hat)⁻¹ *ᵥ dτ +
    dβ ⬝ᵥ S_ββ_hat⁻¹ *ᵥ dβ + w ⬝ᵥ (ρ⁻¹ • S₁_hat)⁻¹ *ᵥ w
/-- Definitional unfolding of `confidenceDensitySchurObjective`. -/
lemma confidenceDensitySchurObjective_def (S_ττ_hat : Matrix I I ℝ) (S_τβ_hat : Matrix I J ℝ)
    (S_ββ_hat S₁_hat : Matrix J J ℝ) (ρ : ℝ) (τ : EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J) :
    confidenceDensitySchurObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β =
    ((τ_int.ofLp - τ.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ (β_int.ofLp - β.ofLp)) ⬝ᵥ
    (internalSchurComplement S_ττ_hat S_τβ_hat S_ββ_hat)⁻¹ *ᵥ ((τ_int.ofLp - τ.ofLp) - (S_τβ_hat *
    S_ββ_hat⁻¹) *ᵥ (β_int.ofLp - β.ofLp)) + (β_int.ofLp - β.ofLp) ⬝ᵥ S_ββ_hat⁻¹ *ᵥ (β_int.ofLp -
    β.ofLp) + (β_tilde.ofLp - β.ofLp) ⬝ᵥ (ρ⁻¹ • S₁_hat)⁻¹ *ᵥ (β_tilde.ofLp - β.ofLp) := by rfl
/-- Equivalence of `confidenceDensityObjective` and `confidenceDensitySchurObjective`. -/
theorem confidenceDensityObjective_eq_schurObjective (S_τβ_hat : Matrix I J ℝ) (S₁_hat : Matrix J
    J ℝ) (ρ : ℝ) (h_ββ : S_ββ_hat.PosDef) (h_schur : (internalSchurComplement S_ττ_hat S_τβ_hat
    S_ββ_hat).PosDef) (τ : EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J) :
    confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β =
    confidenceDensitySchurObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β :=
    by
  rw [confidenceDensityObjective_def, confidenceDensitySchurObjective_def]; congr 1
  set a : I → ℝ := τ_int.ofLp - τ.ofLp; set b : J → ℝ := β_int.ofLp - β.ofLp
  set D := S_ββ_hat; set S := internalSchurComplement S_ττ_hat S_τβ_hat D; set G := S_τβ_hat * D⁻¹
  let iD : Invertible D := Matrix.invertibleOfIsUnitDet D (isUnit_iff_ne_zero.mpr h_ββ.det_pos.ne')
  have h_invOf_D : ⅟D = D⁻¹ := invOf_eq_nonsing_inv D
  let iS : Invertible (S_ττ_hat - S_τβ_hat * ⅟D * S_τβ_hatᵀ) := h_invOf_D ▸
    Matrix.invertibleOfIsUnitDet S (isUnit_iff_ne_zero.mpr h_schur.det_pos.ne')
  let iBlk := fromBlocks₂₂Invertible S_ττ_hat S_τβ_hat S_τβ_hatᵀ D
  have hD_symm : (D⁻¹)ᵀ = D⁻¹ := Matrix.isHermitian_iff_isSymm.mp h_ββ.posSemidef.inv.isHermitian
  have h_blk_inv : (jointInternalCovBlock S_ττ_hat S_τβ_hat D)⁻¹ = fromBlocks S⁻¹ (-(S⁻¹ * G))
      (-(Gᵀ * S⁻¹)) (D⁻¹ + Gᵀ * S⁻¹ * G) := by
    rw [jointInternalCovBlock_def, ← invOf_eq_nonsing_inv, invOf_fromBlocks₂₂_eq S_ττ_hat S_τβ_hat
      S_τβ_hatᵀ D]
    dsimp only [S, G, internalSchurComplement]
    simp only [h_invOf_D, invOf_eq_nonsing_inv, Matrix.transpose_mul, hD_symm, Matrix.mul_assoc]
  rw [h_blk_inv, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
    sum_elim_dotProduct_sum_elim]
  simp only [Matrix.neg_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_neg, dotProduct_sub,
    sub_dotProduct, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec]
  rw [mulVec_dotProduct_eq_dotProduct_transpose_mulVec G b (S⁻¹ *ᵥ a),
    mulVec_dotProduct_eq_dotProduct_transpose_mulVec G b (S⁻¹ *ᵥ (G *ᵥ b))]; ring
/-- Minimum value of `confidenceDensityObjective` at the confidence-density minimizer. -/
theorem confidenceDensityObjective_min_eq (S_τβ_hat : Matrix I J ℝ) (h_ββ : S_ββ_hat.PosDef) (h_S₁
    : S₁_hat.PosDef) (hρ : 0 < ρ) (h_schur : (internalSchurComplement S_ττ_hat S_τβ_hat
    S_ββ_hat).PosDef) : confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat
    S₁_hat ρ (dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ)
    (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ) = (β_int.ofLp - β_tilde.ofLp) ⬝ᵥ (ρ⁻¹
    • S₁_hat + S_ββ_hat)⁻¹ *ᵥ (β_int.ofLp - β_tilde.ofLp) := by
  rw [confidenceDensityObjective_eq_schurObjective τ_int β_int β_tilde S_τβ_hat S₁_hat ρ h_ββ
    h_schur, confidenceDensitySchurObjective_def]
  set β_CD := (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ).ofLp
  have h_foc := eq_neg_of_add_eq_zero_right (confidenceDensity_foc β_int β_tilde h_ββ h_S₁ hρ)
  have hA_uA : S_ββ_hat⁻¹ *ᵥ (β_int.ofLp - β_CD) = (ρ⁻¹ • S₁_hat + S_ββ_hat)⁻¹ *ᵥ (β_int.ofLp -
      β_tilde.ofLp) := by
    have hdβ : β_int.ofLp - β_CD = (S_ββ_hat * (ρ⁻¹ • S₁_hat + S_ββ_hat)⁻¹) *ᵥ (β_int.ofLp -
        β_tilde.ofLp) := by
      dsimp only [β_CD]; rw [confidenceDensityBeta_eq_sub β_int β_tilde h_ββ h_S₁ hρ]
      ext j; simp [Matrix.toLpLin_apply]
    rw [hdβ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr h_ββ.det_pos.ne'), Matrix.one_mul]
  rw [confidenceDensity_dτ_eq_zero τ_int β_int β_tilde S_τβ_hat h_ββ h_S₁ hρ, zero_dotProduct,
    zero_add, h_foc, dotProduct_neg, ← sub_eq_add_neg, ← sub_dotProduct, sub_sub_sub_cancel_right,
    hA_uA]
/-- **Proposition 3, Part 1 (Exact quadratic excess, Equation (6),
`EFusion.tex:615–634`)**. -/
theorem confidenceDensityObjective_sub_min_eq (S_τβ_hat : Matrix I J ℝ) (h_ββ : S_ββ_hat.PosDef)
    (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ) (h_schur : (internalSchurComplement S_ττ_hat S_τβ_hat
    S_ββ_hat).PosDef) (τ : EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J) :
    confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β -
      confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ
      (dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ)
      (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ) =
    let τ_eff := dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ;
    let β_CD := confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ;
    let eτ : I → ℝ := (τ.ofLp - τ_eff.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ (β.ofLp - β_CD.ofLp);
    let eβ : J → ℝ := β.ofLp - β_CD.ofLp; eτ ⬝ᵥ
    (internalSchurComplement S_ττ_hat S_τβ_hat S_ββ_hat)⁻¹ *ᵥ eτ + eβ ⬝ᵥ (S_ββ_hat⁻¹ + (ρ⁻¹ •
    S₁_hat)⁻¹) *ᵥ eβ := by
  dsimp only; rw [confidenceDensityObjective_eq_schurObjective τ_int β_int β_tilde S_τβ_hat S₁_hat
    ρ h_ββ h_schur τ β, confidenceDensityObjective_eq_schurObjective τ_int β_int β_tilde S_τβ_hat
    S₁_hat ρ h_ββ h_schur, confidenceDensitySchurObjective_def, confidenceDensitySchurObjective_def]
  set τ_eff := dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ
  set β_CD := confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ; set B := ρ⁻¹ • S₁_hat
  set eτ : I → ℝ := (τ.ofLp - τ_eff.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ (β.ofLp - β_CD.ofLp)
  set eβ : J → ℝ := β.ofLp - β_CD.ofLp
  set uA : J → ℝ := β_int.ofLp - β_CD.ofLp; set uB : J → ℝ := β_tilde.ofLp - β_CD.ofLp
  have hB_PD : B.PosDef := h_S₁.smul (inv_pos.mpr hρ)
  have hA_symm := Matrix.isHermitian_iff_isSymm.mp h_ββ.posSemidef.inv.isHermitian
  have hB_symm := Matrix.isHermitian_iff_isSymm.mp hB_PD.posSemidef.inv.isHermitian
  have hdτ0 : (τ_int.ofLp - τ_eff.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ uA = 0 :=
    confidenceDensity_dτ_eq_zero τ_int β_int β_tilde S_τβ_hat h_ββ h_S₁ hρ
  have hdτ : (τ_int.ofLp - τ.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ (β_int.ofLp - β.ofLp) = -eτ := by
    rw [← sub_sub_sub_cancel_right τ_int.ofLp τ.ofLp τ_eff.ofLp, ← sub_sub_sub_cancel_right
      β_int.ofLp β.ofLp β_CD.ofLp, Matrix.mulVec_sub, sub_eq_zero.mp hdτ0]; dsimp only [eτ]; abel
  have h_cross : eβ ⬝ᵥ S_ββ_hat⁻¹ *ᵥ uA + eβ ⬝ᵥ B⁻¹ *ᵥ uB = 0 := by
    rw [← dotProduct_add, confidenceDensity_foc β_int β_tilde h_ββ h_S₁ hρ, dotProduct_zero]
  rw [hdτ0, zero_dotProduct, zero_add, hdτ, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, ← sub_sub_sub_cancel_right β_int.ofLp β.ofLp β_CD.ofLp, ← sub_sub_sub_cancel_right
    β_tilde.ofLp β.ofLp β_CD.ofLp, Matrix.add_mulVec, dotProduct_add]
  linarith [quad_sub_eq_of_isSymm hA_symm uA eβ, quad_sub_eq_of_isSymm hB_symm uB eβ, h_cross]
/-- **Proposition 3, Part 2 (Global optimality, Equation (6),
`EFusion.tex:615–634`)**. -/
theorem confidenceDensityObjective_min_le (S_τβ_hat : Matrix I J ℝ) (h_ββ : S_ββ_hat.PosDef) (h_S₁
    : S₁_hat.PosDef) (hρ : 0 < ρ) (h_schur : (internalSchurComplement S_ττ_hat S_τβ_hat
    S_ββ_hat).PosDef) (τ : EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J) :
    confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ
    (dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ)
    (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ) ≤ confidenceDensityObjective τ_int
    β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β := by
  rw [← sub_nonneg, confidenceDensityObjective_sub_min_eq τ_int β_int β_tilde S_τβ_hat h_ββ h_S₁
    hρ h_schur τ β]
  exact add_nonneg (h_schur.inv.posSemidef.dotProduct_mulVec_nonneg _) ((h_ββ.inv.add (h_S₁.smul
    (inv_pos.mpr hρ)).inv).posSemidef.dotProduct_mulVec_nonneg _)
/-- **Proposition 3, Part 3 (Unique global minimizer, Equation (6),
`EFusion.tex:615–634`)**. -/
theorem confidenceDensityObjective_eq_min_iff (S_τβ_hat : Matrix I J ℝ) (h_ββ : S_ββ_hat.PosDef)
    (h_S₁ : S₁_hat.PosDef) (hρ : 0 < ρ) (h_schur : (internalSchurComplement S_ττ_hat S_τβ_hat
    S_ββ_hat).PosDef) (τ : EuclideanSpace ℝ I) (β : EuclideanSpace ℝ J) :
    confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ τ β =
    confidenceDensityObjective τ_int β_int β_tilde S_ττ_hat S_τβ_hat S_ββ_hat S₁_hat ρ
    (dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ)
    (confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ) ↔ τ = dataFusedEfficientEstimator
    τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ ∧ β = confidenceDensityBeta β_int β_tilde
    S_ββ_hat S₁_hat ρ := by
  refine ⟨fun heq ↦ ?_, fun ⟨hτ, hβ⟩ ↦ by rw [hτ, hβ]⟩; have hsub := sub_eq_zero.mpr heq
  rw [confidenceDensityObjective_sub_min_eq τ_int β_int β_tilde S_τβ_hat h_ββ h_S₁ hρ h_schur τ β]
    at hsub; dsimp only at hsub
  set τ_eff := dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ
  set β_CD := confidenceDensityBeta β_int β_tilde S_ββ_hat S₁_hat ρ
  set eβ : J → ℝ := β.ofLp - β_CD.ofLp
  set eτ : I → ℝ := (τ.ofLp - τ_eff.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ eβ
  have hP_PD : (S_ββ_hat⁻¹ + (ρ⁻¹ • S₁_hat)⁻¹).PosDef := h_ββ.inv.add (h_S₁.smul (inv_pos.mpr
    hρ)).inv
  have h1_nonneg : 0 ≤ eτ ⬝ᵥ (internalSchurComplement S_ττ_hat S_τβ_hat S_ββ_hat)⁻¹ *ᵥ eτ := by
    simpa only [star_trivial] using h_schur.inv.posSemidef.dotProduct_mulVec_nonneg eτ
  have h2_nonneg : 0 ≤ eβ ⬝ᵥ (S_ββ_hat⁻¹ + (ρ⁻¹ • S₁_hat)⁻¹) *ᵥ eβ := by
    simpa only [star_trivial] using hP_PD.posSemidef.dotProduct_mulVec_nonneg eβ
  have heβ_zero : eβ = 0 := eq_zero_of_dotProduct_mulVec_le_zero hP_PD (by linarith)
  have heτ_zero : eτ = 0 := eq_zero_of_dotProduct_mulVec_le_zero h_schur.inv (by linarith)
  have h : (τ.ofLp - τ_eff.ofLp) - (S_τβ_hat * S_ββ_hat⁻¹) *ᵥ eβ = 0 := heτ_zero
  rw [heβ_zero, Matrix.mulVec_zero, sub_zero] at h
  exact ⟨by ext i; exact sub_eq_zero.mp (congrFun h i),
    by ext j; exact sub_eq_zero.mp (congrFun heβ_zero j)⟩
end Proposition4ConfidenceDensity
/-! ### 5. Example 2 (Causal ATE with External OLS) and Example S3 (Semi-Supervised Mean) -/
section Examples4And5
variable {𝒵 I J : Type*} [Fintype J] [DecidableEq J] {G W : Matrix J J ℝ} {m n ρ : ℝ}
/-- **Example 2 (`\label{causal2}`, `EFusion.tex:641–651`)**: external OLS efficient influence
function. -/
noncomputable def olsEfficientInfluenceVec (G : Matrix J J ℝ) (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ)
    (β : J → ℝ) (z : 𝒵) : J → ℝ := (Y z - V z ⬝ᵥ β) • (G⁻¹ *ᵥ V z)
/-- Definitional unfolding of `olsEfficientInfluenceVec`. -/
lemma olsEfficientInfluenceVec_def (G : Matrix J J ℝ) (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ) (β : J → ℝ) (z :
    𝒵) : olsEfficientInfluenceVec G V Y β z = (Y z - V z ⬝ᵥ β) • (G⁻¹ *ᵥ V z) := by rfl
/-- Pointwise cross-outer-product factorization for Example 2. -/
theorem vecMulVec_olsEfficientInfluenceVec_right (hG_symm : G.IsSymm) (φ_z : I → ℝ) (V : 𝒵 → J →
    ℝ) (Y : 𝒵 → ℝ) (β : J → ℝ) (z : 𝒵) : vecMulVec φ_z (olsEfficientInfluenceVec G V Y β z) =
    vecMulVec φ_z ((Y z - V z ⬝ᵥ β) • V z) * G⁻¹ := by
  have hG_inv_tr : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG_symm.eq]
  ext i j; simp only [vecMulVec_apply, olsEfficientInfluenceVec_def, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hkj : G⁻¹ j k = G⁻¹ k j := congrFun (congrFun hG_inv_tr k) j; simp only [hkj]; ring
/-- Pointwise second-moment outer-product factorization for Example 2. -/
theorem vecMulVec_olsEfficientInfluenceVec_self (hG_symm : G.IsSymm) (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ)
    (β : J → ℝ) (z : 𝒵) : vecMulVec (olsEfficientInfluenceVec G V Y β z) (olsEfficientInfluenceVec
    G V Y β z) = G⁻¹ * ((Y z - V z ⬝ᵥ β) ^ 2 • vecMulVec (V z) (V z)) * G⁻¹ := by
  have hG_inv_tr : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG_symm.eq]
  ext j₁ j₂; simp only [vecMulVec_apply, olsEfficientInfluenceVec_def, Pi.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.smul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
  have hkj : G⁻¹ j₂ k₁ = G⁻¹ k₁ j₂ := congrFun (congrFun hG_inv_tr k₁) j₂; simp only [hkj]; ring
/-- Equal-covariance fusion gain scaling when $\hat{\Sigma}_1 = \hat{S}_{\beta\beta}$. -/
theorem fusionGainMatrix_self_eq_smul (S_τβ : Matrix I J ℝ) {S_ββ : Matrix J J ℝ} (hS : IsUnit
    S_ββ) (hm : 0 < m) (hn : 0 < n) : fusionGainMatrix S_τβ S_ββ S_ββ (m / n) = (m / (m + n)) •
    (S_τβ * S_ββ⁻¹) := by
  have hmn : 0 < m + n := add_pos hm hn
  have h_scale : (m / n)⁻¹ • S_ββ + S_ββ = ((m + n) / m) • S_ββ := by
    ext j₁ j₂; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, inv_div]
    field_simp [hm.ne']; ring
  have h_one : (m + n) / m * (m / (m + n)) = 1 := by field_simp [hm.ne', hmn.ne']
  have h_inv : (((m + n) / m) • S_ββ)⁻¹ = (m / (m + n)) • S_ββ⁻¹ := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, h_one, one_smul, Matrix.mul_nonsing_inv S_ββ
      ((Matrix.isUnit_iff_isUnit_det _).mp hS)])
  rw [fusionGainMatrix_def, h_scale, h_inv, Matrix.mul_smul]
/-- **Example 2 Gram-matrix cancellation identity (`\label{causal2}`,
`EFusion.tex:641–651`)**. -/
theorem example4_fusionGainMatrix_eq (C : Matrix I J ℝ) (hG : IsUnit G) (hW : IsUnit W) (hm : 0 <
    m) (hn : 0 < n) : fusionGainMatrix (C * G⁻¹) (G⁻¹ * W * G⁻¹) (G⁻¹ * W * G⁻¹) (m / n) = (m / (m
    + n)) • (C * W⁻¹ * G) := by
  have hG_det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hW_det := (Matrix.isUnit_iff_isUnit_det W).mp hW
  have h_sand_mul : (G⁻¹ * W * G⁻¹) * (G * W⁻¹ * G) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, ← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul G
      hG_det, Matrix.one_mul, ← Matrix.mul_assoc (G⁻¹ * W), Matrix.mul_assoc G⁻¹ W,
      Matrix.mul_nonsing_inv W hW_det, Matrix.mul_one, Matrix.nonsing_inv_mul G hG_det]
  have h_sand_unit : IsUnit (G⁻¹ * W * G⁻¹) := by
    rw [Matrix.isUnit_iff_isUnit_det]; have hdet := congrArg Matrix.det h_sand_mul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul_eq_one hdet)
  rw [fusionGainMatrix_self_eq_smul (C * G⁻¹) h_sand_unit hm hn, Matrix.inv_eq_right_inv
    h_sand_mul]; congr 1
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc G⁻¹, ← Matrix.mul_assoc G⁻¹, Matrix.nonsing_inv_mul G
    hG_det, Matrix.one_mul, ← Matrix.mul_assoc]
/-- **Example 2 data-fused efficient estimator formula (`\label{causal2}`,
`EFusion.tex:641–651`)**. -/
theorem example4_dataFusedEfficientEstimator_eq (τ_int : EuclideanSpace ℝ I) (β_int β_tilde :
    EuclideanSpace ℝ J) (C : Matrix I J ℝ) (hG : IsUnit G) (hW : IsUnit W) (hm : 0 < m) (hn : 0 <
    n) : dataFusedEfficientEstimator τ_int β_int β_tilde (C * G⁻¹) (G⁻¹ * W * G⁻¹) (G⁻¹ * W * G⁻¹)
    (m / n) = τ_int - (m / (m + n)) • ((C * W⁻¹ * G).toEuclideanLin (β_int - β_tilde)) := by
  rw [dataFusedEfficientEstimator_def, example4_fusionGainMatrix_eq C hG hW hm hn]
  ext i; simp [Matrix.toLpLin_apply]

/-- Sample Gram matrix $\hat{G} = \hat{E}(V V^\T) = n^{-1}\sum_{k=1}^n V_k V_k^\T$. -/
noncomputable def empiricalGramMatrix {n : ℕ} (V : 𝒵 → J → ℝ) (sample : Fin n → 𝒵) :
    Matrix J J ℝ := (n : ℝ)⁻¹ • ∑ k : Fin n, vecMulVec (V (sample k)) (V (sample k))

omit [Fintype J] [DecidableEq J] in
/-- Symmetry of `empiricalGramMatrix`. -/
theorem isSymm_empiricalGramMatrix {n : ℕ} (V : 𝒵 → J → ℝ) (sample : Fin n → 𝒵) :
    (empiricalGramMatrix V sample).IsSymm := by
  ext j₁ j₂; simp only [empiricalGramMatrix, Matrix.transpose_apply, Matrix.smul_apply,
    Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, mul_comm]

/-- Sample cross-covariance matrix $\hat{C} = \hat{E}\{\phi(Z)(Y - V^\T\beta)V^\T\}$. -/
noncomputable def empiricalCrossResidualCov {n : ℕ} (φ : 𝒵 → I → ℝ) (V : 𝒵 → J → ℝ)
    (Y : 𝒵 → ℝ) (β : J → ℝ) (sample : Fin n → 𝒵) : Matrix I J ℝ :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, vecMulVec (φ (sample k)) ((Y (sample k) - V (sample k) ⬝ᵥ β) •
    V (sample k))

/-- Repaired sample OLS residual sandwich matrix
$\hat{W} = \hat{E}\{(Y - V^\T\beta)^2 V V^\T\}$ (outer product $V V^\T$). -/
noncomputable def empiricalOlsSandwich {n : ℕ} (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ) (β : J → ℝ)
    (sample : Fin n → 𝒵) : Matrix J J ℝ :=
  (n : ℝ)⁻¹ • ∑ k : Fin n, (Y (sample k) - V (sample k) ⬝ᵥ β) ^ 2 •
    vecMulVec (V (sample k)) (V (sample k))

/-- Literal scalar-weighted sample quantity
$\hat{E}\{(Y - V^\T\beta)^2 V^\T V\}$ appearing in `EFusion.tex:649`. -/
noncomputable def empiricalOlsLitScalarWeight {n : ℕ} (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ) (β : J → ℝ)
    (sample : Fin n → 𝒵) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, (Y (sample k) - V (sample k) ⬝ᵥ β) ^ 2 * (V (sample k) ⬝ᵥ V (sample k))

/-- Empirical cross-covariance factorization via `olsEfficientInfluenceVec`. -/
theorem empirical_vecMulVec_olsEfficientInfluenceVec_right {n : ℕ} (hG_symm : G.IsSymm)
    (φ : 𝒵 → I → ℝ) (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ) (β : J → ℝ) (sample : Fin n → 𝒵) :
    (n : ℝ)⁻¹ • ∑ k : Fin n, vecMulVec (φ (sample k)) (olsEfficientInfluenceVec G V Y β
        (sample k)) = empiricalCrossResidualCov φ V Y β sample * G⁻¹ := by
  ext i j
  simp only [vecMulVec_olsEfficientInfluenceVec_right hG_symm, empiricalCrossResidualCov,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Empirical OLS covariance factorization via `olsEfficientInfluenceVec`. -/
theorem empirical_vecMulVec_olsEfficientInfluenceVec_self {n : ℕ} (hG_symm : G.IsSymm)
    (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ) (β : J → ℝ) (sample : Fin n → 𝒵) :
    (n : ℝ)⁻¹ • ∑ k : Fin n, vecMulVec (olsEfficientInfluenceVec G V Y β (sample k))
        (olsEfficientInfluenceVec G V Y β (sample k)) =
      G⁻¹ * empiricalOlsSandwich V Y β sample * G⁻¹ := by
  ext j₁ j₂
  simp only [vecMulVec_olsEfficientInfluenceVec_self hG_symm, empiricalOlsSandwich,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum,
    Finset.sum_mul]
  conv_lhs =>
    rw [Finset.sum_comm]
    arg 2; ext r₂
    rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r₂ _ ↦ Finset.sum_congr rfl fun r₁ _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Example 2 empirical estimator theorem (`\label{causal2}`, `EFusion.tex:641–651`)**:
plugging empirical OLS influence outer products into `dataFusedEfficientEstimator` produces the
outer-product $V V^\T$ sandwich formula `τ_int - (m / (m + n)) • (C * W⁻¹ * G)(β_int - β_tilde)`
(Formalization Note 3). -/
theorem example4_empirical_dataFusedEfficientEstimator_eq {m n : ℕ}
    (τ_int : EuclideanSpace ℝ I) (β_int β_tilde : EuclideanSpace ℝ J)
    (φ : 𝒵 → I → ℝ) (V : 𝒵 → J → ℝ) (Y : 𝒵 → ℝ) (sample : Fin n → 𝒵)
    (hG : IsUnit (empiricalGramMatrix V sample))
    (hW : IsUnit (empiricalOlsSandwich V Y β_int.ofLp sample))
    (hm : m ≠ 0) (hn : n ≠ 0) :
    let G := empiricalGramMatrix V sample
    let C := empiricalCrossResidualCov φ V Y β_int.ofLp sample
    let W := empiricalOlsSandwich V Y β_int.ofLp sample
    let S_τβ_hat := (n : ℝ)⁻¹ • ∑ k : Fin n,
      vecMulVec (φ (sample k)) (olsEfficientInfluenceVec G V Y β_int.ofLp (sample k))
    let S_ββ_hat := (n : ℝ)⁻¹ • ∑ k : Fin n,
      vecMulVec (olsEfficientInfluenceVec G V Y β_int.ofLp (sample k))
        (olsEfficientInfluenceVec G V Y β_int.ofLp (sample k))
    dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S_ββ_hat
        ((m : ℝ) / (n : ℝ)) =
      τ_int - ((m : ℝ) / ((m : ℝ) + (n : ℝ))) •
        ((C * W⁻¹ * G).toEuclideanLin (β_int - β_tilde)) := by
  intro G C W S_τβ_hat S_ββ_hat
  have hG_symm : G.IsSymm := isSymm_empiricalGramMatrix V sample
  have hS_τβ : S_τβ_hat = C * G⁻¹ :=
    empirical_vecMulVec_olsEfficientInfluenceVec_right hG_symm φ V Y β_int.ofLp sample
  have hS_ββ : S_ββ_hat = G⁻¹ * W * G⁻¹ :=
    empirical_vecMulVec_olsEfficientInfluenceVec_self hG_symm V Y β_int.ofLp sample
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [hS_τβ, hS_ββ]
  exact example4_dataFusedEfficientEstimator_eq τ_int β_int β_tilde C hG hW hm_pos hn_pos

/-- **Example 2 causal ATE specialization (`\label{causal2}`, `EFusion.tex:641–651`)**:
instantiates `example4_empirical_dataFusedEfficientEstimator_eq` on `I = Unit`,
`𝒵 = 𝒲 × Bool × ℝ`, $\hat{\tau}_{\mathrm{eff}}^{\mathrm{int}} = \mathrm{internalAIPWEstimator}$,
and $\phi_{\mathrm{eff}} = \mathrm{ateEfficientInfluence}$. -/
theorem example4_causalATE_dataFusedEfficientEstimator_eq {𝒲 : Type*} {m n : ℕ}
    (p_hat μ₁_hat μ₀_hat : 𝒲 → ℝ) (V : 𝒲 × Bool × ℝ → J → ℝ)
    (sample : Fin n → 𝒲 × Bool × ℝ) (β_int β_tilde : EuclideanSpace ℝ J)
    (hG : IsUnit (empiricalGramMatrix V sample))
    (hW : IsUnit (empiricalOlsSandwich V (fun z ↦ z.2.2) β_int.ofLp sample))
    (hm : m ≠ 0) (hn : n ≠ 0) :
    let τ_int_val := internalAIPWEstimator p_hat μ₁_hat μ₀_hat sample
    let τ_int : EuclideanSpace ℝ Unit := toLp 2 (fun _ : Unit ↦ τ_int_val)
    let φ : 𝒲 × Bool × ℝ → Unit → ℝ :=
      fun z _ ↦ ateEfficientInfluence p_hat μ₁_hat μ₀_hat τ_int_val z
    let G := empiricalGramMatrix V sample
    let C := empiricalCrossResidualCov φ V (fun z ↦ z.2.2) β_int.ofLp sample
    let W := empiricalOlsSandwich V (fun z ↦ z.2.2) β_int.ofLp sample
    let S_τβ_hat := (n : ℝ)⁻¹ • ∑ k : Fin n,
      vecMulVec (φ (sample k)) (olsEfficientInfluenceVec G V (fun z ↦ z.2.2) β_int.ofLp (sample k))
    let S_ββ_hat := (n : ℝ)⁻¹ • ∑ k : Fin n,
      vecMulVec (olsEfficientInfluenceVec G V (fun z ↦ z.2.2) β_int.ofLp (sample k))
        (olsEfficientInfluenceVec G V (fun z ↦ z.2.2) β_int.ofLp (sample k))
    (dataFusedEfficientEstimator τ_int β_int β_tilde S_τβ_hat S_ββ_hat S_ββ_hat
        ((m : ℝ) / (n : ℝ))).ofLp () =
      τ_int_val - ((m : ℝ) / ((m : ℝ) + (n : ℝ))) *
        (((C * W⁻¹ * G).toEuclideanLin (β_int - β_tilde)).ofLp ()) := by
  intro τ_int_val τ_int φ G C W S_τβ_hat S_ββ_hat
  have h := congrArg (fun v : EuclideanSpace ℝ Unit ↦ v.ofLp ())
    (example4_empirical_dataFusedEfficientEstimator_eq τ_int β_int β_tilde φ V (fun z ↦ z.2.2)
      sample hG hW hm hn)
  simpa only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] using h

/-- **Example 2 (`\label{causal2}`, `EFusion.tex:641–651`, Formalization Note 3)**:
exhibits a 4-point causal ATE sample `(X, T, Y)` with 3-dimensional OLS regressor
$V = (1, X, T)^\T$, exact sample OLS solution $\hat{\beta}_{\mathrm{int}}$, positive-definite
sample Gram matrix $\hat{G}$ and OLS covariance matrices, showing that the literal scalar-$V^\T V$
display at `EFusion.tex:649` (`arXiv:2210.00200v7`) differs both as a gain matrix and as an
estimator from `dataFusedEfficientEstimator` (the outer-product $V V^\T$ formula) for every
$m > 0$. -/
theorem exists_example4_paperDisplay_ne_exact :
    let sample : Fin 4 → ℝ × Bool × ℝ :=
      ![(-1, true, 0), (1, false, 0), (-1, false, 2), (1, true, 2)]
    let V : ℝ × Bool × ℝ → Fin 3 → ℝ := fun z ↦ ![1, z.1, if z.2.1 then 1 else 0]
    let Y : ℝ × Bool × ℝ → ℝ := fun z ↦ z.2.2
    let p_hat : ℝ → ℝ := fun _ ↦ (2 : ℝ)⁻¹
    let μ₁_hat : ℝ → ℝ := id
    let μ₀_hat : ℝ → ℝ := fun x ↦ -x
    let τ_int_val := internalAIPWEstimator p_hat μ₁_hat μ₀_hat sample
    let τ_int : EuclideanSpace ℝ Unit := toLp 2 (fun _ : Unit ↦ τ_int_val)
    let β_int : EuclideanSpace ℝ (Fin 3) := toLp 2 ![1, 0, 0]
    let φ : ℝ × Bool × ℝ → Unit → ℝ :=
      fun z _ ↦ ateEfficientInfluence p_hat μ₁_hat μ₀_hat τ_int_val z
    let G := empiricalGramMatrix V sample
    let C := empiricalCrossResidualCov φ V Y β_int.ofLp sample
    let W := empiricalOlsSandwich V Y β_int.ofLp sample
    let w_lit := empiricalOlsLitScalarWeight V Y β_int.ofLp sample
    let S_τβ_hat := (4 : ℝ)⁻¹ • ∑ k : Fin 4,
      vecMulVec (φ (sample k)) (olsEfficientInfluenceVec G V Y β_int.ofLp (sample k))
    let S_ββ_hat := (4 : ℝ)⁻¹ • ∑ k : Fin 4,
      vecMulVec (olsEfficientInfluenceVec G V Y β_int.ofLp (sample k))
        (olsEfficientInfluenceVec G V Y β_int.ofLp (sample k))
    G.PosDef ∧ W.PosDef ∧ S_ββ_hat.PosDef ∧
      (∀ j : Fin 3, (4 : ℝ)⁻¹ * ∑ k : Fin 4,
        (Y (sample k) - V (sample k) ⬝ᵥ β_int.ofLp) * V (sample k) j = 0) ∧
      β_int.ofLp = G⁻¹ *ᵥ ((4 : ℝ)⁻¹ • ∑ k : Fin 4, Y (sample k) • V (sample k)) ∧
      w_lit ≠ 0 ∧ C * W⁻¹ * G ≠ w_lit⁻¹ • (C * G) ∧
      ∀ (m : ℕ), 0 < m →
        dataFusedEfficientEstimator τ_int β_int (0 : EuclideanSpace ℝ (Fin 3))
            S_τβ_hat S_ββ_hat S_ββ_hat ((m : ℝ) / (4 : ℝ)) ≠
          τ_int - ((m : ℝ) / ((m : ℝ) + (4 : ℝ))) •
            ((w_lit⁻¹ • (C * G)).toEuclideanLin (β_int - 0)) := by
  intro sample V Y p_hat μ₁_hat μ₀_hat τ_int_val τ_int β_int φ G C W w_lit S_τβ_hat S_ββ_hat
  have hG_eq : G = !![(1 : ℝ), 0, 1 / 2; 0, 1, 0; 1 / 2, 0, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, empiricalGramMatrix, sample, V, Fin.sum_univ_four] <;> norm_num
  have hW_eq : W = G := by
    have hr (k : Fin 4) : (Y (sample k) - V (sample k) ⬝ᵥ β_int.ofLp) ^ 2 = 1 := by
      fin_cases k <;> simp [sample, V, Y, β_int, dotProduct, Fin.sum_univ_three] <;> norm_num
    simp_rw [W, empiricalOlsSandwich, hr, one_smul]; rfl
  have hG_pd : G.PosDef := by
    rw [hG_eq, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2.1; exact h.2.2])
    have hsq : star x ⬝ᵥ (!![(1 : ℝ), 0, 1 / 2; 0, 1, 0; 1 / 2, 0, 1 / 2] *ᵥ x) =
        (x 0 + x 2 / 2) ^ 2 + x 1 ^ 2 + (x 2 / 2) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
    rw [hsq]
    rcases hx_ne with h0 | h1 | h2
    · by_cases h2' : x 2 = 0
      · have : 0 < (x 0 + x 2 / 2) ^ 2 := sq_pos_of_ne_zero (by simp [h0, h2'])
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 2 / 2)]
      · have : 0 < (x 2 / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero h2' two_ne_zero)
        nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 1)]
    · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
      nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 2 / 2)]
    · have : 0 < (x 2 / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero h2 two_ne_zero)
      nlinarith [sq_nonneg (x 0 + x 2 / 2), sq_nonneg (x 1)]
  have hW_pd : W.PosDef := hW_eq ▸ hG_pd
  have hG_unit : IsUnit G := (Matrix.isUnit_iff_isUnit_det G).mpr
    (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne')
  have hW_unit : IsUnit W := (Matrix.isUnit_iff_isUnit_det W).mpr
    (isUnit_iff_ne_zero.mpr hW_pd.det_pos.ne')
  have hS_ββ_eq : S_ββ_hat = G⁻¹ := by
    rw [show S_ββ_hat = G⁻¹ * W * G⁻¹ from
      empirical_vecMulVec_olsEfficientInfluenceVec_self (isSymm_empiricalGramMatrix V sample)
        V Y β_int.ofLp sample, hW_eq,
      Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'), Matrix.one_mul]
  have hS_ββ_pd : S_ββ_hat.PosDef := hS_ββ_eq ▸ hG_pd.inv
  have h_foc : ∀ j : Fin 3, (4 : ℝ)⁻¹ * ∑ k : Fin 4,
      (Y (sample k) - V (sample k) ⬝ᵥ β_int.ofLp) * V (sample k) j = 0 := fun j ↦ by
    fin_cases j <;>
      simp [sample, V, Y, β_int, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four] <;> norm_num
  have hβ_ols : β_int.ofLp = G⁻¹ *ᵥ ((4 : ℝ)⁻¹ • ∑ k : Fin 4, Y (sample k) • V (sample k)) := by
    have hmul : G *ᵥ β_int.ofLp = (4 : ℝ)⁻¹ • ∑ k : Fin 4, Y (sample k) • V (sample k) := by
      ext j
      have hj := h_foc j
      have h0 : ∑ k : Fin 4, (Y (sample k) - V (sample k) ⬝ᵥ β_int.ofLp) * V (sample k) j = 0 :=
        (mul_eq_zero.mp hj).resolve_left (by norm_num)
      have hsub : ∑ k : Fin 4, V (sample k) j * (V (sample k) ⬝ᵥ β_int.ofLp) =
          ∑ k : Fin 4, Y (sample k) * V (sample k) j := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, sub_eq_zero] at h0
        simpa only [mul_comm] using h0.symm
      calc
        (G *ᵥ β_int.ofLp) j = (4 : ℝ)⁻¹ * ∑ k : Fin 4, V (sample k) j *
            (V (sample k) ⬝ᵥ β_int.ofLp) := by
          simp only [G, empiricalGramMatrix, Matrix.mulVec, dotProduct, Matrix.smul_apply,
            Matrix.sum_apply, vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast; ring
        _ = (4 : ℝ)⁻¹ * ∑ k : Fin 4, Y (sample k) * V (sample k) j := congrArg ((4 : ℝ)⁻¹ * ·) hsub
        _ = ((4 : ℝ)⁻¹ • ∑ k : Fin 4, Y (sample k) • V (sample k)) j := by
          simp [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← hmul, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'), Matrix.one_mulVec]
  have hτ_val : τ_int_val = 0 := by
    simp [τ_int_val, internalAIPWEstimator_def, sample, trtInd_def, p_hat, μ₁_hat, μ₀_hat,
      Fin.sum_univ_four]
    norm_num
  have hC_eq : C = Matrix.of (fun (_ : Unit) ↦ ![(0 : ℝ), 2, 1]) := by
    ext i j; fin_cases i; fin_cases j <;>
      simp [C, empiricalCrossResidualCov, φ, hτ_val, ateEfficientInfluence_apply, sample, V, Y,
        β_int, trtInd_def, p_hat, μ₁_hat, μ₀_hat, dotProduct, Fin.sum_univ_three,
        Fin.sum_univ_four] <;> norm_num
  have hw_lit_eq : w_lit = 5 / 2 := by
    simp [w_lit, empiricalOlsLitScalarWeight, sample, V, Y, β_int, dotProduct, Fin.sum_univ_three,
      Fin.sum_univ_four]
    norm_num
  have hw_lit_ne : w_lit ≠ 0 := by rw [hw_lit_eq]; norm_num
  have hGain_true : C * W⁻¹ * G = C := by
    rw [hW_eq, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG_pd.det_pos.ne'), Matrix.mul_one]
  have hCG00 : (C * G) () 0 = 1 / 2 := by
    rw [hC_eq, hG_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hMat_ne : C * W⁻¹ * G ≠ w_lit⁻¹ • (C * G) := by
    intro heq
    have h00 := congrFun (congrFun heq ()) 0
    rw [hGain_true, Matrix.smul_apply, smul_eq_mul, hCG00, hw_lit_eq, hC_eq] at h00
    simp only [Matrix.of_apply, Matrix.cons_val_zero] at h00
    norm_num at h00
  refine ⟨hG_pd, hW_pd, hS_ββ_pd, h_foc, hβ_ols, hw_lit_ne, hMat_ne, fun m hm heq ↦ ?_⟩
  have h_est := example4_empirical_dataFusedEfficientEstimator_eq τ_int β_int
    (0 : EuclideanSpace ℝ (Fin 3)) φ V Y sample hG_unit hW_unit hm.ne' (by decide)
  have h_eq' : dataFusedEfficientEstimator τ_int β_int (0 : EuclideanSpace ℝ (Fin 3))
      S_τβ_hat S_ββ_hat S_ββ_hat ((m : ℝ) / (4 : ℝ)) =
      τ_int - ((m : ℝ) / ((m : ℝ) + (4 : ℝ))) •
        ((C * W⁻¹ * G).toEuclideanLin (β_int - 0)) := h_est
  rw [h_eq'] at heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ Unit ↦ v.ofLp ()) heq
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sub_right_inj, hGain_true] at hcoord
  have hmn : (m : ℝ) / ((m : ℝ) + 4) ≠ 0 := by positivity
  have hlin := mul_left_cancel₀ hmn hcoord
  have hL : ((C.toEuclideanLin) (β_int - 0)).ofLp () = 0 := by
    rw [hC_eq]; simp [Matrix.toLpLin_apply, β_int]
  have hR : (((w_lit⁻¹ • (C * G)).toEuclideanLin) (β_int - 0)).ofLp () =
      w_lit⁻¹ * ((C * G) () 0) := by
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, β_int, Fin.sum_univ_three]
  rw [hL, hR, hw_lit_eq, hCG00] at hlin
  norm_num at hlin
/-- **Example S3 (`\label{mean}`, `Supp-EFusion.tex:1176–1181`)**: semi-supervised data-fused
efficient estimator. -/
noncomputable def semiSupervisedEfficientEstimator (Y_bar X_bar α_hat β_tilde ρ : ℝ) : ℝ :=
  Y_bar - ρ / (1 + ρ) * α_hat * (X_bar - β_tilde)
/-- Definitional unfolding of `semiSupervisedEfficientEstimator`. -/
lemma semiSupervisedEfficientEstimator_def (Y_bar X_bar α_hat β_tilde ρ : ℝ) :
    semiSupervisedEfficientEstimator Y_bar X_bar α_hat β_tilde ρ = Y_bar - ρ / (1 + ρ) * α_hat *
    (X_bar - β_tilde) := by rfl
/-- **Example S3 reduction of `dataFusedEfficientEstimator` (`\label{mean}`,
`Supp-EFusion.tex:1176–1181`)**. -/
theorem dataFusedEfficientEstimator_unit_eq_semiSupervisedEfficientEstimator (τ_int β_int β_tilde
    : EuclideanSpace ℝ Unit) (S_τβ_hat S_ββ_hat S₁_hat : Matrix Unit Unit ℝ) (covXY_hat varX_hat ρ
    : ℝ) (h_τβ : S_τβ_hat () () = covXY_hat) (h_ββ : S_ββ_hat () () = varX_hat) (h_S₁ : S₁_hat ()
    () = varX_hat) (hvarX : varX_hat ≠ 0) (hρ : 0 < ρ) : (dataFusedEfficientEstimator τ_int β_int
    β_tilde S_τβ_hat S_ββ_hat S₁_hat ρ).ofLp () = semiSupervisedEfficientEstimator (τ_int.ofLp ())
    (β_int.ofLp ()) (covXY_hat / varX_hat) (β_tilde.ofLp ()) ρ := by
  have hinv := matrix_unit_add_smul_inv_apply S₁_hat S_ββ_hat varX_hat varX_hat ρ h_S₁ h_ββ
  simp only [dataFusedEfficientEstimator_apply, fusionGainMatrix_apply,
    semiSupervisedEfficientEstimator_def, Fintype.sum_unique, PUnit.default_eq_unit, h_τβ, hinv]
  have h_denom : ρ⁻¹ * varX_hat + varX_hat ≠ 0 :=
    add_one_mul ρ⁻¹ varX_hat ▸ mul_ne_zero (by positivity) hvarX
  field_simp [hvarX, hρ.ne', (by positivity : 1 + ρ ≠ 0), h_denom]
/-- Asymptotic variance of the semi-supervised efficient estimator in Example S3
(`\label{mean}`, `Supp-EFusion.tex:1176–1181`). -/
noncomputable def semiSupervisedEfficientVar (varY varX covXY ρ : ℝ) : ℝ :=
  varY - ρ / (1 + ρ) * covXY ^ 2 * varX⁻¹
/-- Definitional unfolding of `semiSupervisedEfficientVar`. -/
lemma semiSupervisedEfficientVar_def (varY varX covXY ρ : ℝ) : semiSupervisedEfficientVar varY
    varX covXY ρ = varY - ρ / (1 + ρ) * covXY ^ 2 * varX⁻¹ := by rfl
/-- Specialization of `dataFusedEfficiencyBound` to `semiSupervisedEfficientVar` in Example S3
(`\label{mean}`, `Supp-EFusion.tex:1176–1181`). -/
theorem dataFusedEfficiencyBound_unit_eq_semiSupervisedEfficientVar (S_ττ S_τβ S_ββ S₁ : Matrix
    Unit Unit ℝ) (varY varX covXY ρ : ℝ) (h_ττ : S_ττ () () = varY) (h_τβ : S_τβ () () = covXY)
    (h_ββ : S_ββ () () = varX) (h_S₁ : S₁ () () = varX) (hvarX : varX ≠ 0) (hρ : 0 < ρ) :
    dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ () () = semiSupervisedEfficientVar varY varX
    covXY ρ := by
  have hinv := matrix_unit_add_smul_inv_apply S₁ S_ββ varX varX ρ h_S₁ h_ββ
  simp only [dataFusedEfficiencyBound_apply, semiSupervisedEfficientVar_def, Matrix.mul_apply,
    Matrix.transpose_apply, Fintype.sum_unique, h_ττ, h_τβ, hinv]
  have h_denom : ρ⁻¹ * varX + varX ≠ 0 :=
    add_one_mul ρ⁻¹ varX ▸ mul_ne_zero (by positivity) hvarX
  field_simp [hvarX, hρ.ne', (by positivity : 1 + ρ ≠ 0), h_denom]
/-- In Example S3, `semiSupervisedEfficientVar` is at most the internal-only
variance `varY`. -/
theorem semiSupervisedEfficientVar_le_varY {varY varX covXY : ℝ} (hvarX : 0 < varX) (hρ : 0 < ρ) :
    semiSupervisedEfficientVar varY varX covXY ρ ≤ varY := by
  rw [semiSupervisedEfficientVar_def, sub_le_self_iff]; positivity
/-- Exact variance reduction of Example S3 (`\label{mean}`, `Supp-EFusion.tex:1176–1181`,
`semiSupervisedEfficientVar`) over Example S2 (`\label{semisupervised}`,
`Supp-EFusion.tex:1152–1162`). -/
theorem semiSupervisedPlugInVar_sub_semiSupervisedEfficientVar_eq (varY varX covXY : ℝ) (hρ : 0 <
    ρ) : semiSupervisedPlugInVar varY varX covXY ρ - semiSupervisedEfficientVar varY varX covXY ρ
    = (ρ * (1 + ρ))⁻¹ * covXY ^ 2 * varX⁻¹ := by
  rw [semiSupervisedPlugInVar_def, semiSupervisedEfficientVar_def]
  field_simp [hρ.ne', (by positivity : 1 + ρ ≠ 0)]; ring
end Examples4And5
end Papers.arxiv_2210_00200
