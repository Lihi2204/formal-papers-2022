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

public import Papers.arxiv_2210_00200.ConvolutionTheorem

import PaperLib.Probability.CentralLimitTheorem.MultivariateDelta
import TauCeti.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Topology.Instances.Matrix

/-!
# Section 3.2: Semiparametric Data-Fused Efficiency Bound (`arXiv:2210.00200v7`)

Formalizes Theorem 2 (`\label{efficiency theorem}`, `EFusion.tex` lines 453–460), comparative
Loewner properties of `dataFusedEfficiencyBound`, and external efficient summary specialization.
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 2. Theorem 2: Semiparametric Data-Fused Efficiency Bound and Comparative Properties -/
section EfficiencyBoundTheorem
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵] [Fintype J] [DecidableEq J]
variable {𝒫₀ : Set (Measure 𝒵)} {τ : Measure 𝒵 → EuclideanSpace ℝ I} {P₀ : Measure 𝒵}
  {φ : I → Lp ℝ 2 P₀} {η_eff : J → Lp ℝ 2 P₀} {S_ββ S₁ : Matrix J J ℝ} {ρ : ℝ}
/-- Quadratic completion-of-squares decomposition of `dataFusedRALCov` (Theorems 1 & 2). -/
theorem dataFusedRALCov_eq_efficiencyBound_add [Fintype I] [IsProbabilityMeasure P₀]
    (hφ : IsGradientAt 𝒫₀ τ P₀ φ) (hη_tan : ∀ j, η_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) (ξ : Matrix I J ℝ) :
    let φ_eff := canonicalGradient 𝒫₀ τ P₀
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
    dataFusedRALCov P₀ φ η_eff S₁ ρ ξ =
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
          (l2CovMatrix P₀ η_eff) S₁ ρ +
        l2CovMatrix P₀ (φ - φ_eff) + (ξ - M) * (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff) * (ξ - M)ᵀ := by
  intro φ_eff M
  have horth : ∀ i₁ i₂, ⟪φ_eff i₁, (φ - φ_eff) i₂⟫_ℝ = 0 := fun i₁ i₂ ↦
    Submodule.inner_right_of_mem_orthogonal
      ((IsPathwiseDifferentiableAt.isCanonicalGradientAt_canonicalGradient ⟨_, hφ.2⟩).1 i₁)
      (hφ.sub_canonicalGradient_mem_orthogonal i₂)
  have hpyth := l2CovMatrix_add_of_inner_eq_zero P₀ horth; rw [add_sub_cancel] at hpyth
  have hinner_eq : l2InnerMatrix P₀ φ η_eff = l2InnerMatrix P₀ φ_eff η_eff :=
    IsGradientAt.l2InnerMatrix_eq_canonicalGradient hφ hη_tan
  have hinner_tr : l2InnerMatrix P₀ η_eff φ = (l2InnerMatrix P₀ φ_eff η_eff)ᵀ := by
    rw [← l2InnerMatrix_transpose, hinner_eq]
  have hcomb : ξ * l2CovMatrix P₀ η_eff * ξᵀ + ρ⁻¹ • (ξ * S₁ * ξᵀ) =
      ξ * (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff) * ξᵀ := by
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, add_comm]
  calc dataFusedRALCov P₀ φ η_eff S₁ ρ ξ
    _ = l2CovMatrix P₀ φ_eff + l2CovMatrix P₀ (φ - φ_eff) +
          (ξ * (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff) * ξᵀ -
            ξ * (l2InnerMatrix P₀ φ_eff η_eff)ᵀ - l2InnerMatrix P₀ φ_eff η_eff * ξᵀ) := by
        rw [dataFusedRALCov_def, hpyth, hinner_eq, hinner_tr, ← hcomb]; abel
    _ = dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
            (l2CovMatrix P₀ η_eff) S₁ ρ + l2CovMatrix P₀ (φ - φ_eff) +
          (ξ - M) * (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff) * (ξ - M)ᵀ := by
        rw [completion_of_squares_fusionGainMatrix _ hD ξ, dataFusedEfficiencyBound_def]; abel
/-- Theorem 2 (`\label{efficiency theorem}`, `EFusion.tex:453–460`):
`dataFusedRALCov - B` is PSD. -/
theorem posSemidef_dataFusedRALCov_sub_efficiencyBound [Fintype I] [IsProbabilityMeasure P₀]
    (hφ : IsGradientAt 𝒫₀ τ P₀ φ) (hη_tan : ∀ j, η_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) (ξ : Matrix I J ℝ) :
    (dataFusedRALCov P₀ φ η_eff S₁ ρ ξ -
      dataFusedEfficiencyBound (l2CovMatrix P₀ (canonicalGradient 𝒫₀ τ P₀))
        (l2InnerMatrix P₀ (canonicalGradient 𝒫₀ τ P₀) η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ).PosSemidef := by
  rw [dataFusedRALCov_eq_efficiencyBound_add hφ hη_tan hD ξ, add_assoc, add_sub_cancel_left]
  exact (posSemidef_l2CovMatrix P₀ _).add (posSemidef_mul_mul_transpose hD.posSemidef _)
omit [DecidableEq J] in
private lemma quad_diag_eq_dotProduct_mulVec (X : Matrix I J ℝ) (D : Matrix J J ℝ)
    (i : I) : (X * D * Xᵀ) i i = star (X i) ⬝ᵥ D.mulVec (X i) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, star_trivial,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
omit [DecidableEq J] in
private lemma eq_zero_of_quad_diag_eq_zero {X : Matrix I J ℝ} {D : Matrix J J ℝ}
    (hD : D.PosDef) (h : ∀ i, (X * D * Xᵀ) i i = 0) : X = 0 := by
  classical ext i j
  have hrow : X i = 0 := by
    by_contra hne
    linarith [h i, quad_diag_eq_dotProduct_mulVec X D i,
      (Matrix.posDef_iff_dotProduct_mulVec.mp hD).2 hne]
  exact congrFun hrow j
/-- Theorem 2 attainment characterization: `dataFusedRALCov = B ↔ φ = φ_eff ∧ ξ = M`. -/
theorem dataFusedRALCov_eq_efficiencyBound_iff [Fintype I] [IsProbabilityMeasure P₀]
    (hφ : IsGradientAt 𝒫₀ τ P₀ φ) (hη_tan : ∀ j, η_eff j ∈ semiparametricTangentSpace 𝒫₀ P₀)
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) (ξ : Matrix I J ℝ) :
    let φ_eff := canonicalGradient 𝒫₀ τ P₀
    let M := fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ
    dataFusedRALCov P₀ φ η_eff S₁ ρ ξ =
        dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
          (l2CovMatrix P₀ η_eff) S₁ ρ ↔ φ = φ_eff ∧ ξ = M := by
  intro φ_eff M
  rw [dataFusedRALCov_eq_efficiencyBound_add hφ hη_tan hD ξ, add_assoc, add_eq_left]
  refine ⟨fun hsum ↦ ?_, fun ⟨hφ_eq, hξ_eq⟩ ↦ by
    rw [hφ_eq, hξ_eq, sub_self, sub_self, (l2CovMatrix_eq_zero_iff P₀ 0).mpr rfl,
      Matrix.zero_mul, Matrix.zero_mul, add_zero]⟩
  set A₁ := l2CovMatrix P₀ (φ - φ_eff); set D := ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff
  set A₂ := (ξ - M) * D * (ξ - M)ᵀ
  have hA₁_diag (i : I) : 0 ≤ A₁ i i := by dsimp [A₁]; exact real_inner_self_nonneg
  have hA₂_diag (i : I) : 0 ≤ A₂ i i := by
    dsimp only [A₂]; rw [quad_diag_eq_dotProduct_mulVec]
    exact hD.posSemidef.dotProduct_mulVec_nonneg _
  have hsum_i (i : I) : A₁ i i + A₂ i i = 0 := by
    simpa only [Matrix.add_apply, Matrix.zero_apply] using congrFun (congrFun hsum i) i
  refine ⟨?_, sub_eq_zero.mp (eq_zero_of_quad_diag_eq_zero hD fun i ↦ by
    linarith [hA₁_diag i, hA₂_diag i, hsum_i i])⟩
  ext i : 1; rw [← sub_eq_zero, ← @inner_self_eq_zero ℝ]
  have hA₁_zero : A₁ i i = 0 := by linarith [hA₁_diag i, hA₂_diag i, hsum_i i]
  simpa only [A₁, l2CovMatrix_apply, Pi.sub_apply] using hA₁_zero
/-- Positive semidefiniteness of `dataFusedEfficiencyBound` when $S_1$ is PSD and $\rho > 0$. -/
theorem posSemidef_dataFusedEfficiencyBound [Finite I] (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀)
    (η_eff : J → Lp ℝ 2 P₀) (hS₁ : S₁.PosSemidef) (hρ : 0 < ρ)
    (hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef) :
    (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
      (l2CovMatrix P₀ η_eff) S₁ ρ).PosSemidef := by
  rw [← dataFusedRALCov_fusionGainMatrix_eq P₀ φ_eff η_eff hD]
  exact posSemidef_dataFusedRALCov P₀ φ_eff η_eff hS₁ hρ _
/-- Block Schur-complement positive semidefiniteness of `dataFusedEfficiencyBound`. -/
theorem posSemidef_dataFusedEfficiencyBound_of_fromBlocks {S_ττ : Matrix I I ℝ}
    {S_τβ : Matrix I J ℝ} (hblock : (fromBlocks S_ττ S_τβ S_τβᵀ (ρ⁻¹ • S₁ + S_ββ)).PosSemidef)
    (hD : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    (dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ).PosSemidef := by
  rw [dataFusedEfficiencyBound_def]
  refine hblock.schur_complement₂₂ hD.posSemidef.inv.isHermitian ?_
  rw [Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hD.det_pos.ne'), Matrix.mul_one]
/-- Comparative Property 1 (Internal bound dominance): $B \preceq S_{\tau\tau}$. -/
theorem posSemidef_internal_sub_dataFusedEfficiencyBound (S_ττ : Matrix I I ℝ)
    (S_τβ : Matrix I J ℝ) (hD : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    (S_ττ - dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ).PosSemidef := by
  rw [dataFusedEfficiencyBound_def, sub_sub_cancel, ← parametricCramerRaoBound_def]
  exact posSemidef_parametricCramerRaoBound S_τβ hD
private theorem quad_inv_sub_quad_inv_eq (S_τβ : Matrix I J ℝ) {D_a D_b : Matrix J J ℝ}
    (hDa : D_a.PosDef) (hDb : D_b.PosDef) : S_τβ * D_a⁻¹ * S_τβᵀ - S_τβ * D_b⁻¹ * S_τβᵀ =
      (S_τβ * D_b⁻¹ - S_τβ * D_a⁻¹) * D_a * (S_τβ * D_b⁻¹ - S_τβ * D_a⁻¹)ᵀ +
        (S_τβ * D_b⁻¹) * (D_b - D_a) * (S_τβ * D_b⁻¹)ᵀ := by
  have hDa_l : D_a⁻¹ * D_a = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDa.det_pos.ne')
  have hDa_r : D_a * D_a⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hDa.det_pos.ne')
  have hDb_l : D_b⁻¹ * D_b = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hDb.det_pos.ne')
  have hDa_s : (D_a⁻¹)ᵀ = D_a⁻¹ := Matrix.isHermitian_iff_isSymm.mp hDa.posSemidef.inv.isHermitian
  have hDb_s : (D_b⁻¹)ᵀ = D_b⁻¹ := Matrix.isHermitian_iff_isSymm.mp hDb.posSemidef.inv.isHermitian
  simp only [Matrix.transpose_sub, Matrix.transpose_mul, hDa_s, hDb_s, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc D_a⁻¹ D_a, ← Matrix.mul_assoc D_a D_a⁻¹,
    ← Matrix.mul_assoc D_b⁻¹ D_b, hDa_l, hDa_r, hDb_l, Matrix.one_mul]; abel
private theorem posSemidef_quad_inv_sub_quad_inv [Finite I] (S_τβ : Matrix I J ℝ)
    {D_a D_b : Matrix J J ℝ} (hDa : D_a.PosDef) (hDb : D_b.PosDef)
    (hdiff : (D_b - D_a).PosSemidef) :
    (S_τβ * D_a⁻¹ * S_τβᵀ - S_τβ * D_b⁻¹ * S_τβᵀ).PosSemidef := by
  rw [quad_inv_sub_quad_inv_eq S_τβ hDa hDb]
  exact (posSemidef_mul_mul_transpose hDa.posSemidef _).add (posSemidef_mul_mul_transpose hdiff _)
/-- Comparative Property 2 (Known-$\beta$ lower bound, `EFusion.tex:464–465`):
$B \succeq B_{\mathrm{known}}$. -/
theorem posSemidef_dataFusedEfficiencyBound_sub_knownBeta [Finite I] (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (hβ : (l2CovMatrix P₀ η_eff).PosDef)
    (hS₁ : S₁.PosSemidef) (hρ : 0 < ρ) :
    (dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ - knownBetaEfficiencyBound P₀ φ_eff η_eff).PosSemidef := by
  have hρS₁ : (ρ⁻¹ • S₁).PosSemidef := hS₁.smul (inv_nonneg.mpr hρ.le)
  have hD : (ρ⁻¹ • S₁ + l2CovMatrix P₀ η_eff).PosDef := by
    rw [add_comm]; exact hβ.add_posSemidef hρS₁
  rw [dataFusedEfficiencyBound_def, knownBetaEfficiencyBound_def, sub_sub_sub_cancel_left]
  exact posSemidef_quad_inv_sub_quad_inv _ hβ hD (by simpa only [add_sub_cancel_right] using hρS₁)
/-- Comparative Property 3 ($\rho \to +\infty$ limit, `EFusion.tex:464–465`):
$B \to B_{\mathrm{known}}$. -/
theorem tendsto_dataFusedEfficiencyBound_atTop (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    (S₁ : Matrix J J ℝ) (hβ : S_ββ.PosDef) :
    Tendsto (fun ρ : ℝ ↦ dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ) atTop
      (𝓝 (S_ττ - S_τβ * S_ββ⁻¹ * S_τβᵀ)) := by
  have hD_lim : Tendsto (fun ρ : ℝ ↦ ρ⁻¹ • S₁ + S_ββ) atTop (𝓝 ((0 : ℝ) • S₁ + S_ββ)) :=
    (tendsto_inv_atTop_zero.smul_const S₁).add tendsto_const_nhds
  rw [zero_smul, zero_add] at hD_lim
  have hinv_lim : Tendsto (fun ρ : ℝ ↦ (ρ⁻¹ • S₁ + S_ββ)⁻¹) atTop (𝓝 S_ββ⁻¹) :=
    (continuousAt_id.matrix_inv hβ.det_pos.ne').tendsto.comp hD_lim
  have hΦ : Continuous (fun A : Matrix J J ℝ ↦ S_ττ - S_τβ * A * S_τβᵀ) :=
    continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  exact (hΦ.tendsto S_ββ⁻¹).comp hinv_lim
private lemma inv_eq_of_mul_eq_one {A B : Matrix J J ℝ} (h : A * B = 1) : A⁻¹ = B := by
  have hu : IsUnit A.det := IsUnit.of_mul_eq_one _ (by rw [← Matrix.det_mul, h, Matrix.det_one])
  rw [← Matrix.mul_one A⁻¹, ← h, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
/-- Comparative Property 4 ($\rho \to 0^+$ limit): $B \to S_{\tau\tau}$. -/
theorem tendsto_dataFusedEfficiencyBound_nhdsGT_zero (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    (S_ββ : Matrix J J ℝ) (hS₁ : S₁.PosDef) :
    Tendsto (fun ρ : ℝ ↦ dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ) (𝓝[>] 0) (𝓝 S_ττ) := by
  have h0 : Tendsto (fun ρ : ℝ ↦ ρ) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds fun ⦃_⦄ a ↦ a
  have hA_lim : Tendsto (fun ρ : ℝ ↦ S₁ + ρ • S_ββ) (𝓝[>] 0) (𝓝 (S₁ + (0 : ℝ) • S_ββ)) :=
    tendsto_const_nhds.add (h0.smul_const S_ββ)
  rw [zero_smul, add_zero] at hA_lim
  have hAinv_lim : Tendsto (fun ρ : ℝ ↦ (S₁ + ρ • S_ββ)⁻¹) (𝓝[>] 0) (𝓝 S₁⁻¹) :=
    (continuousAt_id.matrix_inv hS₁.det_pos.ne').tendsto.comp hA_lim
  have hprod_lim := h0.smul hAinv_lim; rw [zero_smul] at hprod_lim
  have hev : (fun ρ : ℝ ↦ (ρ⁻¹ • S₁ + S_ββ)⁻¹) =ᶠ[𝓝[>] 0]
      fun ρ : ℝ ↦ ρ • (S₁ + ρ • S_ββ)⁻¹ := by
    have hdet_ev : ∀ᶠ ρ : ℝ in 𝓝[>] 0, (S₁ + ρ • S_ββ).det ≠ 0 :=
      (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hA_lim |>.eventually_ne
        hS₁.det_pos.ne'
    filter_upwards [self_mem_nhdsWithin, hdet_ev] with ρ hρ hdet
    have hρ_ne : ρ ≠ 0 := (mem_Ioi.mp hρ).ne'
    have hfactor : ρ⁻¹ • S₁ + S_ββ = ρ⁻¹ • (S₁ + ρ • S_ββ) := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hρ_ne, one_smul]
    refine inv_eq_of_mul_eq_one ?_
    rw [hfactor, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hρ_ne, one_smul,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
  have hΦ : Continuous (fun A : Matrix J J ℝ ↦ S_ττ - S_τβ * A * S_τβᵀ) :=
    continuous_const.sub ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)
  have hsub_lim := (hΦ.tendsto (0 : Matrix J J ℝ)).comp (hprod_lim.congr' hev.symm)
  rw [Matrix.mul_zero, Matrix.zero_mul, sub_zero] at hsub_lim; exact hsub_lim
/-- Comparative Property 5a (Monotonicity of $B$ in $\Sigma_1$, `EFusion.tex:466–467`). -/
theorem posSemidef_dataFusedEfficiencyBound_mono_extCov [Finite I] (S_ττ : Matrix I I ℝ)
    (S_τβ : Matrix I J ℝ) {S₁_a S₁_b : Matrix J J ℝ} (hρ : 0 < ρ)
    (hDa : (ρ⁻¹ • S₁_a + S_ββ).PosDef) (hdiff : (S₁_b - S₁_a).PosSemidef) :
    (dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁_b ρ -
      dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁_a ρ).PosSemidef := by
  have hρ_diff : (ρ⁻¹ • (S₁_b - S₁_a)).PosSemidef := hdiff.smul (inv_nonneg.mpr hρ.le)
  have hDb_eq : ρ⁻¹ • S₁_b + S_ββ = (ρ⁻¹ • S₁_a + S_ββ) + ρ⁻¹ • (S₁_b - S₁_a) := by
    rw [smul_sub]; abel
  have hDb : (ρ⁻¹ • S₁_b + S_ββ).PosDef := by rw [hDb_eq]; exact hDa.add_posSemidef hρ_diff
  rw [dataFusedEfficiencyBound_def, dataFusedEfficiencyBound_def, sub_sub_sub_cancel_left]
  refine posSemidef_quad_inv_sub_quad_inv S_τβ hDa hDb ?_
  rw [hDb_eq, add_sub_cancel_left]; exact hρ_diff
/-- Comparative Property 5b (Antitonicity of $B$ in $\rho$, `EFusion.tex:466–467`). -/
theorem posSemidef_dataFusedEfficiencyBound_anti_rho [Finite I] (S_ττ : Matrix I I ℝ)
    (S_τβ : Matrix I J ℝ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ ≤ ρ₂) (hS₁ : S₁.PosSemidef)
    (hD₂ : (ρ₂⁻¹ • S₁ + S_ββ).PosDef) :
    (dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ₁ -
      dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ₂).PosSemidef := by
  have hdiff_psd : ((ρ₁⁻¹ - ρ₂⁻¹) • S₁).PosSemidef :=
    hS₁.smul (sub_nonneg.mpr (inv_anti₀ hρ₁ hρ₁₂))
  have hD₁_eq : ρ₁⁻¹ • S₁ + S_ββ = (ρ₂⁻¹ • S₁ + S_ββ) + (ρ₁⁻¹ - ρ₂⁻¹) • S₁ := by
    rw [sub_smul]; abel
  have hD₁ : (ρ₁⁻¹ • S₁ + S_ββ).PosDef := by rw [hD₁_eq]; exact hD₂.add_posSemidef hdiff_psd
  rw [dataFusedEfficiencyBound_def, dataFusedEfficiencyBound_def, sub_sub_sub_cancel_left]
  refine posSemidef_quad_inv_sub_quad_inv S_τβ hD₂ hD₁ ?_
  rw [hD₁_eq, add_sub_cancel_left]; exact hdiff_psd
/-- Comparative Property 6 (Zero efficiency gain criterion, `EFusion.tex:492–494`):
$B = S_{\tau\tau} \iff S_{\tau\beta} = 0$. -/
theorem dataFusedEfficiencyBound_eq_internal_iff (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    (hD : (ρ⁻¹ • S₁ + S_ββ).PosDef) :
    dataFusedEfficiencyBound S_ττ S_τβ S_ββ S₁ ρ = S_ττ ↔ S_τβ = 0 := by
  rw [dataFusedEfficiencyBound_def, sub_eq_self]
  exact ⟨fun hzero ↦ eq_zero_of_quad_diag_eq_zero hD.inv fun i ↦ congrFun (congrFun hzero i) i,
    fun h0 ↦ by rw [h0, Matrix.zero_mul, Matrix.zero_mul]⟩
end EfficiencyBoundTheorem

/-! ### 3. External Efficient Summary Specialization of Theorem 2 -/
section ExternalEfficientSpecialCase
variable {𝒵 I J : Type*} [MeasurableSpace 𝒵] [Fintype J] [DecidableEq J]
private theorem inv_inv_smul_add_self_eq {S_ββ : Matrix J J ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hβ : S_ββ.PosDef) : (ρ⁻¹ • S_ββ + S_ββ)⁻¹ = (ρ / (1 + ρ)) • S_ββ⁻¹ := by
  have hρ_ne : ρ ≠ 0 := hρ.ne'; have h1ρ_ne : 1 + ρ ≠ 0 := by linarith
  have hfactor : ρ⁻¹ • S_ββ + S_ββ = ((1 + ρ) / ρ) • S_ββ := by
    nth_rw 2 [← one_smul ℝ S_ββ]; rw [← add_smul]; congr 1; field_simp [hρ_ne]
  refine inv_eq_of_mul_eq_one ?_
  rw [hfactor, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  have hsc : ρ / (1 + ρ) * ((1 + ρ) / ρ) = 1 := by field_simp [hρ_ne, h1ρ_ne]
  rw [hsc, one_smul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hβ.det_pos.ne')]
/-- Algebraic corollary of Theorem 2 (`\label{efficiency theorem}`, `EFusion.tex:453–460`):
fusion gain simplification when $\Sigma_1 = E(\eta_{\mathrm{e}}\eta_{\mathrm{e}}^\T)$ (used in
Example S1 and Theorem 3). -/
theorem fusionGainMatrix_self_eq (S_τβ : Matrix I J ℝ) {S_ββ : Matrix J J ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hβ : S_ββ.PosDef) :
    fusionGainMatrix S_τβ S_ββ S_ββ ρ = (ρ / (1 + ρ)) • (S_τβ * S_ββ⁻¹) := by
  rw [fusionGainMatrix_def, inv_inv_smul_add_self_eq hρ hβ, Matrix.mul_smul]
/-- Algebraic corollary of Theorem 2 (`\label{efficiency theorem}`, `EFusion.tex:453–460`):
efficiency bound specialization when $\Sigma_1 = E(\eta_{\mathrm{e}}\eta_{\mathrm{e}}^\T)$ (used
in Example S1 and Theorem 3). -/
theorem dataFusedEfficiencyBound_self_eq (S_ττ : Matrix I I ℝ) (S_τβ : Matrix I J ℝ)
    {S_ββ : Matrix J J ℝ} {ρ : ℝ} (hρ : 0 < ρ) (hβ : S_ββ.PosDef) :
    dataFusedEfficiencyBound S_ττ S_τβ S_ββ S_ββ ρ =
      S_ττ - (ρ / (1 + ρ)) • (S_τβ * S_ββ⁻¹ * S_τβᵀ) := by
  rw [dataFusedEfficiencyBound_def, inv_inv_smul_add_self_eq hρ hβ,
    Matrix.mul_smul, Matrix.smul_mul]
/-- Algebraic corollary of Theorem 2 (`\label{efficiency theorem}`, `EFusion.tex:453–460`):
convex-combination decomposition when $\Sigma_1 = E(\eta_{\mathrm{e}}\eta_{\mathrm{e}}^\T)$ (used
in Example S1 and Theorem 3). -/
theorem dataFusedEfficiencyBound_self_eq_convex_combination (P₀ : Measure 𝒵)
    (φ_eff : I → Lp ℝ 2 P₀) {η_eff : J → Lp ℝ 2 P₀} {ρ : ℝ} (hρ : 0 < ρ)
    (hβ : (l2CovMatrix P₀ η_eff).PosDef) :
    dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) (l2CovMatrix P₀ η_eff) ρ = (1 / (1 + ρ)) • l2CovMatrix P₀ φ_eff +
        (ρ / (1 + ρ)) • knownBetaEfficiencyBound P₀ φ_eff η_eff := by
  have h1ρ_ne : 1 + ρ ≠ 0 := by linarith
  have hsum : (1 / (1 + ρ) + ρ / (1 + ρ) : ℝ) = 1 := by field_simp [h1ρ_ne]
  rw [dataFusedEfficiencyBound_self_eq _ _ hρ hβ, knownBetaEfficiencyBound_def,
    smul_sub, ← add_sub_assoc, ← add_smul, hsum, one_smul]
end ExternalEfficientSpecialCase


end Papers.arxiv_2210_00200
