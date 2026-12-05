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

public import PaperLib.Statistics.Semiparametric.InfluenceFunction.Basic
public import Papers.arxiv_2210_00200.EfficiencyBound

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Section 3.2 Examples & GLM Proposition (`arXiv:2210.00200v7`)

Formalizes Supplementary Example S1 (`\label{linear example}`, `Supp-EFusion.tex` lines
1038–1120: linear regression with marginal GWAS summary statistics, $L^2(P_0)$ link theorems,
display counterexamples, and WLS heteroscedastic efficiency gain witness) and Proposition 2
(`\label{glm}`, `EFusion.tex` lines 500–505: generalized linear model nested working model,
including the concrete canonical-link $L^2(P_0)$ link).
-/

public section
open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2210_00200

/-! ### 4. Supplement Example S1: Linear Regression with Marginal GWAS Summary Statistics -/
section Example3LinearGWAS
variable (S_X S_Xε S_η : Matrix (Fin 2) (Fin 2) ℝ) (σ κ ρ v₁ v₂ v_η₁ : ℝ)
/-- General cross-covariance matrix $E(\phi_{\mathrm{eff}}\eta_{\mathrm{eff}}^\T)$ in
Supplement Example S1 (`\label{linear example}`, `Supp-EFusion.tex:1038–1100`). -/
noncomputable def example3CrossCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  S_X⁻¹ * S_Xε * Matrix.diagonal ![v₁⁻¹, v₂⁻¹]
/-- Definitional unfolding of `example3CrossCovMatrix`. -/
lemma example3CrossCovMatrix_def :
    example3CrossCovMatrix S_X S_Xε v₁ v₂ = S_X⁻¹ * S_Xε * Matrix.diagonal ![v₁⁻¹, v₂⁻¹] := by rfl
/-- Homoscedastic cross-covariance simplification in Supplement Example S1
(`\label{linear example}`, `Supp-EFusion.tex:1038–1100`). -/
theorem example3CrossCovMatrix_homoscedastic_eq {S_X : Matrix (Fin 2) (Fin 2) ℝ}
    (hS_X : IsUnit S_X.det) (σ v₁ v₂ : ℝ) :
    example3CrossCovMatrix S_X (σ ^ 2 • S_X) v₁ v₂ = σ ^ 2 • Matrix.diagonal ![v₁⁻¹, v₂⁻¹] := by
  rw [example3CrossCovMatrix_def, Matrix.mul_smul, Matrix.nonsing_inv_mul _ hS_X,
    Matrix.smul_mul, Matrix.one_mul]
/-- The joint data-fused efficiency bound in Supplement Example S1
(`\label{linear example}`, `Supp-EFusion.tex:1038–1100`). -/
noncomputable def example3JointBound : Matrix (Fin 2) (Fin 2) ℝ :=
  σ ^ 2 • S_X⁻¹ - (ρ * σ ^ 4 / (1 + ρ)) •
    (Matrix.diagonal ![v₁⁻¹, v₂⁻¹] * S_η⁻¹ * Matrix.diagonal ![v₁⁻¹, v₂⁻¹])
/-- Definitional unfolding of `example3JointBound`. -/
lemma example3JointBound_def :
    example3JointBound S_X S_η σ ρ v₁ v₂ = σ ^ 2 • S_X⁻¹ - (ρ * σ ^ 4 / (1 + ρ)) •
      (Matrix.diagonal ![v₁⁻¹, v₂⁻¹] * S_η⁻¹ * Matrix.diagonal ![v₁⁻¹, v₂⁻¹]) := by rfl
/-- Derivation of the joint data-fused efficiency bound in Supplement Example S1
(`\label{linear example}`, `Supp-EFusion.tex:1038–1100`). -/
theorem dataFusedEfficiencyBound_example3Joint_eq {S_X S_η : Matrix (Fin 2) (Fin 2) ℝ}
    (hS_X : IsUnit S_X.det) (hS_η : S_η.PosDef) {ρ : ℝ} (hρ : 0 < ρ) (σ v₁ v₂ : ℝ) :
    dataFusedEfficiencyBound (σ ^ 2 • S_X⁻¹)
        (example3CrossCovMatrix S_X (σ ^ 2 • S_X) v₁ v₂) S_η S_η ρ =
      example3JointBound S_X S_η σ ρ v₁ v₂ := by
  rw [dataFusedEfficiencyBound_self_eq _ _ hρ hS_η,
    example3CrossCovMatrix_homoscedastic_eq hS_X, example3JointBound_def]
  simp only [Matrix.transpose_smul, Matrix.diagonal_transpose, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul]; congr 2; ring
/-- Unit-variance two-covariate correlation matrix $E(XX^\T)$ in Supplement Example S1
(`Supp-EFusion.tex:1038–1100`). -/
def example3CovMatrix : Matrix (Fin 2) (Fin 2) ℝ := !![1, κ; κ, 1]
/-- Definitional unfolding of `example3CovMatrix`. -/
lemma example3CovMatrix_def : example3CovMatrix κ = !![1, κ; κ, 1] := by rfl
/-- Determinant of `example3CovMatrix κ` equals $1 - \kappa^2$. -/
@[simp, grind =] theorem det_example3CovMatrix : (example3CovMatrix κ).det = 1 - κ ^ 2 := by
  rw [example3CovMatrix_def, Matrix.det_fin_two_of]; ring
/-- Exact inverse formula for `example3CovMatrix κ`. -/
theorem inv_example3CovMatrix : (example3CovMatrix κ)⁻¹ =
    !![1 / (1 - κ ^ 2), -κ / (1 - κ ^ 2); -κ / (1 - κ ^ 2), 1 / (1 - κ ^ 2)] := by
  rw [example3CovMatrix_def, Matrix.inv_def, Matrix.det_fin_two_of, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul,
      div_eq_inv_mul] <;> ring
/-- Exact single-summary efficiency bound in Supplement Example S1 (repaired version of
Formalization Note 2 display at `Supp-EFusion.tex:1052–1060, 1086–1093`). -/
noncomputable def example3SingleSummaryBound : Matrix (Fin 2) (Fin 2) ℝ :=
  σ ^ 2 • !![1 / (1 - κ ^ 2), -κ / (1 - κ ^ 2); -κ / (1 - κ ^ 2), 1 / (1 - κ ^ 2)] -
    (ρ / (1 + ρ)) • !![σ ^ 4 / v_η₁, 0; 0, 0]
/-- Definitional unfolding of `example3SingleSummaryBound`. -/
lemma example3SingleSummaryBound_def : example3SingleSummaryBound σ κ ρ v_η₁ =
    σ ^ 2 • !![1 / (1 - κ ^ 2), -κ / (1 - κ ^ 2); -κ / (1 - κ ^ 2), 1 / (1 - κ ^ 2)] -
      (ρ / (1 + ρ)) • !![σ ^ 4 / v_η₁, 0; 0, 0] := by rfl
/-- The paper's displayed matrix in Supplement Example S1
(`Supp-EFusion.tex:1052–1060, 1086–1093`) with $-\kappa$ on off-diagonals. -/
noncomputable def example3PaperDisplayBound : Matrix (Fin 2) (Fin 2) ℝ :=
  σ ^ 2 • !![1 / (1 - κ ^ 2), -κ; -κ, 1 / (1 - κ ^ 2)] - (ρ / (1 + ρ)) • !![σ ^ 4 / v_η₁, 0; 0, 0]
/-- Definitional unfolding of `example3PaperDisplayBound`. -/
lemma example3PaperDisplayBound_def : example3PaperDisplayBound σ κ ρ v_η₁ =
    σ ^ 2 • !![1 / (1 - κ ^ 2), -κ; -κ, 1 / (1 - κ ^ 2)] -
      (ρ / (1 + ρ)) • !![σ ^ 4 / v_η₁, 0; 0, 0] := by rfl
private lemma posDef_singleton_matrix {v : ℝ} (hv : 0 < v) :
    (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i; fin_cases j; rfl, fun x hx ↦ ?_⟩
  have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Fin.default_eq_zero,
    Matrix.of_apply, Matrix.cons_val_zero, star_trivial]; nlinarith [sq_pos_of_ne_zero hx0, hv]
private lemma inv_singleton_matrix_apply (v : ℝ) :
    (Matrix.of ![![v]] : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ 0 0 = v⁻¹ := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.det_fin_one, Matrix.adjugate_fin_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_zero,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, Ring.inverse_eq_inv]
/-- Derivation of the single-summary efficiency bound in Supplement Example S1
(`\label{linear example}`, `Supp-EFusion.tex:1038–1100`). -/
theorem dataFusedEfficiencyBound_example3Single_eq {ρ v_η₁ : ℝ}
    (hρ : 0 < ρ) (hv : 0 < v_η₁) (σ κ : ℝ) :
    dataFusedEfficiencyBound (σ ^ 2 • (example3CovMatrix κ)⁻¹)
        (Matrix.of ![![σ ^ 2], ![0]] : Matrix (Fin 2) (Fin 1) ℝ)
        (Matrix.of ![![v_η₁]] : Matrix (Fin 1) (Fin 1) ℝ)
        (Matrix.of ![![v_η₁]] : Matrix (Fin 1) (Fin 1) ℝ) ρ =
      example3SingleSummaryBound σ κ ρ v_η₁ := by
  rw [dataFusedEfficiencyBound_self_eq _ _ hρ (posDef_singleton_matrix hv), inv_example3CovMatrix κ,
    example3SingleSummaryBound_def]
  congr 2; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_unique, Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, inv_singleton_matrix_apply,
      div_eq_inv_mul] <;> ring
/-- Zero efficiency gain for $\tau_2$ from $\tilde{\beta}_1$ under homoscedasticity in
Supplement Example S1 (`Supp-EFusion.tex:1038–1100`). -/
theorem example3SingleSummaryBound_tau2_eq_internal :
    example3SingleSummaryBound σ κ ρ v_η₁ 1 1 = σ ^ 2 / (1 - κ ^ 2) := by
  simp [example3SingleSummaryBound_def, div_eq_mul_inv]
private lemma neg_kappa_ne_div {κ : ℝ} (hκ0 : κ ≠ 0) (hκ1 : κ ^ 2 ≠ 1) :
    -κ ≠ -κ / (1 - κ ^ 2) := by
  intro hκ_eq
  have hmul : -κ = -κ * (1 - κ ^ 2) := (div_eq_iff (sub_ne_zero.mpr hκ1.symm)).mp hκ_eq.symm
  have hκ3 : κ * κ ^ 2 = 0 := by linarith
  exact hκ0 ((mul_eq_zero.mp hκ3).elim id sq_eq_zero_iff.mp)
/-- Formalization Note 2 counterexample 1 for Supplement Example S1
(`Supp-EFusion.tex:1052–1060, 1086–1093`): displayed matrix $\ne$ exact bound. -/
theorem example3PaperDisplayBound_ne_exact {σ κ : ℝ} (hσ : σ ≠ 0) (hκ0 : κ ≠ 0)
    (hκ1 : κ ^ 2 ≠ 1) (ρ v_η₁ : ℝ) :
    example3PaperDisplayBound σ κ ρ v_η₁ ≠ example3SingleSummaryBound σ κ ρ v_η₁ := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [example3PaperDisplayBound_def, example3SingleSummaryBound_def,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, sub_zero] at h01
  exact neg_kappa_ne_div hκ0 hκ1 (mul_left_cancel₀ (pow_ne_zero 2 hσ) h01)
/-- Formalization Note 2 counterexample 2 for Supplement Example S1
(`Supp-EFusion.tex:1052–1060, 1086–1093`): displayed matrix $\ne E(XX^\T)^{-1}$. -/
theorem example3PaperDisplayFirstTerm_mul_covMatrix_ne_one {κ : ℝ}
    (hκ0 : κ ≠ 0) (hκ1 : κ ^ 2 ≠ 1) :
    (!![1 / (1 - κ ^ 2), -κ; -κ, 1 / (1 - κ ^ 2)] : Matrix (Fin 2) (Fin 2) ℝ) *
      example3CovMatrix κ ≠ 1 := by
  intro heq
  have h01 := congrFun (congrFun heq 0) 1
  simp only [example3CovMatrix_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Matrix.one_apply_ne Fin.zero_ne_one] at h01
  exact neg_kappa_ne_div hκ0 hκ1 (by rw [neg_div, div_eq_inv_mul, ← one_div]; linarith)
/-- Entry $(1,0)$ of WLS cross-covariance `[E(X V⁻¹ Xᵀ)]⁻¹ E(X Xᵀ)` (`Supp-EFusion.tex:1098`). -/
theorem example3WLSCrossCov_apply_one_zero (W : Matrix (Fin 2) (Fin 2) ℝ) (κ : ℝ) :
    example3CrossCovMatrix W (example3CovMatrix κ) 1 1 1 0 = (W 0 0 * κ - W 1 0) / W.det := by
  rw [example3CrossCovMatrix_def, example3CovMatrix_def, Matrix.inv_def, Matrix.adjugate_fin_two,
    Ring.inverse_eq_inv]
  simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_inv_mul]; ring
/-- Heteroscedastic WLS efficiency gain for $\tau_2$ in Example S1 (`Supp-EFusion.tex:1063,1098`):
with $W = E\{X V^{-1}(X) X^\T\} \succ 0$ and $W_{10} \ne W_{00} \kappa$, $\tilde{\beta}_1$
strictly reduces the efficiency bound for $\tau_2$. -/
theorem pos_tau2_efficiencyGain_of_heteroscedastic {κ ρ v_η₁ : ℝ} (hρ : 0 < ρ) (hv : 0 < v_η₁)
    (S_ττ W : Matrix (Fin 2) (Fin 2) ℝ) (hW : W.PosDef) (h_het : W 1 0 ≠ W 0 0 * κ) :
    let c₁₁ := example3CrossCovMatrix W (example3CovMatrix κ) 1 1 0 0
    let c₂₁ := example3CrossCovMatrix W (example3CovMatrix κ) 1 1 1 0
    0 < (S_ττ - dataFusedEfficiencyBound S_ττ (Matrix.of ![![c₁₁], ![c₂₁]])
      (Matrix.of ![![v_η₁]]) (Matrix.of ![![v_η₁]]) ρ) 1 1 := by
  intro c₁₁ c₂₁
  have hc₂₁ : c₂₁ ≠ 0 := by
    rw [show c₂₁ = (W 0 0 * κ - W 1 0) / W.det from example3WLSCrossCov_apply_one_zero W κ]
    exact div_ne_zero (sub_ne_zero.mpr h_het.symm) hW.det_pos.ne'
  rw [dataFusedEfficiencyBound_self_eq _ _ hρ (posDef_singleton_matrix hv), sub_sub_cancel]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_unique,
    Fin.default_eq_zero, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    inv_singleton_matrix_apply, smul_eq_mul]
  exact mul_pos (div_pos hρ (by linarith)) (by
    rw [show c₂₁ * v_η₁⁻¹ * c₂₁ = c₂₁ ^ 2 * v_η₁⁻¹ by ring]
    exact mul_pos (sq_pos_of_ne_zero hc₂₁) (inv_pos.mpr hv))
/-- Four-point Rademacher WLS witness for Example S1 (`Supp-EFusion.tex:1063,1098`). -/
theorem exists_heteroscedastic_tau2_efficiencyGain_witness :
    let X₁ : Fin 4 → ℝ := ![1, 1, -1, -1]; let X₂ : Fin 4 → ℝ := ![1, -1, 1, -1]
    let V : Fin 4 → ℝ := ![2, 1, 1, 2]
    let W : Matrix (Fin 2) (Fin 2) ℝ :=
      !![(4 : ℝ)⁻¹ * ∑ k, (V k)⁻¹ * X₁ k ^ 2, (4 : ℝ)⁻¹ * ∑ k, (V k)⁻¹ * X₁ k * X₂ k;
         (4 : ℝ)⁻¹ * ∑ k, (V k)⁻¹ * X₂ k * X₁ k, (4 : ℝ)⁻¹ * ∑ k, (V k)⁻¹ * X₂ k ^ 2]
    (4 : ℝ)⁻¹ * (∑ k : Fin 4, X₁ k) = 0 ∧ (4 : ℝ)⁻¹ * (∑ k : Fin 4, X₂ k) = 0 ∧
      (4 : ℝ)⁻¹ * (∑ k : Fin 4, X₁ k ^ 2) = 1 ∧ (4 : ℝ)⁻¹ * (∑ k : Fin 4, X₂ k ^ 2) = 1 ∧
      (4 : ℝ)⁻¹ * (∑ k : Fin 4, X₁ k * X₂ k) = 0 ∧ W.PosDef ∧
      example3CrossCovMatrix W (example3CovMatrix 0) 1 1 1 0 = 1 / 2 ∧
      ∀ {ρ v_η₁ : ℝ}, 0 < ρ → 0 < v_η₁ → ∀ S_ττ : Matrix (Fin 2) (Fin 2) ℝ,
        let c₁₁ := example3CrossCovMatrix W (example3CovMatrix 0) 1 1 0 0
        let c₂₁ := example3CrossCovMatrix W (example3CovMatrix 0) 1 1 1 0
        0 < (S_ττ - dataFusedEfficiencyBound S_ττ (Matrix.of ![![c₁₁], ![c₂₁]])
          (Matrix.of ![![v_η₁]]) (Matrix.of ![![v_η₁]]) ρ) 1 1 := by
  intro X₁ X₂ V W
  have hW : W = !![(3 : ℝ) / 4, -1 / 4; -1 / 4, 3 / 4] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [W, X₁, X₂, V, Fin.sum_univ_four] <;> norm_num
  have hW_pd : W.PosDef := by
    rw [hW, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, fun x hx ↦ ?_⟩
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra h; push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> [exact h.1; exact h.2])
    rcases this with h0 | h1
    · nlinarith [sq_nonneg (x 0 - x 1), sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
    · nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 0), sq_pos_of_ne_zero h1]
  have h10 : W 1 0 = -1 / 4 := by rw [hW]; simp
  refine ⟨by simp [X₁, Fin.sum_univ_four], by simp [X₂, Fin.sum_univ_four],
    by simp [X₁, Fin.sum_univ_four]; norm_num, by simp [X₂, Fin.sum_univ_four]; norm_num,
    by simp [X₁, X₂, Fin.sum_univ_four], hW_pd,
    by rw [example3WLSCrossCov_apply_one_zero W 0, hW, Matrix.det_fin_two_of]; norm_num,
    fun {ρ v_η₁} hρ hv S_ττ ↦ pos_tau2_efficiencyGain_of_heteroscedastic hρ hv S_ττ W hW_pd
      (by rw [h10, mul_zero]; norm_num)⟩

private lemma example3_holderTriple : ENNReal.HolderTriple 4 4 2 :=
  (ENNReal.holderTriple_coe_iff (p := 4) (q := 4) (r := 2) (by norm_num)).mpr
    ⟨by norm_num, by norm_num, by norm_num⟩

private lemma example3_coord_measurable {𝒵 : Type*} (X₁ X₂ : 𝒵 → ℝ) (r : Fin 2) :
    Measurable[MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] (![X₁, X₂] r) := by
  fin_cases r <;> [exact measurable_fst.comp (comap_measurable _);
    exact measurable_snd.comp (comap_measurable _)]

private lemma example3_l2_inner_mul {𝒵 : Type*} [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {f g : 𝒵 → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ⟪hf.toLp f, hg.toLp g⟫_ℝ = ∫ z, f z * g z ∂P := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
  rw [h1, h2, RCLike.inner_apply, conj_trivial]; ring

private lemma example3_integral_mul_eps_eq_zero {𝒵 : Type*} {m₀ : MeasurableSpace 𝒵}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {X₁ X₂ Y : 𝒵 → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lp : MemLp X₁ 4 P₀) (hX₂_lp : MemLp X₂ 4 P₀) (hY_lp : MemLp Y 4 P₀) (τ₁ τ₂ : ℝ)
    (hε_cm : P₀[fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z) |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0) {g : 𝒵 → ℝ}
    (hg_meas : StronglyMeasurable[MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] g)
    (hint : Integrable (fun z ↦ g z * (Y z - (τ₁ * X₁ z + τ₂ * X₂ z))) P₀) :
    ∫ z, g z * (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) ∂P₀ = 0 := by
  have hm_X : MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance ≤ m₀ :=
    (hX₁_meas.prodMk hX₂_meas).comap_le
  have hε_lp4 : MemLp (fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) 4 P₀ :=
    hY_lp.sub ((hX₁_lp.const_smul τ₁).add (hX₂_lp.const_smul τ₂))
  have hce : P₀[fun z ↦ g z * (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hg_meas hint
      (hε_lp4.integrable (by norm_num))).trans ?_
    filter_upwards [hε_cm] with z hz; simp only [Pi.mul_apply, Pi.zero_apply, hz, mul_zero]
  rw [← integral_condExp hm_X, integral_congr_ae hce]; simp only [Pi.zero_apply, integral_zero]

private lemma example3_integral_mul_eps_sq_eq {𝒵 : Type*} {m₀ : MeasurableSpace 𝒵}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {X₁ X₂ Y : 𝒵 → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lp : MemLp X₁ 4 P₀) (hX₂_lp : MemLp X₂ 4 P₀) (hY_lp : MemLp Y 4 P₀) (τ₁ τ₂ σ : ℝ)
    (hε_cv : P₀[fun z ↦ (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) ^ 2 |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] fun _ ↦ σ ^ 2)
    (k j : Fin 2) :
    let X : Fin 2 → 𝒵 → ℝ := ![X₁, X₂]
    let ε : 𝒵 → ℝ := fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z)
    ∫ z, (X k z * ε z) * (X j z * ε z) ∂P₀ = σ ^ 2 * ∫ z, X k z * X j z ∂P₀ := by
  intro X ε
  have hm_X : MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance ≤ m₀ :=
    (hX₁_meas.prodMk hX₂_meas).comap_le
  have : ENNReal.HolderTriple 4 4 2 := example3_holderTriple
  have hX_lp (r : Fin 2) : MemLp (X r) 4 P₀ := by fin_cases r <;> assumption
  have hε_lp4 : MemLp ε 4 P₀ := hY_lp.sub ((hX₁_lp.const_smul τ₁).add (hX₂_lp.const_smul τ₂))
  have hε2_lp2 : MemLp (fun z ↦ ε z ^ 2) 2 P₀ := by simpa only [sq] using hε_lp4.fun_mul hε_lp4
  have hXX_lp2 : MemLp (fun z ↦ X k z * X j z) 2 P₀ := (hX_lp k).fun_mul (hX_lp j)
  have hint_prod : Integrable (fun z ↦ (X k z * X j z) * ε z ^ 2) P₀ :=
    hXX_lp2.integrable_mul hε2_lp2
  have hce : P₀[fun z ↦ (X k z * X j z) * ε z ^ 2 |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀]
      fun z ↦ (X k z * X j z) * σ ^ 2 := by
    refine (condExp_mul_of_stronglyMeasurable_left
      ((example3_coord_measurable X₁ X₂ k).mul
        (example3_coord_measurable X₁ X₂ j)).stronglyMeasurable hint_prod
      (hε2_lp2.integrable one_le_two)).trans ?_
    filter_upwards [hε_cv] with z hz; dsimp only [X, ε]; simp only [Pi.mul_apply, hz]
  have heq : (fun z ↦ (X k z * ε z) * (X j z * ε z)) = fun z ↦ (X k z * X j z) * ε z ^ 2 :=
    funext fun z ↦ by ring
  rw [heq, ← integral_condExp hm_X, integral_congr_ae hce, integral_mul_const, mul_comm]

private lemma example3_integral_phi_eta_eq {𝒵 : Type*} {m₀ : MeasurableSpace 𝒵}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {X₁ X₂ Y : 𝒵 → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lp : MemLp X₁ 4 P₀) (hX₂_lp : MemLp X₂ 4 P₀) (hY_lp : MemLp Y 4 P₀)
    (τ₁ τ₂ σ : ℝ) (β : Fin 2 → ℝ)
    (hε_cm : P₀[fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z) |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0)
    (hε_cv : P₀[fun z ↦ (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) ^ 2 |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] fun _ ↦ σ ^ 2)
    (k j : Fin 2) :
    let X : Fin 2 → 𝒵 → ℝ := ![X₁, X₂]
    let ε : 𝒵 → ℝ := fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z)
    ∫ z, (X k z * ε z) * (X j z * (Y z - β j * X j z)) ∂P₀ = σ ^ 2 * ∫ z, X k z * X j z ∂P₀ := by
  intro X ε
  have : ENNReal.HolderTriple 4 4 2 := example3_holderTriple
  have hX_mX := example3_coord_measurable X₁ X₂
  have hX_lp (r : Fin 2) : MemLp (X r) 4 P₀ := by fin_cases r <;> assumption
  have hε_lp4 : MemLp ε 4 P₀ := hY_lp.sub ((hX₁_lp.const_smul τ₁).add (hX₂_lp.const_smul τ₂))
  let diff : 𝒵 → ℝ := fun z ↦ τ₁ * X₁ z + τ₂ * X₂ z - β j * X j z
  have hdiff_mX :
      Measurable[MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] diff :=
    ((measurable_const.mul (hX_mX 0)).add (measurable_const.mul (hX_mX 1))).sub
      (measurable_const.mul (hX_mX j))
  have hdiff_lp4 : MemLp diff 4 P₀ :=
    ((hX₁_lp.const_smul τ₁).add (hX₂_lp.const_smul τ₂)).sub ((hX_lp j).const_smul (β j))
  have h1a : MemLp (fun z ↦ X k z * X j z) 2 P₀ := (hX_lp k).fun_mul (hX_lp j)
  have h1b : MemLp (fun z ↦ diff z * ε z) 2 P₀ := hdiff_lp4.fun_mul hε_lp4
  have h1_int : Integrable (fun z ↦ (X k z * X j z * diff z) * ε z) P₀ := by
    rw [show (fun z ↦ (X k z * X j z * diff z) * ε z) =
      fun z ↦ (X k z * X j z) * (diff z * ε z) from funext fun z ↦ by ring]
    exact h1a.integrable_mul h1b
  have h2a : MemLp (fun z ↦ X k z * ε z) 2 P₀ := (hX_lp k).fun_mul hε_lp4
  have h2b : MemLp (fun z ↦ X j z * ε z) 2 P₀ := (hX_lp j).fun_mul hε_lp4
  have h2_int : Integrable (fun z ↦ (X k z * ε z) * (X j z * ε z)) P₀ := h2a.integrable_mul h2b
  have hsplit : (fun z ↦ (X k z * ε z) * (X j z * (Y z - β j * X j z))) =
      fun z ↦ (X k z * X j z * diff z) * ε z + (X k z * ε z) * (X j z * ε z) :=
    funext fun z ↦ by dsimp only [ε, diff]; ring
  have hzero : ∫ z, (X k z * X j z * diff z) * ε z ∂P₀ = 0 :=
    example3_integral_mul_eps_eq_zero hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ hε_cm
      (((hX_mX k).mul (hX_mX j)).mul hdiff_mX).stronglyMeasurable h1_int
  rw [hsplit, integral_add h1_int h2_int, hzero, zero_add]
  exact example3_integral_mul_eps_sq_eq hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ σ hε_cv k j

private lemma example3_l2CovMatrix_phi_eq {𝒵 : Type*} {m₀ : MeasurableSpace 𝒵}
    {P₀ : Measure 𝒵} [IsProbabilityMeasure P₀] {X₁ X₂ Y : 𝒵 → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lp : MemLp X₁ 4 P₀) (hX₂_lp : MemLp X₂ 4 P₀) (hY_lp : MemLp Y 4 P₀)
    (τ₁ τ₂ σ : ℝ)
    (hε_cv : P₀[fun z ↦ (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) ^ 2 |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] fun _ ↦ σ ^ 2)
    (hφ_lp : ∀ k : Fin 2, MemLp (fun z ↦ ![X₁, X₂] k z * (Y z - (τ₁ * X₁ z + τ₂ * X₂ z))) 2 P₀)
    (hS_X : IsUnit (Matrix.of fun j k : Fin 2 ↦ ∫ z, ![X₁, X₂] j z * ![X₁, X₂] k z ∂P₀).det) :
    let X : Fin 2 → 𝒵 → ℝ := ![X₁, X₂]
    let S_X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ ∫ z, X j z * X k z ∂P₀
    l2CovMatrix P₀ (fun i ↦ ∑ k : Fin 2, S_X⁻¹ i k • (hφ_lp k).toLp _) = σ ^ 2 • S_X⁻¹ := by
  intro X S_X
  have hS_X_symm : S_Xᵀ = S_X := by
    ext i j; simp only [S_X, Matrix.transpose_apply, Matrix.of_apply, mul_comm]
  have hS_X_inv_mul : S_X⁻¹ * S_X = 1 := Matrix.nonsing_inv_mul _ hS_X
  have hS_X_inv_symm : (S_X⁻¹)ᵀ = S_X⁻¹ := by
    refine (Matrix.inv_eq_right_inv (A := S_X) (B := (S_X⁻¹)ᵀ) ?_).symm
    calc S_X * (S_X⁻¹)ᵀ = S_Xᵀ * (S_X⁻¹)ᵀ := by rw [hS_X_symm]
      _ = (S_X⁻¹ * S_X)ᵀ := (Matrix.transpose_mul _ _).symm
      _ = 1 := by rw [hS_X_inv_mul, Matrix.transpose_one]
  ext i₁ i₂; rw [l2CovMatrix_apply, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have h_ip (k₁ k₂ : Fin 2) : ⟪(hφ_lp k₁).toLp _, (hφ_lp k₂).toLp _⟫_ℝ = σ ^ 2 * S_X k₁ k₂ := by
    rw [example3_l2_inner_mul (hφ_lp k₁) (hφ_lp k₂)]
    exact example3_integral_mul_eps_sq_eq hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ σ hε_cv k₁ k₂
  simp_rw [h_ip]
  have hmul :
      ∑ k₁ : Fin 2, ∑ k₂ : Fin 2, S_X⁻¹ i₂ k₂ * (S_X⁻¹ i₁ k₁ * (σ ^ 2 * S_X k₁ k₂)) =
        σ ^ 2 * (S_X⁻¹ * S_X * S_X⁻¹) i₁ i₂ := by
    have h_entry (k₂ : Fin 2) : S_X⁻¹ i₂ k₂ = S_X⁻¹ k₂ i₂ := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun hS_X_inv_symm k₂) i₂
    simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]; conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k₂ _ ↦ Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [h_entry k₂]; ring
  rw [hmul, hS_X_inv_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]

/-- Concrete $L^2(P_0)$ link for Supplement Example S1 (`\label{linear example}`,
`Supp-EFusion.tex:1038–1100`): from concrete $L^4(P_0)$ random variables $(X_1, X_2, Y)$ with
mean-zero covariates, conditional error mean $\mathbb{E}[\varepsilon \mid X_1, X_2] = 0$, and
conditional homoscedastic variance $\mathbb{E}[\varepsilon^2 \mid X_1, X_2] = \sigma^2$, the
$L^2(P_0)$ influence vectors $\phi_{\mathrm{eff}} = S_X^{-1} X \varepsilon$ and
$\eta_{\mathrm{eff},j} = v_j^{-1} X_j (Y - \beta_j X_j)$ yield `l2CovMatrix`,
`l2InnerMatrix`, and `dataFusedEfficiencyBound = example3JointBound`. -/
theorem dataFusedEfficiencyBound_example3_l2_eq {𝒵 : Type*} {m₀ : MeasurableSpace 𝒵}
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] {X₁ X₂ Y : 𝒵 → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lp : MemLp X₁ 4 P₀) (hX₂_lp : MemLp X₂ 4 P₀) (hY_lp : MemLp Y 4 P₀)
    (τ₁ τ₂ σ ρ : ℝ) (β : Fin 2 → ℝ)
    (hX₁_mean : ∫ z, X₁ z ∂P₀ = 0) (hX₂_mean : ∫ z, X₂ z ∂P₀ = 0)
    (h_marg : ∀ j : Fin 2, ∫ z, ![X₁, X₂] j z * (Y z - β j * ![X₁, X₂] j z) ∂P₀ = 0)
    (hε_condMean : P₀[fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z) |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0)
    (hε_condVar : P₀[fun z ↦ (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) ^ 2 |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] fun _ ↦ σ ^ 2)
    (hS_X : IsUnit (Matrix.of fun j k : Fin 2 ↦ ∫ z, ![X₁, X₂] j z * ![X₁, X₂] k z ∂P₀).det)
    (hρ : 0 < ρ) :
    let X : Fin 2 → 𝒵 → ℝ := ![X₁, X₂]
    let S_X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ ∫ z, X j z * X k z ∂P₀
    let ε : 𝒵 → ℝ := fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z)
    let hφ_lp : ∀ k : Fin 2, MemLp (fun z ↦ X k z * ε z) 2 P₀ := fun k ↦ by
      have : ENNReal.HolderTriple 4 4 2 := example3_holderTriple
      have hX : MemLp (X k) 4 P₀ := by fin_cases k <;> assumption
      exact hX.fun_mul (hY_lp.sub ((hX₁_lp.const_smul τ₁).add (hX₂_lp.const_smul τ₂)))
    let hη_lp : ∀ j : Fin 2, MemLp (fun z ↦ X j z * (Y z - β j * X j z)) 2 P₀ := fun j ↦ by
      have : ENNReal.HolderTriple 4 4 2 := example3_holderTriple
      have hX : MemLp (X j) 4 P₀ := by fin_cases j <;> assumption
      exact hX.fun_mul (hY_lp.sub (hX.const_smul (β j)))
    let φ_eff_vec : Fin 2 → Lp ℝ 2 P₀ := fun i ↦ ∑ k : Fin 2, S_X⁻¹ i k • (hφ_lp k).toLp _
    let η_eff_vec : Fin 2 → Lp ℝ 2 P₀ := fun j ↦ (S_X j j)⁻¹ • (hη_lp j).toLp _
    let S_η := l2CovMatrix P₀ η_eff_vec
    S_η.PosDef →
      (0 < S_X 0 0 ∧ 0 < S_X 1 1) ∧ (∀ j k, cov[X j, X k; P₀] = S_X j k) ∧
      (∀ i, φ_eff_vec i ∈ zeroMeanL2 P₀) ∧ (∀ j, η_eff_vec j ∈ zeroMeanL2 P₀) ∧
      l2CovMatrix P₀ φ_eff_vec = σ ^ 2 • S_X⁻¹ ∧
      l2InnerMatrix P₀ φ_eff_vec η_eff_vec =
        example3CrossCovMatrix S_X (σ ^ 2 • S_X) (S_X 0 0) (S_X 1 1) ∧
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff_vec)
          (l2InnerMatrix P₀ φ_eff_vec η_eff_vec) S_η S_η ρ =
        example3JointBound S_X S_η σ ρ (S_X 0 0) (S_X 1 1) := by
  intro X S_X ε hφ_lp hη_lp φ_eff_vec η_eff_vec S_η hS_η
  have hX_lp2 (r : Fin 2) : MemLp (X r) 2 P₀ := by
    fin_cases r <;> [exact hX₁_lp.mono_exponent (by norm_num);
      exact hX₂_lp.mono_exponent (by norm_num)]
  have hX_mean (r : Fin 2) : ∫ z, X r z ∂P₀ = 0 := by fin_cases r <;> assumption
  have hpos_v : 0 < S_X 0 0 ∧ 0 < S_X 1 1 := by
    have hv_pos (j : Fin 2) : 0 < S_X j j := by
      have hne : S_X j j ≠ 0 := fun h0 ↦ by
        have hη0 : η_eff_vec j = 0 := by
          dsimp only [η_eff_vec]; rw [h0, _root_.inv_zero, zero_smul]
        have hd : S_η j j = 0 := by simp [S_η, l2CovMatrix_apply, hη0]
        have h1 : (Pi.single j (1 : ℝ) : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
          have := congrFun h j; simp at this
        have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hS_η).2 h1
        simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.single_apply, ite_mul, one_mul,
          zero_mul, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', hd] at hpos
        exact lt_irrefl 0 hpos
      exact lt_of_le_of_ne (integral_nonneg fun z ↦ mul_self_nonneg (X j z)) hne.symm
    exact ⟨hv_pos 0, hv_pos 1⟩
  have hcov_X (j k : Fin 2) : cov[X j, X k; P₀] = S_X j k := by
    rw [covariance_eq_sub (hX_lp2 j) (hX_lp2 k), hX_mean j, hX_mean k, mul_zero, sub_zero]; rfl
  have hφ_zm (i : Fin 2) : φ_eff_vec i ∈ zeroMeanL2 P₀ := by
    refine Submodule.sum_mem _ fun k _ ↦ (zeroMeanL2 P₀).smul_mem _ ?_
    rw [mem_zeroMeanL2_iff, integral_congr_ae (hφ_lp k).coeFn_toLp]
    exact example3_integral_mul_eps_eq_zero hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂
      hε_condMean (example3_coord_measurable X₁ X₂ k).stronglyMeasurable
      ((hφ_lp k).integrable one_le_two)
  have hη_zm (j : Fin 2) : η_eff_vec j ∈ zeroMeanL2 P₀ := by
    refine (zeroMeanL2 P₀).smul_mem _ ?_
    rw [mem_zeroMeanL2_iff, integral_congr_ae (hη_lp j).coeFn_toLp]; exact h_marg j
  have hcov_φ : l2CovMatrix P₀ φ_eff_vec = σ ^ 2 • S_X⁻¹ :=
    example3_l2CovMatrix_phi_eq hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ σ hε_condVar hφ_lp
      hS_X
  have hinner_φη : l2InnerMatrix P₀ φ_eff_vec η_eff_vec =
      example3CrossCovMatrix S_X (σ ^ 2 • S_X) (S_X 0 0) (S_X 1 1) := by
    rw [example3CrossCovMatrix_homoscedastic_eq hS_X]; ext i j
    rw [l2InnerMatrix_apply, sum_inner, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
    have h_ip (k : Fin 2) : ⟪(hφ_lp k).toLp _, (hη_lp j).toLp _⟫_ℝ = σ ^ 2 * S_X k j := by
      rw [example3_l2_inner_mul (hφ_lp k) (hη_lp j)]
      exact example3_integral_phi_eta_eq hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ σ β
        hε_condMean hε_condVar k j
    simp only [η_eff_vec, inner_smul_left, inner_smul_right, RCLike.conj_to_real, h_ip]
    have hsum : ∑ k : Fin 2, (S_X j j)⁻¹ * (S_X⁻¹ i k * (σ ^ 2 * S_X k j)) =
        σ ^ 2 * (S_X j j)⁻¹ * (S_X⁻¹ * S_X) i j := by
      simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, Matrix.nonsing_inv_mul _ hS_X]
    fin_cases i <;> fin_cases j <;> simp
  have hbound : dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff_vec)
        (l2InnerMatrix P₀ φ_eff_vec η_eff_vec) S_η S_η ρ =
      example3JointBound S_X S_η σ ρ (S_X 0 0) (S_X 1 1) := by
    rw [hcov_φ, hinner_φη]
    exact dataFusedEfficiencyBound_example3Joint_eq hS_X hS_η hρ σ (S_X 0 0) (S_X 1 1)
  exact ⟨hpos_v, hcov_X, hφ_zm, hη_zm, hcov_φ, hinner_φη, hbound⟩

/-- Concrete $L^2(P_0)$ single-summary link for Supplement Example S1 (`\label{linear example}`,
`Supp-EFusion.tex:1038–1100`): when $X_1, X_2$ have mean zero, unit variance, and correlation
$\kappa$ with $\kappa^2 \ne 1$, and only the marginal summary estimator $\tilde{\beta}_1$ is
observed, the data-fused efficiency bound equals `example3SingleSummaryBound`. -/
theorem dataFusedEfficiencyBound_example3_single_l2_eq {𝒵 : Type*} {m₀ : MeasurableSpace 𝒵}
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] {X₁ X₂ Y : 𝒵 → ℝ}
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hX₁_lp : MemLp X₁ 4 P₀) (hX₂_lp : MemLp X₂ 4 P₀) (hY_lp : MemLp Y 4 P₀)
    (τ₁ τ₂ σ κ ρ β₁ : ℝ)
    (hX₁_mean : ∫ z, X₁ z ∂P₀ = 0) (hX₂_mean : ∫ z, X₂ z ∂P₀ = 0)
    (hX₁_var : Var[X₁; P₀] = 1) (hX₂_var : Var[X₂; P₀] = 1)
    (hX_cov : cov[X₁, X₂; P₀] = κ) (hκ1 : κ ^ 2 ≠ 1)
    (h_marg₁ : ∫ z, X₁ z * (Y z - β₁ * X₁ z) ∂P₀ = 0)
    (hε_condMean : P₀[fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z) |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0)
    (hε_condVar : P₀[fun z ↦ (Y z - (τ₁ * X₁ z + τ₂ * X₂ z)) ^ 2 |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] fun _ ↦ σ ^ 2)
    (hρ : 0 < ρ) :
    let X : Fin 2 → 𝒵 → ℝ := ![X₁, X₂]
    let S_X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun j k ↦ ∫ z, X j z * X k z ∂P₀
    let ε : 𝒵 → ℝ := fun z ↦ Y z - (τ₁ * X₁ z + τ₂ * X₂ z)
    let hφ_lp : ∀ k : Fin 2, MemLp (fun z ↦ X k z * ε z) 2 P₀ := fun k ↦ by
      have : ENNReal.HolderTriple 4 4 2 := example3_holderTriple
      have hX : MemLp (X k) 4 P₀ := by fin_cases k <;> assumption
      exact hX.fun_mul (hY_lp.sub ((hX₁_lp.const_smul τ₁).add (hX₂_lp.const_smul τ₂)))
    let hη₁_lp : MemLp (fun z ↦ X₁ z * (Y z - β₁ * X₁ z)) 2 P₀ := by
      have : ENNReal.HolderTriple 4 4 2 := example3_holderTriple
      exact hX₁_lp.fun_mul (hY_lp.sub (hX₁_lp.const_smul β₁))
    let φ_eff_vec : Fin 2 → Lp ℝ 2 P₀ := fun i ↦ ∑ k : Fin 2, S_X⁻¹ i k • (hφ_lp k).toLp _
    let η_single : Fin 1 → Lp ℝ 2 P₀ := fun _ ↦ (S_X 0 0)⁻¹ • hη₁_lp.toLp _
    let S_η₁ := l2CovMatrix P₀ η_single
    let v_η₁ := S_η₁ 0 0
    0 < v_η₁ →
      S_X = example3CovMatrix κ ∧ (∀ i, φ_eff_vec i ∈ zeroMeanL2 P₀) ∧
      η_single 0 ∈ zeroMeanL2 P₀ ∧
      l2CovMatrix P₀ φ_eff_vec = σ ^ 2 • (example3CovMatrix κ)⁻¹ ∧
      l2InnerMatrix P₀ φ_eff_vec η_single =
        (Matrix.of ![![σ ^ 2], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) ∧
      S_η₁ = Matrix.of ![![v_η₁]] ∧
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff_vec)
          (l2InnerMatrix P₀ φ_eff_vec η_single) S_η₁ S_η₁ ρ =
        example3SingleSummaryBound σ κ ρ v_η₁ := by
  intro X S_X ε hφ_lp hη₁_lp φ_eff_vec η_single S_η₁ v_η₁ hv_η₁
  have hX₁_lp2 : MemLp X₁ 2 P₀ := hX₁_lp.mono_exponent (by norm_num)
  have hX₂_lp2 : MemLp X₂ 2 P₀ := hX₂_lp.mono_exponent (by norm_num)
  have h11 : ∫ z, X₁ z * X₁ z ∂P₀ = 1 := by
    have hv := variance_eq_sub hX₁_lp2
    rw [hX₁_var, hX₁_mean, zero_pow two_ne_zero, sub_zero] at hv
    simpa only [Pi.pow_apply, sq] using hv.symm
  have h22 : ∫ z, X₂ z * X₂ z ∂P₀ = 1 := by
    have hv := variance_eq_sub hX₂_lp2
    rw [hX₂_var, hX₂_mean, zero_pow two_ne_zero, sub_zero] at hv
    simpa only [Pi.pow_apply, sq] using hv.symm
  have h12 : ∫ z, X₁ z * X₂ z ∂P₀ = κ := by
    have hc := covariance_eq_sub hX₁_lp2 hX₂_lp2
    rw [hX_cov, hX₁_mean, hX₂_mean, mul_zero, sub_zero] at hc; exact hc.symm
  have hS_X_eq : S_X = example3CovMatrix κ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [S_X, X, example3CovMatrix_def, h11, h22, h12, mul_comm]
  have hS_X_unit : IsUnit S_X.det := by
    rw [hS_X_eq, det_example3CovMatrix]; exact isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hκ1.symm)
  have hφ_zm (i : Fin 2) : φ_eff_vec i ∈ zeroMeanL2 P₀ := by
    refine Submodule.sum_mem _ fun k _ ↦ (zeroMeanL2 P₀).smul_mem _ ?_
    rw [mem_zeroMeanL2_iff, integral_congr_ae (hφ_lp k).coeFn_toLp]
    exact example3_integral_mul_eps_eq_zero hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂
      hε_condMean (example3_coord_measurable X₁ X₂ k).stronglyMeasurable
      ((hφ_lp k).integrable one_le_two)
  have hη₁_zm : η_single 0 ∈ zeroMeanL2 P₀ := by
    refine (zeroMeanL2 P₀).smul_mem _ ?_
    rw [mem_zeroMeanL2_iff, integral_congr_ae hη₁_lp.coeFn_toLp]; exact h_marg₁
  have hcov_φ : l2CovMatrix P₀ φ_eff_vec = σ ^ 2 • (example3CovMatrix κ)⁻¹ := by
    rw [← hS_X_eq]
    exact example3_l2CovMatrix_phi_eq hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ σ hε_condVar
      hφ_lp hS_X_unit
  have hinner_single :
      l2InnerMatrix P₀ φ_eff_vec η_single =
        (Matrix.of ![![σ ^ 2], ![0]] : Matrix (Fin 2) (Fin 1) ℝ) := by
    have hS00 : S_X 0 0 = 1 := by simp [S_X, X, h11]
    ext i j; fin_cases j; rw [l2InnerMatrix_apply, sum_inner]
    have h_ip (k : Fin 2) : ⟪(hφ_lp k).toLp _, hη₁_lp.toLp _⟫_ℝ = σ ^ 2 * S_X k 0 := by
      rw [example3_l2_inner_mul (hφ_lp k) hη₁_lp]
      exact example3_integral_phi_eta_eq hX₁_meas hX₂_meas hX₁_lp hX₂_lp hY_lp τ₁ τ₂ σ ![β₁, 0]
        hε_condMean hε_condVar k 0
    simp only [η_single, inner_smul_left, RCLike.conj_to_real, hS00, inv_one, one_smul, h_ip]
    have hsum : ∑ k : Fin 2, S_X⁻¹ i k * (σ ^ 2 * S_X k 0) = σ ^ 2 * (S_X⁻¹ * S_X) i 0 := by
      simp only [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsum, Matrix.nonsing_inv_mul _ hS_X_unit]
    fin_cases i <;> simp [Matrix.one_apply]
  have hS_η_eq : S_η₁ = Matrix.of ![![v_η₁]] := by ext i j; fin_cases i; fin_cases j; rfl
  have hbound : dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff_vec)
        (l2InnerMatrix P₀ φ_eff_vec η_single) S_η₁ S_η₁ ρ =
      example3SingleSummaryBound σ κ ρ v_η₁ := by
    rw [hcov_φ, hinner_single, hS_η_eq]
    exact dataFusedEfficiencyBound_example3Single_eq hρ hv_η₁ σ κ
  exact ⟨hS_X_eq, hφ_zm, hη₁_zm, hcov_φ, hinner_single, hS_η_eq, hbound⟩
end Example3LinearGWAS

/-! ### 5. Proposition 2: Generalized Linear Model Nested Working Model -/
/-- If $\mathbb{E}[g \mid m] = 0$ a.e. for $m \le m_0$, then
$g \in \mathrm{condResidualL2}(m, P)$. -/
theorem mem_condResidualL2_of_condExp_ae_eq_zero {𝒵 : Type*} {m m₀ : MeasurableSpace 𝒵}
    (hm : m ≤ m₀) {P : Measure 𝒵} [IsFiniteMeasure P] {g : 𝒵 → ℝ} (hg : MemLp g 2 P)
    (hce : P[g | m] =ᵐ[P] 0) : hg.toLp g ∈ condResidualL2 m P := by
  have hproj : (lpMeas ℝ ℝ m 2 P).starProjection (hg.toLp g) = 0 := by
    rw [starProjection_lpMeas_eq_condExpL2 hm (hg.toLp g)]
    exact Lp.ext ((hg.condExpL2_ae_eq_condExp hm).trans (hce.trans (Lp.coeFn_zero ℝ 2 P).symm))
  simpa only [hproj, sub_zero] using sub_starProjection_lpMeas_mem_condResidualL2 m (hg.toLp g)

section Proposition2GLM
variable {𝒵 I J : Type*} [Fintype J] [DecidableEq J]
/-- Pairwise orthogonality criterion for zero efficiency gain (`EFusion.tex:492–494`). -/
theorem dataFusedEfficiencyBound_eq_internal_of_inner_eq_zero {m₀ : MeasurableSpace 𝒵}
    (P₀ : Measure 𝒵) (φ_eff : I → Lp ℝ 2 P₀) (η_eff : J → Lp ℝ 2 P₀) (S₁ : Matrix J J ℝ)
    (ρ : ℝ) (horth : ∀ i j, ⟪φ_eff i, η_eff j⟫_ℝ = 0) : l2InnerMatrix P₀ φ_eff η_eff = 0 ∧
      fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ = 0 ∧
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ = l2CovMatrix P₀ φ_eff := by
  have hinner : l2InnerMatrix P₀ φ_eff η_eff = 0 := by
    ext i j; rw [l2InnerMatrix_apply, horth i j, Matrix.zero_apply]
  have hM : fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ = 0 := by
    rw [fusionGainMatrix_def, hinner, Matrix.zero_mul]
  have hB : dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
      (l2CovMatrix P₀ η_eff) S₁ ρ = l2CovMatrix P₀ φ_eff := by
    rw [dataFusedEfficiencyBound_eq_sub_fusionGainMatrix_mul, hM, Matrix.zero_mul, sub_zero]
  exact ⟨hinner, hM, hB⟩
omit [DecidableEq J] in
/-- External working-model influence function $\eta_{\mathrm{eff}} = H^{-1}(S_\alpha + f)$. -/
noncomputable def glmWorkingExternalInfluence {m₀ : MeasurableSpace 𝒵} (P₀ : Measure 𝒵)
    (H_inv : Matrix J J ℝ) (S_α f : J → Lp ℝ 2 P₀) : J → Lp ℝ 2 P₀ :=
  fun j ↦ ∑ k : J, H_inv j k • (S_α k + f k)
omit [DecidableEq J] in
/-- Coordinate evaluation of `glmWorkingExternalInfluence`. -/
theorem glmWorkingExternalInfluence_apply {m₀ : MeasurableSpace 𝒵}
    (P₀ : Measure 𝒵) (H_inv : Matrix J J ℝ) (S_α f : J → Lp ℝ 2 P₀) (j : J) :
    glmWorkingExternalInfluence P₀ H_inv S_α f j = ∑ k : J, H_inv j k • (S_α k + f k) := by rfl
variable [Fintype I] [DecidableEq I]
/-- Efficient influence function $\phi_{\mathrm{eff}}$ for $\tau$ in the canonical-link GLM. -/
noncomputable def glmEfficientInfluence {m₀ : MeasurableSpace 𝒵} (P₀ : Measure 𝒵)
    (S_τ : I → Lp ℝ 2 P₀) (S_α : J → Lp ℝ 2 P₀) : I → Lp ℝ 2 P₀ :=
  fun i ↦ ∑ i' : I, (knownBetaEfficiencyBound P₀ S_τ S_α)⁻¹ i i' • knownBetaInfluence P₀ S_τ S_α i'
/-- Coordinate evaluation of `glmEfficientInfluence`. -/
theorem glmEfficientInfluence_apply {m₀ : MeasurableSpace 𝒵} (P₀ : Measure 𝒵)
    (S_τ : I → Lp ℝ 2 P₀) (S_α : J → Lp ℝ 2 P₀) (i : I) : glmEfficientInfluence P₀ S_τ S_α i =
      ∑ i' : I, (knownBetaEfficiencyBound P₀ S_τ S_α)⁻¹ i i' • knownBetaInfluence P₀ S_τ S_α i' :=
  by rfl
/-- Step 1 of Proposition 2: `glmEfficientInfluence P₀ S_τ S_α` lies in `condResidualL2 m_X P₀`. -/
theorem glmEfficientInfluence_mem_condResidualL2 (m_X : MeasurableSpace 𝒵)
    {m₀ : MeasurableSpace 𝒵} {P₀ : Measure 𝒵} {S_τ : I → Lp ℝ 2 P₀} {S_α : J → Lp ℝ 2 P₀}
    (hS_τ : ∀ i, S_τ i ∈ condResidualL2 m_X P₀) (hS_α : ∀ j, S_α j ∈ condResidualL2 m_X P₀)
    (i : I) : glmEfficientInfluence P₀ S_τ S_α i ∈ condResidualL2 m_X P₀ := by
  rw [glmEfficientInfluence_apply]
  refine Submodule.sum_mem _ fun i' _ ↦ Submodule.smul_mem _ _ ?_
  rw [knownBetaInfluence_apply]
  exact Submodule.sub_mem _ (hS_τ i')
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hS_α j))
/-- Step 2 of Proposition 2: `glmEfficientInfluence P₀ S_τ S_α` is orthogonal to $S_\alpha$. -/
theorem inner_glmEfficientInfluence_nuisanceScore_eq_zero {m₀ : MeasurableSpace 𝒵}
    {P₀ : Measure 𝒵} (S_τ : I → Lp ℝ 2 P₀) {S_α : J → Lp ℝ 2 P₀}
    (hI_α : (l2CovMatrix P₀ S_α).PosDef) (i : I) (k : J) :
    ⟪glmEfficientInfluence P₀ S_τ S_α i, S_α k⟫_ℝ = 0 := by
  rw [glmEfficientInfluence_apply, sum_inner]; refine Finset.sum_eq_zero fun i' _ ↦ ?_
  rw [inner_smul_left, inner_knownBetaInfluence_eq_zero S_τ hI_α i' k, mul_zero]
/-- Proposition 2 cross-covariance orthogonality (`\label{glm}`, `EFusion.tex:500–505`). -/
theorem l2InnerMatrix_glmEfficientInfluence_glmWorkingExternalInfluence (m_X : MeasurableSpace 𝒵)
    {m₀ : MeasurableSpace 𝒵} {P₀ : Measure 𝒵} {S_τ : I → Lp ℝ 2 P₀} {S_α f : J → Lp ℝ 2 P₀}
    (H_inv : Matrix J J ℝ) (hS_τ : ∀ i, S_τ i ∈ condResidualL2 m_X P₀)
    (hS_α : ∀ j, S_α j ∈ condResidualL2 m_X P₀) (hf : ∀ k, f k ∈ lpMeas ℝ ℝ m_X 2 P₀)
    (hI_α : (l2CovMatrix P₀ S_α).PosDef) : l2InnerMatrix P₀ (glmEfficientInfluence P₀ S_τ S_α)
      (glmWorkingExternalInfluence P₀ H_inv S_α f) = 0 := by
  ext i j; rw [l2InnerMatrix_apply, Matrix.zero_apply, glmWorkingExternalInfluence_apply, inner_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have horth_f : ⟪glmEfficientInfluence P₀ S_τ S_α i, f k⟫_ℝ = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hf k)
      ((mem_condResidualL2_iff).mp (glmEfficientInfluence_mem_condResidualL2 m_X hS_τ hS_α i))
  rw [inner_smul_right, inner_add_right,
    inner_glmEfficientInfluence_nuisanceScore_eq_zero S_τ hI_α i k, horth_f, add_zero, mul_zero]
/-- Proposition 2 (`\label{glm}`, `EFusion.tex:500–505`):
zero efficiency gain in canonical-link GLM. -/
theorem dataFusedEfficiencyBound_glm_eq_internal (m_X : MeasurableSpace 𝒵)
    {m₀ : MeasurableSpace 𝒵} {P₀ : Measure 𝒵} {S_τ : I → Lp ℝ 2 P₀} {S_α f : J → Lp ℝ 2 P₀}
    (H_inv S₁ : Matrix J J ℝ) (ρ : ℝ) (hS_τ : ∀ i, S_τ i ∈ condResidualL2 m_X P₀)
    (hS_α : ∀ j, S_α j ∈ condResidualL2 m_X P₀) (hf : ∀ k, f k ∈ lpMeas ℝ ℝ m_X 2 P₀)
    (hI_α : (l2CovMatrix P₀ S_α).PosDef) :
    let φ_eff := glmEfficientInfluence P₀ S_τ S_α
    let η_eff := glmWorkingExternalInfluence P₀ H_inv S_α f
    fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ = 0 ∧
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ = l2CovMatrix P₀ φ_eff := by
  intro φ_eff η_eff
  have hinner :=
    l2InnerMatrix_glmEfficientInfluence_glmWorkingExternalInfluence m_X H_inv hS_τ hS_α hf hI_α
  have h0 := dataFusedEfficiencyBound_eq_internal_of_inner_eq_zero P₀ φ_eff η_eff S₁ ρ
    (fun i j ↦ by rw [← l2InnerMatrix_apply, hinner, Matrix.zero_apply])
  exact ⟨h0.2.1, h0.2.2⟩
/-- Concrete $L^2(P_0)$ link for Proposition 2 (`\label{glm}`, `EFusion.tex:500–505`): for
canonical-link scores $S_\tau(z)_i = (Y - \mu)X_{1,i}$ and $S_\alpha(z)_j = (Y - \mu)X_{2,j}$ with
zero conditional mean given $(X_1, X_2)$ and working deviation
$f(z)_j = X_{2,j}(\mu - \mu_{\mathrm{ext}})$ measurable with respect to $(X_1, X_2)$, the external
influence $H^{-1} X_2(Y - \mu_{\mathrm{ext}})$ equals `glmWorkingExternalInfluence` and brings zero
efficiency gain for $\tau$. -/
theorem dataFusedEfficiencyBound_glm_canonicalLink_eq_internal {m₀ : MeasurableSpace 𝒵}
    (P₀ : Measure 𝒵) [IsProbabilityMeasure P₀] {X₁ : 𝒵 → I → ℝ} {X₂ : 𝒵 → J → ℝ}
    {Y μ μ_ext : 𝒵 → ℝ} (H_inv S₁ : Matrix J J ℝ) (ρ : ℝ)
    (hX₁_meas : Measurable X₁) (hX₂_meas : Measurable X₂)
    (hμ_meas : Measurable[MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] μ)
    (hμ_ext_meas : Measurable[MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] μ_ext)
    (hS_τ_lp : ∀ i, MemLp (fun z ↦ (Y z - μ z) * X₁ z i) 2 P₀)
    (hS_α_lp : ∀ j, MemLp (fun z ↦ (Y z - μ z) * X₂ z j) 2 P₀)
    (hf_lp : ∀ j, MemLp (fun z ↦ X₂ z j * (μ z - μ_ext z)) 2 P₀)
    (hS_τ_ce : ∀ i, P₀[fun z ↦ (Y z - μ z) * X₁ z i |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0)
    (hS_α_ce : ∀ j, P₀[fun z ↦ (Y z - μ z) * X₂ z j |
      MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance] =ᵐ[P₀] 0)
    (hI_α : (l2CovMatrix P₀ (fun j ↦ (hS_α_lp j).toLp _)).PosDef) :
    let S_τ_lp : I → Lp ℝ 2 P₀ := fun i ↦ (hS_τ_lp i).toLp _
    let S_α_lp : J → Lp ℝ 2 P₀ := fun j ↦ (hS_α_lp j).toLp _
    let f_lp : J → Lp ℝ 2 P₀ := fun j ↦ (hf_lp j).toLp _
    let h_ext_lp : ∀ k, MemLp (fun z ↦ (Y z - μ_ext z) * X₂ z k) 2 P₀ := fun k ↦ by
      rw [show (fun z ↦ (Y z - μ_ext z) * X₂ z k) =
        fun z ↦ (Y z - μ z) * X₂ z k + X₂ z k * (μ z - μ_ext z) from funext fun z ↦ by ring]
      exact (hS_α_lp k).add (hf_lp k)
    let φ_eff := glmEfficientInfluence P₀ S_τ_lp S_α_lp
    let η_eff : J → Lp ℝ 2 P₀ := fun j ↦ ∑ k : J, H_inv j k • (h_ext_lp k).toLp _
    (∀ i, S_τ_lp i ∈
        condResidualL2 (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) P₀) ∧
      (∀ j, S_α_lp j ∈
        condResidualL2 (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) P₀) ∧
      (∀ j, f_lp j ∈
        lpMeas ℝ ℝ (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) 2 P₀) ∧
      η_eff = glmWorkingExternalInfluence P₀ H_inv S_α_lp f_lp ∧
      fusionGainMatrix (l2InnerMatrix P₀ φ_eff η_eff) (l2CovMatrix P₀ η_eff) S₁ ρ = 0 ∧
      dataFusedEfficiencyBound (l2CovMatrix P₀ φ_eff) (l2InnerMatrix P₀ φ_eff η_eff)
        (l2CovMatrix P₀ η_eff) S₁ ρ = l2CovMatrix P₀ φ_eff := by
  intro S_τ_lp S_α_lp f_lp h_ext_lp φ_eff η_eff
  have hm_X : MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance ≤ m₀ :=
    (hX₁_meas.prodMk hX₂_meas).comap_le
  have hS_τ_res : ∀ i, S_τ_lp i ∈
      condResidualL2 (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) P₀ := fun i ↦
    mem_condResidualL2_of_condExp_ae_eq_zero hm_X (hS_τ_lp i) (hS_τ_ce i)
  have hS_α_res : ∀ j, S_α_lp j ∈
      condResidualL2 (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) P₀ := fun j ↦
    mem_condResidualL2_of_condExp_ae_eq_zero hm_X (hS_α_lp j) (hS_α_ce j)
  have hf_meas : ∀ j, f_lp j ∈
      lpMeas ℝ ℝ (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) 2 P₀ := fun j ↦ by
    rw [mem_lpMeas_iff_aestronglyMeasurable]
    have hX₂_j : Measurable[MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance]
        (fun z ↦ X₂ z j) :=
      (measurable_pi_apply j).comp (measurable_snd.comp (comap_measurable _))
    exact (hX₂_j.mul (hμ_meas.sub hμ_ext_meas)).stronglyMeasurable.aestronglyMeasurable.congr
      (hf_lp j).coeFn_toLp.symm
  have hη_eq : η_eff = glmWorkingExternalInfluence P₀ H_inv S_α_lp f_lp := by
    refine funext fun j ↦ ?_; rw [glmWorkingExternalInfluence_apply]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg (H_inv j k • ·) (Lp.ext ?_)
    filter_upwards [(h_ext_lp k).coeFn_toLp, Lp.coeFn_add (S_α_lp k) (f_lp k),
      (hS_α_lp k).coeFn_toLp, (hf_lp k).coeFn_toLp] with z hz1 hz2 hz3 hz4
    rw [hz1, hz2, Pi.add_apply, hz3, hz4]; ring
  obtain ⟨hM, hB⟩ := dataFusedEfficiencyBound_glm_eq_internal
    (MeasurableSpace.comap (fun z ↦ (X₁ z, X₂ z)) inferInstance) H_inv S₁ ρ
    hS_τ_res hS_α_res hf_meas hI_α
  rw [← hη_eq] at hM hB
  exact ⟨hS_τ_res, hS_α_res, hf_meas, hη_eq, hM, hB⟩
end Proposition2GLM

end Papers.arxiv_2210_00200
