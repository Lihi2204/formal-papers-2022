module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinedu Izuchukwu, Simeon Reich, Yekini
   Shehu, Adeolu Taiwo, "Strong Convergence of Forward–Reflected–Backward Splitting Methods for
   Solving Monotone Inclusions with Applications to Image Restoration and Optimal Control",
   arXiv:2208.06871v1, https://arxiv.org/abs/2208.06871, DOI:
   https://doi.org/10.1007/s10915-023-02132-6. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06871.AnchoredAdaptive
public import Papers.arxiv_2208_06871.ConstantStep
public import Papers.arxiv_2208_06871.ControlAndL2Examples
public import Papers.arxiv_2208_06871.ImageRestorationExamples
public import Papers.arxiv_2208_06871.InertialAnchored
public import Papers.arxiv_2208_06871.ViscositySplitting

/-!
# End-to-End Convergence for Image Restoration, Optimal Control, and $\ell^2(\mathbb{R})$ Models

Concrete strong-convergence instantiations connecting the self-adaptive anchored, constant-stepsize,
inertial anchored, and viscosity-type forward-reflected-backward splitting methods directly to the
variational and infinite-dimensional operator models under standard Lean axioms in Izuchukwu, Reich,
Shehu, and Taiwo (`arXiv:2208.06871v1`, `IRST.tex`):

1. **$\ell_1$-regularized least-squares image restoration**:
   strong convergence of anchored, inertial anchored, and inertial viscosity FRB iterates on
   `EuclideanSpace ℝ (Fin l)` to global minimizers of `imageRestorationObj P e γReg`.
2. **Optimal control in $L^2([0, 2]; \mathbb{R})$**:
   strong $L^2([0, 2]; \mathbb{R})$ convergence of anchored, constant-stepsize, inertial anchored,
   and inertial viscosity FRB iterates to the unique bang-bang optimal control `ocpOptimalControl`.
3. **Three-dimensional $\ell_1$-regularized quadratic minimization**:
   strong convergence of anchored and inertial viscosity FRB iterates to
   `academicMinSol = (1, 0, 1)^\top`.
4. **Infinite-dimensional $\ell^2(\mathbb{R})$ monotone inclusions and non-strong-monotonicity**:
   strong $\ell^2(\mathbb{R})$ convergence under the concrete schedule `ex64Sigma`, `ex64Perturb`,
   $\delta_0 = 1/101$, $\delta_1 = 2/201$, $\bar{r} = 3/20$, $\bar{\vartheta} = 1/25$, geometric
   anchor `ex64Anchor`, and non-constant contraction `affineQuarterContraction`, both for
   `(ofFun ex64OpS, ex64OpT)` and for the multi-valued, non-cocoercive, non-strongly-monotone
   normal-cone inclusion `(convexNormalCone l2ConstraintSet, l2SkewRot)`.

## Main declarations

- Non-constant viscosity contraction:
  `Papers.arxiv_2208_06871.affineQuarterContraction`,
  `Papers.arxiv_2208_06871.contractingWith_affineQuarterContraction`.
- Image restoration convergence:
  `Papers.arxiv_2208_06871.tendsto_anchoredFRBSeq_imageRestoration`,
  `Papers.arxiv_2208_06871.tendsto_inertialAnchoredFRBSeq_imageRestoration`,
  `Papers.arxiv_2208_06871.tendsto_inertialViscosityFRBSeq_imageRestoration`.
- Optimal control convergence:
  `Papers.arxiv_2208_06871.viscosityFixedPoint_ocp`,
  `Papers.arxiv_2208_06871.tendsto_anchoredFRBSeq_ocp`,
  `Papers.arxiv_2208_06871.tendsto_constStepAnchoredFRBSeq_ocp`,
  `Papers.arxiv_2208_06871.tendsto_inertialAnchoredFRBSeq_ocp`,
  `Papers.arxiv_2208_06871.tendsto_inertialViscosityFRBSeq_ocp`.
- Three-dimensional $\ell_1$-regularized minimization convergence:
  `Papers.arxiv_2208_06871.viscosityFixedPoint_academicMin`,
  `Papers.arxiv_2208_06871.tendsto_anchoredFRBSeq_academicMin`,
  `Papers.arxiv_2208_06871.tendsto_inertialViscosityFRBSeq_academicMin`.
- Infinite-dimensional $\ell^2(\mathbb{R})$ convergence and non-strong-monotonicity:
  `Papers.arxiv_2208_06871.ex64Anchor`,
  `Papers.arxiv_2208_06871.nearestPointProj_zeroSet_ex64`,
  `Papers.arxiv_2208_06871.viscosityFixedPoint_ex64`,
  `Papers.arxiv_2208_06871.tendsto_anchoredFRBSeq_ex64`,
  `Papers.arxiv_2208_06871.tendsto_inertialAnchoredFRBSeq_ex64`,
  `Papers.arxiv_2208_06871.tendsto_inertialViscosityFRBSeq_ex64`,
  `Papers.arxiv_2208_06871.not_isStronglyMonotoneOperator_l2SkewRot`,
  `Papers.arxiv_2208_06871.exists_zero_inner_convexNormalCone_l2ConstraintSet`,
  `Papers.arxiv_2208_06871.tendsto_all_frb_l2ConstraintSet_l2SkewRot`.

## Source correspondence

Anchored to `IRST.tex` (`arXiv:2208.06871v1`):
- Remark 5.7 (`IRST.tex:750-752`, strong convergence without strong monotonicity of $S$ or $T$):
  `not_isStronglyMonotoneOperator_l2SkewRot`,
  `exists_zero_inner_convexNormalCone_l2ConstraintSet`,
  `tendsto_all_frb_l2ConstraintSet_l2SkewRot`.
- Example 6.1 (`IRST.tex:766-807`, image restoration via Algorithms 3.2, 4.1, and 5.4):
  `tendsto_anchoredFRBSeq_imageRestoration`, `tendsto_inertialAnchoredFRBSeq_imageRestoration`,
  `tendsto_inertialViscosityFRBSeq_imageRestoration`.
- Example 6.2 (`IRST.tex:814-904`, optimal control in $L^2([0, 2]; \mathbb{R})$):
  `viscosityFixedPoint_ocp`, `tendsto_anchoredFRBSeq_ocp`,
  `tendsto_constStepAnchoredFRBSeq_ocp`, `tendsto_inertialAnchoredFRBSeq_ocp`,
  `tendsto_inertialViscosityFRBSeq_ocp`.
- Example 6.3 (`IRST.tex:909-995`, 3D $\ell_1$-regularized convex minimization):
  `viscosityFixedPoint_academicMin`, `tendsto_anchoredFRBSeq_academicMin`,
  `tendsto_inertialViscosityFRBSeq_academicMin`.
- Example 6.4 (`IRST.tex:999-1047`, infinite-dimensional $\ell^2(\mathbb{R})$ inclusion and anchor):
  `memℓp_ex64Anchor`, `ex64Anchor`, `nearestPointProj_zeroSet_ex64`, `viscosityFixedPoint_ex64`,
  `tendsto_anchoredFRBSeq_ex64`, `tendsto_inertialAnchoredFRBSeq_ex64`,
  `tendsto_inertialViscosityFRBSeq_ex64`.

## Formalization Notes

None (uses the explicit anchoring conditions on `constStepAnchoredFRBSeq` documented in
`ConstantStep.lean` and `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2208_06871

open Filter Finset MonotoneOperator Set Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Non-Constant Affine Contraction Helper -/

section AffineContraction

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Non-constant affine contraction $U_{\hat{v}}(w) = \frac{1}{4} w + \hat{v}$ with contraction
factor $\bar{\kappa} = 1/4 \in (0, 1/2)$. -/
noncomputable def affineQuarterContraction (vHat w : H) : H := (1 / 4 : ℝ) • w + vHat

/-- Definitional unfolding of `affineQuarterContraction`. -/
theorem affineQuarterContraction_def (vHat w : H) :
    affineQuarterContraction vHat w = (1 / 4 : ℝ) • w + vHat := by rfl

/-- Pointwise evaluation of `affineQuarterContraction`. -/
@[simp, grind =] theorem affineQuarterContraction_apply (vHat w : H) :
    affineQuarterContraction vHat w = (1 / 4 : ℝ) • w + vHat := by rfl

/-- For every $\hat{v} \in H$, `affineQuarterContraction vHat` is a $(1/4)$-contraction. -/
theorem contractingWith_affineQuarterContraction (vHat : H) :
    ContractingWith (1 / 4 : ℝ≥0) (affineQuarterContraction vHat) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm, affineQuarterContraction_def, affineQuarterContraction_def,
    add_sub_add_right_eq_sub, ← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num)]
  norm_num

end AffineContraction

/-! ### 2. $\ell_1$-Regularized Least-Squares Image Restoration Convergence -/

section ImageRestorationConvergence

variable {l d : ℕ}

/-- Strong convergence of the self-adaptive anchored forward-reflected-backward iterates for
$\ell_1$-regularized least-squares image restoration to the minimum-distance global minimizer of
`imageRestorationObj P e γReg` when $P \neq 0$ and $\gamma_{\mathrm{reg}} > 0$. -/
theorem tendsto_anchoredFRBSeq_imageRestoration
    {P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hP : P ≠ 0)
    (e : EuclideanSpace ℝ (Fin d)) {γReg : ℝ} (hγ : 0 < γReg)
    {rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hr : rBar ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : EuclideanSpace ℝ (Fin l)) :
    let S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin l)))
      (fun x : EuclideanSpace ℝ (Fin l) ↦ ((γReg * EuclideanSpace.l1Norm x : ℝ) : EReal))
    let wStar := Metric.nearestPointProj (zeroSet (opAdd S (ofFun (imageRestorationGrad P e)))) vHat
    IsMinOn (imageRestorationObj P e γReg) Set.univ wStar ∧
      Tendsto (anchoredFRBSeq S (imageRestorationGrad P e) rBar δ₀ δ₁ σ c vHat w₀ w₁)
        atTop (𝓝 wStar) := by
  intro S wStar
  obtain ⟨hL_pos, hLip⟩ := lipschitzWith_pos_imageRestorationGrad hP e
  have hS := isMaximalMonotone_subdifferential_smul_l1Norm (d := l) hγ
  have hsol := nonempty_zeroSet_imageRestoration P e hγ
  have hwStar_mem := nearestPointProj_zeroSet_opAdd_mem hS
    (isMonotoneOperator_imageRestorationGrad P e) hLip hsol vHat
  exact ⟨(mem_zeroSet_imageRestoration_iff_isMinOn P e hγ wStar).mp hwStar_mem,
    tendsto_anchoredFRBSeq_of_mem_Ioo hS (isMonotoneOperator_imageRestorationGrad P e)
      hL_pos hLip hsol hδ₀ hδ₁ hr hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div vHat w₀ w₁⟩

/-- Strong convergence of the constant-inertial anchored forward-reflected-backward iterates for
$\ell_1$-regularized least-squares image restoration to the minimum-distance global minimizer of
`imageRestorationObj P e γReg`. -/
theorem tendsto_inertialAnchoredFRBSeq_imageRestoration
    {P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hP : P ≠ 0)
    (e : EuclideanSpace ℝ (Fin d)) {γReg : ℝ} (hγ : 0 < γReg)
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : EuclideanSpace ℝ (Fin l)) :
    let S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin l)))
      (fun x : EuclideanSpace ℝ (Fin l) ↦ ((γReg * EuclideanSpace.l1Norm x : ℝ) : EReal))
    let wStar := Metric.nearestPointProj (zeroSet (opAdd S (ofFun (imageRestorationGrad P e)))) vHat
    IsMinOn (imageRestorationObj P e γReg) Set.univ wStar ∧
      Tendsto (inertialAnchoredFRBSeq S (imageRestorationGrad P e) ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁)
        atTop (𝓝 wStar) := by
  intro S wStar
  obtain ⟨hL_pos, hLip⟩ := lipschitzWith_pos_imageRestorationGrad hP e
  have hS := isMaximalMonotone_subdifferential_smul_l1Norm (d := l) hγ
  have hsol := nonempty_zeroSet_imageRestoration P e hγ
  have hwStar_mem := nearestPointProj_zeroSet_opAdd_mem hS
    (isMonotoneOperator_imageRestorationGrad P e) hLip hsol vHat
  exact ⟨(mem_zeroSet_imageRestoration_iff_isMinOn P e hγ wStar).mp hwStar_mem,
    tendsto_inertialAnchoredFRBSeq hS (isMonotoneOperator_imageRestorationGrad P e) hL_pos hLip
      hsol hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_lt hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div vHat w₀ w₁⟩

/-- Strong convergence of the inertial viscosity forward-reflected-backward iterates for
$\ell_1$-regularized least-squares image restoration to the viscosity-selected global minimizer of
`imageRestorationObj P e γReg`. -/
theorem tendsto_inertialViscosityFRBSeq_imageRestoration
    {P : EuclideanSpace ℝ (Fin l) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hP : P ≠ 0)
    (e : EuclideanSpace ℝ (Fin d)) {γReg : ℝ} (hγ : 0 < γReg)
    {U : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin l)} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) (hκ : (κBar : ℝ) < 1 / 2)
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (w₀ w₁ : EuclideanSpace ℝ (Fin l)) :
    let S := TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin l)))
      (fun x : EuclideanSpace ℝ (Fin l) ↦ ((γReg * EuclideanSpace.l1Norm x : ℝ) : EReal))
    let wStar := viscosityFixedPoint S (imageRestorationGrad P e) U
    IsMinOn (imageRestorationObj P e γReg) Set.univ wStar ∧
      Tendsto (inertialViscosityFRBSeq S (imageRestorationGrad P e) U ϑBar (κBar : ℝ) rBar
        δ₀ δ₁ σ c w₀ w₁) atTop (𝓝 wStar) := by
  intro S wStar
  obtain ⟨hL_pos, hLip⟩ := lipschitzWith_pos_imageRestorationGrad hP e
  have hS := isMaximalMonotone_subdifferential_smul_l1Norm (d := l) hγ
  have hsol := nonempty_zeroSet_imageRestoration P e hγ
  have hwStar_mem := viscosityFixedPoint_mem_zeroSet hS
    (isMonotoneOperator_imageRestorationGrad P e) hLip hsol hU
  exact ⟨(mem_zeroSet_imageRestoration_iff_isMinOn P e hγ wStar).mp hwStar_mem,
    tendsto_inertialViscosityFRBSeq hS (isMonotoneOperator_imageRestorationGrad P e) hL_pos hLip
      hsol hU hκ hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_lt hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div w₀ w₁⟩

end ImageRestorationConvergence

/-! ### 3. Optimal Control Convergence in $L^2([0, 2]; \mathbb{R})$ -/

section OptimalControlConvergence

/-- For every contraction $U$ on `OCPControlSpace`, the viscosity fixed point of
$(N_{\mathcal{Z}_{ad}}, \mathrm{ocpGradOp}, U)$ equals the bang-bang optimal control
`ocpOptimalControl`. -/
theorem viscosityFixedPoint_ocp {U : OCPControlSpace → OCPControlSpace} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) :
    viscosityFixedPoint (VariationalAnalysis.convexNormalCone ocpAdmissibleSet) ocpGradOp U =
      ocpOptimalControl :=
  mem_singleton_iff.mp <| zeroSet_ocp_eq_singleton.subset <|
    viscosityFixedPoint_mem_zeroSet isMaximalMonotone_convexNormalCone_ocpAdmissibleSet
      isMonotoneOperator_ocpGradOp lipschitzWith_ocpGradOp nonempty_zeroSet_ocp hU

/-- Strong $L^2([0, 2]; \mathbb{R})$ convergence of the self-adaptive anchored
forward-reflected-backward iterates for the optimal control monotone inclusion to
`ocpOptimalControl`. -/
theorem tendsto_anchoredFRBSeq_ocp
    {rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hr : rBar ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : OCPControlSpace) :
    Tendsto (anchoredFRBSeq (VariationalAnalysis.convexNormalCone ocpAdmissibleSet) ocpGradOp
      rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop (𝓝 ocpOptimalControl) := by
  rw [← nearestPointProj_zeroSet_ocp vHat]
  exact tendsto_anchoredFRBSeq_of_mem_Ioo isMaximalMonotone_convexNormalCone_ocpAdmissibleSet
    isMonotoneOperator_ocpGradOp (by norm_num : (0 : ℝ≥0) < 4) lipschitzWith_ocpGradOp
    nonempty_zeroSet_ocp hδ₀ hδ₁ hr hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div vHat w₀ w₁

/-- Strong $L^2([0, 2]; \mathbb{R})$ convergence of the constant-stepsize anchored
forward-reflected-backward iterates for the optimal control monotone inclusion to
`ocpOptimalControl` when $\bar{\delta} \in (0, 1/8)$ (since `ocpGradOp` is $4$-Lipschitz). -/
theorem tendsto_constStepAnchoredFRBSeq_ocp
    {δBar : ℝ} (hδ_pos : 0 < δBar) (hδ_lt : δBar < 1 / 8)
    {σ : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : OCPControlSpace) :
    Tendsto (constStepAnchoredFRBSeq (VariationalAnalysis.convexNormalCone ocpAdmissibleSet)
      ocpGradOp δBar σ vHat w₀ w₁) atTop (𝓝 ocpOptimalControl) := by
  rw [← nearestPointProj_zeroSet_ocp vHat]
  exact tendsto_constStepAnchoredFRBSeq isMaximalMonotone_convexNormalCone_ocpAdmissibleSet
    isMonotoneOperator_ocpGradOp (by norm_num : (0 : ℝ≥0) < 4) lipschitzWith_ocpGradOp
    nonempty_zeroSet_ocp hδ_pos (by norm_num; exact hδ_lt) hσ_pos hσ_lt hσ_zero hσ_div vHat w₀ w₁

/-- Strong $L^2([0, 2]; \mathbb{R})$ convergence of the constant-inertial anchored
forward-reflected-backward iterates for the optimal control monotone inclusion to
`ocpOptimalControl`. -/
theorem tendsto_inertialAnchoredFRBSeq_ocp
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : OCPControlSpace) :
    Tendsto (inertialAnchoredFRBSeq (VariationalAnalysis.convexNormalCone ocpAdmissibleSet)
      ocpGradOp ϑBar rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop (𝓝 ocpOptimalControl) := by
  rw [← nearestPointProj_zeroSet_ocp vHat]
  exact tendsto_inertialAnchoredFRBSeq isMaximalMonotone_convexNormalCone_ocpAdmissibleSet
    isMonotoneOperator_ocpGradOp (by norm_num : (0 : ℝ≥0) < 4) lipschitzWith_ocpGradOp
    nonempty_zeroSet_ocp hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_lt hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero
    hσ_div vHat w₀ w₁

/-- Strong $L^2([0, 2]; \mathbb{R})$ convergence of the inertial viscosity
forward-reflected-backward iterates for the optimal control monotone inclusion to
`ocpOptimalControl`. -/
theorem tendsto_inertialViscosityFRBSeq_ocp
    {U : OCPControlSpace → OCPControlSpace} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) (hκ : (κBar : ℝ) < 1 / 2)
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (w₀ w₁ : OCPControlSpace) :
    Tendsto (inertialViscosityFRBSeq (VariationalAnalysis.convexNormalCone ocpAdmissibleSet)
      ocpGradOp U ϑBar (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁) atTop (𝓝 ocpOptimalControl) := by
  rw [← viscosityFixedPoint_ocp hU]
  exact tendsto_inertialViscosityFRBSeq isMaximalMonotone_convexNormalCone_ocpAdmissibleSet
    isMonotoneOperator_ocpGradOp (by norm_num : (0 : ℝ≥0) < 4) lipschitzWith_ocpGradOp
    nonempty_zeroSet_ocp hU hκ hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_lt hσ_pos hσ_lt hc_nonneg hc_sum
    hσ_zero hσ_div w₀ w₁

end OptimalControlConvergence

/-! ### 4. Three-Dimensional $\ell_1$-Regularized Minimization Convergence -/

section AcademicMinConvergence

/-- For every contraction $U$ on `EuclideanSpace ℝ (Fin 3)`, the viscosity fixed point for the
three-dimensional $\ell_1$-regularized quadratic objective `academicMinObj` equals
`academicMinSol = (1, 0, 1)^\top`. -/
theorem viscosityFixedPoint_academicMin
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) :
    viscosityFixedPoint
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal)))
      academicMinGrad U = academicMinSol :=
  mem_singleton_iff.mp <| zeroSet_academicMin.subset <|
    viscosityFixedPoint_mem_zeroSet (isMaximalMonotone_subdifferential_l1Norm 3)
      isMonotoneOperator_academicMinGrad lipschitzWith_academicMinGrad nonempty_zeroSet_academicMin
      hU

/-- Strong convergence of the self-adaptive anchored forward-reflected-backward iterates for the
three-dimensional $\ell_1$-regularized quadratic objective `academicMinObj` to
`academicMinSol = (1, 0, 1)^\top`. -/
theorem tendsto_anchoredFRBSeq_academicMin
    {rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁) (hr : rBar ∈ Set.Ioo (0 : ℝ) (1 / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (vHat w₀ w₁ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (anchoredFRBSeq
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal)))
      academicMinGrad rBar δ₀ δ₁ σ c vHat w₀ w₁) atTop (𝓝 academicMinSol) := by
  rw [← nearestPointProj_zeroSet_academicMin vHat]
  exact tendsto_anchoredFRBSeq_of_mem_Ioo (isMaximalMonotone_subdifferential_l1Norm 3)
    isMonotoneOperator_academicMinGrad (by norm_num : (0 : ℝ≥0) < 2) lipschitzWith_academicMinGrad
    nonempty_zeroSet_academicMin hδ₀ hδ₁ hr hσ_pos hσ_lt hc_nonneg hc_sum hσ_zero hσ_div vHat w₀ w₁

/-- Strong convergence of the inertial viscosity forward-reflected-backward iterates for the
three-dimensional $\ell_1$-regularized quadratic objective `academicMinObj` to
`academicMinSol = (1, 0, 1)^\top`. -/
theorem tendsto_inertialViscosityFRBSeq_academicMin
    {U : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) (hκ : (κBar : ℝ) < 1 / 2)
    {ϑBar βBar rBar δ₀ δ₁ : ℝ} (hδ₀ : 0 < δ₀) (hδ₁ : 0 < δ₁)
    (hβ : βBar ∈ Set.Ioo (0 : ℝ) (1 / 4)) (hr : rBar ∈ Set.Ioo βBar ((1 - 2 * βBar) / 2))
    (hϑ_nonneg : 0 ≤ ϑBar) (hϑ_lt : ϑBar < min (βBar / 2) ((1 / 2 - rBar) / 2))
    {σ c : ℕ → ℝ} (hσ_pos : ∀ n ≥ 1, 0 < σ n) (hσ_lt : ∀ n ≥ 1, σ n < 1)
    (hc_nonneg : ∀ n ≥ 1, 0 ≤ c n) (hc_sum : Summable (fun k ↦ c (k + 1)))
    (hσ_zero : Tendsto σ atTop (𝓝 0))
    (hσ_div : Tendsto (fun N ↦ ∑ n ∈ Finset.Icc 1 N, σ n) atTop atTop)
    (w₀ w₁ : EuclideanSpace ℝ (Fin 3)) :
    Tendsto (inertialViscosityFRBSeq
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 3)))
        (fun w : EuclideanSpace ℝ (Fin 3) ↦ ((EuclideanSpace.l1Norm w : ℝ) : EReal)))
      academicMinGrad U ϑBar (κBar : ℝ) rBar δ₀ δ₁ σ c w₀ w₁) atTop (𝓝 academicMinSol) := by
  rw [← viscosityFixedPoint_academicMin hU]
  exact tendsto_inertialViscosityFRBSeq (isMaximalMonotone_subdifferential_l1Norm 3)
    isMonotoneOperator_academicMinGrad (by norm_num : (0 : ℝ≥0) < 2) lipschitzWith_academicMinGrad
    nonempty_zeroSet_academicMin hU hκ hδ₀ hδ₁ hβ hr hϑ_nonneg hϑ_lt hσ_pos hσ_lt hc_nonneg
    hc_sum hσ_zero hσ_div w₀ w₁

end AcademicMinConvergence

/-! ### 5. Infinite-Dimensional $\ell^2(\mathbb{R})$ Convergence & Non-Strong-Monotonicity -/

section InfiniteDimensionalL2Convergence

/-- Square-summability of the alternating geometric sequence $i \mapsto (3/2)(-1/2)^i$. -/
theorem memℓp_ex64Anchor : Memℓp (fun i : ℕ ↦ (3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ i) 2 := by
  rw [memℓp_gen_iff (by simp : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  have hgeom : Summable (fun i : ℕ ↦ (9 / 4 : ℝ) * (1 / 4 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (9 / 4)
  refine hgeom.congr fun i ↦ ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, mul_pow, ← pow_mul]
  have h4 : ((-1 / 2 : ℝ) ^ (i * 2)) = (1 / 4 : ℝ) ^ i := by
    rw [mul_comm, pow_mul]; norm_num
  rw [h4]; ring

/-- Concrete geometric anchor vector $\hat{v} = (3/2, -3/4, 3/8, -3/16, \dots)$ in `RealSeqL2`. -/
noncomputable def ex64Anchor : RealSeqL2 :=
  ⟨fun i ↦ (3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ i, memℓp_ex64Anchor⟩

/-- Definitional unfolding of `ex64Anchor`. -/
theorem ex64Anchor_def :
    ex64Anchor = ⟨fun i ↦ (3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ i, memℓp_ex64Anchor⟩ := by rfl

/-- Coordinate evaluation of `ex64Anchor`. -/
@[simp, grind =] theorem ex64Anchor_apply (i : ℕ) :
    ex64Anchor i = (3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ i := by rfl

/-- For every anchor $\hat{v} \in \ell^2(\mathbb{R})$, the metric projection onto
$\mathrm{zer}(\mathrm{ex64OpS} + \mathrm{ex64OpT})$ equals `0`. -/
theorem nearestPointProj_zeroSet_ex64 (vHat : RealSeqL2) :
    Metric.nearestPointProj (zeroSet (opAdd (ofFun ex64OpS) (ofFun ex64OpT))) vHat = 0 :=
  mem_singleton_iff.mp <| zeroSet_ex64.subset <|
    nearestPointProj_zeroSet_opAdd_mem isMaximalMonotone_ex64OpS isMonotoneOperator_ex64OpT
      lipschitzWith_ex64OpT nonempty_zeroSet_ex64 vHat

/-- For every contraction $U$ on `RealSeqL2`, the viscosity fixed point for
$(\mathrm{ex64OpS}, \mathrm{ex64OpT}, U)$ equals `0`. -/
theorem viscosityFixedPoint_ex64 {U : RealSeqL2 → RealSeqL2} {κBar : ℝ≥0}
    (hU : ContractingWith κBar U) :
    viscosityFixedPoint (ofFun ex64OpS) ex64OpT U = 0 :=
  mem_singleton_iff.mp <| zeroSet_ex64.subset <|
    viscosityFixedPoint_mem_zeroSet isMaximalMonotone_ex64OpS isMonotoneOperator_ex64OpT
      lipschitzWith_ex64OpT nonempty_zeroSet_ex64 hU

/-- Strong $\ell^2(\mathbb{R})$ convergence to `0` of the self-adaptive anchored
forward-reflected-backward iterates for `(ofFun ex64OpS, ex64OpT)` with concrete schedule
$\delta_0 = 1/101$, $\delta_1 = 2/201$, $\bar{r} = 3/20$, `ex64Sigma`, and `ex64Perturb` for
arbitrary anchor and initial points in `RealSeqL2`. -/
theorem tendsto_anchoredFRBSeq_ex64 (vHat w₀ w₁ : RealSeqL2) :
    Tendsto (anchoredFRBSeq (ofFun ex64OpS) ex64OpT (3 / 20) (1 / 101) (2 / 201)
      ex64Sigma ex64Perturb vHat w₀ w₁) atTop (𝓝 0) := by
  obtain ⟨hδ₀, hδ₁, hβ, hr, -, ⟨hσ_mem, hσ_zero, hσ_div⟩, ⟨hc_nn, hc_sum⟩⟩ :=
    ex64_parameter_schedule_valid
  rw [← nearestPointProj_zeroSet_ex64 vHat]
  exact tendsto_anchoredFRBSeq isMaximalMonotone_ex64OpS isMonotoneOperator_ex64OpT zero_lt_one
    lipschitzWith_ex64OpT nonempty_zeroSet_ex64 hδ₀ hδ₁ hβ hr
    (fun n hn ↦ (hσ_mem n hn).1) (fun n hn ↦ (hσ_mem n hn).2) hc_nn hc_sum hσ_zero hσ_div
    vHat w₀ w₁

/-- Strong $\ell^2(\mathbb{R})$ convergence to `0` of the constant-inertial anchored
forward-reflected-backward iterates for `(ofFun ex64OpS, ex64OpT)` with concrete schedule
$\bar{\vartheta} = 1/25$, $\bar{r} = 3/20$, $\delta_0 = 1/101$, $\delta_1 = 2/201$, `ex64Sigma`,
and `ex64Perturb`. -/
theorem tendsto_inertialAnchoredFRBSeq_ex64 (vHat w₀ w₁ : RealSeqL2) :
    Tendsto (inertialAnchoredFRBSeq (ofFun ex64OpS) ex64OpT (1 / 25) (3 / 20) (1 / 101) (2 / 201)
      ex64Sigma ex64Perturb vHat w₀ w₁) atTop (𝓝 0) := by
  obtain ⟨hδ₀, hδ₁, hβ, hr, ⟨hϑ_nn, hϑ_lt⟩, ⟨hσ_mem, hσ_zero, hσ_div⟩, ⟨hc_nn, hc_sum⟩⟩ :=
    ex64_parameter_schedule_valid
  rw [← nearestPointProj_zeroSet_ex64 vHat]
  exact tendsto_inertialAnchoredFRBSeq isMaximalMonotone_ex64OpS isMonotoneOperator_ex64OpT
    zero_lt_one lipschitzWith_ex64OpT nonempty_zeroSet_ex64 hδ₀ hδ₁ hβ hr hϑ_nn hϑ_lt
    (fun n hn ↦ (hσ_mem n hn).1) (fun n hn ↦ (hσ_mem n hn).2) hc_nn hc_sum hσ_zero hσ_div
    vHat w₀ w₁

/-- Strong $\ell^2(\mathbb{R})$ convergence to `0` of the inertial viscosity
forward-reflected-backward iterates for `(ofFun ex64OpS, ex64OpT)` with non-constant contraction
`affineQuarterContraction vHat`. -/
theorem tendsto_inertialViscosityFRBSeq_ex64 (vHat w₀ w₁ : RealSeqL2) :
    Tendsto (inertialViscosityFRBSeq (ofFun ex64OpS) ex64OpT (affineQuarterContraction vHat)
      (1 / 25) (1 / 4) (3 / 20) (1 / 101) (2 / 201) ex64Sigma ex64Perturb w₀ w₁)
      atTop (𝓝 0) := by
  obtain ⟨hδ₀, hδ₁, hβ, hr, ⟨hϑ_nn, hϑ_lt⟩, ⟨hσ_mem, hσ_zero, hσ_div⟩, ⟨hc_nn, hc_sum⟩⟩ :=
    ex64_parameter_schedule_valid
  have hU := contractingWith_affineQuarterContraction vHat
  rw [← viscosityFixedPoint_ex64 hU, show (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0) : ℝ) by norm_num]
  exact tendsto_inertialViscosityFRBSeq isMaximalMonotone_ex64OpS isMonotoneOperator_ex64OpT
    zero_lt_one lipschitzWith_ex64OpT nonempty_zeroSet_ex64 hU (by norm_num) hδ₀ hδ₁ hβ hr
    hϑ_nn hϑ_lt (fun n hn ↦ (hσ_mem n hn).1) (fun n hn ↦ (hσ_mem n hn).2) hc_nn hc_sum
    hσ_zero hσ_div w₀ w₁

/-- For every $m > 0$, the skew-symmetric rotation `l2SkewRot` is not $m$-strongly monotone on
`RealSeqL2`. -/
theorem not_isStronglyMonotoneOperator_l2SkewRot {m : ℝ} (hm : 0 < m) :
    ¬ IsStronglyMonotoneOperator m l2SkewRot := by
  rw [isStronglyMonotoneOperator_iff]; intro hsm
  let e0 : RealSeqL2 := lp.single 2 0 (1 : ℝ)
  have h0 : l2SkewRot 0 = 0 := by ext i; match i with | 0 => simp | 1 => simp | _ + 2 => simp
  have hinner : ⟪l2SkewRot e0 - l2SkewRot 0, e0 - 0⟫_ℝ = 0 := by
    rw [h0, sub_zero, sub_zero, ← real_inner_comm]
    rw [lp.inner_single_left]; simp [e0]
  have hineq := hsm e0 0
  rw [hinner, show ‖e0 - 0‖ = 1 by simp [e0], one_pow, mul_one] at hineq
  linarith

/-- Non-strong-monotonicity of the set-valued normal cone `convexNormalCone l2ConstraintSet`: there
exist distinct points $x_1 \neq x_2$ in `l2ConstraintSet` and subgradients $u_i \in N_C(x_i)$ with
$\langle u_1 - u_2, x_1 - x_2 \rangle = 0$. -/
theorem exists_zero_inner_convexNormalCone_l2ConstraintSet :
    ∃ x₁ x₂ u₁ u₂ : RealSeqL2, x₁ ≠ x₂ ∧
      u₁ ∈ VariationalAnalysis.convexNormalCone l2ConstraintSet x₁ ∧
      u₂ ∈ VariationalAnalysis.convexNormalCone l2ConstraintSet x₂ ∧
      ⟪u₁ - u₂, x₁ - x₂⟫_ℝ = 0 := by
  refine ⟨0, lp.single 2 0 (-1 : ℝ), 0, 0, ?_, ?_, ?_, by simp⟩
  · intro h; have h0 := congr_arg (fun z : RealSeqL2 ↦ z 0) h; simp at h0
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]; exact ⟨by simp, fun _ _ ↦ by simp⟩
  · rw [VariationalAnalysis.mem_convexNormalCone_iff]
    exact ⟨by simp, fun _ _ ↦ by simp⟩

/-- Intended-domain joint non-vacuity and strong $\ell^2(\mathbb{R})$ convergence for all splitting
schemes on `(RealSeqL2, convexNormalCone l2ConstraintSet, l2SkewRot)`: on the infinite-dimensional
Hilbert space `RealSeqL2`, $S = N_C$ is maximally monotone, genuinely multi-valued, and not
strongly monotone; $T = \mathrm{l2SkewRot}$ is monotone, $1$-Lipschitz, neither cocoercive nor
strongly monotone; $\mathrm{zer}(S + T) = C$ is nonempty and non-singleton; and the self-adaptive
anchored, constant-stepsize anchored, constant-inertial anchored, viscosity, and inertial viscosity
forward-reflected-backward iterates all converge strongly in $\ell^2(\mathbb{R})$ under the
concrete schedule `ex64Sigma`, `ex64Perturb`, and non-constant contraction
`affineQuarterContraction vHat`. -/
theorem tendsto_all_frb_l2ConstraintSet_l2SkewRot (vHat w₀ w₁ : RealSeqL2) :
    let S := VariationalAnalysis.convexNormalCone l2ConstraintSet
    let U := affineQuarterContraction vHat
    ¬ FiniteDimensional ℝ RealSeqL2 ∧
      (∃ x y₁ y₂ : RealSeqL2, y₁ ≠ y₂ ∧ y₁ ∈ S x ∧ y₂ ∈ S x) ∧
      (∀ L > 0, ¬ IsCocoercive L l2SkewRot) ∧
      (∀ m > 0, ¬ IsStronglyMonotoneOperator m l2SkewRot) ∧
      Tendsto (anchoredFRBSeq S l2SkewRot (3 / 20) (1 / 101) (2 / 201)
        ex64Sigma ex64Perturb vHat w₀ w₁)
        atTop (𝓝 (Metric.nearestPointProj l2ConstraintSet vHat)) ∧
      Tendsto (constStepAnchoredFRBSeq S l2SkewRot (1 / 4) ex64Sigma vHat w₀ w₁)
        atTop (𝓝 (Metric.nearestPointProj l2ConstraintSet vHat)) ∧
      Tendsto (inertialAnchoredFRBSeq S l2SkewRot (1 / 25) (3 / 20) (1 / 101) (2 / 201)
        ex64Sigma ex64Perturb vHat w₀ w₁)
        atTop (𝓝 (Metric.nearestPointProj l2ConstraintSet vHat)) ∧
      Tendsto (viscosityFRBSeq S l2SkewRot U (1 / 4) (3 / 20) (1 / 101) (2 / 201)
        ex64Sigma ex64Perturb w₀ w₁) atTop (𝓝 (viscosityFixedPoint S l2SkewRot U)) ∧
      Tendsto (inertialViscosityFRBSeq S l2SkewRot U (1 / 25) (1 / 4) (3 / 20) (1 / 101) (2 / 201)
        ex64Sigma ex64Perturb w₀ w₁) atTop (𝓝 (viscosityFixedPoint S l2SkewRot U)) := by
  intro S U
  obtain ⟨hδ₀, hδ₁, hβ, hr, ⟨hϑ_nn, hϑ_lt⟩, ⟨hσ_mem, hσ_zero, hσ_div⟩, ⟨hc_nn, hc_sum⟩⟩ :=
    ex64_parameter_schedule_valid
  have hS : IsMaximalMonotone S := isMaximalMonotone_convexNormalCone_l2ConstraintSet
  have hsol : (zeroSet (opAdd S (ofFun l2SkewRot))).Nonempty := by
    rw [zeroSet_l2ConstraintSet_l2SkewRot]; exact nonempty_l2ConstraintSet
  have hU : ContractingWith (1 / 4 : ℝ≥0) U := contractingWith_affineQuarterContraction vHat
  have hσ_pos : ∀ n ≥ 1, 0 < ex64Sigma n := fun n hn ↦ (hσ_mem n hn).1
  have hσ_lt : ∀ n ≥ 1, ex64Sigma n < 1 := fun n hn ↦ (hσ_mem n hn).2
  have hproj : Metric.nearestPointProj (zeroSet (opAdd S (ofFun l2SkewRot))) vHat =
      Metric.nearestPointProj l2ConstraintSet vHat := by
    rw [zeroSet_l2ConstraintSet_l2SkewRot]
  refine ⟨not_finiteDimensional_realSeqL2, exists_multivalued_convexNormalCone_l2ConstraintSet,
    fun _ hL ↦ not_isCocoercive_l2SkewRot hL,
    fun _ hm ↦ not_isStronglyMonotoneOperator_l2SkewRot hm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hproj]
    exact tendsto_anchoredFRBSeq hS isMonotoneOperator_l2SkewRot zero_lt_one lipschitzWith_l2SkewRot
      hsol hδ₀ hδ₁ hβ hr hσ_pos hσ_lt hc_nn hc_sum hσ_zero hσ_div vHat w₀ w₁
  · rw [← hproj]
    exact tendsto_constStepAnchoredFRBSeq hS isMonotoneOperator_l2SkewRot zero_lt_one
      lipschitzWith_l2SkewRot hsol (by norm_num) (by norm_num) hσ_pos hσ_lt hσ_zero hσ_div
      vHat w₀ w₁
  · rw [← hproj]
    exact tendsto_inertialAnchoredFRBSeq hS isMonotoneOperator_l2SkewRot zero_lt_one
      lipschitzWith_l2SkewRot hsol hδ₀ hδ₁ hβ hr hϑ_nn hϑ_lt hσ_pos hσ_lt hc_nn hc_sum
      hσ_zero hσ_div vHat w₀ w₁
  · rw [show (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0) : ℝ) by norm_num]
    exact tendsto_viscosityFRBSeq hS isMonotoneOperator_l2SkewRot zero_lt_one
      lipschitzWith_l2SkewRot hsol hU (by norm_num) hδ₀ hδ₁ hβ hr hσ_pos hσ_lt hc_nn hc_sum
      hσ_zero hσ_div w₀ w₁
  · rw [show (1 / 4 : ℝ) = ((1 / 4 : ℝ≥0) : ℝ) by norm_num]
    exact tendsto_inertialViscosityFRBSeq hS isMonotoneOperator_l2SkewRot zero_lt_one
      lipschitzWith_l2SkewRot hsol hU (by norm_num) hδ₀ hδ₁ hβ hr hϑ_nn hϑ_lt hσ_pos hσ_lt
      hc_nn hc_sum hσ_zero hσ_div w₀ w₁

end InfiniteDimensionalL2Convergence

end Papers.arxiv_2208_06871
