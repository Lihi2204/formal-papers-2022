module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. E. Chorfi, G. El Guermai, L. Maniar, W.
   Zouhair, "Identification of source terms in wave equation with dynamic boundary conditions",
   arXiv:2201.00580, https://arxiv.org/abs/2201.00580, DOI: https://doi.org/10.1002/mma.8556.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ConjugateSmoothness
public import PaperLib.Analysis.FormalizedPaper.FejerMonotone
public import PaperLib.Geometry.Euclidean.MedialAxis
public import Papers.arxiv_2201_00580.GradientLipschitz

import PaperLib.Analysis.Variational.DirectMethod
import PaperLib.Optimization.FirstOrder.ConvexGradient

/-!
# Gradient Descent, Exact Line Search, and Projected Gradient Convergence

Formalizes the steepest-descent line search (`L452–L453`) and constant-step gradient methods for
the wave-equation source-identification cost functional `\mathcal{J}` from Section 3
(`\eqref{2eq2.43}`, `L448–L475`).

## Main declarations

* `Papers.arxiv_2201_00580.lineSearchObj`, `Papers.arxiv_2201_00580.exactLineStep`,
  `Papers.arxiv_2201_00580.lineSearchObj_eq`, `Papers.arxiv_2201_00580.isMinOn_lineSearchObj`:
  exact quadratic expansion and global / nonnegative minimization of
  `h(\alpha) = \mathcal{J}(W - \alpha \mathcal{J}'(W))`.
* `Papers.arxiv_2201_00580.gdSeq`, `Papers.arxiv_2201_00580.costJ_gdSeq_succ_le`,
  `Papers.arxiv_2201_00580.norm_gdSeq_succ_sub_sq_le`,
  `Papers.arxiv_2201_00580.tendsto_norm_gradJ_gdSeq_zero`,
  `Papers.arxiv_2201_00580.norm_gdSeq_succ_sub_sq_le_of_isMin`,
  `Papers.arxiv_2201_00580.isFejerMonotone_gdSeq`,
  `Papers.arxiv_2201_00580.costJ_gdSeq_sub_le_rate`,
  `Papers.arxiv_2201_00580.exists_isMin_and_tendsto_toWeakSpace_gdSeq`:
  unconstrained constant-step gradient descent for `0 < \alpha \le 1 / L_T`.
* `Papers.arxiv_2201_00580.isConvexProj_nearestPointProj`,
  `Papers.arxiv_2201_00580.projGdSeq`, `Papers.arxiv_2201_00580.projGdSeq_mem`,
  `Papers.arxiv_2201_00580.costJ_projGdSeq_succ_le`,
  `Papers.arxiv_2201_00580.norm_projGdSeq_succ_sub_sq_le`,
  `Papers.arxiv_2201_00580.tendsto_norm_projGdSeq_succ_sub_zero`,
  `Papers.arxiv_2201_00580.norm_projGdSeq_succ_sub_sq_le_of_isMinOn`,
  `Papers.arxiv_2201_00580.isFejerMonotone_projGdSeq`,
  `Papers.arxiv_2201_00580.costJ_projGdSeq_sub_le_rate`,
  `Papers.arxiv_2201_00580.exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq`,
  `Papers.arxiv_2201_00580.exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq_admissibleSet`:
  projected constant-step gradient descent onto any nonempty closed convex subset `V`, and
  unconditional weak convergence with `O(1 / k)` objective rate on `\mathcal{U}_{\mathrm{ad}}`.

## Source correspondence

* `Identification_wave_arxiv_v1.tex` (`sec3`, L448–L475):
  gradient iteration `\eqref{2eq2.43}`, line-search objective `h_k(\alpha)`, and the constant-step
  convergence lemma (parts `(i)` and `(ii)`).

## Formalization Notes

* In the constant-step lemma (`L457–L475`), the source assumes `(W_k) \subset`
  `\mathcal{U}_{\mathrm{ad}}` for the unprojected iteration `\eqref{2eq2.43}` without imposing
  `0 < \alpha_* \le 1 / L_T` or projecting onto `\mathcal{U}_{\mathrm{ad}}`. Here we formalize
  both the unconstrained constant-step scheme for `0 < \alpha \le 1 / L_T` and the
  metric-projected gradient descent onto any nonempty closed convex set `V` (including
  `\mathcal{U}_{\mathrm{ad}}`), which preserves admissibility and yields unconditional weak
  convergence to a quasi-solution with the exact `2 L_T \beta^2 / k` rate at `\alpha = 1 / L_T`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2201_00580

/-! ### Local convexity and adjoint-range helpers -/

private lemma convexOn_costJ_gd {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) : ConvexOn ℝ univ (costJ T hl Y₀ YTd) :=
  (PaperLib.Optimization.FirstOrder.convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun W _ ↦ hasGradientAt_costJ hT hl Y₀ YTd W)).mpr fun W₁ _ W₂ _ ↦ by
    have hid := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd W₁ (W₂ - W₁)
    rw [add_sub_cancel, ← gradJ_eq_adjointControl] at hid
    linarith [sq_nonneg ‖psiLin hT hl (W₂ - W₁)‖]

private lemma inner_gradJ_eq_psiFull_gd {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W Z : L2TSpace T l) :
    ⟪gradJ hT hl Y₀ YTd W, Z⟫_ℝ = ⟪psiFull T hl Y₀ W - YTd, psiLin hT hl Z⟫_ℝ := by
  have hid := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd W Z
  have hdiff : psiFull T hl Y₀ (W + Z) - YTd = (psiFull T hl Y₀ W - YTd) + psiLin hT hl Z := by
    calc psiFull T hl Y₀ (W + Z) - YTd
        = (psiFull T hl Y₀ W - YTd) + (psiFull T hl Y₀ (W + Z) - psiFull T hl Y₀ W) := by abel
      _ = (psiFull T hl Y₀ W - YTd) + psiLin hT hl Z := by rw [psiFull_add_sub_eq_psiLin]
  have hsq : costJ T hl Y₀ YTd (W + Z) - costJ T hl Y₀ YTd W =
      ⟪psiFull T hl Y₀ W - YTd, psiLin hT hl Z⟫_ℝ + (1 / 2 : ℝ) * ‖psiLin hT hl Z‖ ^ 2 := by
    rw [costJ_def, costJ_def, hdiff, norm_add_sq_real]
    ring
  rw [gradJ_eq_adjointControl]
  linarith

private lemma psiLin_gradJ_ne_zero {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {W : L2TSpace T l} (hg : gradJ hT hl Y₀ YTd W ≠ 0) :
    psiLin hT hl (gradJ hT hl Y₀ YTd W) ≠ 0 := by
  intro hzero
  have hsq : ‖gradJ hT hl Y₀ YTd W‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_gradJ_eq_psiFull_gd, hzero, inner_zero_right]
  exact hg (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-! ### 1. Steepest-descent line search (`L452–L453`) -/

/-- Exact line-search objective `h(\alpha) = \mathcal{J}(W - \alpha \mathcal{J}'(W))` from
`L453`. -/
def lineSearchObj {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W : L2TSpace T l) (α : ℝ) : ℝ :=
  costJ T hl Y₀ YTd (W - α • gradJ hT hl Y₀ YTd W)

theorem lineSearchObj_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) (α : ℝ) :
    lineSearchObj hT hl Y₀ YTd W α = costJ T hl Y₀ YTd (W - α • gradJ hT hl Y₀ YTd W) := by
  rw [lineSearchObj]

/-- Exact steepest-descent step size minimizing `lineSearchObj hT hl Y₀ YTd W`:
`\alpha = \|\mathcal{J}'(W)\|^2 / \|\Psi_{\mathrm{lin}}(\mathcal{J}'(W))\|^2` when
`\mathcal{J}'(W) \ne 0`, and `0` at stationary points. -/
noncomputable def exactLineStep {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) : ℝ := by
  classical
  exact if gradJ hT hl Y₀ YTd W = 0 then 0 else
    ‖gradJ hT hl Y₀ YTd W‖ ^ 2 / ‖psiLin hT hl (gradJ hT hl Y₀ YTd W)‖ ^ 2

theorem exactLineStep_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    exactLineStep hT hl Y₀ YTd W = by
      classical
      exact if gradJ hT hl Y₀ YTd W = 0 then 0 else
        ‖gradJ hT hl Y₀ YTd W‖ ^ 2 / ‖psiLin hT hl (gradJ hT hl Y₀ YTd W)‖ ^ 2 := by
  rfl

theorem exactLineStep_of_eq_zero {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {W : L2TSpace T l} (h : gradJ hT hl Y₀ YTd W = 0) :
    exactLineStep hT hl Y₀ YTd W = 0 := by
  classical
  rw [exactLineStep_def]
  simp only [h, ↓reduceIte]

theorem exactLineStep_of_ne_zero {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {W : L2TSpace T l} (h : gradJ hT hl Y₀ YTd W ≠ 0) :
    exactLineStep hT hl Y₀ YTd W =
      ‖gradJ hT hl Y₀ YTd W‖ ^ 2 / ‖psiLin hT hl (gradJ hT hl Y₀ YTd W)‖ ^ 2 := by
  classical
  rw [exactLineStep_def]
  simp only [h, ↓reduceIte]

theorem exactLineStep_nonneg {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) : 0 ≤ exactLineStep hT hl Y₀ YTd W := by
  by_cases hg : gradJ hT hl Y₀ YTd W = 0
  · rw [exactLineStep_of_eq_zero hT hl Y₀ YTd hg]
  · rw [exactLineStep_of_ne_zero hT hl Y₀ YTd hg]; positivity

/-- Exact quadratic expansion of `lineSearchObj`:
`h(\alpha) = \mathcal{J}(W) - \alpha \|\mathcal{J}'(W)\|^2
  + (\alpha^2 / 2) \|\Psi_{\mathrm{lin}}(\mathcal{J}'(W))\|^2`. -/
theorem lineSearchObj_eq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) (α : ℝ) :
    lineSearchObj hT hl Y₀ YTd W α =
      costJ T hl Y₀ YTd W - α * ‖gradJ hT hl Y₀ YTd W‖ ^ 2 +
        (α ^ 2 / 2) * ‖psiLin hT hl (gradJ hT hl Y₀ YTd W)‖ ^ 2 := by
  let g := gradJ hT hl Y₀ YTd W
  have hid := costJ_add_sub_eq_inner_adjoint hT hl Y₀ YTd W (-(α • g))
  rw [← sub_eq_add_neg, ← gradJ_eq_adjointControl, inner_neg_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, map_neg, map_smul, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hid
  rw [lineSearchObj_def]
  linarith

/-- `exactLineStep` globally minimizes `lineSearchObj` over `ℝ`. -/
theorem isMinOn_lineSearchObj_univ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    IsMinOn (lineSearchObj hT hl Y₀ YTd W) Set.univ (exactLineStep hT hl Y₀ YTd W) := by
  intro α _
  change lineSearchObj hT hl Y₀ YTd W (exactLineStep hT hl Y₀ YTd W) ≤
    lineSearchObj hT hl Y₀ YTd W α
  rw [lineSearchObj_eq, lineSearchObj_eq]
  by_cases hg : gradJ hT hl Y₀ YTd W = 0
  · rw [exactLineStep_of_eq_zero hT hl Y₀ YTd hg, hg]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      sub_zero, zero_div, add_zero, map_zero, le_rfl]
  · rw [exactLineStep_of_ne_zero hT hl Y₀ YTd hg]
    have ha_pos : 0 < ‖psiLin hT hl (gradJ hT hl Y₀ YTd W)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (psiLin_gradJ_ne_zero hT hl Y₀ YTd hg))
    set a : ℝ := ‖psiLin hT hl (gradJ hT hl Y₀ YTd W)‖ ^ 2
    set b : ℝ := ‖gradJ hT hl Y₀ YTd W‖ ^ 2
    have hdiff :
        (costJ T hl Y₀ YTd W - α * b + α ^ 2 / 2 * a) -
          (costJ T hl Y₀ YTd W - (b / a) * b + (b / a) ^ 2 / 2 * a) =
          (a / 2) * (α - b / a) ^ 2 := by
      field_simp [ha_pos.ne']
      ring
    nlinarith [sq_nonneg (α - b / a)]

/-- `exactLineStep` solves the nonnegative line-search problem `\inf_{\alpha \ge 0} h(\alpha)`
(`L453`). -/
theorem isMinOn_lineSearchObj {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W : L2TSpace T l) :
    IsMinOn (lineSearchObj hT hl Y₀ YTd W) (Set.Ici 0) (exactLineStep hT hl Y₀ YTd W) :=
  (isMinOn_lineSearchObj_univ hT hl Y₀ YTd W).of_subset (subset_univ _)

/-! ### 2. Unconstrained constant-step Gradient Descent (`L449–L475`) -/

/-- Unconstrained constant-step gradient descent sequence `\eqref{2eq2.43}`:
`W_{k+1} = W_k - \alpha \mathcal{J}'(W_k)`. -/
def gdSeq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W₀ : L2TSpace T l) (α : ℝ) : ℕ → L2TSpace T l :=
  fun k ↦ (fun W ↦ W - α • gradJ hT hl Y₀ YTd W)^[k] W₀

theorem gdSeq_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W₀ : L2TSpace T l) (α : ℝ) (k : ℕ) :
    gdSeq hT hl Y₀ YTd W₀ α k = (fun W ↦ W - α • gradJ hT hl Y₀ YTd W)^[k] W₀ := by
  rw [gdSeq]

@[simp]
theorem gdSeq_zero {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W₀ : L2TSpace T l) (α : ℝ) : gdSeq hT hl Y₀ YTd W₀ α 0 = W₀ := by
  rw [gdSeq_def, Function.iterate_zero_apply]

@[simp]
theorem gdSeq_succ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (W₀ : L2TSpace T l) (α : ℝ) (k : ℕ) :
    gdSeq hT hl Y₀ YTd W₀ α (k + 1) =
      gdSeq hT hl Y₀ YTd W₀ α k - α • gradJ hT hl Y₀ YTd (gdSeq hT hl Y₀ YTd W₀ α k) := by
  rw [gdSeq_def, Function.iterate_succ_apply', ← gdSeq_def]

/-- One-step sufficient decrease for constant-step gradient descent with `0 < \alpha \le 1 / L_T`:
`\mathcal{J}(W_{k+1}) \le \mathcal{J}(W_k) - (\alpha / 2) \|\mathcal{J}'(W_k)\|^2`. -/
theorem costJ_gdSeq_succ_le {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l)
    (k : ℕ) :
    costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1)) ≤
      costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
        (α / 2) * ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2 := by
  let Wk := gdSeq hT.le hl Y₀ YTd W₀ α k
  let gk := gradJ hT.le hl Y₀ YTd Wk
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hαL : α * lipConst T l ≤ 1 := (le_div_iff₀ hL).mp hα1
  have hdesc := (hasLipschitzGrad_costJ hT.le hl Y₀ YTd).apply_le_add_inner_add_div_norm_sq
    Wk (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1))
  have hdiff : gdSeq hT.le hl Y₀ YTd W₀ α (k + 1) - Wk = -(α • gk) := by
    rw [gdSeq_succ]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg hα0.le, mul_pow] at hdesc
  have hquad : lipConst T l / 2 * (α ^ 2 * ‖gk‖ ^ 2) ≤ (α / 2) * ‖gk‖ ^ 2 := by
    have h1 : lipConst T l * α ≤ 1 := by linarith
    have h2 : (lipConst T l * α) * (α / 2 * ‖gk‖ ^ 2) ≤ 1 * (α / 2 * ‖gk‖ ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  change costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1)) ≤
    costJ T hl Y₀ YTd Wk - (α / 2) * ‖gk‖ ^ 2
  linarith

/-- **Lemma `(i)` step-length bound** (`L466`) for unconstrained constant-step gradient descent:
`\|W_{k+1} - W_k\|^2 \le (2 / L_T) (\mathcal{J}(W_k) - \mathcal{J}(W_{k+1}))`. -/
theorem norm_gdSeq_succ_sub_sq_le {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l)
    (k : ℕ) :
    ‖gdSeq hT.le hl Y₀ YTd W₀ α (k + 1) - gdSeq hT.le hl Y₀ YTd W₀ α k‖ ^ 2 ≤
      (2 / lipConst T l) *
        (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
          costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1))) := by
  have hdec := costJ_gdSeq_succ_le hT hl Y₀ YTd W₀ hα0 hα1 k
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hdiff : gdSeq hT.le hl Y₀ YTd W₀ α (k + 1) - gdSeq hT.le hl Y₀ YTd W₀ α k =
      -(α • gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)) := by
    rw [gdSeq_succ]; abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hα0.le, mul_pow]
  have hnonneg : 0 ≤ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
      costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1)) := by
    nlinarith [sq_nonneg ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖]
  calc α ^ 2 * ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2
      = (2 * α) * ((α / 2) * ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2) := by
          ring
    _ ≤ (2 * α) * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
          costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ (2 / lipConst T l) * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
          costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1))) := by
        refine mul_le_mul_of_nonneg_right ?_ hnonneg
        have h2 : 2 * α ≤ 2 * (1 / lipConst T l) := mul_le_mul_of_nonneg_left hα1 (by norm_num)
        linarith [show 2 * (1 / lipConst T l) = 2 / lipConst T l by ring]

/-- Monotone decrease of `\mathcal{J}(W_k)` along unconstrained constant-step gradient descent. -/
theorem antitone_costJ_gdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    Antitone (fun k ↦ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hdec := costJ_gdSeq_succ_le hT hl Y₀ YTd W₀ hα0 hα1 k
    nlinarith [sq_nonneg ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖]

/-- Convergence of the monotone decreasing objective values `\mathcal{J}(W_k)` to a nonnegative
limit. -/
theorem exists_tendsto_costJ_gdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    ∃ Jstar : ℝ, 0 ≤ Jstar ∧
      Tendsto (fun k ↦ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)) atTop (𝓝 Jstar) := by
  have hanti := antitone_costJ_gdSeq hT hl Y₀ YTd W₀ hα0 hα1
  have hbdd : BddBelow (range fun k ↦ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact costJ_nonneg T hl Y₀ YTd _⟩
  refine ⟨⨅ k, costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k), ?_,
    tendsto_atTop_ciInf hanti hbdd⟩
  exact le_ciInf fun k ↦ costJ_nonneg T hl Y₀ YTd _

/-- Square-summability of gradient norms along unconstrained constant-step gradient descent. -/
theorem summable_norm_gradJ_gdSeq_sq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    Summable (fun k ↦ ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2) := by
  refine summable_of_sum_range_le (c := (2 / α) * costJ T hl Y₀ YTd W₀)
    (fun k ↦ sq_nonneg _) fun n ↦ ?_
  have hstep : ∀ k : ℕ, (α / 2) * ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2 ≤
      costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
        costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1)) := fun k ↦ by
    linarith [costJ_gdSeq_succ_le hT hl Y₀ YTd W₀ hα0 hα1 k]
  have hsum : ∑ k ∈ Finset.range n,
      (α / 2) * ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2 ≤
      costJ T hl Y₀ YTd W₀ := by
    calc ∑ k ∈ Finset.range n,
            (α / 2) * ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖ ^ 2
        ≤ ∑ k ∈ Finset.range n,
            (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
              costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α 0) -
            costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α n) :=
          Finset.sum_range_sub' (fun k ↦ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)) n
      _ ≤ costJ T hl Y₀ YTd W₀ := by
          rw [gdSeq_zero]; linarith [costJ_nonneg T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α n)]
  rw [← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2 / α by positivity)
  have hcancel : (2 / α) * (α / 2) = 1 := by field_simp [hα0.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- **Lemma `(i)` gradient convergence** (`L462`):
`\lim_{k \to \infty} \|\mathcal{J}'(W_k)\|_{\mathbb{L}^2_T} = 0`. -/
theorem tendsto_norm_gradJ_gdSeq_zero {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    Tendsto (fun k ↦ ‖gradJ hT.le hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k)‖) atTop (𝓝 0) := by
  have hsq := (summable_norm_gradJ_gdSeq_sq hT hl Y₀ YTd W₀ hα0 hα1).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- One-step anchor-distance descent inequality for unconstrained constant-step gradient descent:
for every anchor `Wstar : L2TSpace T l`,
`\|W_{k+1} - W_*\|^2 \le \|W_k - W_*\|^2 - 2 \alpha (\mathcal{J}(W_{k+1}) - \mathcal{J}(W_*))`. -/
theorem norm_gdSeq_succ_sub_sq_le_of_isMin {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (W₀ Wstar : L2TSpace T l) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) (k : ℕ) :
    ‖gdSeq hT.le hl Y₀ YTd W₀ α (k + 1) - Wstar‖ ^ 2 ≤
      ‖gdSeq hT.le hl Y₀ YTd W₀ α k - Wstar‖ ^ 2 -
        2 * α * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1)) -
          costJ T hl Y₀ YTd Wstar) := by
  let Wk := gdSeq hT.le hl Y₀ YTd W₀ α k
  let gk := gradJ hT.le hl Y₀ YTd Wk
  have hconv := (convexOn_costJ_gd hT.le hl Y₀ YTd).add_inner_le_of_hasFDerivAt
    (hasFDerivAt_costJ hT.le hl Y₀ YTd Wk) Wstar
  have hinner : costJ T hl Y₀ YTd Wk - costJ T hl Y₀ YTd Wstar ≤ ⟪gk, Wk - Wstar⟫_ℝ := by
    have hneg : ⟪gk, Wstar - Wk⟫_ℝ = -⟪gk, Wk - Wstar⟫_ℝ := by
      rw [← neg_sub Wk Wstar, inner_neg_right]
    linarith
  have hdec := costJ_gdSeq_succ_le hT hl Y₀ YTd W₀ hα0 hα1 k
  have hexp : ‖gdSeq hT.le hl Y₀ YTd W₀ α (k + 1) - Wstar‖ ^ 2 =
      ‖Wk - Wstar‖ ^ 2 - 2 * α * ⟪gk, Wk - Wstar⟫_ℝ + α ^ 2 * ‖gk‖ ^ 2 := by
    rw [gdSeq_succ, show Wk - α • gk - Wstar = (Wk - Wstar) - α • gk by abel, norm_sub_sq_real,
      real_inner_smul_right, real_inner_comm (Wk - Wstar) gk, norm_smul,
      Real.norm_of_nonneg hα0.le, mul_pow]
    ring
  rw [hexp]
  nlinarith

/-- Fejér monotonicity of unconstrained constant-step gradient descent with respect to the global
minimizer set `{W_* | IsMinOn (costJ T hl Y₀ YTd) Set.univ W_*}`. -/
theorem isFejerMonotone_gdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    Metric.IsFejerMonotone {Wstar : L2TSpace T l | IsMinOn (costJ T hl Y₀ YTd) Set.univ Wstar}
      (gdSeq hT.le hl Y₀ YTd W₀ α) := by
  rw [Metric.isFejerMonotone_iff]
  intro Wstar hmin k
  rw [dist_eq_norm, dist_eq_norm]
  have hstep := norm_gdSeq_succ_sub_sq_le_of_isMin hT hl Y₀ YTd W₀ Wstar hα0 hα1 k
  have hge : costJ T hl Y₀ YTd Wstar ≤ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (k + 1)) :=
    hmin (mem_univ _)
  have hsq : ‖gdSeq hT.le hl Y₀ YTd W₀ α (k + 1) - Wstar‖ ^ 2 ≤
      ‖gdSeq hT.le hl Y₀ YTd W₀ α k - Wstar‖ ^ 2 := by
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- `O(1 / k)` objective convergence rate for unconstrained constant-step gradient descent:
for `1 \le k`,
`0 \le \mathcal{J}(W_k) - \mathcal{J}(W_*) \le \|W_0 - W_*\|^2 / (2 \alpha k)`. -/
theorem costJ_gdSeq_sub_le_rate {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) (W₀ : L2TSpace T l) {Wstar : L2TSpace T l}
    (hmin : IsMinOn (costJ T hl Y₀ YTd) Set.univ Wstar) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) - costJ T hl Y₀ YTd Wstar ∧
      costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) - costJ T hl Y₀ YTd Wstar ≤
        ‖W₀ - Wstar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  have hnonneg : 0 ≤ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
      costJ T hl Y₀ YTd Wstar := sub_nonneg.mpr (hmin (mem_univ _))
  refine ⟨hnonneg, ?_⟩
  have hanti := antitone_costJ_gdSeq hT hl Y₀ YTd W₀ hα0 hα1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden_pos : 0 < 2 * α * (k : ℝ) := by positivity
  have hsum : (k : ℝ) * (2 * α * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
      costJ T hl Y₀ YTd Wstar)) ≤ ‖W₀ - Wstar‖ ^ 2 := by
    calc (k : ℝ) * (2 * α * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
            costJ T hl Y₀ YTd Wstar))
        = ∑ _j ∈ Finset.range k,
            2 * α * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α k) -
              costJ T hl Y₀ YTd Wstar) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k,
            2 * α * (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (j + 1)) -
              costJ T hl Y₀ YTd Wstar) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti hj1) _) (by positivity)
      _ ≤ ∑ j ∈ Finset.range k,
            (‖gdSeq hT.le hl Y₀ YTd W₀ α j - Wstar‖ ^ 2 -
              ‖gdSeq hT.le hl Y₀ YTd W₀ α (j + 1) - Wstar‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          linarith [norm_gdSeq_succ_sub_sq_le_of_isMin hT hl Y₀ YTd W₀ Wstar hα0 hα1 j]
      _ = ‖gdSeq hT.le hl Y₀ YTd W₀ α 0 - Wstar‖ ^ 2 -
            ‖gdSeq hT.le hl Y₀ YTd W₀ α k - Wstar‖ ^ 2 :=
          Finset.sum_range_sub' (fun j ↦ ‖gdSeq hT.le hl Y₀ YTd W₀ α j - Wstar‖ ^ 2) k
      _ ≤ ‖W₀ - Wstar‖ ^ 2 := by
          rw [gdSeq_zero]; linarith [sq_nonneg ‖gdSeq hT.le hl Y₀ YTd W₀ α k - Wstar‖]
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Specialization of `costJ_gdSeq_sub_le_rate` at `\alpha = 1 / L_T`, matching the constant in
Lemma `(ii)` (`L471`): `0 \le \mathcal{J}(W_k) - \mathcal{J}(W_*) \le 2 L_T \|W_0 - W_*\|^2 / k`. -/
theorem costJ_gdSeq_sub_le_rate_inv_lipConst {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (W₀ : L2TSpace T l) {Wstar : L2TSpace T l}
    (hmin : IsMinOn (costJ T hl Y₀ YTd) Set.univ Wstar) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ (1 / lipConst T l) k) -
        costJ T hl Y₀ YTd Wstar ∧
      costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ (1 / lipConst T l) k) -
        costJ T hl Y₀ YTd Wstar ≤
        2 * lipConst T l * ‖W₀ - Wstar‖ ^ 2 / (k : ℝ) := by
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hrate := costJ_gdSeq_sub_le_rate hT hl Y₀ YTd W₀ hmin (one_div_pos.mpr hL) le_rfl hk
  refine ⟨hrate.1, hrate.2.trans ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have heq : ‖W₀ - Wstar‖ ^ 2 / (2 * (1 / lipConst T l) * (k : ℝ)) =
      (lipConst T l / 2) * ‖W₀ - Wstar‖ ^ 2 / (k : ℝ) := by
    field_simp [hL.ne', hk_pos.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖W₀ - Wstar‖]) hk_pos.le

/-- Weak convergence of unconstrained constant-step gradient descent to a global minimizer
whenever the global minimizer set is nonempty. -/
theorem exists_isMin_and_tendsto_toWeakSpace_gdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l)
    (hne : ({Wstar : L2TSpace T l | IsMinOn (costJ T hl Y₀ YTd) Set.univ Wstar}).Nonempty) :
    ∃ Wstar ∈ {W : L2TSpace T l | IsMinOn (costJ T hl Y₀ YTd) Set.univ W},
      Tendsto (fun k ↦ toWeakSpace ℝ (L2TSpace T l) (gdSeq hT.le hl Y₀ YTd W₀ α k))
        atTop (𝓝 (toWeakSpace ℝ (L2TSpace T l) Wstar)) := by
  let S : Set (L2TSpace T l) := {Wstar | IsMinOn (costJ T hl Y₀ YTd) Set.univ Wstar}
  have hfejer := isFejerMonotone_gdSeq hT hl Y₀ YTd W₀ hα0 hα1
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Wbar : L2TSpace T l,
      Tendsto (fun j ↦ toWeakSpace ℝ (L2TSpace T l) (gdSeq hT.le hl Y₀ YTd W₀ α (φ j)))
        atTop (𝓝 (toWeakSpace ℝ (L2TSpace T l) Wbar)) → Wbar ∈ S := by
    intro φ hφ_mono Wbar hφ_lim
    obtain ⟨Wstar₀, hWstar₀⟩ := hne
    have hsub_zero : Tendsto
        (fun j ↦
          costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (φ j)) - costJ T hl Y₀ YTd Wstar₀)
        atTop (𝓝 0) := by
      have hupper : Tendsto (fun j : ℕ ↦ ‖W₀ - Wstar₀‖ ^ 2 / (2 * α * (φ j : ℝ)))
          atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (‖W₀ - Wstar₀‖ ^ 2 / (2 * α)) * ((n : ℝ)⁻¹)) atTop
            (𝓝 ((‖W₀ - Wstar₀‖ ^ 2 / (2 * α)) * 0)) :=
          tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        rw [mul_zero] at h1
        exact (h1.comp hφ_mono.tendsto_atTop).congr fun j ↦ by
          simp only [Function.comp_apply, div_eq_mul_inv, mul_inv]; ring
      refine squeeze_zero' (Eventually.of_forall fun j ↦ sub_nonneg.mpr (hWstar₀ (mem_univ _)))
        ?_ hupper
      filter_upwards [eventually_ge_atTop 1] with j hj
      exact (costJ_gdSeq_sub_le_rate hT hl Y₀ YTd W₀ hWstar₀ hα0 hα1
        (hj.trans (hφ_mono.id_le j))).2
    have hcost_lim : Tendsto (fun j ↦ costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (φ j)))
        atTop (𝓝 (costJ T hl Y₀ YTd Wstar₀)) := by
      have hadd := hsub_zero.add (tendsto_const_nhds (x := costJ T hl Y₀ YTd Wstar₀))
      rw [zero_add] at hadd
      exact hadd.congr fun j ↦ sub_add_cancel _ _
    have hwlsc := (convexOn_costJ_gd hT.le hl Y₀ YTd).isWeakSeqLowerSemicontinuousOn_coe
      isClosed_univ
      ((continuous_costJ hT.le hl Y₀ YTd).lowerSemicontinuous.lowerSemicontinuousOn univ)
    have hle_ereal : (costJ T hl Y₀ YTd Wbar : EReal) ≤ (costJ T hl Y₀ YTd Wstar₀ : EReal) := by
      have h1 := TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp hwlsc
        (mem_univ Wbar) (fun j ↦ mem_univ _) hφ_lim
      have h2 : liminf
          (fun j ↦ (costJ T hl Y₀ YTd (gdSeq hT.le hl Y₀ YTd W₀ α (φ j)) : EReal)) atTop =
          (costJ T hl Y₀ YTd Wstar₀ : EReal) :=
        ((continuous_coe_real_ereal.tendsto _).comp hcost_lim).liminf_eq
      exact h2 ▸ h1
    have hle : costJ T hl Y₀ YTd Wbar ≤ costJ T hl Y₀ YTd Wstar₀ :=
      EReal.coe_le_coe_iff.mp hle_ereal
    intro W _
    exact hle.trans (hWstar₀ (mem_univ W))
  obtain ⟨Wstar, ⟨hWstar, hlim⟩, -⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hne hcluster
  exact ⟨Wstar, hWstar, hlim⟩

/-! ### 3. Projected Gradient Descent onto closed convex `V` and `\mathcal{U}_{\mathrm{ad}}` -/

private lemma mem_unpSet_L2T {T l : ℝ} {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (z : L2TSpace T l) : z ∈ Metric.unpSet V := by
  rw [Metric.unpSet_eq_univ_of_isClosed_convex hV_ne hV_closed hV_conv]
  exact mem_univ z

private lemma nearestPointProj_mem_L2T {T l : ℝ} {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (z : L2TSpace T l) : Metric.nearestPointProj V z ∈ V :=
  Metric.nearestPointProj_mem_of_mem_unpSet (mem_unpSet_L2T hV_ne hV_closed hV_conv z)

private lemma inner_sub_nearestPointProj_le_zero_L2T {T l : ℝ} {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    (z : L2TSpace T l) {y : L2TSpace T l} (hy : y ∈ V) :
    ⟪z - Metric.nearestPointProj V z, y - Metric.nearestPointProj V z⟫_ℝ ≤ 0 := by
  have hmem := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet
    (mem_unpSet_L2T hV_ne hV_closed hV_conv z)
  exact ((Metric.mem_metricProjSet_iff_inner_le_zero hV_conv).mp hmem).2 y hy

/-- The Hilbert metric projection `Metric.nearestPointProj V` onto any nonempty closed convex
subset `V \subseteq \mathbb{L}^2_T` satisfies `TauCeti.IsConvexProj V`. -/
theorem isConvexProj_nearestPointProj {T l : ℝ} {V : Set (L2TSpace T l)}
    (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) :
    TauCeti.IsConvexProj V (Metric.nearestPointProj V) :=
  fun z ↦ ⟨nearestPointProj_mem_L2T hV_ne hV_closed hV_conv z,
    fun _ hy ↦ inner_sub_nearestPointProj_le_zero_L2T hV_ne hV_closed hV_conv z hy⟩

/-- Projected constant-step gradient descent onto `V \subseteq \mathbb{L}^2_T`:
`W_{k+1} = P_V(W_k - \alpha \mathcal{J}'(W_k))`. -/
def projGdSeq {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) (W₀ : L2TSpace T l) (α : ℝ) : ℕ → L2TSpace T l :=
  fun k ↦ (TauCeti.projGradStep (Metric.nearestPointProj V) (gradJ hT hl Y₀ YTd) α)^[k] W₀

theorem projGdSeq_def {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) (W₀ : L2TSpace T l) (α : ℝ) (k : ℕ) :
    projGdSeq hT hl Y₀ YTd V W₀ α k =
      (TauCeti.projGradStep (Metric.nearestPointProj V) (gradJ hT hl Y₀ YTd) α)^[k] W₀ := by
  rw [projGdSeq]

@[simp]
theorem projGdSeq_zero {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) (W₀ : L2TSpace T l) (α : ℝ) :
    projGdSeq hT hl Y₀ YTd V W₀ α 0 = W₀ := by
  rw [projGdSeq_def, Function.iterate_zero_apply]

@[simp]
theorem projGdSeq_succ {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    (V : Set (L2TSpace T l)) (W₀ : L2TSpace T l) (α : ℝ) (k : ℕ) :
    projGdSeq hT hl Y₀ YTd V W₀ α (k + 1) =
      Metric.nearestPointProj V
        (projGdSeq hT hl Y₀ YTd V W₀ α k -
          α • gradJ hT hl Y₀ YTd (projGdSeq hT hl Y₀ YTd V W₀ α k)) := by
  rw [projGdSeq_def, Function.iterate_succ_apply', ← projGdSeq_def, TauCeti.projGradStep_apply]

/-- Feasibility preservation: starting from `W₀ ∈ V`, every iterate `projGdSeq ... k` remains in
the nonempty closed convex set `V`. -/
theorem projGdSeq_mem {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l)
    {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V) (hV_conv : Convex ℝ V)
    {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) (α : ℝ) (k : ℕ) :
    projGdSeq hT hl Y₀ YTd V W₀ α k ∈ V := by
  cases k with
  | zero => simpa using hW₀
  | succ k =>
    rw [projGdSeq_succ]
    exact nearestPointProj_mem_L2T hV_ne hV_closed hV_conv _

/-- One-step sufficient decrease for projected gradient descent onto nonempty closed convex `V`:
`\mathcal{J}(W_{k+1}) \le \mathcal{J}(W_k) - (1 / \alpha - L_T / 2) \|W_{k+1} - W_k\|^2`. -/
theorem costJ_projGdSeq_succ_le {T : ℝ} (hT : 0 ≤ T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ} (hα0 : 0 < α) (k : ℕ) :
    costJ T hl Y₀ YTd (projGdSeq hT hl Y₀ YTd V W₀ α (k + 1)) ≤
      costJ T hl Y₀ YTd (projGdSeq hT hl Y₀ YTd V W₀ α k) -
        (1 / α - lipConst T l / 2) *
          ‖projGdSeq hT hl Y₀ YTd V W₀ α (k + 1) - projGdSeq hT hl Y₀ YTd V W₀ α k‖ ^ 2 := by
  let Wk := projGdSeq hT hl Y₀ YTd V W₀ α k
  let Wk1 := projGdSeq hT hl Y₀ YTd V W₀ α (k + 1)
  let gk := gradJ hT hl Y₀ YTd Wk
  have hWk_mem : Wk ∈ V := projGdSeq_mem hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ α k
  have hvar : ⟪(Wk - α • gk) - Wk1, Wk - Wk1⟫_ℝ ≤ 0 := by
    simpa only [Wk1, projGdSeq_succ] using
      inner_sub_nearestPointProj_le_zero_L2T hV_ne hV_closed hV_conv (Wk - α • gk) hWk_mem
  have hinner_split : ⟪(Wk - α • gk) - Wk1, Wk - Wk1⟫_ℝ =
      ‖Wk1 - Wk‖ ^ 2 + α * ⟪gk, Wk1 - Wk⟫_ℝ := by
    rw [show (Wk - α • gk) - Wk1 = (Wk - Wk1) - α • gk by abel, inner_sub_left,
      real_inner_self_eq_norm_sq, norm_sub_rev Wk Wk1, real_inner_smul_left,
      show Wk - Wk1 = -(Wk1 - Wk) by abel, inner_neg_right]
    ring
  have hgrad_le : ⟪gk, Wk1 - Wk⟫_ℝ ≤ -(1 / α) * ‖Wk1 - Wk‖ ^ 2 := by
    have hmul : α * ⟪gk, Wk1 - Wk⟫_ℝ ≤ -‖Wk1 - Wk‖ ^ 2 := by linarith
    have hdiv := div_le_div_of_nonneg_right hmul hα0.le
    rw [mul_div_cancel_left₀ _ hα0.ne'] at hdiv
    calc ⟪gk, Wk1 - Wk⟫_ℝ ≤ -‖Wk1 - Wk‖ ^ 2 / α := hdiv
      _ = -(1 / α) * ‖Wk1 - Wk‖ ^ 2 := by field_simp [hα0.ne']
  have hdesc := (hasLipschitzGrad_costJ hT hl Y₀ YTd).apply_le_add_inner_add_div_norm_sq Wk Wk1
  linarith

/-- **Lemma `(i)` step-length bound** (`L466`) for projected gradient descent with
`0 < \alpha \le 1 / L_T`:
`\|W_{k+1} - W_k\|^2 \le (2 / L_T) (\mathcal{J}(W_k) - \mathcal{J}(W_{k+1}))`. -/
theorem norm_projGdSeq_succ_sub_sq_le {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) (k : ℕ) :
    ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - projGdSeq hT.le hl Y₀ YTd V W₀ α k‖ ^ 2 ≤
      (2 / lipConst T l) *
        (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
          costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1))) := by
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hL_le : lipConst T l ≤ 1 / α := by
    rw [le_div_iff₀ hα0]
    have hmul : α * lipConst T l ≤ 1 := (le_div_iff₀ hL).mp hα1
    linarith
  have hdec := costJ_projGdSeq_succ_le hT.le hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hα0 k
  have hhalf : (lipConst T l / 2) *
      ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - projGdSeq hT.le hl Y₀ YTd V W₀ α k‖ ^ 2 ≤
      costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
        costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1)) := by
    nlinarith [sq_nonneg ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) -
      projGdSeq hT.le hl Y₀ YTd V W₀ α k‖]
  have hmul := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ 2 / lipConst T l by positivity)
  have hcancel : (2 / lipConst T l) * (lipConst T l / 2) = 1 := by field_simp [hL.ne']
  rwa [← mul_assoc, hcancel, one_mul] at hmul

/-- Monotone decrease of `\mathcal{J}(W_k)` along projected gradient descent. -/
theorem antitone_costJ_projGdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) :
    Antitone (fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k)) :=
  antitone_nat_of_succ_le fun k ↦ by
    have hL : 0 < lipConst T l := lipConst_pos hT hl
    have hbd := norm_projGdSeq_succ_sub_sq_le hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hα0 hα1 k
    have hpos : 0 < 2 / lipConst T l := by positivity
    nlinarith [sq_nonneg ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) -
      projGdSeq hT.le hl Y₀ YTd V W₀ α k‖]

/-- Convergence of the monotone decreasing objective values `\mathcal{J}(W_k)` along projected
gradient descent. -/
theorem exists_tendsto_costJ_projGdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) :
    ∃ Jstar : ℝ, 0 ≤ Jstar ∧
      Tendsto (fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k)) atTop (𝓝 Jstar) := by
  have hanti := antitone_costJ_projGdSeq hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hα0 hα1
  have hbdd : BddBelow (range fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact costJ_nonneg T hl Y₀ YTd _⟩
  refine ⟨⨅ k, costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k), ?_,
    tendsto_atTop_ciInf hanti hbdd⟩
  exact le_ciInf fun k ↦ costJ_nonneg T hl Y₀ YTd _

/-- Square-summability of step increments along projected gradient descent. -/
theorem summable_norm_projGdSeq_succ_sub_sq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    Summable (fun k ↦
      ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - projGdSeq hT.le hl Y₀ YTd V W₀ α k‖ ^ 2) := by
  refine summable_of_sum_range_le (c := (2 / lipConst T l) * costJ T hl Y₀ YTd W₀)
    (fun k ↦ sq_nonneg _) fun n ↦ ?_
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  calc ∑ k ∈ Finset.range n,
          ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - projGdSeq hT.le hl Y₀ YTd V W₀ α k‖ ^ 2
      ≤ ∑ k ∈ Finset.range n, (2 / lipConst T l) *
          (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
            costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦
          norm_projGdSeq_succ_sub_sq_le hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hα0 hα1 k
    _ = (2 / lipConst T l) *
          ∑ k ∈ Finset.range n,
            (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
              costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1))) :=
        (Finset.mul_sum _ _ _).symm
    _ = (2 / lipConst T l) *
          (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α 0) -
            costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α n)) := by
        rw [Finset.sum_range_sub' (fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k))]
    _ ≤ (2 / lipConst T l) * costJ T hl Y₀ YTd W₀ := by
        rw [projGdSeq_zero]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [costJ_nonneg T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α n)]

/-- Vanishing step residuals `\|W_{k+1} - W_k\| \to 0` for projected gradient descent. -/
theorem tendsto_norm_projGdSeq_succ_sub_zero {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) :
    Tendsto (fun k ↦
      ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - projGdSeq hT.le hl Y₀ YTd V W₀ α k‖)
      atTop (𝓝 0) := by
  have hsq := (summable_norm_projGdSeq_succ_sub_sq hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀
    hα0 hα1).tendsto_atTop_zero
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- One-step anchor-distance descent inequality for projected gradient descent onto nonempty closed
convex `V`: for any anchor `W_* ∈ V` and `0 < \alpha \le 1 / L_T`,
`\|W_{k+1} - W_*\|^2 \le \|W_k - W_*\|^2 - 2 \alpha (\mathcal{J}(W_{k+1}) - \mathcal{J}(W_*))`. -/
theorem norm_projGdSeq_succ_sub_sq_le_of_isMinOn {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) (W₀ : L2TSpace T l) {Wstar : L2TSpace T l}
    (hWstar : Wstar ∈ V) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l) (k : ℕ) :
    ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - Wstar‖ ^ 2 ≤
      ‖projGdSeq hT.le hl Y₀ YTd V W₀ α k - Wstar‖ ^ 2 -
        2 * α * (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1)) -
          costJ T hl Y₀ YTd Wstar) := by
  let Wk := projGdSeq hT.le hl Y₀ YTd V W₀ α k
  let Wk1 := projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1)
  let gk := gradJ hT.le hl Y₀ YTd Wk
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hαL : α * lipConst T l ≤ 1 := (le_div_iff₀ hL).mp hα1
  have hvar : ⟪(Wk - α • gk) - Wk1, Wstar - Wk1⟫_ℝ ≤ 0 := by
    simpa only [Wk1, projGdSeq_succ] using
      inner_sub_nearestPointProj_le_zero_L2T hV_ne hV_closed hV_conv (Wk - α • gk) hWstar
  have hvar' : ⟪Wk - Wk1, Wstar - Wk1⟫_ℝ ≤ α * ⟪gk, Wstar - Wk1⟫_ℝ := by
    rw [show (Wk - α • gk) - Wk1 = (Wk - Wk1) - α • gk by abel, inner_sub_left,
      real_inner_smul_left] at hvar
    linarith
  have hpyth : ‖Wk1 - Wstar‖ ^ 2 - ‖Wk - Wstar‖ ^ 2 =
      -‖Wk1 - Wk‖ ^ 2 + 2 * ⟪Wk - Wk1, Wstar - Wk1⟫_ℝ := by
    have hexp : ‖Wk - Wstar‖ ^ 2 =
        ‖Wk - Wk1‖ ^ 2 + 2 * ⟪Wk - Wk1, Wk1 - Wstar⟫_ℝ + ‖Wk1 - Wstar‖ ^ 2 := by
      rw [show Wk - Wstar = (Wk - Wk1) + (Wk1 - Wstar) by abel, norm_add_sq_real]
    rw [norm_sub_rev Wk Wk1, show Wk1 - Wstar = -(Wstar - Wk1) by abel, inner_neg_right,
      norm_neg, norm_sub_rev Wstar Wk1] at hexp
    linarith
  have hconv := (convexOn_costJ_gd hT.le hl Y₀ YTd).add_inner_le_of_hasFDerivAt
    (hasFDerivAt_costJ hT.le hl Y₀ YTd Wk) Wstar
  have hdesc := (hasLipschitzGrad_costJ hT.le hl Y₀ YTd).apply_le_add_inner_add_div_norm_sq Wk Wk1
  have hsplit : ⟪gk, Wstar - Wk1⟫_ℝ = ⟪gk, Wstar - Wk⟫_ℝ - ⟪gk, Wk1 - Wk⟫_ℝ := by
    rw [← inner_sub_right]
    congr 1
    abel
  have hgrad_bd : ⟪gk, Wstar - Wk1⟫_ℝ ≤
      costJ T hl Y₀ YTd Wstar - costJ T hl Y₀ YTd Wk1 + (lipConst T l / 2) * ‖Wk1 - Wk‖ ^ 2 := by
    linarith
  have h2α := mul_le_mul_of_nonneg_left hgrad_bd (show 0 ≤ 2 * α by positivity)
  nlinarith [sq_nonneg ‖Wk1 - Wk‖]

/-- Fejér monotonicity of projected gradient descent with respect to the constrained minimizer set
`{W ∈ V | IsMinOn (costJ T hl Y₀ YTd) V W}`. -/
theorem isFejerMonotone_projGdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) (W₀ : L2TSpace T l) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) :
    Metric.IsFejerMonotone {W ∈ V | IsMinOn (costJ T hl Y₀ YTd) V W}
      (projGdSeq hT.le hl Y₀ YTd V W₀ α) := by
  rw [Metric.isFejerMonotone_iff]
  rintro Wstar ⟨hWstar, hmin⟩ k
  rw [dist_eq_norm, dist_eq_norm]
  have hstep := norm_projGdSeq_succ_sub_sq_le_of_isMinOn hT hl Y₀ YTd hV_ne hV_closed hV_conv W₀
    hWstar hα0 hα1 k
  have hmem1 : projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) ∈ V := by
    rw [projGdSeq_succ]
    exact nearestPointProj_mem_L2T hV_ne hV_closed hV_conv _
  have hge : costJ T hl Y₀ YTd Wstar ≤
      costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1)) :=
    hmin hmem1
  have hsq : ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (k + 1) - Wstar‖ ^ 2 ≤
      ‖projGdSeq hT.le hl Y₀ YTd V W₀ α k - Wstar‖ ^ 2 := by
    nlinarith
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa [sq] using hsq)

/-- `O(1 / k)` objective convergence rate for projected gradient descent: for `1 \le k`,
`0 \le \mathcal{J}(W_k) - \mathcal{J}(W_*) \le \|W_0 - W_*\|^2 / (2 \alpha k)`. -/
theorem costJ_projGdSeq_sub_le_rate {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) {W₀ Wstar : L2TSpace T l} (hW₀ : W₀ ∈ V) (hWstar : Wstar ∈ V)
    (hmin : IsMinOn (costJ T hl Y₀ YTd) V Wstar) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) - costJ T hl Y₀ YTd Wstar ∧
      costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) - costJ T hl Y₀ YTd Wstar ≤
        ‖W₀ - Wstar‖ ^ 2 / (2 * α * (k : ℝ)) := by
  have hmemk : projGdSeq hT.le hl Y₀ YTd V W₀ α k ∈ V :=
    projGdSeq_mem hT.le hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ α k
  have hnonneg : 0 ≤ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
      costJ T hl Y₀ YTd Wstar := sub_nonneg.mpr (hmin hmemk)
  refine ⟨hnonneg, ?_⟩
  have hanti := antitone_costJ_projGdSeq hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hα0 hα1
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hden_pos : 0 < 2 * α * (k : ℝ) := by positivity
  have hsum : (k : ℝ) * (2 * α * (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
      costJ T hl Y₀ YTd Wstar)) ≤ ‖W₀ - Wstar‖ ^ 2 := by
    calc (k : ℝ) * (2 * α * (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
            costJ T hl Y₀ YTd Wstar))
        = ∑ _j ∈ Finset.range k,
            2 * α * (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) -
              costJ T hl Y₀ YTd Wstar) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Finset.range k,
            2 * α * (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (j + 1)) -
              costJ T hl Y₀ YTd Wstar) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj1 : j + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
          exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hanti hj1) _) (by positivity)
      _ ≤ ∑ j ∈ Finset.range k,
            (‖projGdSeq hT.le hl Y₀ YTd V W₀ α j - Wstar‖ ^ 2 -
              ‖projGdSeq hT.le hl Y₀ YTd V W₀ α (j + 1) - Wstar‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          linarith [norm_projGdSeq_succ_sub_sq_le_of_isMinOn hT hl Y₀ YTd hV_ne hV_closed hV_conv W₀
            hWstar hα0 hα1 j]
      _ = ‖projGdSeq hT.le hl Y₀ YTd V W₀ α 0 - Wstar‖ ^ 2 -
            ‖projGdSeq hT.le hl Y₀ YTd V W₀ α k - Wstar‖ ^ 2 :=
          Finset.sum_range_sub' (fun j ↦ ‖projGdSeq hT.le hl Y₀ YTd V W₀ α j - Wstar‖ ^ 2) k
      _ ≤ ‖W₀ - Wstar‖ ^ 2 := by
          rw [projGdSeq_zero]
          linarith [sq_nonneg ‖projGdSeq hT.le hl Y₀ YTd V W₀ α k - Wstar‖]
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Objective convergence `\mathcal{J}(W_k) \to \mathcal{J}(W_*)` along projected gradient descent
whenever `W_* ∈ V` is a constrained minimizer. -/
theorem tendsto_costJ_projGdSeq_of_isMinOn {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl)
    (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty) (hV_closed : IsClosed V)
    (hV_conv : Convex ℝ V) {W₀ Wstar : L2TSpace T l} (hW₀ : W₀ ∈ V) (hWstar : Wstar ∈ V)
    (hmin : IsMinOn (costJ T hl Y₀ YTd) V Wstar) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) :
    Tendsto (fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k))
      atTop (𝓝 (costJ T hl Y₀ YTd Wstar)) := by
  have hsub : Tendsto
      (fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α k) - costJ T hl Y₀ YTd Wstar)
      atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ ‖W₀ - Wstar‖ ^ 2 / (2 * α * (k : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (‖W₀ - Wstar‖ ^ 2 / (2 * α)) * ((k : ℝ)⁻¹)) atTop
          (𝓝 ((‖W₀ - Wstar‖ ^ 2 / (2 * α)) * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      rw [mul_zero] at h1
      exact h1.congr fun k ↦ by simp only [div_eq_mul_inv, mul_inv]; ring
    refine squeeze_zero' (Eventually.of_forall fun k ↦ sub_nonneg.mpr
      (hmin (projGdSeq_mem hT.le hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ α k))) ?_ hupper
    filter_upwards [eventually_ge_atTop 1] with k hk
    exact (costJ_projGdSeq_sub_le_rate hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hWstar hmin
      hα0 hα1 hk).2
  have hadd := hsub.add (tendsto_const_nhds (x := costJ T hl Y₀ YTd Wstar))
  rw [zero_add] at hadd
  exact hadd.congr fun k ↦ sub_add_cancel _ _

/-- **Lemma `(ii)` rate bound** (`L471`) on a nonempty closed convex set `V` at `\alpha = 1 / L_T`:
if `\beta` bounds `\|W' - W_*\|` over `V \times \mathrm{argmin}_V \mathcal{J}`, then
`0 \le \mathcal{J}(W_k) - \mathcal{J}(W_*) \le 2 L_T \beta^2 / k` for all `1 \le k`. -/
theorem costJ_projGdSeq_sub_le_rate_of_bound {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) {W₀ Wstar : L2TSpace T l} (hW₀ : W₀ ∈ V)
    (hWstar : Wstar ∈ V) (hmin : IsMinOn (costJ T hl Y₀ YTd) V Wstar) {β : ℝ}
    (hβ : ∀ W' ∈ V, ∀ W'' ∈ {W ∈ V | IsMinOn (costJ T hl Y₀ YTd) V W}, ‖W' - W''‖ ≤ β)
    {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ (1 / lipConst T l) k) -
        costJ T hl Y₀ YTd Wstar ∧
      costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ (1 / lipConst T l) k) -
        costJ T hl Y₀ YTd Wstar ≤
        2 * lipConst T l * β ^ 2 / (k : ℝ) := by
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hrate := costJ_projGdSeq_sub_le_rate hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hWstar hmin
    (one_div_pos.mpr hL) le_rfl hk
  refine ⟨hrate.1, hrate.2.trans ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsq_le : ‖W₀ - Wstar‖ ^ 2 ≤ β ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hβ W₀ hW₀ Wstar ⟨hWstar, hmin⟩) 2
  have heq : ‖W₀ - Wstar‖ ^ 2 / (2 * (1 / lipConst T l) * (k : ℝ)) =
      (lipConst T l / 2) * ‖W₀ - Wstar‖ ^ 2 / (k : ℝ) := by
    field_simp [hL.ne', hk_pos.ne']
  rw [heq]
  exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg β]) hk_pos.le

/-- Weak convergence of projected gradient descent to a constrained minimizer in `V` whenever the
constrained minimizer set `{W ∈ V | IsMinOn (costJ T hl Y₀ YTd) V W}` is nonempty. -/
theorem exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq {T : ℝ} (hT : 0 < T) {l : ℝ} (hl : 0 < l)
    (Y₀ : HEn hl) (YTd : L2Space l) {V : Set (L2TSpace T l)} (hV_ne : V.Nonempty)
    (hV_closed : IsClosed V) (hV_conv : Convex ℝ V) {W₀ : L2TSpace T l} (hW₀ : W₀ ∈ V) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1 / lipConst T l)
    (hne : ({W ∈ V | IsMinOn (costJ T hl Y₀ YTd) V W}).Nonempty) :
    ∃ Wstar ∈ V, IsMinOn (costJ T hl Y₀ YTd) V Wstar ∧
      Tendsto (fun k ↦ toWeakSpace ℝ (L2TSpace T l) (projGdSeq hT.le hl Y₀ YTd V W₀ α k))
        atTop (𝓝 (toWeakSpace ℝ (L2TSpace T l) Wstar)) := by
  let S : Set (L2TSpace T l) := {W ∈ V | IsMinOn (costJ T hl Y₀ YTd) V W}
  have hfejer := isFejerMonotone_projGdSeq hT hl Y₀ YTd hV_ne hV_closed hV_conv W₀ hα0 hα1
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ Wbar : L2TSpace T l,
      Tendsto (fun j ↦ toWeakSpace ℝ (L2TSpace T l) (projGdSeq hT.le hl Y₀ YTd V W₀ α (φ j)))
        atTop (𝓝 (toWeakSpace ℝ (L2TSpace T l) Wbar)) → Wbar ∈ S := by
    intro φ hφ_mono Wbar hφ_lim
    obtain ⟨Wstar₀, hWstar₀_mem, hWstar₀_min⟩ := hne
    have hWbar_mem : Wbar ∈ V :=
      TauCeti.isWeakSeqClosed_iff.mp (hV_closed.isWeakSeqClosed_of_convex hV_conv)
        (fun j ↦ projGdSeq_mem hT.le hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ α (φ j)) hφ_lim
    have hcost_lim : Tendsto (fun j ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (φ j)))
        atTop (𝓝 (costJ T hl Y₀ YTd Wstar₀)) :=
      (tendsto_costJ_projGdSeq_of_isMinOn hT hl Y₀ YTd hV_ne hV_closed hV_conv hW₀ hWstar₀_mem
        hWstar₀_min hα0 hα1).comp hφ_mono.tendsto_atTop
    have hwlsc := (convexOn_costJ_gd hT.le hl Y₀ YTd).isWeakSeqLowerSemicontinuousOn_coe
      isClosed_univ
      ((continuous_costJ hT.le hl Y₀ YTd).lowerSemicontinuous.lowerSemicontinuousOn univ)
    have hle_ereal : (costJ T hl Y₀ YTd Wbar : EReal) ≤ (costJ T hl Y₀ YTd Wstar₀ : EReal) := by
      have h1 := TauCeti.isWeakSeqLowerSemicontinuousOn_iff.mp hwlsc
        (mem_univ Wbar) (fun j ↦ mem_univ _) hφ_lim
      have h2 : liminf
          (fun j ↦ (costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd V W₀ α (φ j)) : EReal)) atTop =
          (costJ T hl Y₀ YTd Wstar₀ : EReal) :=
        ((continuous_coe_real_ereal.tendsto _).comp hcost_lim).liminf_eq
      exact h2 ▸ h1
    have hle : costJ T hl Y₀ YTd Wbar ≤ costJ T hl Y₀ YTd Wstar₀ :=
      EReal.coe_le_coe_iff.mp hle_ereal
    exact ⟨hWbar_mem, fun W hW ↦ hle.trans (hWstar₀_min hW)⟩
  obtain ⟨Wstar, ⟨⟨hWstar_mem, hWstar_min⟩, hlim⟩, -⟩ :=
    hfejer.existsUnique_mem_and_tendsto_toWeakSpace hne hcluster
  exact ⟨Wstar, hWstar_mem, hWstar_min, hlim⟩

/-- **Unconditional weak convergence on `\mathcal{U}_{\mathrm{ad}}` (repaired Lemma `(ii)`,
`L469–L473`)**: for `Fmin \le Fmax`, `Gmin \le Gmax`, `0 < \alpha \le 1 / L_T`, and any initial
control `W₀ ∈ \mathcal{U}_{\mathrm{ad}}`, projected gradient descent converges weakly to a
quasi-solution `W_* ∈ \mathcal{U}_{\mathrm{ad}}^*`, and its objective values converge to
`\mathcal{J}(W_*)`. -/
theorem exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq_admissibleSet {T : ℝ} (hT : 0 < T)
    {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) {Fmin Fmax Gmin Gmax : ℝ}
    (hF : Fmin ≤ Fmax) (hG : Gmin ≤ Gmax) {W₀ : L2TSpace T l}
    (hW₀ : W₀ ∈ admissibleSet T l Fmin Fmax Gmin Gmax) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1 / lipConst T l) :
    ∃ Wstar ∈ admissibleSet T l Fmin Fmax Gmin Gmax,
      IsMinOn (costJ T hl Y₀ YTd) (admissibleSet T l Fmin Fmax Gmin Gmax) Wstar ∧
      Tendsto
        (fun k ↦ toWeakSpace ℝ (L2TSpace T l)
          (projGdSeq hT.le hl Y₀ YTd (admissibleSet T l Fmin Fmax Gmin Gmax) W₀ α k))
        atTop (𝓝 (toWeakSpace ℝ (L2TSpace T l) Wstar)) ∧
      Tendsto
        (fun k ↦ costJ T hl Y₀ YTd
          (projGdSeq hT.le hl Y₀ YTd (admissibleSet T l Fmin Fmax Gmin Gmax) W₀ α k))
        atTop (𝓝 (costJ T hl Y₀ YTd Wstar)) := by
  let Uad := admissibleSet T l Fmin Fmax Gmin Gmax
  have hne_U : Uad.Nonempty := nonempty_admissibleSet hF hG
  have hcl_U : IsClosed Uad := isClosed_admissibleSet T l Fmin Fmax Gmin Gmax
  have hcv_U : Convex ℝ Uad := convex_admissibleSet T l Fmin Fmax Gmin Gmax
  have hbdd_U : Bornology.IsBounded Uad := isBounded_admissibleSet hT.le hl.le
  have hwlsc_U :=
    ((convexOn_costJ_gd hT.le hl Y₀ YTd).subset (subset_univ Uad)
      hcv_U).isWeakSeqLowerSemicontinuousOn_coe hcl_U
      ((continuous_costJ hT.le hl Y₀ YTd).lowerSemicontinuous.lowerSemicontinuousOn Uad)
  obtain ⟨Wex, hWex_mem, hWex_min_ereal, _⟩ :=
    TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hne_U
      (hcl_U.isWeakSeqClosed_of_convex hcv_U) hwlsc_U (Or.inl hbdd_U)
  have hne_min : ({W ∈ Uad | IsMinOn (costJ T hl Y₀ YTd) Uad W}).Nonempty :=
    ⟨Wex, hWex_mem, fun W hW ↦ EReal.coe_le_coe_iff.mp (hWex_min_ereal hW)⟩
  obtain ⟨Wstar, hWstar_mem, hWstar_min, hweak⟩ :=
    exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq hT hl Y₀ YTd hne_U hcl_U hcv_U hW₀ hα0 hα1
      hne_min
  exact ⟨Wstar, hWstar_mem, hWstar_min, hweak,
    tendsto_costJ_projGdSeq_of_isMinOn hT hl Y₀ YTd hne_U hcl_U hcv_U hW₀ hWstar_mem hWstar_min
      hα0 hα1⟩

/-- **Unconditional weak convergence and `2 L_T \beta^2 / k` rate on `\mathcal{U}_{\mathrm{ad}}`
at `\alpha = 1 / L_T`** (`L469–L473`), with
`\beta = \sup \{ \|W' - W_*\| : W' \in \mathcal{U}_{\mathrm{ad}},\;
W_* \in \mathcal{U}_{\mathrm{ad}}^* \}`. -/
theorem exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq_admissibleSet_rate {T : ℝ} (hT : 0 < T)
    {l : ℝ} (hl : 0 < l) (Y₀ : HEn hl) (YTd : L2Space l) {Fmin Fmax Gmin Gmax : ℝ}
    (hF : Fmin ≤ Fmax) (hG : Gmin ≤ Gmax) {W₀ : L2TSpace T l}
    (hW₀ : W₀ ∈ admissibleSet T l Fmin Fmax Gmin Gmax) :
    let Uad := admissibleSet T l Fmin Fmax Gmin Gmax
    let β : ℝ :=
      sSup {r : ℝ | ∃ W' ∈ Uad, ∃ W'' ∈ {W ∈ Uad | IsMinOn (costJ T hl Y₀ YTd) Uad W},
        r = ‖W' - W''‖}
    ∃ Wstar ∈ Uad,
      IsMinOn (costJ T hl Y₀ YTd) Uad Wstar ∧
      Tendsto
        (fun k ↦ toWeakSpace ℝ (L2TSpace T l)
          (projGdSeq hT.le hl Y₀ YTd Uad W₀ (1 / lipConst T l) k))
        atTop (𝓝 (toWeakSpace ℝ (L2TSpace T l) Wstar)) ∧
      Tendsto
        (fun k ↦ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd Uad W₀ (1 / lipConst T l) k))
        atTop (𝓝 (costJ T hl Y₀ YTd Wstar)) ∧
      ∀ k : ℕ, 1 ≤ k →
        0 ≤ costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd Uad W₀ (1 / lipConst T l) k) -
            costJ T hl Y₀ YTd Wstar ∧
        costJ T hl Y₀ YTd (projGdSeq hT.le hl Y₀ YTd Uad W₀ (1 / lipConst T l) k) -
            costJ T hl Y₀ YTd Wstar ≤
          2 * lipConst T l * β ^ 2 / (k : ℝ) := by
  intro Uad β
  have hL : 0 < lipConst T l := lipConst_pos hT hl
  have hne_U : Uad.Nonempty := nonempty_admissibleSet hF hG
  have hcl_U : IsClosed Uad := isClosed_admissibleSet T l Fmin Fmax Gmin Gmax
  have hcv_U : Convex ℝ Uad := convex_admissibleSet T l Fmin Fmax Gmin Gmax
  have hbdd_U : Bornology.IsBounded Uad := isBounded_admissibleSet hT.le hl.le
  obtain ⟨Wstar, hWstar_mem, hWstar_min, hweak, hcost⟩ :=
    exists_isMinOn_and_tendsto_toWeakSpace_projGdSeq_admissibleSet hT hl Y₀ YTd hF hG hW₀
      (one_div_pos.mpr hL) le_rfl
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : L2TSpace T l)).mp hbdd_U
  have hR_norm : ∀ W ∈ Uad, ‖W‖ ≤ R := fun W hW ↦ by
    have hmem := hR hW
    rwa [Metric.mem_closedBall, dist_zero_right] at hmem
  have hbdd_above : BddAbove
      {r : ℝ | ∃ W' ∈ Uad, ∃ W'' ∈ {W ∈ Uad | IsMinOn (costJ T hl Y₀ YTd) Uad W},
        r = ‖W' - W''‖} := by
    refine ⟨R + R, ?_⟩
    rintro _ ⟨W', hW', W'', ⟨hW'', _⟩, rfl⟩
    calc ‖W' - W''‖ ≤ ‖W'‖ + ‖W''‖ := norm_sub_le W' W''
      _ ≤ R + R := add_le_add (hR_norm W' hW') (hR_norm W'' hW'')
  have hβ : ∀ W' ∈ Uad, ∀ W'' ∈ {W ∈ Uad | IsMinOn (costJ T hl Y₀ YTd) Uad W},
      ‖W' - W''‖ ≤ β := fun W' hW' W'' hW'' ↦
    le_csSup hbdd_above ⟨W', hW', W'', hW'', rfl⟩
  refine ⟨Wstar, hWstar_mem, hWstar_min, hweak, hcost, fun k hk ↦ ?_⟩
  exact costJ_projGdSeq_sub_le_rate_of_bound hT hl Y₀ YTd hne_U hcl_U hcv_U hW₀ hWstar_mem
    hWstar_min hβ hk

end Papers.arxiv_2201_00580

end
