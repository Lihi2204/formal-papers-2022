module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2204_07021.BiasVariance
public import Papers.arxiv_2204_07021.WlsBasic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction Error Estimation, Leave-One-Out Identity, and Adjustment Interpretation

Formalizes Equation (4.7) (`\label{eq: ErrR_decomposition}`), Section 5
(`\label{sec: pred_err_est}`), and Appendix A.7 (`\label{thm: adjustment_interpretation}` proof)
of Luan, Lee, and Zhu (`arXiv:2204.07021v1`):
- Excess bias $\Delta B_X$ and the four-part decomposition of out-of-sample prediction error
  $\mathrm{wErrR}_X$ (`\label{eq: ErrR_decomposition}`).
- Exact leave-one-out cross-validation (LOOCV) Gram invertibility characterization
  ($\det((X^{-i})^{\mathsf{T}} Q^{-i} X^{-i}) \neq 0 \iff 1 - h_{ii} \neq 0$) and Craven–Wahba
  residual shortcut $v_i - (h_i^{-i})^{\mathsf{T}} v^{-i} = (v_i - (H v)_i) / (1 - h_{ii})$ for
  weighted least squares on genuine leave-$i$-out submatrices $(X^{-i}, q^{-i}, v^{-i})$.
- Excess-bias proxy $\frac{1}{n} \mu^{\mathsf{T}} A \mu$, unbiased estimator
  $\hat{\delta} = \frac{1}{n} y^{\mathsf{T}} A y -
  \frac{1}{n} \sigma_\varepsilon^2 \mathrm{tr}(A T)$,
  positive-part truncation $\hat{\delta}_+ = \max(\hat{\delta}, 0)$, out-of-sample risk estimator
  $\widehat{\mathrm{wErrR}} = \widehat{\mathrm{wErrR}}_{\mathrm{loocv}} +
  \frac{1}{n} \sigma_\varepsilon^2 \xi_X$ (`\label{eq: ErrR_hat}`), and variance-difference
  interpretation of $\frac{1}{n} \sigma_\varepsilon^2 \xi_X$
  (`\label{thm: adjustment_interpretation}` and Appendix A.7), proved both for general linear
  procedures and directly for refitted leave-one-out WLS models.
- LOOCV and synthetic-data Monte Carlo estimators of $\mathrm{df}_{\mathrm{R}}$ (Section 5.2),
  unbiasedness of $\widehat{\mathrm{df}}_{\mathrm{R}}$ under matching synthetic covariate moments,
  and the exact OLS prediction error $\mathrm{ErrR}_X = 1 + \mathrm{tr}((X^{\mathsf{T}} X)^{-1})$
  for the Section 5.2 isotropic linear model example.

## Main declarations

- `Papers.«arxiv-2204.07021».excessBias`,
  `Papers.«arxiv-2204.07021».wErrR_decomposition`: excess bias $\Delta B_X$ and full decomposition
  of $\mathrm{wErrR}_X$ (`\label{eq: ErrR_decomposition}`).
- `Papers.«arxiv-2204.07021».deleteObsDesign`,
  `Papers.«arxiv-2204.07021».wlsLoocvHatVec`,
  `Papers.«arxiv-2204.07021».wlsLoocvPred`,
  `Papers.«arxiv-2204.07021».isUnit_det_wlsGram_deleteObsDesign_iff`,
  `Papers.«arxiv-2204.07021».wls_loocv_residual_eq`: leave-$i$-out WLS operators, invertibility
  equivalence, and Craven–Wahba LOOCV residual identity.
- `Papers.«arxiv-2204.07021».loocvDiagD`,
  `Papers.«arxiv-2204.07021».loocvMatrixA`,
  `Papers.«arxiv-2204.07021».deltaHat`,
  `Papers.«arxiv-2204.07021».deltaHatPos`,
  `Papers.«arxiv-2204.07021».expectation_deltaHat`: LOOCV excess-bias matrices $D$ and $A$,
  estimator $\hat{\delta}$, truncated $\hat{\delta}_+$, and unbiasedness for
  $\frac{1}{n} \mu^{\mathsf{T}} A \mu$.
- `Papers.«arxiv-2204.07021».wErrRLoocv`,
  `Papers.«arxiv-2204.07021».loocvAdjustmentXi`,
  `Papers.«arxiv-2204.07021».wErrRHat`,
  `Papers.«arxiv-2204.07021».wErrRHat_eq_wErrRLoocv_add_xi`,
  `Papers.«arxiv-2204.07021».adjustment_term_interpretation`,
  `Papers.«arxiv-2204.07021».adjustment_term_interpretation_wls`: risk estimator decomposition
  (`\label{eq: ErrR_hat}`) and variance interpretation of $\frac{1}{n}\sigma_\varepsilon^2 \xi_X$
  (`\label{thm: adjustment_interpretation}`).
- `Papers.«arxiv-2204.07021».dfRHatLoocv`,
  `Papers.«arxiv-2204.07021».dfRHatSynthetic`,
  `Papers.«arxiv-2204.07021».expectation_dfRHatSynthetic`,
  `Papers.«arxiv-2204.07021».ols_errR_wellSpecified_isotropic`: Section 5.2
  $\mathrm{df}_{\mathrm{R}}$ estimators and exact OLS risk formula.

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Equation `\label{eq: ErrR_decomposition}` (line 482): `excessBias`, `wErrR_decomposition`.
- Section 5.1 (lines 495–532, `\label{eq: ErrR_hat}`): `deleteObsDesign`, `deleteObsVec`,
  `wlsLoocvHatVec`, `wlsLoocvPred`, `isUnit_det_wlsGram_deleteObsDesign_iff`,
  `wls_loocv_residual_eq`, `loocvDiagD`, `loocvMatrixA`, `loocvExcessBiasProxy_eq_quadForm`,
  `loocvExcessBiasProxy_wls_eq_quadForm`, `deltaHat`, `expectation_deltaHat`, `deltaHatPos`,
  `deltaHat_le_deltaHatPos`, `wErrRLoocv`, `loocvAdjustmentXi`, `wErrRHat`, `wErrRHatPos`,
  `wErrRHat_eq_wErrRLoocv_add_xi`, `wErrRHat_wls_eq_loocv_add_xi`.
- `\label{thm: adjustment_interpretation}` (lines 519–525) and Appendix A.7 (lines 967–1001):
  `sigmaSq_mul_trace_loocvMatrixA_eq_sum_variance_diff`,
  `dfRLinear_eq_prediction_error_variance_form`, `adjustment_term_interpretation`,
  `adjustment_term_interpretation_wls`, `loocv_wls_nonvacuity_witness`.
- Section 5.2 (`\label{subsec: estimate_dfR_summary}`, lines 534–555):
  `dfRHatLoocv`, `dfRHatSynthetic`, `expectation_dfRHatSynthetic`,
  `ols_errR_wellSpecified_isotropic`.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### Excess Bias $\Delta B_X$ and Full Decomposition of $\mathrm{wErrR}_X$ -/

section ExcessBiasDecomposition

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Excess bias $\Delta B_X = \mathbb{E}[w_\ast (\mu_\ast - h_\ast^{\mathsf{T}} \mu)^2 \mid X] -
\frac{1}{n} \|\mu - H \mu\|_W^2$ (Sections 3.2 and 4.2). -/
def excessBias (Q : Measure Ω') (H : Matrix ι ι ℝ) (w μ : ι → ℝ)
    (wStar μStar : Ω' → ℝ) (hStar : Ω' → ι → ℝ) : ℝ :=
  (∫ x, wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2 ∂Q) -
    weightedNormSq (Matrix.diagonal w) (μ - H *ᵥ μ) / (Fintype.card ι : ℝ)

/-- Definitional equation for `excessBias`. -/
lemma excessBias_def (Q : Measure Ω') (H : Matrix ι ι ℝ) (w μ : ι → ℝ)
    (wStar μStar : Ω' → ℝ) (hStar : Ω' → ι → ℝ) :
    excessBias Q H w μ wStar μStar hStar =
      (∫ x, wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2 ∂Q) -
        weightedNormSq (Matrix.diagonal w) (μ - H *ᵥ μ) / (Fintype.card ι : ℝ) := rfl

/-- **Decomposition of weighted out-of-sample prediction error**
(Equation `\label{eq: ErrR_decomposition}`, line 482):
$$\mathrm{wErrR}_X = \mathrm{wErrT}_X + \sigma_\varepsilon^2
  \left(\mathbb{E}[w_\ast \tau_\ast] - \frac{1}{n}\sum_{i=1}^n w_i \tau_i\right) +
  \Delta B_X + \frac{2}{n} \bar{w} \sigma_\varepsilon^2 \mathrm{df}_{\mathrm{R}}.$$ -/
theorem wErrR_decomposition [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P]
    {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hw : meanVal w ≠ 0)
    {wStar τStar μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_bias : Integrable (fun x ↦ wStar x * (μStar x - hStar x ⬝ᵥ μ) ^ 2) Q)
    (hint_var : Integrable (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) Q) :
    ∫ x, (∫ ω, wStar x * ((μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P) ∂Q =
      (∫ ω, wErrT w (fun i ↦ μ i + ε i ω) (H *ᵥ (fun i ↦ μ i + ε i ω)) ∂P) +
        σSq * ((∫ x, wStar x * τStar x ∂Q) - (∑ i : ι, w i * τ i) / (Fintype.card ι : ℝ)) +
        excessBias Q H w μ wStar μStar hStar +
        (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq *
          dfRLinear H τ w
            (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) := by
  have hopt := wOptR_decomposition hw H hL2 hL2Star hmean hmeanStar hvar hvarStar huncorr
    hindepStar hint_irred hint_bias hint_var
  rw [excessBias_def]
  linarith

end ExcessBiasDecomposition

/-! ### Leave-One-Out Cross Validation (LOOCV) Shortcut for WLS (Section 5.1) -/

section DeleteObsDefs

variable {ι κ : Type*}

/-- Design matrix $X^{-i} \in \mathbb{R}^{(\iota \setminus \{i\}) \times \kappa}$ with the $i$-th
observation deleted (Section 5.1, line 496). -/
def deleteObsDesign (X : Matrix ι κ ℝ) (i : ι) : Matrix {j : ι // j ≠ i} κ ℝ :=
  Matrix.of fun j k ↦ X j.1 k

/-- Definitional equation for `deleteObsDesign`. -/
@[simp, grind =]
lemma deleteObsDesign_apply (X : Matrix ι κ ℝ) (i : ι) (j : {j : ι // j ≠ i}) (k : κ) :
    deleteObsDesign X i j k = X j.1 k := rfl

/-- Vector $v^{-i} \in \mathbb{R}^{\iota \setminus \{i\}}$ with the $i$-th entry deleted. -/
def deleteObsVec (v : ι → ℝ) (i : ι) : {j : ι // j ≠ i} → ℝ :=
  fun j ↦ v j.1

/-- Definitional equation for `deleteObsVec`. -/
@[simp, grind =]
lemma deleteObsVec_apply (v : ι → ℝ) (i : ι) (j : {j : ι // j ≠ i}) :
    deleteObsVec v i j = v j.1 := rfl

end DeleteObsDefs

section DeleteObsDowndate

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

/-- Rank-one downdate identity for the leave-$i$-out WLS Gram matrix:
$(X^{-i})^{\mathsf{T}} Q^{-i} X^{-i} = X^{\mathsf{T}} Q X - q_i x_i x_i^{\mathsf{T}}$. -/
lemma wlsGram_deleteObsDesign (X : Matrix ι κ ℝ) (q : ι → ℝ) (i : ι) :
    wlsGram (deleteObsDesign X i) (deleteObsVec q i) =
      wlsGram X q - q i • Matrix.vecMulVec (fun k ↦ X i k) (fun k ↦ X i k) := by
  ext a b
  have h1 : wlsGram (deleteObsDesign X i) (deleteObsVec q i) a b =
      ∑ j : {j : ι // j ≠ i}, q j.1 * X j.1 a * X j.1 b := by
    rw [wlsGram_def, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal (deleteObsVec q i) * deleteObsDesign X i =
        Matrix.of fun j k ↦ q j.1 * X j.1 k := by
      ext j k
      exact Matrix.diagonal_mul (deleteObsVec q i) (deleteObsDesign X i) j k
    rw [hdiag]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, deleteObsDesign_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2 : wlsGram X q a b = ∑ j : ι, q j * X j a * X j b := by
    rw [wlsGram_def, Matrix.mul_assoc]
    have hdiag : Matrix.diagonal q * X = Matrix.of fun j k ↦ q j * X j k := by
      ext j k
      exact Matrix.diagonal_mul q X j k
    rw [hdiag]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [h1, Matrix.sub_apply, h2, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  have hsplit : ∑ j : ι, q j * X j a * X j b =
      q i * X i a * X i b + ∑ j ∈ Finset.univ.erase i, q j * X j a * X j b := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ q j * X j a * X j b) (Finset.mem_univ i)]
  have hsub_sum : ∑ j : {j : ι // j ≠ i}, q j.1 * X j.1 a * X j.1 b =
      ∑ j ∈ Finset.univ.erase i, q j * X j a * X j b := by
    refine Finset.sum_bij (fun (j : {j : ι // j ≠ i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, hsub_sum]
  ring

/-- Rank-one downdate identity for the leave-$i$-out right-hand normal vector:
$(X^{-i})^{\mathsf{T}} Q^{-i} v^{-i} = X^{\mathsf{T}} Q v - (q_i v_i) x_i$. -/
lemma transpose_mulVec_deleteObsDesign (X : Matrix ι κ ℝ) (q v : ι → ℝ) (i : ι) :
    (deleteObsDesign X i)ᵀ *ᵥ (Matrix.diagonal (deleteObsVec q i) *ᵥ deleteObsVec v i) =
      Xᵀ *ᵥ (Matrix.diagonal q *ᵥ v) - (q i * v i) • fun k ↦ X i k := by
  have hd1 : Matrix.diagonal (deleteObsVec q i) *ᵥ deleteObsVec v i =
      fun j ↦ q j.1 * v j.1 := funext fun j ↦ Matrix.mulVec_diagonal _ _ j
  have hd2 : Matrix.diagonal q *ᵥ v = fun j ↦ q j * v j :=
    funext fun j ↦ Matrix.mulVec_diagonal _ _ j
  rw [hd1, hd2]
  ext k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    deleteObsDesign_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have hsplit : ∑ j : ι, X j k * (q j * v j) =
      X i k * (q i * v i) + ∑ j ∈ Finset.univ.erase i, X j k * (q j * v j) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ X j k * (q j * v j)) (Finset.mem_univ i)]
  have hsub_sum : ∑ j : {j : ι // j ≠ i}, X j.1 k * (q j.1 * v j.1) =
      ∑ j ∈ Finset.univ.erase i, X j k * (q j * v j) := by
    refine Finset.sum_bij (fun (j : {j : ι // j ≠ i}) _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩)
      (fun j₁ _ j₂ _ h ↦ Subtype.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_erase.mp hj).1⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, hsub_sum]
  ring

end DeleteObsDowndate

private lemma vecMulVec_mulVec_apply_eq {κ : Type*} [Fintype κ] (u v w : κ → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext a
  simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

section WlsLoocvIdentity

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- Leave-$i$-out WLS hat vector $h_i^{-i}$ evaluated at $x_i$ based on $(X^{-i}, q^{-i})$
(Section 5.1, line 496). -/
def wlsLoocvHatVec (X : Matrix ι κ ℝ) (q : ι → ℝ) (i : ι) : {j : ι // j ≠ i} → ℝ :=
  wlsHatVec (deleteObsDesign X i) (deleteObsVec q i) (fun k ↦ X i k)

/-- Definitional equation for `wlsLoocvHatVec`. -/
lemma wlsLoocvHatVec_def (X : Matrix ι κ ℝ) (q : ι → ℝ) (i : ι) :
    wlsLoocvHatVec X q i =
      wlsHatVec (deleteObsDesign X i) (deleteObsVec q i) (fun k ↦ X i k) := rfl

/-- Leave-$i$-out WLS prediction
$(h_i^{-i})^{\mathsf{T}} v^{-i} = x_i^{\mathsf{T}} \hat{\beta}^{-i}(v)$ at $x_i$. -/
def wlsLoocvPred (X : Matrix ι κ ℝ) (q v : ι → ℝ) (i : ι) : ℝ :=
  wlsLoocvHatVec X q i ⬝ᵥ deleteObsVec v i

/-- Definitional equation for `wlsLoocvPred`. -/
lemma wlsLoocvPred_def (X : Matrix ι κ ℝ) (q v : ι → ℝ) (i : ι) :
    wlsLoocvPred X q v i = wlsLoocvHatVec X q i ⬝ᵥ deleteObsVec v i := rfl

/-- Diagonal leverage entry of the WLS hat matrix:
$h_{ii} = q_i x_i^{\mathsf{T}} (X^{\mathsf{T}} Q X)^{-1} x_i$. -/
lemma wlsHatMatrix_diag_eq (X : Matrix ι κ ℝ) (q : ι → ℝ) (i : ι) :
    wlsHatMatrix X q i i =
      q i * ((fun k ↦ X i k) ⬝ᵥ ((wlsGram X q)⁻¹ *ᵥ fun k ↦ X i k)) := by
  rw [wlsHatMatrix_def, Matrix.mul_diagonal, mul_comm]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma wlsGram_deleteObsDesign_mulVec_inv_row {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) (i : ι) :
    let x : κ → ℝ := fun k ↦ X i k
    wlsGram (deleteObsDesign X i) (deleteObsVec q i) *ᵥ ((wlsGram X q)⁻¹ *ᵥ x) =
      (1 - wlsHatMatrix X q i i) • x := by
  intro x
  rw [wlsGram_deleteObsDesign, Matrix.sub_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hG, Matrix.one_mulVec, Matrix.smul_mulVec,
    vecMulVec_mulVec_apply_eq, smul_smul, ← wlsHatMatrix_diag_eq]
  ext k
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Exact invertibility characterization for the leave-$i$-out WLS Gram matrix**:
when $X^{\mathsf{T}} Q X$ is invertible, $(X^{-i})^{\mathsf{T}} Q^{-i} X^{-i}$ is invertible if and
only if $1 - h_{ii} \neq 0$. -/
theorem isUnit_det_wlsGram_deleteObsDesign_iff {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) (i : ι) :
    IsUnit (wlsGram (deleteObsDesign X i) (deleteObsVec q i)).det ↔
      1 - wlsHatMatrix X q i i ≠ 0 := by
  set G := wlsGram X q
  set Gminus := wlsGram (deleteObsDesign X i) (deleteObsVec q i)
  set x : κ → ℝ := fun k ↦ X i k
  set u : κ → ℝ := G⁻¹ *ᵥ x
  constructor
  · intro hGm hzero
    have hh1 : wlsHatMatrix X q i i = 1 := by linarith
    have hu_ne : u ≠ 0 := by
      intro hu0
      have hdiag := wlsHatMatrix_diag_eq X q i
      change wlsHatMatrix X q i i = q i * (x ⬝ᵥ u) at hdiag
      rw [hu0, dotProduct_zero, mul_zero] at hdiag
      linarith
    have hGu0 : Gminus *ᵥ u = 0 := by
      have hact := wlsGram_deleteObsDesign_mulVec_inv_row hG i
      change Gminus *ᵥ u = (1 - wlsHatMatrix X q i i) • x at hact
      rw [hzero, zero_smul] at hact
      exact hact
    have hu_zero : u = 0 := by
      calc u = (Gminus⁻¹ * Gminus) *ᵥ u := by rw [Matrix.nonsing_inv_mul _ hGm, Matrix.one_mulVec]
        _ = Gminus⁻¹ *ᵥ (Gminus *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hGu0, Matrix.mulVec_zero]
    exact hu_ne hu_zero
  · intro hii
    have hGinv_symm : G⁻¹ᵀ = G⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, (wlsGram_isSymm X q).eq]
    set B : Matrix κ κ ℝ := G⁻¹ + (q i / (1 - wlsHatMatrix X q i i)) • Matrix.vecMulVec u u
    have hmul : Gminus * B = 1 := by
      have hpart1 : Gminus * G⁻¹ = 1 - q i • Matrix.vecMulVec x u := by
        rw [show Gminus = G - q i • Matrix.vecMulVec x x from wlsGram_deleteObsDesign X q i,
          Matrix.sub_mul, Matrix.mul_nonsing_inv _ hG, Matrix.smul_mul]
        congr 2
        ext a b
        simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, u, Matrix.mulVec, dotProduct]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hsym_bk : G⁻¹ k b = G⁻¹ b k := by
          rw [← hGinv_symm, Matrix.transpose_apply, hGinv_symm]
        rw [hsym_bk]
        ring
      have hpart2 : Gminus * Matrix.vecMulVec u u =
          (1 - wlsHatMatrix X q i i) • Matrix.vecMulVec x u := by
        have hact := wlsGram_deleteObsDesign_mulVec_inv_row hG i
        change Gminus *ᵥ u = (1 - wlsHatMatrix X q i i) • x at hact
        ext a b
        have hcol : (Gminus * Matrix.vecMulVec u u) a b = (Gminus *ᵥ u) a * u b := by
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
            Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hcol, hact]
        simp [Matrix.vecMulVec_apply, smul_eq_mul, mul_assoc]
      calc Gminus * B
          = Gminus * G⁻¹ + (q i / (1 - wlsHatMatrix X q i i)) • (Gminus * Matrix.vecMulVec u u) :=
            by simp only [B, Matrix.mul_add, Matrix.mul_smul]
        _ = (1 - q i • Matrix.vecMulVec x u) +
              (q i / (1 - wlsHatMatrix X q i i)) •
                ((1 - wlsHatMatrix X q i i) • Matrix.vecMulVec x u) := by rw [hpart1, hpart2]
        _ = 1 := by
            rw [smul_smul, div_mul_cancel₀ _ hii]
            abel
    have hdet : Gminus.det * B.det = 1 := by
      rw [← Matrix.det_mul, hmul, Matrix.det_one]
    exact isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, zero_mul] at hdet; exact zero_ne_one hdet

/-- **Craven–Wahba (1978) LOOCV residual shortcut for WLS** (Section 5.1, line 500):
for any vector $v : \iota \to \mathbb{R}$ (applying equally to observed responses $y$ and mean
vectors $\mu$), when $X^{\mathsf{T}} Q X$ is invertible and $1 - h_{ii} \neq 0$,
$$v_i - (h_i^{-i})^{\mathsf{T}} v^{-i} = \frac{v_i - (H v)_i}{1 - h_{ii}}.$$ -/
theorem wls_loocv_residual_eq {X : Matrix ι κ ℝ} {q : ι → ℝ}
    (hG : IsUnit (wlsGram X q).det) {i : ι} (hii : 1 - wlsHatMatrix X q i i ≠ 0)
    (v : ι → ℝ) :
    v i - wlsLoocvPred X q v i =
      (v i - (wlsHatMatrix X q *ᵥ v) i) / (1 - wlsHatMatrix X q i i) := by
  have hGm : IsUnit (wlsGram (deleteObsDesign X i) (deleteObsVec q i)).det :=
    (isUnit_det_wlsGram_deleteObsDesign_iff hG i).mpr hii
  set G := wlsGram X q
  set Gminus := wlsGram (deleteObsDesign X i) (deleteObsVec q i)
  set x : κ → ℝ := fun k ↦ X i k
  set u : κ → ℝ := G⁻¹ *ᵥ x
  set β := wlsEstimate X q v
  set βminus := wlsEstimate (deleteObsDesign X i) (deleteObsVec q i) (deleteObsVec v i)
  have hfit_full : (wlsHatMatrix X q *ᵥ v) i = x ⬝ᵥ β := by
    rw [wlsHatMatrix_mulVec]
    simp [Matrix.mulVec, dotProduct, x, β]
  have hfit_minus : wlsLoocvPred X q v i = x ⬝ᵥ βminus := by
    rw [wlsLoocvPred_def, wlsLoocvHatVec_def, wlsHatVec_dotProduct]
  have hnorm_full : G *ᵥ β = Xᵀ *ᵥ (Matrix.diagonal q *ᵥ v) :=
    wlsGram_mulVec_wlsEstimate hG v
  have hnorm_minus : Gminus *ᵥ βminus =
      Xᵀ *ᵥ (Matrix.diagonal q *ᵥ v) - (q i * v i) • x := by
    rw [wlsGram_mulVec_wlsEstimate hGm, transpose_mulVec_deleteObsDesign]
  have hGm_full : Gminus *ᵥ β =
      Xᵀ *ᵥ (Matrix.diagonal q *ᵥ v) - (q i * (x ⬝ᵥ β)) • x := by
    rw [show Gminus = G - q i • Matrix.vecMulVec x x from wlsGram_deleteObsDesign X q i,
      Matrix.sub_mulVec, hnorm_full, Matrix.smul_mulVec, vecMulVec_mulVec_apply_eq, smul_smul]
  have hdiff_eq : Gminus *ᵥ (β - βminus) = (q i * (v i - x ⬝ᵥ β)) • x := by
    rw [Matrix.mulVec_sub, hGm_full, hnorm_minus]
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hu_eq : Gminus *ᵥ (((q i * (v i - x ⬝ᵥ β)) / (1 - wlsHatMatrix X q i i)) • u) =
      (q i * (v i - x ⬝ᵥ β)) • x := by
    rw [Matrix.mulVec_smul]
    have hact := wlsGram_deleteObsDesign_mulVec_inv_row hG i
    change Gminus *ᵥ u = (1 - wlsHatMatrix X q i i) • x at hact
    rw [hact, smul_smul, div_mul_cancel₀ _ hii]
  have hβ_diff : β - βminus = ((q i * (v i - x ⬝ᵥ β)) / (1 - wlsHatMatrix X q i i)) • u := by
    calc β - βminus
        = Gminus⁻¹ *ᵥ (Gminus *ᵥ (β - βminus)) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGm, Matrix.one_mulVec]
      _ = Gminus⁻¹ *ᵥ
            (Gminus *ᵥ (((q i * (v i - x ⬝ᵥ β)) / (1 - wlsHatMatrix X q i i)) • u)) := by
          rw [hdiff_eq, hu_eq]
      _ = ((q i * (v i - x ⬝ᵥ β)) / (1 - wlsHatMatrix X q i i)) • u := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGm, Matrix.one_mulVec]
  have hdot_diff : x ⬝ᵥ β - x ⬝ᵥ βminus =
      (wlsHatMatrix X q i i / (1 - wlsHatMatrix X q i i)) * (v i - x ⬝ᵥ β) := by
    rw [← dotProduct_sub, hβ_diff, dotProduct_smul, smul_eq_mul]
    have hdiag := wlsHatMatrix_diag_eq X q i
    change wlsHatMatrix X q i i = q i * (x ⬝ᵥ u) at hdiag
    field_simp [hii]
    rw [hdiag]
    ring
  rw [hfit_minus, hfit_full]
  field_simp [hii]
  have hdot_mul : (x ⬝ᵥ β - x ⬝ᵥ βminus) * (1 - wlsHatMatrix X q i i) =
      wlsHatMatrix X q i i * (v i - x ⬝ᵥ β) := by
    rw [hdot_diff]
    field_simp [hii]
  linarith

end WlsLoocvIdentity

/-! ### Excess-Bias Estimator $\hat{\delta}$, Truncation $\hat{\delta}_+$, and Risk Estimator
$\widehat{\mathrm{wErrR}}$ -/

section LoocvDiagD

variable {ι : Type*} [DecidableEq ι]

/-- Diagonal LOOCV weight-inflation matrix $D = \mathrm{diag}(w_i / (1 - h_{ii})^2 - w_i)$
(Section 5.1, line 510). -/
def loocvDiagD (H : Matrix ι ι ℝ) (w : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ w i / (1 - H i i) ^ 2 - w i

/-- Definitional equation for `loocvDiagD`. -/
lemma loocvDiagD_def (H : Matrix ι ι ℝ) (w : ι → ℝ) :
    loocvDiagD H w = Matrix.diagonal fun i ↦ w i / (1 - H i i) ^ 2 - w i := rfl

lemma loocvDiagD_isSymm (H : Matrix ι ι ℝ) (w : ι → ℝ) : (loocvDiagD H w).IsSymm :=
  Matrix.isSymm_diagonal _

end LoocvDiagD

section ExcessBiasAndRiskEstimators

variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

/-- Quadratic-form LOOCV excess-bias matrix $A = (I_n - H)^{\mathsf{T}} D (I_n - H)$
(Section 5.1, line 510). -/
def loocvMatrixA (H : Matrix ι ι ℝ) (w : ι → ℝ) : Matrix ι ι ℝ :=
  (1 - H)ᵀ * loocvDiagD H w * (1 - H)

/-- Definitional equation for `loocvMatrixA`. -/
lemma loocvMatrixA_def (H : Matrix ι ι ℝ) (w : ι → ℝ) :
    loocvMatrixA H w = (1 - H)ᵀ * loocvDiagD H w * (1 - H) := rfl

lemma loocvMatrixA_isSymm (H : Matrix ι ι ℝ) (w : ι → ℝ) : (loocvMatrixA H w).IsSymm := by
  rw [Matrix.IsSymm, loocvMatrixA_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, (loocvDiagD_isSymm H w).eq, Matrix.mul_assoc]

/-- Quadratic-form evaluation $v^{\mathsf{T}} A v =
\sum_{i=1}^n (w_i / (1 - h_{ii})^2 - w_i) (v_i - (H v)_i)^2$. -/
lemma weightedNormSq_loocvMatrixA (H : Matrix ι ι ℝ) (w v : ι → ℝ) :
    weightedNormSq (loocvMatrixA H w) v =
      ∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) * (v i - (H *ᵥ v) i) ^ 2 := by
  have hsub : ∀ i : ι, ((1 - H) *ᵥ v) i = v i - (H *ᵥ v) i := fun i ↦ by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  calc weightedNormSq (loocvMatrixA H w) v
      = v ⬝ᵥ (((1 - H)ᵀ * loocvDiagD H w * (1 - H)) *ᵥ v) := rfl
    _ = ((1 - H) *ᵥ v) ⬝ᵥ (loocvDiagD H w *ᵥ ((1 - H) *ᵥ v)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    _ = weightedNormSq (loocvDiagD H w) ((1 - H) *ᵥ v) := rfl
    _ = ∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) * (v i - (H *ᵥ v) i) ^ 2 := by
        rw [loocvDiagD_def, weightedNormSq_diagonal]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hsub i]

/-- **LOOCV excess-bias proxy quadratic form** (Section 5.1, lines 505–506):
$$\frac{1}{n} \sum_{i=1}^n w_i \left[\frac{(\mu_i - (H \mu)_i)^2}{(1 - h_{ii})^2} -
  (\mu_i - (H \mu)_i)^2\right] = \frac{1}{n} \mu^{\mathsf{T}} A \mu.$$ -/
theorem loocvExcessBiasProxy_eq_quadForm (H : Matrix ι ι ℝ) (w μ : ι → ℝ) :
    (∑ i : ι, w i * (((μ i - (H *ᵥ μ) i) / (1 - H i i)) ^ 2 - (μ i - (H *ᵥ μ) i) ^ 2)) /
        (Fintype.card ι : ℝ) =
      weightedNormSq (loocvMatrixA H w) μ / (Fintype.card ι : ℝ) := by
  rw [weightedNormSq_loocvMatrixA]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [div_pow]
  ring

/-- **WLS LOOCV excess-bias proxy identity** (Section 5.1, lines 504–506):
when $X^{\mathsf{T}} Q X$ is invertible and $1 - h_{ii} \neq 0$ for all $i$,
$$\frac{1}{n} \sum_{i=1}^n w_i \left[(\mu_i - (h_i^{-i})^{\mathsf{T}} \mu^{-i})^2 -
  (\mu_i - (H \mu)_i)^2\right] = \frac{1}{n} \mu^{\mathsf{T}} A \mu.$$ -/
theorem loocvExcessBiasProxy_wls_eq_quadForm {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det)
    (hii : ∀ i, 1 - wlsHatMatrix X q i i ≠ 0) (w μ : ι → ℝ) :
    (∑ i : ι, w i * ((μ i - wlsLoocvPred X q μ i) ^ 2 -
        (μ i - (wlsHatMatrix X q *ᵥ μ) i) ^ 2)) / (Fintype.card ι : ℝ) =
      weightedNormSq (loocvMatrixA (wlsHatMatrix X q) w) μ / (Fintype.card ι : ℝ) := by
  simp_rw [wls_loocv_residual_eq hG (hii _) μ]
  exact loocvExcessBiasProxy_eq_quadForm (wlsHatMatrix X q) w μ

omit [DecidableEq ι] in
private lemma weightedNormSq_add_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (u v : ι → ℝ) :
    weightedNormSq A (u + v) =
      weightedNormSq A u + 2 * weightedInner A u v + weightedNormSq A v := by
  simp_rw [weightedNormSq_def, ← weightedInner_def]
  rw [weightedInner_add_left, weightedInner_add_right, weightedInner_add_right,
    weightedInner_comm_of_isSymm hA v u]
  ring

/-- Signal-noise expansion of $\frac{1}{n} \mu^{\mathsf{T}} A \mu$ for $y = \mu + \varepsilon$
(Section 5.1, line 507):
$$\frac{1}{n} \mu^{\mathsf{T}} A \mu = \frac{1}{n} y^{\mathsf{T}} A y -
  \frac{2}{n} \mu^{\mathsf{T}} A \varepsilon -
  \frac{1}{n} \varepsilon^{\mathsf{T}} A \varepsilon.$$ -/
theorem loocvMatrixA_quadForm_decomp (H : Matrix ι ι ℝ) (w μ ε : ι → ℝ) :
    weightedNormSq (loocvMatrixA H w) μ / (Fintype.card ι : ℝ) =
      weightedNormSq (loocvMatrixA H w) (μ + ε) / (Fintype.card ι : ℝ) -
        (2 * weightedInner (loocvMatrixA H w) μ ε) / (Fintype.card ι : ℝ) -
        weightedNormSq (loocvMatrixA H w) ε / (Fintype.card ι : ℝ) := by
  rw [weightedNormSq_add_of_isSymm (loocvMatrixA_isSymm H w) μ ε]
  ring

/-- Excess-bias estimator $\hat{\delta} = \frac{1}{n} y^{\mathsf{T}} A y -
\frac{1}{n} \sigma_\varepsilon^2 \mathrm{tr}(A T)$ (Section 5.1, line 512). -/
def deltaHat (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ y : ι → ℝ) : ℝ :=
  weightedNormSq (loocvMatrixA H w) y / (Fintype.card ι : ℝ) -
    (σSq * (loocvMatrixA H w * Matrix.diagonal τ).trace) / (Fintype.card ι : ℝ)

/-- Definitional equation for `deltaHat`. -/
lemma deltaHat_def (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ y : ι → ℝ) :
    deltaHat H w σSq τ y =
      weightedNormSq (loocvMatrixA H w) y / (Fintype.card ι : ℝ) -
        (σSq * (loocvMatrixA H w * Matrix.diagonal τ).trace) / (Fintype.card ι : ℝ) := rfl

/-- **Unbiasedness of $\hat{\delta}$ for the LOOCV excess-bias proxy
$\frac{1}{n}\mu^{\mathsf{T}} A \mu$** (Section 5.1, lines 510–513):
under zero-mean uncorrelated heteroscedastic errors with $\mathbb{E}[\varepsilon_i^2] =
\sigma_\varepsilon^2 \tau_i$,
$\mathbb{E}[\mu^{\mathsf{T}} A \varepsilon] = 0$,
$\mathbb{E}[\varepsilon^{\mathsf{T}} A \varepsilon] = \sigma_\varepsilon^2 \mathrm{tr}(A T)$, and
$\mathbb{E}[\hat{\delta}] = \frac{1}{n} \mu^{\mathsf{T}} A \mu$. -/
theorem expectation_deltaHat {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) :
    ∫ ω, deltaHat H w σSq τ (fun i ↦ μ i + ε i ω) ∂P =
      weightedNormSq (loocvMatrixA H w) μ / (Fintype.card ι : ℝ) := by
  set A := loocvMatrixA H w
  have hint_ε : ∀ i, Integrable (ε i) P := fun i ↦ (hL2 i).integrable one_le_two
  have hlin_eq : ∀ ω, weightedInner A μ (fun i ↦ ε i ω) =
      ∑ j : ι, (Aᵀ *ᵥ μ) j * ε j ω := fun ω ↦ by
    rw [weightedInner_def, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rfl
  have hint_cross : Integrable (fun ω ↦ 2 * weightedInner A μ (fun i ↦ ε i ω)) P := by
    simp_rw [hlin_eq]
    exact (integrable_finsetSum _ fun j _ ↦ (hint_ε j).const_mul _).const_mul 2
  have hcross_int : ∫ ω, 2 * weightedInner A μ (fun i ↦ ε i ω) ∂P = 0 := by
    rw [integral_const_mul]
    simp_rw [hlin_eq]
    rw [integral_finsetSum _ fun j _ ↦ (hint_ε j).const_mul _]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, mul_zero]
  have hint_quad : Integrable (fun ω ↦ weightedNormSq A (fun i ↦ ε i ω)) P := by
    have hq : (fun ω ↦ weightedNormSq A (fun i ↦ ε i ω)) =
        fun ω ↦ ∑ i : ι, ∑ j : ι, A i j * (ε i ω * ε j ω) := by
      ext ω
      simp only [weightedNormSq_def, dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      ((hL2 i).integrable_mul (hL2 j)).const_mul _
  have hy_expand : ∀ ω, weightedNormSq A (fun i ↦ μ i + ε i ω) =
      weightedNormSq A μ + 2 * weightedInner A μ (fun i ↦ ε i ω) +
        weightedNormSq A (fun i ↦ ε i ω) := fun ω ↦
    weightedNormSq_add_of_isSymm (loocvMatrixA_isSymm H w) μ (fun i ↦ ε i ω)
  have hint_y : Integrable (fun ω ↦ weightedNormSq A (fun i ↦ μ i + ε i ω) /
      (Fintype.card ι : ℝ)) P := by
    simp_rw [hy_expand]
    exact (((integrable_const _).fun_add hint_cross).fun_add hint_quad).div_const _
  simp_rw [deltaHat_def]
  rw [integral_sub hint_y (integrable_const _), integral_div, integral_const, probReal_univ,
    one_smul]
  simp_rw [hy_expand]
  rw [integral_add ((integrable_const _).fun_add hint_cross) hint_quad,
    integral_add (integrable_const _) hint_cross,
    integral_const, probReal_univ, one_smul, hcross_int, add_zero,
    integral_weightedNormSq_error hL2 hvar huncorr A]
  ring

/-- Positive-part truncated excess-bias estimator $\hat{\delta}_+ = \max(\hat{\delta}, 0)$
(Section 5.1, line 531, and Section 6.1.2, line 591). -/
def deltaHatPos (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ y : ι → ℝ) : ℝ :=
  max (deltaHat H w σSq τ y) 0

/-- Definitional equation for `deltaHatPos`. -/
lemma deltaHatPos_def (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ y : ι → ℝ) :
    deltaHatPos H w σSq τ y = max (deltaHat H w σSq τ y) 0 := rfl

@[simp]
lemma deltaHatPos_nonneg (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ y : ι → ℝ) :
    0 ≤ deltaHatPos H w σSq τ y :=
  le_max_right _ _

/-- Pointwise upward bound $\hat{\delta} \le \hat{\delta}_+$ (Section 6.1.2, line 591). -/
lemma deltaHat_le_deltaHatPos (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ y : ι → ℝ) :
    deltaHat H w σSq τ y ≤ deltaHatPos H w σSq τ y :=
  le_max_left _ _

end ExcessBiasAndRiskEstimators

section LoocvShortcutRiskDef

variable {ι : Type*} [Fintype ι]

/-- Weighted leave-one-out cross-validation error via the shortcut formula
$\widehat{\mathrm{wErrR}}_{\mathrm{loocv}} =
\frac{1}{n} \sum_{i=1}^n w_i ((y_i - (H y)_i) / (1 - h_{ii}))^2$ (Section 5.1, line 518). -/
def wErrRLoocv (H : Matrix ι ι ℝ) (w y : ι → ℝ) : ℝ :=
  (∑ i : ι, w i * ((y i - (H *ᵥ y) i) / (1 - H i i)) ^ 2) / (Fintype.card ι : ℝ)

/-- Definitional equation for `wErrRLoocv`. -/
lemma wErrRLoocv_def (H : Matrix ι ι ℝ) (w y : ι → ℝ) :
    wErrRLoocv H w y =
      (∑ i : ι, w i * ((y i - (H *ᵥ y) i) / (1 - H i i)) ^ 2) / (Fintype.card ι : ℝ) := rfl

end LoocvShortcutRiskDef

section AdjustedLoocvEstimators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For WLS with invertible Gram matrix and $1 - h_{ii} \neq 0$, `wErrRLoocv` equals the exact
refitted leave-one-out error $\frac{1}{n} \sum_{i=1}^n w_i (y_i - (h_i^{-i})^{\mathsf{T}} y^{-i})^2$
(Section 5.1, lines 500 and 518). -/
theorem wErrRLoocv_wls_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det)
    (hii : ∀ i, 1 - wlsHatMatrix X q i i ≠ 0) (w y : ι → ℝ) :
    wErrRLoocv (wlsHatMatrix X q) w y =
      (∑ i : ι, w i * (y i - wlsLoocvPred X q y i) ^ 2) / (Fintype.card ι : ℝ) := by
  rw [wErrRLoocv_def]
  simp_rw [wls_loocv_residual_eq hG (hii _) y]

/-- LOOCV variance-adjustment scalar $\xi_X = 2 \bar{w} \mathrm{df}_{\mathrm{R}} - \mathrm{tr}(A T)$
(Section 5.1, line 518). -/
def loocvAdjustmentXi (H : Matrix ι ι ℝ) (w τ : ι → ℝ) (dfR : ℝ) : ℝ :=
  2 * meanVal w * dfR - (loocvMatrixA H w * Matrix.diagonal τ).trace

/-- Definitional equation for `loocvAdjustmentXi`. -/
lemma loocvAdjustmentXi_def (H : Matrix ι ι ℝ) (w τ : ι → ℝ) (dfR : ℝ) :
    loocvAdjustmentXi H w τ dfR =
      2 * meanVal w * dfR - (loocvMatrixA H w * Matrix.diagonal τ).trace := rfl

/-- Out-of-sample prediction error estimator
$\widehat{\mathrm{wErrR}} = \mathrm{wErrT}_{X, y} + \hat{\delta} +
\frac{2}{n} \bar{w} \sigma_\varepsilon^2 \mathrm{df}_{\mathrm{R}}$
(Equation (5.1) / `\label{eq: ErrR_hat}`, line 516). -/
def wErrRHat (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ) (dfR : ℝ) (y : ι → ℝ) : ℝ :=
  wErrT w y (H *ᵥ y) + deltaHat H w σSq τ y +
    (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfR

/-- Definitional equation for `wErrRHat`. -/
lemma wErrRHat_def (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ) (dfR : ℝ)
    (y : ι → ℝ) :
    wErrRHat H w σSq τ dfR y =
      wErrT w y (H *ᵥ y) + deltaHat H w σSq τ y +
        (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfR := rfl

/-- Truncated out-of-sample prediction error estimator using
$\hat{\delta}_+ = \max(\hat{\delta}, 0)$ (Section 5.1, line 531). -/
def wErrRHatPos (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ) (dfR : ℝ) (y : ι → ℝ) :
    ℝ :=
  wErrT w y (H *ᵥ y) + deltaHatPos H w σSq τ y +
    (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfR

/-- Definitional equation for `wErrRHatPos`. -/
lemma wErrRHatPos_def (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ) (dfR : ℝ)
    (y : ι → ℝ) :
    wErrRHatPos H w σSq τ dfR y =
      wErrT w y (H *ᵥ y) + deltaHatPos H w σSq τ y +
        (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfR := rfl

lemma wErrRHat_le_wErrRHatPos (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ) (dfR : ℝ)
    (y : ι → ℝ) :
    wErrRHat H w σSq τ dfR y ≤ wErrRHatPos H w σSq τ dfR y := by
  rw [wErrRHat_def, wErrRHatPos_def]
  linarith [deltaHat_le_deltaHatPos H w σSq τ y]

lemma wErrRHatPos_nonneg {H : Matrix ι ι ℝ} {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) {σSq : ℝ}
    (hσ : 0 ≤ σSq) {τ : ι → ℝ} {dfR : ℝ} (hdfR : 0 ≤ dfR) (y : ι → ℝ) :
    0 ≤ wErrRHatPos H w σSq τ dfR y := by
  rw [wErrRHatPos_def]
  have hwT : 0 ≤ wErrT w y (H *ᵥ y) :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)) (Nat.cast_nonneg _)
  have hwbar : 0 ≤ meanVal w :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hw i) (Nat.cast_nonneg _)
  have hpen : 0 ≤ (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfR := by positivity
  linarith [deltaHatPos_nonneg H w σSq τ y]

/-- **Adjusted LOOCV representation of $\widehat{\mathrm{wErrR}}$**
(Equation (5.1) / `\label{eq: ErrR_hat}`, line 516):
$$\widehat{\mathrm{wErrR}} = \widehat{\mathrm{wErrR}}_{\mathrm{loocv}} +
  \frac{1}{n} \sigma_\varepsilon^2 \xi_X.$$ -/
theorem wErrRHat_eq_wErrRLoocv_add_xi (H : Matrix ι ι ℝ) (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ)
    (dfR : ℝ) (y : ι → ℝ) :
    wErrRHat H w σSq τ dfR y =
      wErrRLoocv H w y + (σSq * loocvAdjustmentXi H w τ dfR) / (Fintype.card ι : ℝ) := by
  rw [wErrRHat_def, wErrT_def, deltaHat_def, weightedNormSq_loocvMatrixA, wErrRLoocv_def,
    loocvAdjustmentXi_def]
  have hsum : (∑ i : ι, w i * (y i - (H *ᵥ y) i) ^ 2) +
      (∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) * (y i - (H *ᵥ y) i) ^ 2) =
      ∑ i : ι, w i * ((y i - (H *ᵥ y) i) / (1 - H i i)) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [div_pow]
    ring
  have h1 : (∑ i : ι, w i * (y i - (H *ᵥ y) i) ^ 2) / (Fintype.card ι : ℝ) +
      ((∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) * (y i - (H *ᵥ y) i) ^ 2) /
        (Fintype.card ι : ℝ) -
        (σSq * (loocvMatrixA H w * Matrix.diagonal τ).trace) / (Fintype.card ι : ℝ)) +
      (2 / (Fintype.card ι : ℝ)) * meanVal w * σSq * dfR =
      ((∑ i : ι, w i * (y i - (H *ᵥ y) i) ^ 2) +
        (∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) * (y i - (H *ᵥ y) i) ^ 2)) /
        (Fintype.card ι : ℝ) +
      (σSq * (2 * meanVal w * dfR - (loocvMatrixA H w * Matrix.diagonal τ).trace)) /
        (Fintype.card ι : ℝ) := by
    ring
  rw [h1, hsum]

/-- **WLS adjusted LOOCV identity** (Equation (5.1) / `\label{eq: ErrR_hat}`, lines 516–518):
for WLS with invertible Gram matrix and $1 - h_{ii} \neq 0$ for all $i$,
$$\widehat{\mathrm{wErrR}} =
  \frac{1}{n} \sum_{i=1}^n w_i (y_i - (h_i^{-i})^{\mathsf{T}} y^{-i})^2 +
  \frac{1}{n} \sigma_\varepsilon^2 \xi_X.$$ -/
theorem wErrRHat_wls_eq_loocv_add_xi {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det)
    (hii : ∀ i, 1 - wlsHatMatrix X q i i ≠ 0)
    (w : ι → ℝ) (σSq : ℝ) (τ : ι → ℝ) (dfR : ℝ) (y : ι → ℝ) :
    wErrRHat (wlsHatMatrix X q) w σSq τ dfR y =
      (∑ i : ι, w i * (y i - wlsLoocvPred X q y i) ^ 2) / (Fintype.card ι : ℝ) +
        (σSq * loocvAdjustmentXi (wlsHatMatrix X q) w τ dfR) / (Fintype.card ι : ℝ) := by
  rw [wErrRHat_eq_wErrRLoocv_add_xi, wErrRLoocv_wls_eq hG hii]

end AdjustedLoocvEstimators

/-! ### Variance Interpretation of $\frac{1}{n} \sigma_\varepsilon^2 \xi_X$
(`\label{thm: adjustment_interpretation}` and Appendix A.7) -/

section AdjustmentInterpretation

variable {ι Ω Ω' : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Variance of the $i$-th full-model residual $\hat{\varepsilon}_i = y_i - (H y)_i$
(Appendix A.7, line 973):
$\mathrm{Var}(\hat{\varepsilon}_i \mid X) =
\sigma_\varepsilon^2 ((I_n - H) T (I_n - H)^{\mathsf{T}})_{ii}$. -/
lemma variance_full_residual_entry {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) (i : ι) :
    Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P] =
      σSq * (((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ : Matrix ι ι ℝ) i i) := by
  have hlin : (fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) =
      fun ω ↦ ∑ k : ι, ((1 - H) i k) * (μ k + ε k ω) := by
    ext ω
    have h1 : (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i =
        ((1 - H) *ᵥ (fun k ↦ μ k + ε k ω)) i := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
    rw [h1]
    simp [Matrix.mulVec, dotProduct]
  rw [hlin, variance_linear_combination hL2 hmean hvar huncorr (fun k ↦ (1 - H) i k),
    weightedNormSq_diagonal]
  congr 1
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

/-- Variance of the shortcut leave-$i$-out residual $\hat{\varepsilon}_i / (1 - h_{ii})$
(Appendix A.7, line 977):
$\mathrm{Var}(\hat{\varepsilon}_i / (1 - h_{ii}) \mid X) =
\frac{\sigma_\varepsilon^2}{(1 - h_{ii})^2} ((I_n - H) T (I_n - H)^{\mathsf{T}})_{ii}$. -/
lemma variance_loocv_shortcut_entry {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) (i : ι) :
    Var[fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i); P] =
      (σSq * (((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ : Matrix ι ι ℝ) i i)) /
        (1 - H i i) ^ 2 := by
  have hdiv : (fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i)) =
      fun ω ↦ (1 - H i i)⁻¹ * ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) := by
    ext ω; ring
  rw [hdiv, variance_const_mul, variance_full_residual_entry hL2 hmean hvar huncorr H i, inv_pow,
    div_eq_inv_mul]

/-- **Trace identity $\sigma_\varepsilon^2 \mathrm{tr}(A T) = \sum_{i=1}^n w_i
[\mathrm{Var}(\hat{\varepsilon}_i^{-i} \mid X) - \mathrm{Var}(\hat{\varepsilon}_i \mid X)]$**
(Appendix A.7, lines 982–986). -/
theorem sigmaSq_mul_trace_loocvMatrixA_eq_sum_variance_diff {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) :
    σSq * (loocvMatrixA H w * Matrix.diagonal τ).trace =
      ∑ i : ι, w i *
        (Var[fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i); P] -
          Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P]) := by
  have htr : (loocvMatrixA H w * Matrix.diagonal τ).trace =
      ∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) *
        (((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ : Matrix ι ι ℝ) i i) := by
    calc (loocvMatrixA H w * Matrix.diagonal τ).trace
        = ((1 - H)ᵀ * (loocvDiagD H w * (1 - H) * Matrix.diagonal τ)).trace := by
          simp only [loocvMatrixA_def, Matrix.mul_assoc]
      _ = (loocvDiagD H w * ((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ)).trace := by
          rw [Matrix.trace_mul_comm (1 - H)ᵀ]
          simp only [Matrix.mul_assoc]
      _ = ∑ i : ι, (w i / (1 - H i i) ^ 2 - w i) *
            (((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ : Matrix ι ι ℝ) i i) := by
          rw [loocvDiagD_def, Matrix.trace]
          simp [Matrix.diagonal_mul]
  rw [htr, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [variance_loocv_shortcut_entry hL2 hmean hvar huncorr H i,
    variance_full_residual_entry hL2 hmean hvar huncorr H i]
  ring

/-- Variance of the out-of-sample prediction error
$\hat{\varepsilon}_\ast = y_\ast - h_\ast^{\mathsf{T}} y$ at a fixed test covariate $x_\ast$
(Appendix A.7, line 994):
$\mathrm{Var}(\hat{\varepsilon}_\ast \mid x_\ast, X) =
\sigma_\varepsilon^2 \tau_\ast + \sigma_\varepsilon^2 \|h_\ast\|_T^2$. -/
lemma variance_oos_residual {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {εStar : Ω → ℝ} {σSq τStar μStar : ℝ} {τ μ hStar : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : MemLp εStar 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∫ ω, εStar ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∫ ω, (εStar ω) ^ 2 ∂P = σSq * τStar)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ i, ∫ ω, εStar ω * ε i ω ∂P = 0) :
    Var[fun ω ↦ (μStar + εStar ω) - hStar ⬝ᵥ (fun i ↦ μ i + ε i ω); P] =
      σSq * τStar + σSq * weightedNormSq (Matrix.diagonal τ) hStar := by
  let c : ℝ := μStar - hStar ⬝ᵥ μ
  let Z : Ω → ℝ := fun ω ↦ εStar ω - ∑ i : ι, hStar i * ε i ω
  have hL2_sum : MemLp (fun ω ↦ ∑ i : ι, hStar i * ε i ω) 2 P :=
    memLp_finsetSum _ fun i _ ↦ (hL2 i).const_mul (hStar i)
  have hL2_Z : MemLp Z 2 P := hL2Star.sub hL2_sum
  have hshift : (fun ω ↦ (μStar + εStar ω) - hStar ⬝ᵥ (fun i ↦ μ i + ε i ω)) =
      fun ω ↦ c + Z ω := by
    ext ω
    simp only [c, Z, dotProduct, mul_add, Finset.sum_add_distrib]
    ring
  have hmean_Z : ∫ ω, Z ω ∂P = 0 := by
    change ∫ ω, (εStar ω - ∑ i : ι, hStar i * ε i ω) ∂P = 0
    rw [integral_sub (hL2Star.integrable one_le_two) (hL2_sum.integrable one_le_two), hmeanStar,
      integral_finsetSum _ fun i _ ↦ ((hL2 i).integrable one_le_two).const_mul _]
    simp_rw [integral_const_mul, hmean, mul_zero, Finset.sum_const_zero, sub_self]
  rw [hshift, variance_const_add hL2_Z.aestronglyMeasurable,
    variance_eq_integral hL2_Z.aemeasurable, hmean_Z]
  simp only [sub_zero]
  have hZsq := wErrR_inner_bias_variance (wStar := 1) (μStar := 0) (μ := fun _ ↦ 0)
    (hStar := hStar) hL2 hL2Star hmean hmeanStar hvar hvarStar huncorr hindepStar
  have heq : (fun ω ↦ Z ω ^ 2) =
      fun ω ↦ 1 * ((0 + εStar ω) - hStar ⬝ᵥ (fun i ↦ 0 + ε i ω)) ^ 2 := by
    ext ω
    simp [Z, dotProduct]
  rw [heq, hZsq]
  simp

private lemma sum_variance_full_residual {P : Measure Ω} [IsProbabilityMeasure P]
    {ε : ι → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (H : Matrix ι ι ℝ) :
    ∑ i : ι, w i * Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P] =
      σSq * (∑ i : ι, w i * τ i) +
        σSq * ((Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace -
          2 * (H * Matrix.diagonal τ * Matrix.diagonal w).trace) := by
  simp_rw [variance_full_residual_entry hL2 hmean hvar huncorr H]
  have hsum : ∑ i : ι, w i *
      (σSq * (((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ : Matrix ι ι ℝ) i i)) =
      σSq * (Matrix.diagonal w * ((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ)).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul]
    ring
  rw [hsum, ← mul_add]
  congr 1
  have hexp : Matrix.diagonal w * ((1 - H) * Matrix.diagonal τ * (1 - H)ᵀ) =
      Matrix.diagonal w * Matrix.diagonal τ +
        Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ -
        Matrix.diagonal w * H * Matrix.diagonal τ -
        Matrix.diagonal w * Matrix.diagonal τ * Hᵀ := by
    simp only [Matrix.transpose_sub, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    abel
  rw [hexp, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
  have hWT : (Matrix.diagonal w * Matrix.diagonal τ).trace = ∑ i : ι, w i * τ i := by
    simp [Matrix.trace, Matrix.diagonal_mul_diagonal]
  have h1 : (Matrix.diagonal w * H * Matrix.diagonal τ).trace =
      (H * Matrix.diagonal τ * Matrix.diagonal w).trace := by
    rw [Matrix.mul_assoc (Matrix.diagonal w), Matrix.trace_mul_comm (Matrix.diagonal w)]
  have h2 : (Matrix.diagonal w * Matrix.diagonal τ * Hᵀ).trace =
      (H * Matrix.diagonal τ * Matrix.diagonal w).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, (Matrix.isSymm_diagonal τ).eq, (Matrix.isSymm_diagonal w).eq,
      Matrix.mul_assoc]
  rw [hWT, h1, h2]
  ring

/-- **Prediction-error variance representation of $\mathrm{df}_{\mathrm{R}}$**
(Appendix A.7, lines 992–995):
$$2 \bar{w} \sigma_\varepsilon^2 \mathrm{df}_{\mathrm{R}} =
  n \mathbb{E}[w_\ast \mathrm{Var}(\hat{\varepsilon}_\ast \mid x_\ast, X) \mid X] -
  \sum_{i=1}^n w_i \mathrm{Var}(\hat{\varepsilon}_i \mid X) -
  n \sigma_\varepsilon^2 \mathbb{E}[w_\ast \tau_\ast] +
  \sigma_\varepsilon^2 \sum_{i=1}^n w_i \tau_i.$$ -/
theorem two_mul_meanVal_mul_sigmaSq_dfRLinear_eq [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hw : meanVal w ≠ 0)
    {wStar τStar μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_var : Integrable (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) Q) :
    2 * meanVal w * σSq *
        dfRLinear H τ w
          (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) =
      (Fintype.card ι : ℝ) *
          (∫ x, wStar x *
            Var[fun ω ↦ (μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω); P] ∂Q) -
        (∑ i : ι, w i * Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P]) -
        (Fintype.card ι : ℝ) * σSq * (∫ x, wStar x * τStar x ∂Q) +
        σSq * (∑ i : ι, w i * τ i) := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hoos : ∀ x, wStar x *
      Var[fun ω ↦ (μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω); P] =
      σSq * (wStar x * τStar x) +
        σSq * (wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) := fun x ↦ by
    rw [variance_oos_residual hL2 (hL2Star x) hmean (hmeanStar x) hvar (hvarStar x)
      huncorr (hindepStar x)]
    ring
  simp_rw [hoos]
  rw [integral_add (hint_irred.const_mul σSq) (hint_var.const_mul σSq),
    integral_const_mul, integral_const_mul,
    sum_variance_full_residual hL2 hmean hvar huncorr H,
    dfRLinear_def, dfFLinear_def]
  field_simp [hcard, hw]
  ring

/-- Divided form of `two_mul_meanVal_mul_sigmaSq_dfRLinear_eq` when $\sigma_\varepsilon^2 \neq 0$
(Appendix A.7, lines 992–995). -/
theorem dfRLinear_eq_prediction_error_variance_form [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} (hσ : σSq ≠ 0) {τ μ w : ι → ℝ}
    (hw : meanVal w ≠ 0)
    {wStar τStar μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_var : Integrable (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) Q) :
    dfRLinear H τ w (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q) =
      (1 / (2 * meanVal w * σSq)) *
        ((Fintype.card ι : ℝ) *
            (∫ x, wStar x *
              Var[fun ω ↦ (μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω); P] ∂Q) -
          (∑ i : ι, w i * Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P]) -
          (Fintype.card ι : ℝ) * σSq * (∫ x, wStar x * τStar x ∂Q) +
          σSq * (∑ i : ι, w i * τ i)) := by
  have h := two_mul_meanVal_mul_sigmaSq_dfRLinear_eq (μ := μ) (μStar := μStar) hw H
    hL2 hL2Star hmean hmeanStar hvar hvarStar huncorr hindepStar hint_irred hint_var
  have hden : 2 * meanVal w * σSq ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hw) hσ
  rw [← h]
  field_simp [hden]

/-- **Variance interpretation of the LOOCV risk adjustment
$\frac{1}{n} \sigma_\varepsilon^2 \xi_X$**
(`\label{thm: adjustment_interpretation}`, Section 5.1, lines 519–525, and Appendix A.7,
lines 967–1001):
for any linear procedure with hat matrix $H$, hat vector $h_\ast(x_\ast)$, and LOOCV residuals
$\hat{\varepsilon}_i^{-i} = (y_i - (H y)_i) / (1 - h_{ii})$,
$$\frac{1}{n} \sigma_\varepsilon^2 \xi_X =
  \mathbb{E}[w_\ast \mathrm{Var}(\hat{\varepsilon}_\ast \mid x_\ast, X) \mid X] -
  \frac{1}{n} \sum_{i=1}^n w_i \mathrm{Var}(\hat{\varepsilon}_i^{-i} \mid X) -
  \sigma_\varepsilon^2 \left(\mathbb{E}[w_\ast \tau_\ast] -
    \frac{1}{n}\sum_{i=1}^n w_i \tau_i\right).$$ -/
theorem adjustment_term_interpretation [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hw : meanVal w ≠ 0)
    {wStar τStar μStar : Ω' → ℝ} {hStar : Ω' → ι → ℝ}
    (H : Matrix ι ι ℝ)
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_var : Integrable (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x)) Q) :
    let dfR := dfRLinear H τ w (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (hStar x) ∂Q)
    (σSq * loocvAdjustmentXi H w τ dfR) / (Fintype.card ι : ℝ) =
      (∫ x, wStar x *
          Var[fun ω ↦ (μStar x + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω); P] ∂Q) -
        (∑ i : ι, w i *
          Var[fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i); P]) /
          (Fintype.card ι : ℝ) -
        σSq * ((∫ x, wStar x * τStar x ∂Q) - (∑ i : ι, w i * τ i) / (Fintype.card ι : ℝ)) := by
  intro dfR
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdfR := two_mul_meanVal_mul_sigmaSq_dfRLinear_eq (μ := μ) (μStar := μStar) hw H
    hL2 hL2Star hmean hmeanStar hvar hvarStar huncorr hindepStar hint_irred hint_var
  have hAT := sigmaSq_mul_trace_loocvMatrixA_eq_sum_variance_diff (μ := μ) (w := w)
    hL2 hmean hvar huncorr H
  have hsub_sum : ∑ i : ι, w i *
      (Var[fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i); P] -
        Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P]) =
      (∑ i : ι, w i *
        Var[fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i); P]) -
      (∑ i : ι, w i * Var[fun ω ↦ (μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i; P]) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsub_sum] at hAT
  rw [loocvAdjustmentXi_def]
  have hnum : σSq * (2 * meanVal w * dfR - (loocvMatrixA H w * Matrix.diagonal τ).trace) =
      2 * meanVal w * σSq * dfR - σSq * (loocvMatrixA H w * Matrix.diagonal τ).trace := by
    ring
  rw [hnum, hdfR, hAT]
  field_simp [hcard]
  ring

/-- **Variance interpretation of $\frac{1}{n} \sigma_\varepsilon^2 \xi_X$ for refitted leave-one-out
weighted least squares** (`\label{thm: adjustment_interpretation}`, lines 519–525):
when $X^{\mathsf{T}} Q X$ is invertible and $1 - h_{ii} \neq 0$ for all $i$ (equivalently, every
leave-$i$-out WLS Gram matrix $(X^{-i})^{\mathsf{T}} Q^{-i} X^{-i}$ is invertible),
$$\frac{1}{n} \sigma_\varepsilon^2 \xi_X =
  \mathbb{E}[w_\ast \mathrm{Var}(y_\ast - h_\ast^{\mathsf{T}} y \mid x_\ast, X) \mid X] -
  \frac{1}{n} \sum_{i=1}^n w_i \mathrm{Var}(y_i - (h_i^{-i})^{\mathsf{T}} y^{-i} \mid X) -
  \sigma_\varepsilon^2 \left(\mathbb{E}[w_\ast \tau_\ast] -
    \frac{1}{n}\sum_{i=1}^n w_i \tau_i\right).$$ -/
theorem adjustment_term_interpretation_wls [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'}
    {X : Matrix ι κ ℝ} {q : ι → ℝ} (hG : IsUnit (wlsGram X q).det)
    (hii : ∀ i, 1 - wlsHatMatrix X q i i ≠ 0)
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {σSq : ℝ} {τ μ w : ι → ℝ}
    (hw : meanVal w ≠ 0)
    {wStar τStar μStar : Ω' → ℝ} {xStar : Ω' → κ → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = σSq * τ i)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = σSq * τStar x)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_irred : Integrable (fun x ↦ wStar x * τStar x) Q)
    (hint_var : Integrable
      (fun x ↦ wStar x * weightedNormSq (Matrix.diagonal τ) (wlsHatVec X q (xStar x))) Q) :
    let H := wlsHatMatrix X q
    let dfR := dfRLinear H τ w
      (∫ x, wStar x * weightedNormSq (Matrix.diagonal τ) (wlsHatVec X q (xStar x)) ∂Q)
    (σSq * loocvAdjustmentXi H w τ dfR) / (Fintype.card ι : ℝ) =
      (∫ x, wStar x *
          Var[fun ω ↦ (μStar x + εStar x ω) -
            wlsHatVec X q (xStar x) ⬝ᵥ (fun i ↦ μ i + ε i ω); P] ∂Q) -
        (∑ i : ι, w i *
          Var[fun ω ↦ (μ i + ε i ω) - wlsLoocvPred X q (fun k ↦ μ k + ε k ω) i; P]) /
          (Fintype.card ι : ℝ) -
        σSq * ((∫ x, wStar x * τStar x ∂Q) - (∑ i : ι, w i * τ i) / (Fintype.card ι : ℝ)) := by
  intro H dfR
  have hloocv_fn : ∀ i : ι,
      (fun ω ↦ (μ i + ε i ω) - wlsLoocvPred X q (fun k ↦ μ k + ε k ω) i) =
      fun ω ↦ ((μ i + ε i ω) - (H *ᵥ (fun k ↦ μ k + ε k ω)) i) / (1 - H i i) := fun i ↦ by
    ext ω
    exact wls_loocv_residual_eq hG (hii i) (fun k ↦ μ k + ε k ω)
  simp_rw [hloocv_fn]
  exact adjustment_term_interpretation hw H hL2 hL2Star hmean hmeanStar hvar hvarStar
    huncorr hindepStar hint_irred hint_var

end AdjustmentInterpretation

/-! ### Estimation of $\mathrm{df}_{\mathrm{R}}$ via LOOCV and Synthetic Data, and Section 5.2
OLS Example -/

section EstimateDfRAndSynthetic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- LOOCV estimator of $\mathrm{df}_{\mathrm{R}}$ approximating
$\mathbb{E}[w_\ast \|h_\ast\|_T^2 \mid X]$ by
$\frac{1}{n} \sum_{i=1}^n w_i \|h_i^{-i}\|_T^2$ on leave-$i$-out models (Section 5.2, line 535). -/
def dfRHatLoocv (H : Matrix ι ι ℝ) (τ w : ι → ℝ)
    (hLoocv : (i : ι) → {j : ι // j ≠ i} → ℝ) : ℝ :=
  dfRLinear H τ w
    ((∑ i : ι, w i *
      weightedNormSq (Matrix.diagonal (deleteObsVec τ i)) (hLoocv i)) / (Fintype.card ι : ℝ))

/-- Definitional equation for `dfRHatLoocv`. -/
lemma dfRHatLoocv_def (H : Matrix ι ι ℝ) (τ w : ι → ℝ)
    (hLoocv : (i : ι) → {j : ι // j ≠ i} → ℝ) :
    dfRHatLoocv H τ w hLoocv =
      dfRLinear H τ w
        ((∑ i : ι, w i *
          weightedNormSq (Matrix.diagonal (deleteObsVec τ i)) (hLoocv i)) /
          (Fintype.card ι : ℝ)) := rfl

/-- Synthetic-data Monte Carlo estimator $\widehat{\mathrm{df}}_{\mathrm{R}}$ based on $B$ synthetic
covariate draws indexed by $\beta$ (Section 5.2, lines 538–541):
$$\widehat{\mathrm{df}}_{\mathrm{R}} = \mathrm{df}_{\mathrm{F}} + \frac{n}{2\bar{w}}
  \left(\frac{1}{B} \sum_{b \in \beta} w_\ast^{(b)} \|h_\ast^{(b)}\|_T^2 -
    \frac{1}{n} \mathrm{tr}(W H T H^{\mathsf{T}})\right).$$ -/
def dfRHatSynthetic {β : Type*} [Fintype β] (H : Matrix ι ι ℝ) (τ w : ι → ℝ)
    (wStarSyn : β → ℝ) (hStarSyn : β → ι → ℝ) : ℝ :=
  dfRLinear H τ w
    ((∑ b : β, wStarSyn b * weightedNormSq (Matrix.diagonal τ) (hStarSyn b)) /
      (Fintype.card β : ℝ))

/-- Definitional equation for `dfRHatSynthetic` matching lines 538–540 of Section 5.2. -/
lemma dfRHatSynthetic_def {β : Type*} [Fintype β] (H : Matrix ι ι ℝ) (τ w : ι → ℝ)
    (wStarSyn : β → ℝ) (hStarSyn : β → ι → ℝ) :
    dfRHatSynthetic H τ w wStarSyn hStarSyn =
      dfFLinear H τ w +
        ((Fintype.card ι : ℝ) / (2 * meanVal w)) *
          ((∑ b : β, wStarSyn b * weightedNormSq (Matrix.diagonal τ) (hStarSyn b)) /
              (Fintype.card β : ℝ) -
            (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ)) := rfl

/-- **Unbiasedness of the synthetic-data estimator $\widehat{\mathrm{df}}_{\mathrm{R}}$**
(Section 5.2, lines 537–541):
if each of the $B > 0$ synthetic draws has marginal weighted hat-norm expectation equal to
$E_{\mathrm{oos}} = \mathbb{E}[w_\ast \|h_\ast\|_T^2 \mid X]$, then
$\mathbb{E}[\widehat{\mathrm{df}}_{\mathrm{R}}] = \mathrm{df}_{\mathrm{R}}$. -/
theorem expectation_dfRHatSynthetic {β Ω : Type*} [Fintype β] [Nonempty β] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (H : Matrix ι ι ℝ) (τ w : ι → ℝ)
    {wStarSyn : β → Ω → ℝ} {hStarSyn : β → Ω → ι → ℝ} {oosExp : ℝ}
    (hint : ∀ b, Integrable
      (fun ω ↦ wStarSyn b ω * weightedNormSq (Matrix.diagonal τ) (hStarSyn b ω)) P)
    (hmean : ∀ b,
      ∫ ω, wStarSyn b ω * weightedNormSq (Matrix.diagonal τ) (hStarSyn b ω) ∂P = oosExp) :
    ∫ ω, dfRHatSynthetic H τ w (fun b ↦ wStarSyn b ω) (fun b ↦ hStarSyn b ω) ∂P =
      dfRLinear H τ w oosExp := by
  have hB : (Fintype.card β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set S : Ω → ℝ := fun ω ↦
    (∑ b : β, wStarSyn b ω * weightedNormSq (Matrix.diagonal τ) (hStarSyn b ω)) /
      (Fintype.card β : ℝ)
  have hint_S : Integrable S P := (integrable_finsetSum _ fun b _ ↦ hint b).div_const _
  have hmean_S : ∫ ω, S ω ∂P = oosExp := by
    simp only [S, integral_div]
    rw [integral_finsetSum _ fun b _ ↦ hint b]
    simp_rw [hmean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hB]
  let c₀ : ℝ := dfFLinear H τ w
  let c₁ : ℝ := (Fintype.card ι : ℝ) / (2 * meanVal w)
  let c₂ : ℝ := (Matrix.diagonal w * H * Matrix.diagonal τ * Hᵀ).trace / (Fintype.card ι : ℝ)
  have hlin : (fun ω ↦ dfRHatSynthetic H τ w (fun b ↦ wStarSyn b ω) (fun b ↦ hStarSyn b ω)) =
      fun ω ↦ (c₀ - c₁ * c₂) + c₁ * S ω := by
    ext ω
    simp only [dfRHatSynthetic_def, c₀, c₁, c₂, S]
    ring
  rw [hlin, integral_add (integrable_const _) (hint_S.const_mul c₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, hmean_S, dfRLinear_def]
  simp only [c₀, c₁, c₂]
  ring

/-- **Exact out-of-sample OLS prediction error for a well-specified isotropic linear model**
(Section 5.2, line 545):
for $y = X \beta + \varepsilon$ and $y_\ast = x_\ast^{\mathsf{T}} \beta + \varepsilon_\ast$ with
unit noise variance $\sigma_\varepsilon^2 = 1$, full-column-rank $X$, and isotropic test covariates
$\mathbb{E}[x_{\ast, j} x_{\ast, k}] = \delta_{jk}$, the unweighted OLS out-of-sample prediction
error equals $\mathrm{ErrR}_X = 1 + \mathrm{tr}((X^{\mathsf{T}} X)^{-1})$. -/
theorem ols_errR_wellSpecified_isotropic {κ Ω Ω' : Type*} [Fintype κ] [DecidableEq κ]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (β : κ → ℝ)
    {ε : ι → Ω → ℝ} {εStar : Ω' → Ω → ℝ} {xStar : Ω' → κ → ℝ}
    (hL2 : ∀ i, MemLp (ε i) 2 P)
    (hL2Star : ∀ x, MemLp (εStar x) 2 P)
    (hmean : ∀ i, ∫ ω, ε i ω ∂P = 0)
    (hmeanStar : ∀ x, ∫ ω, εStar x ω ∂P = 0)
    (hvar : ∀ i, ∫ ω, (ε i ω) ^ 2 ∂P = 1)
    (hvarStar : ∀ x, ∫ ω, (εStar x ω) ^ 2 ∂P = 1)
    (huncorr : ∀ i j, i ≠ j → ∫ ω, ε i ω * ε j ω ∂P = 0)
    (hindepStar : ∀ x i, ∫ ω, εStar x ω * ε i ω ∂P = 0)
    (hint_xx : ∀ j k, Integrable (fun x ↦ xStar x j * xStar x k) Q)
    (hiso : ∀ j k, ∫ x, xStar x j * xStar x k ∂Q = if j = k then 1 else 0) :
    let μ : ι → ℝ := X *ᵥ β
    let hStar : Ω' → ι → ℝ := fun x ↦ wlsHatVec X (fun _ ↦ 1) (xStar x)
    ∫ x, (∫ ω, ((xStar x ⬝ᵥ β + εStar x ω) - hStar x ⬝ᵥ (fun i ↦ μ i + ε i ω)) ^ 2 ∂P) ∂Q =
      1 + ((Xᵀ * X)⁻¹).trace := by
  intro μ hStar
  have hG : IsUnit (wlsGram X (fun _ ↦ 1)).det :=
    isUnit_det_wlsGram_of_injective hX (fun _ ↦ zero_lt_one)
  have hg1 : wlsGram X (fun _ ↦ 1) = Xᵀ * X := by
    rw [wlsGram_def, Matrix.diagonal_one, Matrix.mul_one]
  have hbias0 : ∀ x, xStar x ⬝ᵥ β - hStar x ⬝ᵥ μ = 0 := fun x ↦ by
    dsimp only [hStar, μ]
    rw [wlsHatVec_dotProduct, wlsEstimate_def, Matrix.diagonal_one, Matrix.one_mulVec,
      Matrix.mulVec_mulVec β Xᵀ X, ← hg1,
      Matrix.mulVec_mulVec β (wlsGram X (fun _ ↦ 1))⁻¹ (wlsGram X (fun _ ↦ 1)),
      Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec, sub_self]
  have hnorm_eq : ∀ x, weightedNormSq (1 : Matrix ι ι ℝ) (hStar x) =
      ∑ j : κ, ∑ k : κ, ((Xᵀ * X)⁻¹ j k) * (xStar x k * xStar x j) := fun x ↦ by
    have hw1 := weightedNormSq_wlsHatVec X (fun _ ↦ 1) (fun _ ↦ 1) (xStar x)
    rw [Matrix.diagonal_one] at hw1
    dsimp only [hStar]
    rw [hw1]
    have hmid : (wlsGram X (fun _ ↦ 1))⁻¹ * Xᵀ * (1 : Matrix ι ι ℝ) * (1 : Matrix ι ι ℝ) *
        (1 : Matrix ι ι ℝ) * X * (wlsGram X (fun _ ↦ 1))⁻¹ = (Xᵀ * X)⁻¹ := by
      simp only [Matrix.mul_one]
      calc (wlsGram X (fun _ ↦ 1))⁻¹ * Xᵀ * X * (wlsGram X (fun _ ↦ 1))⁻¹
          = (wlsGram X (fun _ ↦ 1))⁻¹ * wlsGram X (fun _ ↦ 1) *
              (wlsGram X (fun _ ↦ 1))⁻¹ := by
            simp only [hg1, Matrix.mul_assoc]
        _ = (Xᵀ * X)⁻¹ := by rw [Matrix.nonsing_inv_mul _ hG, Matrix.one_mul, hg1]
    rw [hmid]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hint_var : Integrable (fun x ↦ weightedNormSq (1 : Matrix ι ι ℝ) (hStar x)) Q := by
    simp_rw [hnorm_eq]
    exact integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
      (hint_xx k j).const_mul _
  have hint_bias : Integrable (fun x ↦ (xStar x ⬝ᵥ β - hStar x ⬝ᵥ μ) ^ 2) Q := by
    simp_rw [hbias0, zero_pow two_ne_zero]
    exact integrable_zero _ _ _
  rw [errR_unweighted_bias_variance hL2 hL2Star hmean hmeanStar hvar hvarStar huncorr hindepStar
    hint_bias hint_var]
  simp_rw [hbias0, zero_pow two_ne_zero, integral_zero, add_zero, one_mul, hnorm_eq]
  rw [integral_finsetSum (f := fun j x ↦ ∑ k : κ, ((Xᵀ * X)⁻¹ j k) * (xStar x k * xStar x j)) _
    fun j _ ↦ integrable_finsetSum _ fun k _ ↦ (hint_xx k j).const_mul _]
  have hinner : ∀ j : κ,
      ∫ x, (∑ k : κ, ((Xᵀ * X)⁻¹ j k) * (xStar x k * xStar x j)) ∂Q = (Xᵀ * X)⁻¹ j j := fun j ↦ by
    rw [integral_finsetSum _ fun k _ ↦ (hint_xx k j).const_mul _]
    have hterm : ∀ k : κ, ∫ x, ((Xᵀ * X)⁻¹ j k) * (xStar x k * xStar x j) ∂Q =
        if k = j then (Xᵀ * X)⁻¹ j j else 0 := fun k ↦ by
      rw [integral_const_mul, hiso k j]
      by_cases hkj : k = j <;> simp [hkj]
    simp_rw [hterm]
    simp
  simp_rw [hinner]
  rfl

end EstimateDfRAndSynthetic

/-! ### Concrete Intended-Domain Non-Vacuity Witness for Section 5 -/

section LoocvNonVacuity

/-- **Intended-domain non-vacuity witness for Section 5**:
On the heteroscedastic dataset $n = 3$, $p = 1$ with $X = (1, 1, 2)^{\mathsf{T}}$,
$\tau = (1/2, 1, 3/2)$ ($\bar{\tau} = 1$), and optimal weights $q_i = w_i = 1/\tau_i$:
1. $X$ has full column rank and $X^{\mathsf{T}} Q X$ is invertible;
2. every leverage satisfies $h_{ii} \in (0, 1)$, so $1 - h_{ii} \neq 0$ and all three leave-one-out
   WLS Gram matrices $(X^{-i})^{\mathsf{T}} Q^{-i} X^{-i}$ are simultaneously invertible;
3. the LOOCV excess-bias operator $A = (I_3 - H)^{\mathsf{T}} D (I_3 - H)$ has strictly positive
   variance-weighted trace $\mathrm{tr}(A T) > 0$. -/
theorem loocv_wls_nonvacuity_witness :
    let X : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 1 else if i = 1 then 1 else 2
    let τ : Fin 3 → ℝ := ![1 / 2, 1, 3 / 2]
    let w : Fin 3 → ℝ := fun i ↦ (τ i)⁻¹
    Function.Injective X.mulVec ∧
      (∀ i, 0 < τ i) ∧
      meanVal τ = 1 ∧
      IsUnit (wlsGram X w).det ∧
      (∀ i, 1 - wlsHatMatrix X w i i ≠ 0) ∧
      (∀ i, IsUnit (wlsGram (deleteObsDesign X i) (deleteObsVec w i)).det) ∧
      0 < (loocvMatrixA (wlsHatMatrix X w) w * Matrix.diagonal τ).trace := by
  intro X τ w
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, X, Matrix.of_apply,
      ↓reduceIte, one_mul] at h0
    ext j; fin_cases j; exact h0
  have hτ : ∀ i : Fin 3, 0 < τ i := fun i ↦ by fin_cases i <;> simp [τ]
  have hmean : meanVal τ = 1 := by
    simp only [meanVal_def, Fin.sum_univ_three, Fintype.card_fin, τ]
    norm_num
  have hw_pos : ∀ i : Fin 3, 0 < w i := fun i ↦ inv_pos.mpr (hτ i)
  have hG : IsUnit (wlsGram X w).det := isUnit_det_wlsGram_of_injective hX hw_pos
  have hG_val : wlsGram X w = Matrix.of fun _ _ ↦ (17 / 3 : ℝ) := by
    ext j k; fin_cases j; fin_cases k
    rw [wlsGram_def]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, X, w, τ, Matrix.of_apply]
    norm_num
  have hG_inv : (wlsGram X w)⁻¹ = Matrix.of fun _ _ ↦ (3 / 17 : ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [hG_val]
    ext j k; fin_cases j; fin_cases k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply_eq, Fin.sum_univ_one]
    norm_num
  have hH_diag0 : wlsHatMatrix X w 0 0 = 6 / 17 := by
    rw [wlsHatMatrix_diag_eq, hG_inv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, X, w, τ, Matrix.of_apply]
    norm_num
  have hH_diag1 : wlsHatMatrix X w 1 1 = 3 / 17 := by
    rw [wlsHatMatrix_diag_eq, hG_inv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, X, w, τ, Matrix.of_apply]
    norm_num
  have hH_diag2 : wlsHatMatrix X w 2 2 = 8 / 17 := by
    rw [wlsHatMatrix_diag_eq, hG_inv]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, X, w, τ, Matrix.of_apply]
    norm_num
  have hii : ∀ i : Fin 3, 1 - wlsHatMatrix X w i i ≠ 0 := by
    intro i; fin_cases i
    · dsimp; rw [hH_diag0]; norm_num
    · dsimp; rw [hH_diag1]; norm_num
    · dsimp; rw [hH_diag2]; norm_num
  have hGm : ∀ i : Fin 3, IsUnit (wlsGram (deleteObsDesign X i) (deleteObsVec w i)).det :=
    fun i ↦ (isUnit_det_wlsGram_deleteObsDesign_iff hG i).mpr (hii i)
  have htr_pos : 0 < (loocvMatrixA (wlsHatMatrix X w) w * Matrix.diagonal τ).trace := by
    have hH_val : wlsHatMatrix X w =
        Matrix.of fun (i j : Fin 3) ↦
          match i, j with
          | 0, 0 => (6 / 17 : ℝ) | 0, 1 => 3 / 17 | 0, 2 => 4 / 17
          | 1, 0 => 6 / 17 | 1, 1 => 3 / 17 | 1, 2 => 4 / 17
          | 2, 0 => 12 / 17 | 2, 1 => 6 / 17 | 2, 2 => 8 / 17 := by
      rw [wlsHatMatrix_def, hG_inv]
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_three, Fin.sum_univ_one, X, w, τ, Matrix.of_apply]; norm_num)
    rw [loocvMatrixA_def, loocvDiagD_def, hH_val]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.transpose_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      Fin.sum_univ_three, w, τ]
    norm_num
  exact ⟨hX, hτ, hmean, hG, hii, hGm, htr_pos⟩

end LoocvNonVacuity

end Papers.arxiv_2204_07021
