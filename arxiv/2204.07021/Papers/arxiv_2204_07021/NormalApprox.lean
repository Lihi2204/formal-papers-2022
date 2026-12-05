module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Bo Luan, Yoonkyung Lee, Yunzhang Zhu, "On Measuring Model Complexity in Heteroscedastic Linear
Regression", arXiv:2204.07021 (v1), https://arxiv.org/abs/2204.07021. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2204_07021.SubsetRegression
public import TauCeti.Probability.Distributions.Wishart.Basic
public import TauCeti.Probability.Distributions.Wishart.Inverse.Basic

import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Positivity
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Inverse.Moments

/-!
# Optimal Subset Monotonicity, Effective Sample Size, and Normal Inverse-Wishart Approximation

Formalizes the second half of Section 4.1 (`\label{subsec: subset_regression}`, lines 410–442) and
Appendix A.5 (`\label{pf: dfR_wls_normal_approx}`, lines 890–916) of Luan, Lee, and Zhu
(`arXiv:2204.07021v1`):
- Optimal-weight orthogonality $(I_n - \tilde{H}) U M = 0$ and strict monotonicity of
  $\mathrm{df}_{\mathrm{R}}(p)$ along nested predictor subsets when $w \propto 1/\tau$, contrasted
  with a concrete full-rank heteroscedastic witness where $\Delta \mathrm{df}_{\mathrm{R}} < 0$
  under misspecified equal weights.
- Continuous and integer effective sample size $n_\tau$ (`effectiveSampleSizeReal`,
  `effectiveSampleSizeNat`), Cauchy–Schwarz bound $n_\tau \le n$, equality characterization
  ($\tilde{n}_\tau = n$ iff all $\tau_i$ are equal), and the normal-predictor approximation
  $\mathrm{df}_{\mathrm{R}}(p) \approx \frac{p}{2} \zeta_\tau (1 + n_\tau / (n_\tau - p - 1))$
  together with its homoscedastic OLS specialization.
- Exact probabilistic and linear-algebraic steps of Appendix A.5: independent-weight covariance
  factorization $\Sigma_x = (\bar{w} / \mathbb{E}[w_\ast]) \Sigma_p$, whitened Gram trace identity,
  Wishart law of $\sum_{r=1}^\nu z_r z_r^{\mathsf{T}}$ for standard normal predictors, and exact
  inverse-Wishart trace expectation $\mathbb{E}[\mathrm{tr}(V^{-1})] = p / (\nu - p - 1)$ for
  $\nu > p + 1$.

## Main declarations

- `Papers.«arxiv-2204.07021».one_sub_normalizedProj_mul_normalizedU_mul_subsetM`,
  `Papers.«arxiv-2204.07021».dfRWls_lt_appendPredictorCol_optimal`,
  `Papers.«arxiv-2204.07021».dfRWls_appendPredictorCol_sub_neg_example`: optimal-weight
  orthogonality, strict subset monotonicity of $\mathrm{df}_{\mathrm{R}}$, and negativity witness
  under misspecified weights.
- `Papers.«arxiv-2204.07021».effectiveSampleSizeReal`,
  `Papers.«arxiv-2204.07021».effectiveSampleSizeNat`,
  `Papers.«arxiv-2204.07021».effectiveSampleSizeReal_le_card`,
  `Papers.«arxiv-2204.07021».effectiveSampleSizeReal_eq_card_iff`,
  `Papers.«arxiv-2204.07021».effectiveSampleSizeNat_le_card`: effective sample size $n_\tau$ and
  its Cauchy–Schwarz bounds.
- `Papers.«arxiv-2204.07021».dfRNormalApprox`,
  `Papers.«arxiv-2204.07021».dfRNormalApprox_ones`,
  `Papers.«arxiv-2204.07021».cov_indep_weight_eq_smul`,
  `Papers.«arxiv-2204.07021».whitened_trace_wlsGram_inv_mul_sigma`,
  `Papers.«arxiv-2204.07021».hasLaw_whitened_wishartGram`,
  `Papers.«arxiv-2204.07021».integral_trace_inverseWishartMeasure_one`,
  `Papers.«arxiv-2204.07021».dfRNormalApprox_eq_half_harmonicMean_mul`: normal approximation
  formula and exact Appendix A.5 derivations.

## Source correspondence

From `predictive_df_wls_arxiv.tex` (`arXiv:2204.07021v1`):
- Section 4.1 (lines 410–414, `\label{eq: dfR_wls_subset_special}`):
  `one_sub_normalizedProj_mul_normalizedU_mul_subsetM`, `dfRWls_lt_appendPredictorCol_optimal`,
  `dfRWls_appendPredictorCol_sub_neg_example`.
- Remark 4.1 (`\label{eq: dfR_wls_normal_approx}`, `\label{eq: dfR_ols_normal_approx}`) and
  Appendix A.5 (`\label{pf: dfR_wls_normal_approx}`):
  `effectiveSampleSizeReal`, `effectiveSampleSizeNat`, `effectiveSampleSizeReal_le_card`,
  `effectiveSampleSizeReal_eq_card_iff`, `effectiveSampleSizeNat_le_card`, `dfRNormalApprox`,
  `dfRNormalApprox_ones`, `cov_indep_weight_eq_smul`, `whitened_trace_wlsGram_inv_mul_sigma`,
  `hasLaw_whitened_wishartGram`, `integral_trace_inverseWishartMeasure_one`,
  `dfRNormalApprox_eq_half_harmonicMean_mul`.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_07021

/-! ### Optimal-Weight Orthogonality, Monotonicity, and Misspecified-Weight Counterexample -/

private lemma nonempty_of_appendPredictorCol' {ι κ : Type*} [Fintype κ]
    {X : Matrix ι κ ℝ} {xNew : ι → ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec) : Nonempty ι := by
  by_contra hemp
  rw [not_nonempty_iff] at hemp
  have h0 : appendPredictorCol X xNew *ᵥ Sum.elim 0 (fun _ ↦ (1 : ℝ)) =
      appendPredictorCol X xNew *ᵥ 0 := funext fun i ↦ hemp.elim i
  simpa using congrFun (hAug h0) (Sum.inr ())

section OptimalOrthogonality

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

private lemma normalizedU_optimal {τ : ι → ℝ} [Nonempty ι] (hτ : ∀ i, 0 < τ i)
    {c : ℝ} (hc : 0 < c) :
    normalizedU τ (fun i ↦ c * (τ i)⁻¹) = harmonicMean τ • (1 : Matrix ι ι ℝ) := by
  set w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
  rw [normalizedU_def]
  have hwbar : meanVal w = c * (harmonicMean τ)⁻¹ := by
    simp only [w, meanVal_smul, meanVal_inv_eq_inv_harmonicMean]
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, w, hwbar]
    have hti : τ i ≠ 0 := (hτ i).ne'
    have hhm : harmonicMean τ ≠ 0 := (harmonicMean_pos hτ).ne'
    field_simp [hc.ne', hti, hhm]
  · simp [hij]

/-- **Optimal-weight orthogonality $(I_n - \tilde{H}) U M = 0$** (Section 4.1, line 410):
when $w_i = c / \tau_i$ ($c > 0$, $\tau_i > 0$) and $X$ has full column rank, the matrix product
$(I_n - \tilde{H}) U M$ vanishes identically, eliminating the cross term in
`\label{eq: Ddf_wls_general}`. -/
theorem one_sub_normalizedProj_mul_normalizedU_mul_subsetM [Nonempty ι] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) {c : ℝ} (hc : 0 < c)
    (SigmaMat : Matrix κ κ ℝ) :
    let w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
    (1 - normalizedProj X w) * normalizedU τ w * subsetM X w SigmaMat = 0 := by
  intro w
  have hw : ∀ i, 0 < w i := fun i ↦ mul_pos hc (inv_pos.mpr (hτ i))
  have hG : IsUnit ((normalizedDesign X w)ᵀ * normalizedDesign X w).det :=
    isUnit_det_normalizedDesign_gram hX hw
  rw [normalizedU_optimal hτ hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, subsetM_def,
    show (1 - normalizedProj X w) *
        (normalizedDesign X w * ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * SigmaMat *
          ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ) =
      ((1 - normalizedProj X w) * normalizedDesign X w) *
        (((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * SigmaMat *
          ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ * (normalizedDesign X w)ᵀ) by
      simp only [Matrix.mul_assoc],
    one_sub_normalizedProj_mul_normalizedDesign hG, Matrix.zero_mul, smul_zero]

/-- **Strict monotonicity of $\mathrm{df}_{\mathrm{R}}$ under optimal weights** (Section 4.1,
lines 410–414, `\label{eq: dfR_wls_subset_special}`): when $w_i = c / \tau_i$ ($c > 0$,
$\tau_i > 0$), `[X, xNew]` has full column rank, and the $(p+1) \times (p+1)$ second-moment matrix
$\Sigma_{p+1}$ is positive definite, adding `xNew` strictly increases $\mathrm{df}_{\mathrm{R}}$:
$\mathrm{df}_{\mathrm{R}}(X, \Sigma_p) <
\mathrm{df}_{\mathrm{R}}([X, x_{\mathrm{new}}], \Sigma_{p+1})$. -/
theorem dfRWls_lt_appendPredictorCol_optimal {X : Matrix ι κ ℝ} {xNew τ : ι → ℝ} {c : ℝ}
    {SigmaMat : Matrix κ κ ℝ} {phiVec : κ → ℝ} {sigmaSqNew : ℝ}
    (hAug : Function.Injective (appendPredictorCol X xNew).mulVec)
    (hc : 0 < c) (hτ : ∀ i, 0 < τ i)
    (hPos : (appendCovBlock SigmaMat phiVec sigmaSqNew).PosDef) :
    let w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
    dfRWls X w τ w SigmaMat <
      dfRWls (appendPredictorCol X xNew) w τ w (appendCovBlock SigmaMat phiVec sigmaSqNew) := by
  intro w
  have _ : Nonempty ι := nonempty_of_appendPredictorCol' hAug
  obtain ⟨hS_pos, ha_pos⟩ := schurScalar_pos_of_posDef hPos
  have hSymm : SigmaMat.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hS_pos.isHermitian.eq
  have hUnit : IsUnit SigmaMat.det := (Matrix.isUnit_iff_isUnit_det _).mp hS_pos.isUnit
  have hw : ∀ i, 0 < w i := fun i ↦ mul_pos hc (inv_pos.mpr (hτ i))
  have hX : Function.Injective X.mulVec := injective_mulVec_of_appendPredictorCol hAug
  rw [← sub_pos, dfRWls_appendPredictorCol_sub hAug hw hSymm hUnit]
  have hdelta_pos : 0 < dfFWls (appendPredictorCol X xNew) w τ w - dfFWls X w τ w :=
    sub_pos.mpr (dfFWls_lt_appendPredictorCol hAug hw hτ)
  have hb_pos := normalizedResidual_normSq_pos hAug hw
  have horth : weightedInner (normalizedU τ w * subsetM X w SigmaMat)
      (normalizedResidual X xNew w)
      (normalizedVec xNew w - normalizedDesign X w *ᵥ (SigmaMat⁻¹ *ᵥ phiVec)) = 0 := by
    have hzero : (1 - normalizedProj X w) * normalizedU τ w * subsetM X w SigmaMat = 0 :=
      one_sub_normalizedProj_mul_normalizedU_mul_subsetM hX hτ hc SigmaMat
    rw [weightedInner_def, normalizedResidual_def, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct_comm, (one_sub_normalizedProj_isSymm X w).eq,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hzero, Matrix.zero_mulVec, dotProduct_zero]
  have hgram_inv_symm : (((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hM_nonneg : 0 ≤ weightedNormSq (subsetM X w SigmaMat)
      (normalizedVec xNew w - normalizedDesign X w *ᵥ (SigmaMat⁻¹ *ᵥ phiVec)) := by
    set v := normalizedVec xNew w - normalizedDesign X w *ᵥ (SigmaMat⁻¹ *ᵥ phiVec)
    set u := ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *ᵥ ((normalizedDesign X w)ᵀ *ᵥ v)
    have hsub : subsetM X w SigmaMat *ᵥ v = normalizedDesign X w *ᵥ
        (((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ *ᵥ (SigmaMat *ᵥ u)) := by
      simp only [subsetM_def, u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [weightedNormSq_def, hsub, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hgram_inv_symm.eq]
    simpa only [star_trivial] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_pos.posSemidef).2 u
  rw [horth, zero_div, mul_zero, sub_zero]
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  positivity

end OptimalOrthogonality

section NegIncrementExample

/-- **Concrete witness that $\Delta \mathrm{df}_{\mathrm{R}}$ can be strictly negative under
misspecified weights** (Section 4.1, line 410):
for $n = 3$, $w \equiv 1$, $\tau = (20, 1, 1)$, $X = (1, 1, 0)^{\mathsf{T}}$,
$x_{\mathrm{new}} = (1, 0, 0)^{\mathsf{T}}$, and $\Sigma_{p+1} = \mathrm{diag}(1, 1/100)$,
`[X, xNew]` has full column rank, $\Sigma_{p+1}$ is positive definite, and
$\Delta \mathrm{df}_{\mathrm{R}} = -81/100 < 0$. -/
theorem dfRWls_appendPredictorCol_sub_neg_example :
    let X : Matrix (Fin 3) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then 1 else if i = 1 then 1 else 0
    let xNew : Fin 3 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let w : Fin 3 → ℝ := fun _ ↦ 1
    let τ : Fin 3 → ℝ := fun i ↦ if i = 0 then 20 else 1
    let SigmaMat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let phiVec : Fin 1 → ℝ := 0
    let sigmaSqNew : ℝ := 1 / 100
    Function.Injective (appendPredictorCol X xNew).mulVec ∧
      (appendCovBlock SigmaMat phiVec sigmaSqNew).PosDef ∧
      dfRWls (appendPredictorCol X xNew) w τ w (appendCovBlock SigmaMat phiVec sigmaSqNew) -
        dfRWls X w τ w SigmaMat < 0 := by
  intro X xNew w τ SigmaMat phiVec sigmaSqNew
  have hAug : Function.Injective (appendPredictorCol X xNew).mulVec := by
    intro u v huv; have h0 := congrFun huv 0; have h1 := congrFun huv 1
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      PUnit.default_eq_unit, Finset.sum_singleton, Fin.default_eq_zero,
      appendPredictorCol_apply_inl, appendPredictorCol_apply_inr, X, xNew,
      Matrix.of_apply] at h0 h1
    norm_num [Fin.ext_iff] at h0 h1
    ext (j | _); · fin_cases j; exact h1
    · linarith
  have hPos : (appendCovBlock SigmaMat phiVec sigmaSqNew).PosDef := by
    rw [show appendCovBlock SigmaMat phiVec sigmaSqNew =
        Matrix.diagonal (Sum.elim (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ : Unit ↦ (1 / 100 : ℝ))) by
      ext (j | _) (k | _); · fin_cases j; fin_cases k; rfl
      · fin_cases j; rfl
      · fin_cases k; rfl
      · rfl, Matrix.posDef_diagonal_iff]
    rintro (_ | _) <;> norm_num
  refine ⟨hAug, hPos, ?_⟩
  have hw : ∀ i : Fin 3, 0 < w i := fun _ ↦ zero_lt_one
  rw [dfRWls_appendPredictorCol_sub hAug hw Matrix.isSymm_one (by simp)]
  have hwbar : meanVal w = 1 := meanVal_const 1
  have hXtilde : normalizedDesign X w = X := by ext i j; simp [normalizedDesign_def, w, hwbar]
  have hxtilde : normalizedVec xNew w = xNew := by ext i; simp [w, hwbar]
  have hGinv : ((normalizedDesign X w)ᵀ * normalizedDesign X w)⁻¹ =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) := by
    apply Matrix.inv_eq_right_inv; rw [hXtilde]; ext j k; fin_cases j; fin_cases k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply_eq,
      Fin.sum_univ_three, Fin.sum_univ_one, X]; norm_num
  have hProj : normalizedProj X w =
      Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 / 2 : ℝ) else 0 := by
    rw [normalizedProj_def, hGinv, hXtilde]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_one, X];
        norm_num)
  have hr : normalizedResidual X xNew w =
      fun i ↦ if i = 0 then (1 / 2 : ℝ) else if i = 1 then (-1 / 2 : ℝ) else 0 := by
    rw [normalizedResidual_def, Matrix.sub_mulVec, Matrix.one_mulVec, hProj, hxtilde]
    ext i; fin_cases i <;>
      (simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
        xNew]; norm_num)
  have hb :
      weightedNormSq (1 : Matrix (Fin 3) (Fin 3) ℝ) (normalizedResidual X xNew w) = 1 / 2 := by
    rw [weightedNormSq_one, hr, Fin.sum_univ_three]; norm_num
  have hU : normalizedU τ w = Matrix.diagonal τ := by
    rw [normalizedU_def, hwbar]; ext i j; by_cases hij : i = j <;> simp [hij, w]
  have hrU : weightedNormSq (normalizedU τ w) (normalizedResidual X xNew w) = 21 / 4 := by
    rw [hU, weightedNormSq_diagonal, hr, Fin.sum_univ_three]; simp only [τ]; norm_num
  have hM : subsetM X w SigmaMat =
      Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1) then (1 / 4 : ℝ) else 0 := by
    rw [subsetM_def, hGinv, hXtilde]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp only [SigmaMat, Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.of_apply, Fin.sum_univ_one, X]; norm_num)
  have hM_norm : weightedNormSq (subsetM X w SigmaMat) xNew = 1 / 4 := by
    rw [weightedNormSq_def, hM]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply, xNew]; norm_num
  have hUM_inner : weightedInner (normalizedU τ w * subsetM X w SigmaMat)
      (normalizedResidual X xNew w) xNew = 19 / 8 := by
    rw [weightedInner_def, hU, hM, hr]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.diagonal_mul, Matrix.of_apply,
      τ, xNew]; norm_num
  rw [show dfFWls (appendPredictorCol X xNew) w τ w - dfFWls X w τ w = 21 / 2 by
      rw [dfFWls_appendPredictorCol_sub hAug hw, hrU, hb]; norm_num,
    show normalizedVec xNew w - normalizedDesign X w *ᵥ (SigmaMat⁻¹ *ᵥ phiVec) = xNew by
      simp [phiVec, hxtilde],
    hb, hM_norm, show schurScalar SigmaMat phiVec sigmaSqNew = 1 / 100 by
      simp [schurScalar_def, phiVec, sigmaSqNew], hUM_inner]
  simp only [Fintype.card_fin]; norm_num

end NegIncrementExample

/-! ### Effective Sample Size $n_\tau$ and Normal Approximation (Remark 4.1 & Appendix A.5) -/

section EffectiveSampleSize

variable {ι : Type*} [Fintype ι]

/-- Continuous effective sample size ratio
$\tilde{n}_\tau = (\sum_{i=1}^n \tau_i^{-1})^2 / \sum_{i=1}^n \tau_i^{-2}$
(`\label{eq: dfR_wls_normal_approx}`, `\label{pf: dfR_wls_normal_approx}`). -/
def effectiveSampleSizeReal (τ : ι → ℝ) : ℝ :=
  (∑ i : ι, (τ i)⁻¹) ^ 2 / ∑ i : ι, ((τ i)⁻¹) ^ 2

lemma effectiveSampleSizeReal_def (τ : ι → ℝ) :
    effectiveSampleSizeReal τ = (∑ i : ι, (τ i)⁻¹) ^ 2 / ∑ i : ι, ((τ i)⁻¹) ^ 2 := rfl

/-- Normalized-weight representation of `effectiveSampleSizeReal` (Appendix A.5): when
$w_i = c / \tau_i$ ($c \neq 0$), $\tilde{n}_\tau = (\sum_i (w_i / (n\bar{w}))^2)^{-1}$. -/
lemma effectiveSampleSizeReal_eq_inv_sum_norm_weights [Nonempty ι] {c : ℝ} (hc : c ≠ 0)
    (τ : ι → ℝ) :
    let w : ι → ℝ := fun i ↦ c * (τ i)⁻¹
    effectiveSampleSizeReal τ =
      (∑ i : ι, (w i / ((Fintype.card ι : ℝ) * meanVal w)) ^ 2)⁻¹ := by
  intro w
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hdenom : (Fintype.card ι : ℝ) * meanVal w = c * ∑ i : ι, (τ i)⁻¹ := by
    simp only [w, meanVal_def, ← Finset.mul_sum]; field_simp [hcard]
  have hterm : ∀ i : ι, w i / ((Fintype.card ι : ℝ) * meanVal w) =
      (τ i)⁻¹ / ∑ j : ι, (τ j)⁻¹ := fun i ↦ by rw [hdenom]; exact mul_div_mul_left _ _ hc
  simp_rw [hterm, div_pow, ← Finset.sum_div, inv_div, effectiveSampleSizeReal_def]

/-- Nearest-integer effective sample size $n_\tau = \mathrm{round}(\tilde{n}_\tau)$
(`effectiveSampleSizeReal_nonneg` guarantees $\tilde{n}_\tau \ge 0$ unconditionally)
(`\label{eq: dfR_wls_normal_approx}`). -/
def effectiveSampleSizeNat (τ : ι → ℝ) : ℕ :=
  Int.toNat (round (effectiveSampleSizeReal τ))

lemma effectiveSampleSizeNat_def (τ : ι → ℝ) :
    effectiveSampleSizeNat τ = Int.toNat (round (effectiveSampleSizeReal τ)) := rfl

lemma effectiveSampleSizeReal_nonneg (τ : ι → ℝ) : 0 ≤ effectiveSampleSizeReal τ :=
  div_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma round_effectiveSampleSizeReal_nonneg (τ : ι → ℝ) :
    0 ≤ round (effectiveSampleSizeReal τ) := by
  rw [round_eq]; exact Int.floor_nonneg.mpr (by linarith [effectiveSampleSizeReal_nonneg τ])

lemma cast_effectiveSampleSizeNat_eq_round (τ : ι → ℝ) :
    (effectiveSampleSizeNat τ : ℤ) = round (effectiveSampleSizeReal τ) :=
  Int.toNat_of_nonneg (round_effectiveSampleSizeReal_nonneg τ)

/-- Strict positivity $0 < \tilde{n}_\tau$ when $\iota$ is nonempty and $\tau_i > 0$. -/
lemma effectiveSampleSizeReal_pos [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    0 < effectiveSampleSizeReal τ :=
  div_pos (sq_pos_of_pos (Finset.sum_pos (fun i _ ↦ inv_pos.mpr (hτ i)) Finset.univ_nonempty))
    (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.mpr (hτ i))) Finset.univ_nonempty)

/-- **Cauchy–Schwarz upper bound $\tilde{n}_\tau \le n$** (Section 4.1, line 436). -/
theorem effectiveSampleSizeReal_le_card [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    effectiveSampleSizeReal τ ≤ Fintype.card ι := by
  rw [effectiveSampleSizeReal_def, div_le_iff₀
    (Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.mpr (hτ i))) Finset.univ_nonempty)]
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    mul_comm (Fintype.card ι : ℝ)] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) (fun i ↦ (τ i)⁻¹)

/-- **Equality characterization $\tilde{n}_\tau = n$** (Section 4.1, lines 432–436): for positive
$\tau_i > 0$, `effectiveSampleSizeReal τ = Fintype.card ι` iff all $\tau_i$ are equal. -/
theorem effectiveSampleSizeReal_eq_card_iff [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    effectiveSampleSizeReal τ = Fintype.card ι ↔ ∀ i j : ι, τ i = τ j := by
  have hden : 0 < ∑ i : ι, ((τ i)⁻¹) ^ 2 :=
    Finset.sum_pos (fun i _ ↦ sq_pos_of_pos (inv_pos.mpr (hτ i))) Finset.univ_nonempty
  constructor
  · intro heq i j
    rw [effectiveSampleSizeReal_def, div_eq_iff hden.ne'] at heq
    have hdiff : ∑ a : ι, ∑ b : ι, ((τ a)⁻¹ - (τ b)⁻¹) ^ 2 = 0 := by
      simp_rw [show ∀ a b : ι, ((τ a)⁻¹ - (τ b)⁻¹) ^ 2 =
        ((τ a)⁻¹) ^ 2 - 2 * ((τ a)⁻¹ * (τ b)⁻¹) + ((τ b)⁻¹) ^ 2 from fun _ _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      linarith [show ∑ a : ι, (τ a)⁻¹ * ∑ b : ι, (τ b)⁻¹ = (∑ a : ι, (τ a)⁻¹) ^ 2 by
        rw [← Finset.sum_mul, sq]]
    have ha0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
      Finset.sum_nonneg fun b _ ↦ sq_nonneg ((τ a)⁻¹ - (τ b)⁻¹)).mp hdiff i (Finset.mem_univ i)
    exact inv_injective (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
        sq_nonneg ((τ i)⁻¹ - (τ b)⁻¹)).mp ha0 j (Finset.mem_univ j))))
  · intro hconst; obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [show τ = fun _ ↦ τ i₀ from funext fun i ↦ hconst i i₀, effectiveSampleSizeReal_def]
    have hi0 : τ i₀ ≠ 0 := (hτ i₀).ne'
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hi0]

/-- **Integer effective sample size bound $n_\tau \le n$** (Section 4.1, line 436). -/
theorem effectiveSampleSizeNat_le_card [Nonempty ι] {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i) :
    effectiveSampleSizeNat τ ≤ Fintype.card ι := by
  have hround : round (effectiveSampleSizeReal τ) ≤ (Fintype.card ι : ℤ) := by
    rw [round_eq]; refine Int.floor_le_iff.mpr ?_; push_cast
    linarith [effectiveSampleSizeReal_le_card hτ]
  have hcast := cast_effectiveSampleSizeNat_eq_round τ
  omega

/-- Normal-predictor approximation to $\mathrm{df}_{\mathrm{R}}(p)$ under optimal weights
$w = 1/\tau$ (`\label{eq: dfR_wls_normal_approx}`):
$\frac{p}{2} \zeta_\tau (1 + n_\tau / (n_\tau - p - 1))$. -/
def dfRNormalApprox (p : ℕ) (τ : ι → ℝ) : ℝ :=
  ((p : ℝ) / 2) * harmonicMean τ *
    (1 + (effectiveSampleSizeNat τ : ℝ) / ((effectiveSampleSizeNat τ : ℝ) - (p : ℝ) - 1))

lemma dfRNormalApprox_def (p : ℕ) (τ : ι → ℝ) :
    dfRNormalApprox p τ = ((p : ℝ) / 2) * harmonicMean τ *
      (1 + (effectiveSampleSizeNat τ : ℝ) /
        ((effectiveSampleSizeNat τ : ℝ) - (p : ℝ) - 1)) := rfl

/-- **Homoscedastic specialization of `dfRNormalApprox`** (`\label{eq: dfR_ols_normal_approx}`). -/
theorem dfRNormalApprox_ones [Nonempty ι] (p : ℕ) :
    harmonicMean (fun _ : ι ↦ (1 : ℝ)) = 1 ∧
      effectiveSampleSizeNat (fun _ : ι ↦ (1 : ℝ)) = Fintype.card ι ∧
      dfRNormalApprox p (fun _ : ι ↦ (1 : ℝ)) =
        ((p : ℝ) / 2) * (1 + (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) - (p : ℝ) - 1)) := by
  have hhm : harmonicMean (fun _ : ι ↦ (1 : ℝ)) = 1 := harmonicMean_const
  have hnat : effectiveSampleSizeNat (fun _ : ι ↦ (1 : ℝ)) = Fintype.card ι := by
    rw [effectiveSampleSizeNat_def,
      (effectiveSampleSizeReal_eq_card_iff (fun _ ↦ zero_lt_one)).mpr fun _ _ ↦ rfl,
      round_natCast, Int.toNat_natCast]
  exact ⟨hhm, hnat, by rw [dfRNormalApprox_def, hhm, hnat, mul_one]⟩

end EffectiveSampleSize

/-! ### Appendix A.5: Exact Independence, Whitened Gram Trace, and Inverse-Wishart Expectation -/

section AppendixA5

/-- **Independence covariance factorization** (Appendix A.5, `\label{pf: dfR_wls_normal_approx}`,
line 893): if $w_\ast$ is independent of $x_\ast$ (`wStar ⟂ᵢ[P] xStar`), then
$\Sigma_x = \frac{\bar{w}}{\mathbb{E}[w_\ast]} \Sigma_p$. -/
theorem cov_indep_weight_eq_smul {Ω κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wStar : Ω → ℝ} {xStar : Ω → κ → ℝ} (hindep : wStar ⟂ᵢ[P] xStar)
    (hw_meas : AEStronglyMeasurable wStar P) (hx_meas : AEStronglyMeasurable xStar P)
    (hw_exp : ∫ ω, wStar ω ∂P ≠ 0) {wBar : ℝ} (hwBar : wBar ≠ 0) :
    let SigmaX : Matrix κ κ ℝ := Matrix.of fun j k ↦ ∫ ω, xStar ω j * xStar ω k ∂P
    let SigmaP : Matrix κ κ ℝ := Matrix.of fun j k ↦
      (∫ ω, wStar ω * (xStar ω j * xStar ω k) ∂P) / wBar
    SigmaX = (wBar / ∫ ω, wStar ω ∂P) • SigmaP := by
  intro SigmaX SigmaP; ext j k
  simp only [SigmaX, SigmaP, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  let g : (κ → ℝ) → ℝ := fun v ↦ v j * v k
  have hg_meas : Measurable g := (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hg_cont : Continuous g := (continuous_apply j).mul (continuous_apply k)
  have hprod : ∫ ω, wStar ω * (xStar ω j * xStar ω k) ∂P =
      (∫ ω, wStar ω ∂P) * ∫ ω, xStar ω j * xStar ω k ∂P :=
    (hindep.comp measurable_id hg_meas).integral_fun_mul_eq_mul_integral hw_meas
      (hg_cont.comp_aestronglyMeasurable hx_meas)
  rw [hprod]; field_simp [hw_exp, hwBar]

/-- **Whitened Gram trace identity** (Appendix A.5, `\label{pf: dfR_wls_normal_approx}`, line 901):
if $C C^{\mathsf{T}} = \frac{\bar{w}}{\mathbb{E}[w_\ast]} \Sigma_p$ ($C$ invertible) and
$X = Z C^{\mathsf{T}}$, then
$n \bar{w} \mathrm{tr}((X^{\mathsf{T}} W X)^{-1} \Sigma_p) =
\frac{\mathbb{E}[w_\ast]}{\bar{w}}
\mathrm{tr}((\sum_i \frac{w_i}{n\bar{w}} z_i z_i^{\mathsf{T}})^{-1})$. -/
theorem whitened_trace_wlsGram_inv_mul_sigma {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [Nonempty ι]
    (Z : Matrix ι κ ℝ) {C SigmaP : Matrix κ κ ℝ} (hC : IsUnit C.det) {w : ι → ℝ}
    (hwbar : meanVal w ≠ 0) {expWStar : ℝ} (hexpW : expWStar ≠ 0)
    (hSigmaX : C * Cᵀ = (meanVal w / expWStar) • SigmaP) :
    let X : Matrix ι κ ℝ := Z * Cᵀ
    (Fintype.card ι : ℝ) * meanVal w * ((wlsGram X w)⁻¹ * SigmaP).trace =
      (expWStar / meanVal w) *
        ((∑ i : ι, (w i / ((Fintype.card ι : ℝ) * meanVal w)) •
          Matrix.vecMulVec (fun j ↦ Z i j) (fun j ↦ Z i j))⁻¹).trace := by
  intro X
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hCt : IsUnit Cᵀ.det := by rwa [Matrix.det_transpose]
  have hInvX : (wlsGram X w)⁻¹ = Cᵀ⁻¹ * (wlsGram Z w)⁻¹ * C⁻¹ := by
    rw [show wlsGram X w = C * wlsGram Z w * Cᵀ by
      simp only [X, wlsGram_def, Matrix.transpose_mul, Matrix.transpose_transpose,
        Matrix.mul_assoc]]
    by_cases hGZ : IsUnit (wlsGram Z w).det
    · refine Matrix.inv_eq_right_inv ?_
      calc C * wlsGram Z w * Cᵀ * (Cᵀ⁻¹ * (wlsGram Z w)⁻¹ * C⁻¹)
          = C * wlsGram Z w * (Cᵀ * Cᵀ⁻¹) * (wlsGram Z w)⁻¹ * C⁻¹ := by simp only [Matrix.mul_assoc]
        _ = C * (wlsGram Z w * (wlsGram Z w)⁻¹) * C⁻¹ := by
            rw [Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.mul_nonsing_inv _ hGZ, Matrix.mul_one, Matrix.mul_nonsing_inv _ hC]
    · have hnot : ¬ IsUnit (C * wlsGram Z w * Cᵀ).det := by
        rw [Matrix.det_mul, Matrix.det_mul]
        exact fun hu ↦ hGZ (IsUnit.mul_iff.mp (IsUnit.mul_iff.mp hu).1).2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hGZ,
        Matrix.mul_zero, Matrix.zero_mul]
  have htr1 : ((wlsGram X w)⁻¹ * SigmaP).trace =
      (expWStar / meanVal w) * ((wlsGram Z w)⁻¹).trace := by
    rw [hInvX, show SigmaP = (expWStar / meanVal w) • (C * Cᵀ) by
      rw [hSigmaX, smul_smul, show expWStar / meanVal w * (meanVal w / expWStar) = 1 by
        field_simp [hwbar, hexpW], one_smul], Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    calc (Cᵀ⁻¹ * (wlsGram Z w)⁻¹ * C⁻¹ * (C * Cᵀ)).trace
        = (Cᵀ⁻¹ * (wlsGram Z w)⁻¹ * (C⁻¹ * C) * Cᵀ).trace := by simp only [Matrix.mul_assoc]
      _ = ((wlsGram Z w)⁻¹ * (Cᵀ * Cᵀ⁻¹)).trace := by
          rw [Matrix.nonsing_inv_mul _ hC, Matrix.mul_one, Matrix.mul_assoc,
            Matrix.trace_mul_comm Cᵀ⁻¹, Matrix.mul_assoc]
      _ = ((wlsGram Z w)⁻¹).trace := by rw [Matrix.mul_nonsing_inv _ hCt, Matrix.mul_one]
  have hSumZ : ∑ i : ι, (w i / ((Fintype.card ι : ℝ) * meanVal w)) •
      Matrix.vecMulVec (fun j ↦ Z i j) (fun j ↦ Z i j) =
      ((Fintype.card ι : ℝ) * meanVal w)⁻¹ • wlsGram Z w := by
    rw [show wlsGram Z w = Matrix.of fun j k ↦ ∑ i : ι, w i * Z i j * Z i k by
      ext j k; rw [wlsGram_def, Matrix.mul_assoc,
        show Matrix.diagonal w * Z = Matrix.of fun i l ↦ w i * Z i l from
          Matrix.ext fun i l ↦ Matrix.diagonal_mul w Z i l]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring]
    ext j k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Matrix.of_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hInvSum : (((Fintype.card ι : ℝ) * meanVal w)⁻¹ • wlsGram Z w)⁻¹ =
      ((Fintype.card ι : ℝ) * meanVal w) • (wlsGram Z w)⁻¹ := by
    by_cases hGZ : IsUnit (wlsGram Z w).det
    · exact Matrix.inv_eq_right_inv (by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ (mul_ne_zero hcard hwbar),
          one_smul, Matrix.mul_nonsing_inv _ hGZ])
    · have hnot : ¬ IsUnit (((Fintype.card ι : ℝ) * meanVal w)⁻¹ • wlsGram Z w).det := by
        rw [Matrix.det_smul]; exact fun hu ↦ hGZ (IsUnit.mul_iff.mp hu).2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.nonsing_inv_apply_not_isUnit _ hGZ,
        smul_zero]
  rw [htr1, hSumZ, hInvSum, Matrix.trace_smul, smul_eq_mul]; ring

/-- **Standard normal Wishart Gram law** (Appendix A.5, `\label{pf: dfR_wls_normal_approx}`):
if $z_1, \dots, z_\nu \in \mathbb{R}^p$ ($\nu \ge p$) are i.i.d. $\mathcal{N}(0, I_p)$, then
$\sum_{r=1}^\nu z_r z_r^{\mathsf{T}}$ has law `nonsingularWishartMeasure ν 1`. -/
theorem hasLaw_whitened_wishartGram {p ν : ℕ} (hp : p ≤ ν)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Z : Fin ν → Ω → EuclideanSpace ℝ (Fin p)}
    (hZ : ∀ r, HasLaw (Z r) (multivariateGaussian 0 1) P) (hindep : iIndepFun Z P) :
    HasLaw (fun ω ↦ TauCeti.Probability.wishartGram fun r ↦ Z r ω)
      (TauCeti.Probability.nonsingularWishartMeasure (ν : ℝ) (1 : Matrix (Fin p) (Fin p) ℝ)) P :=
  TauCeti.Probability.hasLaw_wishartGram_gaussian_nonsingularWishartMeasure Matrix.PosDef.one hp hZ
    hindep

/-- **Exact inverse-Wishart trace expectation** (Mardia et al. 1979, Appendix A.5,
`\label{pf: dfR_wls_normal_approx}`, line 911): for $\nu > p + 1$,
$\mathbb{E}[\mathrm{tr}(V^{-1})] = p / (\nu - p - 1)$ under `inverseWishartMeasure ν 1`. -/
theorem integral_trace_inverseWishartMeasure_one (p : ℕ) {ν : ℝ} (hν : (p : ℝ) + 1 < ν) :
    ∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ), (B : Matrix (Fin p) (Fin p) ℝ).trace
      ∂TauCeti.Probability.inverseWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      (p : ℝ) / (ν - (p : ℝ) - 1) := by
  let trCLM : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ) →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      ((Matrix.traceLinearMap (Fin p) ℝ ℝ).comp (Submodule.subtype _))
  change ∫ B, trCLM B ∂TauCeti.Probability.inverseWishartMeasure ν 1 = (p : ℝ) / (ν - (p : ℝ) - 1)
  rw [trCLM.integral_comp_comm
    (TauCeti.Probability.integrable_id_inverseWishartMeasure Matrix.PosDef.one hν),
    TauCeti.Probability.integral_id_inverseWishartMeasure Matrix.PosDef.one hν, map_smul,
    smul_eq_mul, show trCLM ⟨1, Matrix.isHermitian_iff_isSelfAdjoint.1 Matrix.isHermitian_one⟩ =
      (p : ℝ) by change (1 : Matrix (Fin p) (Fin p) ℝ).trace = (p : ℝ); simp, inv_mul_eq_div]

/-- **Algebraic assembly of `dfRNormalApprox`** (Appendix A.5, lines 911–914). -/
theorem dfRNormalApprox_eq_half_harmonicMean_mul {ι : Type*} [Fintype ι] (p : ℕ) (τ : ι → ℝ)
    (hν : (p : ℝ) + 1 < (effectiveSampleSizeNat τ : ℝ)) :
    (harmonicMean τ / 2) * ((p : ℝ) + (effectiveSampleSizeNat τ : ℝ) *
      (∫ B : selfAdjoint.submodule ℝ (Matrix (Fin p) (Fin p) ℝ),
          (B : Matrix (Fin p) (Fin p) ℝ).trace
        ∂TauCeti.Probability.inverseWishartMeasure (effectiveSampleSizeNat τ : ℝ)
          (1 : Matrix (Fin p) (Fin p) ℝ))) = dfRNormalApprox p τ := by
  rw [integral_trace_inverseWishartMeasure_one p hν, dfRNormalApprox_def]; ring

end AppendixA5

end Papers.arxiv_2204_07021
