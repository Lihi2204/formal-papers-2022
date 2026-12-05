module

public import PaperLib.Probability.Concentration.MatrixBernstein.RectangularExt
public import Papers.arxiv_2211_12685.SGDConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jirong Yi, Qiaosheng Zhang, Zhen Chen, Qiao
   Liu, Wei Shao, Yusen He, Yaohua Wang, "Mutual Information Learned Regressor: an
   Information-theoretic Viewpoint of Training Regression Systems", arXiv:2211.12685 (v1),
   https://arxiv.org/abs/2211.12685. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Concentration Inequalities for Empirical Score and MILR Gradients

Formalization of Section 4.2 of Yi et al. (`arXiv:2211.12685v1`) under standard Lean axioms:
Tropp's rectangular Matrix Bernstein inequality (`\label{Lem:MtrxBersteinConcIneq}`), centered
log-probability score concentration (`\label{Lem:Conineq_Log-Prob-Grad}`) with exact paper
constants via `m × 1` column-matrix Loewner variance bounds, and joint block-gradient
concentration for the mutual-information regression loss (`\label{Thm:GradConcentrationIneq}`).

## Main declarations

- `matrixBernstein_rectangular_tail`, `matrixBernstein_rectangular_expectation`: 1:1 recalls of
  rectangular Matrix Bernstein bounds (`\label{Lem:MtrxBersteinConcIneq}`).
- `colMat`, `l2_opNorm_colMat`, `logProbGradSampleDev`, `norm_score_le`, `norm_expected_score_le`,
  `integral_logProbGradSampleDev_eq_zero`, `iIndepFun_logProbGradSampleDev`,
  `norm_logProbGradSampleDev_le`: column-matrix isometry and centered score deviation API.
- `logProbGrad_expectation_bound`, `logProbGrad_concentration`: expectation and high-probability
  concentration bounds for empirical score gradients (`\label{Lem:Conineq_Log-Prob-Grad}`).
- `milLossGrad_concentration`, `milBatchGrad_concentration`: joint block-gradient concentration on
  `WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))` with exact sample thresholds
  `N₁, N₂` (`\label{Thm:GradConcentrationIneq}`), wired directly to `milBatchGrad` and
  `milDistributionalGrad` on i.i.d. `(X_i, Y_i)` samples.
- `not_logProbGrad_concentration_of_lipschitz_in_U`, `witness_logProbGrad_concentration`,
  `witness_milLossGrad_concentration`: counterexample to the literal Lipschitz-in-`U` hypothesis
  (see `Papers/arxiv_2211_12685/README.md` `## Formalization Notes`) and witnesses.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2211_12685

/-! ### 1. Rectangular Matrix Bernstein Recalls (`\label{Lem:MtrxBersteinConcIneq}`) -/

section MatrixBernsteinRecall

/-- **Rectangular Matrix Bernstein tail inequality (`\label{Lem:MtrxBersteinConcIneq}`)**:
1:1 recall of `Matrix.matrix_bernstein_rectangular_norm`. -/
theorem matrixBernstein_rectangular_tail {m n ι Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [Nonempty (m ⊕ n)] [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ι → Ω → Matrix m n ℝ} (hZ_ind : iIndepFun Z P)
    (hZ_meas : ∀ i, AEMeasurable (Z i) P) {s : Finset ι} {L : ℝ} (hL : 0 ≤ L)
    (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0) (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Z i ω‖ ≤ L)
    {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂P ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂P ≤ V₂) {t : ℝ} (ht : 0 ≤ t) :
    P.real {ω | t ≤ ‖∑ i ∈ s, Z i ω‖} ≤
      (Fintype.card m + Fintype.card n : ℝ) *
        Real.exp (-(t ^ 2 / 2) / (max ‖V₁‖ ‖V₂‖ + L * t / 3)) :=
  Matrix.matrix_bernstein_rectangular_norm hZ_ind hZ_meas hL hZ_mean hZ_bdd hV₁_le hV₂_le ht

/-- **Rectangular Matrix Bernstein expectation inequality (`\label{Lem:MtrxBersteinConcIneq}`)**:
1:1 recall of `Matrix.integral_l2_opNorm_sum_rectangular_le`. -/
theorem matrixBernstein_rectangular_expectation {m n ι Ω : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ι → Ω → Matrix m n ℝ} (hZ_ind : iIndepFun Z P) (hZ_meas : ∀ i, AEMeasurable (Z i) P)
    {s : Finset ι} {L : ℝ} (hL : 0 ≤ L) (hZ_mean : ∀ i ∈ s, ∫ ω, Z i ω ∂P = 0)
    (hZ_bdd : ∀ i ∈ s, ∀ᵐ ω ∂P, ‖Z i ω‖ ≤ L) {V₁ : Matrix m m ℝ} {V₂ : Matrix n n ℝ}
    (hV₁_le : ∑ i ∈ s, ∫ ω, Z i ω * (Z i ω)ᵀ ∂P ≤ V₁)
    (hV₂_le : ∑ i ∈ s, ∫ ω, (Z i ω)ᵀ * Z i ω ∂P ≤ V₂) :
    ∫ ω, ‖∑ i ∈ s, Z i ω‖ ∂P ≤
      Real.sqrt (2 * max ‖V₁‖ ‖V₂‖ * Real.log (Fintype.card m + Fintype.card n)) +
        (1 / 3 : ℝ) * L * Real.log (Fintype.card m + Fintype.card n) :=
  Matrix.integral_l2_opNorm_sum_rectangular_le hZ_ind hZ_meas hL hZ_mean hZ_bdd hV₁_le hV₂_le

end MatrixBernsteinRecall

/-! ### 2. Column-Matrix Embedding and Centered Score Deviations -/

section ScoreDeviations

/-- Column-matrix embedding of `v : EuclideanSpace ℝ (Fin m)` into `Matrix (Fin m) (Fin 1) ℝ`. -/
def colMat {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin 1) ℝ :=
  Matrix.replicateCol (Fin 1) v.ofLp

/-- Defining equation for `colMat`. -/
theorem colMat_def {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    colMat v = Matrix.replicateCol (Fin 1) v.ofLp := by
  unfold colMat; rfl

/-- The Euclidean operator norm of the `m × 1` column matrix `colMat v` equals `‖v‖`. -/
theorem l2_opNorm_colMat {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) : ‖colMat v‖ = ‖v‖ := by
  have hact (x : EuclideanSpace ℝ (Fin 1)) : (colMat v).toEuclideanLin x = x.ofLp 0 • v := by
    ext j; simp [colMat_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hnorm1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun x ↦ ?_
    change ‖(colMat v).toEuclideanLin x‖ ≤ ‖v‖ * ‖x‖
    rw [hact x, norm_smul, Real.norm_eq_abs, hnorm1 x, mul_comm]
  · let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
    have he₀ : ‖e₀‖ = 1 := by rw [hnorm1]; simp [e₀]
    have hv := (colMat v).l2_opNorm_mulVec e₀
    have hmul : (EuclideanSpace.equiv (Fin m) ℝ).symm ((colMat v) *ᵥ e₀) = v := by
      simpa [e₀] using hact e₀
    rwa [hmul, he₀, mul_one] at hv

private def colMatCLM (m : ℕ) : EuclideanSpace ℝ (Fin m) →L[ℝ] Matrix (Fin m) (Fin 1) ℝ :=
  LinearMap.mkContinuous
    { toFun := colMat
      map_add' := fun u v ↦ by ext i j; simp [colMat_def]
      map_smul' := fun c v ↦ by ext i j; simp [colMat_def] }
    1 (fun v ↦ by rw [one_mul]; exact (l2_opNorm_colMat v).le)

/-- Centered sample score deviation `N⁻¹ • (μ_grad - (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ)`
from `\label{Lem:Conineq_Log-Prob-Grad}`. -/
def logProbGradSampleDev {d m N : ℕ} {Ω : Type*}
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (ω : Ω) : EuclideanSpace ℝ (Fin m) :=
  (N : ℝ)⁻¹ • (μ_grad - (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ)

/-- Defining equation for `logProbGradSampleDev`. -/
theorem logProbGradSampleDev_def {d m N : ℕ} {Ω : Type*}
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (i : Fin N) (ω : Ω) :
    logProbGradSampleDev qU gradQ θ μ_grad U i ω =
      (N : ℝ)⁻¹ • (μ_grad - (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) := by
  unfold logProbGradSampleDev; rfl

/-- Pointwise bound `‖q_U(u; θ)⁻¹ • ∇_θ q_U(u; θ)‖ ≤ Lt / qt0`. -/
theorem norm_score_le {d m : ℕ}
    {qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ}
    {gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin m)} {Lt qt0 : ℝ} (hqt0 : 0 < qt0)
    (hq_lb : ∀ u, qt0 ≤ qU u θ) (hgrad_ub : ∀ u, ‖gradQ u θ‖ ≤ Lt)
    (u : EuclideanSpace ℝ (Fin d)) : ‖(qU u θ)⁻¹ • gradQ u θ‖ ≤ Lt / qt0 := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_lt_of_le hqt0 (hq_lb u))),
    div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ hqt0 (hq_lb u)) (hgrad_ub u) (norm_nonneg _) (inv_nonneg.mpr hqt0.le)

/-- Expected score bound `‖𝔼[q_U(U₀; θ)⁻¹ • ∇_θ q_U(U₀; θ)]‖ ≤ Lt / qt0`. -/
theorem norm_expected_score_le {d m : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ}
    {gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin m)} {Lt qt0 : ℝ} (hqt0 : 0 < qt0)
    (hq_lb : ∀ u, qt0 ≤ qU u θ) (hgrad_ub : ∀ u, ‖gradQ u θ‖ ≤ Lt)
    (U₀ : Ω → EuclideanSpace ℝ (Fin d))
    (hmeas : AEStronglyMeasurable (fun ω ↦ (qU (U₀ ω) θ)⁻¹ • gradQ (U₀ ω) θ) P) :
    ‖∫ ω, (qU (U₀ ω) θ)⁻¹ • gradQ (U₀ ω) θ ∂P‖ ≤ Lt / qt0 := by
  have hint_norm : Integrable (fun ω ↦ ‖(qU (U₀ ω) θ)⁻¹ • gradQ (U₀ ω) θ‖) P :=
    Integrable.of_bound hmeas.norm (Lt / qt0) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]; exact norm_score_le hqt0 hq_lb hgrad_ub (U₀ ω))
  calc ‖∫ ω, (qU (U₀ ω) θ)⁻¹ • gradQ (U₀ ω) θ ∂P‖
      ≤ ∫ ω, ‖(qU (U₀ ω) θ)⁻¹ • gradQ (U₀ ω) θ‖ ∂P := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ _ω : Ω, Lt / qt0 ∂P := MeasureTheory.integral_mono hint_norm (integrable_const _)
          fun ω ↦ norm_score_le hqt0 hq_lb hgrad_ub (U₀ ω)
    _ = Lt / qt0 := by rw [MeasureTheory.integral_const, probReal_univ, one_smul]

/-- Centered sample score deviations have zero Bochner expectation. -/
theorem integral_logProbGradSampleDev_eq_zero {d m N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    (hint : Integrable (fun ω ↦ (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) P)
    (hmean : ∫ ω, (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ ∂P = μ_grad) :
    ∫ ω, logProbGradSampleDev qU gradQ θ μ_grad U i ω ∂P = 0 := by
  simp_rw [logProbGradSampleDev_def]
  rw [MeasureTheory.integral_smul, MeasureTheory.integral_sub (integrable_const μ_grad) hint,
    MeasureTheory.integral_const, probReal_univ, one_smul, hmean, sub_self, smul_zero]

/-- Independence of `U` transfers to independence of `logProbGradSampleDev`. -/
theorem iIndepFun_logProbGradSampleDev {d m N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    (hU_ind : iIndepFun U P) (hscore_meas : Measurable (fun u ↦ (qU u θ)⁻¹ • gradQ u θ)) :
    iIndepFun (logProbGradSampleDev qU gradQ θ μ_grad U) P :=
  hU_ind.comp (fun _ u ↦ (N : ℝ)⁻¹ • (μ_grad - (qU u θ)⁻¹ • gradQ u θ))
    (fun _ ↦ (measurable_const.sub hscore_meas).const_smul (N : ℝ)⁻¹)

/-- Uniform pointwise norm bound `‖S̃_i(ω)‖ ≤ 2 Lt / (N qt0)`. -/
theorem norm_logProbGradSampleDev_le {d m N : ℕ} {Ω : Type*}
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {Lt qt0 : ℝ} (hqt0 : 0 < qt0) (hq_lb : ∀ u, qt0 ≤ qU u θ)
    (hgrad_ub : ∀ u, ‖gradQ u θ‖ ≤ Lt) (hμ_ub : ‖μ_grad‖ ≤ Lt / qt0) (i : Fin N) (ω : Ω) :
    ‖logProbGradSampleDev qU gradQ θ μ_grad U i ω‖ ≤ 2 * Lt / ((N : ℝ) * qt0) := by
  rw [logProbGradSampleDev_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hsub : ‖μ_grad - (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ‖ ≤ 2 * Lt / qt0 :=
    (norm_sub_le _ _).trans ((add_le_add hμ_ub
      (norm_score_le hqt0 hq_lb hgrad_ub (U i ω))).trans_eq (by ring))
  calc (N : ℝ)⁻¹ * ‖μ_grad - (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ‖
      ≤ (N : ℝ)⁻¹ * (2 * Lt / qt0) := mul_le_mul_of_nonneg_left hsub (by positivity)
    _ = 2 * Lt / ((N : ℝ) * qt0) := by rw [inv_mul_eq_div, div_div, mul_comm qt0 (N : ℝ)]

private def quadFormCLM {k : Type*} [Fintype k] (v : k → ℝ) : Matrix k k ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ star v ⬝ᵥ A *ᵥ v
      map_add' := fun A B ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c A ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }

private lemma colMat_outer_variance_le {m N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N) {X : Ω → EuclideanSpace ℝ (Fin m)}
    {μ_grad : EuclideanSpace ℝ (Fin m)} {M : ℝ} (hXm : AEMeasurable X P)
    (hXb : ∀ ω, ‖X ω‖ ≤ M) (hXmean : ∫ ω, X ω ∂P = μ_grad) :
    let Z : Ω → Matrix (Fin m) (Fin 1) ℝ := fun ω ↦ colMat ((N : ℝ)⁻¹ • (μ_grad - X ω))
    (∫ ω, Z ω * (Z ω)ᵀ ∂P ≤ (M ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
    (∫ ω, (Z ω)ᵀ * Z ω ∂P ≤ (M ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  intro Z
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hXint : Integrable X P :=
    Integrable.of_bound hXm.aestronglyMeasurable M (Filter.Eventually.of_forall hXb)
  have hμ_le : ‖μ_grad‖ ≤ M := by
    rw [← hXmean]
    exact (MeasureTheory.norm_integral_le_integral_norm _).trans
      ((MeasureTheory.integral_mono hXint.norm (integrable_const M) hXb).trans_eq
        (by rw [MeasureTheory.integral_const, probReal_univ, one_smul]))
  let S : Ω → EuclideanSpace ℝ (Fin m) := fun ω ↦ (N : ℝ)⁻¹ • (μ_grad - X ω)
  have hZm : AEMeasurable Z P :=
    (colMatCLM m).continuous.measurable.comp_aemeasurable
      ((aemeasurable_const.sub hXm).const_smul (N : ℝ)⁻¹)
  have hZb (ω : Ω) : ‖Z ω‖ ≤ 2 * M / (N : ℝ) := by
    rw [show Z ω = colMat (S ω) from rfl, l2_opNorm_colMat, norm_smul,
      Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    have hsub : ‖μ_grad - X ω‖ ≤ 2 * M :=
      (norm_sub_le _ _).trans (by linarith [hμ_le, hXb ω])
    exact div_le_div_of_nonneg_right hsub hN_pos.le
  have hZ1_cont : Continuous (fun A : Matrix (Fin m) (Fin 1) ℝ ↦ A * Aᵀ) := by fun_prop
  have hZ2_cont : Continuous (fun A : Matrix (Fin m) (Fin 1) ℝ ↦ Aᵀ * A) := by fun_prop
  have hZ1_int : Integrable (fun ω ↦ Z ω * (Z ω)ᵀ) P :=
    Integrable.of_bound (hZ1_cont.measurable.comp_aemeasurable hZm).aestronglyMeasurable
      ((2 * M / (N : ℝ)) ^ 2) (Filter.Eventually.of_forall fun ω ↦
        ((Matrix.l2_opNorm_mul (Z ω) (Z ω)ᵀ).trans_eq (by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
            sq])).trans (pow_le_pow_left₀ (norm_nonneg _) (hZb ω) 2))
  have hZ2_int : Integrable (fun ω ↦ (Z ω)ᵀ * Z ω) P :=
    Integrable.of_bound (hZ2_cont.measurable.comp_aemeasurable hZm).aestronglyMeasurable
      ((2 * M / (N : ℝ)) ^ 2) (Filter.Eventually.of_forall fun ω ↦
        ((Matrix.l2_opNorm_mul (Z ω)ᵀ (Z ω)).trans_eq (by
          rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose,
            sq])).trans (pow_le_pow_left₀ (norm_nonneg _) (hZb ω) 2))
  constructor
  · rw [Matrix.le_iff]
    let trCLM : Matrix (Fin m) (Fin m) ℝ →L[ℝ] Matrix (Fin m) (Fin m) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := Matrix.transpose, map_add' := Matrix.transpose_add
          map_smul' := Matrix.transpose_smul }
    have hH1 : ((M ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        ∫ ω, Z ω * (Z ω)ᵀ ∂P).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      refine (Matrix.isSymm_one.smul _).sub ?_
      change trCLM (∫ ω, Z ω * (Z ω)ᵀ ∂P) = ∫ ω, Z ω * (Z ω)ᵀ ∂P
      rw [← trCLM.integral_comp_comm hZ1_int]
      congr 1; ext ω i j; simp [trCLM, Matrix.mul_apply, mul_comm]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH1 fun v ↦ ?_
    let vE : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 v
    have hquad_sub : star v ⬝ᵥ (((M ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix (Fin m) (Fin m) ℝ) -
        ∫ ω, Z ω * (Z ω)ᵀ ∂P) *ᵥ v) =
        M ^ 2 / (N : ℝ) ^ 2 * ‖vE‖ ^ 2 -
          (N : ℝ)⁻¹ ^ 2 * ∫ ω, (⟪vE, μ_grad⟫ - ⟪vE, X ω⟫) ^ 2 ∂P := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, ← MeasureTheory.integral_const_mul]
      have hv_norm : star v ⬝ᵥ v = ‖vE‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, vE, sq]
      have hq_int : star v ⬝ᵥ (∫ ω, Z ω * (Z ω)ᵀ ∂P) *ᵥ v =
          ∫ ω, (N : ℝ)⁻¹ ^ 2 * (⟪vE, μ_grad⟫ - ⟪vE, X ω⟫) ^ 2 ∂P := by
        change quadFormCLM v (∫ ω, Z ω * (Z ω)ᵀ ∂P) = _
        rw [← (quadFormCLM v).integral_comp_comm hZ1_int]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hdot : star v ⬝ᵥ (Z ω * (Z ω)ᵀ) *ᵥ v = (∑ j : Fin m, v j * (S ω).ofLp j) ^ 2 := by
          simp only [Z, colMat_def, dotProduct, star_trivial, Matrix.mulVec, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.replicateCol_apply, Fin.sum_univ_one, Finset.mul_sum,
            Finset.sum_mul, sq]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hinner : ∑ j : Fin m, v j * (S ω).ofLp j = (N : ℝ)⁻¹ * (⟪vE, μ_grad⟫ - ⟪vE, X ω⟫) := by
          have : ∑ j : Fin m, v j * (S ω).ofLp j = ⟪vE, S ω⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [vE, mul_comm]
          rw [this, show S ω = (N : ℝ)⁻¹ • (μ_grad - X ω) from rfl, inner_smul_right,
            inner_sub_right]
        change star v ⬝ᵥ (Z ω * (Z ω)ᵀ) *ᵥ v = _
        rw [hdot, hinner, mul_pow]
      rw [hv_norm, hq_int]
    rw [hquad_sub]
    let Y : Ω → ℝ := fun ω ↦ ⟪vE, X ω⟫
    have hYint : Integrable Y P := (innerSL ℝ vE).integrable_comp hXint
    have hYmean : ∫ ω, Y ω ∂P = ⟪vE, μ_grad⟫ := by
      simpa [Y, innerSL_apply_apply, hXmean] using (innerSL ℝ vE).integral_comp_comm hXint
    have hYb (ω : Ω) : Y ω ^ 2 ≤ ‖vE‖ ^ 2 * M ^ 2 := by
      have h1 : |Y ω| ≤ ‖vE‖ * M :=
        (abs_real_inner_le_norm vE (X ω)).trans (mul_le_mul_of_nonneg_left (hXb ω) (norm_nonneg _))
      nlinarith [sq_abs (Y ω), abs_nonneg (Y ω)]
    have hY2int : Integrable (fun ω ↦ Y ω ^ 2) P :=
      Integrable.of_bound (hYint.aemeasurable.pow_const 2).aestronglyMeasurable (‖vE‖ ^ 2 * M ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hYb ω)
    have hvar_eq : ∫ ω, (⟪vE, μ_grad⟫ - Y ω) ^ 2 ∂P = ∫ ω, Y ω ^ 2 ∂P - ⟪vE, μ_grad⟫ ^ 2 := by
      have hsub : Integrable (fun ω ↦ Y ω ^ 2 - 2 * ⟪vE, μ_grad⟫ * Y ω) P :=
        hY2int.sub (hYint.const_mul (2 * ⟪vE, μ_grad⟫))
      rw [show (fun ω ↦ (⟪vE, μ_grad⟫ - Y ω) ^ 2) =
          fun ω ↦ (Y ω ^ 2 - 2 * ⟪vE, μ_grad⟫ * Y ω) + ⟪vE, μ_grad⟫ ^ 2 by ext ω; ring,
        MeasureTheory.integral_add hsub (integrable_const _),
        MeasureTheory.integral_sub hY2int (hYint.const_mul _),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul,
        hYmean]; ring
    have hvar_le : ∫ ω, (⟪vE, μ_grad⟫ - Y ω) ^ 2 ∂P ≤ ‖vE‖ ^ 2 * M ^ 2 := by
      have hY2_le : ∫ ω, Y ω ^ 2 ∂P ≤ ‖vE‖ ^ 2 * M ^ 2 :=
        (MeasureTheory.integral_mono hY2int (integrable_const _) hYb).trans_eq
          (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
      linarith [hvar_eq, sq_nonneg ⟪vE, μ_grad⟫]
    have hscale := mul_le_mul_of_nonneg_left hvar_le (sq_nonneg (N : ℝ)⁻¹)
    have hident : (N : ℝ)⁻¹ ^ 2 * (‖vE‖ ^ 2 * M ^ 2) = M ^ 2 / (N : ℝ) ^ 2 * ‖vE‖ ^ 2 := by
      rw [inv_pow, div_eq_inv_mul]; ring
    linarith
  · rw [Matrix.le_iff]
    have hH2 : ((M ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        ∫ ω, (Z ω)ᵀ * Z ω ∂P).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]; ext i j; fin_cases i; fin_cases j; rfl
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH2 fun w ↦ ?_
    have hquad2 : star w ⬝ᵥ (((M ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        ∫ ω, (Z ω)ᵀ * Z ω ∂P) *ᵥ w) =
        w 0 ^ 2 * (M ^ 2 / (N : ℝ) ^ 2 - (N : ℝ)⁻¹ ^ 2 * ∫ ω, ‖X ω - μ_grad‖ ^ 2 ∂P) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul]
      have hq2_int : star w ⬝ᵥ (∫ ω, (Z ω)ᵀ * Z ω ∂P) *ᵥ w =
          w 0 ^ 2 * ((N : ℝ)⁻¹ ^ 2 * ∫ ω, ‖X ω - μ_grad‖ ^ 2 ∂P) := by
        change quadFormCLM w (∫ ω, (Z ω)ᵀ * Z ω ∂P) = _
        rw [← (quadFormCLM w).integral_comp_comm hZ2_int, ← MeasureTheory.integral_const_mul,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
        have hdot2 : star w ⬝ᵥ ((Z ω)ᵀ * Z ω) *ᵥ w = w 0 ^ 2 * ‖S ω‖ ^ 2 := by
          simp only [Z, S, colMat_def, dotProduct, star_trivial, Matrix.mulVec, Matrix.mul_apply,
            Matrix.transpose_apply, Matrix.replicateCol_apply, Fin.sum_univ_one,
            EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
          ring
        have hSnorm : ‖S ω‖ ^ 2 = (N : ℝ)⁻¹ ^ 2 * ‖X ω - μ_grad‖ ^ 2 := by
          rw [show S ω = (N : ℝ)⁻¹ • (μ_grad - X ω) from rfl, norm_smul,
            Real.norm_of_nonneg (by positivity), mul_pow, norm_sub_rev]
        change star w ⬝ᵥ ((Z ω)ᵀ * Z ω) *ᵥ w = _
        rw [hdot2, hSnorm]
      rw [show star w ⬝ᵥ w = w 0 ^ 2 by simp [dotProduct, sq], hq2_int]; ring
    rw [hquad2]
    have hX2int : Integrable (fun ω ↦ ‖X ω‖ ^ 2) P :=
      Integrable.of_bound (hXm.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hXb ω) 2)
    have hinner_int : Integrable (fun ω ↦ ⟪μ_grad, X ω⟫) P :=
      (innerSL ℝ μ_grad).integrable_comp hXint
    have hinner_mean : ∫ ω, ⟪μ_grad, X ω⟫ ∂P = ‖μ_grad‖ ^ 2 := by
      simpa [innerSL_apply_apply, hXmean, real_inner_self_eq_norm_sq] using
        (innerSL ℝ μ_grad).integral_comp_comm hXint
    have hvar2_eq : ∫ ω, ‖X ω - μ_grad‖ ^ 2 ∂P = ∫ ω, ‖X ω‖ ^ 2 ∂P - ‖μ_grad‖ ^ 2 := by
      have hsub : Integrable (fun ω ↦ ‖X ω‖ ^ 2 - 2 * ⟪μ_grad, X ω⟫) P :=
        hX2int.sub (hinner_int.const_mul 2)
      rw [show (fun ω ↦ ‖X ω - μ_grad‖ ^ 2) = fun ω ↦ (‖X ω‖ ^ 2 - 2 * ⟪μ_grad, X ω⟫) + ‖μ_grad‖ ^ 2
          by ext ω; rw [norm_sub_sq_real, real_inner_comm],
        MeasureTheory.integral_add hsub (integrable_const _),
        MeasureTheory.integral_sub hX2int (hinner_int.const_mul 2),
        MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul,
        hinner_mean]; ring
    have hvar2_le : ∫ ω, ‖X ω - μ_grad‖ ^ 2 ∂P ≤ M ^ 2 := by
      have hX2_le : ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ M ^ 2 :=
        (MeasureTheory.integral_mono hX2int (integrable_const _) fun ω ↦
          pow_le_pow_left₀ (norm_nonneg _) (hXb ω) 2).trans_eq
          (by rw [MeasureTheory.integral_const, probReal_univ, one_smul])
      linarith [hvar2_eq, sq_nonneg ‖μ_grad‖]
    have h1 := mul_le_mul_of_nonneg_left hvar2_le (sq_nonneg (N : ℝ)⁻¹)
    have hident2 : (N : ℝ)⁻¹ ^ 2 * M ^ 2 = M ^ 2 / (N : ℝ) ^ 2 := by
      rw [inv_pow, div_eq_inv_mul, mul_comm]
    exact mul_nonneg (sq_nonneg (w 0)) (by linarith)

private lemma colMat_score_setup {d m N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N)
    {qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ}
    {gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {θ μ_grad : EuclideanSpace ℝ (Fin m)} {U : Fin N → Ω → EuclideanSpace ℝ (Fin d)}
    {Lt qt0 : ℝ} (hLt : 0 ≤ Lt) (hqt0 : 0 < qt0) (hq_lb : ∀ u, qt0 ≤ qU u θ)
    (hderiv : ∀ u, HasFDerivAt (fun θ' ↦ qU u θ') (innerSL ℝ (gradQ u θ)) θ)
    (hLip : ∀ u θ₁ θ₂, |qU u θ₁ - qU u θ₂| ≤ Lt * ‖θ₁ - θ₂‖)
    (hS_ind : iIndepFun (logProbGradSampleDev qU gradQ θ μ_grad U) P)
    (hX_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) P)
    (hX_mean : ∀ i : Fin N, ∫ ω, (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ ∂P = μ_grad) :
    let Z : Fin N → Ω → Matrix (Fin m) (Fin 1) ℝ :=
      fun i ω ↦ colMat (logProbGradSampleDev qU gradQ θ μ_grad U i ω)
    iIndepFun Z P ∧ (∀ i, AEMeasurable (Z i) P) ∧ (∀ i ∈ Finset.univ, ∫ ω, Z i ω ∂P = 0) ∧
    (∀ i ∈ Finset.univ, ∀ᵐ ω ∂P, ‖Z i ω‖ ≤ 2 * Lt / ((N : ℝ) * qt0)) ∧
    (∑ i : Fin N, ∫ ω, Z i ω * (Z i ω)ᵀ ∂P ≤
      ((Lt / qt0) ^ 2 / (N : ℝ)) • (1 : Matrix (Fin m) (Fin m) ℝ)) ∧
    (∑ i : Fin N, ∫ ω, (Z i ω)ᵀ * Z i ω ∂P ≤
      ((Lt / qt0) ^ 2 / (N : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
    (∀ ω, ‖∑ i : Fin N, Z i ω‖ = ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖) := by
  intro Z
  have hgrad_ub : ∀ u, ‖gradQ u θ‖ ≤ Lt := fun u ↦ norm_grad_le_of_lipschitz hLt (hderiv u) (hLip u)
  let i₀ : Fin N := ⟨0, hN⟩
  have hμ_ub : ‖μ_grad‖ ≤ Lt / qt0 := by
    rw [← hX_mean i₀]
    exact norm_expected_score_le hqt0 hq_lb hgrad_ub (U i₀) (hX_meas i₀).aestronglyMeasurable
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum_const {k : Type} [Fintype k] [DecidableEq k] :
      ∑ _i : Fin N, ((Lt / qt0) ^ 2 / (N : ℝ) ^ 2) • (1 : Matrix k k ℝ) =
        ((Lt / qt0) ^ 2 / (N : ℝ)) • (1 : Matrix k k ℝ) := by
    rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1; field_simp
  have hvar (i : Fin N) := colMat_outer_variance_le hN (hX_meas i)
    (fun ω ↦ norm_score_le hqt0 hq_lb hgrad_ub (U i ω)) (hX_mean i)
  refine ⟨hS_ind.comp (fun _ ↦ colMat) (fun _ ↦ (colMatCLM m).continuous.measurable),
    fun i ↦ (colMatCLM m).continuous.measurable.comp_aemeasurable
      ((aemeasurable_const.sub (hX_meas i)).const_smul (N : ℝ)⁻¹),
    fun i _ ↦ ?_,
    fun i _ ↦ Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Z, l2_opNorm_colMat] using
        norm_logProbGradSampleDev_le qU gradQ θ μ_grad U hqt0 hq_lb hgrad_ub hμ_ub i ω,
    by rw [← hsum_const (k := Fin m)]; exact Finset.sum_le_sum fun i _ ↦ (hvar i).1,
    by rw [← hsum_const (k := Fin 1)]; exact Finset.sum_le_sum fun i _ ↦ (hvar i).2,
    fun ω ↦ by
      rw [show ∑ i : Fin N, Z i ω =
          colMat (∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω) from
        (map_sum (colMatCLM m) (fun i ↦ logProbGradSampleDev qU gradQ θ μ_grad U i ω)
          Finset.univ).symm, l2_opNorm_colMat]⟩
  have hXint : Integrable (fun ω ↦ (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) P :=
    Integrable.of_bound (hX_meas i).aestronglyMeasurable (Lt / qt0)
      (Filter.Eventually.of_forall fun ω ↦ norm_score_le hqt0 hq_lb hgrad_ub (U i ω))
  have hSint : Integrable (logProbGradSampleDev qU gradQ θ μ_grad U i) P :=
    ((integrable_const μ_grad).sub hXint).smul (N : ℝ)⁻¹
  change ∫ ω, colMatCLM m (logProbGradSampleDev qU gradQ θ μ_grad U i ω) ∂P = 0
  rw [(colMatCLM m).integral_comp_comm hSint,
    integral_logProbGradSampleDev_eq_zero qU gradQ θ μ_grad U i hXint (hX_mean i), map_zero]

end ScoreDeviations

/-! ### 3. Score Gradient Expectation and Concentration (`\label{Lem:Conineq_Log-Prob-Grad}`) -/

section LogProbGradConcentration

/-- **Expectation bound for empirical score gradient deviation** (`00AISTAT_main.tex`,
lines 1106–1108): under Fréchet differentiability and global `Lt`-Lipschitzness in `θ`,
`𝔼[‖∑_i S̃_i‖] ≤ (2 Lt / qt0) * (√(2 / N * log (m + 1)) + log (m + 1) / (3 N))`. -/
theorem logProbGrad_expectation_bound {d m N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N)
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {Lt qt0 : ℝ} (hLt : 0 ≤ Lt) (hqt0 : 0 < qt0) (hq_lb : ∀ u, qt0 ≤ qU u θ)
    (hderiv : ∀ u, HasFDerivAt (fun θ' ↦ qU u θ') (innerSL ℝ (gradQ u θ)) θ)
    (hLip : ∀ u θ₁ θ₂, |qU u θ₁ - qU u θ₂| ≤ Lt * ‖θ₁ - θ₂‖)
    (hS_ind : iIndepFun (logProbGradSampleDev qU gradQ θ μ_grad U) P)
    (hX_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) P)
    (hX_mean : ∀ i : Fin N, ∫ ω, (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ ∂P = μ_grad) :
    ∫ ω, ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖ ∂P ≤
      (2 * Lt / qt0) *
        (Real.sqrt (2 / (N : ℝ) * Real.log (m + 1)) + Real.log (m + 1) / (3 * (N : ℝ))) := by
  obtain ⟨hZ_ind, hZ_meas, hZ_mean, hZ_bdd, hV₁, hV₂, hsum_norm⟩ :=
    colMat_score_setup hN hLt hqt0 hq_lb hderiv hLip hS_ind hX_meas hX_mean
  have hexp := matrixBernstein_rectangular_expectation hZ_ind hZ_meas (by positivity) hZ_mean
    hZ_bdd hV₁ hV₂
  simp_rw [hsum_norm, Fintype.card_fin, Nat.cast_one] at hexp
  set v : ℝ := (Lt / qt0) ^ 2 / (N : ℝ)
  have hV_norm : max ‖v • (1 : Matrix (Fin m) (Fin m) ℝ)‖
      ‖v • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ v := by
    refine max_le ?_ ?_ <;>
      · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) Matrix.l2_opNorm_one_le
  have hlog_nn : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsqrt_le : Real.sqrt (2 * max ‖v • (1 : Matrix (Fin m) (Fin m) ℝ)‖
      ‖v • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ * Real.log ((m : ℝ) + 1)) ≤
      (2 * Lt / qt0) * Real.sqrt (2 / (N : ℝ) * Real.log ((m : ℝ) + 1)) := by
    have h1 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hV_norm (by norm_num : (0 : ℝ) ≤ 2)) hlog_nn)
    have h2 : Real.sqrt (2 * v * Real.log ((m : ℝ) + 1)) =
        (Lt / qt0) * Real.sqrt (2 / (N : ℝ) * Real.log ((m : ℝ) + 1)) := by
      rw [show 2 * v * Real.log ((m : ℝ) + 1) =
          (Lt / qt0) ^ 2 * (2 / (N : ℝ) * Real.log ((m : ℝ) + 1)) by dsimp [v]; ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have h3 : (Lt / qt0) * Real.sqrt (2 / (N : ℝ) * Real.log ((m : ℝ) + 1)) ≤
        (2 * Lt / qt0) * Real.sqrt (2 / (N : ℝ) * Real.log ((m : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_right
        (by rw [mul_div_assoc]; linarith [div_nonneg hLt hqt0.le]) (Real.sqrt_nonneg _)
    exact h1.trans (h2.le.trans h3)
  have hlin_eq : (1 / 3 : ℝ) * (2 * Lt / ((N : ℝ) * qt0)) * Real.log ((m : ℝ) + 1) =
      (2 * Lt / qt0) * (Real.log ((m : ℝ) + 1) / (3 * (N : ℝ))) := by ring
  linarith [hexp, hsqrt_le, hlin_eq]

/-- **Concentration Inequality for Log-Probability Loss Gradient
(`\label{Lem:Conineq_Log-Prob-Grad}`)**: under Fréchet differentiability and global
`Lt`-Lipschitzness in `θ` with `qt0 ≤ qU u θ`, if
`N ≥ (2 Lt² / (qt0² t) + 4 Lt / (3 qt0 √t)) * log ((m + 1) / δ)`, then
`P.real {ω | ‖∑_i S̃_i(ω)‖² ≤ t} ≥ 1 - δ`. -/
theorem logProbGrad_concentration {d m N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hN : 0 < N)
    (qU : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θ μ_grad : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {Lt qt0 t δ : ℝ} (hLt : 0 < Lt) (hqt0 : 0 < qt0) (hq_lb : ∀ u, qt0 ≤ qU u θ)
    (hderiv : ∀ u, HasFDerivAt (fun θ' ↦ qU u θ') (innerSL ℝ (gradQ u θ)) θ)
    (hLip : ∀ u θ₁ θ₂, |qU u θ₁ - qU u θ₂| ≤ Lt * ‖θ₁ - θ₂‖)
    (hS_ind : iIndepFun (logProbGradSampleDev qU gradQ θ μ_grad U) P)
    (hX_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) P)
    (hX_mean : ∀ i : Fin N, ∫ ω, (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ ∂P = μ_grad)
    (ht : 0 < t) (hδ : 0 < δ)
    (hN_bound : (2 * Lt ^ 2 / (qt0 ^ 2 * t) + 4 * Lt / (3 * qt0 * Real.sqrt t)) *
      Real.log ((m + 1 : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ P.real {ω | ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖ ^ 2 ≤ t} := by
  by_cases hδ1 : δ ≤ 1
  · obtain ⟨hZ_ind, hZ_meas, hZ_mean, hZ_bdd, hV₁, hV₂, hsum_norm⟩ :=
      colMat_score_setup hN hLt.le hqt0 hq_lb hderiv hLip hS_ind hX_meas hX_mean
    have : Nonempty (Fin m ⊕ Fin 1) := ⟨Sum.inr 0⟩
    have htail := matrixBernstein_rectangular_tail hZ_ind hZ_meas (by positivity) hZ_mean hZ_bdd
      hV₁ hV₂ (Real.sqrt_nonneg t)
    simp_rw [hsum_norm, Fintype.card_fin, Nat.cast_one] at htail
    set b : ℝ := 2 * Lt / ((N : ℝ) * qt0)
    set v : ℝ := (Lt / qt0) ^ 2 / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
    have hv_pos : 0 < v := by positivity
    have hV_norm : max ‖v • (1 : Matrix (Fin m) (Fin m) ℝ)‖
        ‖v • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ≤ v := by
      refine max_le ?_ ?_ <;>
        · rw [norm_smul, Real.norm_of_nonneg hv_pos.le]
          exact mul_le_of_le_one_right hv_pos.le Matrix.l2_opNorm_one_le
    have hexp_mono : Real.exp (-(Real.sqrt t ^ 2 / 2) /
          (max ‖v • (1 : Matrix (Fin m) (Fin m) ℝ)‖
            ‖v • (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ + b * Real.sqrt t / 3)) ≤
        Real.exp (-(Real.sqrt t ^ 2 / 2) / (v + b * Real.sqrt t / 3)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (by positivity)
        (add_pos_of_nonneg_of_pos (le_max_of_le_left (norm_nonneg _)) (by positivity))
        (add_le_add hV_norm le_rfl)
    set C : ℝ := 2 * Lt ^ 2 / (qt0 ^ 2 * t) + 4 * Lt / (3 * qt0 * Real.sqrt t)
    have hident : ((Real.sqrt t) ^ 2 / 2) / (v + b * Real.sqrt t / 3) * C = (N : ℝ) := by
      set r : ℝ := Real.sqrt t
      have hr_ne : r ≠ 0 := hsqrt_pos.ne'
      have ht_eq : t = r ^ 2 := (Real.sq_sqrt ht.le).symm
      dsimp [v, b, C]; rw [show Real.sqrt t = r from rfl, ht_eq]; field_simp; ring
    have h_exp_le : Real.log ((m + 1 : ℝ) / δ) ≤
        ((Real.sqrt t) ^ 2 / 2) / (v + b * Real.sqrt t / 3) :=
      le_of_mul_le_mul_right (by rw [hident]; linarith) (by positivity : 0 < C)
    have h_tail_le : ((m : ℝ) + 1) * Real.exp (-(Real.sqrt t ^ 2 / 2) /
        (v + b * Real.sqrt t / 3)) ≤ δ := by
      have hexp := Real.exp_le_exp.mpr (neg_le_neg h_exp_le)
      rw [Real.exp_neg, Real.exp_neg, Real.exp_log (div_pos (by positivity) hδ), inv_div] at hexp
      have hexp' : Real.exp (-((Real.sqrt t) ^ 2 / 2 / (v + b * Real.sqrt t / 3))) ≤
          δ / ((m : ℝ) + 1) := by
        rwa [Real.exp_neg]
      have hmul := mul_le_mul_of_nonneg_left hexp' (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
      have hcancel : ((m : ℝ) + 1) * (δ / ((m : ℝ) + 1)) = δ := mul_div_cancel₀ δ (by positivity)
      rw [neg_div]; linarith
    have hP_ge : P.real {ω | Real.sqrt t ≤
        ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖} ≤ δ :=
      htail.trans ((mul_le_mul_of_nonneg_left hexp_mono (by positivity)).trans h_tail_le)
    have hZsum_meas : AEMeasurable
        (fun ω ↦ ∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω) P :=
      Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (aemeasurable_const.sub (hX_meas i)).const_smul (N : ℝ)⁻¹
    have h_ge_meas : NullMeasurableSet {ω | Real.sqrt t ≤
        ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖} P :=
      nullMeasurableSet_le aemeasurable_const hZsum_meas.norm
    have h_sub : {ω | Real.sqrt t ≤
          ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖}ᶜ ⊆
        {ω | ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖ ^ 2 ≤ t} := by
      intro ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hω ⊢
      exact (pow_le_pow_left₀ (norm_nonneg _) hω.le 2).trans_eq (Real.sq_sqrt ht.le)
    have h_compl : 1 - δ ≤ P.real ({ω | Real.sqrt t ≤
        ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖}ᶜ) := by
      rw [MeasureTheory.probReal_compl_eq_one_sub₀ h_ge_meas]; linarith
    exact h_compl.trans (MeasureTheory.measureReal_mono h_sub)
  · linarith [MeasureTheory.measureReal_nonneg (μ := P)
      (s := {ω | ‖∑ i : Fin N, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖ ^ 2 ≤ t})]

end LogProbGradConcentration

/-! ### 4. Joint MILR Loss Gradient Concentration (`\label{Thm:GradConcentrationIneq}`) -/

section MILRLossGradConcentration

/-- **Concentration Inequality for Mutual Information Learning Loss Function Gradient
(`\label{Thm:GradConcentrationIneq}`)**: on the block parameter space
`WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m'))`, once `N ≥ max N₁ N₂` with the
exact paper thresholds `N₁, N₂`, the squared block gradient deviation
`‖WithLp.toLp 2 (Zt, lam • Zb)‖²` is at most `ε` with probability at least `1 - δ`. -/
theorem milLossGrad_concentration {d d' m m' N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    (qYX : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (θYX μ_YX : EuclideanSpace ℝ (Fin m)) (U : Fin N → Ω → EuclideanSpace ℝ (Fin d))
    {Lt qt0 : ℝ} (hLt : 0 < Lt) (hqt0 : 0 < qt0) (hqYX_lb : ∀ u, qt0 ≤ qYX u θYX)
    (hderivYX : ∀ u, HasFDerivAt (fun θ' ↦ qYX u θ') (innerSL ℝ (gradQYX u θYX)) θYX)
    (hLipYX : ∀ u θ₁ θ₂, |qYX u θ₁ - qYX u θ₂| ≤ Lt * ‖θ₁ - θ₂‖)
    (hSt_ind : iIndepFun (logProbGradSampleDev qYX gradQYX θYX μ_YX U) P)
    (hX_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (qYX (U i ω) θYX)⁻¹ • gradQYX (U i ω) θYX) P)
    (hX_mean : ∀ i : Fin N, ∫ ω, (qYX (U i ω) θYX)⁻¹ • gradQYX (U i ω) θYX ∂P = μ_YX)
    (qY : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : EuclideanSpace ℝ (Fin d') → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m'))
    (θY μ_Y : EuclideanSpace ℝ (Fin m')) (V : Fin N → Ω → EuclideanSpace ℝ (Fin d'))
    {Lb qb0 lam ε δ : ℝ} (hLb : 0 < Lb) (hqb0 : 0 < qb0) (hqY_lb : ∀ v, qb0 ≤ qY v θY)
    (hderivY : ∀ v, HasFDerivAt (fun θ' ↦ qY v θ') (innerSL ℝ (gradQY v θY)) θY)
    (hLipY : ∀ v θ₁ θ₂, |qY v θ₁ - qY v θ₂| ≤ Lb * ‖θ₁ - θ₂‖)
    (hSb_ind : iIndepFun (logProbGradSampleDev qY gradQY θY μ_Y V) P)
    (hY_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (qY (V i ω) θY)⁻¹ • gradQY (V i ω) θY) P)
    (hY_mean : ∀ i : Fin N, ∫ ω, (qY (V i ω) θY)⁻¹ • gradQY (V i ω) θY ∂P = μ_Y)
    (hlam : 0 < lam) (hε : 0 < ε) (hδ : 0 < δ)
    (hN_bound : max
      ((4 * Lt ^ 2 / (qt0 ^ 2 * ε) + 4 * Real.sqrt 2 * Lt / (3 * qt0 * Real.sqrt ε)) *
        Real.log (2 * (m + 1 : ℝ) / δ))
      ((4 * Lb ^ 2 * lam ^ 2 / (qb0 ^ 2 * ε) +
        4 * Real.sqrt 2 * Lb * lam / (3 * qb0 * Real.sqrt ε)) *
        Real.log (2 * (m' + 1 : ℝ) / δ)) ≤ (N : ℝ)) :
    1 - δ ≤ P.real {ω | ‖WithLp.toLp 2
      (∑ i : Fin N, logProbGradSampleDev qYX gradQYX θYX μ_YX U i ω,
        lam • ∑ i : Fin N, logProbGradSampleDev qY gradQY θY μ_Y V i ω)‖ ^ 2 ≤ ε} := by
  let Zt : Ω → EuclideanSpace ℝ (Fin m) :=
    fun ω ↦ ∑ i : Fin N, logProbGradSampleDev qYX gradQYX θYX μ_YX U i ω
  let Zb : Ω → EuclideanSpace ℝ (Fin m') :=
    fun ω ↦ ∑ i : Fin N, logProbGradSampleDev qY gradQY θY μ_Y V i ω
  have hnorm_block (ω : Ω) : ‖WithLp.toLp 2 (Zt ω, lam • Zb ω)‖ ^ 2 =
      ‖Zt ω‖ ^ 2 + lam ^ 2 * ‖Zb ω‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖Zt ω‖ ^ 2 + ‖lam • Zb ω‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg hlam.le, mul_pow]
  change 1 - δ ≤ P.real {ω | ‖WithLp.toLp 2 (Zt ω, lam • Zb ω)‖ ^ 2 ≤ ε}
  simp_rw [hnorm_block]
  have hN1_eq : (2 * Lt ^ 2 / (qt0 ^ 2 * (ε / 2)) + 4 * Lt / (3 * qt0 * Real.sqrt (ε / 2))) *
      Real.log ((m + 1 : ℝ) / (δ / 2)) =
      (4 * Lt ^ 2 / (qt0 ^ 2 * ε) + 4 * Real.sqrt 2 * Lt / (3 * qt0 * Real.sqrt ε)) *
        Real.log (2 * (m + 1 : ℝ) / δ) := by
    rw [Real.sqrt_div hε.le 2, show ((m + 1 : ℝ) / (δ / 2)) = 2 * (m + 1 : ℝ) / δ by ring]
    have : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
    field_simp; ring
  have hN2_eq : (2 * Lb ^ 2 / (qb0 ^ 2 * (ε / (2 * lam ^ 2))) +
      4 * Lb / (3 * qb0 * Real.sqrt (ε / (2 * lam ^ 2)))) * Real.log ((m' + 1 : ℝ) / (δ / 2)) =
      (4 * Lb ^ 2 * lam ^ 2 / (qb0 ^ 2 * ε) +
        4 * Real.sqrt 2 * Lb * lam / (3 * qb0 * Real.sqrt ε)) *
        Real.log (2 * (m' + 1 : ℝ) / δ) := by
    rw [Real.sqrt_div hε.le (2 * lam ^ 2), Real.sqrt_mul (by norm_num) (lam ^ 2),
      Real.sqrt_sq hlam.le, show ((m' + 1 : ℝ) / (δ / 2)) = 2 * (m' + 1 : ℝ) / δ by ring]
    have : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have : Real.sqrt ε ≠ 0 := Real.sqrt_ne_zero'.mpr hε
    field_simp; ring
  have hconc1 : 1 - δ / 2 ≤ P.real {ω | ‖Zt ω‖ ^ 2 ≤ ε / 2} :=
    logProbGrad_concentration hN qYX gradQYX θYX μ_YX U hLt hqt0 hqYX_lb hderivYX hLipYX hSt_ind
      hX_meas hX_mean (half_pos hε) (half_pos hδ)
      (by rw [hN1_eq]; exact (le_max_left _ _).trans hN_bound)
  have hconc2 : 1 - δ / 2 ≤ P.real {ω | lam ^ 2 * ‖Zb ω‖ ^ 2 ≤ ε / 2} := by
    have h := logProbGrad_concentration hN qY gradQY θY μ_Y V hLb hqb0 hqY_lb hderivY hLipY hSb_ind
      hY_meas hY_mean (div_pos hε (by positivity : (0 : ℝ) < 2 * lam ^ 2)) (half_pos hδ)
      (by rw [hN2_eq]; exact (le_max_right _ _).trans hN_bound)
    rwa [show {ω | ‖Zb ω‖ ^ 2 ≤ ε / (2 * lam ^ 2)} = {ω | lam ^ 2 * ‖Zb ω‖ ^ 2 ≤ ε / 2} by
      ext ω; simp only [mem_ofPred_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * lam ^ 2)]
      constructor <;> intro h' <;> linarith] at h
  have hZt_meas : AEMeasurable Zt P := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (aemeasurable_const.sub (hX_meas i)).const_smul (N : ℝ)⁻¹
  have hZb_meas : AEMeasurable Zb P := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    (aemeasurable_const.sub (hY_meas i)).const_smul (N : ℝ)⁻¹
  let A : Set Ω := {ω | ‖Zt ω‖ ^ 2 ≤ ε / 2}
  let B : Set Ω := {ω | lam ^ 2 * ‖Zb ω‖ ^ 2 ≤ ε / 2}
  let C : Set Ω := {ω | ‖Zt ω‖ ^ 2 + lam ^ 2 * ‖Zb ω‖ ^ 2 ≤ ε}
  have hA_meas : NullMeasurableSet A P :=
    nullMeasurableSet_le (hZt_meas.norm.pow_const 2) aemeasurable_const
  have hB_meas : NullMeasurableSet B P :=
    nullMeasurableSet_le ((hZb_meas.norm.pow_const 2).const_mul (lam ^ 2)) aemeasurable_const
  have hC_meas : NullMeasurableSet C P :=
    nullMeasurableSet_le
      ((hZt_meas.norm.pow_const 2).add ((hZb_meas.norm.pow_const 2).const_mul (lam ^ 2)))
      aemeasurable_const
  have hC_sub : Cᶜ ⊆ Aᶜ ∪ Bᶜ := fun ω hω ↦ by
    simp only [C, A, B, mem_compl_iff, mem_union, mem_ofPred_eq, not_le] at hω ⊢
    by_contra h_neither; push Not at h_neither; linarith
  have hA_compl : P.real Aᶜ ≤ δ / 2 := by
    rw [MeasureTheory.probReal_compl_eq_one_sub₀ hA_meas]; linarith
  have hB_compl : P.real Bᶜ ≤ δ / 2 := by
    rw [MeasureTheory.probReal_compl_eq_one_sub₀ hB_meas]; linarith
  have hC_compl : P.real Cᶜ ≤ δ :=
    (MeasureTheory.measureReal_mono hC_sub).trans
      ((MeasureTheory.measureReal_union_le Aᶜ Bᶜ).trans (by linarith))
  rw [MeasureTheory.probReal_compl_eq_one_sub₀ hC_meas] at hC_compl
  linarith

private def packPair {dX dY : ℕ}
    (p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) :
    EuclideanSpace ℝ (Fin (dX + dY)) :=
  WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)

private def unpackPair {dX dY : ℕ} (u : EuclideanSpace ℝ (Fin (dX + dY))) :
    EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) :=
  (WithLp.toLp 2 (fun i : Fin dX ↦ u.ofLp (Fin.castAdd dY i)),
    WithLp.toLp 2 (fun j : Fin dY ↦ u.ofLp (Fin.natAdd dX j)))

private lemma unpackPair_packPair {dX dY : ℕ}
    (p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY)) :
    unpackPair (packPair p) = p := by
  refine Prod.ext ?_ ?_
  · ext i; simp [unpackPair, packPair]
  · ext j; simp [unpackPair, packPair]

private lemma measurable_packPair {dX dY : ℕ} :
    Measurable (packPair (dX := dX) (dY := dY)) := by
  have hcont : Continuous (packPair (dX := dX) (dY := dY)) := by
    change Continuous ((EuclideanSpace.equiv (Fin (dX + dY)) ℝ).symm ∘
      fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) ↦
        Fin.append p.1.ofLp p.2.ofLp)
    refine (EuclideanSpace.equiv (Fin (dX + dY)) ℝ).symm.continuous.comp (continuous_pi fun k ↦ ?_)
    refine k.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · have h1 : (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) ↦
          Fin.append p.1.ofLp p.2.ofLp (Fin.castAdd dY i)) =
          (fun x : EuclideanSpace ℝ (Fin dX) ↦ x.ofLp i) ∘ Prod.fst := by
        ext p; simp [Fin.append_left]
      rw [h1]
      exact (PiLp.continuous_apply 2 (fun _ : Fin dX ↦ ℝ) i).comp continuous_fst
    · have h2 : (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) ↦
          Fin.append p.1.ofLp p.2.ofLp (Fin.natAdd dX j)) =
          (fun y : EuclideanSpace ℝ (Fin dY) ↦ y.ofLp j) ∘ Prod.snd := by
        ext p; simp [Fin.append_right]
      rw [h2]
      exact (PiLp.continuous_apply 2 (fun _ : Fin dY ↦ ℝ) j).comp continuous_snd
  exact hcont.measurable

private lemma measurable_unpackPair {dX dY : ℕ} :
    Measurable (unpackPair (dX := dX) (dY := dY)) := by
  have hcont : Continuous (unpackPair (dX := dX) (dY := dY)) :=
    Continuous.prodMk
      ((EuclideanSpace.equiv (Fin dX) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ PiLp.continuous_apply 2 _ (Fin.castAdd dY i)))
      ((EuclideanSpace.equiv (Fin dY) ℝ).symm.continuous.comp
        (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Fin.natAdd dX j)))
  exact hcont.measurable

private lemma sum_centered_eq_sub_avg {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (hN : 0 < N) (μ : E) (f : Fin N → E) :
    (N : ℝ)⁻¹ • ∑ i : Fin N, -f i - -μ = ∑ i : Fin N, (N : ℝ)⁻¹ • (μ - f i) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hN_ne, one_smul,
    Finset.sum_neg_distrib, smul_neg, sub_neg_eq_add, neg_add_eq_sub]

/-- **Bridge Theorem for MILR Mini-Batch Gradient Concentration
(`\label{Thm:GradConcentrationIneq}`, `\label{Alg:SGD}`)**: on i.i.d. data samples
`{(X_i, Y_i)}_{i=1}^N` with common law `P_XY` and label marginal `P_XY.map Prod.snd`, derives
independence and score-expectation matching automatically and bounds the squared norm of
`milBatchGrad - milDistributionalGrad`. -/
theorem milBatchGrad_concentration {dX dY m m' N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hN : 0 < N)
    {P_XY : Measure (EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY))}
    (qYX : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dY) → EuclideanSpace ℝ (Fin m) → ℝ)
    (gradQYX : EuclideanSpace ℝ (Fin dX) → EuclideanSpace ℝ (Fin dY) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m))
    (qY : EuclideanSpace ℝ (Fin dY) → EuclideanSpace ℝ (Fin m') → ℝ)
    (gradQY : EuclideanSpace ℝ (Fin dY) → EuclideanSpace ℝ (Fin m') → EuclideanSpace ℝ (Fin m'))
    (θ : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m')))
    (X : Fin N → Ω → EuclideanSpace ℝ (Fin dX))
    (Y : Fin N → Ω → EuclideanSpace ℝ (Fin dY))
    {Lt qt0 Lb qb0 lam ε δ : ℝ} (hLt : 0 < Lt) (hqt0 : 0 < qt0)
    (hqYX_lb : ∀ x y, qt0 ≤ qYX x y (WithLp.ofLp θ).1)
    (hderivYX : ∀ x y, HasFDerivAt (qYX x y) (innerSL ℝ (gradQYX x y (WithLp.ofLp θ).1))
      (WithLp.ofLp θ).1)
    (hLipYX : ∀ x y θ₁ θ₂, |qYX x y θ₁ - qYX x y θ₂| ≤ Lt * ‖θ₁ - θ₂‖)
    (hLb : 0 < Lb) (hqb0 : 0 < qb0) (hqY_lb : ∀ y, qb0 ≤ qY y (WithLp.ofLp θ).2)
    (hderivY : ∀ y, HasFDerivAt (qY y) (innerSL ℝ (gradQY y (WithLp.ofLp θ).2)) (WithLp.ofLp θ).2)
    (hLipY : ∀ y θ₁ θ₂, |qY y θ₁ - qY y θ₂| ≤ Lb * ‖θ₁ - θ₂‖)
    (hXY_ind : iIndepFun (fun i ω ↦ (X i ω, Y i ω)) P)
    (hXY_meas : ∀ i : Fin N, AEMeasurable (fun ω ↦ (X i ω, Y i ω)) P)
    (hXY_law : ∀ i : Fin N, P.map (fun ω ↦ (X i ω, Y i ω)) = P_XY)
    (hscoreYX_meas : Measurable
      (fun p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY) ↦
        (qYX p.1 p.2 (WithLp.ofLp θ).1)⁻¹ • gradQYX p.1 p.2 (WithLp.ofLp θ).1))
    (hscoreY_meas : Measurable
      (fun y : EuclideanSpace ℝ (Fin dY) ↦
        (qY y (WithLp.ofLp θ).2)⁻¹ • gradQY y (WithLp.ofLp θ).2))
    (hlam : 0 < lam) (hε : 0 < ε) (hδ : 0 < δ)
    (hN_bound : max
      ((4 * Lt ^ 2 / (qt0 ^ 2 * ε) + 4 * Real.sqrt 2 * Lt / (3 * qt0 * Real.sqrt ε)) *
        Real.log (2 * (m + 1 : ℝ) / δ))
      ((4 * Lb ^ 2 * lam ^ 2 / (qb0 ^ 2 * ε) +
        4 * Real.sqrt 2 * Lb * lam / (3 * qb0 * Real.sqrt ε)) *
        Real.log (2 * (m' + 1 : ℝ) / δ)) ≤ (N : ℝ)) :
    1 - δ ≤ P.real {ω |
      ‖milBatchGrad qYX gradQYX qY gradQY lam θ (fun i ↦ (X i ω, Y i ω)) -
        milDistributionalGrad P_XY (P_XY.map Prod.snd) qYX gradQYX qY gradQY lam θ‖ ^ 2 ≤ ε} := by
  let θYX : EuclideanSpace ℝ (Fin m) := (WithLp.ofLp θ).1
  let θY : EuclideanSpace ℝ (Fin m') := (WithLp.ofLp θ).2
  let qYX' : EuclideanSpace ℝ (Fin (dX + dY)) → EuclideanSpace ℝ (Fin m) → ℝ :=
    fun u θ₁ ↦ qYX (unpackPair u).1 (unpackPair u).2 θ₁
  let gradQYX' : EuclideanSpace ℝ (Fin (dX + dY)) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin m) :=
    fun u θ₁ ↦ gradQYX (unpackPair u).1 (unpackPair u).2 θ₁
  let U : Fin N → Ω → EuclideanSpace ℝ (Fin (dX + dY)) := fun i ω ↦ packPair (X i ω, Y i ω)
  let μ_YX : EuclideanSpace ℝ (Fin m) :=
    ∫ p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY),
      (qYX p.1 p.2 θYX)⁻¹ • gradQYX p.1 p.2 θYX ∂P_XY
  let μ_Y : EuclideanSpace ℝ (Fin m') :=
    ∫ y : EuclideanSpace ℝ (Fin dY), (qY y θY)⁻¹ • gradQY y θY ∂(P_XY.map Prod.snd)
  have hU_ind : iIndepFun U P := hXY_ind.comp (fun _ ↦ packPair) (fun _ ↦ measurable_packPair)
  have hY_ind : iIndepFun Y P := hXY_ind.comp (fun _ ↦ Prod.snd) (fun _ ↦ measurable_snd)
  have hSt_ind : iIndepFun (logProbGradSampleDev qYX' gradQYX' θYX μ_YX U) P :=
    iIndepFun_logProbGradSampleDev qYX' gradQYX' θYX μ_YX U hU_ind
      (hscoreYX_meas.comp measurable_unpackPair)
  have hSb_ind : iIndepFun (logProbGradSampleDev qY gradQY θY μ_Y Y) P :=
    iIndepFun_logProbGradSampleDev qY gradQY θY μ_Y Y hY_ind hscoreY_meas
  have hX_eq (i : Fin N) : (fun ω ↦ (qYX' (U i ω) θYX)⁻¹ • gradQYX' (U i ω) θYX) =
      fun ω ↦ (qYX (X i ω) (Y i ω) θYX)⁻¹ • gradQYX (X i ω) (Y i ω) θYX := by
    ext ω; simp only [qYX', gradQYX', U, unpackPair_packPair]
  have hX_meas (i : Fin N)
    : AEMeasurable (fun ω ↦ (qYX' (U i ω) θYX)⁻¹ • gradQYX' (U i ω) θYX) P := by
    rw [hX_eq i]
    exact hscoreYX_meas.comp_aemeasurable (hXY_meas i)
  have hY_meas (i : Fin N) : AEMeasurable (fun ω ↦ (qY (Y i ω) θY)⁻¹ • gradQY (Y i ω) θY) P :=
    hscoreY_meas.comp_aemeasurable (measurable_snd.comp_aemeasurable (hXY_meas i))
  have hX_mean (i : Fin N) : ∫ ω, (qYX' (U i ω) θYX)⁻¹ • gradQYX' (U i ω) θYX ∂P = μ_YX := by
    dsimp only [μ_YX]
    rw [hX_eq i, ← hXY_law i]
    exact (integral_map (hXY_meas i) hscoreYX_meas.aestronglyMeasurable).symm
  have hY_law (i : Fin N) : P.map (Y i) = P_XY.map Prod.snd := by
    rw [← hXY_law i, measurable_snd.aemeasurable.map_map_of_aemeasurable (hXY_meas i)]
    rfl
  have hY_mean (i : Fin N) : ∫ ω, (qY (Y i ω) θY)⁻¹ • gradQY (Y i ω) θY ∂P = μ_Y := by
    dsimp only [μ_Y]
    rw [← hY_law i]
    exact (integral_map (measurable_snd.comp_aemeasurable (hXY_meas i))
      hscoreY_meas.aestronglyMeasurable).symm
  have hconc := milLossGrad_concentration hN qYX' gradQYX' θYX μ_YX U hLt hqt0
    (fun u ↦ hqYX_lb (unpackPair u).1 (unpackPair u).2)
    (fun u ↦ hderivYX (unpackPair u).1 (unpackPair u).2)
    (fun u θ₁ θ₂ ↦ hLipYX (unpackPair u).1 (unpackPair u).2 θ₁ θ₂)
    hSt_ind hX_meas hX_mean qY gradQY θY μ_Y Y hLb hqb0 hqY_lb hderivY hLipY
    hSb_ind hY_meas hY_mean hlam hε hδ hN_bound
  have hdiff_eq (ω : Ω) :
      milBatchGrad qYX gradQYX qY gradQY lam θ (fun i ↦ (X i ω, Y i ω)) -
        milDistributionalGrad P_XY (P_XY.map Prod.snd) qYX gradQYX qY gradQY lam θ =
      WithLp.toLp 2
        (∑ i : Fin N, logProbGradSampleDev qYX' gradQYX' θYX μ_YX U i ω,
          lam • ∑ i : Fin N, logProbGradSampleDev qY gradQY θY μ_Y Y i ω) := by
    have hμYX_neg : ∫ p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY),
        -(qYX p.1 p.2 θYX)⁻¹ • gradQYX p.1 p.2 θYX ∂P_XY = -μ_YX := by
      simp_rw [neg_smul]; exact MeasureTheory.integral_neg _
    have hμY_neg : ∫ y : EuclideanSpace ℝ (Fin dY),
        -(qY y θY)⁻¹ • gradQY y θY ∂(P_XY.map Prod.snd) = -μ_Y := by
      simp_rw [neg_smul]; exact MeasureTheory.integral_neg _
    have hbatch_ofLp : WithLp.ofLp (milBatchGrad qYX gradQYX qY gradQY lam θ
          (fun i ↦ (X i ω, Y i ω))) =
        ((N : ℝ)⁻¹ • ∑ i : Fin N, -((qYX (X i ω) (Y i ω) θYX)⁻¹ • gradQYX (X i ω) (Y i ω) θYX),
          lam • ((N : ℝ)⁻¹ • ∑ i : Fin N, -((qY (Y i ω) θY)⁻¹ • gradQY (Y i ω) θY))) := by
      rw [milBatchGrad_def, WithLp.ofLp_smul, WithLp.ofLp_sum]
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst, Prod.fst_sum, neg_smul, θYX]
      · simp only [Prod.smul_snd, Prod.snd_sum, neg_smul, θY]
        rw [smul_comm lam (N : ℝ)⁻¹]
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (smul_neg lam _).symm
    apply WithLp.ofLp_injective
    rw [WithLp.ofLp_sub, hbatch_ofLp, milDistributionalGrad_def, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp]
    refine Prod.ext ?_ ?_
    · change (N : ℝ)⁻¹ • ∑ i : Fin N, -((qYX (X i ω) (Y i ω) θYX)⁻¹ •
          gradQYX (X i ω) (Y i ω) θYX) -
        ∫ p : EuclideanSpace ℝ (Fin dX) × EuclideanSpace ℝ (Fin dY),
          -(qYX p.1 p.2 θYX)⁻¹ • gradQYX p.1 p.2 θYX ∂P_XY =
        ∑ i : Fin N, logProbGradSampleDev qYX' gradQYX' θYX μ_YX U i ω
      rw [hμYX_neg, sum_centered_eq_sub_avg hN]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [logProbGradSampleDev_def, qYX', gradQYX', U, unpackPair_packPair]
    · change lam • ((N : ℝ)⁻¹ • ∑ i : Fin N, -((qY (Y i ω) θY)⁻¹ • gradQY (Y i ω) θY)) -
        lam • ∫ y : EuclideanSpace ℝ (Fin dY), -(qY y θY)⁻¹ • gradQY y θY ∂(P_XY.map Prod.snd) =
        lam • ∑ i : Fin N, logProbGradSampleDev qY gradQY θY μ_Y Y i ω
      rw [hμY_neg, ← smul_sub, sum_centered_eq_sub_avg hN]
      rfl
  simpa only [hdiff_eq] using hconc

end MILRLossGradConcentration

/-! ### 5. Counterexample to Literal Lipschitz-in-`U` Statement and Non-Degenerate Witnesses -/

section CounterexampleAndWitnesses

private def unifBool : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma isProbabilityMeasure_unifBool : IsProbabilityMeasure unifBool := ⟨by
  simp only [unifBool, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply, mem_univ,
    indicator_of_mem, Pi.one_apply, mul_one]
  rw [← two_mul, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]⟩

private lemma iIndepFun_fin1 {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] (f : Fin 1 → Ω → α) : iIndepFun f P := by
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets _
  by_cases h0 : (0 : Fin 1) ∈ s
  · have hs : s = {0} := by ext i; fin_cases i; simp [h0]
    simp [hs]
  · have hs : s = ∅ := by ext i; fin_cases i; simp [h0]
    simp [hs]

private lemma integral_unifBool {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ ω, f ω ∂unifBool = (1 / 2 : ℝ) • f false + (1 / 2 : ℝ) • f true := by
  have hint (b : Bool) : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by simp)).smul_measure (by simp)
  rw [unifBool, MeasureTheory.integral_add_measure (hint false) (hint true),
    MeasureTheory.integral_smul_measure, MeasureTheory.integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

private def sinDens (c : ℝ) (u θ : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin (c * θ.ofLp 0)

private def sinGrad (c : ℝ) (u _θ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![(1 / 4) * c * Real.sin (u.ofLp 0)]

private def boolSample : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1) :=
  fun _ b ↦ WithLp.toLp 2 ![if b then (1 : ℝ) else -1]

private lemma sinDens_hasFDerivAt (c : ℝ) (u : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (fun θ' ↦ sinDens c u θ') (innerSL ℝ (sinGrad c u 0)) 0 := by
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1])
  have hc0 (v : EuclideanSpace ℝ (Fin 1)) : coord0 v = v.ofLp 0 := by
    simp [coord0, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hd : HasDerivAt (fun r : ℝ ↦ 3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin (c * r))
      ((1 / 4) * c * Real.sin (u.ofLp 0)) 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      ((((hasDerivAt_id (0 : ℝ)).const_mul c).sin).const_mul
        ((1 / 4) * Real.sin (u.ofLp 0))).const_add (3 / 4)
  have hd0 : HasFDerivAt (fun r : ℝ ↦ 3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin (c * r))
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 / 4) * c * Real.sin (u.ofLp 0)))
      (coord0 0) := by
    simpa [hc0] using hd.hasFDerivAt
  have hcomp := hd0.comp (0 : EuclideanSpace ℝ (Fin 1)) coord0.hasFDerivAt
  have hfun : (fun θ' ↦ sinDens c u θ') =
      (fun r : ℝ ↦ 3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin (c * r)) ∘ ⇑coord0 := by
    ext θ'; simp [sinDens, hc0]
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ
      ((1 / 4) * c * Real.sin (u.ofLp 0))).comp coord0 = innerSL ℝ (sinGrad c u 0) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      hc0, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_one, sinGrad]
    simp [mul_comm]
  rwa [hfun, ← hlin]

private lemma sinDens_lip_theta (u θ₁ θ₂ : EuclideanSpace ℝ (Fin 1)) :
    |sinDens 1 u θ₁ - sinDens 1 u θ₂| ≤ (1 / 4) * ‖θ₁ - θ₂‖ := by
  have hdiff : sinDens 1 u θ₁ - sinDens 1 u θ₂ =
      (1 / 4) * Real.sin (u.ofLp 0) * (Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)) := by
    simp only [sinDens, one_mul]; ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hsin : |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)| ≤ ‖θ₁ - θ₂‖ := by
    have h1 : |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)| ≤ |θ₁.ofLp 0 - θ₂.ofLp 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (θ₁.ofLp 0) (θ₂.ofLp 0)
    exact h1.trans_eq ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs])
  calc (1 / 4) * |Real.sin (u.ofLp 0)| * |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)|
      ≤ (1 / 4) * 1 * ‖θ₁ - θ₂‖ := by gcongr; exact Real.abs_sin_le_one _
    _ = (1 / 4) * ‖θ₁ - θ₂‖ := by ring

private lemma sinDens_mean_zero (c : ℝ) (i : Fin 1) :
    ∫ ω, (sinDens c (boolSample i ω) 0)⁻¹ • sinGrad c (boolSample i ω) 0 ∂unifBool = 0 := by
  rw [integral_unifBool]; ext j; fin_cases j
  simp [sinDens, sinGrad, boolSample, Real.sin_neg]

private lemma log_pow_two_le (k : ℕ) : Real.log ((2 : ℝ) ^ k) ≤ (k : ℝ) := by
  have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hk : (2 : ℝ) ^ k ≤ Real.exp (k : ℝ) := by
    calc (2 : ℝ) ^ k ≤ (Real.exp 1) ^ k := pow_le_pow_left₀ (by norm_num) he k
      _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
  exact (Real.log_le_log (by positivity) hk).trans_eq (Real.log_exp (k : ℝ))

private lemma boolSample_nontrivial (c : ℝ) (hc : c ≠ 0) :
    boolSample 0 false ≠ boolSample 0 true ∧ sinGrad c (boolSample 0 true) 0 ≠ 0 := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp [boolSample] at h0; norm_num at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) heq
    simp only [sinGrad, boolSample, WithLp.ofLp_toLp, Matrix.cons_val_zero, WithLp.ofLp_zero,
      Pi.zero_apply, ite_true, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at h0
    rcases h0 with hc0 | hsin0
    · exact hc hc0
    · linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)]

/-- **Counterexample to the literal Lipschitz-in-`U` statement of Lemma 4.2 / Lemma A.5**
(`00AISTAT_main.tex`, lines 379–394, 838–844): on `d = m = N = 1`
with uniform `Bool` measure and `qU u θ = 3/4 + (1/4) sin(u₀) sin(100 θ₀)`, `qU` takes values in
`[1/2, 1] ⊆ [0, 1]`, is `1`-Lipschitz in `u`, zero-mean at `θ = 0`, and satisfies the sample-size
bound at `t = 100, δ = 1/2`, yet `P.real {ω | ‖Z̃ ω‖² ≤ 100} = 0 < 1 - δ`. -/
theorem not_logProbGrad_concentration_of_lipschitz_in_U :
    ¬ ∀ (P : Measure Bool) (_ : IsProbabilityMeasure P)
        (qU : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
        (gradQ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
        (θ μ_grad : EuclideanSpace ℝ (Fin 1))
        (U : Fin 1 → Bool → EuclideanSpace ℝ (Fin 1)) (Lt qt0 t δ : ℝ),
      0 < Lt → 0 < qt0 → (∀ u θ', qt0 ≤ qU u θ' ∧ qU u θ' ≤ 1) →
      (∀ u, HasFDerivAt (fun θ' ↦ qU u θ') (innerSL ℝ (gradQ u θ)) θ) →
      (∀ u₁ u₂ θ', |qU u₁ θ' - qU u₂ θ'| ≤ Lt * ‖u₁ - u₂‖) →
      iIndepFun (logProbGradSampleDev qU gradQ θ μ_grad U) P →
      (∀ i, AEMeasurable (fun ω ↦ (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ) P) →
      (∀ i, ∫ ω, (qU (U i ω) θ)⁻¹ • gradQ (U i ω) θ ∂P = μ_grad) →
      0 < t → 0 < δ → δ ≤ 1 →
      (2 * Lt ^ 2 / (qt0 ^ 2 * t) + 4 * Lt / (3 * qt0 * Real.sqrt t)) *
        Real.log ((1 + 1 : ℝ) / δ) ≤ (1 : ℝ) →
      1 - δ ≤ P.real
        {ω | ‖∑ i : Fin 1, logProbGradSampleDev qU gradQ θ μ_grad U i ω‖ ^ 2 ≤ t} := by
  intro hall
  have : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have hLipU : ∀ u₁ u₂ θ', |sinDens 100 u₁ θ' - sinDens 100 u₂ θ'| ≤ 1 * ‖u₁ - u₂‖ := by
    intro u₁ u₂ θ'
    have hdiff : sinDens 100 u₁ θ' - sinDens 100 u₂ θ' =
        (1 / 4) * (Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0)) * Real.sin (100 * θ'.ofLp 0) := by
      dsimp [sinDens]; ring
    rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), one_mul]
    have hsin1 : |Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0)| ≤ ‖u₁ - u₂‖ := by
      have h1 : |Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0)| ≤ |u₁.ofLp 0 - u₂.ofLp 0| := by
        simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (u₁.ofLp 0) (u₂.ofLp 0)
      exact h1.trans_eq ((sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]; simp [Real.norm_eq_abs])
    calc (1 / 4) * |Real.sin (u₁.ofLp 0) - Real.sin (u₂.ofLp 0)| * |Real.sin (100 * θ'.ofLp 0)|
        ≤ (1 / 4) * ‖u₁ - u₂‖ * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ ≤ ‖u₁ - u₂‖ := by linarith [norm_nonneg (u₁ - u₂)]
  have hbound := hall unifBool this (sinDens 100) (sinGrad 100) 0 0 boolSample 1 (1 / 2) 100 (1 / 2)
    (by norm_num) (by norm_num)
    (fun u θ' ↦ by
      have hprod : |Real.sin (u.ofLp 0) * Real.sin (100 * θ'.ofLp 0)| ≤ 1 := by
        rw [abs_mul]
        calc |Real.sin (u.ofLp 0)| * |Real.sin (100 * θ'.ofLp 0)|
            ≤ 1 * 1 := mul_le_mul (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
              (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      have hle := abs_le.mp hprod
      dsimp [sinDens]
      constructor <;> linarith)
    (sinDens_hasFDerivAt 100) hLipU (iIndepFun_fin1 (P := unifBool) _)
    (fun _ ↦ Measurable.aemeasurable (measurable_of_countable _)) (sinDens_mean_zero 100)
    (by norm_num) (by norm_num) (by norm_num) (by
      have hlog4 : Real.log 4 ≤ 2 := by
        simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using log_pow_two_le 2
      rw [show Real.sqrt 100 = 10 by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show ((1 + 1 : ℝ) / (1 / 2)) = 4 by norm_num]
      nlinarith [hlog4])
  have hempty : {ω : Bool |
      ‖∑ i : Fin 1, logProbGradSampleDev (sinDens 100) (sinGrad 100) 0 0 boolSample i ω‖ ^ 2 ≤
        100} = ∅ := by
    ext b; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    have hsin : (5 / 6 : ℝ) < Real.sin 1 := by
      linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)]
    have hsin_pos : 0 < Real.sin 1 := by linarith
    have hval : ‖∑ i : Fin 1, logProbGradSampleDev (sinDens 100) (sinGrad 100) 0 0 boolSample i b‖
        ^ 2 = (100 / 3 * Real.sin 1) ^ 2 := by
      have hcoord :
          |((logProbGradSampleDev (sinDens 100) (sinGrad 100) 0 0 boolSample 0 b).ofLp 0)| =
            100 / 3 * Real.sin 1 := by
        cases b
        · have h1 : (logProbGradSampleDev (sinDens 100) (sinGrad 100) 0 0 boolSample 0 false).ofLp 0
              = 100 / 3 * Real.sin 1 := by
            simp only [logProbGradSampleDev_def, sinDens, sinGrad, boolSample, Nat.cast_one,
              inv_one, one_smul, zero_sub, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul,
              Pi.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, WithLp.ofLp_zero,
              Pi.zero_apply, Bool.false_eq_true, ↓reduceIte, mul_zero, Real.sin_zero, add_zero,
              Real.sin_neg, smul_eq_mul]
            ring
          rw [h1, abs_of_pos (by positivity)]
        · have h1 : (logProbGradSampleDev (sinDens 100) (sinGrad 100) 0 0 boolSample 0 true).ofLp 0
              = -(100 / 3 * Real.sin 1) := by
            simp only [logProbGradSampleDev_def, sinDens, sinGrad, boolSample, Nat.cast_one,
              inv_one, one_smul, zero_sub, WithLp.ofLp_neg, Pi.neg_apply, WithLp.ofLp_smul,
              Pi.smul_apply, WithLp.ofLp_toLp, Matrix.cons_val_zero, WithLp.ofLp_zero,
              Pi.zero_apply, ↓reduceIte, mul_zero, Real.sin_zero, add_zero, smul_eq_mul]
            ring
          rw [h1, abs_neg, abs_of_pos (by positivity)]
      rw [Fin.sum_univ_one, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, hcoord]
    rw [hval]; nlinarith
  rw [hempty, measureReal_empty] at hbound
  norm_num at hbound

private def sinDens2 (u θ : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin (θ.ofLp 0)

private def sinGrad2 (u _θ : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(1 / 4) * Real.sin (u.ofLp 0), 0]

private def boolPairSample : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 2)
  | ⟨0, _⟩, p => WithLp.toLp 2 ![if p.1 then (1 : ℝ) else -1, 0]
  | ⟨1, _⟩, p => WithLp.toLp 2 ![if p.2 then (1 : ℝ) else -1, 0]

private lemma sinDens2_hasFDerivAt (u : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun θ' ↦ sinDens2 u θ') (innerSL ℝ (sinGrad2 u 0)) 0 := by
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ (WithLp.toLp 2 ![1, 0])
  have hc0 (v : EuclideanSpace ℝ (Fin 2)) : coord0 v = v.ofLp 0 := by
    simp [coord0, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hd : HasDerivAt (fun r : ℝ ↦ 3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin r)
      ((1 / 4) * Real.sin (u.ofLp 0)) 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      (((hasDerivAt_id (0 : ℝ)).sin).const_mul ((1 / 4) * Real.sin (u.ofLp 0))).const_add (3 / 4)
  have hd0 : HasFDerivAt (fun r : ℝ ↦ 3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin r)
      (ContinuousLinearMap.toSpanSingleton ℝ ((1 / 4) * Real.sin (u.ofLp 0))) (coord0 0) := by
    simpa [hc0] using hd.hasFDerivAt
  have hcomp := hd0.comp (0 : EuclideanSpace ℝ (Fin 2)) coord0.hasFDerivAt
  have hfun : (fun θ' ↦ sinDens2 u θ') =
      (fun r : ℝ ↦ 3 / 4 + (1 / 4) * Real.sin (u.ofLp 0) * Real.sin r) ∘ ⇑coord0 := by
    ext θ'; simp [sinDens2, hc0]
  have hlin : (ContinuousLinearMap.toSpanSingleton ℝ
      ((1 / 4) * Real.sin (u.ofLp 0))).comp coord0 = innerSL ℝ (sinGrad2 u 0) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
      hc0, smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, sinGrad2]
    simp [mul_comm]
  rwa [hfun, ← hlin]

private lemma sinDens2_lip_theta (u θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)) :
    |sinDens2 u θ₁ - sinDens2 u θ₂| ≤ (1 / 4) * ‖θ₁ - θ₂‖ := by
  have hdiff : sinDens2 u θ₁ - sinDens2 u θ₂ =
      (1 / 4) * Real.sin (u.ofLp 0) * (Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)) := by
    dsimp [sinDens2]; ring
  rw [hdiff, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  have hsin : |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)| ≤ ‖θ₁ - θ₂‖ := by
    have h1 : |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)| ≤ |θ₁.ofLp 0 - θ₂.ofLp 0| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul (θ₁.ofLp 0) (θ₂.ofLp 0)
    have h2 : |θ₁.ofLp 0 - θ₂.ofLp 0| ≤ ‖θ₁ - θ₂‖ :=
      (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp <| by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_right (sq_nonneg _)
    exact h1.trans h2
  calc (1 / 4) * |Real.sin (u.ofLp 0)| * |Real.sin (θ₁.ofLp 0) - Real.sin (θ₂.ofLp 0)|
      ≤ (1 / 4) * 1 * ‖θ₁ - θ₂‖ := by gcongr; exact Real.abs_sin_le_one _
    _ = (1 / 4) * ‖θ₁ - θ₂‖ := by ring

private lemma iIndepFun_boolPairSample :
    let : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
    iIndepFun boolPairSample (unifBool.prod unifBool) := by
  let : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  have hind_proj : IndepFun (Prod.fst : Bool × Bool → Bool) Prod.snd (unifBool.prod unifBool) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    change (unifBool.prod unifBool).map id =
      ((unifBool.prod unifBool).map Prod.fst).prod ((unifBool.prod unifBool).map Prod.snd)
    rw [Measure.map_id, Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, one_smul]
  have hpair : IndepFun (boolPairSample 0) (boolPairSample 1) (unifBool.prod unifBool) := by
    have h0 : boolPairSample 0 = (fun b : Bool ↦ WithLp.toLp 2 ![if b then (1 : ℝ) else -1, 0]) ∘
        Prod.fst := rfl
    have h1 : boolPairSample 1 = (fun b : Bool ↦ WithLp.toLp 2 ![if b then (1 : ℝ) else -1, 0]) ∘
        Prod.snd := rfl
    rw [h0, h1]
    exact hind_proj.comp (measurable_of_countable _) (measurable_of_countable _)
  rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hsets
  have hmem : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s
  · have hs : s = {0, 1} := by ext i; rcases hmem i with rfl | rfl <;> simp [h0, h1]
    have hinter : ⋂ i ∈ s, boolPairSample i ⁻¹' sets i =
        (boolPairSample 0 ⁻¹' sets 0) ∩ (boolPairSample 1 ⁻¹' sets 1) := by
      ext ω; simp [hs]
    rw [hinter, hs, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]
    exact (indepFun_iff_measure_inter_preimage_eq_mul.mp hpair) _ _
      (hsets 0 (by simp [hs])) (hsets 1 (by simp [hs]))
  · have hs : s = {0} := by ext i; rcases hmem i with rfl | rfl <;> simp [h0, h1]
    simp [hs]
  · have hs : s = {1} := by ext i; rcases hmem i with rfl | rfl <;> simp [h0, h1]
    simp [hs]
  · have hs : s = ∅ := by ext i; rcases hmem i with rfl | rfl <;> simp [h0, h1]
    simp [hs]

private lemma sinDens2_mean_zero (i : Fin 2) :
    ∫ ω, (sinDens2 (boolPairSample i ω) 0)⁻¹ • sinGrad2 (boolPairSample i ω) 0 ∂
      (unifBool.prod unifBool) = 0 := by
  let : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![if b then (1 : ℝ) else -1, 0]
    (sinDens2 u 0)⁻¹ • sinGrad2 u 0
  have hg_zero : ∫ b, g b ∂unifBool = 0 := by
    rw [integral_unifBool]; ext j; fin_cases j <;> simp [g, sinDens2, sinGrad2, Real.sin_neg]
  fin_cases i
  · change ∫ ω, g ω.1 ∂(unifBool.prod unifBool) = 0
    rw [← integral_map measurable_fst.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, Measure.map_fst_prod, measure_univ,
      one_smul]
    exact hg_zero
  · change ∫ ω, g ω.2 ∂(unifBool.prod unifBool) = 0
    rw [← integral_map measurable_snd.aemeasurable
      (measurable_of_countable _).aestronglyMeasurable, Measure.map_snd_prod, measure_univ,
      one_smul]
    exact hg_zero

private lemma boolPairSample_nontrivial :
    boolPairSample 0 (false, false) ≠ boolPairSample 0 (true, false) ∧
      sinGrad2 (boolPairSample 0 (true, false)) 0 ≠ 0 := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp [boolPairSample] at h0; norm_num at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
    simp only [sinGrad2, boolPairSample, WithLp.ofLp_toLp, Matrix.cons_val_zero, WithLp.ofLp_zero,
      Pi.zero_apply, ite_true, mul_eq_zero, one_div, inv_eq_zero, OfNat.ofNat_ne_zero,
      false_or] at h0
    linarith [Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 1)]

private lemma measurable_sinDens2_score :
    Measurable (fun u : EuclideanSpace ℝ (Fin 2) ↦ (sinDens2 u 0)⁻¹ • sinGrad2 u 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1 : ℝ), 0]
  have hfun : (fun u : EuclideanSpace ℝ (Fin 2) ↦ (sinDens2 u 0)⁻¹ • sinGrad2 u 0) =
      fun u ↦ ((3 / 4 : ℝ)⁻¹ * ((1 / 4 : ℝ) * Real.sin (u.ofLp 0))) • e₀ := by
    ext u j; fin_cases j <;> simp [e₀, sinDens2, sinGrad2]
  rw [hfun]
  have hscalar : Continuous (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (3 / 4 : ℝ)⁻¹ * ((1 / 4 : ℝ) * Real.sin (u.ofLp 0))) :=
    continuous_const.mul (continuous_const.mul
      (Real.continuous_sin.comp (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)))
  exact (hscalar.smul continuous_const).measurable

/-- Non-degenerate witness for `logProbGrad_concentration` on `EuclideanSpace ℝ (Fin 2)` with
`N = 2` independent samples over the product uniform measure on `Bool × Bool`. -/
theorem witness_logProbGrad_concentration :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (qU : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (U : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 2)),
      U 0 (false, false) ≠ U 0 (true, false) ∧ gradQ (U 0 (true, false)) 0 ≠ 0 ∧
      1 - (1 / 2 : ℝ) ≤ P.real
        {ω | ‖∑ i : Fin 2, logProbGradSampleDev qU gradQ 0 0 U i ω‖ ^ 2 ≤ 4} := by
  let : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  let P : Measure (Bool × Bool) := unifBool.prod unifBool
  have hP : IsProbabilityMeasure P := inferInstance
  have hS_ind : iIndepFun (logProbGradSampleDev sinDens2 sinGrad2 0 0 boolPairSample) P :=
    iIndepFun_logProbGradSampleDev sinDens2 sinGrad2 0 0 boolPairSample iIndepFun_boolPairSample
      measurable_sinDens2_score
  have hconc := logProbGrad_concentration (P := P) (N := 2) (by decide)
    sinDens2 sinGrad2 0 0 boolPairSample (Lt := 1 / 4) (qt0 := 1 / 2) (t := 4) (δ := 1 / 2)
    (by norm_num) (by norm_num) (fun u ↦ by simp [sinDens2]; norm_num)
    sinDens2_hasFDerivAt sinDens2_lip_theta hS_ind
    (fun _ ↦ Measurable.aemeasurable (measurable_of_countable _)) sinDens2_mean_zero
    (by norm_num) (by norm_num) (by
      have hlog6 : Real.log 6 ≤ 3 := by
        have h1 : Real.log 6 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 8 ≤ 3 := by
          simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using log_pow_two_le 3
        linarith
      rw [show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show ((2 : ℕ) : ℝ) = 2 by norm_num, show ((2 + 1 : ℝ) / (1 / 2)) = 6 by norm_num]
      nlinarith [hlog6])
  exact ⟨P, hP, sinDens2, sinGrad2, boolPairSample, boolPairSample_nontrivial.1,
    boolPairSample_nontrivial.2, hconc⟩

/-- Non-degenerate witness for `milLossGrad_concentration` on the block parameter space
`WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))` with `N = 2` independent samples
over `Bool × Bool`. -/
theorem witness_milLossGrad_concentration :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (q : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (gradQ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (U : Fin 2 → Bool × Bool → EuclideanSpace ℝ (Fin 2)),
      U 0 (false, false) ≠ U 0 (true, false) ∧ gradQ (U 0 (true, false)) 0 ≠ 0 ∧
      1 - (1 / 2 : ℝ) ≤ P.real {ω | ‖WithLp.toLp 2
        (∑ i : Fin 2, logProbGradSampleDev q gradQ 0 0 U i ω,
          (1 : ℝ) • ∑ i : Fin 2, logProbGradSampleDev q gradQ 0 0 U i ω)‖ ^ 2 ≤ 100} := by
  let : IsProbabilityMeasure unifBool := isProbabilityMeasure_unifBool
  let P : Measure (Bool × Bool) := unifBool.prod unifBool
  have hP : IsProbabilityMeasure P := inferInstance
  have hS_ind : iIndepFun (logProbGradSampleDev sinDens2 sinGrad2 0 0 boolPairSample) P :=
    iIndepFun_logProbGradSampleDev sinDens2 sinGrad2 0 0 boolPairSample iIndepFun_boolPairSample
      measurable_sinDens2_score
  have hconc := milLossGrad_concentration (P := P) (N := 2) (by decide)
    sinDens2 sinGrad2 0 0 boolPairSample (Lt := 1 / 4) (qt0 := 1 / 2)
    (by norm_num) (by norm_num) (fun u ↦ by simp [sinDens2]; norm_num)
    sinDens2_hasFDerivAt sinDens2_lip_theta hS_ind
    (fun _ ↦ Measurable.aemeasurable (measurable_of_countable _)) sinDens2_mean_zero
    sinDens2 sinGrad2 0 0 boolPairSample (Lb := 1 / 4) (qb0 := 1 / 2) (lam := 1) (ε := 100)
    (δ := 1 / 2) (by norm_num) (by norm_num) (fun u ↦ by simp [sinDens2]; norm_num)
    sinDens2_hasFDerivAt sinDens2_lip_theta hS_ind
    (fun _ ↦ Measurable.aemeasurable (measurable_of_countable _)) sinDens2_mean_zero
    (by norm_num) (by norm_num) (by norm_num) (by
      have hlog12 : Real.log 12 ≤ 4 := by
        have h1 : Real.log 12 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
        have h2 : Real.log 16 ≤ 4 := by
          simpa [show (2 : ℝ) ^ 4 = 16 by norm_num] using log_pow_two_le 4
        linarith
      have hlog12_nn : 0 ≤ Real.log 12 := Real.log_nonneg (by norm_num)
      have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      rw [show Real.sqrt 100 = 10 by
          rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
        show ((2 : ℕ) : ℝ) = 2 by norm_num,
        show (2 * (2 + 1 : ℝ) / (1 / 2)) = 12 by norm_num]
      refine max_le ?_ ?_ <;> nlinarith [hlog12, hsqrt2, hlog12_nn])
  exact ⟨P, hP, sinDens2, sinGrad2, boolPairSample, boolPairSample_nontrivial.1,
    boolPairSample_nontrivial.2, hconc⟩

end CounterexampleAndWitnesses

end Papers.arxiv_2211_12685
