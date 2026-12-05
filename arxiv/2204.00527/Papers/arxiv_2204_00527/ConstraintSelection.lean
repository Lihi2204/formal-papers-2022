module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Pelamatti, Rodolphe Le Riche, Céline
   Helbert, Christophette Blanchet-Scalliet, "Coupling and selecting constraints in Bayesian
   optimization under uncertainties", arXiv:2204.00527, https://arxiv.org/abs/2204.00527.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_00527.RobustAcquisition

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Decoupled Uncertainty Sampling, Optimal Constraint Selection, and Algorithmic Comparison

Formalization under standard Lean axioms of Section 5 (independent selection of uncertain variables
and iterative single-constraint selection), Section 6.1 (unified algorithmic template and final
surrogate predictor), and Appendix E (the four robust constrained Bayesian optimization algorithms
`REF`, `SMCS`, `MMCU`, and `MMCS`, their sample-budget and Gram-dimension invariants, uncoupled
hypersphere equivalences, and intended-domain non-vacuity on the 2-dimensional analytical test
case) in Pelamatti, Le Riche, Helbert, and Blanchet-Scalliet, *Coupling and selecting constraints
in Bayesian optimization under uncertainties* (`arXiv:2204.00527v1`).

## Main declarations

- **Section 5.1 (`\eqref{eq:S1}`–`\eqref{eq:ugnext}`)**: `samplingProxySUR_eq_mul`,
  `samplingProxyKB_eq_mul`, `isMinOn_decoupled_uncertainty_prod`,
  `decoupled_uncertainty_le_common`, `decoupled_uncertainty_lt_common_of_lt`,
  `decoupled_uncertainty_lt_common_of_disjoint_minimizers`,
  `exists_decoupled_uncertainty_le_samplingProxySUR`,
  `exists_decoupled_uncertainty_le_samplingProxyKB`.
- **Section 5.2 (, `\eqref{SC2_ConstSel}`, `\eqref{eq:minS2oat}`)**:
  `multiSampleEnrichedDesign_const_eq_block`, `oneStepFeasProbAll_const_eq_block`,
  `oneStepFeasVarAll_const_eq_block`, `multiOutputPosteriorMean_krigingBeliever_multiSample`,
  `posDef_gpGramMatrix_singleConstraintEnrichedDesign`,
  `not_posDef_gpGramMatrix_singleConstraintEnrichedDesign_of_design`,
  `multiOutputPosteriorMean_krigingBeliever_single`, `singleConstraintCrossVec`,
  `multiOutputPosteriorCov_singleConstraintEnrichedDesign`, `singleConstraint_diag_le`,
  `singleConstraint_diag_lt_of_crossCov_ne_zero`,
  `multiOutputPosteriorCov_offDiag_eq_zero_of_uncoupled`,
  `singleConstraint_diag_eq_of_uncoupled_of_ne`, `oneStepFeasProbSingle_eq_prod_of_uncoupled`,
  `feasibilityVarReduction_eq_zero_of_crossCov_eq_zero`,
  `feasibilityVarReduction_eq_zero_of_self_design`,
  `isMinOn_oneStepFeasVarSingle_iff_isMaxOn_feasibilityVarReduction`,
  `exists_isMinOn_oneStepFeasVarSingle`, `oneStepFeasVarSingle_dirac`.
- **Section 6.1 & Appendix E (, , Algorithms 1–5)**:
  `coupledOAIKernel`, `uncoupledOAIKernel`, `isCovarianceKernel_uncoupledOAIKernel`,
  `predictedRobustCandidates`, `mem_predictedRobustCandidates_iff`, `CommonUStepState`,
  `ConstraintSelState`, `refStep`, `mmcuStep`, `smcsStep`, `mmcsStep`, `refRun`, `mmcuRun`,
  `smcsRun`, `mmcsRun`, `constraintEvalCount`, `constraintEvalCount_isotopicDesign`,
  `constraintEvalProportion_isotopicDesign`, `constraintEvalCount_refRun`,
  `constraintEvalCount_mmcuRun`, `sum_constraintEvalCount_smcsRun`,
  `sum_constraintEvalCount_mmcsRun`, `constraintSel_gram_dim_lt_isotopic`,
  `mmcu_eq_ref_of_identity_hypersphere`, `mmcs_eq_smcs_of_identity_hypersphere`,
  `mmcuRun_eq_refRun_of_identity_hypersphere`, `mmcsRun_eq_smcsRun_of_identity_hypersphere`,
  `commonUTemplateStep_selects_chance_feasible_zero_cov`,
  `constraintSelTemplateStep_selects_chance_feasible_zero_cov`,
  `multiOutputPosteriorCov_isotopicDesign_tensorProduct`, `analytic2d_mmcs_joint_nonvacuity`.

## Source correspondence

- `article.tex` Section 5.1 (, lines 569–641),
  Section 5.2 (, lines 643–742), Section 6.1 (,
  lines 747–831), Section 7.2 (lines 898–900, 930), and Appendix E (, lines 1342–1486).

## Formalization notes

See `Papers/arxiv_2204_00527/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2204_00527.RobustAcquisition` regarding the `\arg\min` vs. `\arg\max` notation for
Expected Feasible Improvement in Algorithms 1–5 (where the prose specifies maximizing EFI). In
Algorithm 2 (, line 1374),
`(\mathbf{x}^{t+1}, \mathbf{u}_f^{t+1}, \mathbf{u}_g^{t+1})` denotes the common enrichment pair
`(\mathbf{x}^{t+1}, \mathbf{u}^{t+1})` computed on line 1373 and evaluated on lines 1375–1376. The
algorithmic transitions `commonUTemplateStep` and `constraintSelTemplateStep` evaluate the EFI
feasibility probability via `posteriorTrajectoryFeasibleProb` on an uncertainty sample grid
`uSample : Fin M → U` (exact GP posterior expectation of the Appendix C estimator), hold GP
hyperparameters fixed across iterations, and break finite-candidate ties via `Classical.choose`.
-/

public section

open ProbabilityTheory MeasureTheory Matrix Set WithLp ChanceConstrained
open scoped ENNReal Kronecker Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2204_00527

/-! ### Section 5.1: Independent Selection of Uncertain Variables -/

section DecoupledPure
variable {U : Type*} {Sf Sg : U → ℝ} {SU : Set U} {ufStar ugStar uCommon : U}

/-- Separate minimizers `ufStar` of `Sf` and `ugStar` of `Sg` with nonnegative values jointly
minimize `(uf, ug) ↦ Sf uf * Sg ug` over `SU ×ˢ SU` (Eqs. `\eqref{eq:ufnext}`–`\eqref{eq:ugnext}`).
-/
theorem isMinOn_decoupled_uncertainty_prod (hSf : 0 ≤ Sf ufStar) (hSg : 0 ≤ Sg ugStar)
    (huf : IsMinOn Sf SU ufStar) (hug : IsMinOn Sg SU ugStar) :
    IsMinOn (fun p : U × U ↦ Sf p.1 * Sg p.2) (SU ×ˢ SU) (ufStar, ugStar) := by
  rintro ⟨uf, ug⟩ ⟨huf_mem, hug_mem⟩
  exact mul_le_mul (huf huf_mem) (hug hug_mem) hSg (hSf.trans (huf huf_mem))

/-- Decoupled uncertain samples `(ufStar, ugStar)` achieve product variance at most that of any
single common sample `uCommon ∈ SU`. -/
theorem decoupled_uncertainty_le_common (hSf : 0 ≤ Sf ufStar) (hSg : 0 ≤ Sg ugStar)
    (huf : IsMinOn Sf SU ufStar) (hug : IsMinOn Sg SU ugStar) (hu : uCommon ∈ SU) :
    Sf ufStar * Sg ugStar ≤ Sf uCommon * Sg uCommon :=
  mul_le_mul (huf hu) (hug hu) hSg (hSf.trans (huf hu))

/-- Strict improvement of decoupled selection over `uCommon ∈ SU` when both minimum values are
positive and `uCommon` does not simultaneously attain both minima. -/
theorem decoupled_uncertainty_lt_common_of_lt (hSf : 0 < Sf ufStar) (hSg : 0 < Sg ugStar)
    (huf : IsMinOn Sf SU ufStar) (hug : IsMinOn Sg SU ugStar) (hu : uCommon ∈ SU)
    (hlt : Sf ufStar < Sf uCommon ∨ Sg ugStar < Sg uCommon) :
    Sf ufStar * Sg ugStar < Sf uCommon * Sg uCommon := by
  rcases hlt with hlt_f | hlt_g
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hlt_f hSg)
      (mul_le_mul_of_nonneg_left (hug hu) (hSf.trans hlt_f).le)
  · exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hlt_g hSf)
      (mul_le_mul_of_nonneg_right (huf hu) (hSg.trans hlt_g).le)

/-- **Strict dominance under non-overlapping minimizers (Section 5.1, lines 571–573 & 632–640)**:
when `Sf` and `Sg` share no common minimizer on `SU` and have positive minimum values, decoupled
selection strictly dominates every common sample `uCommon ∈ SU`. -/
theorem decoupled_uncertainty_lt_common_of_disjoint_minimizers (hSf : 0 < Sf ufStar)
    (hSg : 0 < Sg ugStar) (huf : IsMinOn Sf SU ufStar) (hug : IsMinOn Sg SU ugStar)
    (hdisj : ∀ u ∈ SU, ¬ (IsMinOn Sf SU u ∧ IsMinOn Sg SU u)) (hu : uCommon ∈ SU) :
    Sf ufStar * Sg ugStar < Sf uCommon * Sg uCommon := by
  refine decoupled_uncertainty_lt_common_of_lt hSf hSg huf hug hu ?_
  by_contra hnot; push Not at hnot
  exact hdisj uCommon hu ⟨fun _ hv ↦ hnot.1.trans (huf hv), fun _ hv ↦ hnot.2.trans (hug hv)⟩
end DecoupledPure

section DecoupledProxies
variable {X U ι_f ι_g : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]
  [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}
  (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
  (Df : ι_f → X × U) (yf : ι_f → ℝ) (mG : (X × U) × Fin l → ℝ)
  (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ)

/-- Factorization `S(xNew, uNew) = S_f^{SUR}(xNew, uNew) * S_g(xNew, uNew)`. -/
theorem samplingProxySUR_eq_mul (xTarg xNew : X) (uNew : U) :
    samplingProxySUR μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew =
      oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew *
        oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew :=
  samplingProxySUR_def μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew

/-- Factorization `S^{KB}(xNew, uNew) = S_f^{KB}(xNew, uNew) * S_g(xNew, uNew)`. -/
theorem samplingProxyKB_eq_mul (xTarg xNew : X) (uNew : U) :
    samplingProxyKB μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew =
      oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew uNew *
        oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew :=
  samplingProxyKB_def μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew

/-- Existence of decoupled minimizers `ufNext, ugNext ∈ candU` of `oneStepImprovementVarSUR` and
`oneStepFeasVarBlock` dominating `samplingProxySUR` at every `uCommon ∈ candU`. -/
theorem exists_decoupled_uncertainty_le_samplingProxySUR (xTarg xNew : X)
    {candU : Finset U} (hU : candU.Nonempty) :
    ∃ ufNext ∈ candU, ∃ ugNext ∈ candU,
      IsMinOn (oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew) (candU : Set U) ufNext ∧
      IsMinOn (oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew) (candU : Set U) ugNext ∧
      ∀ uCommon ∈ candU,
        oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew ufNext *
          oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew ugNext ≤
        samplingProxySUR μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uCommon := by
  let Sf := oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew
  let Sg := oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew
  obtain ⟨ufNext, huf_mem, huf_eq⟩ := candU.exists_mem_eq_inf' hU Sf
  obtain ⟨ugNext, hug_mem, hug_eq⟩ := candU.exists_mem_eq_inf' hU Sg
  have huf : IsMinOn Sf (candU : Set U) ufNext := fun _ hu ↦ huf_eq ▸ candU.inf'_le Sf hu
  have hug : IsMinOn Sg (candU : Set U) ugNext := fun _ hu ↦ hug_eq ▸ candU.inf'_le Sg hu
  refine ⟨ufNext, huf_mem, ugNext, hug_mem, huf, hug, fun uCommon hu ↦ ?_⟩
  rw [samplingProxySUR_eq_mul]
  exact decoupled_uncertainty_le_common
    (oneStepImprovementVarSUR_nonneg μ zMin mF kF Df yf xTarg xNew ufNext)
    (oneStepFeasVarBlock_nonneg μ mG kG Dg yg xTarg xNew ugNext) huf hug hu

/-- Existence of decoupled minimizers `ufNext, ugNext ∈ candU` of `oneStepImprovementVarKB` and
`oneStepFeasVarBlock` dominating `samplingProxyKB` at every `uCommon ∈ candU`. -/
theorem exists_decoupled_uncertainty_le_samplingProxyKB (xTarg xNew : X)
    {candU : Finset U} (hU : candU.Nonempty) :
    ∃ ufNext ∈ candU, ∃ ugNext ∈ candU,
      IsMinOn (oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew) (candU : Set U) ufNext ∧
      IsMinOn (oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew) (candU : Set U) ugNext ∧
      ∀ uCommon ∈ candU,
        oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew ufNext *
          oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew ugNext ≤
        samplingProxyKB μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uCommon := by
  let Sf := oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew
  let Sg := oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew
  obtain ⟨ufNext, huf_mem, huf_eq⟩ := candU.exists_mem_eq_inf' hU Sf
  obtain ⟨ugNext, hug_mem, hug_eq⟩ := candU.exists_mem_eq_inf' hU Sg
  have huf : IsMinOn Sf (candU : Set U) ufNext := fun _ hu ↦ huf_eq ▸ candU.inf'_le Sf hu
  have hug : IsMinOn Sg (candU : Set U) ugNext := fun _ hu ↦ hug_eq ▸ candU.inf'_le Sg hu
  refine ⟨ufNext, huf_mem, ugNext, hug_mem, huf, hug, fun uCommon hu ↦ ?_⟩
  rw [samplingProxyKB_eq_mul]
  exact decoupled_uncertainty_le_common
    (oneStepImprovementVarKB_nonneg μ zMin mF kF Df yf xTarg xNew ufNext)
    (oneStepFeasVarBlock_nonneg μ mG kG Dg yg xTarg xNew ugNext) huf hug hu
end DecoupledProxies

/-! ### Section 5.2: Multi-Sample Criterion `S_g^{all}`, Rank-1 Schur Update, and Selection -/

section EnrichedDesignEquiv
variable {X U ι_g : Type*} {l : ℕ}

/-- Constant uncertain vector `(fun _ ↦ uNew)` reduces `multiSampleEnrichedDesign` to
`blockEnrichedDesign`. -/
theorem multiSampleEnrichedDesign_const_eq_block (Dg : ι_g → (X × U) × Fin l) (xNew : X)
    (uNew : U) :
    multiSampleEnrichedDesign Dg xNew (fun _ : Fin l ↦ uNew) =
      blockEnrichedDesign l Dg xNew uNew := by
  ext (i | q) <;> simp [multiSampleEnrichedDesign_def]

private def optionEquivSumUnit (ι : Type*) : Option ι ≃ ι ⊕ Unit where
  toFun o := Option.elim o (Sum.inr ()) Sum.inl
  invFun s := Sum.elim some (fun _ ↦ none) s
  left_inv o := by cases o <;> rfl
  right_inv s := by rcases s with i | ⟨⟩ <;> rfl

private lemma singleConstraintEnrichedDesign_eq_comp (Dg : ι_g → (X × U) × Fin l) (xNew : X)
    (uNew : U) (p : Fin l) :
    singleConstraintEnrichedDesign Dg xNew uNew p =
      Sum.elim Dg (fun _ : Unit ↦ ((xNew, uNew), p)) ∘ optionEquivSumUnit ι_g := by
  funext o; cases o <;> simp [optionEquivSumUnit]
end EnrichedDesignEquiv

section OptimalConstraintSelection
variable {X U ι_g : Type*} [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}

/-- `oneStepFeasProbAll` specializes to `oneStepFeasProbBlock` under `(fun _ ↦ uNew)`. -/
theorem oneStepFeasProbAll_const_eq_block (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew u : U) :
    oneStepFeasProbAll mG kG Dg yg xTarg xNew (fun _ ↦ uNew) u =
      oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u := by
  rw [oneStepFeasProbAll_def, oneStepFeasProbBlock_def, multiSampleEnrichedDesign_const_eq_block]

/-- `oneStepFeasVarAll` (`S_g^{all}`, lines 654–655) specializes to `oneStepFeasVarBlock` under
`(fun _ ↦ uNew)`. -/
theorem oneStepFeasVarAll_const_eq_block [MeasurableSpace U] (μ : Measure U)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) :
    oneStepFeasVarAll μ mG kG Dg yg xTarg xNew (fun _ ↦ uNew) =
      oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew := by
  simp_rw [oneStepFeasVarAll_def, oneStepFeasVarBlock_def, oneStepFeasProbAll_const_eq_block]

/-- Kriging Believer posterior mean invariance for `multiSampleEnrichedDesign`. -/
theorem multiOutputPosteriorMean_krigingBeliever_multiSample (mG : (X × U) × Fin l → ℝ)
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (yg : ι_g → ℝ) {xNew : X} {uVec : Fin l → U}
    (hPos : (gpGramMatrix kG (multiSampleEnrichedDesign Dg xNew uVec)).PosDef) (x : X) (u : U) :
    multiOutputPosteriorMean mG kG (multiSampleEnrichedDesign Dg xNew uVec)
      (Sum.elim yg (fun q : Fin l ↦ multiOutputPosteriorMean mG kG Dg yg xNew (uVec q) q)) x u =
      multiOutputPosteriorMean mG kG Dg yg x u := by
  ext p
  rw [multiOutputPosteriorMean_eq_gpPosteriorMean, multiOutputPosteriorMean_eq_gpPosteriorMean,
    multiSampleEnrichedDesign_def]
  rw [multiSampleEnrichedDesign_def] at hPos
  exact gpPosteriorMean_krigingBeliever mG hkG hPos yg
    (funext fun q ↦ multiOutputPosteriorMean_eq_gpPosteriorMean mG kG Dg yg xNew (uVec q) q)
    ((x, u), p)

private lemma submatrix_equiv_inv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (M : Matrix β β ℝ) (e : α ≃ β) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  by_cases hM : IsUnit M.det
  · apply Matrix.inv_eq_right_inv; ext i j
    simp only [Matrix.mul_apply, Matrix.submatrix_apply]
    rw [Equiv.sum_comp e (fun k ↦ M (e i) k * M⁻¹ k (e j))]
    have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv M hM) (e i)) (e j)
    rw [Matrix.mul_apply] at hmul
    simpa [Matrix.one_apply, e.injective.eq_iff] using hmul
  · have hsub : ¬ IsUnit (M.submatrix e e).det := by
      rw [Matrix.det_submatrix_equiv_self e M]; exact hM
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hsub, Matrix.nonsing_inv_apply_not_isUnit _ hM]; rfl

private lemma gpPosteriorCov_comp_equiv {T α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (k : T → T → ℝ) (D : β → T) (e : α ≃ β) (t t' : T) :
    gpPosteriorCov k (D ∘ e) 0 t t' = gpPosteriorCov k D 0 t t' := by
  have hG : gpGramMatrix k (D ∘ e) = (gpGramMatrix k D).submatrix e e := by
    ext i j; simp [gpGramMatrix_apply]
  rw [gpPosteriorCov_zero_apply, gpPosteriorCov_zero_apply, hG, submatrix_equiv_inv]; congr 1
  simp only [dotProduct, Matrix.mulVec, gpCrossCov_apply, Matrix.submatrix_apply, Function.comp]
  rw [Equiv.sum_comp e
    (fun i ↦ k (D i) t * ∑ j : α, (gpGramMatrix k D)⁻¹ i (e j) * k (D (e j)) t')]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (k (D i) t * ·) ?_
  exact Equiv.sum_comp e fun j ↦ (gpGramMatrix k D)⁻¹ i j * k (D j) t'

private lemma gpPosteriorMean_comp_equiv {T α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (m : T → ℝ) (k : T → T → ℝ) (D : β → T) (y : β → ℝ) (e : α ≃ β) (t : T) :
    gpPosteriorMean m k (D ∘ e) 0 (y ∘ e) t = gpPosteriorMean m k D 0 y t := by
  have hG : gpGramMatrix k (D ∘ e) = (gpGramMatrix k D).submatrix e e := by
    ext i j; simp [gpGramMatrix_apply]
  rw [gpPosteriorMean_zero_apply, gpPosteriorMean_zero_apply, hG, submatrix_equiv_inv]; congr 1
  simp only [dotProduct, Matrix.mulVec, gpCrossCov_apply, Matrix.submatrix_apply, Pi.sub_apply,
    Function.comp]
  rw [Equiv.sum_comp e (fun i ↦
    k (D i) t * ∑ j : α, (gpGramMatrix k D)⁻¹ i (e j) * (y (e j) - m (D (e j))))]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (k (D i) t * ·) ?_
  exact Equiv.sum_comp e fun j ↦ (gpGramMatrix k D)⁻¹ i j * (y j - m (D j))

/-- Positive definiteness of the single-constraint enriched OAI Gram matrix holds iff the step-`t`
posterior variance of constraint `p` at `(xTarg, ug)` is strictly positive. -/
theorem posDef_gpGramMatrix_singleConstraintEnrichedDesign
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    (xTarg : X) (ug : U) (p : Fin l) :
    (gpGramMatrix kG (singleConstraintEnrichedDesign Dg xTarg ug p)).PosDef ↔
      0 < multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p := by
  have hsub : gpGramMatrix kG (singleConstraintEnrichedDesign Dg xTarg ug p) =
      (gpGramMatrix kG (Sum.elim Dg (fun _ : Unit ↦ ((xTarg, ug), p)))).submatrix
        (optionEquivSumUnit ι_g) (optionEquivSumUnit ι_g) := by
    ext a b; rw [singleConstraintEnrichedDesign_eq_comp]; simp [gpGramMatrix_apply]
  constructor
  · intro hPos
    have hSum : (gpGramMatrix kG (Sum.elim Dg (fun _ : Unit ↦ ((xTarg, ug), p)))).PosDef := by
      have heq : gpGramMatrix kG (Sum.elim Dg (fun _ : Unit ↦ ((xTarg, ug), p))) =
          (gpGramMatrix kG (singleConstraintEnrichedDesign Dg xTarg ug p)).submatrix
            (optionEquivSumUnit ι_g).symm (optionEquivSumUnit ι_g).symm := by
        rw [hsub]; ext s s'; simp
      exact heq ▸ hPos.submatrix (optionEquivSumUnit ι_g).symm.injective
    have hUnit := (posDef_gpGramMatrix_sumElim_iff hkG hDg
      (fun _ : Unit ↦ ((xTarg, ug), p))).mp hSum
    simpa [multiOutputPosteriorCov_eq_gpPosteriorCov] using hUnit.diag_pos (i := ())
  · intro hs; rw [hsub]; rw [multiOutputPosteriorCov_eq_gpPosteriorCov] at hs
    exact (posDef_gpGramMatrix_add_single hkG hDg hs).submatrix (optionEquivSumUnit ι_g).injective

/-- Re-evaluating an observed OAI design point `Dg i = ((xTarg, ug), p)` yields zero posterior
variance and a degenerate augmented Gram matrix. -/
theorem not_posDef_gpGramMatrix_singleConstraintEnrichedDesign_of_design
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xTarg : X} {ug : U} {p : Fin l} {i : ι_g} (hi : Dg i = ((xTarg, ug), p)) :
    multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p = 0 ∧
      ¬ (gpGramMatrix kG (singleConstraintEnrichedDesign Dg xTarg ug p)).PosDef := by
  have hzero : multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p = 0 := by
    rw [multiOutputPosteriorCov_eq_gpPosteriorCov, ← hi]
    exact gpPosteriorCov_design_left hkG.symm hDg.isUnit i (Dg i)
  refine ⟨hzero, ?_⟩
  rw [posDef_gpGramMatrix_singleConstraintEnrichedDesign hkG hDg, hzero]; exact lt_irrefl 0

/-- Kriging Believer posterior mean invariance for `singleConstraintEnrichedDesign`. -/
theorem multiOutputPosteriorMean_krigingBeliever_single (mG : (X × U) × Fin l → ℝ)
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef) (yg : ι_g → ℝ)
    {xTarg : X} {ug : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p) (x : X) (u : U) :
    multiOutputPosteriorMean mG kG (singleConstraintEnrichedDesign Dg xTarg ug p)
      (fun o ↦ Option.elim o (multiOutputPosteriorMean mG kG Dg yg xTarg ug p) yg) x u =
      multiOutputPosteriorMean mG kG Dg yg x u := by
  ext q
  let ySum : ι_g ⊕ Unit → ℝ :=
    Sum.elim yg (fun _ : Unit ↦ gpPosteriorMean mG kG Dg 0 yg ((xTarg, ug), p))
  have hyEq : (fun o : Option ι_g ↦
      Option.elim o (multiOutputPosteriorMean mG kG Dg yg xTarg ug p) yg) =
      ySum ∘ optionEquivSumUnit ι_g := by
    funext o; cases o with
    | none => exact multiOutputPosteriorMean_eq_gpPosteriorMean mG kG Dg yg xTarg ug p
    | some _ => rfl
  rw [hyEq, multiOutputPosteriorMean_eq_gpPosteriorMean,
    multiOutputPosteriorMean_eq_gpPosteriorMean, singleConstraintEnrichedDesign_eq_comp,
    gpPosteriorMean_comp_equiv]
  rw [multiOutputPosteriorCov_eq_gpPosteriorCov] at hs
  exact gpPosteriorMean_krigingBeliever mG hkG (posDef_gpGramMatrix_add_single hkG hDg hs) yg
    rfl ((x, u), q)

/-- Step-`t` posterior cross-covariance vector
`w_q = Cov(G_q^{(t)}(xTarg, u), G_p^{(t)}(xTarg, ug))` in Section 5.2 (line 690). -/
noncomputable def singleConstraintCrossVec (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (xTarg : X) (u ug : U) (p : Fin l) : Fin l → ℝ :=
  fun q ↦ multiOutputPosteriorCov kG Dg xTarg u xTarg ug q p

theorem singleConstraintCrossVec_def (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (xTarg : X) (u ug : U) (p : Fin l) :
    singleConstraintCrossVec kG Dg xTarg u ug p =
      fun q ↦ multiOutputPosteriorCov kG Dg xTarg u xTarg ug q p := by rfl

@[simp, grind =] theorem singleConstraintCrossVec_apply
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l) (xTarg : X)
    (u ug : U) (p q : Fin l) :
    singleConstraintCrossVec kG Dg xTarg u ug p q =
      multiOutputPosteriorCov kG Dg xTarg u xTarg ug q p := by rfl

private lemma multiOutputPosteriorCov_singleConstraintEnrichedDesign_gen
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xNew : X} {uNew : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xNew uNew xNew uNew p p)
    (xTarg : X) (u : U) (q q' : Fin l) :
    multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xNew uNew p)
        xTarg u xTarg u q q' =
      multiOutputPosteriorCov kG Dg xTarg u xTarg u q q' -
        multiOutputPosteriorCov kG Dg xTarg u xNew uNew q p *
          multiOutputPosteriorCov kG Dg xTarg u xNew uNew q' p /
          multiOutputPosteriorCov kG Dg xNew uNew xNew uNew p p := by
  simp only [multiOutputPosteriorCov_eq_gpPosteriorCov] at hs ⊢
  rw [singleConstraintEnrichedDesign_eq_comp, gpPosteriorCov_comp_equiv,
    gpPosteriorCov_add_single hkG hDg hs]

/-- **Exact rank-1 matrix Schur update (Section 5.2, lines 685–691)**:
`K_G^{(t+1)}(xTarg, u; xTarg, u) = K_G^{(t)}(xTarg, u; xTarg, u) - k_new⁻¹ • w wᵀ`. -/
theorem multiOutputPosteriorCov_singleConstraintEnrichedDesign
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xTarg : X} {ug : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p) (u : U) :
    multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xTarg ug p) xTarg u xTarg u =
      multiOutputPosteriorCov kG Dg xTarg u xTarg u -
        (multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p)⁻¹ •
          Matrix.vecMulVec (singleConstraintCrossVec kG Dg xTarg u ug p)
            (singleConstraintCrossVec kG Dg xTarg u ug p) := by
  ext q q'
  rw [multiOutputPosteriorCov_singleConstraintEnrichedDesign_gen hkG hDg hs, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, singleConstraintCrossVec_apply,
    singleConstraintCrossVec_apply]
  ring

/-- Enriching constraint `p` at `(xTarg, ug)` never increases the posterior variance of any
constraint `q : Fin l` at `(xTarg, u)`. -/
theorem singleConstraint_diag_le {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hkG : IsCovarianceKernel kG) {Dg : ι_g → (X × U) × Fin l}
    (hDg : (gpGramMatrix kG Dg).PosDef) {xTarg : X} {ug : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p) (u : U) (q : Fin l) :
    multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xTarg ug p) xTarg u xTarg u q q ≤
      multiOutputPosteriorCov kG Dg xTarg u xTarg u q q := by
  rw [multiOutputPosteriorCov_singleConstraintEnrichedDesign_gen hkG hDg hs]
  linarith [div_nonneg (mul_self_nonneg (multiOutputPosteriorCov kG Dg xTarg u xTarg ug q p)) hs.le]

/-- **Strict cross-constraint variance reduction (Section 5.2, line 669)**: evaluating constraint
`p` alone strictly decreases the posterior variance of every constraint `q` with nonzero posterior
cross-covariance `Cov(G_q^{(t)}(xTarg, u), G_p^{(t)}(xTarg, ug)) ≠ 0`. -/
theorem singleConstraint_diag_lt_of_crossCov_ne_zero
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xTarg : X} {ug : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xTarg ug xTarg ug p p) {u : U} {q : Fin l}
    (hcross : multiOutputPosteriorCov kG Dg xTarg u xTarg ug q p ≠ 0) :
    multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xTarg ug p) xTarg u xTarg u q q <
      multiOutputPosteriorCov kG Dg xTarg u xTarg u q q := by
  rw [multiOutputPosteriorCov_singleConstraintEnrichedDesign_gen hkG hDg hs]
  linarith [div_pos (mul_self_pos.mpr hcross) hs]

/-! ### Uncoupled Constraint Specialization (`SMCS` Product Formula) -/

private lemma inv_eq_zero_of_fiber_offDiag_eq_zero {α γ : Type*} [Fintype α] [DecidableEq α]
    {A : Matrix α α ℝ} {f : α → γ} (hoff : ∀ i j, f i ≠ f j → A i j = 0)
    {i j : α} (hij : f i ≠ f j) : A⁻¹ i j = 0 := by
  classical
  by_cases hA : IsUnit A.det
  · let Ac (c : γ) : Matrix α α ℝ :=
      Matrix.of fun a b ↦ if f a = c then A a b else if a = b then 1 else 0
    have hAc : ∀ c : γ, IsUnit (Ac c).det := fun c ↦ by
      rw [isUnit_iff_ne_zero]; intro h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      have hvc : ∀ b, f b ≠ c → v b = 0 := fun b hb ↦ by
        have h := congrFun hv0 b
        simpa [Ac, Matrix.mulVec, dotProduct, hb] using h
      have hAv : A *ᵥ v = 0 := by
        ext a; by_cases ha : f a = c
        · have h := congrFun hv0 a; simpa [Ac, Matrix.mulVec, dotProduct, ha] using h
        · simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          by_cases hb : f b = c
          · rw [hoff a b (hb ▸ ha), zero_mul]
          · rw [hvc b hb, mul_zero]
      have hinv := congrArg (A⁻¹ *ᵥ ·) hAv
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hinv
      exact hv_ne hinv
    let B : Matrix α α ℝ := Matrix.of fun a b ↦ if f a = f b then (Ac (f a))⁻¹ a b else 0
    have hAB : A * B = 1 := by
      ext a b; rw [Matrix.mul_apply]
      by_cases hab : f a = f b
      · have hcongr : (∑ x : α, A a x * B x b) = ∑ x : α, Ac (f a) a x * (Ac (f a))⁻¹ x b :=
          Finset.sum_congr rfl fun x _ ↦ by
            by_cases hax : f a = f x
            · have hxb : f x = f b := hax.symm.trans hab
              have hB : B x b = (Ac (f a))⁻¹ x b := by
                simp only [B, Matrix.of_apply, hxb, ↓reduceIte, hax]
              have hAax : Ac (f a) a x = A a x := by simp [Ac]
              rw [hB, hAax]
            · have h0 : A a x = 0 := hoff a x hax
              simp [Ac, h0]
        have hmul := congrFun (congrFun (Matrix.mul_nonsing_inv (Ac (f a)) (hAc (f a))) a) b
        rw [Matrix.mul_apply] at hmul; exact hcongr.trans hmul
      · rw [Matrix.one_apply_ne (fun h : a = b ↦ hab (congrArg f h))]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hax : f a = f x
        · have hxb : f x ≠ f b := fun h ↦ hab (hax.trans h); simp [B, hxb]
        · rw [hoff a x hax, zero_mul]
    rw [Matrix.inv_eq_right_inv hAB]; simp [B, hij]
  · rw [Matrix.nonsing_inv_apply_not_isUnit _ hA]; rfl

/-- Zero off-diagonal prior output covariances imply zero off-diagonal posterior output covariances
for every OAI design `Dg`. -/
theorem multiOutputPosteriorCov_offDiag_eq_zero_of_uncoupled
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hunc : ∀ a b : (X × U) × Fin l, a.2 ≠ b.2 → kG a b = 0)
    (Dg : ι_g → (X × U) × Fin l) (x : X) (u : U) (x' : X) (u' : U) {q q' : Fin l}
    (hq : q ≠ q') :
    multiOutputPosteriorCov kG Dg x u x' u' q q' = 0 := by
  rw [multiOutputPosteriorCov_apply, hunc _ _ hq, zero_sub, neg_eq_zero]
  simp only [dotProduct, Matrix.mulVec, gpCrossCov_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hi : (Dg i).2 = q
  · refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun j _ ↦ ?_)
    by_cases hj : (Dg j).2 = q'
    · have hij : (Dg i).2 ≠ (Dg j).2 := by rw [hi, hj]; exact hq
      have hinv0 : (gpGramMatrix kG Dg)⁻¹ i j = 0 :=
        inv_eq_zero_of_fiber_offDiag_eq_zero (A := gpGramMatrix kG Dg) (f := fun r ↦ (Dg r).2)
          (fun r s hrs ↦ by rw [gpGramMatrix_apply]; exact hunc (Dg r) (Dg s) hrs) hij
      rw [hinv0, zero_mul]
    · rw [hunc _ _ hj, mul_zero]
  · rw [hunc _ _ hi, zero_mul]

/-- Under an uncoupled OAI kernel, `multiOutputPosteriorCov kG Dg x u x u` is diagonal. -/
theorem multiOutputPosteriorCov_eq_diagonal_of_uncoupled
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hunc : ∀ a b : (X × U) × Fin l, a.2 ≠ b.2 → kG a b = 0)
    (Dg : ι_g → (X × U) × Fin l) (x : X) (u : U) :
    multiOutputPosteriorCov kG Dg x u x u =
      Matrix.diagonal (fun q : Fin l ↦ multiOutputPosteriorCov kG Dg x u x u q q) := by
  ext q q'; by_cases h : q = q'
  · subst h; simp
  · rw [Matrix.diagonal_apply_ne _ h,
      multiOutputPosteriorCov_offDiag_eq_zero_of_uncoupled hunc Dg x u x u h]

/-- Under an uncoupled OAI kernel (`SMCS`), enriching constraint `p` leaves the posterior variance
of every other constraint `q ≠ p` unchanged. -/
theorem singleConstraint_diag_eq_of_uncoupled_of_ne
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    (hunc : ∀ a b : (X × U) × Fin l, a.2 ≠ b.2 → kG a b = 0)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xNew : X} {uNew : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xNew uNew xNew uNew p p)
    (xTarg : X) (u : U) {q : Fin l} (hq : q ≠ p) :
    multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xNew uNew p)
        xTarg u xTarg u q q =
      multiOutputPosteriorCov kG Dg xTarg u xTarg u q q := by
  rw [multiOutputPosteriorCov_singleConstraintEnrichedDesign_gen hkG hDg hs,
    multiOutputPosteriorCov_offDiag_eq_zero_of_uncoupled hunc Dg xTarg u xNew uNew hq]
  ring

/-- **Standard-normal CDF product formula for `SMCS` (`oneStepFeasProbSingle`)**. -/
theorem oneStepFeasProbSingle_eq_prod_of_uncoupled (mG : (X × U) × Fin l → ℝ)
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hunc : ∀ a b : (X × U) × Fin l, a.2 ≠ b.2 → kG a b = 0)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) (u : U)
    (hpos : ∀ q : Fin l, 0 < multiOutputPosteriorCov kG
      (singleConstraintEnrichedDesign Dg xNew uNew p) xTarg u xTarg u q q) :
    oneStepFeasProbSingle mG kG Dg yg xTarg xNew uNew p u =
      ∏ q : Fin l, cdf (gaussianReal 0 1)
        (-(multiOutputPosteriorMean mG kG Dg yg xTarg u).ofLp q /
          Real.sqrt (multiOutputPosteriorCov kG
            (singleConstraintEnrichedDesign Dg xNew uNew p) xTarg u xTarg u q q)) := by
  rw [oneStepFeasProbSingle_def, multiOutputPosteriorCov_eq_diagonal_of_uncoupled hunc
    (singleConstraintEnrichedDesign Dg xNew uNew p) xTarg u,
    mvnLowerOrthantCDF_diagonal_of_pos _ hpos]
  simp only [Matrix.diagonal_apply_eq]

/-! ### Feasibility Variance Reduction and Deterministic Dirac Specialization -/

section VarianceReductionAndDirac
variable [MeasurableSpace U]

/-- Nonnegativity of `oneStepFeasVarSingle`. -/
theorem oneStepFeasVarSingle_nonneg (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) :
    0 ≤ oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew uNew p := by
  rw [oneStepFeasVarSingle_def]; refine integral_nonneg fun u ↦ ?_
  rw [oneStepFeasProbSingle_def]
  have hb := mvnLowerOrthantCDF_mem_Icc (multiOutputPosteriorMean mG kG Dg yg xTarg u)
    (multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xNew uNew p) xTarg u xTarg u)
  exact mul_nonneg hb.1 (sub_nonneg.mpr hb.2)

/-- `μ`-a.e. zero cross-covariance with `(xNew, uNew, p)` yields zero `feasibilityVarReduction`. -/
theorem feasibilityVarReduction_eq_zero_of_crossCov_eq_zero (μ : Measure U)
    (mG : (X × U) × Fin l → ℝ) {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hkG : IsCovarianceKernel kG) {Dg : ι_g → (X × U) × Fin l}
    (hDg : (gpGramMatrix kG Dg).PosDef) (yg : ι_g → ℝ) (xTarg : X)
    {xNew : X} {uNew : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xNew uNew xNew uNew p p)
    (hzero : ∀ᵐ u ∂μ, ∀ q : Fin l, multiOutputPosteriorCov kG Dg xTarg u xNew uNew q p = 0) :
    feasibilityVarReduction μ mG kG Dg yg xTarg xNew uNew p = 0 := by
  rw [feasibilityVarReduction_def, currentFeasVar_def, oneStepFeasVarSingle_def, sub_eq_zero]
  refine integral_congr_ae ?_
  filter_upwards [hzero] with u hu
  have hcov : multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xNew uNew p)
      xTarg u xTarg u = multiOutputPosteriorCov kG Dg xTarg u xTarg u := by
    ext q q'
    rw [multiOutputPosteriorCov_singleConstraintEnrichedDesign_gen hkG hDg hs, hu q, zero_mul,
      zero_div, sub_zero]
  simp [oneStepFeasProbSingle_def, hcov]

/-- When `μ`-a.e. query `((xTarg, u), q)` already belongs to `Dg`, enriching at `(xNew, uNew, p)`
yields zero feasibility variance reduction. -/
theorem feasibilityVarReduction_eq_zero_of_self_design (μ : Measure U)
    (mG : (X × U) × Fin l → ℝ) {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hkG : IsCovarianceKernel kG) {Dg : ι_g → (X × U) × Fin l}
    (hDg : (gpGramMatrix kG Dg).PosDef) (yg : ι_g → ℝ) (xTarg : X)
    {xNew : X} {uNew : U} {p : Fin l}
    (hs : 0 < multiOutputPosteriorCov kG Dg xNew uNew xNew uNew p p)
    (hmem : ∀ᵐ u ∂μ, ∀ q : Fin l, ∃ i : ι_g, Dg i = ((xTarg, u), q)) :
    feasibilityVarReduction μ mG kG Dg yg xTarg xNew uNew p = 0 := by
  refine feasibilityVarReduction_eq_zero_of_crossCov_eq_zero μ mG hkG hDg yg xTarg hs ?_
  filter_upwards [hmem] with u hu q
  obtain ⟨i, hi⟩ := hu q; rw [multiOutputPosteriorCov_eq_gpPosteriorCov, ← hi]
  exact gpPosteriorCov_design_left hkG.symm hDg.isUnit i ((xNew, uNew), p)

/-- Minimizing `oneStepFeasVarSingle` (Eq. `\eqref{eq:minS2oat}`) is equivalent to maximizing
`feasibilityVarReduction` (lines 720–721). -/
theorem isMinOn_oneStepFeasVarSingle_iff_isMaxOn_feasibilityVarReduction (μ : Measure U)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X)
    (S : Set (U × Fin l)) (ugStar : U) (pStar : Fin l) :
    IsMinOn (fun up : U × Fin l ↦ oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew up.1 up.2)
        S (ugStar, pStar) ↔
      IsMaxOn (fun up : U × Fin l ↦ feasibilityVarReduction μ mG kG Dg yg xTarg xNew up.1 up.2)
        S (ugStar, pStar) := by
  simp only [IsMinOn, IsMaxOn, IsMinFilter, IsMaxFilter, Filter.eventually_principal,
    feasibilityVarReduction_def]
  exact forall₂_congr fun _ _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Finite-candidate attainment for `(ug^{t+1}, p^{t+1})` in Eq. `\eqref{eq:minS2oat}`. -/
theorem exists_isMinOn_oneStepFeasVarSingle [NeZero l] (μ : Measure U)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X)
    {candU : Finset U} (hU : candU.Nonempty) :
    ∃ ugNext ∈ candU, ∃ pNext : Fin l,
      IsMinOn (fun up : U × Fin l ↦ oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew up.1 up.2)
        ((candU : Set U) ×ˢ (Set.univ : Set (Fin l))) (ugNext, pNext) ∧
      IsMaxOn (fun up : U × Fin l ↦ feasibilityVarReduction μ mG kG Dg yg xTarg xNew up.1 up.2)
        ((candU : Set U) ×ˢ (Set.univ : Set (Fin l))) (ugNext, pNext) := by
  let S : Finset (U × Fin l) := candU ×ˢ Finset.univ
  let φ : U × Fin l → ℝ := fun up ↦ oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew up.1 up.2
  obtain ⟨⟨ugNext, pNext⟩, hmem, heq⟩ := S.exists_mem_eq_inf' (hU.product Finset.univ_nonempty) φ
  have hmin : IsMinOn φ ((candU : Set U) ×ˢ (Set.univ : Set (Fin l))) (ugNext, pNext) :=
    fun up hup ↦ heq ▸ S.inf'_le φ (Finset.mem_product.mpr ⟨hup.1, Finset.mem_univ up.2⟩)
  exact ⟨ugNext, (Finset.mem_product.mp hmem).1, pNext, hmin,
    (isMinOn_oneStepFeasVarSingle_iff_isMaxOn_feasibilityVarReduction μ mG kG Dg yg
      xTarg xNew _ ugNext pNext).mp hmin⟩

/-- **Deterministic Dirac specialization (Section 5.2, lines 739–742)**: under `Measure.dirac u₀`,
`oneStepFeasVarSingle` reduces directly to `p(u₀, p) * (1 - p(u₀, p))` without integration over `U`.
-/
theorem oneStepFeasVarSingle_dirac [MeasurableSingletonClass U] (u₀ : U)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (p : Fin l) :
    oneStepFeasVarSingle (Measure.dirac u₀) mG kG Dg yg xTarg xNew u₀ p =
      oneStepFeasProbSingle mG kG Dg yg xTarg xNew u₀ p u₀ *
        (1 - oneStepFeasProbSingle mG kG Dg yg xTarg xNew u₀ p u₀) := by
  rw [oneStepFeasVarSingle_def, integral_dirac]
end VarianceReductionAndDirac
end OptimalConstraintSelection

/-! ### Section 6.1 & Appendix E: Unified Template and Four Algorithms (`REF`, `SMCS`, `MMCU`,
`MMCS`) -/

section AlgorithmsAndComparison

/-- Coupled OAI hypersphere constraint kernel used by `MMCU` and `MMCS`. -/
noncomputable def coupledOAIKernel {X U : Type*} {l : ℕ} (kXU : (X × U) → (X × U) → ℝ)
    (σ : ℝ) (θ : Fin l → Fin l → ℝ) : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ :=
  oaiHypersphereKernel kXU σ θ

theorem coupledOAIKernel_def {X U : Type*} {l : ℕ} (kXU : (X × U) → (X × U) → ℝ)
    (σ : ℝ) (θ : Fin l → Fin l → ℝ) :
    coupledOAIKernel kXU σ θ = oaiHypersphereKernel kXU σ θ := by rfl

@[simp, grind =] theorem coupledOAIKernel_apply {X U : Type*} {l : ℕ}
    (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ) (θ : Fin l → Fin l → ℝ) (a b : (X × U) × Fin l) :
    coupledOAIKernel kXU σ θ a b = kXU a.1 b.1 * hypersphereKernelMatrix σ θ a.2 b.2 := by
  rw [coupledOAIKernel_def, oaiHypersphereKernel_apply]

/-- `coupledOAIKernel` is a covariance kernel whenever `kXU` is. -/
theorem isCovarianceKernel_coupledOAIKernel {X U : Type*} {l : ℕ}
    {kXU : (X × U) → (X × U) → ℝ} (hkXU : IsCovarianceKernel kXU) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) : IsCovarianceKernel (coupledOAIKernel kXU σ θ) :=
  isCovarianceKernel_oaiHypersphereKernel hkXU σ θ

/-- Uncoupled block-diagonal OAI constraint kernel used by `REF` and `SMCS`. -/
def uncoupledOAIKernel {X U : Type*} {l : ℕ}
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) :
    ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ :=
  fun a b ↦ if a.2 = b.2 then kPerConstraint a.2 a.1 b.1 else 0

theorem uncoupledOAIKernel_def {X U : Type*} {l : ℕ}
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) :
    uncoupledOAIKernel kPerConstraint =
      fun a b ↦ if a.2 = b.2 then kPerConstraint a.2 a.1 b.1 else 0 := by rfl

@[simp, grind =] theorem uncoupledOAIKernel_apply_same {X U : Type*} {l : ℕ}
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) (xu xu' : X × U) (p : Fin l) :
    uncoupledOAIKernel kPerConstraint (xu, p) (xu', p) = kPerConstraint p xu xu' := by
  simp [uncoupledOAIKernel_def]

/-- Off-diagonal output covariances of `uncoupledOAIKernel` vanish identically. -/
theorem uncoupledOAIKernel_apply_of_ne {X U : Type*} {l : ℕ}
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) {a b : (X × U) × Fin l} (h : a.2 ≠ b.2) :
    uncoupledOAIKernel kPerConstraint a b = 0 := by
  simp [uncoupledOAIKernel_def, h]

/-- `uncoupledOAIKernel` is a covariance kernel whenever each `kPerConstraint p` is. -/
theorem isCovarianceKernel_uncoupledOAIKernel {X U : Type*} {l : ℕ}
    {kPerConstraint : Fin l → (X × U) → (X × U) → ℝ}
    (hk : ∀ p : Fin l, IsCovarianceKernel (kPerConstraint p)) :
    IsCovarianceKernel (uncoupledOAIKernel kPerConstraint) := by
  let term : Fin l → ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ := fun p ↦
    tensorProductKernel (kPerConstraint p)
      (fun q q' : Fin l ↦ ⟪if q = p then (1 : ℝ) else 0, if q' = p then (1 : ℝ) else 0⟫)
  have hterm : ∀ p : Fin l, IsCovarianceKernel (term p) := fun p ↦
    (hk p).tensorProduct (isCovarianceKernel_inner fun q : Fin l ↦ if q = p then (1 : ℝ) else 0)
  have hsum : ∀ s : Finset (Fin l), IsCovarianceKernel (fun a b ↦ ∑ p ∈ s, term p a b) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using isCovarianceKernel_zero
    | @insert p s hp ih =>
      have heq : (fun a b ↦ ∑ q ∈ insert p s, term q a b) =
          fun a b ↦ term p a b + ∑ q ∈ s, term q a b := by ext a b; exact Finset.sum_insert hp
      exact heq ▸ (hterm p).add ih
  have heq : uncoupledOAIKernel kPerConstraint = fun a b ↦ ∑ p : Fin l, term p a b := by
    ext a b; by_cases hab : a.2 = b.2
    · rw [Finset.sum_eq_single a.2]
      · simp [uncoupledOAIKernel_def, term, tensorProductKernel_apply, hab]
      · intro p _ hpa; simp [term, tensorProductKernel_apply, hpa.symm]
      · intro ha; exact (ha (Finset.mem_univ a.2)).elim
    · rw [uncoupledOAIKernel_apply_of_ne _ hab]; symm
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      by_cases hap : a.2 = p
      · have hbp : b.2 ≠ p := fun h ↦ hab (hap.trans h.symm)
        simp [term, tensorProductKernel_apply, hbp]
      · simp [term, tensorProductKernel_apply, hap]
  exact heq ▸ hsum Finset.univ

/-- Shared final surrogate predictor (`\arg\min_{x \in \mathrm{candX}} m_Z^{(t)}(x)` s.t.
`E[C^{(t)}(x)] ≤ 0`, matching Algorithm 1 line 828 and Algorithms 2–5 lines 1380, 1415, 1445,
1484). -/
noncomputable def predictedRobustCandidates {X U ι_f ι_g : Type*} [MeasurableSpace U]
    [Fintype ι_f] [DecidableEq ι_f] [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}
    (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (yf : ι_f → ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (candX : Finset X) : Finset X := by
  classical
  let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
  let feasX : Finset X := candX.filter (fun x ↦ expectedConstraintMargin μ α mG kG Dg yg x ≤ 0)
  exact if h : feasX.Nonempty then feasX.filter (fun x ↦ mZ x = feasX.inf' h mZ) else ∅

theorem predictedRobustCandidates_def {X U ι_f ι_g : Type*} [MeasurableSpace U]
    [Fintype ι_f] [DecidableEq ι_f] [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}
    (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (yf : ι_f → ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (candX : Finset X) :
    predictedRobustCandidates μ α mF kF Df yf mG kG Dg yg candX = by
      classical
      let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
      let feasX : Finset X := candX.filter (fun x ↦ expectedConstraintMargin μ α mG kG Dg yg x ≤ 0)
      exact if h : feasX.Nonempty then feasX.filter (fun x ↦ mZ x = feasX.inf' h mZ)
      else ∅ := by rfl

/-- Exact constrained-optimality characterization of `predictedRobustCandidates`. -/
theorem mem_predictedRobustCandidates_iff {X U ι_f ι_g : Type*} [MeasurableSpace U]
    [Fintype ι_f] [DecidableEq ι_f] [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}
    (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (yf : ι_f → ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (candX : Finset X) (x : X) :
    x ∈ predictedRobustCandidates μ α mF kF Df yf mG kG Dg yg candX ↔
      x ∈ candX ∧ expectedConstraintMargin μ α mG kG Dg yg x ≤ 0 ∧
        IsMinOn (integratedObjMean μ mF kF Df yf)
          {y ∈ (candX : Set X) | expectedConstraintMargin μ α mG kG Dg yg y ≤ 0} x := by
  classical
  let mZ : X → ℝ := integratedObjMean μ mF kF Df yf
  let cBar : X → ℝ := expectedConstraintMargin μ α mG kG Dg yg
  let feasX : Finset X := candX.filter (fun y ↦ cBar y ≤ 0)
  rw [predictedRobustCandidates_def]
  change x ∈ (if h : feasX.Nonempty then feasX.filter (fun y ↦ mZ y = feasX.inf' h mZ) else ∅) ↔ _
  by_cases hne : feasX.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hne)]
    constructor
    · intro hx
      obtain ⟨hx_feas, hx_eq⟩ := Finset.mem_filter.mp hx
      obtain ⟨hx_cand, hx_c⟩ := Finset.mem_filter.mp hx_feas
      refine ⟨hx_cand, hx_c, fun y ⟨hy_cand, hy_c⟩ ↦ ?_⟩
      change mZ x ≤ mZ y
      exact hx_eq ▸ feasX.inf'_le mZ (Finset.mem_filter.mpr ⟨hy_cand, hy_c⟩)
    · rintro ⟨hx_cand, hx_c, hmin⟩
      have hx_feas : x ∈ feasX := Finset.mem_filter.mpr ⟨hx_cand, hx_c⟩
      refine Finset.mem_filter.mpr ⟨hx_feas, le_antisymm ?_ (feasX.inf'_le mZ hx_feas)⟩
      obtain ⟨y, hy_feas, hy_eq⟩ := feasX.exists_mem_eq_inf' hne mZ
      obtain ⟨hy_cand, hy_c⟩ := Finset.mem_filter.mp hy_feas
      exact hy_eq ▸ hmin ⟨hy_cand, hy_c⟩
  · rw [dite_eq_right_of_eq_false (eq_false hne)]
    exact ⟨fun hx ↦ (Finset.notMem_empty x hx).elim,
      fun ⟨hx_cand, hx_c, _⟩ ↦ (hne ⟨x, Finset.mem_filter.mpr ⟨hx_cand, hx_c⟩⟩).elim⟩

private noncomputable def argmaxFinset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (φ : α → ℝ) : α :=
  (s.exists_mem_eq_sup' hs φ).choose

private noncomputable def argminFinset {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (φ : α → ℝ) : α :=
  (s.exists_mem_eq_inf' hs φ).choose

/-- Common-`u` state for `REF` (Algorithm 2) and `MMCU` (Algorithm 4) after `t` evaluations per
output. -/
structure CommonUStepState (X U : Type*) (l t : ℕ) where
  /-- Shared design `D^{(t)} : Fin t → X × U`. -/
  Df : Fin t → X × U
  /-- Objective observations `f^{(t)} : Fin t → ℝ`. -/
  yf : Fin t → ℝ
  /-- Isotopic constraint observations `g^{(t)} : Fin t × Fin l → ℝ`. -/
  yg : Fin t × Fin l → ℝ

/-- Isotopic OAI constraint design associated with a `CommonUStepState`. -/
def CommonUStepState.constraintDesign {X U : Type*} {l t : ℕ} (s : CommonUStepState X U l t) :
    Fin t × Fin l → (X × U) × Fin l :=
  isotopicDesign l s.Df

/-- Initial `CommonUStepState` on `D0 : Fin tInit → X × U`. -/
def CommonUStepState.init {X U : Type*} (l : ℕ) {tInit : ℕ} (f : X → U → ℝ)
    (g : Fin l → X → U → ℝ) (D0 : Fin tInit → X × U) : CommonUStepState X U l tInit :=
  ⟨D0, fun i ↦ f (D0 i).1 (D0 i).2, fun ip ↦ g ip.2 (D0 ip.1).1 (D0 ip.1).2⟩

/-- Constraint-selection state for `SMCS` (Algorithm 3) and `MMCS` (Algorithm 5) with `tf`
objective evaluations and `ng` OAI constraint evaluations. -/
structure ConstraintSelState (X U : Type*) (l tf ng : ℕ) where
  /-- Objective design `D_f^{(t)} : Fin tf → X × U`. -/
  Df : Fin tf → X × U
  /-- Objective observations `f^{(t)} : Fin tf → ℝ`. -/
  yf : Fin tf → ℝ
  /-- OAI constraint design `D_g^{(t)} : Fin ng → (X × U) × Fin l`. -/
  Dg : Fin ng → (X × U) × Fin l
  /-- Constraint observations `g^{(t)} : Fin ng → ℝ`. -/
  yg : Fin ng → ℝ

/-- Initial `ConstraintSelState` on `D0 : Fin tInit → X × U` (`tInit * l` OAI constraint points). -/
def ConstraintSelState.init {X U : Type*} (l : ℕ) {tInit : ℕ} (f : X → U → ℝ)
    (g : Fin l → X → U → ℝ) (D0 : Fin tInit → X × U) :
    ConstraintSelState X U l tInit (tInit * l) :=
  ⟨D0, fun i ↦ f (D0 i).1 (D0 i).2, fun k ↦ isotopicDesign l D0 (finProdFinEquiv.symm k),
    fun k ↦ let ip := finProdFinEquiv.symm k; g ip.2 (D0 ip.1).1 (D0 ip.1).2⟩

section StepDefs
variable {X U : Type*} [MeasurableSpace U] {l M : ℕ}
  (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
  (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U)

/-- Unified common-`u` BO iteration (Algorithm 1 common-`u` branch) for any OAI kernel `kG`,
evaluating the EFI feasibility probability via `posteriorTrajectoryFeasibleProb` on `uSample`
(Eq. `\eqref{eq:EFI3}` & Appendix C, lines 1260–1267). -/
noncomputable def commonUTemplateStep {t : ℕ}
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (s : CommonUStepState X U l t) : CommonUStepState X U l (t + 1) :=
  let Dg := s.constraintDesign
  let zMin := incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG Dg s.yg candX hX
  let pFeas := posteriorTrajectoryFeasibleProb α mG kG Dg s.yg uSample
  let xNext := argmaxFinset candX hX (expectedFeasibleImprovement μ zMin mF kF s.Df s.yf pFeas)
  let uNext := argminFinset candU hU
    (samplingProxySUR μ zMin mF kF s.Df s.yf mG kG Dg s.yg xNext xNext)
  { Df := Fin.snoc s.Df (xNext, uNext)
    yf := Fin.snoc s.yf (f xNext uNext)
    yg := fun ip ↦ Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ s.yg (i, ip.2)) (g ip.2 xNext uNext) ip.1 }

/-- Unified constraint-selection BO iteration (Algorithm 1 constraint-selection branch),
evaluating the EFI feasibility probability via `posteriorTrajectoryFeasibleProb` on `uSample`
(Eq. `\eqref{eq:EFI3}` & Appendix C, lines 1260–1267). -/
noncomputable def constraintSelTemplateStep [NeZero l] {tf ng : ℕ}
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (s : ConstraintSelState X U l tf ng) : ConstraintSelState X U l (tf + 1) (ng + 1) :=
  let zMin := incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.Dg s.yg candX hX
  let pFeas := posteriorTrajectoryFeasibleProb α mG kG s.Dg s.yg uSample
  let xNext := argmaxFinset candX hX (expectedFeasibleImprovement μ zMin mF kF s.Df s.yf pFeas)
  let ufNext := argminFinset candU hU (oneStepImprovementVarSUR μ zMin mF kF s.Df s.yf xNext xNext)
  let ugpNext := argminFinset (candU ×ˢ (Finset.univ : Finset (Fin l)))
    (hU.product Finset.univ_nonempty)
    (fun up : U × Fin l ↦ oneStepFeasVarSingle μ mG kG s.Dg s.yg xNext xNext up.1 up.2)
  { Df := Fin.snoc s.Df (xNext, ufNext)
    yf := Fin.snoc s.yf (f xNext ufNext)
    Dg := Fin.snoc s.Dg ((xNext, ugpNext.1), ugpNext.2)
    yg := Fin.snoc s.yg (g ugpNext.2 xNext ugpNext.1) }

/-- Single iteration of **REF** (Algorithm 2 ). -/
noncomputable def refStep {t : ℕ} (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ)
    (f : X → U → ℝ) (g : Fin l → X → U → ℝ) {candX : Finset X} (hX : candX.Nonempty)
    {candU : Finset U} (hU : candU.Nonempty) (s : CommonUStepState X U l t) :
    CommonUStepState X U l (t + 1) :=
  commonUTemplateStep μ α mF kF mG uSample (uncoupledOAIKernel kPerConstraint) f g hX hU s

/-- Single iteration of **MMCU** (Algorithm 4 ). -/
noncomputable def mmcuStep {t : ℕ} (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (s : CommonUStepState X U l t) : CommonUStepState X U l (t + 1) :=
  commonUTemplateStep μ α mF kF mG uSample (coupledOAIKernel kXU σ θ) f g hX hU s

/-- Single iteration of **SMCS** (Algorithm 3 ). -/
noncomputable def smcsStep [NeZero l] {tf ng : ℕ}
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (s : ConstraintSelState X U l tf ng) : ConstraintSelState X U l (tf + 1) (ng + 1) :=
  constraintSelTemplateStep μ α mF kF mG uSample (uncoupledOAIKernel kPerConstraint) f g hX hU s

/-- Single iteration of **MMCS** (Algorithm 5 ). -/
noncomputable def mmcsStep [NeZero l] {tf ng : ℕ} (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (s : ConstraintSelState X U l tf ng) : ConstraintSelState X U l (tf + 1) (ng + 1) :=
  constraintSelTemplateStep μ α mF kF mG uSample (coupledOAIKernel kXU σ θ) f g hX hU s

/-- `k`-step iterated execution of **REF**. -/
noncomputable def refRun {tInit : ℕ} (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ)
    (f : X → U → ℝ) (g : Fin l → X → U → ℝ) {candX : Finset X} (hX : candX.Nonempty)
    {candU : Finset U} (hU : candU.Nonempty) (D0 : Fin tInit → X × U) :
    (k : ℕ) → CommonUStepState X U l (tInit + k)
  | 0 => CommonUStepState.init l f g D0
  | k + 1 => refStep μ α mF kF mG uSample kPerConstraint f g hX hU
      (refRun kPerConstraint f g hX hU D0 k)

/-- `k`-step iterated execution of **MMCU**. -/
noncomputable def mmcuRun {tInit : ℕ} (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) : (k : ℕ) → CommonUStepState X U l (tInit + k)
  | 0 => CommonUStepState.init l f g D0
  | k + 1 => mmcuStep μ α mF kF mG uSample kXU σ θ f g hX hU
      (mmcuRun kXU σ θ f g hX hU D0 k)

/-- `k`-step iterated execution of **SMCS**. -/
noncomputable def smcsRun [NeZero l] {tInit : ℕ}
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) : (k : ℕ) → ConstraintSelState X U l (tInit + k) (tInit * l + k)
  | 0 => ConstraintSelState.init l f g D0
  | k + 1 => smcsStep μ α mF kF mG uSample kPerConstraint f g hX hU
      (smcsRun kPerConstraint f g hX hU D0 k)

/-- `k`-step iterated execution of **MMCS**. -/
noncomputable def mmcsRun [NeZero l] {tInit : ℕ} (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) : (k : ℕ) → ConstraintSelState X U l (tInit + k) (tInit * l + k)
  | 0 => ConstraintSelState.init l f g D0
  | k + 1 => mmcsStep μ α mF kF mG uSample kXU σ θ f g hX hU
      (mmcsRun kXU σ θ f g hX hU D0 k)
end StepDefs

/-- Per-constraint evaluation count in an OAI design `Dg : ι → (X × U) × Fin l`. -/
def constraintEvalCount {X U ι : Type*} [Fintype ι] {l : ℕ} (Dg : ι → (X × U) × Fin l)
    (p : Fin l) : ℕ :=
  (Finset.univ.filter fun i : ι ↦ (Dg i).2 = p).card

theorem constraintEvalCount_def {X U ι : Type*} [Fintype ι] {l : ℕ} (Dg : ι → (X × U) × Fin l)
    (p : Fin l) :
    constraintEvalCount Dg p = (Finset.univ.filter fun i : ι ↦ (Dg i).2 = p).card := by rfl

/-- Sum of per-constraint evaluation counts equals the total OAI design cardinality. -/
theorem sum_constraintEvalCount {X U ι : Type*} [Fintype ι] {l : ℕ} (Dg : ι → (X × U) × Fin l) :
    ∑ p : Fin l, constraintEvalCount Dg p = Fintype.card ι := by
  simp only [constraintEvalCount_def]
  exact (Finset.card_eq_sum_card_fiberwise
    (f := fun i : ι ↦ (Dg i).2) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Every constraint `p : Fin l` is evaluated `t` times in an isotopic design (`REF` and `MMCU`). -/
theorem constraintEvalCount_isotopicDesign {X U : Type*} {l t : ℕ} (Df : Fin t → X × U)
    (p : Fin l) : constraintEvalCount (isotopicDesign l Df) p = t := by
  rw [constraintEvalCount_def]
  have heq : (Finset.univ.filter fun ip : Fin t × Fin l ↦ (isotopicDesign l Df ip).2 = p) =
      Finset.univ ×ˢ ({p} : Finset (Fin l)) := by ext ⟨i, q⟩; simp [eq_comm]
  rw [heq, Finset.card_product, Finset.card_fin, Finset.card_singleton, mul_one]

/-- **Equal per-constraint call share `1 / l` for `REF` and `MMCU` (Section 7.2, line 930)**. -/
theorem constraintEvalProportion_isotopicDesign {X U : Type*} {l t : ℕ} (ht : 0 < t) (hl : 0 < l)
    (Df : Fin t → X × U) (p : Fin l) :
    (constraintEvalCount (isotopicDesign l Df) p : ℝ) /
      (Fintype.card (Fin t × Fin l) : ℝ) = 1 / (l : ℝ) := by
  rw [constraintEvalCount_isotopicDesign, card_isotopicDesign, Fintype.card_fin, Nat.cast_mul]
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hl0 : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hl.ne'
  field_simp

/-- After `k` steps of `REF`, every constraint `p : Fin l` has been evaluated `tInit + k` times. -/
theorem constraintEvalCount_refRun {X U : Type*} [MeasurableSpace U] {l M tInit : ℕ}
    (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U)
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) (k : ℕ) (p : Fin l) :
    constraintEvalCount
      (refRun μ α mF kF mG uSample kPerConstraint f g hX hU D0 k).constraintDesign p = tInit + k :=
  constraintEvalCount_isotopicDesign _ p

/-- After `k` steps of `MMCU`, every constraint `p : Fin l` has been evaluated `tInit + k` times. -/
theorem constraintEvalCount_mmcuRun {X U : Type*} [MeasurableSpace U] {l M tInit : ℕ}
    (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U) (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) (k : ℕ) (p : Fin l) :
    constraintEvalCount
      (mmcuRun μ α mF kF mG uSample kXU σ θ f g hX hU D0 k).constraintDesign p = tInit + k :=
  constraintEvalCount_isotopicDesign _ p

/-- After `k` steps of `SMCS`, total OAI constraint evaluations equal `tInit * l + k`. -/
theorem sum_constraintEvalCount_smcsRun {X U : Type*} [MeasurableSpace U] {l M tInit : ℕ}
    [NeZero l] (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U)
    (kPerConstraint : Fin l → (X × U) → (X × U) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) (k : ℕ) :
    ∑ p : Fin l, constraintEvalCount
      (smcsRun μ α mF kF mG uSample kPerConstraint f g hX hU D0 k).Dg p = tInit * l + k := by
  rw [sum_constraintEvalCount, Fintype.card_fin]

/-- After `k` steps of `MMCS`, total OAI constraint evaluations equal `tInit * l + k`. -/
theorem sum_constraintEvalCount_mmcsRun {X U : Type*} [MeasurableSpace U] {l M tInit : ℕ}
    [NeZero l] (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U) (kXU : (X × U) → (X × U) → ℝ) (σ : ℝ)
    (θ : Fin l → Fin l → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) (k : ℕ) :
    ∑ p : Fin l, constraintEvalCount
      (mmcsRun μ α mF kF mG uSample kXU σ θ f g hX hU D0 k).Dg p = tInit * l + k := by
  rw [sum_constraintEvalCount, Fintype.card_fin]

/-- **Strict constraint Gram-matrix dimension saving of `SMCS`/`MMCS` over `REF`/`MMCU`
(Section 5.2, line 682)**: `tInit * l + k < (tInit + k) * l` whenever `2 ≤ l` and `1 ≤ k`. -/
theorem constraintSel_gram_dim_lt_isotopic (tInit l k : ℕ) (hl : 2 ≤ l) (hk : 1 ≤ k) :
    tInit * l + k < (tInit + k) * l := by nlinarith

/-- At `σ = 1` and `θ = fun _ _ ↦ π / 2`, `coupledOAIKernel` coincides with `uncoupledOAIKernel`
(Section 4.2 line 494 & Section 6.1 line 756). -/
theorem oaiHypersphereKernel_pi_div_two_eq_uncoupled {X U : Type*} {l : ℕ}
    (kXU : (X × U) → (X × U) → ℝ) :
    coupledOAIKernel kXU 1 (fun _ _ : Fin l ↦ Real.pi / 2) =
      uncoupledOAIKernel (fun _ : Fin l ↦ kXU) := by
  let θ : Fin l → Fin l → ℝ := fun _ _ ↦ Real.pi / 2
  have hcoord : ∀ i k : Fin l, hypersphereCoord θ i k = if i = k then 1 else 0 := fun i k ↦ by
    rcases lt_trichotomy k.1 i.1 with hlt | heq | hgt
    · have hne : i ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
      simp only [hne, ↓reduceIte]
      rw [hypersphereCoord_of_lt hlt]
      simp [θ, Real.cos_pi_div_two]
    · have hik : i = k := Fin.ext heq.symm; subst hik
      simp only [↓reduceIte, hypersphereCoord_diag]
      exact Finset.prod_eq_one fun _ _ ↦ by simp [θ, Real.sin_pi_div_two]
    · have hne : i ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hgt
      simp only [hne, ↓reduceIte]
      exact hypersphereCoord_of_gt hgt
  ext a b
  rw [coupledOAIKernel_apply, uncoupledOAIKernel_def, hypersphereKernelMatrix_apply]
  change kXU a.1 b.1 * (1 ^ 2 * ∑ k : Fin l, hypersphereCoord θ a.2 k * hypersphereCoord θ b.2 k) =
    if a.2 = b.2 then kXU a.1 b.1 else 0
  simp_rw [hcoord, one_pow, one_mul]
  by_cases hab : a.2 = b.2
  · simp only [hab, ↓reduceIte]
    rw [Finset.sum_eq_single b.2]
    · simp
    · intro k _ hkb; simp [hkb.symm]
    · intro hb; exact (hb (Finset.mem_univ b.2)).elim
  · simp only [hab, ↓reduceIte]
    have hsum : (∑ k : Fin l, (if a.2 = k then (1 : ℝ) else 0) *
        (if b.2 = k then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        by_cases hak : a.2 = k
        · have hbk : b.2 ≠ k := fun h ↦ hab (hak.trans h.symm); simp [hbk]
        · simp [hak]
    rw [hsum, mul_zero]

/-- **Equivalence `MMCU = REF` ("SMCU", line 756)** at `σ = 1` and `θ = fun _ _ ↦ π / 2`. -/
theorem mmcu_eq_ref_of_identity_hypersphere {X U : Type*} [MeasurableSpace U] {l M t : ℕ}
    (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U) (kXU : (X × U) → (X × U) → ℝ)
    (f : X → U → ℝ) (g : Fin l → X → U → ℝ) {candX : Finset X} (hX : candX.Nonempty)
    {candU : Finset U} (hU : candU.Nonempty) (s : CommonUStepState X U l t) :
    mmcuStep μ α mF kF mG uSample kXU 1 (fun _ _ ↦ Real.pi / 2) f g hX hU s =
      refStep μ α mF kF mG uSample (fun _ ↦ kXU) f g hX hU s := by
  change commonUTemplateStep μ α mF kF mG uSample (coupledOAIKernel kXU 1 (fun _ _ ↦ Real.pi / 2))
      f g hX hU s =
    commonUTemplateStep μ α mF kF mG uSample (uncoupledOAIKernel (fun _ ↦ kXU)) f g hX hU s
  rw [oaiHypersphereKernel_pi_div_two_eq_uncoupled]

/-- **Equivalence `MMCS = SMCS`** at `σ = 1` and `θ = fun _ _ ↦ π / 2`. -/
theorem mmcs_eq_smcs_of_identity_hypersphere {X U : Type*} [MeasurableSpace U] {l M tf ng : ℕ}
    [NeZero l] (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U) (kXU : (X × U) → (X × U) → ℝ)
    (f : X → U → ℝ) (g : Fin l → X → U → ℝ) {candX : Finset X} (hX : candX.Nonempty)
    {candU : Finset U} (hU : candU.Nonempty) (s : ConstraintSelState X U l tf ng) :
    mmcsStep μ α mF kF mG uSample kXU 1 (fun _ _ ↦ Real.pi / 2) f g hX hU s =
      smcsStep μ α mF kF mG uSample (fun _ ↦ kXU) f g hX hU s := by
  change constraintSelTemplateStep μ α mF kF mG uSample
      (coupledOAIKernel kXU 1 (fun _ _ ↦ Real.pi / 2)) f g hX hU s =
    constraintSelTemplateStep μ α mF kF mG uSample (uncoupledOAIKernel (fun _ ↦ kXU)) f g hX hU s
  rw [oaiHypersphereKernel_pi_div_two_eq_uncoupled]

/-- **`k`-step equivalence `mmcuRun = refRun`** at `σ = 1` and `θ = fun _ _ ↦ π / 2`. -/
theorem mmcuRun_eq_refRun_of_identity_hypersphere {X U : Type*} [MeasurableSpace U]
    {l M tInit : ℕ} (μ : Measure U) (α : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U) (kXU : (X × U) → (X × U) → ℝ)
    (f : X → U → ℝ) (g : Fin l → X → U → ℝ) {candX : Finset X} (hX : candX.Nonempty)
    {candU : Finset U} (hU : candU.Nonempty) (D0 : Fin tInit → X × U) (k : ℕ) :
    mmcuRun μ α mF kF mG uSample kXU 1 (fun _ _ ↦ Real.pi / 2) f g hX hU D0 k =
      refRun μ α mF kF mG uSample (fun _ ↦ kXU) f g hX hU D0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mmcuRun, refRun, ih]
    exact mmcu_eq_ref_of_identity_hypersphere μ α mF kF mG uSample kXU f g hX hU _

/-- **`k`-step equivalence `mmcsRun = smcsRun`** at `σ = 1` and `θ = fun _ _ ↦ π / 2`. -/
theorem mmcsRun_eq_smcsRun_of_identity_hypersphere {X U : Type*} [MeasurableSpace U]
    {l M tInit : ℕ} [NeZero l] (μ : Measure U) (α : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U)
    (kXU : (X × U) → (X × U) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candX : Finset X} (hX : candX.Nonempty) {candU : Finset U} (hU : candU.Nonempty)
    (D0 : Fin tInit → X × U) (k : ℕ) :
    mmcsRun μ α mF kF mG uSample kXU 1 (fun _ _ ↦ Real.pi / 2) f g hX hU D0 k =
      smcsRun μ α mF kF mG uSample (fun _ ↦ kXU) f g hX hU D0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [mmcsRun, smcsRun, ih]
    exact mmcs_eq_smcs_of_identity_hypersphere μ α mF kF mG uSample kXU f g hX hU _

private lemma argmaxFinset_pair_eq_snd {α : Type*} [DecidableEq α] {x₁ x₂ : α}
    {φ : α → ℝ} (hlt : φ x₁ < φ x₂) :
    argmaxFinset ({x₁, x₂} : Finset α) (Finset.insert_nonempty x₁ {x₂}) φ = x₂ := by
  let s : Finset α := {x₁, x₂}
  have hs : s.Nonempty := Finset.insert_nonempty x₁ {x₂}
  have hmem : argmaxFinset s hs φ ∈ s := (s.exists_mem_eq_sup' hs φ).choose_spec.1
  have hsup : φ (argmaxFinset s hs φ) = s.sup' hs φ :=
    (s.exists_mem_eq_sup' hs φ).choose_spec.2.symm
  have hle : φ x₂ ≤ φ (argmaxFinset s hs φ) := by
    rw [hsup]
    exact Finset.le_sup' φ (Finset.mem_insert_of_mem (Finset.mem_singleton_self x₂))
  rcases Finset.mem_insert.mp hmem with h1 | h2
  · exfalso; rw [h1] at hle; linarith
  · exact Finset.mem_singleton.mp h2

/-- **Chance-constraint risk-threshold faithfulness for `commonUTemplateStep` (`REF`/`MMCU`)**:
when posterior constraint covariance vanishes at both candidates `x₁, x₂`, `x₁` violates the
`1 - α` empirical feasibility threshold (so `posteriorTrajectoryFeasibleProb = 0`, regardless of
how large its `EI` is), and `x₂` satisfies the `1 - α` threshold with strictly positive objective
`EI`, `commonUTemplateStep` selects the chance-feasible candidate `x₂`. -/
theorem commonUTemplateStep_selects_chance_feasible_zero_cov {X U : Type*} [DecidableEq X]
    [MeasurableSpace U] {l M t : ℕ} (μ : Measure U) (α : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candU : Finset U} (hU : candU.Nonempty) (s : CommonUStepState X U l t) (x₁ x₂ : X)
    (hcov₁ : posteriorTrajectoryCov kG s.constraintDesign uSample x₁ = 0)
    (hcov₂ : posteriorTrajectoryCov kG s.constraintDesign uSample x₂ = 0)
    (hinfeas₁ : ¬ by
        classical
        exact 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG s.constraintDesign s.yg x₁
            (uSample j)).ofLp p ≤ 0 then (1 : ℝ) else 0) ≤ 0)
    (hfeas₂ : by
        classical
        exact 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG s.constraintDesign s.yg x₂
            (uSample j)).ofLp p ≤ 0 then (1 : ℝ) else 0) ≤ 0)
    (hEI₂ : 0 < expectedImprovementObj μ
      (incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.constraintDesign s.yg
        {x₁, x₂} (Finset.insert_nonempty x₁ {x₂}))
      mF kF s.Df s.yf x₂) :
    ((commonUTemplateStep μ α mF kF mG uSample kG f g (Finset.insert_nonempty x₁ {x₂}) hU s).Df
      (Fin.last t)).1 = x₂ := by
  classical
  dsimp only [commonUTemplateStep]
  rw [Fin.snoc_last]
  have hp₁ : posteriorTrajectoryFeasibleProb α mG kG s.constraintDesign s.yg uSample x₁ = 0 := by
    rw [posteriorTrajectoryFeasibleProb_of_zero_cov _ _ _ _ _ _ _ hcov₁]
    exact ite_eq_right_iff.mpr fun h ↦ (hinfeas₁ h).elim
  have hp₂ : posteriorTrajectoryFeasibleProb α mG kG s.constraintDesign s.yg uSample x₂ = 1 := by
    rw [posteriorTrajectoryFeasibleProb_of_zero_cov _ _ _ _ _ _ _ hcov₂]
    exact ite_eq_left_iff.mpr fun h ↦ (h hfeas₂).elim
  have hlt : expectedFeasibleImprovement μ
      (incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.constraintDesign s.yg
        {x₁, x₂} (Finset.insert_nonempty x₁ {x₂}))
      mF kF s.Df s.yf (posteriorTrajectoryFeasibleProb α mG kG s.constraintDesign s.yg uSample) x₁ <
      expectedFeasibleImprovement μ
        (incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.constraintDesign s.yg
          {x₁, x₂} (Finset.insert_nonempty x₁ {x₂}))
        mF kF s.Df s.yf
        (posteriorTrajectoryFeasibleProb α mG kG s.constraintDesign s.yg uSample) x₂ := by
    rw [expectedFeasibleImprovement_def, expectedFeasibleImprovement_def, hp₁, hp₂, mul_zero,
      mul_one]
    exact hEI₂
  exact argmaxFinset_pair_eq_snd hlt

/-- **Chance-constraint risk-threshold faithfulness for `constraintSelTemplateStep`**
(`SMCS`/`MMCS`): when posterior constraint covariance vanishes at both candidates `x₁, x₂`, `x₁`
violates the `1 - α` empirical feasibility threshold, and `x₂` satisfies the `1 - α` threshold with
strictly positive objective `EI`, `constraintSelTemplateStep` selects the chance-feasible candidate
`x₂` for both the objective and the selected constraint evaluation. -/
theorem constraintSelTemplateStep_selects_chance_feasible_zero_cov {X U : Type*} [DecidableEq X]
    [MeasurableSpace U] {l M tf ng : ℕ} [NeZero l] (μ : Measure U) (α : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (mG : (X × U) × Fin l → ℝ) (uSample : Fin M → U)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (f : X → U → ℝ) (g : Fin l → X → U → ℝ)
    {candU : Finset U} (hU : candU.Nonempty) (s : ConstraintSelState X U l tf ng) (x₁ x₂ : X)
    (hcov₁ : posteriorTrajectoryCov kG s.Dg uSample x₁ = 0)
    (hcov₂ : posteriorTrajectoryCov kG s.Dg uSample x₂ = 0)
    (hinfeas₁ : ¬ by
        classical
        exact 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG s.Dg s.yg x₁
            (uSample j)).ofLp p ≤ 0 then (1 : ℝ) else 0) ≤ 0)
    (hfeas₂ : by
        classical
        exact 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG s.Dg s.yg x₂
            (uSample j)).ofLp p ≤ 0 then (1 : ℝ) else 0) ≤ 0)
    (hEI₂ : 0 < expectedImprovementObj μ
      (incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.Dg s.yg
        {x₁, x₂} (Finset.insert_nonempty x₁ {x₂}))
      mF kF s.Df s.yf x₂) :
    ((constraintSelTemplateStep μ α mF kF mG uSample kG f g (Finset.insert_nonempty x₁ {x₂}) hU
        s).Df (Fin.last tf)).1 = x₂ ∧
      (((constraintSelTemplateStep μ α mF kF mG uSample kG f g (Finset.insert_nonempty x₁ {x₂}) hU
        s).Dg (Fin.last ng)).1).1 = x₂ := by
  classical
  dsimp only [constraintSelTemplateStep]
  rw [Fin.snoc_last, Fin.snoc_last]
  have hp₁ : posteriorTrajectoryFeasibleProb α mG kG s.Dg s.yg uSample x₁ = 0 := by
    rw [posteriorTrajectoryFeasibleProb_of_zero_cov _ _ _ _ _ _ _ hcov₁]
    exact ite_eq_right_iff.mpr fun h ↦ (hinfeas₁ h).elim
  have hp₂ : posteriorTrajectoryFeasibleProb α mG kG s.Dg s.yg uSample x₂ = 1 := by
    rw [posteriorTrajectoryFeasibleProb_of_zero_cov _ _ _ _ _ _ _ hcov₂]
    exact ite_eq_left_iff.mpr fun h ↦ (h hfeas₂).elim
  have hlt : expectedFeasibleImprovement μ
      (incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.Dg s.yg
        {x₁, x₂} (Finset.insert_nonempty x₁ {x₂}))
      mF kF s.Df s.yf (posteriorTrajectoryFeasibleProb α mG kG s.Dg s.yg uSample) x₁ <
      expectedFeasibleImprovement μ
        (incumbentFeasibleTarget μ α mF kF s.Df s.yf mG kG s.Dg s.yg
          {x₁, x₂} (Finset.insert_nonempty x₁ {x₂}))
        mF kF s.Df s.yf (posteriorTrajectoryFeasibleProb α mG kG s.Dg s.yg uSample) x₂ := by
    rw [expectedFeasibleImprovement_def, expectedFeasibleImprovement_def, hp₁, hp₂, mul_zero,
      mul_one]
    exact hEI₂
  exact ⟨argmaxFinset_pair_eq_snd hlt, argmaxFinset_pair_eq_snd hlt⟩

end AlgorithmsAndComparison

/-! ### Isotopic Kronecker Posterior Factorization and 2D Analytical Test-Case Non-Vacuity -/

section Analytic2DJointNonVacuity

/-- **Kronecker posterior covariance factorization on isotopic designs**: for separable
`tensorProductKernel kXU kP` with invertible `gpGramMatrix kXU D` and symmetric invertible
`Matrix.of kP`, `multiOutputPosteriorCov` on `isotopicDesign l D` factors as
`gpPosteriorCov kXU D 0 (x, u) (x', u') * kP q q'`. -/
theorem multiOutputPosteriorCov_isotopicDesign_tensorProduct {X U t : Type*} [Fintype t]
    [DecidableEq t] {l : ℕ} {kXU : (X × U) → (X × U) → ℝ} {kP : Fin l → Fin l → ℝ}
    {D : t → X × U} (hXU : IsUnit (gpGramMatrix kXU D).det) (hPsymm : ∀ p q, kP p q = kP q p)
    (hP : IsUnit (Matrix.of kP).det) (x : X) (u : U) (x' : X) (u' : U) (q q' : Fin l) :
    multiOutputPosteriorCov (tensorProductKernel kXU kP) (isotopicDesign l D) x u x' u' q q' =
      gpPosteriorCov kXU D 0 (x, u) (x', u') * kP q q' := by
  set A : Matrix t t ℝ := gpGramMatrix kXU D
  set B : Matrix (Fin l) (Fin l) ℝ := Matrix.of kP
  have hKronInv : (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_nonsing_inv A hXU, Matrix.mul_nonsing_inv B hP,
      Matrix.one_kronecker_one]
  have hBfactor : (∑ r : Fin l, kP r q * ∑ s : Fin l, B⁻¹ r s * kP s q') = kP q q' := by
    have hinvB := Matrix.nonsing_inv_mul B hP
    have hsum_s : ∀ r : Fin l, (∑ s : Fin l, B⁻¹ r s * kP s q') = if r = q' then 1 else 0 :=
      fun r ↦ by
        have hr := congrFun (congrFun hinvB r) q'
        rw [Matrix.mul_apply, Matrix.one_apply] at hr
        exact hr
    simp_rw [hsum_s]; simp [hPsymm]
  rw [multiOutputPosteriorCov_apply, gpPosteriorCov_zero_apply, gpGramMatrix_isotopicDesign_oai]
  change kXU (x, u) (x', u') * kP q q' -
      gpCrossCov (tensorProductKernel kXU kP) (isotopicDesign l D) ((x, u), q) ⬝ᵥ
        ((A ⊗ₖ B)⁻¹ *ᵥ
          gpCrossCov (tensorProductKernel kXU kP) (isotopicDesign l D) ((x', u'), q')) =
    (kXU (x, u) (x', u') - gpCrossCov kXU D (x, u) ⬝ᵥ (A⁻¹ *ᵥ gpCrossCov kXU D (x', u'))) *
      kP q q'
  rw [hKronInv]
  have hquad : gpCrossCov (tensorProductKernel kXU kP) (isotopicDesign l D) ((x, u), q) ⬝ᵥ
      ((A⁻¹ ⊗ₖ B⁻¹) *ᵥ
        gpCrossCov (tensorProductKernel kXU kP) (isotopicDesign l D) ((x', u'), q')) =
      (gpCrossCov kXU D (x, u) ⬝ᵥ (A⁻¹ *ᵥ gpCrossCov kXU D (x', u'))) *
        (∑ r : Fin l, kP r q * ∑ s : Fin l, B⁻¹ r s * kP s q') := by
    simp only [dotProduct, Matrix.mulVec, gpCrossCov_apply, isotopicDesign_apply,
      tensorProductKernel_apply, Matrix.kroneckerMap_apply]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hinner : (∑ j : t, ∑ s : Fin l,
        (A⁻¹ i j * B⁻¹ r s) * (kXU (D j) (x', u') * kP s q')) =
        (∑ j : t, A⁻¹ i j * kXU (D j) (x', u')) * (∑ s : Fin l, B⁻¹ r s * kP s q') := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hinner]; ring
  rw [hquad, hBfactor]; ring

/-- Non-degenerate inhomogeneous linear kernel `1 + x * x' + u * u'` on `ℝ × ℝ`. -/
def analytic2dLinearKernel (a b : ℝ × ℝ) : ℝ := 1 + a.1 * b.1 + a.2 * b.2

theorem analytic2dLinearKernel_def :
    analytic2dLinearKernel = fun a b : ℝ × ℝ ↦ 1 + a.1 * b.1 + a.2 * b.2 := by rfl

@[simp, grind =] theorem analytic2dLinearKernel_apply (a b : ℝ × ℝ) :
    analytic2dLinearKernel a b = 1 + a.1 * b.1 + a.2 * b.2 := by rfl

/-- Two-point initial design `![(20, 10), (28, 50)]` spanning infeasible (`x = 20`) and feasible
(`x = 28`) points of the 2-dimensional analytical test case. -/
def analytic2dInitDesign : Fin 2 → ℝ × ℝ := ![(20, 10), (28, 50)]

/-- Negatively correlated hypersphere angles `θ = fun _ _ ↦ 2 * π / 3` on `Fin 2` (Section 7.2,
lines 898–900). -/
noncomputable def analytic2dNegCorrAngles : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2 * Real.pi / 3

theorem analytic2dNegCorrAngles_def :
    analytic2dNegCorrAngles = fun _ _ : Fin 2 ↦ 2 * Real.pi / 3 := by rfl

private lemma isCovarianceKernel_analytic2dLinearKernel :
    IsCovarianceKernel analytic2dLinearKernel := by
  let φ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun a ↦ WithLp.toLp 2 ![1, a.1, a.2]
  have heq : analytic2dLinearKernel = fun a b ↦ ⟪φ a, φ b⟫ := by
    ext a b; rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [φ]; ring
  exact heq ▸ isCovarianceKernel_inner φ

private lemma posDef_gpGramMatrix_analytic2dInitDesign :
    (gpGramMatrix analytic2dLinearKernel analytic2dInitDesign).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (gpGramMatrix_isHermitian isCovarianceKernel_analytic2dLinearKernel.symm _) fun v hv ↦ ?_
  have hexpand : star v ⬝ᵥ
      (gpGramMatrix analytic2dLinearKernel analytic2dInitDesign *ᵥ v) =
      501 * v 0 ^ 2 + 2122 * v 0 * v 1 + 3285 * v 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, analytic2dInitDesign]; ring
  rw [hexpand]
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hv1]; linarith [sq_pos_of_ne_zero hv0]
  · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg (501 * v 0 + 1061 * v 1)]

private lemma gpPosteriorCov_analytic2d_pos :
    0 < gpPosteriorCov analytic2dLinearKernel analytic2dInitDesign 0 (25, 30) (25, 30) := by
  let G := gpGramMatrix analytic2dLinearKernel analytic2dInitDesign
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![3285 / 520064, -1061 / 520064], ![-1061 / 520064, 501 / 520064]]
  have hGB : G * B = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [G, B, Matrix.mul_apply, Fin.sum_univ_two, analytic2dInitDesign] <;> norm_num
  have hval : gpPosteriorCov analytic2dLinearKernel analytic2dInitDesign 0 (25, 30) (25, 30) =
      25 / 8126 := by
    rw [gpPosteriorCov_zero_apply]
    change analytic2dLinearKernel (25, 30) (25, 30) -
      gpCrossCov analytic2dLinearKernel analytic2dInitDesign (25, 30) ⬝ᵥ
        (G⁻¹ *ᵥ gpCrossCov analytic2dLinearKernel analytic2dInitDesign (25, 30)) = 25 / 8126
    rw [Matrix.inv_eq_right_inv hGB]
    simp [B, dotProduct, Matrix.mulVec, Fin.sum_univ_two, analytic2dInitDesign]; norm_num
  rw [hval]; norm_num

/-- **Intended-domain joint non-vacuity for `MMCS` on the 2-dimensional analytical test case
(`X = ℝ`, `U = ℝ`, `l = 2`, `μ = Uniform(0, 100)`, Section 5.2 & Section 7.2)**: verifies jointly
that `μ` is a probability measure with negatively correlated constraints, the coupled OAI
hypersphere kernel with `θ = 2π / 3` is valid with negative cross-output covariance, the initial
`4 × 4` isotopic Gram matrix is positive definite, and enriching constraint `0` alone at `(25, 30)`
strictly reduces the posterior variance of **both** constraint `0` and constraint `1`. -/
theorem analytic2d_mmcs_joint_nonvacuity :
    let μ := TauCeti.Probability.uniformMeasure 0 100
    let kG := oaiHypersphereKernel analytic2dLinearKernel 1 analytic2dNegCorrAngles
    let Dg0 := isotopicDesign 2 analytic2dInitDesign
    IsProbabilityMeasure μ ∧
      cov[analytic2dConstraint 0 28, analytic2dConstraint 1 28; μ] < 0 ∧
      IsCovarianceKernel kG ∧
      kG ((28, 50), 0) ((28, 50), 1) < 0 ∧
      (gpGramMatrix kG Dg0).PosDef ∧
      (gpGramMatrix kG (singleConstraintEnrichedDesign Dg0 25 30 0)).PosDef ∧
      multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg0 25 30 0) 25 30 25 30 0 0 <
        multiOutputPosteriorCov kG Dg0 25 30 25 30 0 0 ∧
      multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg0 25 30 0) 25 30 25 30 1 1 <
        multiOutputPosteriorCov kG Dg0 25 30 25 30 1 1 := by
  dsimp only
  let μ := TauCeti.Probability.uniformMeasure 0 100
  let kG := oaiHypersphereKernel analytic2dLinearKernel 1 analytic2dNegCorrAngles
  let Dg0 := isotopicDesign 2 analytic2dInitDesign
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hkG : IsCovarianceKernel kG :=
    isCovarianceKernel_oaiHypersphereKernel isCovarianceKernel_analytic2dLinearKernel
      1 analytic2dNegCorrAngles
  have hkG_neg : kG ((28, 50), 0) ((28, 50), 1) < 0 := by
    change oaiHypersphereKernel analytic2dLinearKernel 1 analytic2dNegCorrAngles
      ((28, 50), 0) ((28, 50), 1) < 0
    rw [oaiHypersphereKernel_apply, ← hypersphereKernel_apply, analytic2dNegCorrAngles_def,
      hypersphereKernel_two_pi_div_three_offDiag, analytic2dLinearKernel_apply]
    norm_num
  have hXU_posDef : (gpGramMatrix analytic2dLinearKernel analytic2dInitDesign).PosDef :=
    posDef_gpGramMatrix_analytic2dInitDesign
  have hP_posDef : (hypersphereKernelMatrix 1 analytic2dNegCorrAngles).PosDef := by
    rw [analytic2dNegCorrAngles_def]; exact posDef_hypersphereKernelMatrix_two_pi_div_three
  have hDg0 : (gpGramMatrix kG Dg0).PosDef := by
    change (gpGramMatrix (oaiHypersphereKernel _ _ _) _).PosDef
    rw [oaiHypersphereKernel_def]
    exact posDef_gpGramMatrix_isotopicDesign_oai hXU_posDef hP_posDef
  have hFactor : ∀ q q' : Fin 2,
      multiOutputPosteriorCov kG Dg0 25 30 25 30 q q' =
        gpPosteriorCov analytic2dLinearKernel analytic2dInitDesign 0 (25, 30) (25, 30) *
          hypersphereKernel 1 analytic2dNegCorrAngles q q' := fun q q' ↦ by
    change multiOutputPosteriorCov (oaiHypersphereKernel _ _ _) _ _ _ _ _ _ _ = _
    rw [oaiHypersphereKernel_def]
    exact multiOutputPosteriorCov_isotopicDesign_tensorProduct
      ((Matrix.isUnit_iff_isUnit_det _).mp hXU_posDef.isUnit)
      (isCovarianceKernel_hypersphereKernel 1 analytic2dNegCorrAngles).symm
      ((Matrix.isUnit_iff_isUnit_det _).mp hP_posDef.isUnit) 25 30 25 30 q q'
  have hs0 : 0 < multiOutputPosteriorCov kG Dg0 25 30 25 30 0 0 := by
    rw [hFactor 0 0, hypersphereKernel_apply, hypersphereKernelMatrix_diag, one_pow, mul_one]
    exact gpPosteriorCov_analytic2d_pos
  have hcross10 : multiOutputPosteriorCov kG Dg0 25 30 25 30 1 0 ≠ 0 := by
    rw [hFactor 1 0, (isCovarianceKernel_hypersphereKernel 1 analytic2dNegCorrAngles).symm 1 0,
      analytic2dNegCorrAngles_def, hypersphereKernel_two_pi_div_three_offDiag]
    exact mul_ne_zero gpPosteriorCov_analytic2d_pos.ne' (by norm_num)
  refine ⟨hprob, cov_analytic2dConstraint_neg 28, hkG, hkG_neg, hDg0,
    (posDef_gpGramMatrix_singleConstraintEnrichedDesign hkG hDg0 25 30 0).mpr hs0,
    singleConstraint_diag_lt_of_crossCov_ne_zero hkG hDg0 hs0 hs0.ne',
    singleConstraint_diag_lt_of_crossCov_ne_zero hkG hDg0 hs0 hcross10⟩

end Analytic2DJointNonVacuity

end Papers.arxiv_2204_00527
