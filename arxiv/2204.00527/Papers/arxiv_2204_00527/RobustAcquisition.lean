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

public import Papers.arxiv_2204_00527.AcquisitionCriteria

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Independence.Integration

/-!
# Robust Bayesian Optimization Acquisition and One-Step-Ahead Variance Analysis

Formalization under standard Lean axioms of the Expected Feasible Improvement (EFI) acquisition
criterion, independence factorization, multi-output Kriging Believer block conditioning, one-step
Bernoulli feasibility indicator variance, unified sampling proxies, and the Appendix D improvement
variance and Law of Total Variance derivations in Pelamatti, Le Riche, Helbert, and
Blanchet-Scalliet, *Coupling and selecting constraints in Bayesian optimization under uncertainties*
(`arXiv:2204.00527v1`).

## Main declarations

- **Expected Feasible Improvement (`RobBayOpt`, Eqs. `\eqref{eq:EFI2}`–`\eqref{eq:EI}`)**:
  `objectiveImprovement_nonneg`, `feasibleImprovement_nonneg`, `integral_objectiveImprovement_eq`,
  `integral_feasibleImprovement_eq_efi`, `expectedImprovementObj_of_pos`,
  `expectedImprovementObj_nonneg`, `expectedImprovementObj_pos`,
  `expectedFeasibleImprovement_nonneg`, `expectedFeasibleImprovement_pos`,
  `expectedFeasibleImprovement_eq_zero_of_pFeas_eq_zero`,
  `expectedFeasibleImprovement_le_expectedImprovementObj`,
  `exists_isMaxOn_expectedFeasibleImprovement`, `efi_argmin_selects_infeasible_not_maximizer`.
- **Appendix D improvement variance and Law of Total Variance**:
  `appendixD_swapped_ei_ne_expectedImprovement`, `appendixD_swapped_ei_neg_witness`,
  `variance_objectiveImprovement_eq`, `improvementVariance_integratedObj_of_pos`,
  `integratedObjMean_singleObjEnrichedDesign`,
  `map_integratedObjMean_singleObjEnrichedDesign_gaussianReal`,
  `hasLaw_integratedObjMean_singleObjEnrichedDesign`, `oneStepObjStd_sq_add_predVar`,
  `oneStepObjStd_nonneg`, `oneStepImprovementVarSUR_nonneg`, `oneStepImprovementVarKB_nonneg`,
  `appendixD_two_term_sum_eq_step_t_variance`, `oneStepImprovementVarSUR_le_step_t_variance`,
  `oneStepImprovementVarSUR_lt_step_t_variance`,
  `oneStepImprovementVarSUR_strict_reduction_witness`.
- **Multi-output Kriging Believer block update and Bernoulli feasibility variance
  (`\eqref{MOUpdate}`, `\eqref{eq:uplus1}`, `\eqref{eq:proxy}`, lines 482–495)**:
  `posDef_gpGramMatrix_blockEnrichedDesign`, `multiOutputPosteriorMean_krigingBeliever_block`,
  `multiOutputPosteriorCov_blockEnrichedDesign_pair`, `multiOutputPosteriorCov_blockEnrichedDesign`,
  `posSemidef_sub_multiOutputPosteriorCov_blockEnrichedDesign`,
  `multiOutputPosteriorCov_blockEnrichedDesign_diag_le`, `variance_mvnLowerOrthant_indicator`,
  `integral_variance_oneStep_feasibility_indicator`, `oneStepFeasProbBlock_mem_Icc`,
  `integrable_oneStepFeasVarBlock_integrand`, `oneStepFeasVarBlock_nonneg`,
  `oneStepFeasVarBlock_mem_Icc`, `samplingProxySUR_nonneg`, `samplingProxyKB_nonneg`,
  `exists_isMinOn_samplingProxySUR`, `exists_isMinOn_samplingProxyKB`.

## Source correspondence

- `article.tex` Section 4.2 (,
  Eqs. `\eqref{eq:EFI2}`, `\eqref{eq:EFI3}`, `\eqref{eq:EI}`, `\eqref{eq:uplus1}`,
  `\eqref{eq:proxy}`, `\eqref{MOUpdate}`, lines 412–497): `feasibleImprovement_nonneg`,
  `integral_feasibleImprovement_eq_efi`, `expectedImprovementObj_of_pos`,
  `exists_isMaxOn_expectedFeasibleImprovement`, `posDef_gpGramMatrix_blockEnrichedDesign`,
  `multiOutputPosteriorMean_krigingBeliever_block`, `multiOutputPosteriorCov_blockEnrichedDesign`,
  `posSemidef_sub_multiOutputPosteriorCov_blockEnrichedDesign`,
  `variance_mvnLowerOrthant_indicator`, `integral_variance_oneStep_feasibility_indicator`,
  `oneStepFeasProbBlock_mem_Icc`, `oneStepFeasVarBlock_mem_Icc`, `samplingProxySUR_nonneg`,
  `samplingProxyKB_nonneg`, `exists_isMinOn_samplingProxySUR`, `exists_isMinOn_samplingProxyKB`.
- `article.tex` Appendix D (,
  Eq. `\eqref{SC}`, lines 1291–1337): `appendixD_swapped_ei_ne_expectedImprovement`,
  `appendixD_swapped_ei_neg_witness`, `variance_objectiveImprovement_eq`,
  `improvementVariance_integratedObj_of_pos`,
  `map_integratedObjMean_singleObjEnrichedDesign_gaussianReal`, `oneStepObjStd_sq_add_predVar`,
  `appendixD_two_term_sum_eq_step_t_variance`, `oneStepImprovementVarSUR_le_step_t_variance`,
  `oneStepImprovementVarSUR_lt_step_t_variance`.

## Formalization Notes

- **Section 4.2 Eqs. `\eqref{eq:EFI2}` and `\eqref{eq:EFI3}` (lines 422 and 427 of
  `arXiv:2204.00527v1`, and lines 811, 1369, 1399, 1434, 1467)**: While the prose states that
  $\mathbf{x}_{\mathrm{targ}}$ maximizes Expected Feasible Improvement (line 420), the displayed
  equations write $\arg\min_{\mathbf{x}}$. Because $\mathrm{EFI}^{(t)}(\mathbf{x}) \ge 0$ everywhere
  and vanishes at zero-feasibility points, $\arg\min$ selects zero-EFI infeasible candidates rather
  than maximizing feasible improvement, as witnessed on $[-1, 1]$ under $U \sim \mathrm{Uniform}(0,
  1)$ in `efi_argmin_selects_infeasible_not_maximizer`. Target selection is formalized via `IsMaxOn`
  in `exists_isMaxOn_expectedFeasibleImprovement`.
- **Appendix D (, line 1304 vs. Eq. `\eqref{eq:EI}`, line 431 of
  `arXiv:2204.00527v1`)**: Line 1304 writes $\mathrm{EI}^{(s)}(\mathbf{x})$ with the standard normal
  density $\phi$ and cumulative distribution function $\Phi$ interchanged relative to Eq.
  `\eqref{eq:EI}`. As witnessed in `appendixD_swapped_ei_ne_expectedImprovement` and
  `appendixD_swapped_ei_neg_witness`, the interchanged formula disagrees with `expectedImprovement`
  at $(z_{\min}, m, \sigma) = (0, 0, 1)$ ($1 / 2 \ne (2\pi)^{-1/2}$) and takes a strictly negative
  value at $(z_{\min}, m, \sigma) = (-2, 0, 1)$, whereas Eq. `\eqref{eq:EI}` matches
  `expectedImprovementObj_of_pos`.
- **Appendix D (, lines 1328–1331 of `arXiv:2204.00527v1`)**: Applying the
  Law of Total Variance across the unobserved evaluation $F(\tilde{\mathbf{x}}, \tilde{\mathbf{u}})$
  decomposes the marginal variance into
  $\mathbb{E}[\psi_{VI}(m_Z^{(t+1)}, \sigma_Z^{(t+1)})] + \mathrm{Var}[\psi_{EI}(m_Z^{(t+1)},
  \sigma_Z^{(t+1)})]$. By variance conservation (`oneStepObjStd_sq_add_predVar`), the full two-term
  sum equals the current step-$t$ variance $\psi_{VI}(m_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}),
  \sigma_Z^{(t)}(\mathbf{x}_{\mathrm{targ}}))$ independently of $(\tilde{\mathbf{x}},
  \tilde{\mathbf{u}})$ (`appendixD_two_term_sum_eq_step_t_variance`). The sample-dependent Stepwise
  Uncertainty Reduction (SUR) criterion is the first term `oneStepImprovementVarSUR`, which is
  strictly smaller than the step-$t$ variance whenever `0 < oneStepObjPredVar`
  (`oneStepImprovementVarSUR_lt_step_t_variance`).
-/

public section

open ProbabilityTheory MeasureTheory Matrix Set WithLp ChanceConstrained
open scoped ENNReal Matrix MatrixOrder NNReal

namespace Papers.arxiv_2204_00527

/-! ### Expected Feasible Improvement, Independence Factorization, and Target Selection -/

section ExpectedFeasibleImprovement

section RandomImprovement
variable {Ω X : Type*}

/-- Pointwise nonnegativity of random objective improvement
`I^{(t)}(ω, x) = max(zMin - Z(ω, x), 0)`. -/
theorem objectiveImprovement_nonneg (zMin : ℝ) (Z : Ω → X → ℝ) (ω : Ω) (x : X) :
    0 ≤ objectiveImprovement zMin Z ω x := by
  rw [objectiveImprovement_apply]; exact le_max_right _ _

/-- Pointwise nonnegativity of random Feasible Improvement `FI^{(t)}(ω, x) ≥ 0`. -/
theorem feasibleImprovement_nonneg (zMin : ℝ) (Z C : Ω → X → ℝ) (ω : Ω) (x : X) :
    0 ≤ feasibleImprovement zMin Z C ω x := by
  rw [feasibleImprovement_apply]
  exact mul_nonneg (le_max_right _ _) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)

end RandomImprovement

section EFIBasic
variable {Ω X U ι_f : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]
variable (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
  (Df : ι_f → X × U) (yf : ι_f → ℝ)

/-- Expectation of random objective improvement `I^{(t)}(ω, x)` under a Gaussian marginal law
`Z(·, x) ~ N(m_Z^{(t)}(x), σ_Z^{(t)}(x)^2)` equals `expectedImprovementObj`. -/
theorem integral_objectiveImprovement_eq [MeasurableSpace Ω] {P : Measure Ω}
    (Z : Ω → X → ℝ) (x : X)
    (hZ : HasLaw (fun ω ↦ Z ω x)
      (gaussianReal (integratedObjMean μ mF kF Df yf x)
        (Real.toNNReal (integratedObjVar μ kF Df x))) P)
    (hVar : 0 ≤ integratedObjVar μ kF Df x) :
    ∫ ω, objectiveImprovement zMin Z ω x ∂P = expectedImprovementObj μ zMin mF kF Df yf x := by
  have hmeas : Measurable (fun z : ℝ ↦ max (zMin - z) 0) :=
    (measurable_const.sub measurable_id).max measurable_const
  simp_rw [objectiveImprovement_apply]
  rw [← integral_map (f := fun z : ℝ ↦ max (zMin - z) 0) hZ.aemeasurable
      hmeas.aestronglyMeasurable,
    hZ.map_eq, integral_improvement_gaussianReal, Real.coe_toNNReal _ hVar,
    ← integratedObjStd_def, expectedImprovementObj_def]

/-- **EFI independence factorization (`\eqref{eq:EFI2}`–`\eqref{eq:EFI3}`)**: when the integrated
objective `Z(·, x)` and the constraint margin `C(·, x)` are independent under `P`, the constraint
event `{ω | C ω x ≤ 0}` is measurable, and `Z(·, x)` follows its integrated Gaussian posterior law
with nonnegative variance, `E[FI^{(t)}(x)] = EI^{(t)}(x) * P(C^{(t)}(x) ≤ 0)`. -/
theorem integral_feasibleImprovement_eq_efi [MeasurableSpace Ω] {P : Measure Ω}
    (Z C : Ω → X → ℝ) (x : X)
    (hIndep : IndepFun (fun ω ↦ Z ω x) (fun ω ↦ C ω x) P)
    (hMeasC : MeasurableSet {ω : Ω | C ω x ≤ 0})
    (hZ : HasLaw (fun ω ↦ Z ω x)
      (gaussianReal (integratedObjMean μ mF kF Df yf x)
        (Real.toNNReal (integratedObjVar μ kF Df x))) P)
    (hVar : 0 ≤ integratedObjVar μ kF Df x) :
    ∫ ω, feasibleImprovement zMin Z C ω x ∂P =
      expectedFeasibleImprovement μ zMin mF kF Df yf (fun x' ↦ P.real {ω | C ω x' ≤ 0}) x := by
  let φ : ℝ → ℝ := fun z ↦ max (zMin - z) 0
  let ψ : ℝ → ℝ := (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)
  have hφ : Measurable φ := (measurable_const.sub measurable_id).max measurable_const
  have hψ : Measurable ψ := measurable_const.indicator measurableSet_Iic
  have hind_comp : IndepFun (φ ∘ fun ω ↦ Z ω x) (ψ ∘ fun ω ↦ C ω x) P := hIndep.comp hφ hψ
  have hψ_eq : (ψ ∘ fun ω ↦ C ω x) = {ω' : Ω | C ω' x ≤ 0}.indicator (1 : Ω → ℝ) := by
    ext ω; by_cases h : C ω x ≤ 0 <;> simp [ψ, h]
  have hφ_eq : (φ ∘ fun ω ↦ Z ω x) = fun ω ↦ objectiveImprovement zMin Z ω x := by
    ext ω; simp [φ]
  have hfi_eq : (fun ω ↦ feasibleImprovement zMin Z C ω x) =
      ((φ ∘ fun ω ↦ Z ω x) * (ψ ∘ fun ω ↦ C ω x)) := by
    ext ω; rw [Pi.mul_apply, hψ_eq, feasibleImprovement_apply]; rfl
  have hφ_aesm : AEStronglyMeasurable (φ ∘ fun ω ↦ Z ω x) P :=
    (hφ.comp_aemeasurable hZ.aemeasurable).aestronglyMeasurable
  have hψ_aesm : AEStronglyMeasurable (ψ ∘ fun ω ↦ C ω x) P :=
    hψ_eq ▸ (measurable_const.indicator hMeasC).aestronglyMeasurable
  rw [hfi_eq, hind_comp.integral_mul_eq_mul_integral hφ_aesm hψ_aesm, hψ_eq,
    integral_indicator_one hMeasC, hφ_eq,
    integral_objectiveImprovement_eq μ zMin mF kF Df yf Z x hZ hVar,
    expectedFeasibleImprovement_def]

/-- Closed-form Expected Improvement formula (`\eqref{eq:EI}`, line 431) when the integrated
objective standard deviation `σ_Z^{(t)}(x)` is strictly positive. -/
theorem expectedImprovementObj_of_pos {x : X} (hs : 0 < integratedObjStd μ kF Df x) :
    expectedImprovementObj μ zMin mF kF Df yf x =
      (zMin - integratedObjMean μ mF kF Df yf x) *
        cdf (gaussianReal 0 1)
          ((zMin - integratedObjMean μ mF kF Df yf x) / integratedObjStd μ kF Df x) +
      integratedObjStd μ kF Df x *
        gaussianPDFReal 0 1
          ((zMin - integratedObjMean μ mF kF Df yf x) / integratedObjStd μ kF Df x) := by
  rw [expectedImprovementObj_def, expectedImprovement_of_pos hs, standardizedImprovement_def]

/-- Nonnegativity of `expectedImprovementObj` at every design point `x`. -/
theorem expectedImprovementObj_nonneg (x : X) :
    0 ≤ expectedImprovementObj μ zMin mF kF Df yf x := by
  rw [expectedImprovementObj_def]; exact expectedImprovement_nonneg _ _ _

/-- Strict positivity of `expectedImprovementObj` when `0 < integratedObjStd μ kF Df x`. -/
theorem expectedImprovementObj_pos {x : X} (hs : 0 < integratedObjStd μ kF Df x) :
    0 < expectedImprovementObj μ zMin mF kF Df yf x := by
  rw [expectedImprovementObj_def]; exact expectedImprovement_pos _ _ hs

/-- Nonnegativity of `expectedFeasibleImprovement` whenever `0 ≤ pFeas x`. -/
theorem expectedFeasibleImprovement_nonneg {pFeas : X → ℝ} {x : X} (hp : 0 ≤ pFeas x) :
    0 ≤ expectedFeasibleImprovement μ zMin mF kF Df yf pFeas x := by
  rw [expectedFeasibleImprovement_def]
  exact mul_nonneg (expectedImprovementObj_nonneg μ zMin mF kF Df yf x) hp

/-- Strict positivity of `expectedFeasibleImprovement` when `0 < integratedObjStd` and
`0 < pFeas x`. -/
theorem expectedFeasibleImprovement_pos {pFeas : X → ℝ} {x : X}
    (hs : 0 < integratedObjStd μ kF Df x) (hp : 0 < pFeas x) :
    0 < expectedFeasibleImprovement μ zMin mF kF Df yf pFeas x := by
  rw [expectedFeasibleImprovement_def]
  exact mul_pos (expectedImprovementObj_pos μ zMin mF kF Df yf hs) hp

/-- Vanishing of `expectedFeasibleImprovement` at any design point with zero feasibility
probability. -/
theorem expectedFeasibleImprovement_eq_zero_of_pFeas_eq_zero {pFeas : X → ℝ} {x : X}
    (hp : pFeas x = 0) : expectedFeasibleImprovement μ zMin mF kF Df yf pFeas x = 0 := by
  rw [expectedFeasibleImprovement_def, hp, mul_zero]

/-- `expectedFeasibleImprovement` is bounded above by unconstrained `expectedImprovementObj`
whenever `pFeas x ≤ 1`. -/
theorem expectedFeasibleImprovement_le_expectedImprovementObj {pFeas : X → ℝ} {x : X}
    (hp : pFeas x ≤ 1) :
    expectedFeasibleImprovement μ zMin mF kF Df yf pFeas x ≤
      expectedImprovementObj μ zMin mF kF Df yf x := by
  rw [expectedFeasibleImprovement_def]
  exact mul_le_of_le_one_right (expectedImprovementObj_nonneg μ zMin mF kF Df yf x) hp

/-- Existence of a target design point `xTarg ∈ candX` maximizing `expectedFeasibleImprovement`
over any nonempty finite candidate set `candX : Finset X` (repaired Eqs. `\eqref{eq:EFI2}`,
`\eqref{eq:EFI3}`). -/
theorem exists_isMaxOn_expectedFeasibleImprovement (pFeas : X → ℝ) {candX : Finset X}
    (hcand : candX.Nonempty) :
    ∃ xTarg ∈ candX,
      IsMaxOn (expectedFeasibleImprovement μ zMin mF kF Df yf pFeas) (candX : Set X) xTarg := by
  obtain ⟨xTarg, hx, hmax⟩ :=
    candX.exists_max_image (expectedFeasibleImprovement μ zMin mF kF Df yf pFeas) hcand
  exact ⟨xTarg, hx, isMaxOn_iff.mpr fun y hy ↦ hmax y hy⟩

end EFIBasic

private lemma isCovarianceKernel_const_one {T : Type*} :
    IsCovarianceKernel (fun _ _ : T ↦ (1 : ℝ)) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun _ _ ↦ by simp) fun v ↦ ?_
  have hsq : star v ⬝ᵥ ((Matrix.of fun _ _ : I ↦ (1 : ℝ)) *ᵥ v) = (∑ i : I, v i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, one_mul,
      ← Finset.sum_mul, sq]
  exact hsq ▸ sq_nonneg _

private lemma posDef_gpGramMatrix_fin_zero {T : Type*} (k : T → T → ℝ) :
    (gpGramMatrix k (Fin.elim0 : Fin 0 → T)).PosDef :=
  Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.IsHermitian.ext fun i ↦ Fin.elim0 i)
    fun v hv ↦ absurd (Subsingleton.elim v 0) hv

/-- **Counterexample to `\arg\min` in Eqs. `\eqref{eq:EFI2}` and `\eqref{eq:EFI3}`**: on the
compact interval `[-1, 1]` under continuous uncertainty `U ~ Uniform(0, 1)` with covariance kernel
`kF ≡ 1`, prior mean `mF(x, u) = x`, empty initial design `Fin.elim0`, target `zMin = 0`, and
chance-constraint `g_0(x, u) = x` at risk level `α = 1 / 20`, candidate `x = -1` is chance-feasible,
achieves strictly positive `EFI`, and globally maximizes `EFI` on `[-1, 1]`, whereas `x = 1` is
chance-infeasible (`jointFeasibilityProb = 0`), has `EFI = 0`, and globally minimizes `EFI` on
`[-1, 1]`. -/
theorem efi_argmin_selects_infeasible_not_maximizer :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let mF : ℝ × ℝ → ℝ := Prod.fst
    let kF : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ _ ↦ 1
    let Df : Fin 0 → ℝ × ℝ := Fin.elim0
    let yf : Fin 0 → ℝ := Fin.elim0
    let g : Fin 1 → ℝ → ℝ → ℝ := fun _ x _ ↦ x
    let pFeas : ℝ → ℝ := jointFeasibilityProb μ g
    let efi : ℝ → ℝ := expectedFeasibleImprovement μ 0 mF kF Df yf pFeas
    IsCovarianceKernel kF ∧ (gpGramMatrix kF Df).PosDef ∧
      IsMeasureJCCFeasible μ g (1 / 20) (-1) ∧ 0 < efi (-1) ∧
      IsMaxOn efi (Set.Icc (-1 : ℝ) 1) (-1) ∧ ¬ IsMinOn efi (Set.Icc (-1 : ℝ) 1) (-1) ∧
      ¬ IsMeasureJCCFeasible μ g (1 / 20) 1 ∧ efi 1 = 0 ∧
      IsMinOn efi (Set.Icc (-1 : ℝ) 1) 1 ∧ ¬ IsMaxOn efi (Set.Icc (-1 : ℝ) 1) 1 := by
  intro μ mF kF Df yf g pFeas efi
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hMean : ∀ x : ℝ, integratedObjMean μ mF kF Df yf x = x := fun x ↦ by
    rw [integratedObjMean_eq_integral]
    have hpt : (fun u : ℝ ↦ gpPosteriorMean mF kF Df 0 yf (x, u)) = fun _ ↦ x := by
      ext u; simp [mF, Df, yf]
    rw [hpt, integral_const, probReal_univ, one_smul]
  have hStd : ∀ x : ℝ, integratedObjStd μ kF Df x = 1 := fun x ↦ by
    rw [integratedObjStd_apply, integratedObjCov_eq_double_integral]
    have hpt : (fun u : ℝ ↦ ∫ u', gpPosteriorCov kF Df 0 (x, u) (x, u') ∂μ) = fun _ ↦ 1 := by
      ext u
      have hinner : (fun u' : ℝ ↦ gpPosteriorCov kF Df 0 (x, u) (x, u')) = fun _ ↦ 1 := by
        ext u'; simp [kF, Df]
      rw [hinner, integral_const, probReal_univ, one_smul]
    rw [hpt, integral_const, probReal_univ, one_smul, Real.sqrt_one]
  have hp_le : ∀ {x : ℝ}, x ≤ 0 → pFeas x = 1 := fun {x} hx ↦ by
    have hev : jointSatisfiedEvent g x = Set.univ := by ext u; simp [g, hx]
    dsimp only [pFeas]; rw [jointFeasibilityProb_apply, hev, probReal_univ]
  have hp_gt : ∀ {x : ℝ}, 0 < x → pFeas x = 0 := fun {x} hx ↦ by
    have hev : jointSatisfiedEvent g x = ∅ := by ext u; simp [g, not_le.mpr hx]
    dsimp only [pFeas]; rw [jointFeasibilityProb_apply, hev, measureReal_empty]
  have hefi_neg1_pos : 0 < efi (-1) :=
    expectedFeasibleImprovement_pos μ 0 mF kF Df yf
      (by rw [hStd]; exact zero_lt_one) (by rw [hp_le (by norm_num)]; exact zero_lt_one)
  have hefi_one_zero : efi 1 = 0 :=
    expectedFeasibleImprovement_eq_zero_of_pFeas_eq_zero μ 0 mF kF Df yf (hp_gt zero_lt_one)
  have hmax : IsMaxOn efi (Set.Icc (-1 : ℝ) 1) (-1) := by
    refine isMaxOn_iff.mpr fun x hx ↦ ?_
    by_cases hx0 : x ≤ 0
    · change expectedFeasibleImprovement μ 0 mF kF Df yf pFeas x ≤
        expectedFeasibleImprovement μ 0 mF kF Df yf pFeas (-1)
      rw [expectedFeasibleImprovement_apply, expectedFeasibleImprovement_apply,
        hp_le hx0, hp_le (by norm_num : (-1 : ℝ) ≤ 0), mul_one, mul_one,
        hMean x, hMean (-1), hStd x, hStd (-1)]
      exact expectedImprovement_anti_mean 0 1 hx.1
    · rw [show efi x = 0 from expectedFeasibleImprovement_eq_zero_of_pFeas_eq_zero μ 0 mF kF Df yf
        (hp_gt (not_le.mp hx0))]
      exact hefi_neg1_pos.le
  have hmin : IsMinOn efi (Set.Icc (-1 : ℝ) 1) 1 := by
    refine isMinOn_iff.mpr fun x _ ↦ ?_
    rw [hefi_one_zero]
    exact expectedFeasibleImprovement_nonneg μ 0 mF kF Df yf
      (by dsimp only [pFeas]; rw [jointFeasibilityProb_apply]; exact measureReal_nonneg)
  refine ⟨isCovarianceKernel_const_one, posDef_gpGramMatrix_fin_zero kF, ?_, hefi_neg1_pos,
    hmax, ?_, ?_, hefi_one_zero, hmin, ?_⟩
  · rw [isMeasureJCCFeasible_iff, ← jointFeasibilityProb_apply,
      show jointFeasibilityProb μ g (-1) = pFeas (-1) from rfl, hp_le (by norm_num)]
    norm_num
  · exact fun h ↦ by linarith [isMinOn_iff.mp h 1 (by norm_num)]
  · rw [isMeasureJCCFeasible_iff, ← jointFeasibilityProb_apply,
      show jointFeasibilityProb μ g 1 = pFeas 1 from rfl, hp_gt zero_lt_one]
    norm_num
  · exact fun h ↦ by linarith [isMaxOn_iff.mp h (-1) (by norm_num)]

end ExpectedFeasibleImprovement

/-! ### Appendix D: Improvement Variance, Predictive Mean Law, and Law of Total Variance -/

section AppendixDImprovementVariance

private def optionToSumUnit (ι : Type*) : Option ι ≃ ι ⊕ Unit where
  toFun | none => Sum.inr () | some i => Sum.inl i
  invFun | Sum.inl i => some i | Sum.inr () => none
  left_inv o := by cases o <;> rfl
  right_inv s := by rcases s with i | ⟨⟩ <;> rfl

private lemma submatrix_equiv_mulVec {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix β β ℝ) (v : β → ℝ) : (A.submatrix e e *ᵥ (v ∘ e)) = (A *ᵥ v) ∘ e := by
  ext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact e.sum_comp (fun j ↦ A (e i) j * v j)

private lemma dotProduct_comp_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (u w : β → ℝ) : (u ∘ e) ⬝ᵥ (w ∘ e) = u ⬝ᵥ w := by
  simp only [dotProduct, Function.comp_apply]; exact e.sum_comp (fun j ↦ u j * w j)

private lemma gpPosteriorMean_comp_equiv {T α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (m : T → ℝ) (k : T → T → ℝ) (D : β → T)
    (y : β → ℝ) (t : T) :
    gpPosteriorMean m k (D ∘ e) 0 (y ∘ e) t = gpPosteriorMean m k D 0 y t := by
  have hinv : (gpGramMatrix k (D ∘ e))⁻¹ = (gpGramMatrix k D)⁻¹.submatrix e e := by
    rw [show gpGramMatrix k (D ∘ e) = (gpGramMatrix k D).submatrix e e by
        ext i j; simp [gpGramMatrix_apply],
      Matrix.inv_submatrix_equiv]
  have hsub : ((y ∘ e) - fun i ↦ m ((D ∘ e) i)) = (y - fun j ↦ m (D j)) ∘ e := rfl
  have hcross : gpCrossCov k (D ∘ e) t = (gpCrossCov k D t) ∘ e := by
    ext i; simp [gpCrossCov_apply]
  rw [gpPosteriorMean_zero_apply, gpPosteriorMean_zero_apply, hinv, hsub, submatrix_equiv_mulVec,
    hcross, dotProduct_comp_equiv]

private lemma gpPosteriorCov_comp_equiv {T α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (e : α ≃ β) (k : T → T → ℝ) (D : β → T) (t t' : T) :
    gpPosteriorCov k (D ∘ e) 0 t t' = gpPosteriorCov k D 0 t t' := by
  have hinv : (gpGramMatrix k (D ∘ e))⁻¹ = (gpGramMatrix k D)⁻¹.submatrix e e := by
    rw [show gpGramMatrix k (D ∘ e) = (gpGramMatrix k D).submatrix e e by
        ext i j; simp [gpGramMatrix_apply],
      Matrix.inv_submatrix_equiv]
  have hcross1 : gpCrossCov k (D ∘ e) t = (gpCrossCov k D t) ∘ e := by
    ext i; simp [gpCrossCov_apply]
  have hcross2 : gpCrossCov k (D ∘ e) t' = (gpCrossCov k D t') ∘ e := by
    ext i; simp [gpCrossCov_apply]
  rw [gpPosteriorCov_zero_apply, gpPosteriorCov_zero_apply, hinv, hcross1, hcross2,
    submatrix_equiv_mulVec, dotProduct_comp_equiv]

private lemma singleObjEnrichedDesign_eq_comp {X U ι_f : Type*} (Df : ι_f → X × U)
    (xNew : X) (uNew : U) :
    singleObjEnrichedDesign Df xNew uNew =
      Sum.elim Df (fun _ : Unit ↦ (xNew, uNew)) ∘ optionToSumUnit ι_f := by
  funext o; cases o <;> simp [optionToSumUnit]

private lemma optionElim_obs_eq_comp {ι_f : Type*} (yf : ι_f → ℝ) (yNew : ℝ) :
    (fun o : Option ι_f ↦ Option.elim o yNew yf) =
      Sum.elim yf (fun _ : Unit ↦ yNew) ∘ optionToSumUnit ι_f := by
  funext o; cases o <;> rfl

/-- **Appendix D line 1304 swapped `φ`/`Φ` evaluation witness**: at `(zMin, m, s) = (0, 0, 1)`,
the literal formula `(zMin - m) * φ((zMin - m) / s) + s * Φ((zMin - m) / s)` equals `1 / 2`,
whereas `expectedImprovement 0 0 1 = (√(2π))⁻¹`, so the two expressions are unequal. -/
theorem appendixD_swapped_ei_ne_expectedImprovement :
    (((0 : ℝ) - 0) * gaussianPDFReal 0 1 (((0 : ℝ) - 0) / 1) +
        (1 : ℝ) * cdf (gaussianReal 0 1) (((0 : ℝ) - 0) / 1) = 1 / 2) ∧
      expectedImprovement 0 0 1 = (Real.sqrt (2 * Real.pi))⁻¹ ∧
      (((0 : ℝ) - 0) * gaussianPDFReal 0 1 (((0 : ℝ) - 0) / 1) +
        (1 : ℝ) * cdf (gaussianReal 0 1) (((0 : ℝ) - 0) / 1) ≠ expectedImprovement 0 0 1) := by
  have hcdf0 : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
    have h := gaussianProbImprovement_self 0 1
    rwa [gaussianProbImprovement_def, standardizedImprovement_self] at h
  have hval : ((0 : ℝ) - 0) * gaussianPDFReal 0 1 (((0 : ℝ) - 0) / 1) +
      (1 : ℝ) * cdf (gaussianReal 0 1) (((0 : ℝ) - 0) / 1) = 1 / 2 := by simp [hcdf0]
  have hei : expectedImprovement 0 0 1 = (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [expectedImprovement_eq_mul_unitExpectedImprovement zero_lt_one, one_mul,
      standardizedImprovement_self, unitExpectedImprovement_zero]
  refine ⟨hval, hei, ?_⟩
  rw [hval, hei]
  have h2lt : (2 : ℝ) < Real.sqrt (2 * Real.pi) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_three])
  exact ne_of_gt (one_div (2 : ℝ) ▸ inv_strictAnti₀ zero_lt_two h2lt)

/-- **Appendix D line 1304 negativity witness**: at `(zMin, m, s) = (-2, 0, 1)` with `s > 0`,
the swapped formula `(zMin - m) * φ((zMin - m) / s) + s * Φ((zMin - m) / s)` is strictly negative,
whereas `expectedImprovement (-2) 0 1` is strictly positive. -/
theorem appendixD_swapped_ei_neg_witness :
    0 < (1 : ℝ) ∧ 0 < expectedImprovement (-2) 0 1 ∧
      ((-2 : ℝ) - 0) * gaussianPDFReal 0 1 (((-2 : ℝ) - 0) / 1) +
        (1 : ℝ) * cdf (gaussianReal 0 1) (((-2 : ℝ) - 0) / 1) < 0 := by
  refine ⟨zero_lt_one, expectedImprovement_pos (-2) 0 zero_lt_one, ?_⟩
  have hunit : 0 < (-2 : ℝ) * cdf (gaussianReal 0 1) (-2) + gaussianPDFReal 0 1 (-2) := by
    simpa [unitExpectedImprovement_def] using unitExpectedImprovement_pos (-2)
  have hpdf : 0 < gaussianPDFReal 0 1 (-2) := gaussianPDFReal_pos 0 1 (-2) one_ne_zero
  have hsimp : ((-2 : ℝ) - 0) * gaussianPDFReal 0 1 (((-2 : ℝ) - 0) / 1) +
      (1 : ℝ) * cdf (gaussianReal 0 1) (((-2 : ℝ) - 0) / 1) =
      (-2 : ℝ) * gaussianPDFReal 0 1 (-2) + cdf (gaussianReal 0 1) (-2) := by ring_nf
  rw [hsimp]; linarith

section StepVarianceAndUpdates
variable {Ω X U ι_f : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]

/-- **Step-`s` improvement variance identity (Appendix D, lines 1310–1312)**: when `Z(·, x)` has
its Gaussian integrated posterior law with nonnegative variance, `Var(I^{(s)}(x))` equals
`improvementVariance zMin (m_Z^{(s)}(x)) (σ_Z^{(s)}(x))`. -/
theorem variance_objectiveImprovement_eq [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (yf : ι_f → ℝ) (Z : Ω → X → ℝ) (x : X)
    (hZ : HasLaw (fun ω ↦ Z ω x)
      (gaussianReal (integratedObjMean μ mF kF Df yf x)
        (Real.toNNReal (integratedObjVar μ kF Df x))) P)
    (hVar : 0 ≤ integratedObjVar μ kF Df x) :
    Var[fun ω ↦ objectiveImprovement zMin Z ω x; P] =
      improvementVariance zMin (integratedObjMean μ mF kF Df yf x)
        (integratedObjStd μ kF Df x) := by
  have hfun : (fun ω ↦ objectiveImprovement zMin Z ω x) = fun ω ↦ max (zMin - Z ω x) 0 := by
    ext ω; simp
  rw [hfun, variance_improvement_of_hasLaw hZ zMin, Real.coe_toNNReal _ hVar,
    ← integratedObjStd_def]

/-- Closed-form step-`s` improvement variance expansion matching Appendix D lines 1310–1311 when
`0 < integratedObjStd μ kF Df x`. -/
theorem improvementVariance_integratedObj_of_pos (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) {x : X}
    (hs : 0 < integratedObjStd μ kF Df x) :
    improvementVariance zMin (integratedObjMean μ mF kF Df yf x)
        (integratedObjStd μ kF Df x) =
      expectedImprovementObj μ zMin mF kF Df yf x *
        (zMin - integratedObjMean μ mF kF Df yf x -
          expectedImprovementObj μ zMin mF kF Df yf x) +
      integratedObjStd μ kF Df x ^ 2 *
        cdf (gaussianReal 0 1)
          ((zMin - integratedObjMean μ mF kF Df yf x) / integratedObjStd μ kF Df x) := by
  rw [improvementVariance_of_pos hs, expectedImprovementObj_def, standardizedImprovement_def]

/-- Linear innovation formula for the one-step-ahead integrated posterior mean `m_Z^{(t+1)}(xTarg)`
after enriching `Df` with `(xNew, uNew)` and evaluation `yNew`. -/
theorem integratedObjMean_singleObjEnrichedDesign (μ : Measure U) (mF : X × U → ℝ)
    {kF : (X × U) → (X × U) → ℝ} (hkF : IsCovarianceKernel kF) {Df : ι_f → X × U}
    (hDf : (gpGramMatrix kF Df).PosDef) (yf : ι_f → ℝ) {xNew : X} {uNew : U}
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (yNew : ℝ) (xTarg : X)
    (hm_int : Integrable (fun u ↦ gpPosteriorMean mF kF Df 0 yf (xTarg, u)) μ)
    (hc_int : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ) :
    integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
        (fun o ↦ Option.elim o yNew yf) xTarg =
      integratedObjMean μ mF kF Df yf xTarg +
        ((∫ u, gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) ∂μ) /
          gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) *
            (yNew - gpPosteriorMean mF kF Df 0 yf (xNew, uNew)) := by
  have heq : integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
      (fun o ↦ Option.elim o yNew yf) xTarg =
      integratedMean μ (gpPosteriorMean mF kF (Sum.elim Df (fun _ : Unit ↦ (xNew, uNew))) 0
        (Sum.elim yf (fun _ : Unit ↦ yNew))) xTarg := by
    rw [integratedObjMean_def, singleObjEnrichedDesign_eq_comp, optionElim_obs_eq_comp]
    exact integral_congr_ae (ae_of_all _ fun u ↦
      gpPosteriorMean_comp_equiv (optionToSumUnit ι_f) mF kF _ _ (xTarg, u))
  rw [heq, integratedMean_add_single μ mF hkF hDf yf hs yNew xTarg hm_int hc_int,
    ← integratedObjMean_def]

/-- **Predictive Gaussian law of `m_Z^{(t+1)}(xTarg)` (Appendix D, line 1322)**: when the
unobserved evaluation `yNew` at `(xNew, uNew)` follows its step-`t` kriging predictive distribution
`N(m_F^{(t)}(xNew, uNew), k_F^{(t)}((xNew, uNew), (xNew, uNew)))`, the pushforward law of
`m_Z^{(t+1)}(xTarg)` is `gaussianReal (m_Z^{(t)}(xTarg)) (oneStepObjPredVar ...)`. -/
theorem map_integratedObjMean_singleObjEnrichedDesign_gaussianReal (μ : Measure U) (mF : X × U → ℝ)
    {kF : (X × U) → (X × U) → ℝ} (hkF : IsCovarianceKernel kF) {Df : ι_f → X × U}
    (hDf : (gpGramMatrix kF Df).PosDef) (yf : ι_f → ℝ) {xNew : X} {uNew : U}
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (xTarg : X)
    (hm_int : Integrable (fun u ↦ gpPosteriorMean mF kF Df 0 yf (xTarg, u)) μ)
    (hc_int : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ) :
    (gaussianReal (gpPosteriorMean mF kF Df 0 yf (xNew, uNew))
        (Real.toNNReal (gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)))).map
      (fun yNew ↦ integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
        (fun o ↦ Option.elim o yNew yf) xTarg) =
      gaussianReal (integratedObjMean μ mF kF Df yf xTarg)
        (oneStepObjPredVar μ kF Df xTarg xNew uNew) := by
  have hfun : (fun yNew ↦ integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
      (fun o ↦ Option.elim o yNew yf) xTarg) =
      fun yNew ↦ integratedMean μ
        (gpPosteriorMean mF kF (Sum.elim Df (fun _ : Unit ↦ (xNew, uNew))) 0
          (Sum.elim yf (fun _ : Unit ↦ yNew))) xTarg := by
    ext yNew; rw [integratedObjMean_def, singleObjEnrichedDesign_eq_comp, optionElim_obs_eq_comp]
    exact integral_congr_ae (ae_of_all _ fun u ↦
      gpPosteriorMean_comp_equiv (optionToSumUnit ι_f) mF kF _ _ (xTarg, u))
  rw [hfun, map_integratedMean_add_single_gaussianReal μ mF hkF hDf yf hs xTarg hm_int hc_int,
    ← integratedObjMean_def, oneStepObjPredVar_def, oneStepObjPredStd_def]

/-- Random-variable (`HasLaw`) form of Appendix D line 1322 for an unobserved Gaussian evaluation
`F_new : Ω → ℝ` at `(xNew, uNew)`. -/
theorem hasLaw_integratedObjMean_singleObjEnrichedDesign [MeasurableSpace Ω] {P : Measure Ω}
    (μ : Measure U) (mF : X × U → ℝ) {kF : (X × U) → (X × U) → ℝ}
    (hkF : IsCovarianceKernel kF) {Df : ι_f → X × U} (hDf : (gpGramMatrix kF Df).PosDef)
    (yf : ι_f → ℝ) {xNew : X} {uNew : U}
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (xTarg : X)
    (hm_int : Integrable (fun u ↦ gpPosteriorMean mF kF Df 0 yf (xTarg, u)) μ)
    (hc_int : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ)
    {F_new : Ω → ℝ}
    (hLaw : HasLaw F_new (gaussianReal (gpPosteriorMean mF kF Df 0 yf (xNew, uNew))
      (Real.toNNReal (gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)))) P) :
    HasLaw (fun ω ↦ integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
        (fun o ↦ Option.elim o (F_new ω) yf) xTarg)
      (gaussianReal (integratedObjMean μ mF kF Df yf xTarg)
        (oneStepObjPredVar μ kF Df xTarg xNew uNew)) P := by
  let g : ℝ → ℝ := fun yNew ↦
    integratedObjMean μ mF kF Df yf xTarg +
      ((∫ u, gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) ∂μ) /
        gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) *
          (yNew - gpPosteriorMean mF kF Df 0 yf (xNew, uNew))
  have hg_meas : Measurable g := by fun_prop
  have hfun_g : (fun yNew ↦ integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
      (fun o ↦ Option.elim o yNew yf) xTarg) = g :=
    funext fun yNew ↦
      integratedObjMean_singleObjEnrichedDesign μ mF hkF hDf yf hs yNew xTarg hm_int hc_int
  have hcomp : (fun ω ↦ integratedObjMean μ mF kF (singleObjEnrichedDesign Df xNew uNew)
      (fun o ↦ Option.elim o (F_new ω) yf) xTarg) = g ∘ F_new :=
    funext fun ω ↦ congrFun hfun_g (F_new ω)
  refine ⟨hcomp ▸ hg_meas.comp_aemeasurable hLaw.aemeasurable, ?_⟩
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hLaw.aemeasurable,
    hLaw.map_eq, ← hfun_g,
    map_integratedObjMean_singleObjEnrichedDesign_gaussianReal μ mF hkF hDf yf hs xTarg
      hm_int hc_int]

/-- Nonnegativity of the updated integrated objective standard deviation `oneStepObjStd`. -/
theorem oneStepObjStd_nonneg (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) :
    0 ≤ oneStepObjStd μ kF Df xTarg xNew uNew := by
  rw [oneStepObjStd_def, integratedObjStd_def]; exact Real.sqrt_nonneg _

/-- Nonnegativity of the SUR one-step-ahead expected improvement variance
`oneStepImprovementVarSUR`. -/
theorem oneStepImprovementVarSUR_nonneg (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (xTarg xNew : X) (uNew : U) :
    0 ≤ oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew := by
  rw [oneStepImprovementVarSUR_def]; exact integral_nonneg fun _ ↦ improvementVariance_nonneg _ _ _

/-- Nonnegativity of the Kriging-Believer one-step-ahead improvement variance
`oneStepImprovementVarKB`. -/
theorem oneStepImprovementVarKB_nonneg (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (xTarg xNew : X) (uNew : U) :
    0 ≤ oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew uNew := by
  rw [oneStepImprovementVarKB_def]; exact improvementVariance_nonneg _ _ _

section TotalVariance
variable (μ : Measure U) [IsProbabilityMeasure μ] {kF : (X × U) → (X × U) → ℝ}
  {Df : ι_f → X × U} {xNew : X} {uNew : U}

/-- **Integrated objective variance conservation**: the squared updated integrated standard
deviation `(σ_Z^{(t+1)}(xTarg))^2` plus the predictive variance `oneStepObjPredVar` of
`m_Z^{(t+1)}(xTarg)` equals the step-`t` integrated variance `integratedObjVar μ kF Df xTarg`. -/
theorem oneStepObjStd_sq_add_predVar (hkF : IsCovarianceKernel kF)
    (hDf : (gpGramMatrix kF Df).PosDef)
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (xTarg : X)
    (hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xTarg, u)) μ)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (xTarg, p.1) (xTarg, p.2))
      (μ.prod μ))
    (hc : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ) :
    oneStepObjStd μ kF Df xTarg xNew uNew ^ 2 +
      (oneStepObjPredVar μ kF Df xTarg xNew uNew : ℝ) =
      integratedObjVar μ kF Df xTarg := by
  let D_sum := Sum.elim Df (fun _ : Unit ↦ (xNew, uNew))
  have hcov_eq : integratedObjVar μ kF (singleObjEnrichedDesign Df xNew uNew) xTarg =
      integratedCov μ (gpPosteriorCov kF D_sum 0) xTarg xTarg := by
    rw [integratedObjVar_def, integratedObjCov_eq_double_integral, integratedCov_def,
      singleObjEnrichedDesign_eq_comp]
    refine integral_congr_ae (ae_of_all _ fun u ↦ integral_congr_ae (ae_of_all _ fun u' ↦ ?_))
    exact gpPosteriorCov_comp_equiv (optionToSumUnit ι_f) kF D_sum (xTarg, u) (xTarg, u')
  have hk_post : IsCovarianceKernel (gpPosteriorCov kF Df 0) :=
    isCovarianceKernel_gpPosteriorCov_zero hkF hDf
  have hc_sq_int : Integrable (fun u ↦
      gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) *
        gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) /
          gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) μ := by
    refine Integrable.div_const ?_ _
    refine (hdiag.mul_const (gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew))).mono'
      (hc.aestronglyMeasurable.mul hc.aestronglyMeasurable) (ae_of_all _ fun u ↦ ?_)
    have hcs := hk_post.sq_le_mul_diag (xTarg, u) (xNew, uNew)
    rw [sq_abs, sq] at hcs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_self_nonneg _)]
    exact hcs
  have hdiag_sum : Integrable (fun u ↦ gpPosteriorCov kF D_sum 0 (xTarg, u) (xTarg, u)) μ := by
    have hpt : (fun u ↦ gpPosteriorCov kF D_sum 0 (xTarg, u) (xTarg, u)) = fun u ↦
        gpPosteriorCov kF Df 0 (xTarg, u) (xTarg, u) -
          gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) *
            gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) /
              gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew) :=
      funext fun u ↦ gpPosteriorCov_add_single hkF hDf hs (xTarg, u) (xTarg, u)
    exact hpt ▸ hdiag.sub hc_sq_int
  have hprod_sum : Integrable (fun p : U × U ↦ gpPosteriorCov kF D_sum 0 (xTarg, p.1) (xTarg, p.2))
      (μ.prod μ) := by
    have hpt : (fun p : U × U ↦ gpPosteriorCov kF D_sum 0 (xTarg, p.1) (xTarg, p.2)) =
        fun p : U × U ↦ gpPosteriorCov kF Df 0 (xTarg, p.1) (xTarg, p.2) -
          (gpPosteriorCov kF Df 0 (xTarg, p.1) (xNew, uNew) *
            gpPosteriorCov kF Df 0 (xTarg, p.2) (xNew, uNew)) /
              gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew) :=
      funext fun p ↦ gpPosteriorCov_add_single hkF hDf hs (xTarg, p.1) (xTarg, p.2)
    exact hpt ▸ hprod.sub ((hc.mul_prod hc).div_const _)
  have hD_sum : (gpGramMatrix kF D_sum).PosDef := posDef_gpGramMatrix_add_single hkF hDf hs
  have hnonneg_sum : 0 ≤ integratedCov μ (gpPosteriorCov kF D_sum 0) xTarg xTarg := by
    have h := integratedObjVar_nonneg μ hkF hD_sum xTarg hdiag_sum hprod_sum
    rwa [integratedObjVar_def, integratedObjCov_def] at h
  rw [oneStepObjStd_def, integratedObjStd_def, hcov_eq, Real.sq_sqrt hnonneg_sum,
    oneStepObjPredVar_def, Real.coe_toNNReal _ (sq_nonneg _), oneStepObjPredStd_def, add_comm,
    integratedCov_add_single_variance_conservation μ hkF hDf hs xTarg hprod hc,
    ← integratedObjCov_def, ← integratedObjVar_def]

/-- **Law of Total Variance identity (Appendix D, lines 1328–1331)**: the sum of the SUR expected
conditional improvement variance `E[ψ_VI(m_Z^{(t+1)}, σ_Z^{(t+1)})]` and the conditional-mean
expected-improvement variance `Var[ψ_EI(m_Z^{(t+1)}, σ_Z^{(t+1)})]` equals the `(xNew, uNew)`-
independent step-`t` marginal variance `improvementVariance zMin (m_Z^{(t)}(xTarg))
(σ_Z^{(t)}(xTarg))`. -/
theorem appendixD_two_term_sum_eq_step_t_variance (zMin : ℝ) (mF : X × U → ℝ)
    (hkF : IsCovarianceKernel kF) (hDf : (gpGramMatrix kF Df).PosDef) (yf : ι_f → ℝ)
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (xTarg : X)
    (hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xTarg, u)) μ)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (xTarg, p.1) (xTarg, p.2))
      (μ.prod μ))
    (hc : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ) :
    oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew +
      Var[fun mNext ↦ expectedImprovement zMin mNext (oneStepObjStd μ kF Df xTarg xNew uNew);
        gaussianReal (integratedObjMean μ mF kF Df yf xTarg)
          (oneStepObjPredVar μ kF Df xTarg xNew uNew)] =
      improvementVariance zMin (integratedObjMean μ mF kF Df yf xTarg)
        (integratedObjStd μ kF Df xTarg) := by
  let v₀ : ℝ≥0 := oneStepObjPredVar μ kF Df xTarg xNew uNew
  let v : ℝ≥0 := Real.toNNReal (oneStepObjStd μ kF Df xTarg xNew uNew ^ 2)
  have hv_sqrt : Real.sqrt (v : ℝ) = oneStepObjStd μ kF Df xTarg xNew uNew := by
    rw [Real.coe_toNNReal _ (sq_nonneg _),
      Real.sqrt_sq (oneStepObjStd_nonneg μ kF Df xTarg xNew uNew)]
  have hsum_sqrt : Real.sqrt ((v₀ + v : ℝ≥0) : ℝ) = integratedObjStd μ kF Df xTarg := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg _), add_comm,
      oneStepObjStd_sq_add_predVar μ hkF hDf hs xTarg hdiag hprod hc, ← integratedObjStd_def]
  have hmix :=
    variance_improvement_gaussian_mixture zMin (integratedObjMean μ mF kF Df yf xTarg) v₀ v
  rw [hsum_sqrt, hv_sqrt, ← oneStepImprovementVarSUR_def] at hmix
  exact hmix.symm

/-- Conditioning never increases integrated objective improvement variance:
`oneStepImprovementVarSUR ≤ improvementVariance zMin (m_Z^{(t)}(xTarg)) (σ_Z^{(t)}(xTarg))`. -/
theorem oneStepImprovementVarSUR_le_step_t_variance (zMin : ℝ) (mF : X × U → ℝ)
    (hkF : IsCovarianceKernel kF) (hDf : (gpGramMatrix kF Df).PosDef) (yf : ι_f → ℝ)
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (xTarg : X)
    (hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xTarg, u)) μ)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (xTarg, p.1) (xTarg, p.2))
      (μ.prod μ))
    (hc : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ) :
    oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew ≤
      improvementVariance zMin (integratedObjMean μ mF kF Df yf xTarg)
        (integratedObjStd μ kF Df xTarg) := by
  rw [← appendixD_two_term_sum_eq_step_t_variance μ zMin mF hkF hDf yf hs xTarg hdiag hprod hc]
  linarith [variance_nonneg
    (fun mNext ↦ expectedImprovement zMin mNext (oneStepObjStd μ kF Df xTarg xNew uNew))
    (gaussianReal (integratedObjMean μ mF kF Df yf xTarg)
      (oneStepObjPredVar μ kF Df xTarg xNew uNew))]

/-- **Strict SUR variance reduction**: whenever `0 < oneStepObjPredVar μ kF Df xTarg xNew uNew`,
`oneStepImprovementVarSUR` is strictly smaller than the step-`t` marginal improvement variance. -/
theorem oneStepImprovementVarSUR_lt_step_t_variance (zMin : ℝ) (mF : X × U → ℝ)
    (hkF : IsCovarianceKernel kF) (hDf : (gpGramMatrix kF Df).PosDef) (yf : ι_f → ℝ)
    (hs : 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) (xTarg : X)
    (hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xTarg, u)) μ)
    (hprod : Integrable (fun p : U × U ↦ gpPosteriorCov kF Df 0 (xTarg, p.1) (xTarg, p.2))
      (μ.prod μ))
    (hc : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew)) μ)
    (hv₀ : 0 < oneStepObjPredVar μ kF Df xTarg xNew uNew) :
    oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew <
      improvementVariance zMin (integratedObjMean μ mF kF Df yf xTarg)
        (integratedObjStd μ kF Df xTarg) := by
  let v₀ : ℝ≥0 := oneStepObjPredVar μ kF Df xTarg xNew uNew
  let v : ℝ≥0 := Real.toNNReal (oneStepObjStd μ kF Df xTarg xNew uNew ^ 2)
  have hv_sqrt : Real.sqrt (v : ℝ) = oneStepObjStd μ kF Df xTarg xNew uNew := by
    rw [Real.coe_toNNReal _ (sq_nonneg _),
      Real.sqrt_sq (oneStepObjStd_nonneg μ kF Df xTarg xNew uNew)]
  have hsum_sqrt : Real.sqrt ((v₀ + v : ℝ≥0) : ℝ) = integratedObjStd μ kF Df xTarg := by
    rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg _), add_comm,
      oneStepObjStd_sq_add_predVar μ hkF hDf hs xTarg hdiag hprod hc, ← integratedObjStd_def]
  have hlt :=
    integral_improvementVariance_lt_of_pos zMin (integratedObjMean μ mF kF Df yf xTarg) hv₀ v
  rwa [hv_sqrt, hsum_sqrt, ← oneStepImprovementVarSUR_def] at hlt

end TotalVariance
end StepVarianceAndUpdates

/-- Concrete continuous-domain witness (`U ~ Uniform(0, 1)`, `kF ≡ 1`, `Df = Fin.elim0`) where
`0 < oneStepObjPredVar`, `oneStepImprovementVarSUR` strictly reduces the step-`t` improvement
variance, and the Appendix D two-term Law of Total Variance sum is independent of `(xNew, uNew)`.
-/
theorem oneStepImprovementVarSUR_strict_reduction_witness :
    let μ := TauCeti.Probability.uniformMeasure 0 1
    let mF : ℝ × ℝ → ℝ := fun _ ↦ 0
    let kF : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun _ _ ↦ 1
    let Df : Fin 0 → ℝ × ℝ := Fin.elim0
    let yf : Fin 0 → ℝ := Fin.elim0
    0 < oneStepObjPredVar μ kF Df 0 0 0 ∧
      oneStepImprovementVarSUR μ 0 mF kF Df yf 0 0 0 <
        improvementVariance 0 (integratedObjMean μ mF kF Df yf 0) (integratedObjStd μ kF Df 0) ∧
      ∀ xNew uNew : ℝ,
        oneStepImprovementVarSUR μ 0 mF kF Df yf 0 xNew uNew +
          Var[fun mNext ↦ expectedImprovement 0 mNext (oneStepObjStd μ kF Df 0 xNew uNew);
            gaussianReal (integratedObjMean μ mF kF Df yf 0)
              (oneStepObjPredVar μ kF Df 0 xNew uNew)] =
          improvementVariance 0 (integratedObjMean μ mF kF Df yf 0)
            (integratedObjStd μ kF Df 0) := by
  intro μ mF kF Df yf
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hkF : IsCovarianceKernel kF := isCovarianceKernel_const_one
  have hDf : (gpGramMatrix kF Df).PosDef := posDef_gpGramMatrix_fin_zero kF
  have hs : ∀ xNew uNew : ℝ, 0 < gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew) := fun _ _ ↦ by
    simp [kF, Df]
  have hdiag : Integrable (fun u ↦ gpPosteriorCov kF Df 0 (0, u) (0, u)) μ := by
    have heq : (fun u : ℝ ↦ gpPosteriorCov kF Df 0 (0, u) (0, u)) = fun _ ↦ 1 := by
      ext u; simp [kF, Df]
    exact heq ▸ integrable_const 1
  have hprod : Integrable (fun p : ℝ × ℝ ↦ gpPosteriorCov kF Df 0 (0, p.1) (0, p.2))
      (μ.prod μ) := by
    have heq : (fun p : ℝ × ℝ ↦ gpPosteriorCov kF Df 0 (0, p.1) (0, p.2)) = fun _ ↦ 1 := by
      ext p; simp [kF, Df]
    exact heq ▸ integrable_const 1
  have hc : ∀ xNew uNew : ℝ,
      Integrable (fun u ↦ gpPosteriorCov kF Df 0 (0, u) (xNew, uNew)) μ := fun xNew uNew ↦ by
    have heq : (fun u : ℝ ↦ gpPosteriorCov kF Df 0 (0, u) (xNew, uNew)) = fun _ ↦ 1 := by
      ext u; simp [kF, Df]
    exact heq ▸ integrable_const 1
  have hv₀ : 0 < oneStepObjPredVar μ kF Df 0 0 0 := by
    rw [oneStepObjPredVar_def, oneStepObjPredStd_def]
    have hint1 : (∫ u : ℝ, gpPosteriorCov kF Df 0 (0, u) (0, 0) ∂μ) = 1 := by
      have heq : (fun u : ℝ ↦ gpPosteriorCov kF Df 0 (0, u) (0, 0)) = fun _ ↦ 1 := by
        ext u; simp [kF, Df]
      rw [heq, integral_const, probReal_univ, one_smul]
    rw [hint1, show gpPosteriorCov kF Df 0 (0, 0) (0, 0) = 1 by simp [kF, Df],
      Real.sqrt_one, div_one, one_pow]; simp
  exact ⟨hv₀,
    oneStepImprovementVarSUR_lt_step_t_variance μ 0 mF hkF hDf yf (hs 0 0) 0 hdiag hprod
      (hc 0 0) hv₀,
    fun xNew uNew ↦
      appendixD_two_term_sum_eq_step_t_variance μ 0 mF hkF hDf yf (hs xNew uNew) 0 hdiag hprod
        (hc xNew uNew)⟩

end AppendixDImprovementVariance

/-! ### Multi-Output Kriging Believer Block Update and Bernoulli Feasibility Variance -/

section MultiOutputBlockAndFeasibilityVariance

variable {X U ι_g : Type*} [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}

/-- Positive definiteness of the multi-output OAI Gram matrix after full-block enrichment at
`(xNew, uNew)` is equivalent to positive definiteness of the `l × l` step-`t` predictive covariance
matrix `K_new = multiOutputPosteriorCov kG Dg xNew uNew xNew uNew`. -/
theorem posDef_gpGramMatrix_blockEnrichedDesign {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hkG : IsCovarianceKernel kG) {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    (xNew : X) (uNew : U) :
    (gpGramMatrix kG (blockEnrichedDesign l Dg xNew uNew)).PosDef ↔
      (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew).PosDef := by
  rw [blockEnrichedDesign_def, posDef_gpGramMatrix_sumElim_iff hkG hDg, multiOutputPosteriorCov_def,
    gpGramMatrix_def]

/-- **Multi-output Kriging Believer mean invariance (`\eqref{MOUpdate}`, line 473)**: imputing all
`l` unobserved constraint values at `(xNew, uNew)` by their step-`t` kriging means leaves
`multiOutputPosteriorMean` invariant at every query `(x, u)`. -/
theorem multiOutputPosteriorMean_krigingBeliever_block (mG : (X × U) × Fin l → ℝ)
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef) (yg : ι_g → ℝ)
    {xNew : X} {uNew : U} (hKnew : (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew).PosDef)
    (x : X) (u : U) :
    multiOutputPosteriorMean mG kG (blockEnrichedDesign l Dg xNew uNew)
        (Sum.elim yg (fun q : Fin l ↦ (multiOutputPosteriorMean mG kG Dg yg xNew uNew).ofLp q))
        x u =
      multiOutputPosteriorMean mG kG Dg yg x u := by
  have hEnr : (gpGramMatrix kG (Sum.elim Dg (fun q : Fin l ↦ ((xNew, uNew), q)))).PosDef := by
    rw [← blockEnrichedDesign_def]
    exact (posDef_gpGramMatrix_blockEnrichedDesign hkG hDg xNew uNew).mpr hKnew
  ext p
  rw [multiOutputPosteriorMean_eq_gpPosteriorMean, multiOutputPosteriorMean_eq_gpPosteriorMean,
    blockEnrichedDesign_def]
  exact gpPosteriorMean_krigingBeliever mG hkG hEnr yg
    (funext fun q ↦ multiOutputPosteriorMean_eq_gpPosteriorMean mG kG Dg yg xNew uNew q)
    ((x, u), p)

/-- **Two-point multi-output Schur covariance block update**: conditioning on all `l` constraint
outputs at `(xNew, uNew)` updates the `l × l` cross-covariance matrix between `(x, u)` and
`(x', u')` by subtracting `K_G^{(t)}(x, u; xNew, uNew) * K_new⁻¹ * K_G^{(t)}(x', u'; xNew, uNew)ᵀ`.
-/
theorem multiOutputPosteriorCov_blockEnrichedDesign_pair
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xNew : X} {uNew : U} (hKnew : (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew).PosDef)
    (x : X) (u : U) (x' : X) (u' : U) :
    multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) x u x' u' =
      multiOutputPosteriorCov kG Dg x u x' u' -
        multiOutputPosteriorCov kG Dg x u xNew uNew *
          (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew)⁻¹ *
            (multiOutputPosteriorCov kG Dg x' u' xNew uNew)ᵀ := by
  have hEnr : (gpGramMatrix kG (Sum.elim Dg (fun q : Fin l ↦ ((xNew, uNew), q)))).PosDef := by
    rw [← blockEnrichedDesign_def]
    exact (posDef_gpGramMatrix_blockEnrichedDesign hkG hDg xNew uNew).mpr hKnew
  have hGram : gpGramMatrix (gpPosteriorCov kG Dg 0) (fun q : Fin l ↦ ((xNew, uNew), q)) =
      multiOutputPosteriorCov kG Dg xNew uNew xNew uNew := by
    ext q q'; rw [gpGramMatrix_apply, multiOutputPosteriorCov_eq_gpPosteriorCov]
  ext p p'
  rw [multiOutputPosteriorCov_eq_gpPosteriorCov, blockEnrichedDesign_def,
    gpPosteriorCov_sumElim hkG hEnr, gpPosteriorCov_zero_apply, hGram, Matrix.sub_apply,
    multiOutputPosteriorCov_eq_gpPosteriorCov, Matrix.mul_assoc]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, gpCrossCov_apply,
    multiOutputPosteriorCov_eq_gpPosteriorCov, gpPosteriorCov_symm hkG.symm Dg 0]

/-- **Multi-output block covariance update (`\eqref{MOUpdate}`, lines 474–477)**:
`K_G^{(t+1)}(xTarg, u; xTarg, u) = K_G^{(t)}(xTarg, u; xTarg, u) -
K_G^{(t)}(xTarg, u; xNew, uNew) * K_new⁻¹ * K_G^{(t)}(xTarg, u; xNew, uNew)ᵀ`. -/
theorem multiOutputPosteriorCov_blockEnrichedDesign
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xNew : X} {uNew : U} (hKnew : (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew).PosDef)
    (xTarg : X) (u : U) :
    multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u =
      multiOutputPosteriorCov kG Dg xTarg u xTarg u -
        multiOutputPosteriorCov kG Dg xTarg u xNew uNew *
          (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew)⁻¹ *
            (multiOutputPosteriorCov kG Dg xTarg u xNew uNew)ᵀ :=
  multiOutputPosteriorCov_blockEnrichedDesign_pair hkG hDg hKnew xTarg u xTarg u

/-- **Loewner-order covariance reduction under block enrichment**: the covariance reduction matrix
`K_G^{(t)}(xTarg, u; xTarg, u) - K_G^{(t+1)}(xTarg, u; xTarg, u)` is positive semidefinite. -/
theorem posSemidef_sub_multiOutputPosteriorCov_blockEnrichedDesign
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xNew : X} {uNew : U} (hKnew : (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew).PosDef)
    (xTarg : X) (u : U) :
    (multiOutputPosteriorCov kG Dg xTarg u xTarg u -
      multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u).PosSemidef :=
  by
  rw [multiOutputPosteriorCov_blockEnrichedDesign hkG hDg hKnew xTarg u, sub_sub_cancel]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hKnew.inv.posSemidef.mul_mul_conjTranspose_same
      (multiOutputPosteriorCov kG Dg xTarg u xNew uNew)

/-- Diagonal variance monotonicity under multi-output block enrichment: every individual constraint
posterior variance at `(xTarg, u)` is non-increasing. -/
theorem multiOutputPosteriorCov_blockEnrichedDesign_diag_le
    {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ} (hkG : IsCovarianceKernel kG)
    {Dg : ι_g → (X × U) × Fin l} (hDg : (gpGramMatrix kG Dg).PosDef)
    {xNew : X} {uNew : U} (hKnew : (multiOutputPosteriorCov kG Dg xNew uNew xNew uNew).PosDef)
    (xTarg : X) (u : U) (p : Fin l) :
    multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u p p ≤
      multiOutputPosteriorCov kG Dg xTarg u xTarg u p p := by
  have hdiag :=
    (posSemidef_sub_multiOutputPosteriorCov_blockEnrichedDesign hkG hDg hKnew xTarg u).diag_nonneg
      (i := p)
  rw [Matrix.sub_apply] at hdiag; linarith

/-- **Bernoulli variance of the multivariate Gaussian lower-orthant indicator (lines 482–486)**:
for any random vector `W` with law `multivariateGaussian m S` under `P`, the indicator of
`W ∈ (-∞, 0]^l` has variance `mvnLowerOrthantCDF m S * (1 - mvnLowerOrthantCDF m S)`. -/
theorem variance_mvnLowerOrthant_indicator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {W : Ω → EuclideanSpace ℝ (Fin l)} {m : EuclideanSpace ℝ (Fin l)}
    {S : Matrix (Fin l) (Fin l) ℝ} (hW : HasLaw W (multivariateGaussian m S) P) :
    Var[fun ω ↦ (mvnLowerOrthantEvent l).indicator (1 : EuclideanSpace ℝ (Fin l) → ℝ) (W ω); P] =
      mvnLowerOrthantCDF m S * (1 - mvnLowerOrthantCDF m S) := by
  let E := mvnLowerOrthantEvent l
  have hE : MeasurableSet E := measurableSet_mvnLowerOrthantEvent l
  let ind : EuclideanSpace ℝ (Fin l) → ℝ := E.indicator (1 : EuclideanSpace ℝ (Fin l) → ℝ)
  have hind_meas : Measurable ind := measurable_const.indicator hE
  have hmem : MemLp ind 2 (multivariateGaussian m S) := by
    refine MemLp.of_bound hind_meas.aestronglyMeasurable 1 (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ E <;> simp [ind, hy]
  have hcomp : (fun ω ↦ E.indicator (1 : EuclideanSpace ℝ (Fin l) → ℝ) (W ω)) = ind ∘ W := rfl
  have hsq : (fun y ↦ ind y ^ 2) = ind := by ext y; by_cases hy : y ∈ E <;> simp [ind, hy]
  rw [hcomp, ← variance_map hind_meas.aemeasurable hW.aemeasurable, hW.map_eq,
    variance_eq_sub hmem]
  simp only [Pi.pow_apply, hsq]
  rw [integral_indicator_one hE, ← mvnLowerOrthantCDF_def]; ring

/-- Pointwise bounds `0 ≤ p(u) ≤ 1` for `oneStepFeasProbBlock`. -/
theorem oneStepFeasProbBlock_mem_Icc (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew u : U) :
    oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [oneStepFeasProbBlock_def]; exact mvnLowerOrthantCDF_mem_Icc _ _

section MeasurableUncertainty
variable [MeasurableSpace U]

/-- **Integrated one-step-ahead Bernoulli feasibility variance identity (lines 482–490)**: if at
every `u : U` the updated multi-output constraint vector `ω ↦ WithLp.toLp 2 (G_next ω xTarg u)` has
marginal law `multivariateGaussian (m_G^{(t)}(xTarg, u)) (K_G^{(t+1)}(xTarg, u; xTarg, u))` under
`P`, then integrating the indicator variance `Var(1_{G^{(t+1)}(xTarg, u) ≤ 0})` against `μ` yields
`oneStepFeasVarBlock`. -/
theorem integral_variance_oneStep_feasibility_indicator {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (G_next : Ω → X → U → Fin l → ℝ) (xTarg xNew : X) (uNew : U)
    (hG_law : ∀ u : U, HasLaw (fun ω ↦ WithLp.toLp 2 (G_next ω xTarg u))
      (multivariateGaussian (multiOutputPosteriorMean mG kG Dg yg xTarg u)
        (multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u)) P) :
    ∫ u, Var[fun ω ↦
        (jointSatisfiedEvent (fun p x' u' ↦ G_next ω x' u' p) xTarg).indicator (1 : U → ℝ) u; P]
        ∂μ =
      oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew := by
  rw [oneStepFeasVarBlock_def]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  have hind_eq : (fun ω ↦
      (jointSatisfiedEvent (fun p x' u' ↦ G_next ω x' u' p) xTarg).indicator (1 : U → ℝ) u) =
      fun ω ↦ (mvnLowerOrthantEvent l).indicator (1 : EuclideanSpace ℝ (Fin l) → ℝ)
        (WithLp.toLp 2 (G_next ω xTarg u)) := by
    ext ω; by_cases h : ∀ p : Fin l, G_next ω xTarg u p ≤ 0 <;>
      simp [mem_jointSatisfiedEvent_iff, jointSatisfied_iff, mem_mvnLowerOrthantEvent_iff, h]
  rw [hind_eq, variance_mvnLowerOrthant_indicator (hG_law u), ← oneStepFeasProbBlock_def]

/-- Integrability of `u ↦ p(u) * (1 - p(u))` under any finite measure `μ` when the prior mean and
kernel sections at `xTarg` are measurable in `u`. -/
theorem integrable_oneStepFeasVarBlock_integrand (μ : Measure U) [IsFiniteMeasure μ]
    {mG : (X × U) × Fin l → ℝ} {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hsymm : ∀ s t, kG s t = kG t s)
    {Dg : ι_g → (X × U) × Fin l} (yg : ι_g → ℝ) {xTarg : X} (xNew : X) (uNew : U)
    (hmG : ∀ p, Measurable fun u ↦ mG ((xTarg, u), p))
    (hkD : ∀ p i, Measurable fun u ↦ kG ((xTarg, u), p) (Dg i))
    (hkNew : ∀ p q, Measurable fun u ↦ kG ((xTarg, u), p) ((xNew, uNew), q))
    (hkself : ∀ p p', Measurable fun u ↦ kG ((xTarg, u), p) ((xTarg, u), p')) :
    Integrable (fun u ↦ oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u *
      (1 - oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u)) μ := by
  have hkD' (p : Fin l) (i : ι_g) : Measurable fun u ↦ kG (Dg i) ((xTarg, u), p) := by
    convert hkD p i using 1; ext u; exact hsymm _ _
  have hm_meas : Measurable fun u ↦ multiOutputPosteriorMean mG kG Dg yg xTarg u := by
    rw [show (fun u ↦ multiOutputPosteriorMean mG kG Dg yg xTarg u) =
      fun u ↦ WithLp.toLp 2 (fun p ↦ gpPosteriorMean mG kG Dg 0 yg ((xTarg, u), p)) from
      funext fun u ↦ multiOutputPosteriorMean_def mG kG Dg yg xTarg u]
    refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun p ↦ ?_)
    simp only [gpPosteriorMean_zero_apply, dotProduct, gpCrossCov_apply]
    exact (hmG p).add (Finset.measurable_sum _ fun i _ ↦ (hkD' p i).mul_const _)
  have hkEnr : ∀ p (j : ι_g ⊕ Fin l),
      Measurable fun u ↦ kG (blockEnrichedDesign l Dg xNew uNew j) ((xTarg, u), p) := by
    rintro p (i | q)
    · simpa only [blockEnrichedDesign_inl] using hkD' p i
    · convert hkNew p q using 1; ext u; simp only [blockEnrichedDesign_inr]; exact hsymm _ _
  have hS_meas : Measurable fun u ↦
      multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u := by
    refine Measurable.of_eval_matrix _ fun p p' ↦ ?_
    simp only [multiOutputPosteriorCov_def, Matrix.of_apply, gpPosteriorCov_zero_apply, dotProduct,
      Matrix.mulVec, gpCrossCov_apply]
    refine (hkself p p').sub (Finset.measurable_sum _ fun i _ ↦ ?_)
    exact (hkEnr p i).mul (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hkEnr p' j))
  have hp_meas : Measurable fun u ↦ oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u := by
    rw [show (fun u ↦ oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u) =
      Function.uncurry (mvnLowerOrthantCDF (l := l)) ∘
        fun u ↦ (multiOutputPosteriorMean mG kG Dg yg xTarg u,
          multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u) from
      funext fun u ↦ oneStepFeasProbBlock_def mG kG Dg yg xTarg xNew uNew u]
    exact measurable_mvnLowerOrthantCDF.comp (hm_meas.prodMk hS_meas)
  refine Integrable.of_bound (hp_meas.mul (measurable_const.sub hp_meas)).aestronglyMeasurable
    (1 / 4) (ae_of_all _ fun u ↦ ?_)
  have hb := oneStepFeasProbBlock_mem_Icc mG kG Dg yg xTarg xNew uNew u
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb.1 (sub_nonneg.mpr hb.2))]
  nlinarith [sq_nonneg (oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u - 1 / 2)]

/-- Nonnegativity of `oneStepFeasVarBlock` for any measure `μ`. -/
theorem oneStepFeasVarBlock_nonneg (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) :
    0 ≤ oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew := by
  rw [oneStepFeasVarBlock_def]
  refine integral_nonneg fun u ↦ ?_
  have hb := oneStepFeasProbBlock_mem_Icc mG kG Dg yg xTarg xNew uNew u
  exact mul_nonneg hb.1 (sub_nonneg.mpr hb.2)

/-- Under a probability measure `μ`, `oneStepFeasVarBlock ∈ [0, 1 / 4]` when integrable. -/
theorem oneStepFeasVarBlock_mem_Icc (μ : Measure U) [IsProbabilityMeasure μ]
    {mG : (X × U) × Fin l → ℝ} {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    {Dg : ι_g → (X × U) × Fin l} {yg : ι_g → ℝ} {xTarg xNew : X} {uNew : U}
    (hint : Integrable (fun u ↦ oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u *
      (1 - oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u)) μ) :
    oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew ∈ Set.Icc (0 : ℝ) (1 / 4) := by
  refine ⟨oneStepFeasVarBlock_nonneg μ mG kG Dg yg xTarg xNew uNew, ?_⟩
  rw [oneStepFeasVarBlock_def]
  refine (integral_mono hint (integrable_const (1 / 4 : ℝ)) fun u ↦ ?_).trans_eq (by simp)
  nlinarith [sq_nonneg (oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u - 1 / 2)]

section SamplingProxies
variable {ι_f : Type*} [Fintype ι_f] [DecidableEq ι_f]
variable (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ) (kF : (X × U) → (X × U) → ℝ)
  (Df : ι_f → X × U) (yf : ι_f → ℝ) (mG : (X × U) × Fin l → ℝ)
  (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ)

/-- Nonnegativity of the unified SUR-objective / KB-constraint sampling proxy
`samplingProxySUR` (Eq. `\eqref{eq:proxy}`). -/
theorem samplingProxySUR_nonneg (xTarg xNew : X) (uNew : U) :
    0 ≤ samplingProxySUR μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew := by
  rw [samplingProxySUR_def]
  exact mul_nonneg (oneStepImprovementVarSUR_nonneg μ zMin mF kF Df yf xTarg xNew uNew)
    (oneStepFeasVarBlock_nonneg μ mG kG Dg yg xTarg xNew uNew)

/-- Nonnegativity of the unified Kriging-Believer sampling proxy `samplingProxyKB`. -/
theorem samplingProxyKB_nonneg (xTarg xNew : X) (uNew : U) :
    0 ≤ samplingProxyKB μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew := by
  rw [samplingProxyKB_def]
  exact mul_nonneg (oneStepImprovementVarKB_nonneg μ zMin mF kF Df yf xTarg xNew uNew)
    (oneStepFeasVarBlock_nonneg μ mG kG Dg yg xTarg xNew uNew)

/-- Existence of a next uncertain sample `uNext ∈ candU` minimizing `samplingProxySUR` at
`xNew = xTarg` over any nonempty finite candidate set `candU : Finset U` (Eq. `\eqref{eq:uplus1}`,
line 451). -/
theorem exists_isMinOn_samplingProxySUR (xTarg : X) {candU : Finset U} (hcand : candU.Nonempty) :
    ∃ uNext ∈ candU,
      IsMinOn (samplingProxySUR μ zMin mF kF Df yf mG kG Dg yg xTarg xTarg)
        (candU : Set U) uNext := by
  obtain ⟨uNext, hu, hmax⟩ := candU.exists_max_image
    (fun u ↦ -samplingProxySUR μ zMin mF kF Df yf mG kG Dg yg xTarg xTarg u) hcand
  exact ⟨uNext, hu, isMinOn_iff.mpr fun u' hu' ↦ neg_le_neg_iff.mp (hmax u' hu')⟩

/-- Existence of a next uncertain sample `uNext ∈ candU` minimizing `samplingProxyKB` at
`xNew = xTarg` over any nonempty finite candidate set `candU : Finset U`. -/
theorem exists_isMinOn_samplingProxyKB (xTarg : X) {candU : Finset U} (hcand : candU.Nonempty) :
    ∃ uNext ∈ candU,
      IsMinOn (samplingProxyKB μ zMin mF kF Df yf mG kG Dg yg xTarg xTarg)
        (candU : Set U) uNext := by
  obtain ⟨uNext, hu, hmax⟩ := candU.exists_max_image
    (fun u ↦ -samplingProxyKB μ zMin mF kF Df yf mG kG Dg yg xTarg xTarg u) hcand
  exact ⟨uNext, hu, isMinOn_iff.mpr fun u' hu' ↦ neg_le_neg_iff.mp (hmax u' hu')⟩

end SamplingProxies
end MeasurableUncertainty
end MultiOutputBlockAndFeasibilityVariance

end Papers.arxiv_2204_00527
