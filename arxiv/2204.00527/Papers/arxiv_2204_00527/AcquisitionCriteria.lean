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

public import PaperLib.Statistics.Bayesian.ExpectedImprovement
public import PaperLib.Statistics.Bayesian.ImprovementVariance
public import Papers.arxiv_2204_00527.MultiOutputModel

/-!
# Acquisition and One-Step-Ahead Uncertainty-Reduction Criteria

Shared canonical definitions under standard Lean axioms for Expected Feasible Improvement (EFI),
exact finite-dimensional multi-output GP posterior trajectory feasibility probability,
one-step-ahead integrated objective improvement variance (under both Stepwise Uncertainty Reduction
and Kriging Believer conditioning), full-block and single-constraint enriched multi-output designs,
one-step-ahead Bernoulli feasibility variance criteria, and unified vs. decoupled sampling proxies
in Pelamatti, Le Riche, Helbert, and Blanchet-Scalliet, *Coupling and selecting constraints in
Bayesian optimization under uncertainties* (`arXiv:2204.00527v1`).

## Main declarations

- **Feasible Improvement and EFI (`RobBayOpt`, Eqs. `\eqref{eq:EFI2}`–`\eqref{eq:EI}`)**:
  `objectiveImprovement`, `feasibleImprovement`, `expectedImprovementObj`,
  `expectedFeasibleImprovement`.
- **One-step-ahead objective improvement variance (`\eqref{eq:S1}`, Appendix D)**:
  `singleObjEnrichedDesign`, `oneStepObjPredStd`, `oneStepObjPredVar`, `oneStepObjStd`,
  `oneStepImprovementVarSUR`, `oneStepImprovementVarKB`.
- **Block, multi-sample, and single-constraint feasibility variance (`\eqref{MOUpdate}`,
  `\eqref{eq:proxy}`, `\eqref{eq:S2}`, `\eqref{SC2_ConstSel}`)**:
  `blockEnrichedDesign`, `multiSampleEnrichedDesign`, `singleConstraintEnrichedDesign`,
  `currentFeasVar`, `oneStepFeasProbBlock`, `oneStepFeasVarBlock`, `oneStepFeasProbAll`,
  `oneStepFeasVarAll`, `oneStepFeasProbSingle`, `oneStepFeasVarSingle`, `feasibilityVarReduction`,
  `samplingProxySUR`, `samplingProxyKB`.
- **Multi-output GP posterior trajectory feasibility probability (`\eqref{eq:EFI3}`, Appendix C)**:
  `posteriorTrajectoryMean`, `posteriorTrajectoryMean_apply`,
  `posteriorTrajectoryMean_eq_multiOutputPosteriorMean`, `posteriorTrajectoryCov`,
  `posteriorTrajectoryCov_apply`, `posteriorTrajectoryCov_eq_multiOutputPosteriorCov`,
  `isSymm_posteriorTrajectoryCov`, `posSemidef_posteriorTrajectoryCov`,
  `posteriorTrajectoryFeasibleEvent`, `mem_posteriorTrajectoryFeasibleEvent_iff`,
  `measurableSet_posteriorTrajectoryFeasibleEvent`, `posteriorTrajectoryFeasibleEvent_mono`,
  `posteriorTrajectoryFeasibleProb`, `posteriorTrajectoryFeasibleProb_mem_Icc`,
  `posteriorTrajectoryFeasibleProb_nonneg`, `posteriorTrajectoryFeasibleProb_le_one`,
  `posteriorTrajectoryFeasibleProb_mono_alpha`, `posteriorTrajectoryFeasibleProb_of_zero_cov`,
  `posteriorTrajectoryFeasibleProb_eq_measureReal_hasLaw`,
  `integral_mcTrajectoryFeasibleProb_eq_posteriorTrajectoryFeasibleProb`,
  `posteriorTrajectoryFeasibleProb_fin_one`.

## Source correspondence

- `article.tex` Section 4.2 (,
  Eqs. `\eqref{eq:EFI2}`, `\eqref{eq:EFI3}`, `\eqref{eq:EI}`, `\eqref{eq:proxy}`,
  `\eqref{MOUpdate}`, lines 484–490): `objectiveImprovement`, `feasibleImprovement`,
  `expectedImprovementObj`, `expectedFeasibleImprovement`, `posteriorTrajectoryMean`,
  `posteriorTrajectoryCov`, `posteriorTrajectoryFeasibleEvent`, `posteriorTrajectoryFeasibleProb`,
  `blockEnrichedDesign`, `oneStepFeasProbBlock`, `oneStepFeasVarBlock`, `samplingProxySUR`,
  `samplingProxyKB`.
- `article.tex` Section 5.1 & Section 5.2 (,
  , Eqs. `\eqref{eq:S1}`, `\eqref{eq:S2}`, lines 654–655,
  `\eqref{SC2_ConstSel}`, lines 720–721): `singleObjEnrichedDesign`, `oneStepImprovementVarSUR`,
  `oneStepImprovementVarKB`, `multiSampleEnrichedDesign`, `oneStepFeasProbAll`,
  `oneStepFeasVarAll`, `singleConstraintEnrichedDesign`, `oneStepFeasProbSingle`,
  `oneStepFeasVarSingle`, `currentFeasVar`, `feasibilityVarReduction`.
- `article.tex` Appendix C (,
  lines 1260–1267): `posteriorTrajectoryMean`, `posteriorTrajectoryCov`,
  `posteriorTrajectoryFeasibleEvent`, `posteriorTrajectoryFeasibleProb`,
  `posteriorTrajectoryFeasibleProb_eq_measureReal_hasLaw`,
  `integral_mcTrajectoryFeasibleProb_eq_posteriorTrajectoryFeasibleProb`,
  `posteriorTrajectoryFeasibleProb_fin_one`.
- `article.tex` Appendix D (,
  line 1322 and lines 1328–1332): `oneStepObjPredStd`, `oneStepObjPredVar`, `oneStepObjStd`.

## Formalization notes

See `Papers/arxiv_2204_00527/README.md` (`## Formalization Notes`) and
`Papers.arxiv_2204_00527.RobustAcquisition`.
-/

public section

open ProbabilityTheory MeasureTheory Matrix Set WithLp ChanceConstrained
open scoped ENNReal NNReal

namespace Papers.arxiv_2204_00527

/-! ### Random Feasible Improvement and Expected Feasible Improvement -/

section RandomImprovementDefs

variable {Ω X : Type*}

/-- Random objective improvement `I^{(t)}(ω, x) = max(z_min - Z(ω, x), 0)`. -/
def objectiveImprovement (zMin : ℝ) (Z : Ω → X → ℝ) (ω : Ω) (x : X) : ℝ :=
  max (zMin - Z ω x) 0

theorem objectiveImprovement_def (zMin : ℝ) (Z : Ω → X → ℝ) (ω : Ω) (x : X) :
    objectiveImprovement zMin Z ω x = max (zMin - Z ω x) 0 := by rfl

@[simp, grind =]
theorem objectiveImprovement_apply (zMin : ℝ) (Z : Ω → X → ℝ) (ω : Ω) (x : X) :
    objectiveImprovement zMin Z ω x = max (zMin - Z ω x) 0 := by rfl

/-- Random Feasible Improvement `FI^{(t)}(ω, x) = max(z_min - Z(ω, x), 0) * 1_{C(ω, x) ≤ 0}`. -/
noncomputable def feasibleImprovement (zMin : ℝ) (Z C : Ω → X → ℝ) (ω : Ω) (x : X) : ℝ :=
  objectiveImprovement zMin Z ω x * {ω' : Ω | C ω' x ≤ 0}.indicator (1 : Ω → ℝ) ω

theorem feasibleImprovement_def (zMin : ℝ) (Z C : Ω → X → ℝ) (ω : Ω) (x : X) :
    feasibleImprovement zMin Z C ω x =
      max (zMin - Z ω x) 0 * {ω' : Ω | C ω' x ≤ 0}.indicator (1 : Ω → ℝ) ω := by rfl

@[simp, grind =]
theorem feasibleImprovement_apply (zMin : ℝ) (Z C : Ω → X → ℝ) (ω : Ω) (x : X) :
    feasibleImprovement zMin Z C ω x =
      max (zMin - Z ω x) 0 * {ω' : Ω | C ω' x ≤ 0}.indicator (1 : Ω → ℝ) ω := by rfl

end RandomImprovementDefs

section EFIDefs

variable {X U ι_f : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]

/-- Closed-form Expected Improvement `EI^{(t)}(x)` for the integrated objective GP `Z^{(t)}(x)` at
target value `zMin`. -/
noncomputable def expectedImprovementObj (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) (x : X) : ℝ :=
  expectedImprovement zMin (integratedObjMean μ mF kF Df yf x) (integratedObjStd μ kF Df x)

theorem expectedImprovementObj_def (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) (x : X) :
    expectedImprovementObj μ zMin mF kF Df yf x =
      expectedImprovement zMin (integratedObjMean μ mF kF Df yf x)
        (integratedObjStd μ kF Df x) := by rfl

@[simp, grind =]
theorem expectedImprovementObj_apply (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) (x : X) :
    expectedImprovementObj μ zMin mF kF Df yf x =
      expectedImprovement zMin (integratedObjMean μ mF kF Df yf x)
        (integratedObjStd μ kF Df x) := by rfl

/-- Factored Expected Feasible Improvement `EFI^{(t)}(x) = EI^{(t)}(x) * pFeas(x)`. -/
noncomputable def expectedFeasibleImprovement (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) (pFeas : X → ℝ) (x : X) : ℝ :=
  expectedImprovementObj μ zMin mF kF Df yf x * pFeas x

theorem expectedFeasibleImprovement_def (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) (pFeas : X → ℝ) (x : X) :
    expectedFeasibleImprovement μ zMin mF kF Df yf pFeas x =
      expectedImprovementObj μ zMin mF kF Df yf x * pFeas x := by rfl

@[simp, grind =]
theorem expectedFeasibleImprovement_apply (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ) (pFeas : X → ℝ) (x : X) :
    expectedFeasibleImprovement μ zMin mF kF Df yf pFeas x =
      expectedImprovement zMin (integratedObjMean μ mF kF Df yf x)
        (integratedObjStd μ kF Df x) * pFeas x := by rfl

end EFIDefs

/-! ### Enriched Designs -/

section EnrichedDesignDefs

variable {X U ι_f ι_g : Type*} {l : ℕ}

/-- Objective training design enriched by a single candidate point `(xNew, uNew)` (`Option ι_f`). -/
def singleObjEnrichedDesign (Df : ι_f → X × U) (xNew : X) (uNew : U) : Option ι_f → X × U :=
  fun o ↦ Option.elim o (xNew, uNew) Df

theorem singleObjEnrichedDesign_def (Df : ι_f → X × U) (xNew : X) (uNew : U) :
    singleObjEnrichedDesign Df xNew uNew = fun o ↦ Option.elim o (xNew, uNew) Df := by rfl

@[simp, grind =]
theorem singleObjEnrichedDesign_none (Df : ι_f → X × U) (xNew : X) (uNew : U) :
    singleObjEnrichedDesign Df xNew uNew none = (xNew, uNew) := by rfl

@[simp, grind =]
theorem singleObjEnrichedDesign_some (Df : ι_f → X × U) (xNew : X) (uNew : U) (i : ι_f) :
    singleObjEnrichedDesign Df xNew uNew (some i) = Df i := by rfl

/-- Multi-output OAI constraint design enriched by all `l` constraint outputs at a common point
`(xNew, uNew)` (`ι_g ⊕ Fin l`). -/
def blockEnrichedDesign (l : ℕ) (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U) :
    (ι_g ⊕ Fin l) → (X × U) × Fin l :=
  Sum.elim Dg (fun q : Fin l ↦ ((xNew, uNew), q))

theorem blockEnrichedDesign_def (l : ℕ) (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U) :
    blockEnrichedDesign l Dg xNew uNew = Sum.elim Dg (fun q : Fin l ↦ ((xNew, uNew), q)) := by rfl

@[simp, grind =]
theorem blockEnrichedDesign_inl (l : ℕ) (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U)
    (i : ι_g) : blockEnrichedDesign l Dg xNew uNew (Sum.inl i) = Dg i := by rfl

@[simp, grind =]
theorem blockEnrichedDesign_inr (l : ℕ) (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U)
    (q : Fin l) : blockEnrichedDesign l Dg xNew uNew (Sum.inr q) = ((xNew, uNew), q) := by rfl

/-- Multi-output OAI constraint design enriched by constraint-specific uncertain inputs
`uVec : Fin l → U` at `xNew` (`ι_g ⊕ Fin l`). -/
def multiSampleEnrichedDesign (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uVec : Fin l → U) :
    (ι_g ⊕ Fin l) → (X × U) × Fin l :=
  Sum.elim Dg (fun q : Fin l ↦ ((xNew, uVec q), q))

theorem multiSampleEnrichedDesign_def (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uVec : Fin l → U) :
    multiSampleEnrichedDesign Dg xNew uVec =
      Sum.elim Dg (fun q : Fin l ↦ ((xNew, uVec q), q)) := by rfl

/-- Multi-output OAI constraint design enriched by a single constraint `p : Fin l` at `(xNew, uNew)`
(`Option ι_g`). -/
def singleConstraintEnrichedDesign (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U) (p : Fin l) :
    Option ι_g → (X × U) × Fin l :=
  fun o ↦ Option.elim o ((xNew, uNew), p) Dg

theorem singleConstraintEnrichedDesign_def (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U)
    (p : Fin l) :
    singleConstraintEnrichedDesign Dg xNew uNew p =
      fun o ↦ Option.elim o ((xNew, uNew), p) Dg := by rfl

@[simp, grind =]
theorem singleConstraintEnrichedDesign_none (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U)
    (p : Fin l) :
    singleConstraintEnrichedDesign Dg xNew uNew p none = ((xNew, uNew), p) := by rfl

@[simp, grind =]
theorem singleConstraintEnrichedDesign_some (Dg : ι_g → (X × U) × Fin l) (xNew : X) (uNew : U)
    (p : Fin l) (i : ι_g) :
    singleConstraintEnrichedDesign Dg xNew uNew p (some i) = Dg i := by rfl

end EnrichedDesignDefs

/-! ### One-Step-Ahead Objective Improvement Variances -/

section ObjectiveOneStepDefs

variable {X U ι_f : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]

/-- Signed predictive standard-deviation factor `(∫ u, k_F^{(t)}((xTarg, u), (xNew, uNew)) ∂μ) /
√(k_F^{(t)}((xNew, uNew), (xNew, uNew)))` of the updated integrated mean `m_Z^{(t+1)}(xTarg)`. -/
noncomputable def oneStepObjPredStd (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) : ℝ :=
  (∫ u, gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) ∂μ) /
    Real.sqrt (gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew))

theorem oneStepObjPredStd_def (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) :
    oneStepObjPredStd μ kF Df xTarg xNew uNew =
      (∫ u, gpPosteriorCov kF Df 0 (xTarg, u) (xNew, uNew) ∂μ) /
        Real.sqrt (gpPosteriorCov kF Df 0 (xNew, uNew) (xNew, uNew)) := by rfl

/-- Nonnegative predictive variance `v_0 = (oneStepObjPredStd)^2 : ℝ≥0` of the one-step-ahead
integrated objective mean `m_Z^{(t+1)}(xTarg)`. -/
noncomputable def oneStepObjPredVar (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) : ℝ≥0 :=
  Real.toNNReal (oneStepObjPredStd μ kF Df xTarg xNew uNew ^ 2)

theorem oneStepObjPredVar_def (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) :
    oneStepObjPredVar μ kF Df xTarg xNew uNew =
      Real.toNNReal (oneStepObjPredStd μ kF Df xTarg xNew uNew ^ 2) := by rfl

/-- Updated integrated objective standard deviation `σ_Z^{(t+1)}(xTarg)` after enriching `Df` with
`(xNew, uNew)` (independent of the unobserved function evaluation). -/
noncomputable def oneStepObjStd (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) : ℝ :=
  integratedObjStd μ kF (singleObjEnrichedDesign Df xNew uNew) xTarg

theorem oneStepObjStd_def (μ : Measure U) (kF : (X × U) → (X × U) → ℝ)
    (Df : ι_f → X × U) (xTarg xNew : X) (uNew : U) :
    oneStepObjStd μ kF Df xTarg xNew uNew =
      integratedObjStd μ kF (singleObjEnrichedDesign Df xNew uNew) xTarg := by rfl

/-- Stepwise Uncertainty Reduction (SUR) expected one-step-ahead conditional improvement variance
`S_f(xTarg, xNew, uNew) = E[ψ_VI(m_Z^{(t+1)}(xTarg), σ_Z^{(t+1)}(xTarg))]` integrated over the
predictive Gaussian law of `m_Z^{(t+1)}(xTarg)`. -/
noncomputable def oneStepImprovementVarSUR (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (xTarg xNew : X) (uNew : U) : ℝ :=
  ∫ mNext, improvementVariance zMin mNext (oneStepObjStd μ kF Df xTarg xNew uNew)
    ∂gaussianReal (integratedObjMean μ mF kF Df yf xTarg)
      (oneStepObjPredVar μ kF Df xTarg xNew uNew)

theorem oneStepImprovementVarSUR_def (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (xTarg xNew : X) (uNew : U) :
    oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew =
      ∫ mNext, improvementVariance zMin mNext (oneStepObjStd μ kF Df xTarg xNew uNew)
        ∂gaussianReal (integratedObjMean μ mF kF Df yf xTarg)
          (oneStepObjPredVar μ kF Df xTarg xNew uNew) := by rfl

/-- Kriging-Believer one-step-ahead improvement variance
`ψ_VI(m_Z^{(t)}(xTarg), σ_Z^{(t+1)}(xTarg))` obtained when the unobserved evaluation at
`(xNew, uNew)` is imputed by its kriging mean. -/
noncomputable def oneStepImprovementVarKB (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (xTarg xNew : X) (uNew : U) : ℝ :=
  improvementVariance zMin (integratedObjMean μ mF kF Df yf xTarg)
    (oneStepObjStd μ kF Df xTarg xNew uNew)

theorem oneStepImprovementVarKB_def (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (xTarg xNew : X) (uNew : U) :
    oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew uNew =
      improvementVariance zMin (integratedObjMean μ mF kF Df yf xTarg)
        (oneStepObjStd μ kF Df xTarg xNew uNew) := by rfl

end ObjectiveOneStepDefs

/-! ### Pointwise One-Step-Ahead Joint Feasibility Probabilities -/

section PointwiseFeasProbDefs

variable {X U ι_g : Type*} [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}

/-- Kriging-Believer one-step-ahead joint feasibility probability `p(u)` at `(xTarg, u)` after
full-block enrichment at `(xNew, uNew)`. -/
noncomputable def oneStepFeasProbBlock (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew u : U) : ℝ :=
  mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
    (multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u)

theorem oneStepFeasProbBlock_def (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew u : U) :
    oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u =
      mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
        (multiOutputPosteriorCov kG (blockEnrichedDesign l Dg xNew uNew) xTarg u xTarg u) := by rfl

/-- Kriging-Believer one-step-ahead joint feasibility probability under constraint-specific
uncertain inputs `uVec : Fin l → U` at `xNew`. -/
noncomputable def oneStepFeasProbAll (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uVec : Fin l → U) (u : U) : ℝ :=
  mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
    (multiOutputPosteriorCov kG (multiSampleEnrichedDesign Dg xNew uVec) xTarg u xTarg u)

theorem oneStepFeasProbAll_def (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uVec : Fin l → U) (u : U) :
    oneStepFeasProbAll mG kG Dg yg xTarg xNew uVec u =
      mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
        (multiOutputPosteriorCov kG (multiSampleEnrichedDesign Dg xNew uVec) xTarg u xTarg u) := by
  rfl

/-- Kriging-Believer one-step-ahead joint feasibility probability `p(u, p)` under single-constraint
enrichment at `(xNew, uNew, p)`. -/
noncomputable def oneStepFeasProbSingle (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) (u : U) : ℝ :=
  mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
    (multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xNew uNew p) xTarg u xTarg u)

theorem oneStepFeasProbSingle_def (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) (u : U) :
    oneStepFeasProbSingle mG kG Dg yg xTarg xNew uNew p u =
      mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
        (multiOutputPosteriorCov kG (singleConstraintEnrichedDesign Dg xNew uNew p)
          xTarg u xTarg u) := by rfl

end PointwiseFeasProbDefs

/-! ### Integrated Feasibility Variances and Sampling Proxies -/

section IntegratedFeasVarDefs

variable {X U ι_f ι_g : Type*} [MeasurableSpace U] [Fintype ι_f] [DecidableEq ι_f]
  [Fintype ι_g] [DecidableEq ι_g] {l : ℕ}

/-- Step-`t` integrated Bernoulli feasibility indicator variance before enrichment:
`∫ u, p^{(t)}(u) * (1 - p^{(t)}(u)) ∂μ`. -/
noncomputable def currentFeasVar (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg : X) : ℝ :=
  ∫ u, let pu := mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
        (multiOutputPosteriorCov kG Dg xTarg u xTarg u)
      pu * (1 - pu) ∂μ

theorem currentFeasVar_def (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg : X) :
    currentFeasVar μ mG kG Dg yg xTarg =
      ∫ u, let pu := mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg xTarg u)
            (multiOutputPosteriorCov kG Dg xTarg u xTarg u)
          pu * (1 - pu) ∂μ := by rfl

/-- One-step-ahead integrated Bernoulli feasibility variance `S_g(xTarg, xNew, uNew)` under
full-block constraint enrichment at `(xNew, uNew)`. -/
noncomputable def oneStepFeasVarBlock (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) : ℝ :=
  ∫ u, oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u *
    (1 - oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u) ∂μ

theorem oneStepFeasVarBlock_def (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) :
    oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew =
      ∫ u, oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u *
        (1 - oneStepFeasProbBlock mG kG Dg yg xTarg xNew uNew u) ∂μ := by rfl

/-- Multi-sample per-constraint one-step-ahead feasibility variance
`S_g^{all}(xTarg, u_{g_1}, ..., u_{g_l})`. -/
noncomputable def oneStepFeasVarAll (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uVec : Fin l → U) : ℝ :=
  ∫ u, oneStepFeasProbAll mG kG Dg yg xTarg xNew uVec u *
    (1 - oneStepFeasProbAll mG kG Dg yg xTarg xNew uVec u) ∂μ

theorem oneStepFeasVarAll_def (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uVec : Fin l → U) :
    oneStepFeasVarAll μ mG kG Dg yg xTarg xNew uVec =
      ∫ u, oneStepFeasProbAll mG kG Dg yg xTarg xNew uVec u *
        (1 - oneStepFeasProbAll mG kG Dg yg xTarg xNew uVec u) ∂μ := by rfl

/-- Single-constraint one-step-ahead feasibility variance `S_g(xTarg, u_g, p)` for iterative
constraint selection. -/
noncomputable def oneStepFeasVarSingle (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) : ℝ :=
  ∫ u, oneStepFeasProbSingle mG kG Dg yg xTarg xNew uNew p u *
    (1 - oneStepFeasProbSingle mG kG Dg yg xTarg xNew uNew p u) ∂μ

theorem oneStepFeasVarSingle_def (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) :
    oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew uNew p =
      ∫ u, oneStepFeasProbSingle mG kG Dg yg xTarg xNew uNew p u *
        (1 - oneStepFeasProbSingle mG kG Dg yg xTarg xNew uNew p u) ∂μ := by rfl

/-- Reduction in integrated Bernoulli feasibility variance achieved by evaluating constraint `p` at
`(xNew, uNew)`. -/
noncomputable def feasibilityVarReduction (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) : ℝ :=
  currentFeasVar μ mG kG Dg yg xTarg - oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew uNew p

theorem feasibilityVarReduction_def (μ : Measure U) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) (p : Fin l) :
    feasibilityVarReduction μ mG kG Dg yg xTarg xNew uNew p =
      currentFeasVar μ mG kG Dg yg xTarg -
        oneStepFeasVarSingle μ mG kG Dg yg xTarg xNew uNew p := by rfl

/-- Unified one-step-ahead EFI variance proxy `S(xNew, uNew) = S_f^{SUR} * S_g` under Stepwise
Uncertainty Reduction for the objective and Kriging Believer for the multi-output constraints. -/
noncomputable def samplingProxySUR (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) : ℝ :=
  oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew *
    oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew

theorem samplingProxySUR_def (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) :
    samplingProxySUR μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew =
      oneStepImprovementVarSUR μ zMin mF kF Df yf xTarg xNew uNew *
        oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew := by rfl

/-- Unified one-step-ahead EFI variance proxy `S^{KB}(xNew, uNew) = S_f^{KB} * S_g` under Kriging
Believer conditioning for both objective and constraints. -/
noncomputable def samplingProxyKB (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) : ℝ :=
  oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew uNew *
    oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew

theorem samplingProxyKB_def (μ : Measure U) (zMin : ℝ) (mF : X × U → ℝ)
    (kF : (X × U) → (X × U) → ℝ) (Df : ι_f → X × U) (yf : ι_f → ℝ)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (xTarg xNew : X) (uNew : U) :
    samplingProxyKB μ zMin mF kF Df yf mG kG Dg yg xTarg xNew uNew =
      oneStepImprovementVarKB μ zMin mF kF Df yf xTarg xNew uNew *
        oneStepFeasVarBlock μ mG kG Dg yg xTarg xNew uNew := by rfl

end IntegratedFeasVarDefs

/-! ### Multi-Output GP Posterior Trajectory Feasibility Probability -/

section PosteriorTrajectoryFeasibility

section TrajectoryParams

variable {X U ι_g : Type*} [Fintype ι_g] [DecidableEq ι_g] {l M : ℕ}

/-- Joint multi-output GP posterior mean vector on `Fin M × Fin l` for trajectories of `G(x, ·)`
evaluated at uncertainty samples `uSample : Fin M → U`. -/
noncomputable def posteriorTrajectoryMean (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) : EuclideanSpace ℝ (Fin M × Fin l) :=
  WithLp.toLp 2 fun q : Fin M × Fin l ↦ gpPosteriorMean mG kG Dg 0 yg ((x, uSample q.1), q.2)

/-- Coordinatewise evaluation of `posteriorTrajectoryMean`. -/
@[simp, grind =]
theorem posteriorTrajectoryMean_apply (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) (q : Fin M × Fin l) :
    posteriorTrajectoryMean mG kG Dg yg uSample x q =
      mG ((x, uSample q.1), q.2) +
        gpCrossCov kG Dg ((x, uSample q.1), q.2) ⬝ᵥ
          ((gpGramMatrix kG Dg)⁻¹ *ᵥ (yg - fun i ↦ mG (Dg i))) :=
  gpPosteriorMean_zero_apply mG kG Dg yg ((x, uSample q.1), q.2)

/-- Coordinatewise identification between `posteriorTrajectoryMean` and
`multiOutputPosteriorMean`. -/
theorem posteriorTrajectoryMean_eq_multiOutputPosteriorMean (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) (j : Fin M) (p : Fin l) :
    (posteriorTrajectoryMean mG kG Dg yg uSample x).ofLp (j, p) =
      (multiOutputPosteriorMean mG kG Dg yg x (uSample j)).ofLp p := by
  change gpPosteriorMean mG kG Dg 0 yg ((x, uSample j), p) = _
  rw [multiOutputPosteriorMean_eq_gpPosteriorMean]

/-- Joint multi-output GP posterior covariance matrix on `(Fin M × Fin l) × (Fin M × Fin l)` for
trajectories of `G(x, ·)` evaluated at uncertainty samples `uSample : Fin M → U`. -/
noncomputable def posteriorTrajectoryCov (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (uSample : Fin M → U) (x : X) :
    Matrix (Fin M × Fin l) (Fin M × Fin l) ℝ :=
  Matrix.of fun q q' : Fin M × Fin l ↦
    gpPosteriorCov kG Dg 0 ((x, uSample q.1), q.2) ((x, uSample q'.1), q'.2)

/-- Entrywise evaluation of `posteriorTrajectoryCov`. -/
@[simp, grind =]
theorem posteriorTrajectoryCov_apply (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (uSample : Fin M → U) (x : X) (q q' : Fin M × Fin l) :
    posteriorTrajectoryCov kG Dg uSample x q q' =
      kG ((x, uSample q.1), q.2) ((x, uSample q'.1), q'.2) -
        gpCrossCov kG Dg ((x, uSample q.1), q.2) ⬝ᵥ
          ((gpGramMatrix kG Dg)⁻¹ *ᵥ gpCrossCov kG Dg ((x, uSample q'.1), q'.2)) :=
  gpPosteriorCov_zero_apply kG Dg ((x, uSample q.1), q.2) ((x, uSample q'.1), q'.2)

/-- Blockwise identification between `posteriorTrajectoryCov` and `multiOutputPosteriorCov`. -/
theorem posteriorTrajectoryCov_eq_multiOutputPosteriorCov
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (uSample : Fin M → U) (x : X) (j j' : Fin M) (p p' : Fin l) :
    posteriorTrajectoryCov kG Dg uSample x (j, p) (j', p') =
      multiOutputPosteriorCov kG Dg x (uSample j) x (uSample j') p p' := by
  change gpPosteriorCov kG Dg 0 ((x, uSample j), p) ((x, uSample j'), p') = _
  rw [multiOutputPosteriorCov_eq_gpPosteriorCov]

/-- Symmetry of the joint trajectory posterior covariance matrix when `kG` is symmetric. -/
theorem isSymm_posteriorTrajectoryCov {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hsymm : ∀ s t, kG s t = kG t s) (Dg : ι_g → (X × U) × Fin l) (uSample : Fin M → U) (x : X) :
    (posteriorTrajectoryCov kG Dg uSample x).IsSymm := by
  ext q q'
  rw [Matrix.transpose_apply]
  change gpPosteriorCov kG Dg 0 ((x, uSample q'.1), q'.2) ((x, uSample q.1), q.2) =
    gpPosteriorCov kG Dg 0 ((x, uSample q.1), q.2) ((x, uSample q'.1), q'.2)
  exact gpPosteriorCov_symm hsymm Dg 0 _ _

/-- Positive semidefiniteness of `posteriorTrajectoryCov` whenever `kG` is a covariance kernel and
`gpGramMatrix kG Dg` is positive definite. -/
theorem posSemidef_posteriorTrajectoryCov {kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ}
    (hkG : IsCovarianceKernel kG) {Dg : ι_g → (X × U) × Fin l}
    (hDg : (gpGramMatrix kG Dg).PosDef) (uSample : Fin M → U) (x : X) :
    (posteriorTrajectoryCov kG Dg uSample x).PosSemidef := by
  have hgram : posteriorTrajectoryCov kG Dg uSample x =
      gpGramMatrix (gpPosteriorCov kG Dg 0)
        (fun q : Fin M × Fin l ↦ ((x, uSample q.1), q.2)) := by
    ext q q'
    rw [gpGramMatrix_apply]
    rfl
  rw [hgram]
  exact gpGramMatrix_posSemidef (isCovarianceKernel_gpPosteriorCov_zero hkG hDg) _

end TrajectoryParams

/-- Empirical trajectory feasibility event
`{y | 1 - α - M⁻¹ * ∑ j, 1_{∀ p, y (j, p) ≤ 0} ≤ 0}` in `EuclideanSpace ℝ (Fin M × Fin l)`. -/
def posteriorTrajectoryFeasibleEvent (l M : ℕ) (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin M × Fin l)) := by
  classical
  exact {y | 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
    (if ∀ p : Fin l, y.ofLp (j, p) ≤ 0 then (1 : ℝ) else 0) ≤ 0}

/-- Membership characterization of `posteriorTrajectoryFeasibleEvent`. -/
theorem mem_posteriorTrajectoryFeasibleEvent_iff {l M : ℕ} {α : ℝ}
    {y : EuclideanSpace ℝ (Fin M × Fin l)} :
    y ∈ posteriorTrajectoryFeasibleEvent l M α ↔
      by
        classical
        exact 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, y.ofLp (j, p) ≤ 0 then (1 : ℝ) else 0) ≤ 0 := by rfl

/-- Borel measurability of `posteriorTrajectoryFeasibleEvent`. -/
@[measurability]
theorem measurableSet_posteriorTrajectoryFeasibleEvent (l M : ℕ) (α : ℝ) :
    MeasurableSet (posteriorTrajectoryFeasibleEvent l M α) := by
  classical
  have hj_meas : ∀ j : Fin M,
      Measurable (fun y : EuclideanSpace ℝ (Fin M × Fin l) ↦
        if ∀ p : Fin l, y.ofLp (j, p) ≤ 0 then (1 : ℝ) else 0) := fun j ↦ by
    let Aj : Set (EuclideanSpace ℝ (Fin M × Fin l)) :=
      ⋂ p : Fin l, {y : EuclideanSpace ℝ (Fin M × Fin l) | y.ofLp (j, p) ≤ 0}
    have hAj : MeasurableSet Aj :=
      MeasurableSet.iInter fun p ↦
        measurableSet_le (PiLp.continuous_apply 2 _ (j, p)).measurable measurable_const
    have heq : (fun y : EuclideanSpace ℝ (Fin M × Fin l) ↦
        if ∀ p : Fin l, y.ofLp (j, p) ≤ 0 then (1 : ℝ) else 0) =
        Aj.indicator (1 : EuclideanSpace ℝ (Fin M × Fin l) → ℝ) := by
      ext y; by_cases h : ∀ p : Fin l, y.ofLp (j, p) ≤ 0 <;> simp [Aj, h]
    exact heq ▸ measurable_const.indicator hAj
  exact measurableSet_le
    (measurable_const.sub ((Finset.measurable_sum _ fun j _ ↦ hj_meas j).const_mul _))
    measurable_const

/-- Monotonicity of `posteriorTrajectoryFeasibleEvent` in the risk tolerance `α`: larger `α`
relaxes the threshold `1 - α`, enlarging the feasible trajectory event. -/
@[gcongr]
theorem posteriorTrajectoryFeasibleEvent_mono {l M : ℕ} {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    posteriorTrajectoryFeasibleEvent l M α₁ ⊆ posteriorTrajectoryFeasibleEvent l M α₂ := by
  classical
  intro y hy
  rw [mem_posteriorTrajectoryFeasibleEvent_iff] at hy ⊢
  linarith

private lemma multivariateGaussian_zero_cov {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : EuclideanSpace ℝ κ) :
    multivariateGaussian m (0 : Matrix κ κ ℝ) = Measure.dirac m := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_multivariateGaussian Matrix.PosSemidef.zero, charFun_dirac]
  simp [real_inner_comm]

section TrajectoryProbAPI

variable {X U ι_g : Type*} [Fintype ι_g] [DecidableEq ι_g] {l M : ℕ}

/-- Exact finite-dimensional multi-output GP posterior trajectory feasibility probability
`ℙ(C_M^{(t)}(x) ≤ 0)` under the joint Gaussian posterior law at uncertainty samples
`uSample : Fin M → U` (Eq. `\eqref{eq:EFI3}` & Appendix C, lines 1260–1267). -/
noncomputable def posteriorTrajectoryFeasibleProb (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) : ℝ :=
  (multivariateGaussian (posteriorTrajectoryMean mG kG Dg yg uSample x)
    (posteriorTrajectoryCov kG Dg uSample x)).real (posteriorTrajectoryFeasibleEvent l M α)

/-- `posteriorTrajectoryFeasibleProb` always lies in `[0, 1]`. -/
theorem posteriorTrajectoryFeasibleProb_mem_Icc (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) :
    posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ⟩

/-- Nonnegativity of `posteriorTrajectoryFeasibleProb`. -/
theorem posteriorTrajectoryFeasibleProb_nonneg (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) :
    0 ≤ posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x :=
  (posteriorTrajectoryFeasibleProb_mem_Icc α mG kG Dg yg uSample x).1

/-- Upper bound `posteriorTrajectoryFeasibleProb ≤ 1`. -/
theorem posteriorTrajectoryFeasibleProb_le_one (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) :
    posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x ≤ 1 :=
  (posteriorTrajectoryFeasibleProb_mem_Icc α mG kG Dg yg uSample x).2

/-- Monotonicity of `posteriorTrajectoryFeasibleProb` with respect to the risk tolerance `α`. -/
@[gcongr]
theorem posteriorTrajectoryFeasibleProb_mono_alpha {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) :
    posteriorTrajectoryFeasibleProb α₁ mG kG Dg yg uSample x ≤
      posteriorTrajectoryFeasibleProb α₂ mG kG Dg yg uSample x :=
  measureReal_mono (posteriorTrajectoryFeasibleEvent_mono hα)

/-- Deterministic (zero-covariance) specialization of `posteriorTrajectoryFeasibleProb`: when
`posteriorTrajectoryCov` vanishes, the probability reduces to the `{0, 1}` indicator of whether
the empirical feasibility rate of the posterior mean meets `1 - α`. -/
theorem posteriorTrajectoryFeasibleProb_of_zero_cov (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X)
    (hcov : posteriorTrajectoryCov kG Dg uSample x = 0) :
    posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x = by
      classical
      exact if 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG Dg yg x (uSample j)).ofLp p ≤ 0
            then (1 : ℝ) else 0) ≤ 0
        then 1 else 0 := by
  classical
  rw [posteriorTrajectoryFeasibleProb, hcov, multivariateGaussian_zero_cov, Measure.real,
    Measure.dirac_apply' _ (measurableSet_posteriorTrajectoryFeasibleEvent l M α)]
  have hmem : posteriorTrajectoryMean mG kG Dg yg uSample x ∈
      posteriorTrajectoryFeasibleEvent l M α ↔
      1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
        (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG Dg yg x (uSample j)).ofLp p ≤ 0
          then (1 : ℝ) else 0) ≤ 0 := by
    rw [mem_posteriorTrajectoryFeasibleEvent_iff]
    simp_rw [posteriorTrajectoryMean_eq_multiOutputPosteriorMean]
  by_cases h : 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
      (if ∀ p : Fin l, (multiOutputPosteriorMean mG kG Dg yg x (uSample j)).ofLp p ≤ 0
        then (1 : ℝ) else 0) ≤ 0
  · rw [Set.indicator_of_mem (hmem.mpr h), Pi.one_apply, ENNReal.toReal_one,
      ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
  · rw [Set.indicator_of_notMem (mt hmem.mp h), ENNReal.toReal_zero,
      ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

/-- Law-based probability identity: for any random field `G : Ω → U → Fin l → ℝ` whose values on
`uSample` follow the multi-output GP posterior Gaussian law, the event probability under `P` equals
`posteriorTrajectoryFeasibleProb`. -/
theorem posteriorTrajectoryFeasibleProb_eq_measureReal_hasLaw {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (α : ℝ) (mG : (X × U) × Fin l → ℝ)
    (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ) (Dg : ι_g → (X × U) × Fin l)
    (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X) (G : Ω → U → Fin l → ℝ)
    (hLaw : HasLaw
      (fun ω ↦ WithLp.toLp 2 (fun q : Fin M × Fin l ↦ G ω (uSample q.1) q.2))
      (multivariateGaussian (posteriorTrajectoryMean mG kG Dg yg uSample x)
        (posteriorTrajectoryCov kG Dg uSample x)) P) :
    P.real {ω | by
        classical
        exact 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
          (if ∀ p : Fin l, G ω (uSample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0} =
      posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x := by
  classical
  have hpre : {ω | 1 - α - (M : ℝ)⁻¹ * ∑ j : Fin M,
        (if ∀ p : Fin l, G ω (uSample j) p ≤ 0 then (1 : ℝ) else 0) ≤ 0} =
      (fun ω ↦ WithLp.toLp 2 (fun q : Fin M × Fin l ↦ G ω (uSample q.1) q.2)) ⁻¹'
        posteriorTrajectoryFeasibleEvent l M α := by
    ext ω
    rw [Set.mem_preimage, mem_posteriorTrajectoryFeasibleEvent_iff]
    rfl
  rw [hpre, posteriorTrajectoryFeasibleProb, ← hLaw.map_eq, Measure.real, Measure.real,
    Measure.map_apply_of_aemeasurable hLaw.aemeasurable
      (measurableSet_posteriorTrajectoryFeasibleEvent l M α)]

/-- Unbiasedness of the Appendix C double-loop Monte Carlo estimator with respect to the exact
finite-sample multi-output GP posterior trajectory feasibility probability. -/
theorem integral_mcTrajectoryFeasibleProb_eq_posteriorTrajectoryFeasibleProb {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ} (hN : 0 < N) (α : ℝ)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (uSample : Fin M → U) (x : X)
    (G_sim : Fin N → Ω → U → Fin l → ℝ)
    (hmeas : ∀ (k : Fin N) (j : Fin M) (p : Fin l),
      Measurable fun ω ↦ G_sim k ω (uSample j) p)
    (hLaw : ∀ k : Fin N, HasLaw
      (fun ω ↦ WithLp.toLp 2 (fun q : Fin M × Fin l ↦ G_sim k ω (uSample q.1) q.2))
      (multivariateGaussian (posteriorTrajectoryMean mG kG Dg yg uSample x)
        (posteriorTrajectoryCov kG Dg uSample x)) P) :
    ∫ ω, mcTrajectoryFeasibleProb α (fun k ↦ G_sim k ω) uSample ∂P =
      posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x :=
  integral_mcTrajectoryFeasibleProb_eq P hN α G_sim uSample hmeas fun k ↦
    posteriorTrajectoryFeasibleProb_eq_measureReal_hasLaw P α mG kG Dg yg uSample x (G_sim k)
      (hLaw k)

/-- Single-sample specialization (`M = 1`): for `0 ≤ α < 1` and a positive-semidefinite trajectory
covariance matrix, `posteriorTrajectoryFeasibleProb` collapses to the pointwise multivariate
Gaussian lower-orthant CDF `mvnLowerOrthantCDF` at `(x, uSample 0)`. -/
theorem posteriorTrajectoryFeasibleProb_fin_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (mG : (X × U) × Fin l → ℝ) (kG : ((X × U) × Fin l) → ((X × U) × Fin l) → ℝ)
    (Dg : ι_g → (X × U) × Fin l) (yg : ι_g → ℝ) (uSample : Fin 1 → U) (x : X)
    (hPos : (posteriorTrajectoryCov kG Dg uSample x).PosSemidef) :
    posteriorTrajectoryFeasibleProb α mG kG Dg yg uSample x =
      mvnLowerOrthantCDF (multiOutputPosteriorMean mG kG Dg yg x (uSample 0))
        (multiOutputPosteriorCov kG Dg x (uSample 0) x (uSample 0)) := by
  classical
  let e : EuclideanSpace ℝ (Fin 1 × Fin l) → EuclideanSpace ℝ (Fin l) :=
    fun y ↦ WithLp.toLp 2 (fun p : Fin l ↦ y.ofLp (0, p))
  let eInv : EuclideanSpace ℝ (Fin l) → EuclideanSpace ℝ (Fin 1 × Fin l) :=
    fun t ↦ WithLp.toLp 2 (fun q : Fin 1 × Fin l ↦ t.ofLp q.2)
  have he_meas : Measurable e :=
    (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun p ↦ (PiLp.continuous_apply 2 _ (0, p)).measurable)
  have hinner : ∀ (y : EuclideanSpace ℝ (Fin 1 × Fin l)) (t : EuclideanSpace ℝ (Fin l)),
      inner ℝ (e y) t = inner ℝ y (eInv t) := by
    intro y t
    rw [PiLp.inner_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
  have hPos_single : (multiOutputPosteriorCov kG Dg x (uSample 0) x (uSample 0)).PosSemidef := by
    have hsub : multiOutputPosteriorCov kG Dg x (uSample 0) x (uSample 0) =
        (posteriorTrajectoryCov kG Dg uSample x).submatrix (fun p : Fin l ↦ ((0 : Fin 1), p))
          (fun p : Fin l ↦ ((0 : Fin 1), p)) := by
      ext p p'
      rw [Matrix.submatrix_apply, posteriorTrajectoryCov_eq_multiOutputPosteriorCov]
    rw [hsub]
    exact hPos.submatrix _
  have hmap : (multivariateGaussian (posteriorTrajectoryMean mG kG Dg yg uSample x)
      (posteriorTrajectoryCov kG Dg uSample x)).map e =
      multivariateGaussian (multiOutputPosteriorMean mG kG Dg yg x (uSample 0))
        (multiOutputPosteriorCov kG Dg x (uSample 0) x (uSample 0)) := by
    apply Measure.ext_of_charFun
    ext t
    rw [charFun_apply, integral_map he_meas.aemeasurable (by fun_prop)]
    have hchar_map : ∫ y, Complex.exp ((inner ℝ (e y) t : ℝ) * Complex.I)
        ∂multivariateGaussian (posteriorTrajectoryMean mG kG Dg yg uSample x)
          (posteriorTrajectoryCov kG Dg uSample x) =
        charFun (multivariateGaussian (posteriorTrajectoryMean mG kG Dg yg uSample x)
          (posteriorTrajectoryCov kG Dg uSample x)) (eInv t) := by
      rw [charFun_apply]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [hinner]
    rw [hchar_map, charFun_multivariateGaussian hPos, charFun_multivariateGaussian hPos_single]
    congr 1
    have he_mean : e (posteriorTrajectoryMean mG kG Dg yg uSample x) =
        multiOutputPosteriorMean mG kG Dg yg x (uSample 0) := by
      ext p
      exact posteriorTrajectoryMean_eq_multiOutputPosteriorMean mG kG Dg yg uSample x 0 p
    have hmean_eq : inner ℝ (eInv t) (posteriorTrajectoryMean mG kG Dg yg uSample x) =
        inner ℝ t (multiOutputPosteriorMean mG kG Dg yg x (uSample 0)) := by
      rw [real_inner_comm, ← hinner, he_mean, real_inner_comm]
    have hquad_eq : (eInv t).ofLp ⬝ᵥ (posteriorTrajectoryCov kG Dg uSample x *ᵥ (eInv t).ofLp) =
        t.ofLp ⬝ᵥ (multiOutputPosteriorCov kG Dg x (uSample 0) x (uSample 0) *ᵥ t.ofLp) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one]
      refine Finset.sum_congr rfl fun p _ ↦ congrArg (t.ofLp p * ·) ?_
      refine Finset.sum_congr rfl fun p' _ ↦ ?_
      rw [posteriorTrajectoryCov_eq_multiOutputPosteriorCov]
    rw [hmean_eq, hquad_eq]
  have hpre : posteriorTrajectoryFeasibleEvent l 1 α = e ⁻¹' mvnLowerOrthantEvent l := by
    ext y
    rw [mem_posteriorTrajectoryFeasibleEvent_iff, Set.mem_preimage, mem_mvnLowerOrthantEvent_iff]
    simp only [Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    change (1 - α - (if ∀ p : Fin l, y.ofLp (0, p) ≤ 0 then (1 : ℝ) else 0) ≤ 0) ↔
      ∀ p : Fin l, y.ofLp (0, p) ≤ 0
    by_cases h : ∀ p : Fin l, y.ofLp (0, p) ≤ 0
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
      exact ⟨fun _ ↦ h, fun _ ↦ by linarith⟩
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
      exact ⟨fun hle ↦ by linarith, fun h' ↦ (h h').elim⟩
  rw [posteriorTrajectoryFeasibleProb, mvnLowerOrthantCDF_def, ← hmap,
    map_measureReal_apply he_meas (measurableSet_mvnLowerOrthantEvent l), hpre]

end TrajectoryProbAPI

end PosteriorTrajectoryFeasibility

end Papers.arxiv_2204_00527
