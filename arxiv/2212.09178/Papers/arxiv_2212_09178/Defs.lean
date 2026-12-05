module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Support
   Vector Regression: Risk Quadrangle Framework", arXiv:2212.09178 (v1),
   https://arxiv.org/abs/2212.09178v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Decision.QuadrangleRegression
public import PaperLib.Probability.Decision.SuperquantileDuality
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Core Definitions for SVR in the Risk Quadrangle Framework

Shared canonical definitions and evaluation APIs for Anton Malandii and Stan Uryasev,
*Support Vector Regression: Risk Quadrangle Framework* (`arXiv:2212.09178v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2212_09178.rvLowerQuantileEReal`,
  `Papers.arxiv_2212_09178.rvUpperQuantileEReal`,
  `Papers.arxiv_2212_09178.rvQuantileInterval`,
  `Papers.arxiv_2212_09178.rvSuperquantileEReal`: random-variable lower/upper endpoint quantiles,
  set-valued quantile intervals, and extended-real Conditional Value-at-Risk (`α ∈ [0, 1]`).
* `Papers.arxiv_2212_09178.scaledCVaRNormEReal`, `Papers.arxiv_2212_09178.scaledCVaRNorm`,
  `Papers.arxiv_2212_09178.cvarNorm`: scaled and non-scaled CVaR norms.
* `Papers.arxiv_2212_09178.cvarNormStatistic`, `Papers.arxiv_2212_09178.cvarNormRiskReal`,
  `Papers.arxiv_2212_09178.cvarNormDeviationReal`, `Papers.arxiv_2212_09178.cvarNormRegretReal`,
  `Papers.arxiv_2212_09178.cvarNormErrorReal`, `Papers.arxiv_2212_09178.cvarNormRisk`,
  `Papers.arxiv_2212_09178.cvarNormDeviation`, `Papers.arxiv_2212_09178.cvarNormRegret`,
  `Papers.arxiv_2212_09178.cvarNormError`: CVaR Norm Quadrangle functionals on `Lp ℝ 2 P`.
* `Papers.arxiv_2212_09178.vapnikLoss`, `Papers.arxiv_2212_09178.vapnikErrorReal`,
  `Papers.arxiv_2212_09178.vapnikError`, `Papers.arxiv_2212_09178.vapnikRegret`,
  `Papers.arxiv_2212_09178.vapnikDeviation`, `Papers.arxiv_2212_09178.vapnikRisk`,
  `Papers.arxiv_2212_09178.vapnikStatistic`, `Papers.arxiv_2212_09178.vapnikAlphaSet`,
  `Papers.arxiv_2212_09178.vapnikShiftedQuantileStatistic`: Vapnik `ε`-insensitive error and
  Quantile Symmetric Average Quadrangle functionals.
* `Papers.arxiv_2212_09178.linearSlopeResidual`, `Papers.arxiv_2212_09178.linearResidual`,
  `Papers.arxiv_2212_09178.empiricalSampleMeasure`,
  `Papers.arxiv_2212_09178.empiricalEpsSVRObj`,
  `Papers.arxiv_2212_09178.stochEpsSVRObj`, `Papers.arxiv_2212_09178.stochNuSVREpsObj`,
  `Papers.arxiv_2212_09178.stochNuSVRObj`: empirical and stochastic `ε`-SVR and `ν`-SVR
  formulations on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2212_09178.empiricalCVaRWeightSet`,
  `Papers.arxiv_2212_09178.stableRegressionWeightSet`,
  `Papers.arxiv_2212_09178.empiricalScaledCVaRNorm`,
  `Papers.arxiv_2212_09178.primalMatrixSVRObj`, `Papers.arxiv_2212_09178.dualSVRFeasibleSet`,
  `Papers.arxiv_2212_09178.dualKernelSVRObj`, `Papers.arxiv_2212_09178.libsvmDualFeasibleSet`,
  `Papers.arxiv_2212_09178.libsvmDualSVRObj`: distributionally robust, primal-dual matrix, and
  kernelized SVR formulations.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.09178v1`):
* Section 2.
* Section 3.
* Section 4.

## Formalization notes

See `Papers/arxiv_2212_09178/README.md` (`## Formalization Notes`) for verified compiled-source
discrepancies (notably the set-valued intersection vs Minkowski-sum statistic in
`vapnikShiftedQuantileStatistic`).
-/

public section

namespace Papers.arxiv_2212_09178

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

section QuantileAndCVaR
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended-real lower quantile `q_α^-(X)` of `X : Ω → ℝ` under `P` via pushforward `P.map X`. -/
noncomputable def rvLowerQuantileEReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : EReal :=
  lowerQuantileEReal (P.map X) α

theorem rvLowerQuantileEReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvLowerQuantileEReal P α X = lowerQuantileEReal (P.map X) α := by rfl

@[simp, grind =]
theorem rvLowerQuantileEReal_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvLowerQuantileEReal P α X = lowerQuantileEReal (P.map X) α := by rfl

/-- Extended-real upper quantile `q_α^+(X)` of `X : Ω → ℝ` under `P` via pushforward `P.map X`. -/
noncomputable def rvUpperQuantileEReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : EReal :=
  upperQuantileEReal (P.map X) α

theorem rvUpperQuantileEReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvUpperQuantileEReal P α X = upperQuantileEReal (P.map X) α := by rfl

@[simp, grind =]
theorem rvUpperQuantileEReal_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvUpperQuantileEReal P α X = upperQuantileEReal (P.map X) α := by rfl

/-- Set-valued quantile interval `q_α(X) = [q_α^-(X), q_α^+(X)] ∩ ℝ` of `X` under `P`. -/
noncomputable def rvQuantileInterval (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : Set ℝ :=
  erealQuantileInterval (P.map X) α

theorem rvQuantileInterval_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvQuantileInterval P α X = erealQuantileInterval (P.map X) α := by rfl

@[simp, grind =]
theorem mem_rvQuantileInterval_iff {P : Measure Ω} {α : ℝ} {X : Ω → ℝ} {c : ℝ} :
    c ∈ rvQuantileInterval P α X ↔ c ∈ erealQuantileInterval (P.map X) α := by rfl

/-- Minkowski sum `A + B = {u + v | u ∈ A ∧ v ∈ B}` of two real subsets (quantile intervals). -/
def quantileSetAdd (A B : Set ℝ) : Set ℝ :=
  {z : ℝ | ∃ u ∈ A, ∃ v ∈ B, u + v = z}

theorem quantileSetAdd_def (A B : Set ℝ) :
    quantileSetAdd A B = {z : ℝ | ∃ u ∈ A, ∃ v ∈ B, u + v = z} := by rfl

@[simp, grind =]
theorem mem_quantileSetAdd_iff {A B : Set ℝ} {z : ℝ} :
    z ∈ quantileSetAdd A B ↔ ∃ u ∈ A, ∃ v ∈ B, u + v = z := by rfl

/-- Scalar multiple `c • A = {c * w | w ∈ A}` of a real subset (quantile interval). -/
def quantileSetScale (c : ℝ) (A : Set ℝ) : Set ℝ :=
  {z : ℝ | ∃ w ∈ A, c * w = z}

theorem quantileSetScale_def (c : ℝ) (A : Set ℝ) :
    quantileSetScale c A = {z : ℝ | ∃ w ∈ A, c * w = z} := by rfl

@[simp, grind =]
theorem mem_quantileSetScale_iff {c : ℝ} {A : Set ℝ} {z : ℝ} :
    z ∈ quantileSetScale c A ↔ ∃ w ∈ A, c * w = z := by rfl

/-- Extended-real Conditional Value-at-Risk `q̄_α(X)` on `α ∈ [0, 1]`, agreeing with
`rvExpectedShortfall P α X` for `α < 1` (so `q̄_0(X) = E[X]`) and `essSup X` for `1 ≤ α`. -/
noncomputable def rvSuperquantileEReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : EReal :=
  if α < 1 then (rvExpectedShortfall P α X : EReal)
  else essSup (fun ω ↦ (X ω : EReal)) P

theorem rvSuperquantileEReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    rvSuperquantileEReal P α X =
      if α < 1 then (rvExpectedShortfall P α X : EReal)
      else essSup (fun ω ↦ (X ω : EReal)) P := by rfl

@[simp, grind =]
theorem rvSuperquantileEReal_of_lt_one (P : Measure Ω) {α : ℝ} (hα : α < 1) (X : Ω → ℝ) :
    rvSuperquantileEReal P α X = (rvExpectedShortfall P α X : EReal) := by
  simp [rvSuperquantileEReal_def, hα]

@[simp, grind =]
theorem rvSuperquantileEReal_of_one_le (P : Measure Ω) {α : ℝ} (hα : 1 ≤ α) (X : Ω → ℝ) :
    rvSuperquantileEReal P α X = essSup (fun ω ↦ (X ω : EReal)) P := by
  simp [rvSuperquantileEReal_def, not_lt_of_ge hα]

/-- Extended-real scaled CVaR norm `⟪X⟫_α^S = q̄_α(|X|)` for `α ∈ [0, 1]`. -/
noncomputable def scaledCVaRNormEReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : EReal :=
  rvSuperquantileEReal P α (fun ω ↦ |X ω|)

theorem scaledCVaRNormEReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    scaledCVaRNormEReal P α X = rvSuperquantileEReal P α (fun ω ↦ |X ω|) := by rfl

@[simp, grind =]
theorem scaledCVaRNormEReal_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    scaledCVaRNormEReal P α X = rvSuperquantileEReal P α (fun ω ↦ |X ω|) := by rfl

/-- Real-valued scaled CVaR norm `⟪X⟫_α^S = q̄_α(|X|)` for `α ∈ [0, 1)`. -/
noncomputable def scaledCVaRNorm (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  rvExpectedShortfall P α (fun ω ↦ |X ω|)

theorem scaledCVaRNorm_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    scaledCVaRNorm P α X = rvExpectedShortfall P α (fun ω ↦ |X ω|) := by rfl

@[simp, grind =]
theorem scaledCVaRNorm_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    scaledCVaRNorm P α X = rvExpectedShortfall P α (fun ω ↦ |X ω|) := by rfl

/-- Non-scaled CVaR norm `⟪X⟫_α = (1 - α) * q̄_α(|X|)` for `α ∈ [0, 1)`. -/
noncomputable def cvarNorm (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  (1 - α) * rvExpectedShortfall P α (fun ω ↦ |X ω|)

theorem cvarNorm_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNorm P α X = (1 - α) * rvExpectedShortfall P α (fun ω ↦ |X ω|) := by rfl

@[simp, grind =]
theorem cvarNorm_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNorm P α X = (1 - α) * rvExpectedShortfall P α (fun ω ↦ |X ω|) := by rfl

end QuantileAndCVaR

section QuadrangleFunctionals
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Symmetric quantile-average statistic `S_α(X) = (1/2) (q_{(1-α)/2}(X) + q_{(1+α)/2}(X))`. -/
noncomputable def cvarNormStatistic (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : Set ℝ :=
  quantileSetScale (1 / 2)
    (quantileSetAdd (rvQuantileInterval P ((1 - α) / 2) X) (rvQuantileInterval P ((1 + α) / 2) X))

theorem cvarNormStatistic_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormStatistic P α X =
      quantileSetScale (1 / 2)
        (quantileSetAdd (rvQuantileInterval P ((1 - α) / 2) X)
          (rvQuantileInterval P ((1 + α) / 2) X)) := by rfl

@[simp, grind =]
theorem mem_cvarNormStatistic_iff {P : Measure Ω} {α : ℝ} {X : Ω → ℝ} {c : ℝ} :
    c ∈ cvarNormStatistic P α X ↔
      ∃ u ∈ rvQuantileInterval P ((1 - α) / 2) X,
        ∃ v ∈ rvQuantileInterval P ((1 + α) / 2) X, (u + v) / 2 = c := by
  rw [cvarNormStatistic_def, mem_quantileSetScale_iff]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rcases mem_quantileSetAdd_iff.mp hw with ⟨u, hu, v, hv, rfl⟩
    exact ⟨u, hu, v, hv, by ring⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨u + v, mem_quantileSetAdd_iff.mpr ⟨u, hu, v, hv, rfl⟩, by ring⟩

/-- Real-valued CVaR Norm Quadrangle risk functional
`R_α(X) = ((1 + α) q̄_{(1-α)/2}(X) + (1 - α) q̄_{(1+α)/2}(X)) / 2`. -/
noncomputable def cvarNormRiskReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  ((1 + α) * rvExpectedShortfall P ((1 - α) / 2) X +
    (1 - α) * rvExpectedShortfall P ((1 + α) / 2) X) / 2

theorem cvarNormRiskReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormRiskReal P α X =
      ((1 + α) * rvExpectedShortfall P ((1 - α) / 2) X +
        (1 - α) * rvExpectedShortfall P ((1 + α) / 2) X) / 2 := by rfl

@[simp, grind =]
theorem cvarNormRiskReal_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormRiskReal P α X =
      ((1 + α) * rvExpectedShortfall P ((1 - α) / 2) X +
        (1 - α) * rvExpectedShortfall P ((1 + α) / 2) X) / 2 := by rfl

/-- Real-valued CVaR Norm Quadrangle deviation functional `D_α(X) = R_α(X - E[X])`. -/
noncomputable def cvarNormDeviationReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  cvarNormRiskReal P α (fun ω ↦ X ω - ∫ ω', X ω' ∂P)

theorem cvarNormDeviationReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormDeviationReal P α X = cvarNormRiskReal P α (fun ω ↦ X ω - ∫ ω', X ω' ∂P) := by rfl

@[simp, grind =]
theorem cvarNormDeviationReal_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormDeviationReal P α X = cvarNormRiskReal P α (fun ω ↦ X ω - ∫ ω', X ω' ∂P) := by rfl

/-- Real-valued CVaR Norm Quadrangle regret functional `V_α(X) = ⟪X⟫_α + E[X]`. -/
noncomputable def cvarNormRegretReal (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) : ℝ :=
  cvarNorm P α X + ∫ ω, X ω ∂P

theorem cvarNormRegretReal_def (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormRegretReal P α X = cvarNorm P α X + ∫ ω, X ω ∂P := by rfl

@[simp, grind =]
theorem cvarNormRegretReal_apply (P : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    cvarNormRegretReal P α X = cvarNorm P α X + ∫ ω, X ω ∂P := by rfl

/-- Extended-real CVaR Norm Quadrangle risk functional on `Lp ℝ 2 P`. -/
noncomputable def cvarNormRisk (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) : EReal :=
  (cvarNormRiskReal P α X : EReal)

theorem cvarNormRisk_def (P : Measure Ω) (α : ℝ) :
    cvarNormRisk P α = fun X : Lp ℝ 2 P ↦ (cvarNormRiskReal P α X : EReal) := by rfl

@[simp, grind =]
theorem cvarNormRisk_apply (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) :
    cvarNormRisk P α X = (cvarNormRiskReal P α X : EReal) := by rfl

/-- Extended-real CVaR Norm Quadrangle deviation functional on `Lp ℝ 2 P`. -/
noncomputable def cvarNormDeviation (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) : EReal :=
  (cvarNormDeviationReal P α X : EReal)

theorem cvarNormDeviation_def (P : Measure Ω) (α : ℝ) :
    cvarNormDeviation P α = fun X : Lp ℝ 2 P ↦ (cvarNormDeviationReal P α X : EReal) := by rfl

@[simp, grind =]
theorem cvarNormDeviation_apply (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) :
    cvarNormDeviation P α X = (cvarNormDeviationReal P α X : EReal) := by rfl

/-- Extended-real CVaR Norm Quadrangle regret functional on `Lp ℝ 2 P`. -/
noncomputable def cvarNormRegret (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) : EReal :=
  (cvarNormRegretReal P α X : EReal)

theorem cvarNormRegret_def (P : Measure Ω) (α : ℝ) :
    cvarNormRegret P α = fun X : Lp ℝ 2 P ↦ (cvarNormRegretReal P α X : EReal) := by rfl

@[simp, grind =]
theorem cvarNormRegret_apply (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) :
    cvarNormRegret P α X = (cvarNormRegretReal P α X : EReal) := by rfl

/-- Extended-real CVaR Norm Quadrangle error functional `E_α(X) = ⟪X⟫_α` on `Lp ℝ 2 P`. -/
noncomputable def cvarNormError (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) : EReal :=
  (cvarNorm P α X : EReal)

theorem cvarNormError_def (P : Measure Ω) (α : ℝ) :
    cvarNormError P α = fun X : Lp ℝ 2 P ↦ (cvarNorm P α X : EReal) := by rfl

@[simp, grind =]
theorem cvarNormError_apply (P : Measure Ω) (α : ℝ) (X : Lp ℝ 2 P) :
    cvarNormError P α X = (cvarNorm P α X : EReal) := by rfl

/-- Vapnik `ε`-insensitive loss `ℓ_ε(ξ) = max(|ξ| - ε, 0)`. -/
def vapnikLoss (ε ξ : ℝ) : ℝ := max (|ξ| - ε) 0

theorem vapnikLoss_def (ε ξ : ℝ) : vapnikLoss ε ξ = max (|ξ| - ε) 0 := by rfl

@[simp, grind =]
theorem vapnikLoss_apply (ε ξ : ℝ) : vapnikLoss ε ξ = max (|ξ| - ε) 0 := by rfl

/-- Real-valued Vapnik error functional `E_ε(X) = E[max(|X| - ε, 0)]`. -/
noncomputable def vapnikErrorReal (P : Measure Ω) (ε : ℝ) (X : Ω → ℝ) : ℝ :=
  ∫ ω, vapnikLoss ε (X ω) ∂P

theorem vapnikErrorReal_def (P : Measure Ω) (ε : ℝ) (X : Ω → ℝ) :
    vapnikErrorReal P ε X = ∫ ω, vapnikLoss ε (X ω) ∂P := by rfl

@[simp, grind =]
theorem vapnikErrorReal_apply (P : Measure Ω) (ε : ℝ) (X : Ω → ℝ) :
    vapnikErrorReal P ε X = ∫ ω, vapnikLoss ε (X ω) ∂P := by rfl

/-- Extended-real Vapnik error functional on `Lp ℝ 2 P`. -/
noncomputable def vapnikError (P : Measure Ω) (ε : ℝ) (X : Lp ℝ 2 P) : EReal :=
  (vapnikErrorReal P ε X : EReal)

theorem vapnikError_def (P : Measure Ω) (ε : ℝ) :
    vapnikError P ε = fun X : Lp ℝ 2 P ↦ (vapnikErrorReal P ε X : EReal) := by rfl

@[simp, grind =]
theorem vapnikError_apply (P : Measure Ω) (ε : ℝ) (X : Lp ℝ 2 P) :
    vapnikError P ε X = (vapnikErrorReal P ε X : EReal) := by rfl

/-- Extended-real Vapnik regret functional `V_ε(X) = E[max(|X| - ε, 0)] + E[X]` on `Lp ℝ 2 P`. -/
noncomputable def vapnikRegret (P : Measure Ω) (ε : ℝ) (X : Lp ℝ 2 P) : EReal :=
  ((vapnikErrorReal P ε X + l2Expectation P X : ℝ) : EReal)

theorem vapnikRegret_def (P : Measure Ω) (ε : ℝ) :
    vapnikRegret P ε =
      fun X : Lp ℝ 2 P ↦ ((vapnikErrorReal P ε X + l2Expectation P X : ℝ) : EReal) := by rfl

@[simp, grind =]
theorem vapnikRegret_apply (P : Measure Ω) (ε : ℝ) (X : Lp ℝ 2 P) :
    vapnikRegret P ε X = ((vapnikErrorReal P ε X + l2Expectation P X : ℝ) : EReal) := by rfl

/-- Extended-real Vapnik deviation `D_ε(X) = ⨅ c, E_ε(X - c)` via quadrangle projection. -/
noncomputable def vapnikDeviation (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ)
    (X : Lp ℝ 2 P) : EReal :=
  quadrangleDeviationOfError P (vapnikError P ε) X

theorem vapnikDeviation_def (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) :
    vapnikDeviation P ε = quadrangleDeviationOfError P (vapnikError P ε) := by rfl

@[simp, grind =]
theorem vapnikDeviation_apply (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) (X : Lp ℝ 2 P) :
    vapnikDeviation P ε X = quadrangleDeviationOfError P (vapnikError P ε) X := by rfl

/-- Extended-real Vapnik risk `R_ε(X) = ⨅ c, (c + V_ε(X - c))` via quadrangle projection. -/
noncomputable def vapnikRisk (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) (X : Lp ℝ 2 P) : EReal :=
  quadrangleRiskOfRegret P (vapnikRegret P ε) X

theorem vapnikRisk_def (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) :
    vapnikRisk P ε = quadrangleRiskOfRegret P (vapnikRegret P ε) := by rfl

@[simp, grind =]
theorem vapnikRisk_apply (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) (X : Lp ℝ 2 P) :
    vapnikRisk P ε X = quadrangleRiskOfRegret P (vapnikRegret P ε) X := by rfl

/-- Vapnik statistic `S_ε(X) = argmin_c E_ε(X - c)` via quadrangle projection. -/
noncomputable def vapnikStatistic (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) (X : Lp ℝ 2 P) :
    Set ℝ :=
  quadrangleStatistic P (vapnikError P ε) X

theorem vapnikStatistic_def (P : Measure Ω) [IsFiniteMeasure P] (ε : ℝ) (X : Lp ℝ 2 P) :
    vapnikStatistic P ε X = quadrangleStatistic P (vapnikError P ε) X := by rfl

@[simp, grind =]
theorem mem_vapnikStatistic_iff {P : Measure Ω} [IsFiniteMeasure P] {ε : ℝ} {X : Lp ℝ 2 P}
    {c : ℝ} :
    c ∈ vapnikStatistic P ε X ↔ c ∈ quadrangleStatistic P (vapnikError P ε) X := by rfl

/-- Confidence-level matching set
`A_ε(X) = {α ∈ [0, 1) | ε ∈ (1/2)(q_{(1+α)/2}(X) - q_{(1-α)/2}(X))}`. -/
def vapnikAlphaSet (P : Measure Ω) (ε : ℝ) (X : Ω → ℝ) : Set ℝ :=
  {α ∈ Ico (0 : ℝ) 1 |
    ∃ u ∈ rvQuantileInterval P ((1 + α) / 2) X,
      ∃ v ∈ rvQuantileInterval P ((1 - α) / 2) X, (u - v) / 2 = ε}

theorem vapnikAlphaSet_def (P : Measure Ω) (ε : ℝ) (X : Ω → ℝ) :
    vapnikAlphaSet P ε X =
      {α ∈ Ico (0 : ℝ) 1 |
        ∃ u ∈ rvQuantileInterval P ((1 + α) / 2) X,
          ∃ v ∈ rvQuantileInterval P ((1 - α) / 2) X, (u - v) / 2 = ε} := by rfl

@[simp, grind =]
theorem mem_vapnikAlphaSet_iff {P : Measure Ω} {ε : ℝ} {X : Ω → ℝ} {α : ℝ} :
    α ∈ vapnikAlphaSet P ε X ↔
      α ∈ Ico (0 : ℝ) 1 ∧
        ∃ u ∈ rvQuantileInterval P ((1 + α) / 2) X,
          ∃ v ∈ rvQuantileInterval P ((1 - α) / 2) X, (u - v) / 2 = ε := by rfl

/-- Exact shifted-quantile intersection statistic
`(q_{(1-α)/2}(X) + ε) ∩ (q_{(1+α)/2}(X) - ε)` characterizing `vapnikStatistic P ε X` at any
`α ∈ vapnikAlphaSet P ε X` (coinciding with `cvarNormStatistic P α X` when quantiles are
singletons). -/
def vapnikShiftedQuantileStatistic (P : Measure Ω) (ε α : ℝ) (X : Ω → ℝ) : Set ℝ :=
  {c : ℝ | c - ε ∈ rvQuantileInterval P ((1 - α) / 2) X ∧
    c + ε ∈ rvQuantileInterval P ((1 + α) / 2) X}

theorem vapnikShiftedQuantileStatistic_def (P : Measure Ω) (ε α : ℝ) (X : Ω → ℝ) :
    vapnikShiftedQuantileStatistic P ε α X =
      {c : ℝ | c - ε ∈ rvQuantileInterval P ((1 - α) / 2) X ∧
        c + ε ∈ rvQuantileInterval P ((1 + α) / 2) X} := by rfl

@[simp, grind =]
theorem mem_vapnikShiftedQuantileStatistic_iff {P : Measure Ω} {ε α : ℝ} {X : Ω → ℝ} {c : ℝ} :
    c ∈ vapnikShiftedQuantileStatistic P ε α X ↔
      c - ε ∈ rvQuantileInterval P ((1 - α) / 2) X ∧
        c + ε ∈ rvQuantileInterval P ((1 + α) / 2) X := by rfl

end QuadrangleFunctionals

section SVRFormulations
variable {Ω : Type*} {n l : ℕ}

/-- Intercept-free linear regression residual `Z̄(w)(ω) = Y(ω) - ⟪w, X(ω)⟫`. -/
noncomputable def linearSlopeResidual (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (ω : Ω) : ℝ :=
  Y ω - ⟪w, X ω⟫

theorem linearSlopeResidual_def (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    linearSlopeResidual X Y w = fun ω ↦ Y ω - ⟪w, X ω⟫ := by rfl

@[simp, grind =]
theorem linearSlopeResidual_apply (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (ω : Ω) :
    linearSlopeResidual X Y w ω = Y ω - ⟪w, X ω⟫ := by rfl

/-- Full affine regression residual `Z(w, b)(ω) = Y(ω) - (⟪w, X(ω)⟫ + b)`. -/
noncomputable def linearResidual (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ω : Ω) : ℝ :=
  Y ω - (⟪w, X ω⟫ + b)

theorem linearResidual_def (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    linearResidual X Y w b = fun ω ↦ Y ω - (⟪w, X ω⟫ + b) := by rfl

@[simp, grind =]
theorem linearResidual_apply (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) (ω : Ω) :
    linearResidual X Y w b ω = Y ω - (⟪w, X ω⟫ + b) := by rfl

variable [MeasurableSpace Ω]

/-- Canonical empirical measure on `EuclideanSpace ℝ (Fin n) × ℝ` induced by a training sample
`(x_i, y_i)_{i=1}^l` (a probability measure whenever `[NeZero l]`). -/
noncomputable def empiricalSampleMeasure (x : Fin l → EuclideanSpace ℝ (Fin n))
    (y : Fin l → ℝ) : Measure (EuclideanSpace ℝ (Fin n) × ℝ) :=
  (TauCeti.Probability.empiricalFiniteMeasure (fun i : Fin l ↦ (x i, y i)) :
    Measure (EuclideanSpace ℝ (Fin n) × ℝ))

theorem empiricalSampleMeasure_def (x : Fin l → EuclideanSpace ℝ (Fin n))
    (y : Fin l → ℝ) :
    empiricalSampleMeasure x y =
      (TauCeti.Probability.empiricalFiniteMeasure (fun i : Fin l ↦ (x i, y i)) :
        Measure (EuclideanSpace ℝ (Fin n) × ℝ)) := by rfl

/-- Empirical `ε`-SVR objective `(1/l) ∑_i [|y_i - ⟪w, x_i⟫ - b| - ε]_+ + (λ/2) ‖w‖_2^2`. -/
noncomputable def empiricalEpsSVRObj (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  ((l : ℝ)⁻¹ * ∑ i : Fin l, vapnikLoss ε (y i - ⟪w, x i⟫ - b)) + (lam / 2) * ‖w‖ ^ 2

theorem empiricalEpsSVRObj_def (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    empiricalEpsSVRObj x y ε lam w b =
      ((l : ℝ)⁻¹ * ∑ i : Fin l, vapnikLoss ε (y i - ⟪w, x i⟫ - b)) + (lam / 2) * ‖w‖ ^ 2 := by
  rfl

@[simp, grind =]
theorem empiricalEpsSVRObj_apply (x : Fin l → EuclideanSpace ℝ (Fin n)) (y : Fin l → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    empiricalEpsSVRObj x y ε lam w b =
      ((l : ℝ)⁻¹ * ∑ i : Fin l, vapnikLoss ε (y i - ⟪w, x i⟫ - b)) + (lam / 2) * ‖w‖ ^ 2 := by
  rfl

/-- Stochastic `ε`-SVR objective `E[[|Z(w, b)| - ε]_+] + (λ/2) ‖w‖_2^2`. -/
noncomputable def stochEpsSVRObj (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  vapnikErrorReal P ε (linearResidual X Y w b) + (lam / 2) * ‖w‖ ^ 2

theorem stochEpsSVRObj_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    stochEpsSVRObj P X Y ε lam w b =
      vapnikErrorReal P ε (linearResidual X Y w b) + (lam / 2) * ‖w‖ ^ 2 := by rfl

@[simp, grind =]
theorem stochEpsSVRObj_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ε lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    stochEpsSVRObj P X Y ε lam w b =
      vapnikErrorReal P ε (linearResidual X Y w b) + (lam / 2) * ‖w‖ ^ 2 := by rfl

/-- Joint `(w, b, ε)` stochastic `ν`-SVR objective `E[[|Z(w, b)| - ε]_+] + ε ν + (λ/2) ‖w‖_2^2`. -/
noncomputable def stochNuSVREpsObj (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ν lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b ε : ℝ) : ℝ :=
  vapnikErrorReal P ε (linearResidual X Y w b) + ε * ν + (lam / 2) * ‖w‖ ^ 2

theorem stochNuSVREpsObj_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ν lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b ε : ℝ) :
    stochNuSVREpsObj P X Y ν lam w b ε =
      vapnikErrorReal P ε (linearResidual X Y w b) + ε * ν + (lam / 2) * ‖w‖ ^ 2 := by rfl

@[simp, grind =]
theorem stochNuSVREpsObj_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (ν lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b ε : ℝ) :
    stochNuSVREpsObj P X Y ν lam w b ε =
      vapnikErrorReal P ε (linearResidual X Y w b) + ε * ν + (lam / 2) * ‖w‖ ^ 2 := by rfl

/-- Stochastic CVaR-norm `ν`-SVR objective `⟪Z(w, b)⟫_α + (λ/2) ‖w‖_2^2` (`α = 1 - ν`). -/
noncomputable def stochNuSVRObj (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (α lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  cvarNorm P α (linearResidual X Y w b) + (lam / 2) * ‖w‖ ^ 2

theorem stochNuSVRObj_def (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (α lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    stochNuSVRObj P X Y α lam w b =
      cvarNorm P α (linearResidual X Y w b) + (lam / 2) * ‖w‖ ^ 2 := by rfl

@[simp, grind =]
theorem stochNuSVRObj_apply (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin n)) (Y : Ω → ℝ)
    (α lam : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    stochNuSVRObj P X Y α lam w b =
      cvarNorm P α (linearResidual X Y w b) + (lam / 2) * ‖w‖ ^ 2 := by rfl

/-- Empirical DRO probability weight polytope
`Q_α = {q : Fin l → ℝ | ∑ q_i = 1 ∧ ∀ i, 0 ≤ q_i ≤ 1 / (l (1 - α))}`. -/
def empiricalCVaRWeightSet (l : ℕ) (α : ℝ) : Set (Fin l → ℝ) :=
  {q | (∑ i : Fin l, q i = 1) ∧ ∀ i : Fin l, 0 ≤ q i ∧ q i ≤ ((l : ℝ) * (1 - α))⁻¹}

theorem empiricalCVaRWeightSet_def (l : ℕ) (α : ℝ) :
    empiricalCVaRWeightSet l α =
      {q | (∑ i : Fin l, q i = 1) ∧ ∀ i : Fin l, 0 ≤ q i ∧ q i ≤ ((l : ℝ) * (1 - α))⁻¹} := by rfl

@[simp, grind =]
theorem mem_empiricalCVaRWeightSet_iff {α : ℝ} {q : Fin l → ℝ} :
    q ∈ empiricalCVaRWeightSet l α ↔
      (∑ i : Fin l, q i = 1) ∧ ∀ i : Fin l, 0 ≤ q i ∧ q i ≤ ((l : ℝ) * (1 - α))⁻¹ := by rfl

/-- Stable-regression weight polytope `Q_k = {q : Fin l → ℝ | ∑ q_i = k ∧ ∀ i, 0 ≤ q_i ≤ 1}`. -/
def stableRegressionWeightSet (l k : ℕ) : Set (Fin l → ℝ) :=
  {q | (∑ i : Fin l, q i = (k : ℝ)) ∧ ∀ i : Fin l, 0 ≤ q i ∧ q i ≤ 1}

theorem stableRegressionWeightSet_def (l k : ℕ) :
    stableRegressionWeightSet l k =
      {q | (∑ i : Fin l, q i = (k : ℝ)) ∧ ∀ i : Fin l, 0 ≤ q i ∧ q i ≤ 1} := by rfl

@[simp, grind =]
theorem mem_stableRegressionWeightSet_iff {k : ℕ} {q : Fin l → ℝ} :
    q ∈ stableRegressionWeightSet l k ↔
      (∑ i : Fin l, q i = (k : ℝ)) ∧ ∀ i : Fin l, 0 ≤ q i ∧ q i ≤ 1 := by rfl

/-- Empirical scaled CVaR norm `⟪z⟫_α^S = q̄_α(|z|)` of a vector `z : Fin l → ℝ` under the uniform
measure on `Fin l`, for `α ∈ [0, 1)` (matching `scaledCVaRNorm`; for `α = 1`,
`rvExpectedShortfall` defaults to `0` rather than `‖z‖_∞`, whereas `scaledCVaRNormEReal` covers
`α ∈ [0, 1]`). -/
noncomputable def empiricalScaledCVaRNorm (α : ℝ) (z : Fin l → ℝ) : ℝ :=
  rvExpectedShortfall (uniformOn (univ : Set (Fin l))) α (fun i : Fin l ↦ |z i|)

theorem empiricalScaledCVaRNorm_def (α : ℝ) (z : Fin l → ℝ) :
    empiricalScaledCVaRNorm α z =
      rvExpectedShortfall (uniformOn (univ : Set (Fin l))) α (fun i : Fin l ↦ |z i|) := by rfl

@[simp, grind =]
theorem empiricalScaledCVaRNorm_apply (α : ℝ) (z : Fin l → ℝ) :
    empiricalScaledCVaRNorm α z =
      rvExpectedShortfall (uniformOn (univ : Set (Fin l))) α (fun i : Fin l ↦ |z i|) := by rfl

/-- Primal matrix `ν`-SVR objective `C (1 - α) ⟪y - X̂ w - 1_l b⟫_α^S + (1/2) ‖w‖_2^2`. -/
noncomputable def primalMatrixSVRObj (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ)
    (C α : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  C * (1 - α) * empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) +
    (1 / 2 : ℝ) * ‖w‖ ^ 2

theorem primalMatrixSVRObj_def (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ)
    (C α : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    primalMatrixSVRObj Xmat y C α w b =
      C * (1 - α) * empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) +
        (1 / 2 : ℝ) * ‖w‖ ^ 2 := by rfl

@[simp, grind =]
theorem primalMatrixSVRObj_apply (Xmat : Matrix (Fin l) (Fin n) ℝ) (y : Fin l → ℝ)
    (C α : ℝ) (w : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    primalMatrixSVRObj Xmat y C α w b =
      C * (1 - α) * empiricalScaledCVaRNorm α (fun i ↦ y i - Xmat.mulVec w.ofLp i - b) +
        (1 / 2 : ℝ) * ‖w‖ ^ 2 := by rfl

/-- Feasible polytope `{μ | ‖μ‖_1 ≤ C(1 - α) ∧ ‖μ‖_∞ ≤ C/l ∧ μᵀ 1_l = 0}` of the RQ dual SVR. -/
def dualSVRFeasibleSet (l : ℕ) (C α : ℝ) : Set (Fin l → ℝ) :=
  {μ | (∑ i : Fin l, |μ i| ≤ C * (1 - α)) ∧ (∀ i : Fin l, |μ i| ≤ C / (l : ℝ)) ∧
    (∑ i : Fin l, μ i = 0)}

theorem dualSVRFeasibleSet_def (l : ℕ) (C α : ℝ) :
    dualSVRFeasibleSet l C α =
      {μ | (∑ i : Fin l, |μ i| ≤ C * (1 - α)) ∧ (∀ i : Fin l, |μ i| ≤ C / (l : ℝ)) ∧
        (∑ i : Fin l, μ i = 0)} := by rfl

@[simp, grind =]
theorem mem_dualSVRFeasibleSet_iff {C α : ℝ} {μ : Fin l → ℝ} :
    μ ∈ dualSVRFeasibleSet l C α ↔
      (∑ i : Fin l, |μ i| ≤ C * (1 - α)) ∧ (∀ i : Fin l, |μ i| ≤ C / (l : ℝ)) ∧
        (∑ i : Fin l, μ i = 0) := by rfl

/-- Dual quadratic SVR objective `μᵀ y - (1/2) μᵀ K μ` associated with a kernel matrix `K`. -/
noncomputable def dualKernelSVRObj (K : Matrix (Fin l) (Fin l) ℝ) (y μ : Fin l → ℝ) : ℝ :=
  (∑ i : Fin l, μ i * y i) - (1 / 2 : ℝ) * ∑ i : Fin l, μ i * K.mulVec μ i

theorem dualKernelSVRObj_def (K : Matrix (Fin l) (Fin l) ℝ) (y μ : Fin l → ℝ) :
    dualKernelSVRObj K y μ =
      (∑ i : Fin l, μ i * y i) - (1 / 2 : ℝ) * ∑ i : Fin l, μ i * K.mulVec μ i := by rfl

@[simp, grind =]
theorem dualKernelSVRObj_apply (K : Matrix (Fin l) (Fin l) ℝ) (y μ : Fin l → ℝ) :
    dualKernelSVRObj K y μ =
      (∑ i : Fin l, μ i * y i) - (1 / 2 : ℝ) * ∑ i : Fin l, μ i * K.mulVec μ i := by rfl

/-- Two-variable Schölkopf–Smola–Williamson–Bartlett / LIBSVM dual feasible polytope. -/
def libsvmDualFeasibleSet (l : ℕ) (C α : ℝ) : Set ((Fin l → ℝ) × (Fin l → ℝ)) :=
  {p | (∑ i : Fin l, (p.1 i + p.2 i) ≤ C * (1 - α)) ∧
    (∑ i : Fin l, (p.1 i - p.2 i) = 0) ∧
    (∀ i : Fin l, 0 ≤ p.1 i ∧ p.1 i ≤ C / (l : ℝ) ∧ 0 ≤ p.2 i ∧ p.2 i ≤ C / (l : ℝ))}

theorem libsvmDualFeasibleSet_def (l : ℕ) (C α : ℝ) :
    libsvmDualFeasibleSet l C α =
      {p | (∑ i : Fin l, (p.1 i + p.2 i) ≤ C * (1 - α)) ∧
        (∑ i : Fin l, (p.1 i - p.2 i) = 0) ∧
        (∀ i : Fin l, 0 ≤ p.1 i ∧ p.1 i ≤ C / (l : ℝ) ∧
          0 ≤ p.2 i ∧ p.2 i ≤ C / (l : ℝ))} := by rfl

@[simp, grind =]
theorem mem_libsvmDualFeasibleSet_iff {C α : ℝ} {p : (Fin l → ℝ) × (Fin l → ℝ)} :
    p ∈ libsvmDualFeasibleSet l C α ↔
      (∑ i : Fin l, (p.1 i + p.2 i) ≤ C * (1 - α)) ∧
        (∑ i : Fin l, (p.1 i - p.2 i) = 0) ∧
        (∀ i : Fin l, 0 ≤ p.1 i ∧ p.1 i ≤ C / (l : ℝ) ∧
          0 ≤ p.2 i ∧ p.2 i ≤ C / (l : ℝ)) := by rfl

/-- Two-variable LIBSVM dual SVR objective `(α - α*)ᵀ y - (1/2) (α - α*)ᵀ K (α - α*)`. -/
noncomputable def libsvmDualSVRObj (K : Matrix (Fin l) (Fin l) ℝ) (y : Fin l → ℝ)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) : ℝ :=
  dualKernelSVRObj K y (fun i ↦ p.1 i - p.2 i)

theorem libsvmDualSVRObj_def (K : Matrix (Fin l) (Fin l) ℝ) (y : Fin l → ℝ)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    libsvmDualSVRObj K y p = dualKernelSVRObj K y (fun i ↦ p.1 i - p.2 i) := by rfl

@[simp, grind =]
theorem libsvmDualSVRObj_apply (K : Matrix (Fin l) (Fin l) ℝ) (y : Fin l → ℝ)
    (p : (Fin l → ℝ) × (Fin l → ℝ)) :
    libsvmDualSVRObj K y p = dualKernelSVRObj K y (fun i ↦ p.1 i - p.2 i) := by rfl

end SVRFormulations

end Papers.arxiv_2212_09178
