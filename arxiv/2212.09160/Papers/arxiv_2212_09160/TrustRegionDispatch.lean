module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nasrin Bayat, Qifeng Li, Joon-Hyuk Park,
   "Stochastic Economic Dispatch Considering Demand Response and Endogenous Uncertainty",
   arXiv:2212.09160 (v1), https://arxiv.org/abs/2212.09160. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Order.Compact
public import Papers.arxiv_2212_09160.DispatchModel
public import Papers.arxiv_2212_09160.LocalLinearRegression

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CLEO Trust-Region Dispatch Subproblem and Three-Case Comparative Analysis

Formalization under standard Lean axioms of the coupled learning enabled optimization (CLEO)
trust-region economic dispatch subproblem, two-sample ratio acceptance test, and three-case
comparative dispatch analysis from Section III (part 2) and Section IV of Bayat, Li, and Park
(`arXiv:2212.09160v1`).

## Main declarations

* `Papers.arxiv_2212_09160.cleoSubproblemObj`,
  `Papers.arxiv_2212_09160.cleoDeterministicObj`,
  `Papers.arxiv_2212_09160.cleoSubproblemObj_llrEmpiricalMeasure_eq`: random LLR surrogate
  trust-region subproblem objective, deterministic affine reduction, and exact zero-mean empirical
  collapse at any LLR minimizer.
* `Papers.arxiv_2212_09160.cleoStepGradient`,
  `Papers.arxiv_2212_09160.cleoDeterministicObj_zero_sub_eq`,
  `Papers.arxiv_2212_09160.IsInTrustRegionBall`,
  `Papers.arxiv_2212_09160.trustRegionLinearStep`,
  `Papers.arxiv_2212_09160.cleoDeterministicObj_trustRegionLinearStep_le`: exact predicted
  objective decrease via the linear step gradient $A_1 \pi^{\mathrm{DR}}$, trust-region Euclidean
  ball convexity and compactness, and Cauchy–Schwarz global optimality of the closed-form linear
  trust-region minimizer.
* `Papers.arxiv_2212_09160.IsSurrogateEnergyAdequate`,
  `Papers.arxiv_2212_09160.IsSurrogateLineFlowFeasible`,
  `Papers.arxiv_2212_09160.IsCLEOSubproblemFeasible`,
  `Papers.arxiv_2212_09160.IsCLEOSurrogateSubproblemFeasible`,
  `Papers.arxiv_2212_09160.exists_isMinOn_cleoDeterministicObj`: subproblem operational
  constraints (surrogate energy adequacy, candidate-commitment and surrogate-commitment DC-PTDF
  line flows, generator limits, candidate DR commitment caps, trust-region ball), convexity and
  compactness of the closed feasible region, and Weierstrass global minimizer attainment.
* `Papers.arxiv_2212_09160.cleoCenterObjEst`,
  `Papers.arxiv_2212_09160.cleoTrialObjEst`,
  `Papers.arxiv_2212_09160.trustRegionRatio`,
  `Papers.arxiv_2212_09160.IsCLEOStepAccepted`: independent two-sample objective estimators
  $u_k$ and $u_{k+1/2}$, exact reduction identity under shared noiseless recovery, guarded
  actual-to-predicted decrease ratio $\rho_k$, and step-acceptance predicate.
* `Papers.arxiv_2212_09160.case2DeterministicCost`,
  `Papers.arxiv_2212_09160.case3ExogenousOnlyCost`,
  `Papers.arxiv_2212_09160.case2DeterministicCost_lt_case3ExogenousOnlyCost`,
  `Papers.arxiv_2212_09160.not_isEnergyAdequate_of_endogenous_shortfall`,
  `Papers.arxiv_2212_09160.sum_case3_lt_sum_case1_of_subUnit_compliance`,
  `Papers.arxiv_2212_09160.section4_maxDRCommitment_eval`,
  `Papers.arxiv_2212_09160.exists_multiBus_sedDrEnu_cleo_joint_witness`: comparative dispatch
  theorems separating deterministic, exogenous-only, and endogenous SED-DR-EnU regimes, benchmark
  evaluation of the Section IV demand-curve cap, and a non-degenerate 4-bus, 3-line, 2-generator,
  2-RES, 2-DRP joint feasibility and CLEO step-acceptance witness.

## Source correspondence

From `conference_101719.tex` (`arXiv:2212.09160v1`):

* Section III, Equation (17) (lines 263–267): `cleoSubproblemObj`, `cleoDeterministicObj`,
  `cleoSubproblemObj_llrEmpiricalMeasure_eq`, `cleoStepGradient`,
  `cleoDeterministicObj_zero_sub_eq`, `trustRegionLinearStep`,
  `cleoDeterministicObj_trustRegionLinearStep_le`.
* Section III, Equations (18)–(22) (lines 289–317): `IsSurrogateEnergyAdequate`,
  `IsSurrogateLineFlowFeasible`, `IsCLEOSubproblemFeasible`, `IsCLEOSurrogateSubproblemFeasible`,
  `IsInTrustRegionBall`, `isCompact_setOf_cleoCandidateFeasible`,
  `exists_isMinOn_cleoDeterministicObj`.
* Section III, Equations (23)–(25) (lines 328–341): `cleoCenterObjEst`, `cleoTrialObjEst`,
  `cleoCenterObjEst_llrEmpiricalMeasure_eq`, `cleoTrialObjEst_llrEmpiricalMeasure_eq`,
  `cleoCenterObjEst_sub_cleoTrialObjEst_eq`, `trustRegionRatio`, `IsCLEOStepAccepted`.
* Section IV, lines 344–436: `case2DeterministicCost`, `case3ExogenousOnlyCost`,
  `case2DeterministicCost_le_case3ExogenousOnlyCost`,
  `case2DeterministicCost_lt_case3ExogenousOnlyCost`,
  `not_isEnergyAdequate_of_endogenous_shortfall`,
  `sum_case3_lt_sum_case1_of_subUnit_compliance`, `section4_maxDRCommitment_eval`,
  `exists_multiBus_sedDrEnu_cleo_joint_witness`.

## Formalization Notes

* Section III, Equation (17) (`conference_101719.tex`, lines 263–267; `arXiv:2212.09160v1`)
  substitutes the LLR surrogate $m_{j,k}$ into Equation (4)'s expected supply cost; accordingly,
  `cleoSubproblemObj` evaluates quadratic base generation cost at `pBase` rather than random
  $P_{k,i}^G$, avoiding the double-counted RES variance penalty documented for Equation (4).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2212_09160

/-! ### CLEO Subproblem Objective and Closed-Form Trust-Region Linear Minimizer -/

section SubproblemObjective

/-- Random CLEO trust-region subproblem objective evaluating base thermal fuel cost, RES
forecast-covariance recourse cost, and expected DRP offer payment under the LLR residual
surrogate distribution `μLLR`. -/
noncomputable def cleoSubproblemObj {nG nR nDRP : ℕ}
    (μLLR : Measure (EuclideanSpace ℝ (Fin nDRP))) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) : ℝ :=
  totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
    ∫ ε, drOfferCost (llrSurrogate A₀Hat A₁Hat p s ε).ofLp piDR ∂μLLR

/-- Definitional unfolding of `cleoSubproblemObj`. -/
lemma cleoSubproblemObj_def {nG nR nDRP : ℕ} (μLLR : Measure (EuclideanSpace ℝ (Fin nDRP)))
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoSubproblemObj μLLR a b pBase α lam A₀Hat A₁Hat piDR p s =
      totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
        ∫ ε, drOfferCost (llrSurrogate A₀Hat A₁Hat p s ε).ofLp piDR ∂μLLR := rfl

/-- `cleoSubproblemObj` coincides with `expectedSupplyCost` evaluated at the LLR residual
surrogate DR response under measure `μLLR`. -/
theorem cleoSubproblemObj_eq_expectedSupplyCost {nG nR nDRP : ℕ}
    (μLLR : Measure (EuclideanSpace ℝ (Fin nDRP))) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoSubproblemObj μLLR a b pBase α lam A₀Hat A₁Hat piDR p s =
      expectedSupplyCost μLLR a b pBase α lam
        (fun ε ↦ (llrSurrogate A₀Hat A₁Hat p s ε).ofLp) piDR := by
  rw [cleoSubproblemObj_def, expectedSupplyCost_def]

/-- Deterministic CLEO surrogate objective replacing the residual integral by the deterministic
affine prediction `affineResponse A₁Hat A₀Hat (p + s)`. -/
def cleoDeterministicObj {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) : ℝ :=
  totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
    drOfferCost (affineResponse A₁Hat A₀Hat (p + s)).ofLp piDR

/-- Definitional unfolding of `cleoDeterministicObj`. -/
lemma cleoDeterministicObj_def {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p s =
      totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
        drOfferCost (affineResponse A₁Hat A₀Hat (p + s)).ofLp piDR := rfl

/-- Evaluating `cleoDeterministicObj` at center `p + s` and zero step equals evaluating at `p`
and step `s`. -/
lemma cleoDeterministicObj_add_zero_eq {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR (p + s) 0 =
      cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p s := by
  rw [cleoDeterministicObj_def, cleoDeterministicObj_def, add_zero]

/-- Exact zero-mean empirical collapse: for any nonempty LLR sample `(x, y)` and any global LLR
minimizer `(A₀Hat, A₁Hat)`, integrating the stochastic subproblem objective against
`llrEmpiricalMeasure x y A₀Hat A₁Hat` yields `cleoDeterministicObj`. -/
theorem cleoSubproblemObj_llrEmpiricalMeasure_eq {κ : Type*} [Fintype κ] [Nonempty κ]
    {nG nR nDRP : ℕ} {x y : κ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin : IsLLRMinimizer x y A₀Hat A₁Hat) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoSubproblemObj (llrEmpiricalMeasure x y A₀Hat A₁Hat) a b pBase α lam A₀Hat A₁Hat piDR p s =
      cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p s := by
  rw [cleoSubproblemObj_def, cleoDeterministicObj_def]
  congr 1
  simp_rw [drOfferCost_def]
  exact integral_sum_mul_llrSurrogate_llrEmpiricalMeasure hMin piDR p s

/-- Gradient of the deterministic CLEO subproblem objective with respect to the DR commitment step
`s`, given by $\widehat{A}_1 \pi^{\mathrm{DR}}$ in `EuclideanSpace ℝ (Fin nDRP)`. -/
def cleoStepGradient {nDRP : ℕ} (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) : EuclideanSpace ℝ (Fin nDRP) :=
  WithLp.toLp 2 (A₁Hat *ᵥ piDR)

/-- Definitional unfolding of `cleoStepGradient`. -/
lemma cleoStepGradient_def {nDRP : ℕ} (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) :
    cleoStepGradient A₁Hat piDR = WithLp.toLp 2 (A₁Hat *ᵥ piDR) := rfl

/-- Unwrapping `cleoStepGradient` via `WithLp.ofLp` yields `A₁Hat *ᵥ piDR`. -/
@[simp, grind =]
lemma cleoStepGradient_ofLp {nDRP : ℕ} (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) :
    (cleoStepGradient A₁Hat piDR).ofLp = A₁Hat *ᵥ piDR := rfl

/-- Coordinatewise evaluation of `cleoStepGradient`. -/
@[simp, grind =]
lemma cleoStepGradient_apply {nDRP : ℕ} (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (j : Fin nDRP) :
    cleoStepGradient A₁Hat piDR j = (A₁Hat *ᵥ piDR) j := rfl

private lemma drOfferCost_affineResponse_sub {nDRP : ℕ}
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    drOfferCost (affineResponse A₁Hat A₀Hat (p + s)).ofLp piDR -
        drOfferCost (affineResponse A₁Hat A₀Hat p).ofLp piDR =
      inner ℝ (cleoStepGradient A₁Hat piDR) s := by
  rw [← drOfferCost_sub_left, ← WithLp.ofLp_sub, affineResponse_add_sub, WithLp.ofLp_toLp,
    drOfferCost_apply]
  have hinner :
      inner ℝ (cleoStepGradient A₁Hat piDR) s =
        ∑ j : Fin nDRP, s.ofLp j * (A₁Hat *ᵥ piDR) j := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial, cleoStepGradient_ofLp]
  rw [hinner]
  change (A₁Hatᵀ *ᵥ s.ofLp) ⬝ᵥ piDR = s.ofLp ⬝ᵥ (A₁Hat *ᵥ piDR)
  rw [← Matrix.vecMul_transpose, Matrix.transpose_transpose, Matrix.dotProduct_mulVec]

/-- Exact affine expansion of `cleoDeterministicObj` in the trust-region step `s`:
$f_k(p + s) = f_k(p) + \langle \nabla f_k, s \rangle$. -/
theorem cleoDeterministicObj_eq_add_inner {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p s =
      cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p 0 +
        inner ℝ (cleoStepGradient A₁Hat piDR) s := by
  rw [cleoDeterministicObj_def, cleoDeterministicObj_def, add_zero]
  have h := drOfferCost_affineResponse_sub A₀Hat A₁Hat piDR p s
  linarith

/-- Exact predicted objective decrease over step `s`:
$f_k(p) - f_k(p + s) = -\langle \widehat{A}_1 \pi^{\mathrm{DR}}, s \rangle$. -/
theorem cleoDeterministicObj_zero_sub_eq {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p 0 -
        cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p s =
      -inner ℝ (cleoStepGradient A₁Hat piDR) s := by
  have h := cleoDeterministicObj_eq_add_inner a b pBase α lam A₀Hat A₁Hat piDR p s
  linarith

/-- Continuity of `cleoDeterministicObj` as a function of the trust-region step `s`. -/
theorem continuous_cleoDeterministicObj {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p : EuclideanSpace ℝ (Fin nDRP)) :
    Continuous (cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p) := by
  have heq :
      cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p =
        fun s ↦ cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p 0 +
          inner ℝ (cleoStepGradient A₁Hat piDR) s := by
    ext s; exact cleoDeterministicObj_eq_add_inner a b pBase α lam A₀Hat A₁Hat piDR p s
  rw [heq]
  exact continuous_const.add (continuous_const.inner continuous_id)

/-- Euclidean trust-region ball membership predicate $\|s\|_2 \le \delta$. -/
def IsInTrustRegionBall {nDRP : ℕ} (δ : ℝ) (s : EuclideanSpace ℝ (Fin nDRP)) : Prop := ‖s‖ ≤ δ

/-- Definitional unfolding of `IsInTrustRegionBall`. -/
lemma isInTrustRegionBall_def {nDRP : ℕ} (δ : ℝ) (s : EuclideanSpace ℝ (Fin nDRP)) :
    IsInTrustRegionBall δ s = (‖s‖ ≤ δ) := rfl

/-- Norm inequality characterization of `IsInTrustRegionBall`. -/
@[simp, grind =]
lemma isInTrustRegionBall_iff {nDRP : ℕ} (δ : ℝ) (s : EuclideanSpace ℝ (Fin nDRP)) :
    IsInTrustRegionBall δ s ↔ ‖s‖ ≤ δ := Iff.rfl

/-- Zero step belongs to the trust-region ball of radius $\delta$ if and only if $0 \le \delta$. -/
lemma isInTrustRegionBall_zero_iff {nDRP : ℕ} (δ : ℝ) :
    IsInTrustRegionBall δ (0 : EuclideanSpace ℝ (Fin nDRP)) ↔ 0 ≤ δ := by
  simp only [isInTrustRegionBall_iff, norm_zero]

private lemma setOf_isInTrustRegionBall_eq_closedBall {nDRP : ℕ} (δ : ℝ) :
    {s : EuclideanSpace ℝ (Fin nDRP) | IsInTrustRegionBall δ s} = Metric.closedBall 0 δ := by
  ext s
  simp only [Set.mem_ofPred_eq, isInTrustRegionBall_iff, Metric.mem_closedBall, dist_zero_right]

/-- The Euclidean trust-region ball is convex in `EuclideanSpace ℝ (Fin nDRP)`. -/
theorem convex_setOf_isInTrustRegionBall {nDRP : ℕ} (δ : ℝ) :
    Convex ℝ {s : EuclideanSpace ℝ (Fin nDRP) | IsInTrustRegionBall δ s} := by
  rw [setOf_isInTrustRegionBall_eq_closedBall]; exact convex_closedBall 0 δ

/-- The Euclidean trust-region ball is closed in `EuclideanSpace ℝ (Fin nDRP)`. -/
theorem isClosed_setOf_isInTrustRegionBall {nDRP : ℕ} (δ : ℝ) :
    IsClosed {s : EuclideanSpace ℝ (Fin nDRP) | IsInTrustRegionBall δ s} := by
  rw [setOf_isInTrustRegionBall_eq_closedBall]; exact Metric.isClosed_closedBall

/-- The Euclidean trust-region ball is compact in `EuclideanSpace ℝ (Fin nDRP)`. -/
theorem isCompact_setOf_isInTrustRegionBall {nDRP : ℕ} (δ : ℝ) :
    IsCompact {s : EuclideanSpace ℝ (Fin nDRP) | IsInTrustRegionBall δ s} := by
  rw [setOf_isInTrustRegionBall_eq_closedBall]; exact isCompact_closedBall 0 δ

/-- Closed-form steepest-descent step minimizing `inner ℝ g s` over the Euclidean trust-region ball
of radius $\delta$: zero when $g = 0$, and $-(\delta / \|g\|_2) g$ otherwise. -/
noncomputable def trustRegionLinearStep {nDRP : ℕ} (g : EuclideanSpace ℝ (Fin nDRP))
    (δ : ℝ) : EuclideanSpace ℝ (Fin nDRP) :=
  if g = 0 then 0 else -(δ / ‖g‖) • g

/-- Definitional unfolding of `trustRegionLinearStep`. -/
lemma trustRegionLinearStep_def {nDRP : ℕ} (g : EuclideanSpace ℝ (Fin nDRP)) (δ : ℝ) :
    trustRegionLinearStep g δ = if g = 0 then 0 else -(δ / ‖g‖) • g := rfl

/-- For zero gradient, `trustRegionLinearStep` returns the zero step. -/
@[simp, grind =]
lemma trustRegionLinearStep_zero_grad {nDRP : ℕ} (δ : ℝ) :
    trustRegionLinearStep (0 : EuclideanSpace ℝ (Fin nDRP)) δ = 0 := by
  simp [trustRegionLinearStep_def]

/-- For zero trust-region radius, `trustRegionLinearStep` returns the zero step. -/
@[simp, grind =]
lemma trustRegionLinearStep_zero_radius {nDRP : ℕ} (g : EuclideanSpace ℝ (Fin nDRP)) :
    trustRegionLinearStep g 0 = 0 := by
  simp [trustRegionLinearStep_def]

/-- For any $\delta \ge 0$, `trustRegionLinearStep g δ` lies in the trust-region ball of radius
$\delta$. -/
theorem isInTrustRegionBall_trustRegionLinearStep {nDRP : ℕ}
    (g : EuclideanSpace ℝ (Fin nDRP)) {δ : ℝ} (hδ : 0 ≤ δ) :
    IsInTrustRegionBall δ (trustRegionLinearStep g δ) := by
  rw [isInTrustRegionBall_iff, trustRegionLinearStep_def]
  split_ifs with hg
  · simp only [norm_zero, hδ]
  · have hgnorm : 0 < ‖g‖ := norm_pos_iff.mpr hg
    rw [neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (div_nonneg hδ hgnorm.le),
      div_mul_cancel₀ _ hgnorm.ne']

/-- Exact inner product identity for `trustRegionLinearStep`:
$\langle g, \mathrm{trustRegionLinearStep}(g, \delta) \rangle = -\delta \|g\|_2$. -/
theorem inner_trustRegionLinearStep_eq {nDRP : ℕ} (g : EuclideanSpace ℝ (Fin nDRP)) (δ : ℝ) :
    inner ℝ g (trustRegionLinearStep g δ) = -δ * ‖g‖ := by
  rw [trustRegionLinearStep_def]
  split_ifs with hg
  · subst hg
    simp only [inner_zero_left, norm_zero, mul_zero]
  · have hgnorm : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
    rw [neg_smul, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp

/-- Global Cauchy–Schwarz optimality of `trustRegionLinearStep` for `cleoDeterministicObj` over the
unconstrained Euclidean trust-region ball of radius $\delta$. -/
theorem cleoDeterministicObj_trustRegionLinearStep_le {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (p : EuclideanSpace ℝ (Fin nDRP)) {δ : ℝ}
    {s : EuclideanSpace ℝ (Fin nDRP)} (hs : IsInTrustRegionBall δ s) :
    cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p
        (trustRegionLinearStep (cleoStepGradient A₁Hat piDR) δ) ≤
      cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p s := by
  set g := cleoStepGradient A₁Hat piDR
  conv_lhs => rw [cleoDeterministicObj_eq_add_inner]
  conv_rhs => rw [cleoDeterministicObj_eq_add_inner]
  rw [inner_trustRegionLinearStep_eq]
  have hcs : -inner ℝ g s ≤ ‖g‖ * ‖s‖ := by
    rw [← inner_neg_right]
    simpa only [norm_neg] using real_inner_le_norm g (-s)
  have hnorm_le : ‖g‖ * ‖s‖ ≤ ‖g‖ * δ :=
    mul_le_mul_of_nonneg_left ((isInTrustRegionBall_iff δ s).mp hs) (norm_nonneg g)
  linarith

/-- Exact predicted decrease achieved by `trustRegionLinearStep`:
$f_k(p) - f_k(p + \mathrm{trustRegionLinearStep}(\nabla f_k, \delta)) =
  \delta \|\widehat{A}_1 \pi^{\mathrm{DR}}\|_2$. -/
theorem cleoDeterministicObj_zero_sub_trustRegionLinearStep_eq {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (p : EuclideanSpace ℝ (Fin nDRP)) (δ : ℝ) :
    cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p 0 -
        cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p
          (trustRegionLinearStep (cleoStepGradient A₁Hat piDR) δ) =
      δ * ‖cleoStepGradient A₁Hat piDR‖ := by
  rw [cleoDeterministicObj_zero_sub_eq, inner_trustRegionLinearStep_eq]
  ring

end SubproblemObjective

/-! ### CLEO Subproblem Constraints, Compactness, and Weierstrass Attainment -/

section SubproblemConstraints

/-- Surrogate energy adequacy constraint requiring total thermal generation, nominal RES output, and
the LLR surrogate DR reduction $m_k(p + s, \varepsilon)$ to strictly exceed total bus load. -/
def IsSurrogateEnergyAdequate {nG nR nDRP nB : ℕ} (pG : Fin nG → ℝ) (pR : Fin nR → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pL : Fin nB → ℝ) : Prop :=
  IsEnergyAdequate pG pR (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pL

/-- Definitional unfolding of `IsSurrogateEnergyAdequate`. -/
lemma isSurrogateEnergyAdequate_def {nG nR nDRP nB : ℕ} (pG : Fin nG → ℝ) (pR : Fin nR → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pL : Fin nB → ℝ) :
    IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL =
      IsEnergyAdequate pG pR (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pL :=
  rfl

/-- Unfolding equivalence for `IsSurrogateEnergyAdequate`. -/
@[simp, grind =]
lemma isSurrogateEnergyAdequate_iff {nG nR nDRP nB : ℕ} {pG : Fin nG → ℝ} {pR : Fin nR → ℝ}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    {p s ε : EuclideanSpace ℝ (Fin nDRP)} {pL : Fin nB → ℝ} :
    IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL ↔
      IsEnergyAdequate pG pR (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pL :=
  Iff.rfl

/-- Expansion of `IsSurrogateEnergyAdequate` under affine generator recourse with normalized
participation factors $\sum_i \alpha_i = 1$. -/
theorem isSurrogateEnergyAdequate_resAdjustedGen_iff {nG nR nDRP nB : ℕ}
    {pBase α : Fin nG → ℝ} (hα : ∑ i : Fin nG, α i = 1) {pR ζ : Fin nR → ℝ}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    {p s ε : EuclideanSpace ℝ (Fin nDRP)} {pL : Fin nB → ℝ} :
    IsSurrogateEnergyAdequate (resAdjustedGen pBase α ζ) pR A₀Hat A₁Hat p s ε pL ↔
      ∑ b : Fin nB, pL b + ∑ r : Fin nR, ζ r <
        ∑ i : Fin nG, pBase i + ∑ r : Fin nR, pR r +
          ∑ j : Fin nDRP, (llrSurrogate A₀Hat A₁Hat p s ε).ofLp j := by
  rw [isSurrogateEnergyAdequate_iff, isEnergyAdequate_resAdjustedGen_iff hα]

/-- Surrogate-commitment DC-PTDF line flow constraint evaluating transmission line active power
flows at the LLR demand-response surrogate $m_k(p + s, \varepsilon)$. -/
def IsSurrogateLineFlowFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pG : Fin nG → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) : Prop :=
  IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pR ζ pL fMax

/-- Definitional unfolding of `IsSurrogateLineFlowFeasible`. -/
lemma isSurrogateLineFlowFeasible_def {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pG : Fin nG → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) :
    IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax =
      IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG
        (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pR ζ pL fMax := rfl

/-- Unfolding equivalence for `IsSurrogateLineFlowFeasible`. -/
@[simp, grind =]
lemma isSurrogateLineFlowFeasible_iff {nL nNonSlack nG nDRP nR nB : ℕ}
    {L : Matrix (Fin nL) (Fin nNonSlack) ℝ} {I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ}
    {I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ} {I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ}
    {I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ} {pG : Fin nG → ℝ}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    {p s ε : EuclideanSpace ℝ (Fin nDRP)} {pR ζ : Fin nR → ℝ} {pL : Fin nB → ℝ}
    {fMax : Fin nL → ℝ} :
    IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax ↔
      IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG
        (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pR ζ pL fMax := Iff.rfl

/-- State-level CLEO trust-region subproblem feasibility bundling surrogate energy adequacy,
candidate-commitment PTDF line flow limits, generator capacity limits, candidate DR commitment
bounds, and Euclidean trust-region ball membership. -/
def IsCLEOSubproblemFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pGMin pGMax : Fin nG → ℝ) (fMax : Fin nL → ℝ)
    (pRDMax : Fin nDRP → ℝ) (pR : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pG : Fin nG → ℝ) (ζ : Fin nR → ℝ) (δ : ℝ) : Prop :=
  IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL ∧
    IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax ∧
    IsGenBounded pGMin pGMax pG ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
    IsInTrustRegionBall δ s

/-- Definitional unfolding of `IsCLEOSubproblemFeasible`. -/
lemma isCLEOSubproblemFeasible_def {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pGMin pGMax : Fin nG → ℝ) (fMax : Fin nL → ℝ)
    (pRDMax : Fin nDRP → ℝ) (pR : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pG : Fin nG → ℝ) (ζ : Fin nR → ℝ) (δ : ℝ) :
    IsCLEOSubproblemFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
        A₀Hat A₁Hat p s ε pG ζ δ =
      (IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL ∧
        IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax ∧
        IsGenBounded pGMin pGMax pG ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
        IsInTrustRegionBall δ s) := rfl

/-- Unfolding equivalence for `IsCLEOSubproblemFeasible`. -/
@[simp, grind =]
lemma isCLEOSubproblemFeasible_iff {nL nNonSlack nG nDRP nR nB : ℕ}
    {L : Matrix (Fin nL) (Fin nNonSlack) ℝ} {I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ}
    {I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ} {I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ}
    {I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ} {pGMin pGMax : Fin nG → ℝ} {fMax : Fin nL → ℝ}
    {pRDMax : Fin nDRP → ℝ} {pR : Fin nR → ℝ} {pL : Fin nB → ℝ}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    {p s ε : EuclideanSpace ℝ (Fin nDRP)} {pG : Fin nG → ℝ} {ζ : Fin nR → ℝ} {δ : ℝ} :
    IsCLEOSubproblemFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
        A₀Hat A₁Hat p s ε pG ζ δ ↔
      IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL ∧
        IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax ∧
        IsGenBounded pGMin pGMax pG ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
        IsInTrustRegionBall δ s := Iff.rfl

/-- Surrogate-flow CLEO subproblem feasibility substituting the LLR surrogate
$m_k(p + s, \varepsilon)$ into the DC-PTDF line flow constraint as well as energy adequacy. -/
def IsCLEOSurrogateSubproblemFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pGMin pGMax : Fin nG → ℝ) (fMax : Fin nL → ℝ)
    (pRDMax : Fin nDRP → ℝ) (pR : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pG : Fin nG → ℝ) (ζ : Fin nR → ℝ) (δ : ℝ) : Prop :=
  IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL ∧
    IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax ∧
    IsGenBounded pGMin pGMax pG ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
    IsInTrustRegionBall δ s

/-- Definitional unfolding of `IsCLEOSurrogateSubproblemFeasible`. -/
lemma isCLEOSurrogateSubproblemFeasible_def {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pGMin pGMax : Fin nG → ℝ) (fMax : Fin nL → ℝ)
    (pRDMax : Fin nDRP → ℝ) (pR : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p s ε : EuclideanSpace ℝ (Fin nDRP)) (pG : Fin nG → ℝ) (ζ : Fin nR → ℝ) (δ : ℝ) :
    IsCLEOSurrogateSubproblemFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
        A₀Hat A₁Hat p s ε pG ζ δ =
      (IsSurrogateEnergyAdequate pG pR A₀Hat A₁Hat p s ε pL ∧
        IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax ∧
        IsGenBounded pGMin pGMax pG ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
        IsInTrustRegionBall δ s) := rfl

/-- Surrogate-flow CLEO subproblem feasibility is equivalent to `IsSEDDREnUStateFeasible` at the
candidate DR commitment `p + s` and surrogate realization `llrSurrogate A₀Hat A₁Hat p s ε`,
together with trust-region ball membership. -/
theorem isCLEOSurrogateSubproblemFeasible_iff_isSEDDREnUStateFeasible
    {nL nNonSlack nG nDRP nR nB : ℕ}
    {L : Matrix (Fin nL) (Fin nNonSlack) ℝ} {I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ}
    {I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ} {I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ}
    {I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ} {pGMin pGMax : Fin nG → ℝ} {fMax : Fin nL → ℝ}
    {pRDMax : Fin nDRP → ℝ} {pR : Fin nR → ℝ} {pL : Fin nB → ℝ}
    {A₀Hat : EuclideanSpace ℝ (Fin nDRP)} {A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    {p s ε : EuclideanSpace ℝ (Fin nDRP)} {pG : Fin nG → ℝ} {ζ : Fin nR → ℝ} {δ : ℝ} :
    IsCLEOSurrogateSubproblemFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
        A₀Hat A₁Hat p s ε pG ζ δ ↔
      IsSEDDREnUStateFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL pG
          (p + s).ofLp (llrSurrogate A₀Hat A₁Hat p s ε).ofLp ζ ∧
        IsInTrustRegionBall δ s := by
  rw [isCLEOSurrogateSubproblemFeasible_def, isSEDDREnUStateFeasible_iff,
    isSurrogateEnergyAdequate_iff, isSurrogateLineFlowFeasible_iff]
  tauto

private lemma continuous_linePowerFlow_dr {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pG : Fin nG → ℝ) (pR ζ : Fin nR → ℝ)
    (pL : Fin nB → ℝ) (l : Fin nL) :
    Continuous (fun pDR : Fin nDRP → ℝ ↦ linePowerFlow L I₁ I₂ I₃ I₄ pG pDR pR ζ pL l) := by
  simp_rw [linePowerFlow_apply, Matrix.mulVec_apply, dotProduct, nodalNetInjection_apply,
    Matrix.mulVec_apply, dotProduct]
  refine continuous_finsetSum Finset.univ fun b _ ↦ Continuous.mul continuous_const ?_
  refine Continuous.sub (Continuous.add (Continuous.add continuous_const ?_) continuous_const)
    continuous_const
  exact continuous_finsetSum Finset.univ fun j _ ↦
    Continuous.mul continuous_const (continuous_apply j)

private lemma continuous_add_ofLp {nDRP : ℕ} (p : EuclideanSpace ℝ (Fin nDRP)) :
    Continuous (fun s : EuclideanSpace ℝ (Fin nDRP) ↦ (p + s).ofLp) := by
  have hadd : Continuous (fun s : EuclideanSpace ℝ (Fin nDRP) ↦ p + s) :=
    continuous_const.add continuous_id
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin nDRP ↦ ℝ)).comp hadd

private lemma continuous_llrSurrogate_ofLp {nDRP : ℕ}
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p ε : EuclideanSpace ℝ (Fin nDRP)) :
    Continuous (fun s : EuclideanSpace ℝ (Fin nDRP) ↦ (llrSurrogate A₀Hat A₁Hat p s ε).ofLp) := by
  refine continuous_pi fun j ↦ ?_
  simp_rw [llrSurrogate_apply, Matrix.mulVec, dotProduct]
  refine ((continuous_finsetSum _ fun m _ ↦ continuous_const.mul ?_).add continuous_const).add
    continuous_const
  exact (continuous_apply m).comp (continuous_add_ofLp p)

/-- Convexity of the set of trust-region steps satisfying the DR commitment box bounds. -/
theorem convex_setOf_isDRCommitmentBounded_add_and_isInTrustRegionBall {nDRP : ℕ}
    (pRDMax : Fin nDRP → ℝ) (p : EuclideanSpace ℝ (Fin nDRP)) (δ : ℝ) :
    Convex ℝ
      {s : EuclideanSpace ℝ (Fin nDRP) |
        IsDRCommitmentBounded pRDMax (p + s).ofLp ∧ IsInTrustRegionBall δ s} := by
  have heq :
      {s : EuclideanSpace ℝ (Fin nDRP) |
          IsDRCommitmentBounded pRDMax (p + s).ofLp ∧ IsInTrustRegionBall δ s} =
        {s | IsDRCommitmentBounded pRDMax (p + s).ofLp} ∩ {s | IsInTrustRegionBall δ s} := rfl
  rw [heq]
  refine Convex.inter ?_ (convex_setOf_isInTrustRegionBall δ)
  intro x hx y hy u v hu hv huv
  rw [Set.mem_ofPred_eq, isDRCommitmentBounded_iff] at hx hy ⊢
  intro j
  obtain ⟨hx0, hxm⟩ := hx j
  obtain ⟨hy0, hym⟩ := hy j
  have hcoord : (p + (u • x + v • y)).ofLp j =
      u * (p + x).ofLp j + v * (p + y).ofLp j := by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc p.ofLp j + (u * x.ofLp j + v * y.ofLp j)
      _ = (u + v) * p.ofLp j + (u * x.ofLp j + v * y.ofLp j) := by rw [huv, one_mul]
      _ = u * (p.ofLp j + x.ofLp j) + v * (p.ofLp j + y.ofLp j) := by ring
  rw [hcoord]
  refine ⟨add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0), ?_⟩
  calc u * (p + x).ofLp j + v * (p + y).ofLp j
    _ ≤ u * pRDMax j + v * pRDMax j :=
      add_le_add (mul_le_mul_of_nonneg_left hxm hu) (mul_le_mul_of_nonneg_left hym hv)
    _ = (u + v) * pRDMax j := by ring
    _ = pRDMax j := by rw [huv, one_mul]

/-- Closedness of the set of trust-region steps satisfying candidate DR commitment box bounds. -/
theorem isClosed_setOf_isDRCommitmentBounded_add {nDRP : ℕ}
    (pRDMax : Fin nDRP → ℝ) (p : EuclideanSpace ℝ (Fin nDRP)) :
    IsClosed {s : EuclideanSpace ℝ (Fin nDRP) | IsDRCommitmentBounded pRDMax (p + s).ofLp} := by
  have heq :
      {s : EuclideanSpace ℝ (Fin nDRP) | IsDRCommitmentBounded pRDMax (p + s).ofLp} =
        ⋂ j : Fin nDRP,
          {s : EuclideanSpace ℝ (Fin nDRP) | (p + s).ofLp j ∈ Set.Icc 0 (pRDMax j)} := by
    ext s; simp [isDRCommitmentBounded_iff]
  rw [heq]
  refine isClosed_iInter fun j ↦ isClosed_Icc.preimage ?_
  exact (continuous_apply j).comp (continuous_add_ofLp p)

/-- Closedness of the set of trust-region steps satisfying candidate-commitment DC-PTDF line flow
limits. -/
theorem isClosed_setOf_isLineFlowFeasible_add {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pG : Fin nG → ℝ)
    (p : EuclideanSpace ℝ (Fin nDRP)) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) :
    IsClosed
      {s : EuclideanSpace ℝ (Fin nDRP) |
        IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax} := by
  have heq :
      {s : EuclideanSpace ℝ (Fin nDRP) |
          IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax} =
        ⋂ l : Fin nL,
          {s : EuclideanSpace ℝ (Fin nDRP) |
            linePowerFlow L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL l ∈ Set.Iic (fMax l)} := by
    ext s; simp [isLineFlowFeasible_iff]
  rw [heq]
  refine isClosed_iInter fun l ↦ isClosed_Iic.preimage ?_
  exact (continuous_linePowerFlow_dr L I₁ I₂ I₃ I₄ pG pR ζ pL l).comp (continuous_add_ofLp p)

/-- Closedness of the set of trust-region steps satisfying surrogate-commitment DC-PTDF line flow
limits. -/
theorem isClosed_setOf_isSurrogateLineFlowFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pG : Fin nG → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p ε : EuclideanSpace ℝ (Fin nDRP)) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) :
    IsClosed
      {s : EuclideanSpace ℝ (Fin nDRP) |
        IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax} := by
  have heq :
      {s : EuclideanSpace ℝ (Fin nDRP) |
          IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax} =
        ⋂ l : Fin nL,
          {s : EuclideanSpace ℝ (Fin nDRP) |
            linePowerFlow L I₁ I₂ I₃ I₄ pG (llrSurrogate A₀Hat A₁Hat p s ε).ofLp pR ζ pL l ∈
              Set.Iic (fMax l)} := by
    ext s; simp [isSurrogateLineFlowFeasible_iff, isLineFlowFeasible_iff]
  rw [heq]
  refine isClosed_iInter fun l ↦ isClosed_Iic.preimage ?_
  exact (continuous_linePowerFlow_dr L I₁ I₂ I₃ I₄ pG pR ζ pL l).comp
    (continuous_llrSurrogate_ofLp A₀Hat A₁Hat p ε)

/-- Compactness of the closed CLEO subproblem feasible step set combining trust-region ball,
candidate DR commitment box bounds, and candidate-commitment DC-PTDF line flow limits. -/
theorem isCompact_setOf_cleoCandidateFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pRDMax : Fin nDRP → ℝ) (pG : Fin nG → ℝ)
    (p : EuclideanSpace ℝ (Fin nDRP)) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) (δ : ℝ) :
    IsCompact
      {s : EuclideanSpace ℝ (Fin nDRP) |
        IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
          IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax} := by
  have hclosed :
      IsClosed
        {s : EuclideanSpace ℝ (Fin nDRP) |
          IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
            IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax} :=
    (isClosed_setOf_isInTrustRegionBall δ).inter
      ((isClosed_setOf_isDRCommitmentBounded_add pRDMax p).inter
        (isClosed_setOf_isLineFlowFeasible_add L I₁ I₂ I₃ I₄ pG p pR ζ pL fMax))
  exact (isCompact_setOf_isInTrustRegionBall δ).of_isClosed_subset hclosed fun _ hs ↦ hs.1

/-- Compactness of the closed surrogate-flow CLEO subproblem feasible step set combining
trust-region ball, candidate DR commitment box bounds, and surrogate-commitment DC-PTDF line flow
limits. -/
theorem isCompact_setOf_cleoSurrogateFlowFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (L : Matrix (Fin nL) (Fin nNonSlack) ℝ) (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ)
    (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ) (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ)
    (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ) (pRDMax : Fin nDRP → ℝ) (pG : Fin nG → ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (p ε : EuclideanSpace ℝ (Fin nDRP)) (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ)
    (fMax : Fin nL → ℝ) (δ : ℝ) :
    IsCompact
      {s : EuclideanSpace ℝ (Fin nDRP) |
        IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
          IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax} := by
  have hclosed :
      IsClosed
        {s : EuclideanSpace ℝ (Fin nDRP) |
          IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
            IsSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p s ε pR ζ pL fMax} :=
    (isClosed_setOf_isInTrustRegionBall δ).inter
      ((isClosed_setOf_isDRCommitmentBounded_add pRDMax p).inter
        (isClosed_setOf_isSurrogateLineFlowFeasible L I₁ I₂ I₃ I₄ pG A₀Hat A₁Hat p ε pR ζ pL fMax))
  exact (isCompact_setOf_isInTrustRegionBall δ).of_isClosed_subset hclosed fun _ hs ↦ hs.1

/-- Weierstrass global minimizer attainment: on any nonempty closed subset `S` of the Euclidean
trust-region ball, `cleoDeterministicObj` attains its global minimum on `S`. -/
theorem exists_isMinOn_cleoDeterministicObj {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀Hat : EuclideanSpace ℝ (Fin nDRP))
    (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p : EuclideanSpace ℝ (Fin nDRP)) {δ : ℝ} {S : Set (EuclideanSpace ℝ (Fin nDRP))}
    (hS_closed : IsClosed S) (hS_sub : S ⊆ {s | IsInTrustRegionBall δ s})
    (hS_ne : S.Nonempty) :
    ∃ sOpt ∈ S, IsMinOn (cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p) S sOpt :=
  ((isCompact_setOf_isInTrustRegionBall δ).of_isClosed_subset hS_closed hS_sub).exists_isMinOn
    hS_ne (continuous_cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p).continuousOn

/-- Global minimizer attainment on the nonempty closed candidate-feasible CLEO trust-region set. -/
theorem exists_isMinOn_cleoDeterministicObj_candidateFeasible {nL nNonSlack nG nDRP nR nB : ℕ}
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (A₀Hat : EuclideanSpace ℝ (Fin nDRP)) (A₁Hat : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (L : Matrix (Fin nL) (Fin nNonSlack) ℝ)
    (I₁ : Matrix (Fin nNonSlack) (Fin nG) ℝ) (I₂ : Matrix (Fin nNonSlack) (Fin nDRP) ℝ)
    (I₃ : Matrix (Fin nNonSlack) (Fin nR) ℝ) (I₄ : Matrix (Fin nNonSlack) (Fin nB) ℝ)
    (pRDMax : Fin nDRP → ℝ) (pG : Fin nG → ℝ) (p : EuclideanSpace ℝ (Fin nDRP))
    (pR ζ : Fin nR → ℝ) (pL : Fin nB → ℝ) (fMax : Fin nL → ℝ) (δ : ℝ)
    (hne :
      {s : EuclideanSpace ℝ (Fin nDRP) |
        IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
          IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax}.Nonempty) :
    ∃ sOpt ∈
        {s : EuclideanSpace ℝ (Fin nDRP) |
          IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
            IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax},
      IsMinOn (cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p)
        {s : EuclideanSpace ℝ (Fin nDRP) |
          IsInTrustRegionBall δ s ∧ IsDRCommitmentBounded pRDMax (p + s).ofLp ∧
            IsLineFlowFeasible L I₁ I₂ I₃ I₄ pG (p + s).ofLp pR ζ pL fMax}
        sOpt :=
  (isCompact_setOf_cleoCandidateFeasible L I₁ I₂ I₃ I₄ pRDMax pG p pR ζ pL fMax δ).exists_isMinOn
    hne (continuous_cleoDeterministicObj a b pBase α lam A₀Hat A₁Hat piDR p).continuousOn

end SubproblemConstraints

/-! ### Two-Sample Objective Estimators and Trust-Region Acceptance Ratio -/

section TwoSampleEstimatorsAndRatio

/-- First-sample CLEO center objective estimator $u_k$ evaluating the subproblem objective at the
current commitment $p^k$ under residual measure $\mu_1$ and fitted model `(A₀₁, A₁₁)`. -/
noncomputable def cleoCenterObjEst {nG nR nDRP : ℕ}
    (μ₁ : Measure (EuclideanSpace ℝ (Fin nDRP))) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀₁ : EuclideanSpace ℝ (Fin nDRP))
    (A₁₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p : EuclideanSpace ℝ (Fin nDRP)) : ℝ :=
  cleoSubproblemObj μ₁ a b pBase α lam A₀₁ A₁₁ piDR p 0

/-- Definitional unfolding of `cleoCenterObjEst`. -/
lemma cleoCenterObjEst_def {nG nR nDRP : ℕ} (μ₁ : Measure (EuclideanSpace ℝ (Fin nDRP)))
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (A₀₁ : EuclideanSpace ℝ (Fin nDRP)) (A₁₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (p : EuclideanSpace ℝ (Fin nDRP)) :
    cleoCenterObjEst μ₁ a b pBase α lam A₀₁ A₁₁ piDR p =
      cleoSubproblemObj μ₁ a b pBase α lam A₀₁ A₁₁ piDR p 0 :=
  rfl

/-- Second-sample CLEO trial objective estimator $u_{k+1/2}$ evaluating the subproblem objective at
the trial commitment $p^k + s^k$ under independent residual measure $\mu_2$ and fitted model
`(A₀₂, A₁₂)`. -/
noncomputable def cleoTrialObjEst {nG nR nDRP : ℕ}
    (μ₂ : Measure (EuclideanSpace ℝ (Fin nDRP))) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (A₀₂ : EuclideanSpace ℝ (Fin nDRP))
    (A₁₂ : Matrix (Fin nDRP) (Fin nDRP) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) : ℝ :=
  cleoSubproblemObj μ₂ a b pBase α lam A₀₂ A₁₂ piDR (p + s) 0

/-- Definitional unfolding of `cleoTrialObjEst`. -/
lemma cleoTrialObjEst_def {nG nR nDRP : ℕ} (μ₂ : Measure (EuclideanSpace ℝ (Fin nDRP)))
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (A₀₂ : EuclideanSpace ℝ (Fin nDRP)) (A₁₂ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (piDR : Fin nDRP → ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoTrialObjEst μ₂ a b pBase α lam A₀₂ A₁₂ piDR p s =
      cleoSubproblemObj μ₂ a b pBase α lam A₀₂ A₁₂ piDR (p + s) 0 :=
  rfl

/-- Exact evaluation of `cleoCenterObjEst` on any nonempty empirical LLR minimizer fit
`(x₁, y₁, A₀₁, A₁₁)`. -/
theorem cleoCenterObjEst_llrEmpiricalMeasure_eq {κ₁ : Type*} [Fintype κ₁] [Nonempty κ₁]
    {nG nR nDRP : ℕ} {x₁ y₁ : κ₁ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀₁ : EuclideanSpace ℝ (Fin nDRP)} {A₁₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin₁ : IsLLRMinimizer x₁ y₁ A₀₁ A₁₁) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (piDR : Fin nDRP → ℝ)
    (p : EuclideanSpace ℝ (Fin nDRP)) :
    cleoCenterObjEst (llrEmpiricalMeasure x₁ y₁ A₀₁ A₁₁) a b pBase α lam A₀₁ A₁₁ piDR p =
      cleoDeterministicObj a b pBase α lam A₀₁ A₁₁ piDR p 0 := by
  rw [cleoCenterObjEst_def]
  exact cleoSubproblemObj_llrEmpiricalMeasure_eq hMin₁ a b pBase α lam piDR p 0

/-- Exact evaluation of `cleoTrialObjEst` on any nonempty empirical LLR minimizer fit
`(x₂, y₂, A₀₂, A₁₂)`. -/
theorem cleoTrialObjEst_llrEmpiricalMeasure_eq {κ₂ : Type*} [Fintype κ₂] [Nonempty κ₂]
    {nG nR nDRP : ℕ} {x₂ y₂ : κ₂ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀₂ : EuclideanSpace ℝ (Fin nDRP)} {A₁₂ : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin₂ : IsLLRMinimizer x₂ y₂ A₀₂ A₁₂) (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (piDR : Fin nDRP → ℝ)
    (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoTrialObjEst (llrEmpiricalMeasure x₂ y₂ A₀₂ A₁₂) a b pBase α lam A₀₂ A₁₂ piDR p s =
      cleoDeterministicObj a b pBase α lam A₀₂ A₁₂ piDR (p + s) 0 := by
  rw [cleoTrialObjEst_def]
  exact cleoSubproblemObj_llrEmpiricalMeasure_eq hMin₂ a b pBase α lam piDR (p + s) 0

/-- Exact two-sample decrease identity: when two independent empirical LLR fits `(x₁, y₁)` and
`(x₂, y₂)` minimize `llrObjective` at the same affine parameters `(A₀, A₁)`, the estimated
objective decrease `u_k - u_{k+1/2}` equals the deterministic predicted decrease
`f_k(p) - f_k(p + s)`. -/
theorem cleoCenterObjEst_sub_cleoTrialObjEst_eq {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Nonempty κ₁] [Fintype κ₂] [Nonempty κ₂] {nG nR nDRP : ℕ}
    {x₁ y₁ : κ₁ → EuclideanSpace ℝ (Fin nDRP)} {x₂ y₂ : κ₂ → EuclideanSpace ℝ (Fin nDRP)}
    {A₀ : EuclideanSpace ℝ (Fin nDRP)} {A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ}
    (hMin₁ : IsLLRMinimizer x₁ y₁ A₀ A₁) (hMin₂ : IsLLRMinimizer x₂ y₂ A₀ A₁)
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (piDR : Fin nDRP → ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    cleoCenterObjEst (llrEmpiricalMeasure x₁ y₁ A₀ A₁) a b pBase α lam A₀ A₁ piDR p -
        cleoTrialObjEst (llrEmpiricalMeasure x₂ y₂ A₀ A₁) a b pBase α lam A₀ A₁ piDR p s =
      cleoDeterministicObj a b pBase α lam A₀ A₁ piDR p 0 -
        cleoDeterministicObj a b pBase α lam A₀ A₁ piDR p s := by
  rw [cleoCenterObjEst_llrEmpiricalMeasure_eq hMin₁,
    cleoTrialObjEst_llrEmpiricalMeasure_eq hMin₂, cleoDeterministicObj_add_zero_eq]

/-- Exact two-sample decrease identity under full-rank noiseless affine recovery: two independent
full-rank sample sets observing `affineResponse A₁ A₀` yield exact equality between estimated and
predicted objective decrease. -/
theorem cleoCenterObjEst_sub_cleoTrialObjEst_affineResponse_eq {κ₁ κ₂ : Type*}
    [Fintype κ₁] [Nonempty κ₁] [Fintype κ₂] [Nonempty κ₂] {nG nR nDRP : ℕ}
    {x₁ : κ₁ → EuclideanSpace ℝ (Fin nDRP)} {x₂ : κ₂ → EuclideanSpace ℝ (Fin nDRP)}
    (hRank₁ : Function.Injective (augmentedDesign x₁).mulVec)
    (hRank₂ : Function.Injective (augmentedDesign x₂).mulVec)
    (A₀ : EuclideanSpace ℝ (Fin nDRP)) (A₁ : Matrix (Fin nDRP) (Fin nDRP) ℝ)
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (piDR : Fin nDRP → ℝ) (p s : EuclideanSpace ℝ (Fin nDRP)) :
    let y₁ := fun i ↦ affineResponse A₁ A₀ (x₁ i)
    let y₂ := fun i ↦ affineResponse A₁ A₀ (x₂ i)
    let A₀₁ := llrEstimateIntercept x₁ y₁
    let A₁₁ := llrEstimateSlope x₁ y₁
    let A₀₂ := llrEstimateIntercept x₂ y₂
    let A₁₂ := llrEstimateSlope x₂ y₂
    cleoCenterObjEst (llrEmpiricalMeasure x₁ y₁ A₀₁ A₁₁) a b pBase α lam A₀₁ A₁₁ piDR p -
        cleoTrialObjEst (llrEmpiricalMeasure x₂ y₂ A₀₂ A₁₂) a b pBase α lam A₀₂ A₁₂ piDR p s =
      cleoDeterministicObj a b pBase α lam A₀ A₁ piDR p 0 -
        cleoDeterministicObj a b pBase α lam A₀ A₁ piDR p s := by
  intro y₁ y₂ A₀₁ A₁₁ A₀₂ A₁₂
  have hMin₁ : IsLLRMinimizer x₁ y₁ A₀₁ A₁₁ := isLLRMinimizer_llrEstimate hRank₁ y₁
  have hMin₂ : IsLLRMinimizer x₂ y₂ A₀₂ A₁₂ := isLLRMinimizer_llrEstimate hRank₂ y₂
  have hA₀₁ : A₀₁ = A₀ := llrEstimateIntercept_affineResponse hRank₁ A₁ A₀
  have hA₁₁ : A₁₁ = A₁ := llrEstimateSlope_affineResponse hRank₁ A₁ A₀
  have hA₀₂ : A₀₂ = A₀ := llrEstimateIntercept_affineResponse hRank₂ A₁ A₀
  have hA₁₂ : A₁₂ = A₁ := llrEstimateSlope_affineResponse hRank₂ A₁ A₀
  rw [cleoCenterObjEst_llrEmpiricalMeasure_eq hMin₁,
    cleoTrialObjEst_llrEmpiricalMeasure_eq hMin₂,
    hA₀₁, hA₁₁, hA₀₂, hA₁₂, cleoDeterministicObj_add_zero_eq]

/-- Trust-region ratio $\rho_k = (u_{\mathrm{cur}} - u_{\mathrm{trial}}) /
(f_{\mathrm{cur}} - f_{\mathrm{trial}})$ comparing estimated actual decrease against predicted
surrogate decrease. -/
noncomputable def trustRegionRatio (uCur uTrial fModCur fModTrial : ℝ) : ℝ :=
  (uCur - uTrial) / (fModCur - fModTrial)

/-- Definitional unfolding of `trustRegionRatio`. -/
lemma trustRegionRatio_def (uCur uTrial fModCur fModTrial : ℝ) :
    trustRegionRatio uCur uTrial fModCur fModTrial = (uCur - uTrial) / (fModCur - fModTrial) := rfl

/-- Explicit algebraic formula for `trustRegionRatio`. -/
@[simp, grind =]
lemma trustRegionRatio_apply (uCur uTrial fModCur fModTrial : ℝ) :
    trustRegionRatio uCur uTrial fModCur fModTrial = (uCur - uTrial) / (fModCur - fModTrial) := rfl

/-- Under strict predicted decrease `fModTrial < fModCur`, matching estimated and predicted decrease
yields `trustRegionRatio = 1`. -/
theorem trustRegionRatio_eq_one_of_eq {uCur uTrial fModCur fModTrial : ℝ}
    (hPred : fModTrial < fModCur) (hEq : uCur - uTrial = fModCur - fModTrial) :
    trustRegionRatio uCur uTrial fModCur fModTrial = 1 := by
  rw [trustRegionRatio_apply, hEq, div_self (sub_pos.mpr hPred).ne']

/-- Under strict predicted decrease `fModTrial < fModCur`, the ratio acceptance threshold
`η ≤ trustRegionRatio uCur uTrial fModCur fModTrial` is equivalent to
`η * (fModCur - fModTrial) ≤ uCur - uTrial`. -/
theorem le_trustRegionRatio_iff {uCur uTrial fModCur fModTrial : ℝ}
    (hPred : fModTrial < fModCur) (η : ℝ) :
    η ≤ trustRegionRatio uCur uTrial fModCur fModTrial ↔
      η * (fModCur - fModTrial) ≤ uCur - uTrial := by
  rw [trustRegionRatio_apply, le_div_iff₀ (sub_pos.mpr hPred)]

/-- Under strict predicted decrease and positive threshold `0 < η`, accepting a step with
`η ≤ trustRegionRatio uCur uTrial fModCur fModTrial` guarantees strict estimated objective decrease
`uTrial < uCur`. -/
theorem estimatedDecrease_pos_of_trustRegionRatio_ge {η uCur uTrial fModCur fModTrial : ℝ}
    (hPred : fModTrial < fModCur) (hη : 0 < η)
    (hRatio : η ≤ trustRegionRatio uCur uTrial fModCur fModTrial) :
    uTrial < uCur := by
  have hmul := (le_trustRegionRatio_iff hPred η).mp hRatio
  have hpos : 0 < η * (fModCur - fModTrial) := mul_pos hη (sub_pos.mpr hPred)
  linarith

/-- CLEO trust-region step-acceptance predicate requiring strict predicted model decrease,
sufficient actual-to-predicted ratio `η ≤ ρ_k`, and trust-region ball containment `‖s‖ ≤ δ`. -/
def IsCLEOStepAccepted {nDRP : ℕ} (η δ : ℝ) (uCur uTrial fModCur fModTrial : ℝ)
    (s : EuclideanSpace ℝ (Fin nDRP)) : Prop :=
  fModTrial < fModCur ∧ η ≤ trustRegionRatio uCur uTrial fModCur fModTrial ∧ IsInTrustRegionBall δ s

/-- Definitional unfolding of `IsCLEOStepAccepted`. -/
lemma isCLEOStepAccepted_def {nDRP : ℕ} (η δ : ℝ) (uCur uTrial fModCur fModTrial : ℝ)
    (s : EuclideanSpace ℝ (Fin nDRP)) :
    IsCLEOStepAccepted η δ uCur uTrial fModCur fModTrial s =
      (fModTrial < fModCur ∧ η ≤ trustRegionRatio uCur uTrial fModCur fModTrial ∧
        IsInTrustRegionBall δ s) := rfl

/-- Unfolding equivalence for `IsCLEOStepAccepted`. -/
@[simp, grind =]
lemma isCLEOStepAccepted_iff {nDRP : ℕ} {η δ uCur uTrial fModCur fModTrial : ℝ}
    {s : EuclideanSpace ℝ (Fin nDRP)} :
    IsCLEOStepAccepted η δ uCur uTrial fModCur fModTrial s ↔
      fModTrial < fModCur ∧ η ≤ trustRegionRatio uCur uTrial fModCur fModTrial ∧
        IsInTrustRegionBall δ s := Iff.rfl

/-- Every accepted CLEO step with positive acceptance parameter `0 < η` strictly reduces the
estimated objective value (`uTrial < uCur`). -/
theorem IsCLEOStepAccepted.lt_uCur {nDRP : ℕ} {η δ uCur uTrial fModCur fModTrial : ℝ}
    {s : EuclideanSpace ℝ (Fin nDRP)}
    (hAcc : IsCLEOStepAccepted η δ uCur uTrial fModCur fModTrial s) (hη : 0 < η) :
    uTrial < uCur :=
  estimatedDecrease_pos_of_trustRegionRatio_ge hAcc.1 hη hAcc.2.1

end TwoSampleEstimatorsAndRatio

/-! ### Three-Case Comparative Dispatch Analysis and Section IV Benchmarks -/

section ComparativeDispatchAnalysis

/-- Case 2 deterministic dispatch cost neglecting both exogenous RES forecast variance and
endogenous demand-response uncertainty. -/
def case2DeterministicCost {nG nDRP : ℕ} (a b pBase : Fin nG → ℝ)
    (pRD piDR : Fin nDRP → ℝ) : ℝ :=
  totalGenCost a b pBase + drOfferCost pRD piDR

/-- Definitional unfolding of `case2DeterministicCost`. -/
lemma case2DeterministicCost_def {nG nDRP : ℕ} (a b pBase : Fin nG → ℝ)
    (pRD piDR : Fin nDRP → ℝ) :
    case2DeterministicCost a b pBase pRD piDR = totalGenCost a b pBase + drOfferCost pRD piDR := rfl

/-- Case 2 deterministic cost equals `expectedSupplyCost` under zero RES covariance and
deterministic demand response `fun _ ↦ pRD`. -/
theorem case2DeterministicCost_eq_expectedSupplyCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) (pRD piDR : Fin nDRP → ℝ) :
    case2DeterministicCost a b pBase pRD piDR =
      expectedSupplyCost μ a b pBase α (0 : Matrix (Fin nR) (Fin nR) ℝ) (fun _ ↦ pRD) piDR := by
  rw [case2DeterministicCost_def, expectedSupplyCost_def, varianceAdjustedCoeff_zero]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, integral_const,
    probReal_univ, one_smul]

/-- Case 3 exogenous-only stochastic dispatch cost accounting for RES forecast covariance `lam`
while treating demand-response realization deterministically as $P^{\mathrm{rd}}_{j,\mathrm{EnU}} =
P^{\mathrm{rd}}_j$. -/
def case3ExogenousOnlyCost {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (pRD piDR : Fin nDRP → ℝ) : ℝ :=
  totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
    drOfferCost pRD piDR

/-- Definitional unfolding of `case3ExogenousOnlyCost`. -/
lemma case3ExogenousOnlyCost_def {nG nR nDRP : ℕ} (a b pBase α : Fin nG → ℝ)
    (lam : Matrix (Fin nR) (Fin nR) ℝ) (pRD piDR : Fin nDRP → ℝ) :
    case3ExogenousOnlyCost a b pBase α lam pRD piDR =
      totalGenCost a b pBase + ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 +
        drOfferCost pRD piDR := rfl

/-- Case 3 exogenous-only cost equals `expectedSupplyCost` evaluated at deterministic DR profile
`fun _ ↦ pRD`. -/
theorem case3ExogenousOnlyCost_eq_expectedSupplyCost {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (pRD piDR : Fin nDRP → ℝ) :
    case3ExogenousOnlyCost a b pBase α lam pRD piDR =
      expectedSupplyCost μ a b pBase α lam (fun _ ↦ pRD) piDR := by
  rw [case3ExogenousOnlyCost_def, expectedSupplyCost_def, integral_const, probReal_univ, one_smul]

/-- Under square-integrable zero-mean RES forecast errors with covariance matrix `lam`, the
expected random generation cost plus deterministic DR cost equals `case3ExogenousOnlyCost`. -/
theorem integral_case3SupplyCost_eq_case3ExogenousOnlyCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) {ζ : Ω → Fin nR → ℝ} {lam : Matrix (Fin nR) (Fin nR) ℝ}
    (pRD piDR : Fin nDRP → ℝ)
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hζ_mean : ∀ j : Fin nR, ∫ ω, ζ ω j ∂μ = 0)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ) :
    ∫ ω, (totalGenCost a b (resAdjustedGen pBase α (ζ ω)) + drOfferCost pRD piDR) ∂μ =
      case3ExogenousOnlyCost a b pBase α lam pRD piDR := by
  rw [integral_supplyCost_eq_expectedSupplyCost (pEnU := fun _ ↦ pRD) a b pBase α piDR
    hζ_lp hζ_mean hlam (fun j ↦ integrable_const (pRD j)),
    case3ExogenousOnlyCost_eq_expectedSupplyCost μ]

/-- Exogenous variance cost nonnegativity gap: for square-integrable RES forecast errors with
covariance `lam` and nonnegative quadratic fuel costs, Case 2 deterministic cost never exceeds
Case 3 exogenous-only cost. -/
theorem case2DeterministicCost_le_case3ExogenousOnlyCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) {ζ : Ω → Fin nR → ℝ} {lam : Matrix (Fin nR) (Fin nR) ℝ}
    (pRD piDR : Fin nDRP → ℝ)
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ)
    (ha : ∀ i : Fin nG, 0 ≤ a i) :
    case2DeterministicCost a b pBase pRD piDR ≤
      case3ExogenousOnlyCost a b pBase α lam pRD piDR := by
  rw [case2DeterministicCost_def, case3ExogenousOnlyCost_def]
  have hvar : 0 ≤ ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (varianceAdjustedCoeff_nonneg hζ_lp hlam (ha i)) (sq_nonneg (α i))
  linarith

/-- Strict exogenous variance cost gap: whenever the aggregate RES forecast-error covariance sum is
strictly positive and at least one participating generator has strictly positive quadratic cost
coefficient and nonzero participation factor, Case 3 strictly exceeds Case 2. -/
theorem case2DeterministicCost_lt_case3ExogenousOnlyCost {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) (lam : Matrix (Fin nR) (Fin nR) ℝ)
    (pRD piDR : Fin nDRP → ℝ) (ha : ∀ i : Fin nG, 0 ≤ a i)
    (hlam_pos : 0 < ∑ j : Fin nR, ∑ k : Fin nR, lam j k)
    (hi : ∃ i : Fin nG, 0 < a i ∧ α i ≠ 0) :
    case2DeterministicCost a b pBase pRD piDR <
      case3ExogenousOnlyCost a b pBase α lam pRD piDR := by
  rw [case2DeterministicCost_def, case3ExogenousOnlyCost_def]
  obtain ⟨i₀, ha₀, hα₀⟩ := hi
  have hterm_nonneg : ∀ i : Fin nG, 0 ≤ varianceAdjustedCoeff lam a i * α i ^ 2 := fun i ↦ by
    rw [varianceAdjustedCoeff_apply]
    exact mul_nonneg (mul_nonneg hlam_pos.le (ha i)) (sq_nonneg (α i))
  have hterm_pos : 0 < varianceAdjustedCoeff lam a i₀ * α i₀ ^ 2 := by
    rw [varianceAdjustedCoeff_apply]
    exact mul_pos (mul_pos hlam_pos ha₀) (sq_pos_of_ne_zero hα₀)
  have hsum_pos : 0 < ∑ i : Fin nG, varianceAdjustedCoeff lam a i * α i ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ i₀))
  linarith

/-- Probabilistic version of the strict exogenous variance cost gap under zero-mean RES forecast
errors. -/
theorem case2DeterministicCost_lt_integral_case3SupplyCost {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {nG nR nDRP : ℕ}
    (a b pBase α : Fin nG → ℝ) {ζ : Ω → Fin nR → ℝ} {lam : Matrix (Fin nR) (Fin nR) ℝ}
    (pRD piDR : Fin nDRP → ℝ)
    (hζ_lp : ∀ j : Fin nR, MemLp (fun ω ↦ ζ ω j) 2 μ)
    (hζ_mean : ∀ j : Fin nR, ∫ ω, ζ ω j ∂μ = 0)
    (hlam : ∀ j k : Fin nR,
      lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k) μ)
    (ha : ∀ i : Fin nG, 0 ≤ a i)
    (hlam_pos : 0 < ∑ j : Fin nR, ∑ k : Fin nR, lam j k)
    (hi : ∃ i : Fin nG, 0 < a i ∧ α i ≠ 0) :
    case2DeterministicCost a b pBase pRD piDR <
      ∫ ω, (totalGenCost a b (resAdjustedGen pBase α (ζ ω)) + drOfferCost pRD piDR) ∂μ := by
  rw [integral_case3SupplyCost_eq_case3ExogenousOnlyCost a b pBase α pRD piDR hζ_lp hζ_mean hlam]
  exact case2DeterministicCost_lt_case3ExogenousOnlyCost a b pBase α lam pRD piDR ha hlam_pos hi

/-- Endogenous compliance shortfall and adequacy violation: whenever the nominal energy adequacy
margin under accepted DR commitment `pRD` does not exceed the aggregate endogenous DR shortfall
$\sum_j (P_j^{\mathrm{rd}} - P_{j,\mathrm{EnU}}^{\mathrm{rd}})$, true system adequacy fails. -/
theorem not_isEnergyAdequate_of_endogenous_shortfall {nG nR nDRP nB : ℕ}
    {pG : Fin nG → ℝ} {pR : Fin nR → ℝ} {pRD pEnU : Fin nDRP → ℝ} {pL : Fin nB → ℝ}
    (hMargin : ∑ i : Fin nG, pG i + ∑ r : Fin nR, pR r + ∑ j : Fin nDRP, pRD j -
      ∑ b : Fin nB, pL b ≤ ∑ j : Fin nDRP, (pRD j - pEnU j)) :
    ¬ IsEnergyAdequate pG pR pEnU pL := by
  rw [isEnergyAdequate_iff]
  rw [Finset.sum_sub_distrib] at hMargin
  linarith

/-- Explicit separation under sub-unit compliance $P_{j,\mathrm{EnU}}^{\mathrm{rd}} = \gamma_j
P_j^{\mathrm{rd}}$ ($\gamma_j < 1$): a schedule with positive nominal adequacy margin at most the
compliance shortfall satisfies deterministic/Case-3 adequacy yet violates endogenous adequacy. -/
theorem isEnergyAdequate_case3_and_not_case1_of_subUnit_compliance {nG nR nDRP nB : ℕ}
    {pG : Fin nG → ℝ} {pR : Fin nR → ℝ} {pRD γ : Fin nDRP → ℝ} {pL : Fin nB → ℝ} {margin : ℝ}
    (hBal : ∑ i : Fin nG, pG i + ∑ r : Fin nR, pR r + ∑ j : Fin nDRP, pRD j =
      ∑ b : Fin nB, pL b + margin)
    (hPos : 0 < margin) (hShort : margin ≤ ∑ j : Fin nDRP, (pRD j - γ j * pRD j)) :
    IsEnergyAdequate pG pR pRD pL ∧
      ¬ IsEnergyAdequate pG pR (fun j ↦ γ j * pRD j) pL := by
  refine ⟨?_, ?_⟩
  · rw [isEnergyAdequate_iff]
    linarith
  · apply not_isEnergyAdequate_of_endogenous_shortfall (pRD := pRD)
    linarith

/-- Required DR commitment inflation under endogenous uncertainty: to deliver the same positive
aggregate realized load reduction
$\sum_j \gamma_j P_{1,j}^{\mathrm{rd}} = \sum_j P_{3,j}^{\mathrm{rd}} > 0$ when every compliance
factor satisfies $\gamma_j < 1$ and commitments $P_{1,j}^{\mathrm{rd}}$ are nonnegative, Case 1
strictly requires a larger total accepted DR commitment than Case 3. -/
theorem sum_case3_lt_sum_case1_of_subUnit_compliance {nDRP : ℕ}
    {γ pRD₁ pRD₃ : Fin nDRP → ℝ} (hγ : ∀ j : Fin nDRP, γ j < 1)
    (hpRD₁ : ∀ j : Fin nDRP, 0 ≤ pRD₁ j)
    (hMatch : ∑ j : Fin nDRP, γ j * pRD₁ j = ∑ j : Fin nDRP, pRD₃ j)
    (hPos : 0 < ∑ j : Fin nDRP, pRD₃ j) :
    ∑ j : Fin nDRP, pRD₃ j < ∑ j : Fin nDRP, pRD₁ j := by
  by_contra hle
  push Not at hle
  have hsum_le : ∑ j : Fin nDRP, (1 - γ j) * pRD₁ j ≤ 0 := by
    have hexp : ∑ j : Fin nDRP, (1 - γ j) * pRD₁ j =
        ∑ j : Fin nDRP, pRD₁ j - ∑ j : Fin nDRP, γ j * pRD₁ j := by
      simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib]
    linarith
  have hnonneg : ∀ j : Fin nDRP, 0 ≤ (1 - γ j) * pRD₁ j := fun j ↦
    mul_nonneg (sub_nonneg.mpr (hγ j).le) (hpRD₁ j)
  have hsum_eq : ∑ j : Fin nDRP, (1 - γ j) * pRD₁ j = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun j _ ↦ hnonneg j)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnonneg j).mp hsum_eq
  have hpRD₁_zero : ∀ j : Fin nDRP, pRD₁ j = 0 := fun j ↦ by
    have hj := hall_zero j (Finset.mem_univ j)
    rcases mul_eq_zero.mp hj with h1γ | hp
    · linarith [hγ j]
    · exact hp
  have hsum_three_zero : ∑ j : Fin nDRP, pRD₃ j = 0 := by
    calc ∑ j : Fin nDRP, pRD₃ j
      _ = ∑ j : Fin nDRP, γ j * pRD₁ j := hMatch.symm
      _ = 0 := by simp [hpRD₁_zero]
  linarith

/-- Variant of DR commitment inflation assuming positive compliance factors $\gamma_j \in (0, 1)$
and at least one strictly positive Case 1 DR commitment. -/
theorem sum_case3_lt_sum_case1_of_pos_compliance {nDRP : ℕ}
    {γ pRD₁ pRD₃ : Fin nDRP → ℝ} (hγ : ∀ j : Fin nDRP, 0 < γ j ∧ γ j < 1)
    (hpRD₁_nonneg : ∀ j : Fin nDRP, 0 ≤ pRD₁ j) (hpRD₁_pos : ∃ j : Fin nDRP, 0 < pRD₁ j)
    (hMatch : ∑ j : Fin nDRP, γ j * pRD₁ j = ∑ j : Fin nDRP, pRD₃ j) :
    ∑ j : Fin nDRP, pRD₃ j < ∑ j : Fin nDRP, pRD₁ j := by
  obtain ⟨j₀, hj₀⟩ := hpRD₁_pos
  have hterm_pos : 0 < γ j₀ * pRD₁ j₀ := mul_pos (hγ j₀).1 hj₀
  have hsum_pos : 0 < ∑ j : Fin nDRP, pRD₃ j := by
    rw [← hMatch]
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hγ j).1.le (hpRD₁_nonneg j))
        (Finset.mem_univ j₀))
  exact sum_case3_lt_sum_case1_of_subUnit_compliance (fun j ↦ (hγ j).2) hpRD₁_nonneg hMatch hsum_pos

/-- Consumer demand-curve benchmark: at $P_{\mathrm{base}} = 60$, $\pi_s = 100$,
$\pi^{\max} = 400$, and $\pi^{\mathrm{RR}} = 100$, the maximum DR commitment equals `20`. -/
theorem section4_maxDRCommitment_eval : maxDRCommitment 60 100 400 100 = 20 := by
  rw [maxDRCommitment_apply]
  norm_num

end ComparativeDispatchAnalysis

/-! ### Multi-Bus Joint Non-Vacuity Witness (4-Bus, 3-Line, 2-Gen, 2-RES, 2-DRP) -/

section MultiBusJointWitness

private lemma rect_four_point_full_rank (x : Fin 4 → EuclideanSpace ℝ (Fin 2))
    {x₀ y₀ dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (hx0 : x 0 = WithLp.toLp 2 ![x₀, y₀])
    (hx1 : x 1 = WithLp.toLp 2 ![x₀ + dx, y₀])
    (hx2 : x 2 = WithLp.toLp 2 ![x₀, y₀ + dy]) :
    Function.Injective (augmentedDesign x).mulVec := by
  rw [injective_augmentedDesign_mulVec_iff]
  intro c₀ c hc
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
  rw [Fin.sum_univ_two, hx0] at h0
  rw [Fin.sum_univ_two, hx1] at h1
  rw [Fin.sum_univ_two, hx2] at h2
  change c₀ + (x₀ * c 0 + y₀ * c 1) = 0 at h0
  change c₀ + ((x₀ + dx) * c 0 + y₀ * c 1) = 0 at h1
  change c₀ + (x₀ * c 0 + (y₀ + dy) * c 1) = 0 at h2
  have hc0 : c 0 = 0 := ((mul_eq_zero.mp (by linarith : dx * c 0 = 0)).resolve_left hdx)
  have hc1 : c 1 = 0 := ((mul_eq_zero.mp (by linarith : dy * c 1 = 0)).resolve_left hdy)
  refine ⟨by rw [hc0, hc1] at h0; linarith, ?_⟩
  ext m; fin_cases m <;> assumption

private lemma rect_four_point_minimizer (x : Fin 4 → EuclideanSpace ℝ (Fin 2))
    {x₀ y₀ dx dy c : ℝ}
    (hx : ∀ i, x i = ![WithLp.toLp 2 ![x₀, y₀], WithLp.toLp 2 ![x₀ + dx, y₀],
      WithLp.toLp 2 ![x₀, y₀ + dy], WithLp.toLp 2 ![x₀ + dx, y₀ + dy]] i)
    (A₀ : EuclideanSpace ℝ (Fin 2)) (A₁ : Matrix (Fin 2) (Fin 2) ℝ)
    (ε : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hε : ∀ i, ε i = ![WithLp.toLp 2 ![c, -c], WithLp.toLp 2 ![-c, c],
      WithLp.toLp 2 ![-c, c], WithLp.toLp 2 ![c, -c]] i) :
    IsLLRMinimizer x (fun i ↦ endogenousAffineOutput A₁ A₀ (x i) (ε i)) A₀ A₁ := by
  rw [isLLRMinimizer_iff_normalEq]
  intro j
  have hres : ∀ i : Fin 4,
      llrResidual A₀ A₁ (x i) (endogenousAffineOutput A₁ A₀ (x i) (ε i)) = ε i :=
    fun i ↦ llrResidual_endogenousAffineOutput A₀ A₁ (x i) (ε i)
  simp_rw [hres]
  fin_cases j <;> refine ⟨?_, fun m ↦ ?_⟩
  · simp [Fin.sum_univ_four, hε]
  · fin_cases m <;> simp [Fin.sum_univ_four, hx, hε]
  · simp [Fin.sum_univ_four, hε]
  · fin_cases m <;> simp [Fin.sum_univ_four, hx, hε]

/-- Multi-bus joint intended-domain non-vacuity witness on a 4-bus (3 non-slack buses), 3-line
radial DC-PTDF power network with 2 strictly convex generators, 2 coupled RES units at $r = 20\%$
uncertainty, 2 DRPs with affine demand-curve caps equal to 20, two independent 4-point
full-rank noisy LLR fits around the current and trial commitments, and the closed-form optimal
nonzero CLEO trust-region step `s` (`IsMinOn` over the trust-region ball) jointly satisfying
`IsSEDDREnUStateFeasible`, `IsCLEOSubproblemFeasible`, and `IsChanceEnergyAdequate` across all RES
and residual realizations together with strict predicted decrease and `IsCLEOStepAccepted`. -/
theorem exists_multiBus_sedDrEnu_cleo_joint_witness :
    let μRES : ProbabilityMeasure Bool :=
      TauCeti.Probability.empiricalMeasureOfFintype ![true, false]
    ∃ (a b pBase pGMin pGMax : Fin 2 → ℝ) (pR : Fin 2 → ℝ) (r : ℝ) (ζ : Bool → Fin 2 → ℝ)
      (lam : Matrix (Fin 2) (Fin 2) ℝ) (L : Matrix (Fin 3) (Fin 3) ℝ)
      (I₁ : Matrix (Fin 3) (Fin 2) ℝ) (I₂ : Matrix (Fin 3) (Fin 2) ℝ)
      (I₃ : Matrix (Fin 3) (Fin 2) ℝ) (I₄ : Matrix (Fin 3) (Fin 4) ℝ)
      (fMax : Fin 3 → ℝ) (pL : Fin 4 → ℝ)
      (piDR pConsumerBase piS piMax : Fin 2 → ℝ) (piRR : ℝ)
      (x₁ y₁ x₂ y₂ : Fin 4 → EuclideanSpace ℝ (Fin 2))
      (A₀₁ : EuclideanSpace ℝ (Fin 2)) (A₁₁ : Matrix (Fin 2) (Fin 2) ℝ)
      (A₀₂ : EuclideanSpace ℝ (Fin 2)) (A₁₂ : Matrix (Fin 2) (Fin 2) ℝ)
      (p s : EuclideanSpace ℝ (Fin 2)) (δ η : ℝ),
      let α : Fin 2 → ℝ := participationFactor a
      let pRDMax : Fin 2 → ℝ :=
        fun j ↦ maxDRCommitment (pConsumerBase j) (piS j) (piMax j) piRR
      let μ₁ := llrEmpiricalMeasure x₁ y₁ A₀₁ A₁₁
      let μ₂ := llrEmpiricalMeasure x₂ y₂ A₀₂ A₁₂
      let uCur := cleoCenterObjEst μ₁ a b pBase α lam A₀₁ A₁₁ piDR p
      let uTrial := cleoTrialObjEst μ₂ a b pBase α lam A₀₂ A₁₂ piDR p s
      let fModCur := cleoDeterministicObj a b pBase α lam A₀₁ A₁₁ piDR p 0
      let fModTrial := cleoDeterministicObj a b pBase α lam A₀₁ A₁₁ piDR p s
      (∀ i : Fin 2, 0 < a i) ∧ (∀ i : Fin 2, 0 < b i) ∧ α 0 ≠ α 1 ∧ ∑ i : Fin 2, α i = 1 ∧
      r = 20 ∧ (∀ j : Fin 2, 0 < pR j) ∧
      (∀ ω : Bool, ζ ω ≠ 0 ∧ IsInResUncertaintyBox pR r (ζ ω)) ∧
      (∀ j : Fin 2, MemLp (fun ω ↦ ζ ω j) 2 (μRES : Measure Bool)) ∧
      (∀ j : Fin 2, ∫ ω, ζ ω j ∂(μRES : Measure Bool) = 0) ∧
      (∀ j k : Fin 2,
        lam j k = ProbabilityTheory.covariance (fun ω ↦ ζ ω j) (fun ω ↦ ζ ω k)
          (μRES : Measure Bool)) ∧
      lam 0 1 ≠ 0 ∧ 0 < ∑ j : Fin 2, ∑ k : Fin 2, lam j k ∧
      0 < ∑ i : Fin 2, varianceAdjustedCoeff lam a i * α i ^ 2 ∧
      (∀ j : Fin 2, pRDMax j = 20) ∧ (∀ j : Fin 2, 0 < piDR j) ∧
      Function.Injective (augmentedDesign x₁).mulVec ∧
      Function.Injective (augmentedDesign x₂).mulVec ∧
      IsLLRMinimizer x₁ y₁ A₀₁ A₁₁ ∧ IsLLRMinimizer x₂ y₂ A₀₂ A₁₂ ∧
      A₁₁ 0 1 ≠ 0 ∧ A₁₁ 1 0 ≠ 0 ∧
      0 < llrObjective x₁ y₁ A₀₁ A₁₁ ∧ 0 < llrObjective x₂ y₂ A₀₂ A₁₂ ∧
      s ≠ 0 ∧ 0 < δ ∧ IsInTrustRegionBall δ s ∧
      s = trustRegionLinearStep (cleoStepGradient A₁₁ piDR) δ ∧
      IsMinOn (cleoDeterministicObj a b pBase α lam A₀₁ A₁₁ piDR p)
        {s' : EuclideanSpace ℝ (Fin 2) | IsInTrustRegionBall δ s'} s ∧
      (∀ (ω : Bool) (i : Fin 4),
        IsSEDDREnUStateFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
          (resAdjustedGen pBase α (ζ ω)) (p + s).ofLp
          (llrSurrogate A₀₁ A₁₁ p s (llrResidual A₀₁ A₁₁ (x₁ i) (y₁ i))).ofLp (ζ ω)) ∧
      (∀ i : Fin 4,
        IsChanceEnergyAdequate μRES (fun ω ↦ resAdjustedGen pBase α (ζ ω)) pR
          (fun _ ↦ (llrSurrogate A₀₁ A₁₁ p s (llrResidual A₀₁ A₁₁ (x₁ i) (y₁ i))).ofLp) pL 0) ∧
      (∀ (ω : Bool) (i : Fin 4),
        IsCLEOSubproblemFeasible L I₁ I₂ I₃ I₄ pGMin pGMax fMax pRDMax pR pL
          A₀₁ A₁₁ p s (llrResidual A₀₁ A₁₁ (x₁ i) (y₁ i))
          (resAdjustedGen pBase α (ζ ω)) (ζ ω) δ) ∧
      fModTrial < fModCur ∧ 0 < η ∧ IsCLEOStepAccepted η δ uCur uTrial fModCur fModTrial s := by
  intro μRES
  let a : Fin 2 → ℝ := ![1, 3]
  let b : Fin 2 → ℝ := ![10, 20]
  let pBase : Fin 2 → ℝ := ![40, 30]
  let pGMin : Fin 2 → ℝ := ![0, 0]
  let pGMax : Fin 2 → ℝ := ![70, 70]
  let pR : Fin 2 → ℝ := ![20, 20]
  let r : ℝ := 20
  let ζ : Bool → Fin 2 → ℝ := fun ω ↦ if ω then ![3, 2] else ![-3, -2]
  let lam : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![9, 6], ![6, 4]]
  let L : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, -1, -1], ![0, -1, 0], ![0, 0, -1]]
  let I₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 1], ![0, 0], ![0, 0]]
  let I₂ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![0, 0], ![1, 0], ![0, 1]]
  let I₃ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
  let I₄ : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let fMax : Fin 3 → ℝ := ![25, 15, 25]
  let pL : Fin 4 → ℝ := ![30, 25, 25, 25]
  let piDR : Fin 2 → ℝ := ![100, 100]
  let pConsumerBase : Fin 2 → ℝ := ![60, 60]
  let piS : Fin 2 → ℝ := ![100, 100]
  let piMax : Fin 2 → ℝ := ![400, 400]
  let piRR : ℝ := 100
  let x₁ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![8, 8], WithLp.toLp 2 ![12, 8],
      WithLp.toLp 2 ![8, 12], WithLp.toLp 2 ![12, 12]]
  let ε₁ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1 / 2, -1 / 2], WithLp.toLp 2 ![-1 / 2, 1 / 2],
      WithLp.toLp 2 ![-1 / 2, 1 / 2], WithLp.toLp 2 ![1 / 2, -1 / 2]]
  let A₀₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let A₁₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 10], ![1 / 5, 3 / 5]]
  let y₁ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ endogenousAffineOutput A₁₁ A₀₁ (x₁ i) (ε₁ i)
  let x₂ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![6, 5], WithLp.toLp 2 ![8, 5],
      WithLp.toLp 2 ![6, 7], WithLp.toLp 2 ![8, 7]]
  let ε₂ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1 / 4, -1 / 4], WithLp.toLp 2 ![-1 / 4, 1 / 4],
      WithLp.toLp 2 ![-1 / 4, 1 / 4], WithLp.toLp 2 ![1 / 4, -1 / 4]]
  let A₀₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 2, 2]
  let A₁₂ : Matrix (Fin 2) (Fin 2) ℝ := A₁₁
  let y₂ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ endogenousAffineOutput A₁₂ A₀₂ (x₂ i) (ε₂ i)
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 10]
  let s : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, -4]
  let δ : ℝ := 5
  let η : ℝ := 1 / 2
  have ha_pos : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hα0 : participationFactor a 0 = 3 / 4 := by
    simp [participationFactor_apply, Fin.sum_univ_two, a]; norm_num
  have hα1 : participationFactor a 1 = 1 / 4 := by
    simp [participationFactor_apply, Fin.sum_univ_two, a]; norm_num
  have hmean : ∀ j : Fin 2, ∫ ω, ζ ω j ∂(μRES : Measure Bool) = 0 := fun j ↦ by
    rw [← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    fin_cases j <;> simp [Fin.sum_univ_two, ζ]
  have hRank₁ : Function.Injective (augmentedDesign x₁).mulVec :=
    rect_four_point_full_rank x₁ (x₀ := 8) (y₀ := 8) (dx := 4) (dy := 4)
      (by norm_num) (by norm_num) rfl (by norm_num [x₁]) (by norm_num [x₁])
  have hRank₂ : Function.Injective (augmentedDesign x₂).mulVec :=
    rect_four_point_full_rank x₂ (x₀ := 6) (y₀ := 5) (dx := 2) (dy := 2)
      (by norm_num) (by norm_num) rfl (by norm_num [x₂]) (by norm_num [x₂])
  have hMin₁ : IsLLRMinimizer x₁ y₁ A₀₁ A₁₁ :=
    rect_four_point_minimizer x₁ (x₀ := 8) (y₀ := 8) (dx := 4) (dy := 4) (c := 1 / 2)
      (fun i ↦ by fin_cases i <;> norm_num [x₁]) A₀₁ A₁₁ ε₁
      (fun i ↦ by fin_cases i <;> norm_num [ε₁])
  have hMin₂ : IsLLRMinimizer x₂ y₂ A₀₂ A₁₂ :=
    rect_four_point_minimizer x₂ (x₀ := 6) (y₀ := 5) (dx := 2) (dy := 2) (c := 1 / 4)
      (fun i ↦ by fin_cases i <;> norm_num [x₂]) A₀₂ A₁₂ ε₂
      (fun i ↦ by fin_cases i <;> norm_num [ε₂])
  have hg : cleoStepGradient A₁₁ piDR = WithLp.toLp 2 ![60, 80] := by
    apply WithLp.ofLp_injective 2; ext j; fin_cases j <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, A₁₁, piDR] <;> norm_num
  have hgnorm : ‖cleoStepGradient A₁₁ piDR‖ = 100 := by
    have hsq : ‖cleoStepGradient A₁₁ piDR‖ ^ 2 = 100 ^ 2 := by
      rw [hg, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp; norm_num
    nlinarith [norm_nonneg (cleoStepGradient A₁₁ piDR)]
  have hs_opt : s = trustRegionLinearStep (cleoStepGradient A₁₁ piDR) δ := by
    rw [trustRegionLinearStep_def]
    split_ifs with hg0
    · simp [hg0] at hgnorm
    · rw [hgnorm, hg]; apply WithLp.ofLp_injective 2; ext j
      fin_cases j <;> simp [s, δ] <;> norm_num
  have hs_ball : IsInTrustRegionBall δ s :=
    hs_opt ▸ isInTrustRegionBall_trustRegionLinearStep _ (by norm_num [δ])
  have hPred :
      cleoDeterministicObj a b pBase (participationFactor a) lam A₀₁ A₁₁ piDR p s <
        cleoDeterministicObj a b pBase (participationFactor a) lam A₀₁ A₁₁ piDR p 0 := by
    rw [cleoDeterministicObj_def, cleoDeterministicObj_def, add_zero]
    simp only [drOfferCost_apply, Fin.sum_univ_two, affineResponse_apply_sum, A₀₁, A₁₁, p, s,
      piDR, WithLp.ofLp_add, Pi.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hRatio :
      η ≤ trustRegionRatio
        (cleoCenterObjEst (llrEmpiricalMeasure x₁ y₁ A₀₁ A₁₁) a b pBase (participationFactor a)
          lam A₀₁ A₁₁ piDR p)
        (cleoTrialObjEst (llrEmpiricalMeasure x₂ y₂ A₀₂ A₁₂) a b pBase (participationFactor a)
          lam A₀₂ A₁₂ piDR p s)
        (cleoDeterministicObj a b pBase (participationFactor a) lam A₀₁ A₁₁ piDR p 0)
        (cleoDeterministicObj a b pBase (participationFactor a) lam A₀₁ A₁₁ piDR p s) := by
    rw [cleoCenterObjEst_llrEmpiricalMeasure_eq hMin₁,
      cleoTrialObjEst_llrEmpiricalMeasure_eq hMin₂, le_trustRegionRatio_iff hPred]
    simp only [cleoDeterministicObj_def, add_zero, drOfferCost_apply, Fin.sum_univ_two,
      affineResponse_apply_sum, A₀₁, A₁₁, A₀₂, A₁₂, p, s, piDR, WithLp.ofLp_add, Pi.add_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, η]
    norm_num
  have hAdeq : ∀ (ω : Bool) (i : Fin 4),
      IsEnergyAdequate (resAdjustedGen pBase (participationFactor a) (ζ ω)) pR
        (llrSurrogate A₀₁ A₁₁ p s (ε₁ i)).ofLp pL := fun ω i ↦ by
    rw [isEnergyAdequate_iff]
    cases ω <;> fin_cases i <;>
      simp only [Fin.sum_univ_four, Fin.sum_univ_two, resAdjustedGen_apply, llrSurrogate_apply,
        hα0, hα1, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        WithLp.ofLp_add, Pi.add_apply, pBase, pR, pL, p, s, A₀₁, A₁₁, ζ, ε₁,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  have hGenBnd : ∀ ω : Bool,
      IsGenBounded pGMin pGMax (resAdjustedGen pBase (participationFactor a) (ζ ω)) := fun ω ↦ by
    rw [isGenBounded_iff]; intro g; fin_cases g <;> cases ω <;>
      simp only [resAdjustedGen_apply, Fin.sum_univ_two, participationFactor_apply, a, pGMin,
        pGMax, pBase, ζ, Matrix.cons_val_zero, Matrix.cons_val_one] <;> norm_num
  have hDRBnd : IsDRCommitmentBounded
      (fun j ↦ maxDRCommitment (pConsumerBase j) (piS j) (piMax j) piRR) (p + s).ofLp := by
    rw [isDRCommitmentBounded_iff]; intro j; fin_cases j <;>
      · simp [pConsumerBase, piS, piMax, piRR, p, s, maxDRCommitment_apply]; norm_num
  refine ⟨a, b, pBase, pGMin, pGMax, pR, r, ζ, lam, L, I₁, I₂, I₃, I₄, fMax, pL,
    piDR, pConsumerBase, piS, piMax, piRR, x₁, y₁, x₂, y₂, A₀₁, A₁₁, A₀₂, A₁₂, p, s, δ, η,
    ha_pos, ?_, ?_, sum_participationFactor ha_pos, rfl, ?_, ?_, ?_, hmean, ?_, ?_, ?_, ?_,
    ?_, ?_, hRank₁, hRank₂, hMin₁, hMin₂, ?_, ?_, ?_, ?_, ?_, ?_, hs_ball, hs_opt,
    fun s' hs' ↦ hs_opt ▸ cleoDeterministicObj_trustRegionLinearStep_le a b pBase
      (participationFactor a) lam A₀₁ A₁₁ piDR p hs',
    ?_, fun i ↦ isChanceEnergyAdequate_of_forall μRES
      (fun ω ↦ by rw [llrResidual_endogenousAffineOutput]; exact hAdeq ω i) le_rfl,
    ?_, hPred, by norm_num [η], ⟨hPred, hRatio, hs_ball⟩⟩
  · intro i; fin_cases i <;> norm_num [b]
  · rw [hα0, hα1]; norm_num
  · intro j; fin_cases j <;> norm_num [pR]
  · intro ω
    refine ⟨fun h0 ↦ ?_, ?_⟩
    · have h00 := congrFun h0 0; cases ω <;> simp [ζ] at h00
    · rw [isInResUncertaintyBox_iff]; intro j; fin_cases j <;> cases ω <;> norm_num [pR, r, ζ]
  · intro _; exact MemLp.of_discrete
  · intro j k
    rw [ProbabilityTheory.covariance, hmean j, hmean k,
      ← ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure,
      TauCeti.Probability.toFiniteMeasure_empiricalMeasureOfFintype,
      TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass]
    fin_cases j <;> fin_cases k <;>
      · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
          Fintype.card_fin, smul_eq_mul, sub_zero, lam, ζ]
        norm_num
  · simp [lam]
  · simp [Fin.sum_univ_two, lam]; norm_num
  · simp only [Fin.sum_univ_two, varianceAdjustedCoeff_apply, hα0, hα1, lam, a, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro j; fin_cases j <;> exact section4_maxDRCommitment_eval
  · intro j; fin_cases j <;> norm_num [piDR]
  · simp [A₁₁]
  · simp [A₁₁]
  · rw [llrObjective_def, Fin.sum_univ_four]
    have hres : ∀ i : Fin 4, llrResidual A₀₁ A₁₁ (x₁ i) (y₁ i) = ε₁ i :=
      fun i ↦ llrResidual_endogenousAffineOutput A₀₁ A₁₁ (x₁ i) (ε₁ i)
    simp only [hres, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs,
      sq_abs, ε₁, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · rw [llrObjective_def, Fin.sum_univ_four]
    have hres : ∀ i : Fin 4, llrResidual A₀₂ A₁₂ (x₂ i) (y₂ i) = ε₂ i :=
      fun i ↦ llrResidual_endogenousAffineOutput A₀₂ A₁₂ (x₂ i) (ε₂ i)
    simp only [hres, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.isValue, Real.norm_eq_abs,
      sq_abs, ε₂, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro hs0; simpa [s] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hs0
  · norm_num [δ]
  · intro ω i
    rw [llrResidual_endogenousAffineOutput A₀₁ A₁₁ (x₁ i) (ε₁ i), isSEDDREnUStateFeasible_iff]
    refine ⟨hAdeq ω i, ?_, hGenBnd ω, hDRBnd⟩
    rw [isLineFlowFeasible_iff]
    intro l
    fin_cases l <;> cases ω <;> fin_cases i <;>
      simp only [linePowerFlow_apply, nodalNetInjection_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, resAdjustedGen_apply,
        llrSurrogate_apply, hα0, hα1, Matrix.transpose_apply, Matrix.of_apply, WithLp.ofLp_add,
        Pi.add_apply, L, I₁, I₂, I₃, I₄, pBase, pR, pL, fMax, p, s, A₀₁, A₁₁, ζ, ε₁,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  · intro ω i
    rw [llrResidual_endogenousAffineOutput A₀₁ A₁₁ (x₁ i) (ε₁ i), isCLEOSubproblemFeasible_iff]
    refine ⟨(isSurrogateEnergyAdequate_iff).mpr (hAdeq ω i), ?_, hGenBnd ω, hDRBnd, hs_ball⟩
    rw [isLineFlowFeasible_iff]
    intro l
    fin_cases l <;> cases ω <;>
      simp only [linePowerFlow_apply, nodalNetInjection_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two, resAdjustedGen_apply,
        hα0, hα1, Matrix.of_apply, WithLp.ofLp_add, Pi.add_apply, L, I₁, I₂, I₃, I₄, pBase, pR,
        pL, fMax, p, s, ζ, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num

end MultiBusJointWitness

end Papers.arxiv_2212_09160

end
