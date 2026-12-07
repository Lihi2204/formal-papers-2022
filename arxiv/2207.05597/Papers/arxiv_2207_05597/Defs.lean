module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengmeng Song, Yong Xia, Jinyang Zheng, "On
   globally solving nonconvex trust region subproblem via projected gradient method",
   arXiv:2207.05597, https://arxiv.org/abs/2207.05597. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.TrustRegion.MoreSorensen
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Lifted Projected Gradient Methods on Trust-Region Subproblems

Canonical carriers, problem formulations, optimality/stationarity predicates, easy/hard case
classifications, lifted $2n$-dimensional reformulations, projected gradient iterations, and
recovery operators for Song, Xia, and Zheng (`arXiv:2207.05597`).

## Main declarations

- **Feasible sets & spectral quantities**: `unitBall`, `unitSphere`, `minEig`, `opNormMat`.
- **Trust-region subproblem (TRS) & convex reformulation (C)**: `trsObj`, `trsGrad`,
  `trsOptVal`, `IsTrsGlobalMin`, `convexReformObj`, `convexReformOptVal`, `IsConvexReformGlobalMin`.
- **Stationarity, KKT & easy/hard classification**: `IsTrsKKT`, `IsTrsStationary`,
  `IsTrsSaddle`, `IsEasyCase`, `IsHardCase`, `IsHardCaseI`, `IsHardCaseII`, `IsIllCase`,
  `IsWellCase`.
- **Projected gradient iterations**: `pgStep`, `pgStep_eq_ite`, `pgSeq`, `pgeStep`, `pgeSeq`.
- **Lifted $2n$-dimensional reformulations (D)/(D') and Algorithm 1**: `liftMat`, `liftVec`,
  `liftedObj`, `liftedOptVal`, `IsLiftedGlobalMin`, `IsLiftedSecondOrderStationary`,
  `liftedPgSeq`, `recoverTrsSol`, `algorithm1Seq`, `algorithm1Out`.
- **Equality-constrained (TRSe), lifted (De), and general (GPG)**: `trseOptVal`,
  `IsTrseGlobalMin`, `IsTrseKKT`, `IsTrseStationary`, `IsTrseSecondOrderStationary`,
  `liftedPgeSeq`, `gpgStep`, `gpgSeq`.

## Source correspondence

- `TRS_Solving_0711.tex` (`arXiv:2207.05597v1`):
  - Problem `(TRS)` (line 97): `trsObj`, `trsOptVal`, `IsTrsGlobalMin`, `unitBall`.
  - Problem `(C)` (line 103): `convexReformObj`, `convexReformOptVal`, `IsConvexReformGlobalMin`.
  - Method `(PG)` (line 112): `pgStep`, `pgStep_eq_ite`, `pgSeq`.
  - Problem `(TRSe)` (line 148) & Method `(PGe)` (line 153): `trseOptVal`, `IsTrseGlobalMin`,
    `unitSphere`, `pgeStep`, `pgeSeq`.
  - Equations `(2.1)`–`(2.2)` (line 190) & Table 1: `IsTrsKKT`, `IsTrsStationary`,
    `IsTrsSaddle`, `IsEasyCase`, `IsHardCase`, `IsHardCaseI`, `IsHardCaseII`, `IsIllCase`,
    `IsWellCase`.
  - Problem `(D)` (line 334) & Algorithm 1 (line 576):
    `liftMat`, `liftVec`, `liftedObj`, `liftedOptVal`, `IsLiftedGlobalMin`,
    `IsLiftedSecondOrderStationary`, `liftedPgSeq`, `recoverTrsSol`, `algorithm1Seq`,
    `algorithm1Out`.
  - Problem `(4.1)` (line 670) & Method `(PGe2)` (line 752): `gpgStep`, `gpgSeq`,
    `IsTrseKKT`, `IsTrseStationary`, `IsTrseSecondOrderStationary`, `liftedPgeSeq`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2207_05597

/-! ### Feasible Sets and Spectral Quantities -/

section FeasibleAndSpectral

variable (ι : Type*) [Fintype ι]

/-- The closed unit Euclidean ball `B_n = {x ∈ EuclideanSpace ℝ ι | ‖x‖ ≤ 1}`. -/
@[expose] noncomputable def unitBall : Set (EuclideanSpace ℝ ι) :=
  Metric.closedBall 0 1

lemma unitBall_def : unitBall ι = Metric.closedBall 0 1 := rfl

@[simp, grind =]
lemma mem_unitBall_iff (x : EuclideanSpace ℝ ι) : x ∈ unitBall ι ↔ ‖x‖ ≤ 1 := by
  simp [unitBall]

/-- The unit Euclidean sphere `∂B_n = {x ∈ EuclideanSpace ℝ ι | ‖x‖ = 1}`. -/
@[expose] noncomputable def unitSphere : Set (EuclideanSpace ℝ ι) :=
  Metric.sphere 0 1

lemma unitSphere_def : unitSphere ι = Metric.sphere 0 1 := rfl

@[simp, grind =]
lemma mem_unitSphere_iff (x : EuclideanSpace ℝ ι) : x ∈ unitSphere ι ↔ ‖x‖ = 1 := by
  simp [unitSphere]

lemma unitSphere_subset_unitBall : unitSphere ι ⊆ unitBall ι := by
  intro x hx
  simp only [mem_unitSphere_iff] at hx
  simp [hx]

lemma nonempty_unitBall : (unitBall ι).Nonempty :=
  ⟨0, by simp⟩

lemma isClosed_unitBall : IsClosed (unitBall ι) :=
  Metric.isClosed_closedBall

lemma convex_unitBall : Convex ℝ (unitBall ι) :=
  convex_closedBall 0 1

lemma isCompact_unitBall : IsCompact (unitBall ι) :=
  isCompact_closedBall 0 1

lemma isCompact_unitSphere : IsCompact (unitSphere ι) :=
  isCompact_sphere 0 1

end FeasibleAndSpectral

section MatrixQuantities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Minimum eigenvalue `λ₁ = λ_min(H)` of a real symmetric matrix `H` on a nonempty index type `ι`.
Uses `sInf (Set.range hH.eigenvalues)` so no extra `[Nonempty ι]` is needed in the signature;
when `[Nonempty ι]` holds, it equals `⨅ i, hH.eigenvalues i`. -/
@[expose] noncomputable def minEig (H : Matrix ι ι ℝ) : ℝ :=
  if hH : H.IsHermitian then sInf (Set.range hH.eigenvalues) else 0

lemma minEig_def (H : Matrix ι ι ℝ) :
    minEig H = if hH : H.IsHermitian then sInf (Set.range hH.eigenvalues) else 0 := rfl

lemma minEig_of_isHermitian {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    minEig H = sInf (Set.range hH.eigenvalues) :=
  dite_eq_left hH

lemma minEig_eq_ciInf {H : Matrix ι ι ℝ} (hH : H.IsHermitian) :
    minEig H = ⨅ i, hH.eigenvalues i := by
  rw [minEig_of_isHermitian hH, sInf_range]

/-- Spectral (Euclidean operator) norm `L = ‖H‖₂` of a matrix `H : Matrix ι ι ℝ`. -/
@[expose] noncomputable def opNormMat (H : Matrix ι ι ℝ) : ℝ :=
  ‖H‖

lemma opNormMat_def (H : Matrix ι ι ℝ) : opNormMat H = ‖H‖ := rfl

lemma opNormMat_nonneg (H : Matrix ι ι ℝ) : 0 ≤ opNormMat H :=
  norm_nonneg H

end MatrixQuantities

/-! ### Trust-Region Subproblem (TRS), Convex Reformulation (C), and KKT Conditions -/

section TrsDefinitions

variable {ι : Type*} [Fintype ι]

/-- Quadratic objective `q(x) = (1/2) xᵀ H x + cᵀ x` of `(TRS)` on `EuclideanSpace ℝ ι`,
delegating directly to `Optimization.trQuadModel`. -/
@[expose] noncomputable def trsObj (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  Optimization.trQuadModel H c x.ofLp

lemma trsObj_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    trsObj H c x = dotProduct c x.ofLp + (1 / 2) * dotProduct x.ofLp (H.mulVec x.ofLp) := rfl

@[simp, grind =]
lemma trsObj_zero (H : Matrix ι ι ℝ) (c : ι → ℝ) : trsObj H c 0 = 0 := by
  simp [trsObj]

/-- Euclidean gradient `∇q(x) = H x + c` of the quadratic objective `trsObj H c` for symmetric
`H`. -/
@[expose] noncomputable def trsGrad (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (H.mulVec x.ofLp + c)

lemma trsGrad_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    trsGrad H c x = WithLp.toLp 2 (H.mulVec x.ofLp + c) := rfl

lemma trsGrad_apply (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    (trsGrad H c x).ofLp i = H.mulVec x.ofLp i + c i := rfl

/-- Optimal value `v(TRS) = inf { q(x) | x ∈ B_n }`. -/
@[expose] noncomputable def trsOptVal (H : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sInf (trsObj H c '' unitBall ι)

lemma trsOptVal_def (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    trsOptVal H c = sInf (trsObj H c '' unitBall ι) := rfl

/-- `x*` is a global minimizer of `(TRS)`: `x* ∈ B_n` and `q(x*) ≤ q(x)` for all `x ∈ B_n`. -/
@[expose] def IsTrsGlobalMin (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ unitBall ι ∧ ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y

lemma isTrsGlobalMin_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrsGlobalMin H c x = (x ∈ unitBall ι ∧ ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y) := rfl

@[simp, grind =]
lemma isTrsGlobalMin_iff (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrsGlobalMin H c x ↔ x ∈ unitBall ι ∧ ∀ y ∈ unitBall ι, trsObj H c x ≤ trsObj H c y :=
  Iff.rfl

/-- Objective function `q(x) + min{λ₁/2, 0}(1 - xᵀ x)` of the convex reformulation `(C)`. -/
@[expose] noncomputable def convexReformObj [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  trsObj H c x + min (minEig H / 2) 0 * (1 - ‖x‖ ^ 2)

lemma convexReformObj_def [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    convexReformObj H c x = trsObj H c x + min (minEig H / 2) 0 * (1 - ‖x‖ ^ 2) := rfl

/-- Optimal value `v(C)` of the convex reformulation `(C)`. -/
@[expose] noncomputable def convexReformOptVal [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    ℝ :=
  sInf (convexReformObj H c '' unitBall ι)

/-- `x*` is a global minimizer of `(C)`. -/
@[expose] def IsConvexReformGlobalMin [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ unitBall ι ∧ ∀ y ∈ unitBall ι, convexReformObj H c x ≤ convexReformObj H c y

lemma isConvexReformGlobalMin_def [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    IsConvexReformGlobalMin H c x =
      (x ∈ unitBall ι ∧ ∀ y ∈ unitBall ι, convexReformObj H c x ≤ convexReformObj H c y) := rfl

/-- KKT optimality condition for `(TRS)` with multiplier `lam / 2` (`lam ≥ 0`), delegating to
`Optimization.IsTrBallKKT H c 1 x.ofLp lam`. -/
@[expose] def IsTrsKKT [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (lam : ℝ) : Prop :=
  Optimization.IsTrBallKKT H c 1 x.ofLp lam

lemma isTrsKKT_def [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (lam : ℝ) :
    IsTrsKKT H c x lam = Optimization.IsTrBallKKT H c 1 x.ofLp lam := rfl

@[simp, grind =]
lemma isTrsKKT_iff [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (lam : ℝ) :
    IsTrsKKT H c x lam ↔
      0 ≤ lam ∧ (H + lam • 1).mulVec x.ofLp = -c ∧ ‖x‖ ≤ 1 ∧ lam * (‖x‖ - 1) = 0 := by
  rw [isTrsKKT_def, Optimization.isTrBallKKT_iff]

/-- `x` is a first-order stationary point of `(TRS)` if there exists `lam ≥ 0` satisfying KKT. -/
@[expose] def IsTrsStationary [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ lam : ℝ, IsTrsKKT H c x lam

lemma isTrsStationary_def [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    IsTrsStationary H c x = ∃ lam : ℝ, IsTrsKKT H c x lam := rfl

/-- `x` is a saddle point of `(TRS)` if it is stationary on `B_n` without being a local minimizer
on `B_n`. -/
@[expose] def IsTrsSaddle [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  IsTrsStationary H c x ∧ ¬ IsLocalMinOn (trsObj H c) (unitBall ι) x

lemma isTrsSaddle_def [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    IsTrsSaddle H c x = (IsTrsStationary H c x ∧ ¬ IsLocalMinOn (trsObj H c) (unitBall ι) x) := rfl

end TrsDefinitions

/-! ### Easy Case and Hard Case Classification (Table 1) -/

section CaseClassification

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Range membership `c ∈ Range(H - λ₁ I)` expressed via matrix-vector multiplication. -/
@[expose] def inShiftedRange (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  ∃ u : ι → ℝ, (H - minEig H • 1).mulVec u = c

lemma inShiftedRange_def (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    inShiftedRange H c = ∃ u : ι → ℝ, (H - minEig H • 1).mulVec u = c := rfl

/-- The "easy case" of `(TRS)`: `c ∉ Range(H - λ₁ I)`. -/
@[expose] def IsEasyCase (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  ¬ inShiftedRange H c

lemma isEasyCase_def (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    IsEasyCase H c = ¬ inShiftedRange H c := rfl

/-- The "hard case" of `(TRS)`: `c ∈ Range(H - λ₁ I)`. -/
@[expose] def IsHardCase (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  inShiftedRange H c

lemma isHardCase_def (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    IsHardCase H c = inShiftedRange H c := rfl

/-- Subcase (i) of the hard case: `c ∈ Range(H - λ₁ I)` and every global minimizer has KKT
multiplier `λ* > -λ₁`. -/
@[expose] def IsHardCaseI (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  IsHardCase H c ∧ ∀ x lam, IsTrsGlobalMin H c x → IsTrsKKT H c x lam → -minEig H < lam

/-- Subcase (ii) of the hard case: `c ∈ Range(H - λ₁ I)`, global KKT multiplier satisfies
`λ* = -λ₁`, and `‖(H - λ₁ I)† c‖ < 1`. -/
@[expose] def IsHardCaseII (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  IsHardCase H c ∧
    (∃ x lam, IsTrsGlobalMin H c x ∧ IsTrsKKT H c x lam ∧ lam = -minEig H) ∧
    ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ < 1

/-- Subcase (iii) of the hard case ("ill case"): `c ∈ Range(H - λ₁ I)`, global KKT multiplier
satisfies `λ* = -λ₁`, and `‖(H - λ₁ I)† c‖ = 1`. -/
@[expose] def IsIllCase (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  IsHardCase H c ∧
    (∃ x lam, IsTrsGlobalMin H c x ∧ IsTrsKKT H c x lam ∧ lam = -minEig H) ∧
    ‖WithLp.toLp 2 ((H - minEig H • 1).pinv.mulVec c)‖ = 1

/-- The "well case" of `(TRS)`: either the easy case or hard case (i) or hard case (ii). -/
@[expose] def IsWellCase (H : Matrix ι ι ℝ) (c : ι → ℝ) : Prop :=
  IsEasyCase H c ∨ IsHardCaseI H c ∨ IsHardCaseII H c

lemma isWellCase_def (H : Matrix ι ι ℝ) (c : ι → ℝ) :
    IsWellCase H c = (IsEasyCase H c ∨ IsHardCaseI H c ∨ IsHardCaseII H c) := rfl

end CaseClassification

/-! ### Projected Gradient Iterations (PG) and (PGe) -/

section ProjectedGradientIterates

variable {ι : Type*} [Fintype ι]

/-- One step of the classical projected gradient method `(PG)` on the closed unit ball `B_n`:
`x ↦ P_{B_n}(x - η ∇q(x))`. -/
@[expose] noncomputable def pgStep (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  Optimization.metricProj (unitBall ι) (x - η • trsGrad H c x)

lemma pgStep_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    pgStep H c η x = Optimization.metricProj (unitBall ι) (x - η • trsGrad H c x) := rfl

/-- Closed-form expression for metric projection onto the closed unit Euclidean ball `B_n`. -/
lemma metricProj_unitBall_eq_ite (y : EuclideanSpace ℝ ι) :
    Optimization.metricProj (unitBall ι) y = if ‖y‖ ≤ 1 then y else ‖y‖⁻¹ • y := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_unitBall ι) (isClosed_unitBall ι)
    (convex_unitBall ι)]
  split_ifs with hy
  · refine ⟨by simpa using hy, fun z _ ↦ by simp⟩
  · push Not at hy
    have hy_pos : 0 < ‖y‖ := zero_lt_one.trans hy
    have hnorm : ‖‖y‖⁻¹ • y‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
        inv_mul_cancel₀ hy_pos.ne']
    refine ⟨by simp [hnorm], fun z hz ↦ ?_⟩
    simp only [mem_unitBall_iff] at hz
    have hsub : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by
      rw [sub_smul, one_smul]
    rw [hsub, real_inner_smul_left]
    have hfactor : 0 ≤ 1 - ‖y‖⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hy.le)
    refine mul_nonpos_of_nonneg_of_nonpos hfactor ?_
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hinner : inner ℝ y z ≤ ‖y‖ * ‖z‖ := real_inner_le_norm y z
    have hmul : ‖y‖ * ‖z‖ ≤ ‖y‖ * 1 := mul_le_mul_of_nonneg_left hz hy_pos.le
    have hinv : ‖y‖⁻¹ * (‖y‖ ^ 2) = ‖y‖ := by
      field_simp [hy_pos.ne']
    linarith

/-- Closed-form piecewise formula (1.3) for one step of `(PG)`. -/
lemma pgStep_eq_ite (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    pgStep H c η x =
      let y := x - η • trsGrad H c x
      if ‖y‖ ≤ 1 then y else ‖y‖⁻¹ • y := by
  rw [pgStep_def, metricProj_unitBall_eq_ite]

lemma pgStep_mem_unitBall (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    pgStep H c η x ∈ unitBall ι :=
  Optimization.metricProj_mem (nonempty_unitBall ι) (isClosed_unitBall ι) (convex_unitBall ι) _

/-- Sequence `{x^k}_{k=0}^∞` generated by `(PG)` initialized at `x₀`. -/
@[expose] noncomputable def pgSeq (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | k + 1 => pgStep H c η (pgSeq H c η x₀ k)

@[simp]
lemma pgSeq_zero (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    pgSeq H c η x₀ 0 = x₀ := rfl

@[simp]
lemma pgSeq_succ (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pgSeq H c η x₀ (k + 1) = pgStep H c η (pgSeq H c η x₀ k) := rfl

lemma pgSeq_mem_unitBall {H : Matrix ι ι ℝ} {c : ι → ℝ} {η : ℝ} {x₀ : EuclideanSpace ℝ ι}
    (hx₀ : x₀ ∈ unitBall ι) (k : ℕ) : pgSeq H c η x₀ k ∈ unitBall ι := by
  cases k with
  | zero => exact hx₀
  | succ k => exact pgStep_mem_unitBall H c η _

/-- One step of `(PGe)` on the unit sphere `∂B_n`, staying fixed if `x - η ∇q(x) = 0`. -/
@[expose] noncomputable def pgeStep (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  let s := x - η • trsGrad H c x
  if s = 0 then x else ‖s‖⁻¹ • s

lemma pgeStep_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x : EuclideanSpace ℝ ι) :
    pgeStep H c η x =
      let s := x - η • trsGrad H c x
      if s = 0 then x else ‖s‖⁻¹ • s := rfl

lemma pgeStep_mem_unitSphere {H : Matrix ι ι ℝ} {c : ι → ℝ} {η : ℝ}
    {x : EuclideanSpace ℝ ι} (hx : x ∈ unitSphere ι) :
    pgeStep H c η x ∈ unitSphere ι := by
  rw [pgeStep_def]
  dsimp only
  split_ifs with hs
  · exact hx
  · have hpos : 0 < ‖x - η • trsGrad H c x‖ := norm_pos_iff.mpr hs
    simp [norm_smul, inv_mul_cancel₀ hpos.ne']

/-- Sequence `{x^k}_{k=0}^∞` generated by `(PGe)` initialized at `x₀`. -/
@[expose] noncomputable def pgeSeq (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | k + 1 => pgeStep H c η (pgeSeq H c η x₀ k)

@[simp]
lemma pgeSeq_zero (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) :
    pgeSeq H c η x₀ 0 = x₀ := rfl

@[simp]
lemma pgeSeq_succ (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    pgeSeq H c η x₀ (k + 1) = pgeStep H c η (pgeSeq H c η x₀ k) := rfl

lemma pgeSeq_mem_unitSphere {H : Matrix ι ι ℝ} {c : ι → ℝ} {η : ℝ}
    {x₀ : EuclideanSpace ℝ ι} (hx₀ : x₀ ∈ unitSphere ι) (k : ℕ) :
    pgeSeq H c η x₀ k ∈ unitSphere ι := by
  induction k with
  | zero => exact hx₀
  | succ k ih => exact pgeStep_mem_unitSphere ih

end ProjectedGradientIterates

/-! ### Lifted $2n$-Dimensional Reformulation (D)/(D') and Algorithm 1 -/

section LiftedVectors

variable {ι : Type*}

/-- Block-diagonal lifted Hessian `A = diag(H, H)` on `ι ⊕ ι`. -/
@[expose] def liftMat (H : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks H 0 0 H

lemma liftMat_def (H : Matrix ι ι ℝ) : liftMat H = Matrix.fromBlocks H 0 0 H := rfl

/-- Lifted linear vector `a = (c, 0)` on `ι ⊕ ι`. -/
@[expose] def liftVec (c : ι → ℝ) : ι ⊕ ι → ℝ :=
  Sum.elim c 0

lemma liftVec_def (c : ι → ℝ) : liftVec c = Sum.elim c 0 := rfl

@[simp]
lemma liftVec_inl (c : ι → ℝ) (i : ι) : liftVec c (Sum.inl i) = c i := rfl

@[simp]
lemma liftVec_inr (c : ι → ℝ) (i : ι) : liftVec c (Sum.inr i) = 0 := rfl

/-- Pair-to-sum Euclidean embedding `(x, y) ↦ z ∈ EuclideanSpace ℝ (ι ⊕ ι)`. -/
@[expose] def pairToLifted (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ (ι ⊕ ι) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

lemma pairToLifted_def (x y : EuclideanSpace ℝ ι) :
    pairToLifted x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := rfl

/-- First component `x` of a lifted vector `z ∈ EuclideanSpace ℝ (ι ⊕ ι)`. -/
@[expose] def liftedFst (z : EuclideanSpace ℝ (ι ⊕ ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i))

lemma liftedFst_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    liftedFst z = WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inl i)) := rfl

/-- Second component `y` of a lifted vector `z ∈ EuclideanSpace ℝ (ι ⊕ ι)`. -/
@[expose] def liftedSnd (z : EuclideanSpace ℝ (ι ⊕ ι)) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i))

lemma liftedSnd_def (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    liftedSnd z = WithLp.toLp 2 (fun i ↦ z.ofLp (Sum.inr i)) := rfl

@[simp]
lemma liftedFst_pairToLifted (x y : EuclideanSpace ℝ ι) :
    liftedFst (pairToLifted x y) = x := by
  ext i; rfl

@[simp]
lemma liftedSnd_pairToLifted (x y : EuclideanSpace ℝ ι) :
    liftedSnd (pairToLifted x y) = y := by
  ext i; rfl

@[simp]
lemma pairToLifted_liftedFst_liftedSnd (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    pairToLifted (liftedFst z) (liftedSnd z) = z := by
  ext s
  cases s <;> rfl

end LiftedVectors

section LiftedReformulationDefs

variable {ι : Type*} [Fintype ι]

lemma norm_pairToLifted_sq (x y : EuclideanSpace ℝ ι) :
    ‖pairToLifted x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp [pairToLifted, Fintype.sum_sum_type]

lemma norm_lifted_sq (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    ‖z‖ ^ 2 = ‖liftedFst z‖ ^ 2 + ‖liftedSnd z‖ ^ 2 := by
  conv_lhs => rw [← pairToLifted_liftedFst_liftedSnd z]
  exact norm_pairToLifted_sq _ _

/-- Objective `f(z) = (1/2) zᵀ A z + aᵀ z` of the lifted problem `(D')`. -/
@[expose] noncomputable def liftedObj (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) : ℝ :=
  trsObj (liftMat H) (liftVec c) z

lemma liftedObj_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (z : EuclideanSpace ℝ (ι ⊕ ι)) :
    liftedObj H c z = trsObj (liftMat H) (liftVec c) z := rfl

lemma liftedObj_pairToLifted (H : Matrix ι ι ℝ) (c : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    liftedObj H c (pairToLifted x y) = trsObj H c x + trsObj H 0 y := by
  rw [liftedObj_def, trsObj_def, trsObj_def, trsObj_def]
  simp only [pairToLifted_def, liftMat_def, liftVec_def,
    dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.zero_apply]
  simp
  ring

/-- Optimal value `v(D)` of the lifted problem `(D')`. -/
@[expose] noncomputable def liftedOptVal (H : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  trsOptVal (liftMat H) (liftVec c)

/-- `z*` is a global minimizer of `(D')`. -/
@[expose] def IsLiftedGlobalMin (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (z : EuclideanSpace ℝ (ι ⊕ ι)) : Prop :=
  IsTrsGlobalMin (liftMat H) (liftVec c) z

/-- Second-order stationarity predicate (Proposition 3.3) for `(D)` at `(x*, y*) ∈ B_{2n}`. -/
@[expose] def IsLiftedSecondOrderStationary [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x y : EuclideanSpace ℝ ι) : Prop :=
  ∃ lam : ℝ, IsTrsKKT (liftMat H) (liftVec c) (pairToLifted x y) lam ∧
    (‖x‖ ^ 2 + ‖y‖ ^ 2 < 1 → H.PosSemidef) ∧
    (‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 →
      ∀ u v : ι → ℝ, dotProduct u x.ofLp + dotProduct v y.ofLp = 0 →
        0 ≤ dotProduct u ((H + lam • 1).mulVec u) + dotProduct v ((H + lam • 1).mulVec v))

/-- Sequence `{z^k}_{k=0}^∞` generated by `(PG2)` on `(D')`. -/
@[expose] noncomputable def liftedPgSeq (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) : ℕ → EuclideanSpace ℝ (ι ⊕ ι) :=
  pgSeq (liftMat H) (liftVec c) η z₀

/-- Closed-form recovery formula (3.3) mapping a point `(x̃, ỹ) ∈ B_{2n}` to `x* ∈ B_n`. -/
@[expose] noncomputable def recoverTrsSol (x y : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  if y = 0 then x
  else
    let xy := inner ℝ x y
    let yy := inner ℝ y y
    let xx := inner ℝ x x
    let θ := (Real.sqrt (xy ^ 2 + yy * (1 - xx)) - xy) / yy
    x + θ • y

lemma recoverTrsSol_of_eq_zero {x y : EuclideanSpace ℝ ι} (hy : y = 0) :
    recoverTrsSol x y = x := by
  simp [recoverTrsSol, hy]

lemma recoverTrsSol_of_ne_zero {x y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    recoverTrsSol x y =
      x + ((Real.sqrt ((inner ℝ x y) ^ 2 + inner ℝ y y * (1 - inner ℝ x x)) -
        inner ℝ x y) / inner ℝ y y) • y := by
  simp [recoverTrsSol, hy]

/-- Iterates of Algorithm 1 on `B_{2n}`. -/
@[expose] noncomputable def algorithm1Seq (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) (k : ℕ) : EuclideanSpace ℝ (ι ⊕ ι) :=
  liftedPgSeq H c η z₀ k

/-- Recovered `(TRS)` candidate after `k` iterations of Algorithm 1. -/
@[expose] noncomputable def algorithm1Out (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) (k : ℕ) : EuclideanSpace ℝ ι :=
  let zk := algorithm1Seq H c η z₀ k
  recoverTrsSol (liftedFst zk) (liftedSnd zk)

end LiftedReformulationDefs

/-! ### Equality-Constrained (TRSe), Lifted (De), and General (GPG) -/

section EqualityConstrainedDefs

variable {ι : Type*} [Fintype ι]

/-- Optimal value `v(TRSe) = inf { q(x) | x ∈ ∂B_n }`. -/
@[expose] noncomputable def trseOptVal (H : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  sInf (trsObj H c '' unitSphere ι)

/-- `x*` is a global minimizer of `(TRSe)`. -/
@[expose] def IsTrseGlobalMin (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) : Prop :=
  x ∈ unitSphere ι ∧ ∀ y ∈ unitSphere ι, trsObj H c x ≤ trsObj H c y

lemma isTrseGlobalMin_def (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrseGlobalMin H c x =
      (x ∈ unitSphere ι ∧ ∀ y ∈ unitSphere ι, trsObj H c x ≤ trsObj H c y) := rfl

@[simp, grind =]
lemma isTrseGlobalMin_iff (H : Matrix ι ι ℝ) (c : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    IsTrseGlobalMin H c x ↔ x ∈ unitSphere ι ∧ ∀ y ∈ unitSphere ι, trsObj H c x ≤ trsObj H c y :=
  Iff.rfl

/-- KKT condition for `(TRSe)` with multiplier `lam / 2`: `(H + lam I) x + c = 0` and `‖x‖ = 1`
(note `lam ∈ ℝ` may be negative for equality constraints). -/
@[expose] def IsTrseKKT [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (lam : ℝ) : Prop :=
  (H + lam • 1).mulVec x.ofLp = -c ∧ ‖x‖ = 1

lemma isTrseKKT_def [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (lam : ℝ) :
    IsTrseKKT H c x lam = ((H + lam • 1).mulVec x.ofLp = -c ∧ ‖x‖ = 1) := rfl

@[simp, grind =]
lemma isTrseKKT_iff [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) (lam : ℝ) :
    IsTrseKKT H c x lam ↔ (H + lam • 1).mulVec x.ofLp = -c ∧ ‖x‖ = 1 :=
  Iff.rfl

/-- `x` is a first-order stationary point of `(TRSe)`. -/
@[expose] def IsTrseStationary [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ lam : ℝ, IsTrseKKT H c x lam

/-- Second-order stationarity predicate for `(TRSe)` at `x* ∈ ∂B_n`. -/
@[expose] def IsTrseSecondOrderStationary [DecidableEq ι] (H : Matrix ι ι ℝ) (c : ι → ℝ)
    (x : EuclideanSpace ℝ ι) : Prop :=
  ∃ lam : ℝ, IsTrseKKT H c x lam ∧
    ∀ u : ι → ℝ, dotProduct u x.ofLp = 0 → 0 ≤ dotProduct u ((H + lam • 1).mulVec u)

/-- Sequence `{z^k}_{k=0}^∞` generated by `(PGe2)` on `(De)`. -/
@[expose] noncomputable def liftedPgeSeq (H : Matrix ι ι ℝ) (c : ι → ℝ) (η : ℝ)
    (z₀ : EuclideanSpace ℝ (ι ⊕ ι)) : ℕ → EuclideanSpace ℝ (ι ⊕ ι) :=
  pgeSeq (liftMat H) (liftVec c) η z₀

/-- Metric projection set `P_Q(y) = {x ∈ Q | ∀ z ∈ Q, ‖x - y‖ ≤ ‖z - y‖}` onto a general
closed nonempty set `Q`. -/
@[expose] def metricProjSet {E : Type*} [PseudoMetricSpace E] (Q : Set E) (y : E) : Set E :=
  {x ∈ Q | ∀ z ∈ Q, dist x y ≤ dist z y}

/-- Generalized projected gradient `(GPG)` next-iterate relation (`TRS_Solving_0711.tex:677`):
`x' ∈ argmin { ‖x - xₖ‖² | x ∈ P_Q(xₖ - η_e ∇h(xₖ)) }`. -/
@[expose] def IsGpgStep {E : Type*} [PseudoMetricSpace E] (gradH : E → E) (Q : Set E)
    (η : ℝ) [SMul ℝ E] [Sub E] (x x' : E) : Prop :=
  let s := x - η • gradH x
  x' ∈ metricProjSet Q s ∧ ∀ z ∈ metricProjSet Q s, dist x' x ≤ dist z x

end EqualityConstrainedDefs

end Papers.arxiv_2207_05597
