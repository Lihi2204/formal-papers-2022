/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spyridon Pougkakiotis, Dionysis Kalogerias,
   "A Zeroth-Order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
   Optimization", arXiv:2205.01633, https://arxiv.org/abs/2205.01633, DOI:
   https://doi.org/10.1137/22m1494270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.SemismoothProjection
public import PaperLib.Statistics.HighDimensional.SoftThresholding
public import Papers.arxiv_2205_01633.GaussianSmoothingBridge
public import TauCeti.Probability.Process.EmpiricalMeasure

/-!
# Applications, Comparison Schemes, and Automated Tuning for Weakly Convex Optimization

Concrete zeroth-order and subgradient comparison schemes, phase-retrieval weak convexity and exact
subdifferential calculus, discretized PDE-constrained quadratic programming with ADMM splitting
equivalence and closed-form box-constrained soft-thresholding `w`-subproblem updates, and
population/empirical automated hyper-parameter tuning for Spyridon Pougkakiotis and Dionysios S.
Kalogerias, *A Zeroth-order Proximal Stochastic Gradient Method for Weakly Convex Stochastic
Optimization* (`arXiv:2205.01633`, Section 4).

## Main declarations

* **Comparison zeroth-order & subgradient schemes**:
  `Papers.«arxiv-2205.01633».dszProxSGEst`, `Papers.«arxiv-2205.01633».dszProxSGStep`,
  `Papers.«arxiv-2205.01633».dszProxSGEst_zero_left`,
  `Papers.«arxiv-2205.01633».uniZProxSGEst`, `Papers.«arxiv-2205.01633».uniZProxSGStep`,
  `Papers.«arxiv-2205.01633».uniZProxSGEst_paper_sign_reversed`,
  `Papers.«arxiv-2205.01633».spsaEst`, `Papers.«arxiv-2205.01633».spsaStep`,
  `Papers.«arxiv-2205.01633».spsaEst_affine_coord_of_ne_zero`,
  `Papers.«arxiv-2205.01633».spsaEst_affine_coord`,
  `Papers.«arxiv-2205.01633».spsaEst_affine_fin_one`,
  `Papers.«arxiv-2205.01633».proxSSGStep`.
* **Phase retrieval problem, weak convexity & exact subdifferentials**:
  `Papers.«arxiv-2205.01633».phaseRetrievalComp`, `Papers.«arxiv-2205.01633».phaseRetrievalObj`,
  `Papers.«arxiv-2205.01633».phaseRetrievalObj_eq_zero_of_signal`,
  `Papers.«arxiv-2205.01633».isWeaklyConvex_phaseRetrievalComp`,
  `Papers.«arxiv-2205.01633».isWeaklyConvex_phaseRetrievalObj`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_phaseRetrievalComp_gt`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_phaseRetrievalComp_lt`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_phaseRetrievalComp_eq`,
  `Papers.«arxiv-2205.01633».innerFrechetSubdiff_phaseRetrievalComp`,
  `Papers.«arxiv-2205.01633».clarkeGradSet_phaseRetrievalComp_eq`,
  `Papers.«arxiv-2205.01633».exists_phaseRetrieval_subdiff_kink_counterexample`.
* **Discretized PDE-constrained QP, ADMM splitting & `pADMM` `w`-subproblem**:
  `Papers.«arxiv-2205.01633».diagL1Norm`, `Papers.«arxiv-2205.01633».discretizedPDEObj`,
  `Papers.«arxiv-2205.01633».admmSplittingObj`, `Papers.«arxiv-2205.01633».admmAugLagrangian`,
  `Papers.«arxiv-2205.01633».isMinOn_discretizedPDE_iff_admmSplitting`,
  `Papers.«arxiv-2205.01633».isClosedConvexProper_discretizedPDEObj`,
  `Papers.«arxiv-2205.01633».proximalMap_diagL1Norm_eq_softThreshold`,
  `Papers.«arxiv-2205.01633».pADMM_w_subproblem_eq_proj_proximalMap`.
* **Population and empirical automated tuning**:
  `Papers.«arxiv-2205.01633».automatedTuningObj`,
  `Papers.«arxiv-2205.01633».empiricalTuningObj`,
  `Papers.«arxiv-2205.01633».empiricalTuningObj_eq_expectedObj_uniform`,
  `Papers.«arxiv-2205.01633».empiricalTuningObj_eq_automatedTuningObj_uniform`,
  `Papers.«arxiv-2205.01633».isClosedConvexProper_charIndicator_Icc`.

## Source correspondence

Anchored to `arXiv:2205.01633` (`arXiv:2205.01633`, Section 4, lines 350–551):
* `\label{Algorithm: TPZ-ProxSG}` (lines 356–368): `dszProxSGEst`, `dszProxSGStep`,
  `dszProxSGEst_zero_left`.
* `\label{Algorithm: UniZ-ProxSG}` (lines 371–383): `uniZProxSGEst`, `uniZProxSGStep`,
  `uniZProxSGEst_paper_sign_reversed`.
* `\label{Algorithm: SPSA}` (lines 387–400): `spsaEst`, `spsaStep`,
  `spsaEst_affine_coord_of_ne_zero`, `spsaEst_affine_coord`, `spsaEst_affine_fin_one`.
* `\label{Algorithm: ProxSSG}` (lines 403–415): `proxSSGStep`.
* `\label{subsec: Phase retrieval}` (Subsection 4.1, lines 417–427): `phaseRetrievalComp`,
  `phaseRetrievalObj`, `phaseRetrievalObj_eq_zero_of_signal`,
  `isWeaklyConvex_phaseRetrievalComp`, `isWeaklyConvex_phaseRetrievalObj`,
  `innerFrechetSubdiff_phaseRetrievalComp_gt`, `innerFrechetSubdiff_phaseRetrievalComp_lt`,
  `innerFrechetSubdiff_phaseRetrievalComp_eq`, `innerFrechetSubdiff_phaseRetrievalComp`,
  `clarkeGradSet_phaseRetrievalComp_eq`, `exists_phaseRetrieval_subdiff_kink_counterexample`.
* `\label{discretized PDE problem}`, `\label{discretized PDE ADMM reformulation}`, and `w`-step of
  `\label{proximal ADMM algorithm}` (Subsection 4.2.1, lines 473–495): `diagL1Norm`,
  `discretizedPDEObj`, `admmSplittingObj`, `admmAugLagrangian`,
  `isMinOn_discretizedPDE_iff_admmSplitting`, `isClosedConvexProper_discretizedPDEObj`,
  `proximalMap_diagL1Norm_eq_softThreshold`, `pADMM_w_subproblem_eq_proj_proximalMap` (the full
  `pADMM` iteration and `R_x` proximal metric are formalized in `ProximalADMM.lean`).
* `\label{automated tuning problem}` (Subsection 4.2.2, line 509): `automatedTuningObj`.
* `\label{approximate automated tuning problem}` (Subsection 4.2.2, lines 517–519):
  `empiricalTuningObj`, `empiricalTuningObj_eq_expectedObj_uniform`,
  `empiricalTuningObj_eq_automatedTuningObj_uniform`, `isClosedConvexProper_charIndicator_Icc`
  (using `TauCeti.Probability.empiricalMeasureOfFintype`).

## Implementation notes

* In `\label{Algorithm: SPSA}` (line 391), the pseudocode input line lists unused parameters
  $\mu_1 \ge 2\mu_2 > 0$ (copied from `DSZ-ProxSG`), whereas the estimator on line 396 uses a
  single perturbation scale $\mu > 0$; `spsaEst` and `spsaStep` take the single parameter `μ`.

## Formalization notes

1. **Sign reversal in `\label{Algorithm: UniZ-ProxSG}` (line 380)**:
   The printed estimator $G(x_t, U_t, \xi_t) = \frac{d}{\mu}(F(x_t, \xi_t) - F(x_t + \mu U_t,
   \xi_t)) U_t$ reverses the forward finite difference relative to the descent update
   $x_{t+1} = \mathrm{prox}_{\alpha_t r}(x_t - \alpha_t G(x_t, U_t, \xi_t))$. On any linear
   functional $F(x, z) = \langle a, x \rangle$ with $\mu > 0$, this printed formula equals
   $-(d \langle a, u \rangle) u$, whose inner product with the true gradient $a$ is
   $-d \langle a, u \rangle^2 \le 0$ (strictly negative whenever $\langle a, u \rangle \ne 0$),
   pointing opposite to the gradient. This is certified in `uniZProxSGEst_paper_sign_reversed`,
   while `uniZProxSGEst` and `uniZProxSGStep` formalize the repaired gradient-aligned estimator.
2. **Phase-retrieval subdifferential formula in `\label{subsec: Phase retrieval}` (lines 421–424)**:
   The displayed formula $\partial f_i(x) = 2\langle a_i, x \rangle \cdot
   \mathrm{sign}(\langle a_i, x \rangle^2 - b_i)$ if $\langle a_i, x \rangle \ne 0$ and
   $2\langle a_i, x \rangle \cdot [-1, 1]$ otherwise has two errors: (i) it omits the measurement
   vector factor $a_i$, returning a scalar rather than a vector in the ambient space, and (ii) it
   splits on $\langle a_i, x \rangle \ne 0$ instead of the nonsmooth kink
   $\langle a_i, x \rangle^2 = b_i$. On any nontrivial real inner product space, taking a unit
   vector $a$, $b = 1$, and $x = a$ gives $\langle a, x \rangle = 1 \ne 0$ and
   $\langle a, x \rangle^2 = b$, where $0$, $2a$, and $-2a$ all lie in the Fréchet subdifferential
   (so it is not a singleton), as certified in
   `exists_phaseRetrieval_subdiff_kink_counterexample`. The exact repaired subdifferential formula
   is proved in `innerFrechetSubdiff_phaseRetrievalComp` and `clarkeGradSet_phaseRetrievalComp_eq`.
-/

@[expose] public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Metric NonsmoothOptimization Real Set
  Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2205_01633

/-! ### 1. Comparison Zeroth-Order and Subgradient Schemes -/

section ComparisonSchemes

/-- Double-smoothing two-point zeroth-order gradient estimator
`μ₂⁻¹ • (F (x + μ₁ • u₁ + μ₂ • u₂) z - F (x + μ₁ • u₁) z) • u₂`. -/
def dszProxSGEst {E Ξ : Type*} [Add E] [SMul ℝ E]
    (F : E → Ξ → ℝ) (μ₁ μ₂ : ℝ) (x u₁ u₂ : E) (z : Ξ) : E :=
  μ₂⁻¹ • (F (x + μ₁ • u₁ + μ₂ • u₂) z - F (x + μ₁ • u₁) z) • u₂
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».dszProxSGEst`. -/
theorem dszProxSGEst_def {E Ξ : Type*} [Add E] [SMul ℝ E]
    (F : E → Ξ → ℝ) (μ₁ μ₂ : ℝ) (x u₁ u₂ : E) (z : Ξ) :
    dszProxSGEst F μ₁ μ₂ x u₁ u₂ z =
      μ₂⁻¹ • (F (x + μ₁ • u₁ + μ₂ • u₂) z - F (x + μ₁ • u₁) z) • u₂ := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».dszProxSGEst`. -/
@[simp, grind =] theorem dszProxSGEst_apply {E Ξ : Type*} [Add E] [SMul ℝ E]
    (F : E → Ξ → ℝ) (μ₁ μ₂ : ℝ) (x u₁ u₂ : E) (z : Ξ) :
    dszProxSGEst F μ₁ μ₂ x u₁ u₂ z =
      μ₂⁻¹ • (F (x + μ₁ • u₁ + μ₂ • u₂) z - F (x + μ₁ • u₁) z) • u₂ := rfl
/-- When `μ₁ = 0`, `dszProxSGEst` reduces to the single-smoothing forward estimator along `u₂`. -/
theorem dszProxSGEst_zero_left {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ₂ : ℝ) (x u₁ u₂ : E) (z : Ξ) :
    dszProxSGEst F 0 μ₂ x u₁ u₂ z = μ₂⁻¹ • (F (x + μ₂ • u₂) z - F x z) • u₂ := by
  simp [dszProxSGEst_apply]

/-- One proximal stochastic gradient step of the double-smoothing zeroth-order method. -/
def dszProxSGStep {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ₁ μ₂ : ℝ) (α : ℝ≥0) (x u₁ u₂ : E) (z : Ξ) : E :=
  TauCeti.proximalMap r α (x - (α : ℝ) • dszProxSGEst F μ₁ μ₂ x u₁ u₂ z)
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».dszProxSGStep`. -/
theorem dszProxSGStep_def {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ₁ μ₂ : ℝ) (α : ℝ≥0) (x u₁ u₂ : E) (z : Ξ) :
    dszProxSGStep F r μ₁ μ₂ α x u₁ u₂ z =
      TauCeti.proximalMap r α (x - (α : ℝ) • dszProxSGEst F μ₁ μ₂ x u₁ u₂ z) := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».dszProxSGStep`. -/
@[simp, grind =] theorem dszProxSGStep_apply {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ₁ μ₂ : ℝ) (α : ℝ≥0) (x u₁ u₂ : E) (z : Ξ) :
    dszProxSGStep F r μ₁ μ₂ α x u₁ u₂ z =
      TauCeti.proximalMap r α (x - (α : ℝ) • dszProxSGEst F μ₁ μ₂ x u₁ u₂ z) := rfl

/-- Gradient-aligned uniform-smoothing zeroth-order estimator
`((finrank ℝ E : ℝ) / μ) • (F (x + μ • u) z - F x z) • u`. -/
def uniZProxSGEst {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ : ℝ) (x u : E) (z : Ξ) : E :=
  ((Module.finrank ℝ E : ℝ) / μ) • (F (x + μ • u) z - F x z) • u
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».uniZProxSGEst`. -/
theorem uniZProxSGEst_def {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ : ℝ) (x u : E) (z : Ξ) :
    uniZProxSGEst F μ x u z =
      ((Module.finrank ℝ E : ℝ) / μ) • (F (x + μ • u) z - F x z) • u := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».uniZProxSGEst`. -/
@[simp, grind =] theorem uniZProxSGEst_apply {E Ξ : Type*} [AddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (μ : ℝ) (x u : E) (z : Ξ) :
    uniZProxSGEst F μ x u z =
      ((Module.finrank ℝ E : ℝ) / μ) • (F (x + μ • u) z - F x z) • u := rfl

/-- One proximal stochastic gradient step of the uniform-smoothing zeroth-order method. -/
def uniZProxSGStep {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℝ≥0) (x u : E) (z : Ξ) : E :=
  TauCeti.proximalMap r α (x - (α : ℝ) • uniZProxSGEst F μ x u z)
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».uniZProxSGStep`. -/
theorem uniZProxSGStep_def {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℝ≥0) (x u : E) (z : Ξ) :
    uniZProxSGStep F r μ α x u z =
      TauCeti.proximalMap r α (x - (α : ℝ) • uniZProxSGEst F μ x u z) := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».uniZProxSGStep`. -/
@[simp, grind =] theorem uniZProxSGStep_apply {E Ξ : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (F : E → Ξ → ℝ) (r : E → EReal) (μ : ℝ) (α : ℝ≥0) (x u : E) (z : Ξ) :
    uniZProxSGStep F r μ α x u z =
      TauCeti.proximalMap r α (x - (α : ℝ) • uniZProxSGEst F μ x u z) := rfl

/-- **Sign-reversal defect of the backward-difference uniform zeroth-order estimator**: for any
linear functional `F y _ = ⟪a, y⟫` on a real inner product space `E` and `μ > 0`, the reversed
finite difference `((d : ℝ) / μ) • (F x z - F (x + μ • u) z) • u` equals `-(d * ⟪a, u⟫) • u` (the
negation of `uniZProxSGEst F μ x u z`), has inner product `-d * ⟪a, u⟫ ^ 2 ≤ 0` with `a`, and when
`E` is finite-dimensional and nontrivial with `⟪a, u⟫ ≠ 0` points strictly opposite to `a`. -/
theorem uniZProxSGEst_paper_sign_reversed {E Ξ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    (a : E) {μ : ℝ} (hμ : 0 < μ) (x u : E) (z : Ξ) :
    let F : E → Ξ → ℝ := fun y _ ↦ ⟪a, y⟫
    let gPaper : E := ((Module.finrank ℝ E : ℝ) / μ) • (F x z - F (x + μ • u) z) • u
    gPaper = -(((Module.finrank ℝ E : ℝ) * ⟪a, u⟫) • u) ∧
      gPaper = -uniZProxSGEst F μ x u z ∧
      ⟪gPaper, a⟫ = -((Module.finrank ℝ E : ℝ) * ⟪a, u⟫ ^ 2) ∧
      ⟪gPaper, a⟫ ≤ 0 ∧
      (⟪a, u⟫ ≠ 0 → ⟪gPaper, a⟫ < 0 ∧ 0 < ⟪uniZProxSGEst F μ x u z, a⟫) := by
  dsimp only
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hdiff : ⟪a, x⟫ - ⟪a, x + μ • u⟫ = -(μ * ⟪a, u⟫) := by
    rw [inner_add_right, real_inner_smul_right]; ring
  have hdiff' : ⟪a, x + μ • u⟫ - ⟪a, x⟫ = μ * ⟪a, u⟫ := by
    rw [inner_add_right, real_inner_smul_right]; ring
  have hpaper : (d / μ) • (⟪a, x⟫ - ⟪a, x + μ • u⟫) • u = -((d * ⟪a, u⟫) • u) := by
    rw [hdiff, smul_smul, ← neg_smul]; congr 1; field_simp [hμ.ne']
  have hrep : uniZProxSGEst (fun y (_ : Ξ) ↦ ⟪a, y⟫) μ x u z = (d * ⟪a, u⟫) • u := by
    rw [uniZProxSGEst_apply, hdiff', smul_smul]; congr 1
    change d / μ * (μ * ⟪a, u⟫) = d * ⟪a, u⟫; field_simp [hμ.ne']
  have hinner : ⟪-((d * ⟪a, u⟫) • u), a⟫ = -(d * ⟪a, u⟫ ^ 2) := by
    rw [inner_neg_left, real_inner_smul_left, real_inner_comm u a]; ring
  refine ⟨hpaper, by rw [hpaper, hrep], by rw [hpaper, hinner],
    by rw [hpaper, hinner]; nlinarith [sq_nonneg ⟪a, u⟫], fun hne ↦ ?_⟩
  have hmul_pos : 0 < d * ⟪a, u⟫ ^ 2 := mul_pos hd_pos (sq_pos_of_ne_zero hne)
  rw [hpaper, hinner, hrep, real_inner_smul_left, real_inner_comm a u]
  exact ⟨by linarith, by linarith [show d * ⟪a, u⟫ * ⟪a, u⟫ = d * ⟪a, u⟫ ^ 2 by ring]⟩

/-- Simultaneous perturbation stochastic approximation (SPSA) two-point estimator on
`EuclideanSpace ℝ (Fin d)`. -/
def spsaEst {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i : Fin d ↦ (F (x + μ • u) z - F (x - μ • u) z) / (2 * μ * u i)
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».spsaEst`. -/
theorem spsaEst_def {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    spsaEst F μ x u z =
      WithLp.toLp 2 fun i : Fin d ↦ (F (x + μ • u) z - F (x - μ • u) z) / (2 * μ * u i) := rfl
/-- Coordinatewise evaluation formula for `Papers.«arxiv-2205.01633».spsaEst`. -/
@[simp, grind =] theorem spsaEst_apply {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (μ : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) (i : Fin d) :
    spsaEst F μ x u z i = (F (x + μ • u) z - F (x - μ • u) z) / (2 * μ * u i) := rfl

/-- One proximal stochastic gradient step of the SPSA method on `EuclideanSpace ℝ (Fin d)`. -/
def spsaStep {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : ℝ) (α : ℝ≥0) (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) : EuclideanSpace ℝ (Fin d) :=
  TauCeti.proximalMap r α (x - (α : ℝ) • spsaEst F μ x u z)
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».spsaStep`. -/
theorem spsaStep_def {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : ℝ) (α : ℝ≥0) (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    spsaStep F r μ α x u z =
      TauCeti.proximalMap r α (x - (α : ℝ) • spsaEst F μ x u z) := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».spsaStep`. -/
@[simp, grind =] theorem spsaStep_apply {d : ℕ} {Ξ : Type*}
    (F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ) (r : EuclideanSpace ℝ (Fin d) → EReal)
    (μ : ℝ) (α : ℝ≥0) (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) :
    spsaStep F r μ α x u z =
      TauCeti.proximalMap r α (x - (α : ℝ) • spsaEst F μ x u z) := rfl

/-- Exact coordinate decomposition of `spsaEst` on `y ↦ ⟪a, y⟫ + c` when `μ ≠ 0` and `u i ≠ 0`. -/
theorem spsaEst_affine_coord_of_ne_zero {d : ℕ} {Ξ : Type*}
    (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) {i : Fin d} (hui : u i ≠ 0) :
    spsaEst (fun y _ ↦ ⟪a, y⟫ + c) μ x u z i =
      a i + ∑ j ∈ Finset.univ.erase i, a j * (u j / u i) := by
  rw [spsaEst_apply]
  have hdiff : (⟪a, x + μ • u⟫ + c) - (⟪a, x - μ • u⟫ + c) = (2 * μ) * ⟪a, u⟫ := by
    rw [inner_add_right, inner_sub_right, real_inner_smul_right]; ring
  rw [hdiff, show (2 * μ) * ⟪a, u⟫ / (2 * μ * u i) = ⟪a, u⟫ / u i by field_simp [hμ, hui],
    PiLp.inner_apply, Finset.sum_div]
  have hterm : ∀ j : Fin d, u j * a j / u i = a j * (u j / u i) := fun j ↦ by ring
  simp_rw [RCLike.inner_apply, conj_trivial, hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), div_self hui, mul_one]

/-- Exact coordinate decomposition of `spsaEst` on `y ↦ ⟪a, y⟫ + c` under `±1` perturbations. -/
theorem spsaEst_affine_coord {d : ℕ} {Ξ : Type*}
    (a : EuclideanSpace ℝ (Fin d)) (c : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (x u : EuclideanSpace ℝ (Fin d)) (z : Ξ) (hu : ∀ j : Fin d, u j = 1 ∨ u j = -1) (i : Fin d) :
    spsaEst (fun y _ ↦ ⟪a, y⟫ + c) μ x u z i =
      a i + ∑ j ∈ Finset.univ.erase i, a j * (u j / u i) :=
  spsaEst_affine_coord_of_ne_zero a c hμ x u z (by rcases hu i with h1 | h1 <;> simp [h1])

/-- In dimension `d = 1`, `spsaEst` recovers the exact gradient `a` of `y ↦ ⟪a, y⟫ + c`. -/
theorem spsaEst_affine_fin_one {Ξ : Type*}
    (a : EuclideanSpace ℝ (Fin 1)) (c : ℝ) {μ : ℝ} (hμ : μ ≠ 0)
    (x u : EuclideanSpace ℝ (Fin 1)) (z : Ξ) (hu : ∀ j : Fin 1, u j = 1 ∨ u j = -1) :
    spsaEst (fun y _ ↦ ⟪a, y⟫ + c) μ x u z = a := by
  ext i
  rw [spsaEst_affine_coord a c hμ x u z hu i,
    show (Finset.univ : Finset (Fin 1)).erase i = ∅ by
      ext j; simp [Fin.eq_zero i, Fin.eq_zero j], Finset.sum_empty, add_zero]

/-- One proximal stochastic subgradient step `TauCeti.proximalMap r α (x - (α : ℝ) • g)`. -/
def proxSSGStep {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r : E → EReal) (α : ℝ≥0) (x g : E) : E :=
  TauCeti.proximalMap r α (x - (α : ℝ) • g)
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».proxSSGStep`. -/
theorem proxSSGStep_def {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r : E → EReal) (α : ℝ≥0) (x g : E) :
    proxSSGStep r α x g = TauCeti.proximalMap r α (x - (α : ℝ) • g) := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».proxSSGStep`. -/
@[simp, grind =] theorem proxSSGStep_apply {E : Type*} [NormedAddCommGroup E] [Module ℝ E]
    (r : E → EReal) (α : ℝ≥0) (x g : E) :
    proxSSGStep r α x g = TauCeti.proximalMap r α (x - (α : ℝ) • g) := rfl

end ComparisonSchemes

/-! ### 2. Phase Retrieval Problem, Weak Convexity, and Exact Subdifferentials -/

section PhaseRetrieval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single-measurement phase-retrieval loss `x ↦ |⟪a, x⟫ ^ 2 - b|` on a real inner product space.
-/
def phaseRetrievalComp (a : E) (b : ℝ) (x : E) : ℝ := |⟪a, x⟫ ^ 2 - b|
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».phaseRetrievalComp`. -/
theorem phaseRetrievalComp_def (a : E) (b : ℝ) (x : E) :
    phaseRetrievalComp a b x = |⟪a, x⟫ ^ 2 - b| := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».phaseRetrievalComp`. -/
@[simp, grind =] theorem phaseRetrievalComp_apply (a : E) (b : ℝ) (x : E) :
    phaseRetrievalComp a b x = |⟪a, x⟫ ^ 2 - b| := rfl
/-- Nonnegativity of `phaseRetrievalComp`. -/
theorem phaseRetrievalComp_nonneg (a : E) (b : ℝ) (x : E) :
    0 ≤ phaseRetrievalComp a b x := abs_nonneg _
/-- Sign invariance `phaseRetrievalComp a b (-x) = phaseRetrievalComp a b x`. -/
theorem phaseRetrievalComp_neg (a : E) (b : ℝ) (x : E) :
    phaseRetrievalComp a b (-x) = phaseRetrievalComp a b x := by
  simp [phaseRetrievalComp_apply, inner_neg_right]

/-- Empirical phase-retrieval objective `x ↦ m⁻¹ * ∑ i : Fin m, |⟪a i, x⟫ ^ 2 - b i|`. -/
def phaseRetrievalObj {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) (x : E) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, phaseRetrievalComp (a i) (b i) x
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».phaseRetrievalObj`. -/
theorem phaseRetrievalObj_def {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) (x : E) :
    phaseRetrievalObj a b x = (m : ℝ)⁻¹ * ∑ i : Fin m, phaseRetrievalComp (a i) (b i) x := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».phaseRetrievalObj`. -/
@[simp, grind =] theorem phaseRetrievalObj_apply {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) (x : E) :
    phaseRetrievalObj a b x = (m : ℝ)⁻¹ * ∑ i : Fin m, phaseRetrievalComp (a i) (b i) x := rfl
/-- Nonnegativity of `phaseRetrievalObj`. -/
theorem phaseRetrievalObj_nonneg {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) (x : E) :
    0 ≤ phaseRetrievalObj a b x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m))
    (Finset.sum_nonneg fun i _ ↦ phaseRetrievalComp_nonneg (a i) (b i) x)
/-- Sign invariance `phaseRetrievalObj a b (-x) = phaseRetrievalObj a b x`. -/
theorem phaseRetrievalObj_neg {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) (x : E) :
    phaseRetrievalObj a b (-x) = phaseRetrievalObj a b x := by
  simp [phaseRetrievalObj_apply]

/-- For noiseless phase-retrieval measurements `b i = ⟪a i, xbar⟫ ^ 2`, both `xbar` and `-xbar`
attain the global minimum value `0` of `phaseRetrievalObj a b`. -/
theorem phaseRetrievalObj_eq_zero_of_signal {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) (xbar : E)
    (hb : ∀ i : Fin m, b i = ⟪a i, xbar⟫ ^ 2) :
    phaseRetrievalObj a b xbar = 0 ∧ phaseRetrievalObj a b (-xbar) = 0 ∧
      IsMinOn (phaseRetrievalObj a b) Set.univ xbar ∧
      IsMinOn (phaseRetrievalObj a b) Set.univ (-xbar) := by
  have h0 : phaseRetrievalObj a b xbar = 0 := by simp [phaseRetrievalObj_apply, hb]
  have hneg : phaseRetrievalObj a b (-xbar) = 0 := by rw [phaseRetrievalObj_neg, h0]
  exact ⟨h0, hneg, isMinOn_univ_iff.2 fun y ↦ h0.symm ▸ phaseRetrievalObj_nonneg a b y,
    isMinOn_univ_iff.2 fun y ↦ hneg.symm ▸ phaseRetrievalObj_nonneg a b y⟩

private lemma norm_combo_sq_real (x y : E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    ‖s • x + t • y‖ ^ 2 = s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - s * t * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
    mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real]
  conv_rhs => rw [← mul_one (s * ‖x‖ ^ 2), ← mul_one (t * ‖y‖ ^ 2), ← hst]
  ring

private lemma inner_combo_sq_real (a x y : E) {s t : ℝ} (hst : s + t = 1) :
    ⟪a, s • x + t • y⟫ ^ 2 = s * ⟪a, x⟫ ^ 2 + t * ⟪a, y⟫ ^ 2 - s * t * ⟪a, x - y⟫ ^ 2 := by
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, inner_sub_right]
  conv_rhs => rw [← mul_one (s * ⟪a, x⟫ ^ 2), ← mul_one (t * ⟪a, y⟫ ^ 2), ← hst]
  ring

/-- **Weak convexity of a single phase-retrieval component**: on any real inner product space `E`,
`phaseRetrievalComp a b` is `(2 * ‖a‖ ^ 2)`-weakly convex. -/
theorem isWeaklyConvex_phaseRetrievalComp (a : E) (b : ℝ) :
    IsWeaklyConvex (2 * ‖a‖ ^ 2) (phaseRetrievalComp a b) := by
  rw [isWeaklyConvex_iff]
  have h1 : ConvexOn ℝ Set.univ (fun x : E ↦ ⟪a, x⟫ ^ 2 - b + ‖a‖ ^ 2 * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [inner_combo_sq_real a x y hst, norm_combo_sq_real x y hs ht hst]
    have hnonneg : 0 ≤ s * t * (⟪a, x - y⟫ ^ 2 + ‖a‖ ^ 2 * ‖x - y‖ ^ 2) := by positivity
    have hsb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    linarith [show s * (⟪a, x⟫ ^ 2 - b + ‖a‖ ^ 2 * ‖x‖ ^ 2) +
          t * (⟪a, y⟫ ^ 2 - b + ‖a‖ ^ 2 * ‖y‖ ^ 2) -
        (s * ⟪a, x⟫ ^ 2 + t * ⟪a, y⟫ ^ 2 - s * t * ⟪a, x - y⟫ ^ 2 - b +
          ‖a‖ ^ 2 * (s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - s * t * ‖x - y‖ ^ 2)) =
        s * t * (⟪a, x - y⟫ ^ 2 + ‖a‖ ^ 2 * ‖x - y‖ ^ 2) + (b - (s * b + t * b)) by ring]
  have h2 : ConvexOn ℝ Set.univ (fun x : E ↦ b - ⟪a, x⟫ ^ 2 + ‖a‖ ^ 2 * ‖x‖ ^ 2) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul]
    rw [inner_combo_sq_real a x y hst, norm_combo_sq_real x y hs ht hst]
    have hcs : ⟪a, x - y⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖x - y‖ ^ 2 := by
      calc ⟪a, x - y⟫ ^ 2 = |⟪a, x - y⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖a‖ * ‖x - y‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a (x - y)) 2
        _ = ‖a‖ ^ 2 * ‖x - y‖ ^ 2 := by ring
    have hnonneg : 0 ≤ s * t * (‖a‖ ^ 2 * ‖x - y‖ ^ 2 - ⟪a, x - y⟫ ^ 2) :=
      mul_nonneg (mul_nonneg hs ht) (sub_nonneg.2 hcs)
    have hsb : s * b + t * b = b := by rw [← add_mul, hst, one_mul]
    linarith [show s * (b - ⟪a, x⟫ ^ 2 + ‖a‖ ^ 2 * ‖x‖ ^ 2) +
          t * (b - ⟪a, y⟫ ^ 2 + ‖a‖ ^ 2 * ‖y‖ ^ 2) -
        (b - (s * ⟪a, x⟫ ^ 2 + t * ⟪a, y⟫ ^ 2 - s * t * ⟪a, x - y⟫ ^ 2) +
          ‖a‖ ^ 2 * (s * ‖x‖ ^ 2 + t * ‖y‖ ^ 2 - s * t * ‖x - y‖ ^ 2)) =
        s * t * (‖a‖ ^ 2 * ‖x - y‖ ^ 2 - ⟪a, x - y⟫ ^ 2) + ((s * b + t * b) - b) by ring]
  convert h1.sup h2 using 1
  ext x
  simp only [phaseRetrievalComp_apply, Pi.sup_apply]
  change |⟪a, x⟫ ^ 2 - b| + (2 * ‖a‖ ^ 2) / 2 * ‖x‖ ^ 2 =
    max (⟪a, x⟫ ^ 2 - b + ‖a‖ ^ 2 * ‖x‖ ^ 2) (b - ⟪a, x⟫ ^ 2 + ‖a‖ ^ 2 * ‖x‖ ^ 2)
  rw [show (2 * ‖a‖ ^ 2) / 2 * ‖x‖ ^ 2 = ‖a‖ ^ 2 * ‖x‖ ^ 2 by ring, abs_eq_max_neg,
    max_add_add_right, neg_sub]

/-- **Weak convexity of the empirical phase-retrieval objective**: on any real inner product space
`E`, `phaseRetrievalObj a b` is `(2 * m⁻¹ * ∑ i : Fin m, ‖a i‖ ^ 2)`-weakly convex. -/
theorem isWeaklyConvex_phaseRetrievalObj {m : ℕ} (a : Fin m → E) (b : Fin m → ℝ) :
    IsWeaklyConvex (2 * (m : ℝ)⁻¹ * ∑ i : Fin m, ‖a i‖ ^ 2) (phaseRetrievalObj a b) := by
  rw [isWeaklyConvex_iff]
  have hsum : ConvexOn ℝ Set.univ
      (fun x : E ↦ ∑ i : Fin m, (phaseRetrievalComp (a i) (b i) x + ‖a i‖ ^ 2 * ‖x‖ ^ 2)) := by
    refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := (isWeaklyConvex_iff.1 (isWeaklyConvex_phaseRetrievalComp (a i) (b i))).2
      (mem_univ x) (mem_univ y) hs ht hst
    simp only [smul_eq_mul] at hi
    linarith [show (2 * ‖a i‖ ^ 2) / 2 * ‖s • x + t • y‖ ^ 2 = ‖a i‖ ^ 2 * ‖s • x + t • y‖ ^ 2 by
        ring,
      show (2 * ‖a i‖ ^ 2) / 2 * ‖x‖ ^ 2 = ‖a i‖ ^ 2 * ‖x‖ ^ 2 by ring,
      show (2 * ‖a i‖ ^ 2) / 2 * ‖y‖ ^ 2 = ‖a i‖ ^ 2 * ‖y‖ ^ 2 by ring]
  convert hsum.smul (inv_nonneg.2 (Nat.cast_nonneg m)) using 1
  ext x
  simp only [phaseRetrievalObj_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

private lemma hasFDerivAt_inner_sq_sub (a : E) (b : ℝ) (x : E) :
    HasFDerivAt (fun y : E ↦ ⟪a, y⟫ ^ 2 - b) (innerSL ℝ ((2 * ⟪a, x⟫) • a)) x := by
  have h1 : HasFDerivAt (fun y : E ↦ ⟪a, y⟫) (innerSL ℝ a) x := (innerSL ℝ a).hasFDerivAt
  have h2 := (h1.pow 2).sub_const b
  refine h2.congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

private lemma innerFrechetSubdiff_coe_eq_singleton_of_hasFDerivAt {f : E → ℝ} {g x : E}
    (hf : HasFDerivAt f (innerSL ℝ g) x) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (f y : EReal)) x = {g} := by
  ext v; rw [mem_singleton_iff, mem_innerFrechetSubdiff_coe_iff_isLittleO]
  constructor
  · rintro ⟨r, hr_o, hle⟩; by_contra hv_ne
    have hnorm_pos : 0 < ‖v - g‖ := norm_pos_iff.2 (sub_ne_zero.2 hv_ne)
    set ε : ℝ := ‖v - g‖ / 4; have hε : 0 < ε := by positivity
    have hf_o : (fun y : E ↦ f y - f x - ⟪g, y - x⟫) =o[𝓝 x] (fun y : E ↦ y - x) := by
      simpa [innerSL_apply_apply] using hf.isLittleO
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 (hr_o.bound hε)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (hf_o.bound hε)
    set t : ℝ := min δ₁ δ₂ / (2 * ‖v - g‖)
    have ht_pos : 0 < t := div_pos (lt_min hδ₁ hδ₂) (by positivity)
    set y : E := x + t • (v - g)
    have hyx : y - x = t • (v - g) := by simp [y]
    have hy_norm : ‖y - x‖ = min δ₁ δ₂ / 2 := by
      rw [hyx, norm_smul, Real.norm_of_nonneg ht_pos.le]; dsimp [t]; field_simp [hnorm_pos.ne']
    have hy_lt1 : dist y x < δ₁ := by rw [dist_eq_norm, hy_norm]; linarith [min_le_left δ₁ δ₂]
    have hy_lt2 : dist y x < δ₂ := by rw [dist_eq_norm, hy_norm]; linarith [min_le_right δ₁ δ₂]
    have hr_bd := (abs_le.1 (by simpa [Real.norm_eq_abs] using hball₁ hy_lt1)).1
    have hf_bd := (abs_le.1 (by simpa [Real.norm_eq_abs] using hball₂ hy_lt2)).2
    have hcomb : ⟪v - g, y - x⟫ ≤ 2 * ε * ‖y - x‖ := by rw [inner_sub_left]; linarith [hle y]
    rw [hyx, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg ht_pos.le] at hcomb
    have hsq : ‖v - g‖ ^ 2 ≤ 2 * ε * ‖v - g‖ := by nlinarith
    have hle_norm : ‖v - g‖ ≤ 2 * ε := by nlinarith
    dsimp [ε] at hle_norm; linarith
  · rintro rfl
    exact ⟨fun y ↦ f y - f x - ⟪v, y - x⟫, by simpa [innerSL_apply_apply] using hf.isLittleO,
      fun y ↦ by linarith⟩

/-- **Phase-retrieval subdifferential on the positive branch**: if `b < ⟪a, x⟫ ^ 2`, then
`innerFrechetSubdiff (phaseRetrievalComp a b) x = {(2 * ⟪a, x⟫) • a}`. -/
theorem innerFrechetSubdiff_phaseRetrievalComp_gt {a x : E} {b : ℝ} (h : b < ⟪a, x⟫ ^ 2) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (phaseRetrievalComp a b y : EReal)) x =
      {(2 * ⟪a, x⟫) • a} := by
  have hcont : Continuous (fun y : E ↦ ⟪a, y⟫ ^ 2 - b) :=
    ((innerSL ℝ a).continuous.pow 2).sub continuous_const
  have hev : (fun y : E ↦ phaseRetrievalComp a b y) =ᶠ[𝓝 x] fun y : E ↦ ⟪a, y⟫ ^ 2 - b := by
    filter_upwards [(isOpen_lt continuous_const hcont).mem_nhds (sub_pos.2 h)] with y hy
    simp only [phaseRetrievalComp_apply, abs_of_pos hy]
  exact innerFrechetSubdiff_coe_eq_singleton_of_hasFDerivAt
    ((hasFDerivAt_inner_sq_sub a b x).congr_of_eventuallyEq hev)

/-- **Phase-retrieval subdifferential on the negative branch**: if `⟪a, x⟫ ^ 2 < b`, then
`innerFrechetSubdiff (phaseRetrievalComp a b) x = {(-(2 * ⟪a, x⟫)) • a}`. -/
theorem innerFrechetSubdiff_phaseRetrievalComp_lt {a x : E} {b : ℝ} (h : ⟪a, x⟫ ^ 2 < b) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (phaseRetrievalComp a b y : EReal)) x =
      {(-(2 * ⟪a, x⟫)) • a} := by
  have hcont : Continuous (fun y : E ↦ ⟪a, y⟫ ^ 2 - b) :=
    ((innerSL ℝ a).continuous.pow 2).sub continuous_const
  have hev : (fun y : E ↦ phaseRetrievalComp a b y) =ᶠ[𝓝 x] fun y : E ↦ -(⟪a, y⟫ ^ 2 - b) := by
    filter_upwards [(isOpen_lt hcont continuous_const).mem_nhds (sub_neg.2 h)] with y hy
    simp only [phaseRetrievalComp_apply, abs_of_neg hy]
  have hderiv : HasFDerivAt (fun y : E ↦ -(⟪a, y⟫ ^ 2 - b))
      (innerSL ℝ ((-(2 * ⟪a, x⟫)) • a)) x :=
    (hasFDerivAt_inner_sq_sub a b x).neg.congr_fderiv (by
      ext v; simp only [neg_apply, innerSL_apply_apply, real_inner_smul_left]; ring)
  exact innerFrechetSubdiff_coe_eq_singleton_of_hasFDerivAt (hderiv.congr_of_eventuallyEq hev)

/-- **Phase-retrieval subdifferential on the kink**: if `⟪a, x⟫ ^ 2 = b`, then
`innerFrechetSubdiff (phaseRetrievalComp a b) x = (fun s ↦ (2 * ⟪a, x⟫ * s) • a) '' Icc (-1) 1`. -/
theorem innerFrechetSubdiff_phaseRetrievalComp_eq {a x : E} {b : ℝ} (h : ⟪a, x⟫ ^ 2 = b) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (phaseRetrievalComp a b y : EReal)) x =
      (fun s : ℝ ↦ (2 * ⟪a, x⟫ * s) • a) '' Set.Icc (-1 : ℝ) 1 := by
  ext v
  rw [mem_innerFrechetSubdiff_coe_iff_quadratic_support_of_isWeaklyConvex
    (isWeaklyConvex_phaseRetrievalComp a b)]
  constructor
  · intro hsup; set w : E := (2 * ⟪a, x⟫) • a
    have hdir : ∀ d : E, ⟪v, d⟫ ≤ |⟪w, d⟫| := fun d ↦ by
      have hray : ∀ t : ℝ, 0 < t →
          ⟪v, d⟫ - t * (‖a‖ ^ 2 * ‖d‖ ^ 2) ≤ |⟪w, d⟫ + t * ⟪a, d⟫ ^ 2| := fun t ht ↦ by
        have hstep := hsup (x + t • d)
        simp only [phaseRetrievalComp_apply, add_sub_cancel_left] at hstep
        rw [← h, sub_self, abs_zero, zero_add] at hstep
        have hexp : ⟪a, x + t • d⟫ ^ 2 - ⟪a, x⟫ ^ 2 = t * (⟪w, d⟫ + t * ⟪a, d⟫ ^ 2) := by
          rw [inner_add_right, real_inner_smul_right]; dsimp [w]; rw [real_inner_smul_left]; ring
        rw [hexp, abs_mul, abs_of_pos ht, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht.le, mul_pow] at hstep
        exact le_of_mul_le_mul_left (by linarith [show (2 * ‖a‖ ^ 2) / 2 * (t ^ 2 * ‖d‖ ^ 2) =
          t * (t * (‖a‖ ^ 2 * ‖d‖ ^ 2)) by ring]) ht
      have htend₁ : Tendsto (fun t : ℝ ↦ ⟪v, d⟫ - t * (‖a‖ ^ 2 * ‖d‖ ^ 2)) (𝓝[>] 0) (𝓝 ⟪v, d⟫) :=
        ((show Continuous (fun t : ℝ ↦ ⟪v, d⟫ - t * (‖a‖ ^ 2 * ‖d‖ ^ 2)) by fun_prop).tendsto
          0 |>.mono_left nhdsWithin_le_nhds).trans (by simp)
      have htend₂ : Tendsto (fun t : ℝ ↦ |⟪w, d⟫ + t * ⟪a, d⟫ ^ 2|) (𝓝[>] 0) (𝓝 |⟪w, d⟫|) :=
        ((show Continuous (fun t : ℝ ↦ |⟪w, d⟫ + t * ⟪a, d⟫ ^ 2|) by fun_prop).tendsto
          0 |>.mono_left nhdsWithin_le_nhds).trans (by simp)
      exact le_of_tendsto_of_tendsto htend₁ htend₂
        (Filter.eventually_of_mem (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))) hray)
    have habs_dir : ∀ d : E, |⟪v, d⟫| ≤ |⟪w, d⟫| := fun d ↦
      abs_le.2 ⟨by have hneg := hdir (-d); rw [inner_neg_right, inner_neg_right, abs_neg] at hneg
                   linarith, hdir d⟩
    by_cases hw : w = 0
    · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hv0 : ‖v‖ ^ 2 = 0 := by
        have hvv := habs_dir v
        rw [hw, inner_zero_left, abs_zero, real_inner_self_eq_norm_sq,
          abs_of_nonneg (sq_nonneg ‖v‖)] at hvv
        exact le_antisymm hvv (sq_nonneg _)
      simp [norm_eq_zero.1 (sq_eq_zero_iff.1 hv0)]
    · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw)
      set s : ℝ := ⟪v, w⟫ / ‖w‖ ^ 2
      have hv_eq : v = s • w := by
        set d : E := v - s • w
        have hwd : ⟪w, d⟫ = 0 := by
          dsimp [d, s]; rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
            real_inner_comm w v, div_mul_cancel₀ _ hw_pos.ne', sub_self]
        have hvd : ⟪v, d⟫ = 0 := by
          have hbd := habs_dir d; rw [hwd, abs_zero] at hbd
          exact abs_eq_zero.1 (le_antisymm hbd (abs_nonneg _))
        have hdd : ‖d‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]; change ⟪v - s • w, d⟫ = 0
          rw [inner_sub_left, real_inner_smul_left, hvd, hwd, mul_zero, sub_zero]
        exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdd))
      have hs_abs : |s| ≤ 1 := by
        have hvw := habs_dir w; rw [real_inner_self_eq_norm_sq, abs_of_pos hw_pos] at hvw
        dsimp [s]; rw [abs_div, abs_of_pos hw_pos, div_le_one hw_pos]; exact hvw
      refine ⟨s, abs_le.1 hs_abs, ?_⟩
      rw [hv_eq]; dsimp [w]; rw [smul_smul, mul_comm s (2 * ⟪a, x⟫)]
  · rintro ⟨s, hs, rfl⟩ y
    simp only [phaseRetrievalComp_apply]; rw [← h, sub_self, abs_zero, zero_add]
    have hcs : ⟪a, y - x⟫ ^ 2 ≤ ‖a‖ ^ 2 * ‖y - x‖ ^ 2 :=
      calc ⟪a, y - x⟫ ^ 2 = |⟪a, y - x⟫| ^ 2 := (sq_abs _).symm
        _ ≤ (‖a‖ * ‖y - x‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm a (y - x)) 2
        _ = ‖a‖ ^ 2 * ‖y - x‖ ^ 2 := by ring
    have hexp : ⟪a, y⟫ ^ 2 - ⟪a, x⟫ ^ 2 = 2 * ⟪a, x⟫ * ⟪a, y - x⟫ + ⟪a, y - x⟫ ^ 2 := by
      conv_lhs => rw [(add_sub_cancel x y).symm]
      rw [inner_add_right]; ring
    have hs_le : s * (⟪a, y⟫ ^ 2 - ⟪a, x⟫ ^ 2) ≤ |⟪a, y⟫ ^ 2 - ⟪a, x⟫ ^ 2| :=
      (le_abs_self _).trans <| by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (abs_le.2 hs) (abs_nonneg _)).trans_eq
          (one_mul _)
    rw [hexp] at hs_le ⊢; rw [real_inner_smul_left]
    have h1 : -(⟪a, y - x⟫ ^ 2) ≤ s * ⟪a, y - x⟫ ^ 2 := by nlinarith [hs.1, sq_nonneg ⟪a, y - x⟫]
    linarith [show (2 * ‖a‖ ^ 2) / 2 * ‖y - x‖ ^ 2 = ‖a‖ ^ 2 * ‖y - x‖ ^ 2 by ring]

/-- **Unified exact Fréchet subdifferential formula for phase retrieval** on any real inner product
space `E`. -/
theorem innerFrechetSubdiff_phaseRetrievalComp (a : E) (b : ℝ) (x : E) :
    VariationalAnalysis.innerFrechetSubdiff (fun y ↦ (phaseRetrievalComp a b y : EReal)) x =
      if b < ⟪a, x⟫ ^ 2 then {(2 * ⟪a, x⟫) • a}
      else if ⟪a, x⟫ ^ 2 < b then {(-(2 * ⟪a, x⟫)) • a}
      else (fun s : ℝ ↦ (2 * ⟪a, x⟫ * s) • a) '' Set.Icc (-1 : ℝ) 1 := by
  by_cases hgt : b < ⟪a, x⟫ ^ 2
  · rw [ite_eq_left hgt]; exact innerFrechetSubdiff_phaseRetrievalComp_gt hgt
  · rw [ite_eq_right hgt]
    by_cases hlt : ⟪a, x⟫ ^ 2 < b
    · rw [ite_eq_left hlt]; exact innerFrechetSubdiff_phaseRetrievalComp_lt hlt
    · rw [ite_eq_right hlt]
      exact innerFrechetSubdiff_phaseRetrievalComp_eq (le_antisymm (not_lt.1 hgt) (not_lt.1 hlt))

/-- **Exact Clarke generalized gradient formula for phase retrieval** on any finite-dimensional real
inner product space `E`. -/
theorem clarkeGradSet_phaseRetrievalComp_eq [FiniteDimensional ℝ E] (a : E) (b : ℝ) (x : E) :
    clarkeGradSet (phaseRetrievalComp a b) x =
      if b < ⟪a, x⟫ ^ 2 then {(2 * ⟪a, x⟫) • a}
      else if ⟪a, x⟫ ^ 2 < b then {(-(2 * ⟪a, x⟫)) • a}
      else (fun s : ℝ ↦ (2 * ⟪a, x⟫ * s) • a) '' Set.Icc (-1 : ℝ) 1 := by
  rw [← innerFrechetSubdiff_coe_eq_clarkeGradSet_of_finiteDimensional
    (isWeaklyConvex_phaseRetrievalComp a b) x]
  exact innerFrechetSubdiff_phaseRetrievalComp a b x

end PhaseRetrieval

/-- **Kink counterexample for the phase-retrieval subdifferential**: on any nontrivial real inner
product space `E`, there exist a unit vector `a`, `b = 1`, and `x = a` with `⟪a, x⟫ = 1 ≠ 0` and
`⟪a, x⟫ ^ 2 = b` such that `0`, `2 • a`, and `-(2 • a)` all belong to the Fréchet subdifferential
of `phaseRetrievalComp a b` at `x` (so the subdifferential is not a subsingleton). -/
theorem exists_phaseRetrieval_subdiff_kink_counterexample (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ (a x : E) (b : ℝ), ‖a‖ = 1 ∧ b = 1 ∧ x = a ∧ ⟪a, x⟫ ≠ 0 ∧ ⟪a, x⟫ ^ 2 = b ∧
      (0 : E) ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun y ↦ (phaseRetrievalComp a b y : EReal)) x ∧
      (2 : ℝ) • a ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun y ↦ (phaseRetrievalComp a b y : EReal)) x ∧
      -((2 : ℝ) • a) ∈ VariationalAnalysis.innerFrechetSubdiff
        (fun y ↦ (phaseRetrievalComp a b y : EReal)) x ∧
      ¬ (VariationalAnalysis.innerFrechetSubdiff
        (fun y ↦ (phaseRetrievalComp a b y : EReal)) x).Subsingleton := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  set a : E := ‖u‖⁻¹ • u
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hu_pos).le, inv_mul_cancel₀ hu_pos.ne']
  have ha_ne : a ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, norm_zero] at ha_norm)
  have hinner : ⟪a, a⟫ = 1 := by rw [real_inner_self_eq_norm_sq, ha_norm, one_pow]
  have hsq : ⟪a, a⟫ ^ 2 = (1 : ℝ) := by rw [hinner, one_pow]
  have hsub := innerFrechetSubdiff_phaseRetrievalComp_eq (a := a) (x := a) (b := 1) hsq
  have h0_mem : (0 : E) ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun y ↦ (phaseRetrievalComp a 1 y : EReal)) a := by
    rw [hsub]; exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
  have hpos_mem : (2 : ℝ) • a ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun y ↦ (phaseRetrievalComp a 1 y : EReal)) a := by
    rw [hsub]; refine ⟨1, ⟨by norm_num, by norm_num⟩, ?_⟩; dsimp only; rw [hinner, mul_one, mul_one]
  have hneg_mem : -((2 : ℝ) • a) ∈ VariationalAnalysis.innerFrechetSubdiff
      (fun y ↦ (phaseRetrievalComp a 1 y : EReal)) a := by
    rw [hsub]; refine ⟨-1, ⟨by norm_num, by norm_num⟩, ?_⟩; rw [hinner]; module
  have hnot_sub : ¬ (VariationalAnalysis.innerFrechetSubdiff
      (fun y ↦ (phaseRetrievalComp a 1 y : EReal)) a).Subsingleton := fun hss ↦
    ha_ne ((smul_eq_zero.1 (hss h0_mem hpos_mem).symm).resolve_left two_ne_zero)
  exact ⟨a, a, 1, ha_norm, rfl, rfl, by rw [hinner]; exact one_ne_zero, hsq,
    h0_mem, hpos_mem, hneg_mem, hnot_sub⟩

/-! ### 3. Discretized PDE-Constrained QP, pADMM Splitting, and Automated Tuning -/

section DiscretizedPDEAndADMM

/-- Diagonal weighted `ℓ₁` penalty `x ↦ ∑ i : Fin n, |d i * x i|` on `EuclideanSpace ℝ (Fin n)`. -/
def diagL1Norm {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, |d i * x i|
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».diagL1Norm`. -/
theorem diagL1Norm_def {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagL1Norm d x = ∑ i : Fin n, |d i * x i| := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».diagL1Norm`. -/
@[simp, grind =] theorem diagL1Norm_apply {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagL1Norm d x = ∑ i : Fin n, |d i * x i| := rfl
/-- Nonnegativity of `diagL1Norm`. -/
theorem diagL1Norm_nonneg {n : ℕ} (d : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ diagL1Norm d x := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
/-- Continuity of `diagL1Norm`. -/
theorem continuous_diagL1Norm {n : ℕ} (d : Fin n → ℝ) : Continuous (diagL1Norm d) := by
  unfold diagL1Norm; fun_prop

/-- Global convexity of `diagL1Norm`. -/
theorem convexOn_diagL1Norm {n : ℕ} (d : Fin n → ℝ) : ConvexOn ℝ Set.univ (diagL1Norm d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [diagL1Norm_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc |d i * (a * x i + b * y i)| = |a * (d i * x i) + b * (d i * y i)| := by ring_nf
    _ ≤ |a * (d i * x i)| + |b * (d i * y i)| := abs_add_le _ _
    _ = a * |d i * x i| + b * |d i * y i| := by
      rw [abs_mul a (d i * x i), abs_mul b (d i * y i), abs_of_nonneg ha, abs_of_nonneg hb]

/-- Discretized PDE-constrained `ℓ₁`-regularized quadratic program objective
`x ↦ ⟪c, x⟫ + (1 / 2) * ⟪x, Q x⟫ + ‖D x‖₁ + δ_K(x)` on `EuclideanSpace ℝ (Fin n)`. -/
def discretizedPDEObj {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  compositeObj (fun y ↦ ⟪c, y⟫ + (1 / 2 : ℝ) * ⟪y, Q y⟫ + diagL1Norm d y)
    (VariationalAnalysis.charIndicator K) x
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».discretizedPDEObj`. -/
theorem discretizedPDEObj_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    discretizedPDEObj c Q d K x =
      compositeObj (fun y ↦ ⟪c, y⟫ + (1 / 2 : ℝ) * ⟪y, Q y⟫ + diagL1Norm d y)
        (VariationalAnalysis.charIndicator K) x := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».discretizedPDEObj`. -/
@[simp, grind =] theorem discretizedPDEObj_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    discretizedPDEObj c Q d K x =
      ((⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d x : ℝ) : EReal) +
        VariationalAnalysis.charIndicator K x := rfl

/-- ADMM splitting reformulation objective
`(x, w) ↦ ⟪c, x⟫ + (1 / 2) * ⟪x, Q x⟫ + ‖D w‖₁ + δ_K(w)`. -/
def admmSplittingObj {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (xw : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : EReal :=
  compositeObj (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    ⟪c, p.1⟫ + (1 / 2 : ℝ) * ⟪p.1, Q p.1⟫ + diagL1Norm d p.2)
    (fun p ↦ VariationalAnalysis.charIndicator K p.2) xw
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».admmSplittingObj`. -/
theorem admmSplittingObj_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (xw : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    admmSplittingObj c Q d K xw =
      compositeObj (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ⟪c, p.1⟫ + (1 / 2 : ℝ) * ⟪p.1, Q p.1⟫ + diagL1Norm d p.2)
        (fun p ↦ VariationalAnalysis.charIndicator K p.2) xw := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».admmSplittingObj`. -/
@[simp, grind =] theorem admmSplittingObj_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (xw : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    admmSplittingObj c Q d K xw =
      ((⟪c, xw.1⟫ + (1 / 2 : ℝ) * ⟪xw.1, Q xw.1⟫ + diagL1Norm d xw.2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator K xw.2 := rfl
/-- On the diagonal `(x, x)`, `admmSplittingObj` coincides with `discretizedPDEObj`. -/
@[simp] theorem admmSplittingObj_diag {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) :
    admmSplittingObj c Q d K (x, x) = discretizedPDEObj c Q d K x := rfl

/-- **Exact equivalence of minimizers between the discretized PDE QP and its ADMM splitting**:
`x` minimizes `discretizedPDEObj c Q d K` on `{z | A z = b}` if and only if `(x, x)` minimizes
`admmSplittingObj c Q d K` on `{p | A p.1 = b ∧ p.2 - p.1 = 0}`. -/
theorem isMinOn_discretizedPDE_iff_admmSplitting {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    IsMinOn (discretizedPDEObj c Q d K) {z | A z = b} x ↔
      IsMinOn (admmSplittingObj c Q d K)
        {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
          A p.1 = b ∧ p.2 - p.1 = 0} (x, x) := by
  rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin p hp ↦ ?_, fun hmin z hz ↦ ?_⟩
  · have hEq : p.2 = p.1 := sub_eq_zero.1 hp.2
    have hval : admmSplittingObj c Q d K p = discretizedPDEObj c Q d K p.1 := by
      rcases p with ⟨z, w⟩; dsimp only at hEq; subst hEq; rfl
    rw [admmSplittingObj_diag, hval]; exact hmin p.1 hp.1
  · simpa only [admmSplittingObj_diag] using hmin (z, z) ⟨hz, sub_self z⟩

/-- **Closed convex properness of the discretized PDE objective**: when `Q` is self-adjoint and
positive semidefinite and `K` is nonempty, closed, and convex, `discretizedPDEObj c Q d K`
satisfies `IsClosedConvexProper`. -/
theorem isClosedConvexProper_discretizedPDEObj {n : ℕ}
    (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) {K : Set (EuclideanSpace ℝ (Fin n))}
    (hQ_symm : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪x, Q y⟫ = ⟪Q x, y⟫)
    (hQ_psd : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ ⟪x, Q x⟫)
    (hK_ne : K.Nonempty) (hK_cl : IsClosed K) (hK_cvx : Convex ℝ K) :
    IsClosedConvexProper (discretizedPDEObj c Q d K) := by
  set f : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y ↦ ⟪c, y⟫ + (1 / 2 : ℝ) * ⟪y, Q y⟫ + diagL1Norm d y
  have hf_lin : ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪c, y⟫) :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      dsimp only; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; simp⟩
  have hf_quad :
      ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * ⟪y, Q y⟫) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hxy : ⟪y, Q x⟫ = ⟪x, Q y⟫ := by rw [hQ_symm, real_inner_comm]
    have hexp : ⟪a • x + b • y, Q (a • x + b • y)⟫ =
        a * ⟪x, Q x⟫ + b * ⟪y, Q y⟫ - a * b * ⟪x - y, Q (x - y)⟫ := by
      rw [map_add, map_smul, map_smul, map_sub, inner_add_left, inner_add_right, inner_add_right,
        inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hxy]
      conv_rhs => rw [← mul_one (a * ⟪x, Q x⟫), ← mul_one (b * ⟪y, Q y⟫), ← hab]
      ring
    rw [hexp]; linarith [mul_nonneg (mul_nonneg ha hb) (hQ_psd (x - y))]
  have hf_wc : IsWeaklyConvex 0 f :=
    ((hf_lin.add hf_quad).add (convexOn_diagL1Norm d)).isWeaklyConvexOn le_rfl
  have hf_cont : Continuous f :=
    ((innerSL ℝ c).continuous.add
      (continuous_const.mul (continuous_id.inner Q.continuous))).add (continuous_diagL1Norm d)
  convert isClosedConvexProper_compositeObj_add_quad hf_wc hf_cont.lowerSemicontinuous
    (isClosedConvexProper_charIndicator hK_ne hK_cl hK_cvx) using 1
  ext z
  change compositeObj f (VariationalAnalysis.charIndicator K) z =
    compositeObj f (VariationalAnalysis.charIndicator K) z + ((0 / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  simp

/-- Augmented Lagrangian `L_σ(x, w, y₁, y₂)` associated with the ADMM splitting reformulation. -/
def admmAugLagrangian {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) : EReal :=
  compositeObj (fun w' ↦ ⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d w' -
    ⟪y₁, A x - b⟫ - ⟪y₂, w' - x⟫ + (σ / 2) * ‖A x - b‖ ^ 2 + (σ / 2) * ‖w' - x‖ ^ 2)
    (VariationalAnalysis.charIndicator K) w
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».admmAugLagrangian`. -/
theorem admmAugLagrangian_def {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    admmAugLagrangian c Q d K A b σ x w y₁ y₂ =
      compositeObj (fun w' ↦ ⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d w' -
        ⟪y₁, A x - b⟫ - ⟪y₂, w' - x⟫ + (σ / 2) * ‖A x - b‖ ^ 2 + (σ / 2) * ‖w' - x‖ ^ 2)
        (VariationalAnalysis.charIndicator K) w := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».admmAugLagrangian`. -/
@[simp, grind =] theorem admmAugLagrangian_apply {n m : ℕ} (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d : Fin n → ℝ) (K : Set (EuclideanSpace ℝ (Fin n)))
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) (σ : ℝ) (x w : EuclideanSpace ℝ (Fin n))
    (y₁ : EuclideanSpace ℝ (Fin m)) (y₂ : EuclideanSpace ℝ (Fin n)) :
    admmAugLagrangian c Q d K A b σ x w y₁ y₂ =
      ((⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d w - ⟪y₁, A x - b⟫ - ⟪y₂, w - x⟫ +
        (σ / 2) * ‖A x - b‖ ^ 2 + (σ / 2) * ‖w - x‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator K w := rfl

private lemma scalar_clamped_softThreshold_gap {lam lo hi v t : ℝ}
    (hlam : 0 ≤ lam) (hlohi : lo ≤ hi) (ht : t ∈ Set.Icc lo hi) :
    let s := max lo (min hi (Real.softThreshold lam v))
    (1 / 2) * (v - s) ^ 2 + lam * |s| + (1 / 2) * (t - s) ^ 2 ≤
      (1 / 2) * (v - t) ^ 2 + lam * |t| := by
  dsimp only; set u := Real.softThreshold lam v
  have hlower : ∀ (w a b : ℝ), Real.softThreshold lam w < a → a ≤ b →
      (1 / 2) * (w - a) ^ 2 + lam * |a| + (1 / 2) * (b - a) ^ 2 ≤
        (1 / 2) * (w - b) ^ 2 + lam * |b| := fun w a b hlt hab ↦ by
    have hid : (1 / 2) * (w - b) ^ 2 - (1 / 2) * (w - a) ^ 2 - (1 / 2) * (b - a) ^ 2 =
        (b - a) * (a - w) := by ring
    suffices h : 0 ≤ (b - a) * (a - w) + lam * (|b| - |a|) by linarith
    by_cases ha0 : 0 ≤ a
    · rw [abs_of_nonneg (ha0.trans hab), abs_of_nonneg ha0]
      have hle : w - lam ≤ Real.softThreshold lam w := by
        rw [Real.softThreshold_def]
        rcases le_total 0 (-w - lam) with h1 | h1
        · linarith [le_max_right (w - lam) 0, max_eq_left h1]
        · rw [max_eq_right h1, sub_zero]; exact le_max_left _ _
      nlinarith [sub_nonneg.2 hab]
    · push Not at ha0
      have hw_lt : w < -lam := (Real.softThreshold_neg_iff hlam).1 (hlt.trans ha0)
      rw [Real.softThreshold_of_le_neg hlam hw_lt.le] at hlt
      have h1 : |a| ≤ |b| + (b - a) := by
        have h := abs_add_le b (a - b); rw [add_sub_cancel, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 hab)] at h; exact h
      have hlam_mul : -(lam * (b - a)) ≤ lam * (|b| - |a|) := by nlinarith
      nlinarith [sub_nonneg.2 hab]
  by_cases hlt : u < lo
  · rw [min_eq_right (hlt.le.trans hlohi), max_eq_left hlt.le]; exact hlower v lo t hlt ht.1
  · push Not at hlt
    by_cases hgt : hi < u
    · rw [min_eq_left hgt.le, max_eq_right hlohi]
      have hstep := hlower (-v) (-hi) (-t) (by rw [Real.softThreshold_neg]; linarith)
        (neg_le_neg ht.2)
      simp only [abs_neg] at hstep
      linarith [show (-v - -hi) ^ 2 = (v - hi) ^ 2 by ring,
        show (-t - -hi) ^ 2 = (t - hi) ^ 2 by ring, show (-v - -t) ^ 2 = (v - t) ^ 2 by ring]
    · push Not at hgt
      rw [min_eq_right hgt, max_eq_right hlt]; exact Real.proximal_gap_softThreshold hlam v t

/-- **Closed-form proximal map of the diagonal `ℓ₁` penalty**: for `σ > 0` and `τ = σ⁻¹`,
`TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal)) τ v` evaluates coordinatewise to
`Real.softThreshold (|d i| / σ) (v i)`. -/
theorem proximalMap_diagL1Norm_eq_softThreshold {n : ℕ}
    (d : Fin n → ℝ) {σ : ℝ} (hσ : 0 < σ) (v : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal))
        ⟨σ⁻¹, inv_nonneg.2 hσ.le⟩ v =
      WithLp.toLp 2 (fun i : Fin n ↦ Real.softThreshold (|d i| / σ) (v i)) := by
  set τ : ℝ≥0 := ⟨σ⁻¹, inv_nonneg.2 hσ.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.1 (inv_pos.2 hσ)
  set p : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun i : Fin n ↦ Real.softThreshold (|d i| / σ) (v i))
  have huniq : ∀ w : EuclideanSpace ℝ (Fin n),
      w ∈ TauCeti.moreauYosidaResolvent (fun z ↦ (diagL1Norm d z : EReal)) τ v ↔ w = p := by
    intro w; rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    have hterm : ∀ z : EuclideanSpace ℝ (Fin n),
        (diagL1Norm d z : EReal) + (edist v z ^ 2 / (2 * (τ : ℝ≥0∞)) : ℝ≥0∞) =
          ((σ * ∑ i : Fin n, ((1 / 2) * (v i - z i) ^ 2 + (|d i| / σ) * |z i|) : ℝ) : EReal) := by
      intro z
      rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ, dist_eq_norm, ← EReal.coe_add,
        EReal.coe_eq_coe_iff, EuclideanSpace.norm_sq_eq, diagL1Norm_apply]
      have hτ_val : (τ : ℝ) = σ⁻¹ := rfl
      rw [hτ_val, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, abs_mul]; field_simp [hσ.ne']; ring
    simp_rw [hterm, EReal.coe_le_coe_iff]
    constructor
    · intro hmin
      have hgap_sum : ∑ i : Fin n, ((1 / 2) * (v i - p i) ^ 2 + (|d i| / σ) * |p i|) +
            ∑ i : Fin n, (1 / 2) * (w i - p i) ^ 2 ≤
          ∑ i : Fin n, ((1 / 2) * (v i - w i) ^ 2 + (|d i| / σ) * |w i|) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ ↦
          Real.proximal_gap_softThreshold (div_nonneg (abs_nonneg _) hσ.le) (v i) (w i)
      have hle_sum := le_of_mul_le_mul_left (hmin p) hσ
      have hsq_sum : ∑ i : Fin n, (1 / 2 : ℝ) * (w i - p i) ^ 2 = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).1 hsq_sum i
        (Finset.mem_univ i)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hi).resolve_left (by norm_num)))
    · rintro rfl z
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hσ.le
      have hgap := Real.proximal_gap_softThreshold (lam := |d i| / σ)
        (div_nonneg (abs_nonneg (d i)) hσ.le) (v i) (z i)
      have hsq : 0 ≤ (1 / 2 : ℝ) * (z i - p i) ^ 2 := by positivity
      have hp_i : p i = Real.softThreshold (|d i| / σ) (v i) := rfl
      rw [hp_i] at hsq ⊢; linarith
  exact (huniq _).1 (TauCeti.proximalMap_mem_of_nonempty ⟨p, (huniq p).2 rfl⟩)

/-- **Closed-form pADMM `w`-subproblem formula**: for box constraints
`K = {w | ∀ i, lo i ≤ w i ∧ w i ≤ hi i}` (`∀ i, lo i ≤ hi i`) and penalty `σ > 0`, the `w`-update
minimizing `w ↦ admmAugLagrangian c Q d K A b σ x w y₁ y₂` has a unique global minimizer `w*`,
equal to both `Optimization.projBox lo hi (TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal))
⟨σ⁻¹, _⟩ (x + σ⁻¹ • y₂))` and coordinatewise clamped soft thresholding
`i ↦ max (lo i) (min (hi i) (Real.softThreshold (|d i| / σ) (x i + σ⁻¹ * y₂ i)))`. -/
theorem pADMM_w_subproblem_eq_proj_proximalMap {n m : ℕ}
    (c : EuclideanSpace ℝ (Fin n))
    (Q : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (d lo hi : Fin n → ℝ) (hlohi : ∀ i : Fin n, lo i ≤ hi i)
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (b : EuclideanSpace ℝ (Fin m)) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ (Fin n)) (y₁ : EuclideanSpace ℝ (Fin m))
    (y₂ : EuclideanSpace ℝ (Fin n)) :
    let K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i : Fin n, lo i ≤ w i ∧ w i ≤ hi i}
    let wStar : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦
        max (lo i) (min (hi i) (Real.softThreshold (|d i| / σ) (x i + σ⁻¹ * y₂ i)))
    (∀ w : EuclideanSpace ℝ (Fin n),
        IsMinOn (fun w' ↦ admmAugLagrangian c Q d K A b σ x w' y₁ y₂) Set.univ w ↔ w = wStar) ∧
      Optimization.projBox lo hi
        (TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal))
          ⟨σ⁻¹, inv_nonneg.2 hσ.le⟩ (x + σ⁻¹ • y₂)) = wStar := by
  dsimp only
  set K : Set (EuclideanSpace ℝ (Fin n)) := {w | ∀ i : Fin n, lo i ≤ w i ∧ w i ≤ hi i}
  set v : EuclideanSpace ℝ (Fin n) := x + σ⁻¹ • y₂
  set wStar : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦
      max (lo i) (min (hi i) (Real.softThreshold (|d i| / σ) (x i + σ⁻¹ * y₂ i)))
  have hv_apply : ∀ i : Fin n, v i = x i + σ⁻¹ * y₂ i := fun i ↦ by simp [v]
  have hwStar_mem : wStar ∈ K := fun i ↦ ⟨le_max_left _ _, max_le (hlohi i) (min_le_left _ _)⟩
  have hproj : Optimization.projBox lo hi
      (TauCeti.proximalMap (fun w ↦ (diagL1Norm d w : EReal))
        ⟨σ⁻¹, inv_nonneg.2 hσ.le⟩ v) = wStar := by
    rw [proximalMap_diagL1Norm_eq_softThreshold d hσ v]
    ext i; simp [Optimization.projBox_apply, wStar, hv_apply i]
  set C₀ : ℝ := ⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ - ⟪y₁, A x - b⟫ + (σ / 2) * ‖A x - b‖ ^ 2 -
    (2 * σ)⁻¹ * ‖y₂‖ ^ 2
  have hsq_id : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d w - ⟪y₁, A x - b⟫ - ⟪y₂, w - x⟫ +
          (σ / 2) * ‖A x - b‖ ^ 2 + (σ / 2) * ‖w - x‖ ^ 2 =
        C₀ + σ * ∑ i : Fin n, ((1 / 2) * (v i - w i) ^ 2 + (|d i| / σ) * |w i|) := fun w ↦ by
    have hcomp : -⟪y₂, w - x⟫ + (σ / 2) * ‖w - x‖ ^ 2 =
        (σ / 2) * ‖v - w‖ ^ 2 - (2 * σ)⁻¹ * ‖y₂‖ ^ 2 := by
      have hvw : v - w = σ⁻¹ • y₂ - (w - x) := by dsimp [v]; abel
      rw [hvw, norm_sub_sq_real (σ⁻¹ • y₂) (w - x), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hσ.le), real_inner_smul_left]
      field_simp [hσ.ne']; ring
    have hsum : diagL1Norm d w + (σ / 2) * ‖v - w‖ ^ 2 =
        σ * ∑ i : Fin n, ((1 / 2) * (v i - w i) ^ 2 + (|d i| / σ) * |w i|) := by
      rw [diagL1Norm_apply, EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, abs_mul]; field_simp [hσ.ne']; ring
    rw [show ⟪c, x⟫ + (1 / 2 : ℝ) * ⟪x, Q x⟫ + diagL1Norm d w - ⟪y₁, A x - b⟫ - ⟪y₂, w - x⟫ +
        (σ / 2) * ‖A x - b‖ ^ 2 + (σ / 2) * ‖w - x‖ ^ 2 =
        C₀ + (diagL1Norm d w + (σ / 2) * ‖v - w‖ ^ 2) by dsimp [C₀]; linarith [hcomp], hsum]
  have hgap_all : ∀ w ∈ K,
      ∑ i : Fin n, ((1 / 2) * (v i - wStar i) ^ 2 + (|d i| / σ) * |wStar i|) +
          ∑ i : Fin n, (1 / 2) * (w i - wStar i) ^ 2 ≤
        ∑ i : Fin n, ((1 / 2) * (v i - w i) ^ 2 + (|d i| / σ) * |w i|) := fun w hw ↦ by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hgap_i := scalar_clamped_softThreshold_gap (lam := |d i| / σ) (v := v i) (t := w i)
      (div_nonneg (abs_nonneg (d i)) hσ.le) (hlohi i) (hw i)
    have hwStar_i : wStar i = max (lo i) (min (hi i) (Real.softThreshold (|d i| / σ) (v i))) := by
      simp [wStar, hv_apply i]
    rw [hwStar_i]; exact hgap_i
  refine ⟨fun w ↦ ?_, hproj⟩
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin; have hle := hmin wStar
    by_cases hwK : w ∈ K
    · rw [admmAugLagrangian_apply, admmAugLagrangian_apply,
        VariationalAnalysis.charIndicator_of_mem hwK,
        VariationalAnalysis.charIndicator_of_mem hwStar_mem, add_zero, add_zero,
        EReal.coe_le_coe_iff, hsq_id w, hsq_id wStar] at hle
      have hle_sum := le_of_mul_le_mul_left (by linarith :
        σ * ∑ i : Fin n, ((1 / 2) * (v i - w i) ^ 2 + (|d i| / σ) * |w i|) ≤
          σ * ∑ i : Fin n, ((1 / 2) * (v i - wStar i) ^ 2 + (|d i| / σ) * |wStar i|)) hσ
      have hgap := hgap_all w hwK
      have hsq_zero : ∑ i : Fin n, (1 / 2 : ℝ) * (w i - wStar i) ^ 2 = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun _ _ ↦ by positivity)
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).1 hsq_zero i
        (Finset.mem_univ i)
      exact sub_eq_zero.1 (sq_eq_zero_iff.1 ((mul_eq_zero.1 hi).resolve_left (by norm_num)))
    · rw [admmAugLagrangian_apply, admmAugLagrangian_apply,
        VariationalAnalysis.charIndicator_of_notMem hwK,
        VariationalAnalysis.charIndicator_of_mem hwStar_mem, EReal.coe_add_top, add_zero] at hle
      exact absurd (top_le_iff.1 hle) (EReal.coe_ne_top _)
  · rintro rfl w'
    by_cases hw'K : w' ∈ K
    · rw [admmAugLagrangian_apply, admmAugLagrangian_apply,
        VariationalAnalysis.charIndicator_of_mem hwStar_mem,
        VariationalAnalysis.charIndicator_of_mem hw'K, add_zero, add_zero,
        EReal.coe_le_coe_iff, hsq_id wStar, hsq_id w']
      have hgap := hgap_all w' hw'K
      have hsq_nonneg : 0 ≤ ∑ i : Fin n, (1 / 2 : ℝ) * (w' i - wStar i) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      nlinarith
    · rw [admmAugLagrangian_apply, admmAugLagrangian_apply,
        VariationalAnalysis.charIndicator_of_notMem hw'K, EReal.coe_add_top]; exact le_top

/-! #### Population and Empirical Automated Hyper-Parameter Tuning -/

/-- Population automated tuning objective
`σ ↦ 𝔼_P[F σ (ξ ·)] + δ_{[σ_min, σ_max]}(σ)` for penalty selection over a problem-instance
distribution `ξ ~ P`. -/
def automatedTuningObj {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → Ξ → ℝ) (ξ : Ω → Ξ) (σ_min σ_max : ℝ) (σ : ℝ) : EReal :=
  compositeObj (Optimization.expectedObjective P F ξ)
    (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)) σ

/-- Definitional unfolding of `Papers.«arxiv-2205.01633».automatedTuningObj`. -/
theorem automatedTuningObj_def {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → Ξ → ℝ) (ξ : Ω → Ξ) (σ_min σ_max : ℝ) (σ : ℝ) :
    automatedTuningObj P F ξ σ_min σ_max σ =
      compositeObj (Optimization.expectedObjective P F ξ)
        (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)) σ := rfl

/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».automatedTuningObj`. -/
@[simp, grind =] theorem automatedTuningObj_apply {Ω Ξ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (F : ℝ → Ξ → ℝ) (ξ : Ω → Ξ) (σ_min σ_max : ℝ) (σ : ℝ) :
    automatedTuningObj P F ξ σ_min σ_max σ =
      ((Optimization.expectedObjective P F ξ σ : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max) σ := rfl

/-- Empirical finite-sample automated tuning objective
`σ ↦ m⁻¹ * ∑ j : Fin m, F σ (ξ j) + δ_{[σ_min, σ_max]}(σ)`. -/
def empiricalTuningObj {m : ℕ} {Ξ : Type*}
    (F : ℝ → Ξ → ℝ) (ξ : Fin m → Ξ) (σ_min σ_max : ℝ) (σ : ℝ) : EReal :=
  compositeObj (fun s ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, F s (ξ j))
    (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)) σ
/-- Definitional unfolding of `Papers.«arxiv-2205.01633».empiricalTuningObj`. -/
theorem empiricalTuningObj_def {m : ℕ} {Ξ : Type*}
    (F : ℝ → Ξ → ℝ) (ξ : Fin m → Ξ) (σ_min σ_max : ℝ) (σ : ℝ) :
    empiricalTuningObj F ξ σ_min σ_max σ =
      compositeObj (fun s ↦ (m : ℝ)⁻¹ * ∑ j : Fin m, F s (ξ j))
        (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)) σ := rfl
/-- Pointwise evaluation formula for `Papers.«arxiv-2205.01633».empiricalTuningObj`. -/
@[simp, grind =] theorem empiricalTuningObj_apply {m : ℕ} {Ξ : Type*}
    (F : ℝ → Ξ → ℝ) (ξ : Fin m → Ξ) (σ_min σ_max : ℝ) (σ : ℝ) :
    empiricalTuningObj F ξ σ_min σ_max σ =
      (((m : ℝ)⁻¹ * ∑ j : Fin m, F σ (ξ j) : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max) σ := rfl

/-- **Reduction of the finite-sample tuning objective to the stochastic composite problem**: when
each slice `F σ` is measurable and `NeZero m`, `empiricalTuningObj F ξ σ_min σ_max` equals
`compositeObj (Optimization.expectedObjective
  (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ) F id)
  (charIndicator (Set.Icc σ_min σ_max))`. -/
theorem empiricalTuningObj_eq_expectedObj_uniform {m : ℕ} [NeZero m] {Ξ : Type*}
    [MeasurableSpace Ξ] (F : ℝ → Ξ → ℝ) (ξ : Fin m → Ξ) (σ_min σ_max : ℝ)
    (hF : ∀ σ : ℝ, Measurable (F σ)) :
    empiricalTuningObj F ξ σ_min σ_max =
      compositeObj
        (Optimization.expectedObjective
          (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ) F id)
        (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)) := by
  ext σ
  rw [empiricalTuningObj_apply, compositeObj_apply, Optimization.expectedObjective_apply]
  congr 2
  dsimp only [id_eq]
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype (hF σ).stronglyMeasurable,
    Fintype.card_fin, smul_eq_mul]

/-- **Specialization of `automatedTuningObj` to `TauCeti.Probability.empiricalMeasureOfFintype`**:
when each slice `F σ` is measurable and `NeZero m`, `empiricalTuningObj F ξ σ_min σ_max` coincides
identically with
`automatedTuningObj (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ)
  F id σ_min σ_max`. -/
theorem empiricalTuningObj_eq_automatedTuningObj_uniform {m : ℕ} [NeZero m] {Ξ : Type*}
    [MeasurableSpace Ξ] (F : ℝ → Ξ → ℝ) (ξ : Fin m → Ξ) (σ_min σ_max : ℝ)
    (hF : ∀ σ : ℝ, Measurable (F σ)) :
    empiricalTuningObj F ξ σ_min σ_max =
      automatedTuningObj
        (TauCeti.Probability.empiricalMeasureOfFintype ξ : Measure Ξ)
        F id σ_min σ_max :=
  empiricalTuningObj_eq_expectedObj_uniform F ξ σ_min σ_max hF

/-- Whenever `σ_min ≤ σ_max`, the box constraint indicator `charIndicator (Set.Icc σ_min σ_max)`
satisfies `IsClosedConvexProper`. -/
theorem isClosedConvexProper_charIndicator_Icc {σ_min σ_max : ℝ} (hσ : σ_min ≤ σ_max) :
    IsClosedConvexProper (VariationalAnalysis.charIndicator (Set.Icc σ_min σ_max)) :=
  isClosedConvexProper_charIndicator (Set.nonempty_Icc.2 hσ) isClosed_Icc (convex_Icc σ_min σ_max)

end DiscretizedPDEAndADMM

end Papers.arxiv_2205_01633
