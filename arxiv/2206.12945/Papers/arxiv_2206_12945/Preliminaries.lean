/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "A novel criterion for
   global incremental stability of dynamical systems", arXiv:2206.12945 (v1),
   https://arxiv.org/abs/2206.12945, DOI: https://doi.org/10.1016/j.cnsns.2022.106700. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.LogarithmicNorm
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj

import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Preliminaries for Global Incremental Stability via Logarithmic Norms

This module formalizes the foundational definitions, calculus identities, weighted logarithmic
norms, and linear time-varying trajectory and transition-matrix bounds used to establish global
incremental stability (GIS) of perturbed nonlinear dynamical systems
$\dot{x} = f(x, t) + \delta(t)$ on $[t_0, \infty)$.

## Main declarations

- **Perturbed nonlinear systems and positive invariance**:
  - `Papers.arxiv_2206_12945.IsPerturbedODESol`,
    `Papers.arxiv_2206_12945.isPerturbedODESol_def`,
    `Papers.arxiv_2206_12945.isPerturbedODESol_iff`,
    `Papers.arxiv_2206_12945.IsPerturbedODESol.hasDerivWithinAt`,
    `Papers.arxiv_2206_12945.IsPerturbedODESol.continuousOn`,
    `Papers.arxiv_2206_12945.IsPerturbedODESol.continuousOn_Icc`,
    `Papers.arxiv_2206_12945.IsPerturbedODESol.hasDerivWithinAt_Ici`,
    `Papers.arxiv_2206_12945.IsPerturbedODESol.hasDerivWithinAt_Icc`,
    `Papers.arxiv_2206_12945.IsPerturbedODESol.hasDerivAt`,
    `Papers.arxiv_2206_12945.isPerturbedODESol_iff_isGlobalODESolutionIci`.
  - `Papers.arxiv_2206_12945.IsPositivelyInvariantFrom`,
    `Papers.arxiv_2206_12945.isPositivelyInvariantFrom_def`,
    `Papers.arxiv_2206_12945.isPositivelyInvariantFrom_iff`,
    `Papers.arxiv_2206_12945.isPositivelyInvariantFrom_univ`.
- **Incremental asymptotic stability and GIS**:
  - `Papers.arxiv_2206_12945.IsIncrementallyAsymptoticallyStableOn`,
    `Papers.arxiv_2206_12945.isIncrementallyAsymptoticallyStableOn_def`,
    `Papers.arxiv_2206_12945.isIncrementallyAsymptoticallyStableOn_iff`,
    `Papers.arxiv_2206_12945.IsIncrementallyAsymptoticallyStableOn.isPositivelyInvariantFrom`,
    `Papers.arxiv_2206_12945.IsGloballyIncrementallyStable`,
    `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_def`,
    `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_iff`,
    `Papers.arxiv_2206_12945.eqOn_of_isIncrementallyAsymptoticallyStableOn`,
    `Papers.arxiv_2206_12945.eqOn_of_isGloballyIncrementallyStable`,
    `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_exp_decay`.
- **Induced operator norm attainment and spatial Jacobians**:
  - `Papers.arxiv_2206_12945.isGreatest_norm_image_sphere`.
  - `Papers.arxiv_2206_12945.spatialJacobian`,
    `Papers.arxiv_2206_12945.spatialJacobian_def`,
    `Papers.arxiv_2206_12945.spatialJacobian_apply`,
    `Papers.arxiv_2206_12945.jacobianMatrix`,
    `Papers.arxiv_2206_12945.jacobianMatrix_def`,
    `Papers.arxiv_2206_12945.jacobianMatrix_apply`,
    `Papers.arxiv_2206_12945.jacobianMatrix_mulVec`,
    `Papers.arxiv_2206_12945.spatialJacobian_toLp_eq_toLpCLM_jacobianMatrix`,
    `Papers.arxiv_2206_12945.lpJacobianMatrix`,
    `Papers.arxiv_2206_12945.lpJacobianMatrix_def`,
    `Papers.arxiv_2206_12945.lpJacobianMatrix_apply`,
    `Papers.arxiv_2206_12945.toLpCLM_lpJacobianMatrix`,
    `Papers.arxiv_2206_12945.lpLogNorm_lpJacobianMatrix`.
- **Integral mean-value identities for spatial Jacobians**:
  - `Papers.arxiv_2206_12945.integral_spatialJacobian_sub`,
    `Papers.arxiv_2206_12945.sub_eq_integral_spatialJacobian`,
    `Papers.arxiv_2206_12945.integral_spatialJacobian_zero`,
    `Papers.arxiv_2206_12945.integral_jacobianMatrix_mulVec`,
    `Papers.arxiv_2206_12945.integral_jacobianMatrix_mulVec_zero`.
- **Weighted $P$-logarithmic norm and spectral/Rayleigh characterizations**:
  - `Papers.arxiv_2206_12945.weightedLogNorm`,
    `Papers.arxiv_2206_12945.weightedLogNorm_def`,
    `Papers.arxiv_2206_12945.qNorm_eq_norm_toLpCLM_sqrt`,
    `Papers.arxiv_2206_12945.qOpNorm_eq_norm_toLpCLM_sqrtConj`,
    `Papers.arxiv_2206_12945.weightedLogNorm_eq_lpLogNorm_two_sqrtConj`,
    `Papers.arxiv_2206_12945.tendsto_weightedLogNorm`,
    `Papers.arxiv_2206_12945.weightedLogNorm_eq_half_maxEigenvalue_sqrtConj`,
    `Papers.arxiv_2206_12945.weightedLogNorm_one_eq_lpLogNorm_two`,
    `Papers.arxiv_2206_12945.weightedLogNorm_one_eq_half_maxEigenvalue`,
    `Papers.arxiv_2206_12945.weightedLogNorm_add_le`,
    `Papers.arxiv_2206_12945.weightedLogNorm_smul_of_nonneg`,
    `Papers.arxiv_2206_12945.weightedLogNorm_convex_combo_le`,
    `Papers.arxiv_2206_12945.abs_weightedLogNorm_sub_le`,
    `Papers.arxiv_2206_12945.continuous_weightedLogNorm`,
    `Papers.arxiv_2206_12945.qInner_mulVec_le_weightedLogNorm_mul_qNormSq`,
    `Papers.arxiv_2206_12945.dotProduct_symm_mulVec_le_two_mul_weightedLogNorm_mul_qNormSq`,
    `Papers.arxiv_2206_12945.isGreatest_qInner_div_qNormSq_weightedLogNorm`,
    `Papers.arxiv_2206_12945.isGreatest_symmQuad_div_two_qNormSq_weightedLogNorm`,
    `Papers.arxiv_2206_12945.weightedLogNorm_le_iff_forall_symmQuad_le`.
- **Fundamental matrix solutions and linear time-varying logarithmic-norm bounds**:
  - `Papers.arxiv_2206_12945.continuousOn_logNorm_comp`,
    `Papers.arxiv_2206_12945.propagator_norm_bounds_of_continuousOn`,
    `Papers.arxiv_2206_12945.IsFundamentalMatrixSol`,
    `Papers.arxiv_2206_12945.isFundamentalMatrixSol_def`,
    `Papers.arxiv_2206_12945.isFundamentalMatrixSol_iff`,
    `Papers.arxiv_2206_12945.IsFundamentalMatrixSol.hasDerivWithinAt`,
    `Papers.arxiv_2206_12945.IsFundamentalMatrixSol.isUnit`,
    `Papers.arxiv_2206_12945.IsFundamentalMatrixSol.continuousOn`,
    `Papers.arxiv_2206_12945.fundamentalMatrix_toLpCLM_eq_l1LinearPropagator`,
    `Papers.arxiv_2206_12945.fundamentalMatrix_norm_bounds`,
    `Papers.arxiv_2206_12945.fundamentalMatrix_qOpNorm_bounds`,
    `Papers.arxiv_2206_12945.linearODESol_norm_bounds`,
    `Papers.arxiv_2206_12945.linearODESol_qNorm_bounds`.
- **Unconditional non-degenerate witnesses**:
  - `Papers.arxiv_2206_12945.exists_isIncrementallyAsymptoticallyStableOn_proper_witness`,
    `Papers.arxiv_2206_12945.exists_isFundamentalMatrixSol_weighted_witness`.

## Source correspondence

Corresponds to Robert Vrabel, *A novel criterion for global incremental stability of dynamical
systems* (`arXiv:2206.12945v1`, `ms.tex`), Section 2, the weighted
Rayleigh characterization in Remark 1, and the Appendix:

- Equation (1): `Papers.arxiv_2206_12945.IsPerturbedODESol`,
  `Papers.arxiv_2206_12945.IsPositivelyInvariantFrom`.
- Definition 1:
  `Papers.arxiv_2206_12945.IsIncrementallyAsymptoticallyStableOn`,
  `Papers.arxiv_2206_12945.IsGloballyIncrementallyStable`,
  `Papers.arxiv_2206_12945.isGloballyIncrementallyStable_of_exp_decay`.
- Section 2.1 (Notations): `Papers.arxiv_2206_12945.isGreatest_norm_image_sphere`,
  `Papers.arxiv_2206_12945.spatialJacobian`, `Papers.arxiv_2206_12945.jacobianMatrix`,
  `Papers.arxiv_2206_12945.lpJacobianMatrix`.
- Lemma 1 and Appendix proof:
  `Papers.arxiv_2206_12945.integral_spatialJacobian_zero`,
  `Papers.arxiv_2206_12945.integral_spatialJacobian_sub`,
  `Papers.arxiv_2206_12945.sub_eq_integral_spatialJacobian`,
  `Papers.arxiv_2206_12945.integral_jacobianMatrix_mulVec_zero`,
  `Papers.arxiv_2206_12945.integral_jacobianMatrix_mulVec`.
- Equation (2), Equation (3), and the
  weighted spectral formula: `Papers.arxiv_2206_12945.weightedLogNorm`,
  `Papers.arxiv_2206_12945.weightedLogNorm_eq_lpLogNorm_two_sqrtConj`,
  `Papers.arxiv_2206_12945.weightedLogNorm_eq_half_maxEigenvalue_sqrtConj`,
  `Papers.arxiv_2206_12945.weightedLogNorm_one_eq_lpLogNorm_two`,
  `Papers.arxiv_2206_12945.weightedLogNorm_one_eq_half_maxEigenvalue`.
- Weighted Rayleigh quotient identity in `\label{Demidovich1}`:
  `Papers.arxiv_2206_12945.isGreatest_qInner_div_qNormSq_weightedLogNorm`,
  `Papers.arxiv_2206_12945.isGreatest_symmQuad_div_two_qNormSq_weightedLogNorm`,
  `Papers.arxiv_2206_12945.weightedLogNorm_le_iff_forall_symmQuad_le`.
- Properties `(P1)`–`(P5)` and continuity of $\mu[A(\cdot)]$:
  - `(P1)`: `Papers.arxiv_2206_12945.tendsto_weightedLogNorm` (and
    `ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT`).
  - `(P2)`: `Papers.arxiv_2206_12945.weightedLogNorm_convex_combo_le` (and
    `ContinuousLinearMap.logNorm_convex_combo_le`).
  - `(P3)`: `Papers.arxiv_2206_12945.abs_weightedLogNorm_sub_le` (and
    `ContinuousLinearMap.abs_logNorm_sub_logNorm_le`).
  - Continuity of $\mu[A(\cdot)]$: `Papers.arxiv_2206_12945.continuousOn_logNorm_comp`,
    `Papers.arxiv_2206_12945.continuous_weightedLogNorm`.
  - `(P4)`: `Papers.arxiv_2206_12945.propagator_norm_bounds_of_continuousOn`,
    `Papers.arxiv_2206_12945.IsFundamentalMatrixSol`,
    `Papers.arxiv_2206_12945.fundamentalMatrix_norm_bounds`,
    `Papers.arxiv_2206_12945.fundamentalMatrix_qOpNorm_bounds`.
  - `(P5)`: `Papers.arxiv_2206_12945.linearODESol_norm_bounds`,
    `Papers.arxiv_2206_12945.linearODESol_qNorm_bounds`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12945

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder NNReal Topology

/-! ### 1. Perturbed Nonlinear Systems and Positive Invariance -/

section PerturbedSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a solution on `[t₀, ∞)` of the perturbed nonlinear ordinary differential
equation `x'(t) = f(x(t), t) + δ(t)` if at every `t ∈ Set.Ici t₀` it has derivative
`f (x t) t + δ t` within `Set.Ici t₀`. -/
def IsPerturbedODESol (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) (x : ℝ → E) : Prop :=
  ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (f (x t) t + δ t) (Set.Ici t₀) t

/-- Definitional unfolding of `Papers.arxiv_2206_12945.IsPerturbedODESol`. -/
theorem isPerturbedODESol_def (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) (x : ℝ → E) :
    IsPerturbedODESol f δ t₀ x =
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (f (x t) t + δ t) (Set.Ici t₀) t) := by rfl

@[grind =]
theorem isPerturbedODESol_iff {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ} {x : ℝ → E} :
    IsPerturbedODESol f δ t₀ x ↔
      ∀ t ∈ Set.Ici t₀, HasDerivWithinAt x (f (x t) t + δ t) (Set.Ici t₀) t := Iff.rfl

variable {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ} {x : ℝ → E}

/-- A perturbed ODE solution on `[t₀, ∞)` has derivative `f (x t) t + δ t` within `Set.Ici t₀` at
every `t ∈ Set.Ici t₀`. -/
theorem IsPerturbedODESol.hasDerivWithinAt (hx : IsPerturbedODESol f δ t₀ x)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) : HasDerivWithinAt x (f (x t) t + δ t) (Set.Ici t₀) t :=
  hx t ht

/-- Every perturbed ODE solution on `[t₀, ∞)` is continuous on `Set.Ici t₀`. -/
theorem IsPerturbedODESol.continuousOn (hx : IsPerturbedODESol f δ t₀ x) :
    ContinuousOn x (Set.Ici t₀) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- Every perturbed ODE solution on `[t₀, ∞)` is continuous on `[t₀, T]` for every `T : ℝ`. -/
theorem IsPerturbedODESol.continuousOn_Icc (hx : IsPerturbedODESol f δ t₀ x) (T : ℝ) :
    ContinuousOn x (Set.Icc t₀ T) :=
  hx.continuousOn.mono Set.Icc_subset_Ici_self

/-- A perturbed ODE solution on `[t₀, ∞)` has right derivative `f (x t) t + δ t` within `Set.Ici t`
at every `t ∈ Set.Ici t₀`. -/
theorem IsPerturbedODESol.hasDerivWithinAt_Ici (hx : IsPerturbedODESol f δ t₀ x)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) : HasDerivWithinAt x (f (x t) t + δ t) (Set.Ici t) t :=
  (hx.hasDerivWithinAt ht).mono (Set.Ici_subset_Ici.mpr ht)

/-- A perturbed ODE solution on `[t₀, ∞)` has derivative `f (x t) t + δ t` within `[t₀, T]` at
every `t ∈ Set.Icc t₀ T`. -/
theorem IsPerturbedODESol.hasDerivWithinAt_Icc (hx : IsPerturbedODESol f δ t₀ x) (T : ℝ)
    {t : ℝ} (ht : t ∈ Set.Icc t₀ T) : HasDerivWithinAt x (f (x t) t + δ t) (Set.Icc t₀ T) t :=
  (hx.hasDerivWithinAt ht.1).mono Set.Icc_subset_Ici_self

/-- At every interior time `t₀ < t`, a perturbed ODE solution on `[t₀, ∞)` has two-sided
derivative `f (x t) t + δ t`. -/
theorem IsPerturbedODESol.hasDerivAt (hx : IsPerturbedODESol f δ t₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (f (x t) t + δ t) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At initial time `t₀ = 0`, `IsPerturbedODESol` coincides with `ODE.IsGlobalODESolutionIci` for
the time-first vector field `fun t u ↦ f u t + δ t` with initial state `x 0`. -/
theorem isPerturbedODESol_iff_isGlobalODESolutionIci (f : E → ℝ → E) (δ : ℝ → E) (x : ℝ → E) :
    IsPerturbedODESol f δ 0 x ↔
      ODE.IsGlobalODESolutionIci (fun t u ↦ f u t + δ t) (x 0) x := by
  rw [ODE.isGlobalODESolutionIci_iff]
  exact ⟨fun hx ↦ ⟨hx.continuousOn, rfl, fun t ht ↦ hx.hasDerivWithinAt ht⟩,
    fun hx t ht ↦ hx.2.2 t ht⟩

/-- A subset `X ⊆ E` is positively invariant from initial time `t₀` for the perturbed system
`x'(t) = f(x(t), t) + δ(t)` if every solution on `[t₀, ∞)` starting in `X` at `t₀` remains in `X`
for all `t ∈ Set.Ici t₀`. -/
def IsPositivelyInvariantFrom (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) (X : Set E) : Prop :=
  ∀ x : ℝ → E, IsPerturbedODESol f δ t₀ x → x t₀ ∈ X → ∀ t ∈ Set.Ici t₀, x t ∈ X

/-- Definitional unfolding of `Papers.arxiv_2206_12945.IsPositivelyInvariantFrom`. -/
theorem isPositivelyInvariantFrom_def (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) (X : Set E) :
    IsPositivelyInvariantFrom f δ t₀ X =
      (∀ x : ℝ → E, IsPerturbedODESol f δ t₀ x → x t₀ ∈ X → ∀ t ∈ Set.Ici t₀, x t ∈ X) := by rfl

@[grind =]
theorem isPositivelyInvariantFrom_iff {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ} {X : Set E} :
    IsPositivelyInvariantFrom f δ t₀ X ↔
      ∀ x : ℝ → E, IsPerturbedODESol f δ t₀ x → x t₀ ∈ X → ∀ t ∈ Set.Ici t₀, x t ∈ X := Iff.rfl

/-- The whole state space `Set.univ` is positively invariant from any initial time `t₀`. -/
@[simp]
theorem isPositivelyInvariantFrom_univ (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) :
    IsPositivelyInvariantFrom f δ t₀ Set.univ :=
  fun _ _ _ _ _ ↦ Set.mem_univ _

end PerturbedSystem

/-! ### 2. Incremental Asymptotic Stability and Global Incremental Stability -/

section IncrementalStabilityDef

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perturbed system `x'(t) = f(x(t), t) + δ(t)` is incrementally asymptotically stable on a
subset `X ⊆ E` from initial time `t₀` if `X` is positively invariant from `t₀` and there exists a
class-$\mathcal{KL}$ comparison function `β` such that
`‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀)` for any two solutions `x`, `xStar` on `[t₀, ∞)`
starting in `X` and all `t ∈ Set.Ici t₀`. -/
def IsIncrementallyAsymptoticallyStableOn (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) (X : Set E) :
    Prop :=
  IsPositivelyInvariantFrom f δ t₀ X ∧
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ x xStar : ℝ → E, IsPerturbedODESol f δ t₀ x → IsPerturbedODESol f δ t₀ xStar →
        x t₀ ∈ X → xStar t₀ ∈ X →
        ∀ t ∈ Set.Ici t₀, ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀)

/-- Definitional unfolding of `Papers.arxiv_2206_12945.IsIncrementallyAsymptoticallyStableOn`. -/
theorem isIncrementallyAsymptoticallyStableOn_def (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ)
    (X : Set E) :
    IsIncrementallyAsymptoticallyStableOn f δ t₀ X =
      (IsPositivelyInvariantFrom f δ t₀ X ∧
        ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
          ∀ x xStar : ℝ → E, IsPerturbedODESol f δ t₀ x → IsPerturbedODESol f δ t₀ xStar →
            x t₀ ∈ X → xStar t₀ ∈ X →
            ∀ t ∈ Set.Ici t₀, ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀)) := by rfl

@[grind =]
theorem isIncrementallyAsymptoticallyStableOn_iff {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ}
    {X : Set E} :
    IsIncrementallyAsymptoticallyStableOn f δ t₀ X ↔
      IsPositivelyInvariantFrom f δ t₀ X ∧
        ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
          ∀ x xStar : ℝ → E, IsPerturbedODESol f δ t₀ x → IsPerturbedODESol f δ t₀ xStar →
            x t₀ ∈ X → xStar t₀ ∈ X →
            ∀ t ∈ Set.Ici t₀, ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) := Iff.rfl

/-- Incremental asymptotic stability on `X` implies positive invariance of `X` from `t₀`. -/
theorem IsIncrementallyAsymptoticallyStableOn.isPositivelyInvariantFrom
    {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ} {X : Set E}
    (h : IsIncrementallyAsymptoticallyStableOn f δ t₀ X) :
    IsPositivelyInvariantFrom f δ t₀ X :=
  h.1

/-- The perturbed system `x'(t) = f(x(t), t) + δ(t)` is globally incrementally stable (GIS) from
initial time `t₀` if it is incrementally asymptotically stable on `Set.univ`. -/
def IsGloballyIncrementallyStable (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) : Prop :=
  IsIncrementallyAsymptoticallyStableOn f δ t₀ Set.univ

/-- Definitional unfolding of `Papers.arxiv_2206_12945.IsGloballyIncrementallyStable`. -/
theorem isGloballyIncrementallyStable_def (f : E → ℝ → E) (δ : ℝ → E) (t₀ : ℝ) :
    IsGloballyIncrementallyStable f δ t₀ =
      IsIncrementallyAsymptoticallyStableOn f δ t₀ Set.univ := by rfl

@[grind =]
theorem isGloballyIncrementallyStable_iff {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ} :
    IsGloballyIncrementallyStable f δ t₀ ↔
      ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
        ∀ x xStar : ℝ → E, IsPerturbedODESol f δ t₀ x → IsPerturbedODESol f δ t₀ xStar →
          ∀ t ∈ Set.Ici t₀, ‖x t - xStar t‖ ≤ β ‖x t₀ - xStar t₀‖ (t - t₀) := by
  rw [isGloballyIncrementallyStable_def, isIncrementallyAsymptoticallyStableOn_iff]
  simp only [isPositivelyInvariantFrom_univ, Set.mem_univ, forall_true_left, true_and]

/-- Incremental asymptotic stability on `X` implies forward uniqueness of solutions starting at the
same initial state in `X`. -/
theorem eqOn_of_isIncrementallyAsymptoticallyStableOn {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ}
    {X : Set E} {x xStar : ℝ → E}
    (h : IsIncrementallyAsymptoticallyStableOn f δ t₀ X)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    (hx₀ : x t₀ ∈ X) (heq : x t₀ = xStar t₀) : Set.EqOn x xStar (Set.Ici t₀) := by
  obtain ⟨_, β, hβ, hbound⟩ := h
  intro t ht
  have hle := hbound x xStar hx hxStar hx₀ (heq ▸ hx₀) t ht
  rw [heq, sub_self, norm_zero, hβ.map_zero_left (sub_nonneg.mpr ht)] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)

/-- Global incremental stability implies forward uniqueness of solutions on `[t₀, ∞)` sharing the
same initial state at `t₀`. -/
theorem eqOn_of_isGloballyIncrementallyStable {f : E → ℝ → E} {δ : ℝ → E} {t₀ : ℝ}
    {x xStar : ℝ → E} (h : IsGloballyIncrementallyStable f δ t₀)
    (hx : IsPerturbedODESol f δ t₀ x) (hxStar : IsPerturbedODESol f δ t₀ xStar)
    (heq : x t₀ = xStar t₀) : Set.EqOn x xStar (Set.Ici t₀) :=
  eqOn_of_isIncrementallyAsymptoticallyStableOn h hx hxStar (Set.mem_univ _) heq

/-- Uniform exponential decay of solution differences with constants `K > 0` and `α₀ > 0` implies
global incremental stability via the class-$\mathcal{KL}$ function
`(r, s) ↦ K * r * Real.exp (-α₀ * s)`. -/
theorem isGloballyIncrementallyStable_of_exp_decay {f : E → ℝ → E} {δ : ℝ → E} {t₀ K α₀ : ℝ}
    (hK : 0 < K) (hα₀ : 0 < α₀)
    (hbound : ∀ x xStar : ℝ → E, IsPerturbedODESol f δ t₀ x → IsPerturbedODESol f δ t₀ xStar →
      ∀ t ∈ Set.Ici t₀,
        ‖x t - xStar t‖ ≤ K * Real.exp (-α₀ * (t - t₀)) * ‖x t₀ - xStar t₀‖) :
    IsGloballyIncrementallyStable f δ t₀ := by
  rw [isGloballyIncrementallyStable_iff]
  refine ⟨fun r s ↦ K * r * Real.exp (-α₀ * s), ODE.isClassKL_mul_exp hK hα₀,
    fun x xStar hx hxStar t ht ↦ ?_⟩
  have h := hbound x xStar hx hxStar t ht
  linarith [show K * Real.exp (-α₀ * (t - t₀)) * ‖x t₀ - xStar t₀‖ =
    K * ‖x t₀ - xStar t₀‖ * Real.exp (-α₀ * (t - t₀)) by ring]

end IncrementalStabilityDef

/-! ### 3. Operator Norm Attainment on the Unit Sphere and Spatial Jacobians -/

section OperatorNormAndJacobians

/-- On a nontrivial finite-dimensional real normed space `E`, the induced operator norm `‖T‖` of a
continuous linear endomorphism `T : E →L[ℝ] E` is attained as the maximum of `‖T x‖` over the unit
sphere `Metric.sphere 0 1`. -/
theorem isGreatest_norm_image_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (T : E →L[ℝ] E) :
    IsGreatest ((fun x : E ↦ ‖T x‖) '' Metric.sphere (0 : E) 1) ‖T‖ := by
  have hupper : ‖T‖ ∈ upperBounds ((fun x : E ↦ ‖T x‖) '' Metric.sphere (0 : E) 1) := by
    rintro _ ⟨x, hx, rfl⟩
    have hx1 : ‖x‖ = 1 := by simpa using hx
    simpa [hx1] using T.le_opNorm x
  refine ⟨?_, hupper⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hne : (Metric.sphere (0 : E) 1).Nonempty :=
    ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩
  obtain ⟨x₀, hx₀, hmax⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMaxOn hne T.continuous.norm.continuousOn
  have hle : ‖T‖ ≤ ‖T x₀‖ := by
    refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun y ↦ ?_
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
      have hu : ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := by
        simp [norm_smul, inv_mul_cancel₀ hy_pos.ne']
      have hTu : ‖T (‖y‖⁻¹ • y)‖ ≤ ‖T x₀‖ := hmax hu
      rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le)] at hTu
      have hmul := mul_le_mul_of_nonneg_left hTu hy_pos.le
      rw [mul_inv_cancel_left₀ hy_pos.ne', mul_comm] at hmul
      exact hmul
  have heq : ‖T x₀‖ = ‖T‖ := le_antisymm (hupper ⟨x₀, hx₀, rfl⟩) hle
  exact ⟨x₀, hx₀, heq⟩

/-- The spatial Fréchet Jacobian `D_x f(y, t) : E →L[ℝ] E` of a time-dependent vector field
`f : E → ℝ → E` at state `y : E` and time `t : ℝ`. -/
noncomputable def spatialJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (y : E) (t : ℝ) : E →L[ℝ] E :=
  fderiv ℝ (fun x ↦ f x t) y

/-- Definitional unfolding of `Papers.arxiv_2206_12945.spatialJacobian`. -/
theorem spatialJacobian_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (y : E) (t : ℝ) :
    spatialJacobian f y t = fderiv ℝ (fun x ↦ f x t) y := by rfl

@[simp, grind =]
theorem spatialJacobian_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ → E) (y : E) (t : ℝ) (v : E) :
    spatialJacobian f y t v = fderiv ℝ (fun x ↦ f x t) y v := by rfl

section CoordinateJacobianDef

variable {n : Type*} [DecidableEq n]

/-- The coordinate Jacobian matrix `J_x f(y, t) : Matrix n n ℝ` of a vector field
`f : (n → ℝ) → ℝ → (n → ℝ)`, whose `(i, j)`-entry is the partial derivative of the `i`-th
component along the `j`-th standard basis vector `Pi.single j 1`. -/
noncomputable def jacobianMatrix (f : (n → ℝ) → ℝ → (n → ℝ)) (y : n → ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1)

/-- Definitional unfolding of `Papers.arxiv_2206_12945.jacobianMatrix`. -/
theorem jacobianMatrix_def (f : (n → ℝ) → ℝ → (n → ℝ)) (y : n → ℝ) (t : ℝ) :
    jacobianMatrix f y t = Matrix.of fun i j ↦ fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1) := by
  rfl

@[simp, grind =]
theorem jacobianMatrix_apply (f : (n → ℝ) → ℝ → (n → ℝ)) (y : n → ℝ) (t : ℝ) (i j : n) :
    jacobianMatrix f y t i j = fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1) := by rfl

end CoordinateJacobianDef

section CoordinateJacobian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If `x ↦ f x t` is differentiable at `y`, then multiplying by `jacobianMatrix f y t` agrees
with applying `spatialJacobian f y t`. -/
theorem jacobianMatrix_mulVec {f : (n → ℝ) → ℝ → (n → ℝ)} {y : n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x t) y) (v : n → ℝ) :
    jacobianMatrix f y t *ᵥ v = spatialJacobian f y t v := by
  ext i
  have hproj : ∀ j : n, fderiv ℝ (fun x ↦ f x t i) y (Pi.single j 1) =
      (fderiv ℝ (fun x ↦ f x t) y (Pi.single j 1)) i := fun j ↦ by
    have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp y
      hf.hasFDerivAt).fderiv
    exact congrArg (fun L : (n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hcomp
  have hv : v = ∑ j : n, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [spatialJacobian_apply, hv, map_sum]
  simp only [Matrix.mulVec, dotProduct, jacobianMatrix_apply, hproj, map_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Bridge between `spatialJacobian` on `WithLp p (n → ℝ)` and `Matrix.toLpCLM p (jacobianMatrix …)`
for a spatially differentiable vector field `f : (n → ℝ) → ℝ → (n → ℝ)`. -/
theorem spatialJacobian_toLp_eq_toLpCLM_jacobianMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : (n → ℝ) → ℝ → (n → ℝ)} {y : n → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ (fun x ↦ f x t) y) :
    spatialJacobian (fun (x : WithLp p (n → ℝ)) s ↦ WithLp.toLp p (f x.ofLp s))
      (WithLp.toLp p y) t = Matrix.toLpCLM p (jacobianMatrix f y t) := by
  let toL : (n → ℝ) →L[ℝ] WithLp p (n → ℝ) :=
    (WithLp.linearEquiv p ℝ (n → ℝ)).symm.toLinearMap.toContinuousLinearMap
  let ofL : WithLp p (n → ℝ) →L[ℝ] (n → ℝ) :=
    (WithLp.linearEquiv p ℝ (n → ℝ)).toLinearMap.toContinuousLinearMap
  have hcomp := (toL.hasFDerivAt.comp y hf.hasFDerivAt).comp (WithLp.toLp p y) ofL.hasFDerivAt
  have hfun : (fun x : WithLp p (n → ℝ) ↦ WithLp.toLp p (f x.ofLp t)) =
      (⇑toL ∘ fun x ↦ f x t) ∘ ⇑ofL := rfl
  rw [spatialJacobian_def, hfun, hcomp.fderiv]
  ext v i
  simp only [ContinuousLinearMap.comp_apply, toL, ofL, LinearMap.coe_toContinuousLinearMap',
    LinearEquiv.coe_coe, WithLp.linearEquiv_apply, WithLp.linearEquiv_symm_apply,
    WithLp.ofLp_toLp, Matrix.toLpCLM_apply]
  rw [jacobianMatrix_mulVec hf, spatialJacobian_apply]
  rfl

/-- Matrix representation of the spatial Fréchet Jacobian of a vector field
`f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)` in the standard basis `PiLp.single p j 1`. -/
noncomputable def lpJacobianMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)) (y : WithLp p (n → ℝ)) (t : ℝ) :
    Matrix n n ℝ :=
  Matrix.of fun i j ↦ (spatialJacobian f y t (PiLp.single p j 1)).ofLp i

/-- Definitional unfolding of `Papers.arxiv_2206_12945.lpJacobianMatrix`. -/
theorem lpJacobianMatrix_def (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)) (y : WithLp p (n → ℝ)) (t : ℝ) :
    lpJacobianMatrix p f y t =
      Matrix.of fun i j ↦ (spatialJacobian f y t (PiLp.single p j 1)).ofLp i := by rfl

@[simp, grind =]
theorem lpJacobianMatrix_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)) (y : WithLp p (n → ℝ)) (t : ℝ) (i j : n) :
    lpJacobianMatrix p f y t i j = (spatialJacobian f y t (PiLp.single p j 1)).ofLp i := by rfl

/-- Unconditional matrix-operator identity: `Matrix.toLpCLM p (lpJacobianMatrix p f y t)` recovers
`spatialJacobian f y t` on `WithLp p (n → ℝ)`. -/
theorem toLpCLM_lpJacobianMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)) (y : WithLp p (n → ℝ)) (t : ℝ) :
    Matrix.toLpCLM p (lpJacobianMatrix p f y t) = spatialJacobian f y t := by
  ext v i
  have hv : v = ∑ j : n, v.ofLp j • PiLp.single p j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp only [Matrix.toLpCLM_apply, Matrix.mulVec, dotProduct, lpJacobianMatrix_apply, map_smul,
    WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The matrix $p$-logarithmic norm of `lpJacobianMatrix p f y t` coincides with the operator
logarithmic norm of `spatialJacobian f y t`. -/
theorem lpLogNorm_lpJacobianMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : WithLp p (n → ℝ) → ℝ → WithLp p (n → ℝ)) (y : WithLp p (n → ℝ)) (t : ℝ) :
    Matrix.lpLogNorm p (lpJacobianMatrix p f y t) = (spatialJacobian f y t).logNorm := by
  rw [Matrix.lpLogNorm_def, toLpCLM_lpJacobianMatrix]

end CoordinateJacobian

end OperatorNormAndJacobians

/-! ### 4. Integral Mean-Value Identities for Spatial Jacobians -/

section IntegralMeanValue

/-- **Integral mean-value identity on a Banach space**: for a continuously spatially differentiable
vector field `f : E → ℝ → E` at fixed time `t`, integrating `spatialJacobian f` along the segment
from `xStar` to `x` and applying it to `x - xStar` yields `f x t - f xStar t`. -/
theorem integral_spatialJacobian_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ → E} {t : ℝ} (hf : ContDiff ℝ 1 (fun x ↦ f x t))
    (x xStar : E) :
    (∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t) (x - xStar) =
      f x t - f xStar t := by
  have hcont_J : Continuous (fun ξ : ℝ ↦ spatialJacobian f (xStar + ξ • (x - xStar)) t) :=
    (hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hint_J : IntervalIntegrable (fun ξ : ℝ ↦ spatialJacobian f (xStar + ξ • (x - xStar)) t)
      volume 0 1 := hcont_J.intervalIntegrable 0 1
  have hcomm := (ContinuousLinearMap.apply ℝ E (x - xStar)).intervalIntegral_comp_comm hint_J
  change ∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t (x - xStar) =
    (∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t) (x - xStar) at hcomm
  rw [← hcomm]
  have hderiv : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (xStar + s • (x - xStar)) t)
        (spatialJacobian f (xStar + ξ • (x - xStar)) t (x - xStar)) ξ := fun ξ _ ↦ by
    have hseg : HasDerivAt (fun s : ℝ ↦ xStar + s • (x - xStar)) (x - xStar) ξ := by
      simpa using ((hasDerivAt_id ξ).smul_const (x - xStar)).const_add xStar
    exact (hf.differentiable one_ne_zero (xStar + ξ • (x - xStar))).hasFDerivAt.comp_hasDerivAt ξ
      hseg
  have hint_v : IntervalIntegrable
      (fun ξ : ℝ ↦ spatialJacobian f (xStar + ξ • (x - xStar)) t (x - xStar)) volume 0 1 :=
    ((ContinuousLinearMap.apply ℝ E (x - xStar)).continuous.comp hcont_J).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_v
  simpa using hftc

/-- Symmetric form of the integral mean-value identity on a real Banach space:
`f x t - f xStar t = (∫ ξ in 0..1, spatialJacobian f (xStar + ξ • (x - xStar)) t) (x - xStar)`. -/
theorem sub_eq_integral_spatialJacobian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ → E} {t : ℝ} (hf : ContDiff ℝ 1 (fun x ↦ f x t))
    (x xStar : E) :
    f x t - f xStar t =
      (∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t) (x - xStar) :=
  (integral_spatialJacobian_sub hf x xStar).symm

/-- **Integral mean-value identity from the origin**: for a continuously spatially differentiable
vector field `f : E → ℝ → E` at fixed time `t`,
`(∫ ξ in 0..1, spatialJacobian f (ξ • x) t) x = f x t - f 0 t`. -/
theorem integral_spatialJacobian_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ → E} {t : ℝ} (hf : ContDiff ℝ 1 (fun x ↦ f x t)) (x : E) :
    (∫ ξ in (0 : ℝ)..1, spatialJacobian f (ξ • x) t) x = f x t - f 0 t := by
  simpa using integral_spatialJacobian_sub hf x 0

section CoordinateIntegralMeanValue

open scoped Matrix.Norms.Elementwise

/-- **Coordinate matrix integral mean-value identity**: for a continuously spatially differentiable
vector field `f : (n → ℝ) → ℝ → (n → ℝ)` at fixed time `t`,
`(∫ ξ in 0..1, jacobianMatrix f (xStar + ξ • (x - xStar)) t) *ᵥ (x - xStar) = f x t - f xStar t`.
-/
theorem integral_jacobianMatrix_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {f : (n → ℝ) → ℝ → (n → ℝ)} {t : ℝ} (hf : ContDiff ℝ 1 (fun x ↦ f x t)) (x xStar : n → ℝ) :
    (∫ ξ in (0 : ℝ)..1, jacobianMatrix f (xStar + ξ • (x - xStar)) t) *ᵥ (x - xStar) =
      f x t - f xStar t := by
  have hcont_J : Continuous (fun y : n → ℝ ↦ jacobianMatrix f y t) := by
    refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
    have hEq : (fun y : n → ℝ ↦ jacobianMatrix f y t i j) =
        fun y : n → ℝ ↦ (fderiv ℝ (fun u ↦ f u t) y (Pi.single j 1)) i := by
      ext y
      have hcomp := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) i).hasFDerivAt.comp y
        (hf.differentiable one_ne_zero y).hasFDerivAt).fderiv
      exact congrArg (fun L : (n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single j 1)) hcomp
    rw [hEq]
    exact (continuous_apply i).comp
      ((ContinuousLinearMap.apply ℝ (n → ℝ) (Pi.single j 1)).continuous.comp
        (hf.continuous_fderiv one_ne_zero))
  have hcont_seg : Continuous (fun ξ : ℝ ↦ jacobianMatrix f (xStar + ξ • (x - xStar)) t) :=
    hcont_J.comp (continuous_const.add (continuous_id.smul continuous_const))
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M *ᵥ (x - xStar)
        map_add' := fun A B ↦ Matrix.add_mulVec A B (x - xStar)
        map_smul' := fun c A ↦ Matrix.smul_mulVec c A (x - xStar) }
  have hcomm := L.intervalIntegral_comp_comm (hcont_seg.intervalIntegrable (μ := volume) 0 1)
  change ∫ ξ in (0 : ℝ)..1, jacobianMatrix f (xStar + ξ • (x - xStar)) t *ᵥ (x - xStar) =
    (∫ ξ in (0 : ℝ)..1, jacobianMatrix f (xStar + ξ • (x - xStar)) t) *ᵥ (x - xStar) at hcomm
  rw [← hcomm]
  have hcongr : ∀ ξ : ℝ,
      jacobianMatrix f (xStar + ξ • (x - xStar)) t *ᵥ (x - xStar) =
        spatialJacobian f (xStar + ξ • (x - xStar)) t (x - xStar) := fun ξ ↦
    jacobianMatrix_mulVec (hf.differentiable one_ne_zero _) (x - xStar)
  simp_rw [hcongr]
  have hcont_op : Continuous (fun ξ : ℝ ↦ spatialJacobian f (xStar + ξ • (x - xStar)) t) :=
    (hf.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hint_op : IntervalIntegrable
      (fun ξ : ℝ ↦ spatialJacobian f (xStar + ξ • (x - xStar)) t) volume 0 1 :=
    hcont_op.intervalIntegrable 0 1
  have hcomm2 := (ContinuousLinearMap.apply ℝ (n → ℝ) (x - xStar)).intervalIntegral_comp_comm
    hint_op
  change ∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t (x - xStar) =
    (∫ ξ in (0 : ℝ)..1, spatialJacobian f (xStar + ξ • (x - xStar)) t) (x - xStar) at hcomm2
  rw [hcomm2]
  exact integral_spatialJacobian_sub hf x xStar

/-- **Coordinate matrix integral mean-value identity from the origin**: for a continuously
spatially differentiable vector field `f : (n → ℝ) → ℝ → (n → ℝ)` at fixed time `t`,
`(∫ ξ in 0..1, jacobianMatrix f (ξ • x) t) *ᵥ x = f x t - f 0 t`. -/
theorem integral_jacobianMatrix_mulVec_zero {n : Type*} [Fintype n] [DecidableEq n]
    {f : (n → ℝ) → ℝ → (n → ℝ)} {t : ℝ} (hf : ContDiff ℝ 1 (fun x ↦ f x t)) (x : n → ℝ) :
    (∫ ξ in (0 : ℝ)..1, jacobianMatrix f (ξ • x) t) *ᵥ x = f x t - f 0 t := by
  simpa using integral_jacobianMatrix_mulVec hf x 0

end CoordinateIntegralMeanValue

end IntegralMeanValue

/-! ### 5. Weighted $P$-Logarithmic Norm, Spectral Formula, and Rayleigh Quotient -/

private lemma nontrivial_withLp_local {n : Type*} [Nonempty n] (p : ℝ≥0∞) :
    Nontrivial (WithLp p (n → ℝ)) := by
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨0, WithLp.toLp p (fun _ ↦ 1), fun h ↦
    zero_ne_one (congrArg (fun x : WithLp p (n → ℝ) ↦ x.ofLp i₀) h)⟩

section WeightedLogNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma sqrt_spec {P : Matrix n n ℝ} (hP : P.PosDef) :
    (CFC.sqrt P)ᵀ * CFC.sqrt P = P ∧ IsUnit (CFC.sqrt P).det ∧
      CFC.sqrt P * (CFC.sqrt P)⁻¹ = 1 := by
  have hH : (CFC.sqrt P).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hT : (CFC.sqrt P)ᵀ = CFC.sqrt P := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hH
  have hmul : (CFC.sqrt P)ᵀ * CFC.sqrt P = P := by
    rw [hT, CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg]
  have hdet : IsUnit (CFC.sqrt P).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (hP.isUnit_of_eq_transpose_mul_self hmul.symm)
  exact ⟨hmul, hdet, Matrix.mul_nonsing_inv _ hdet⟩

/-- The **weighted $P$-logarithmic norm** $\mu_P[A]$ of a real square matrix `A : Matrix n n ℝ`
with respect to a weight matrix `P : Matrix n n ℝ`, defined as the right-hand limit at `0` of the
difference quotient `(Matrix.qOpNorm P (1 + θ • A) - 1) / θ`. -/
noncomputable def weightedLogNorm (P A : Matrix n n ℝ) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (fun θ ↦ (Matrix.qOpNorm P (1 + θ • A) - 1) / θ)

/-- Definitional unfolding of `Papers.arxiv_2206_12945.weightedLogNorm`. -/
theorem weightedLogNorm_def (P A : Matrix n n ℝ) :
    weightedLogNorm P A =
      limUnder (𝓝[>] (0 : ℝ)) (fun θ ↦ (Matrix.qOpNorm P (1 + θ • A) - 1) / θ) := by rfl

/-- Symmetric square-root vector norm identity: for `P.PosDef`,
`Matrix.qNorm P x = ‖Matrix.toLpCLM 2 (CFC.sqrt P) (WithLp.toLp 2 x)‖`. -/
theorem qNorm_eq_norm_toLpCLM_sqrt {P : Matrix n n ℝ} (hP : P.PosDef) (x : n → ℝ) :
    Matrix.qNorm P x = ‖Matrix.toLpCLM 2 (CFC.sqrt P) (WithLp.toLp 2 x)‖ := by
  rw [Matrix.qNorm_eq_weightedNorm,
    Matrix.weightedNorm_eq_norm_toEuclideanLin (sqrt_spec hP).1]
  congr 1
  ext i
  simp [Matrix.toLpCLM_apply]

/-- Symmetric square-root operator norm identity: for `P.PosDef`,
`Matrix.qOpNorm P A = ‖Matrix.toLpCLM 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹)‖`. -/
theorem qOpNorm_eq_norm_toLpCLM_sqrtConj {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) :
    Matrix.qOpNorm P A = ‖Matrix.toLpCLM 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹)‖ := by
  set P₀ : Matrix n n ℝ := CFC.sqrt P
  have hdet : IsUnit P₀.det := (sqrt_spec hP).2.1
  have hmul : (P₀ * A * P₀⁻¹) * P₀ = P₀ * A := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P₀ hdet, Matrix.mul_one]
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNorm_le_of_forall_le (norm_nonneg _) fun x ↦ ?_
    rw [qNorm_eq_norm_toLpCLM_sqrt hP, qNorm_eq_norm_toLpCLM_sqrt hP]
    have hact : Matrix.toLpCLM 2 P₀ (WithLp.toLp 2 (A *ᵥ x)) =
        Matrix.toLpCLM 2 (P₀ * A * P₀⁻¹) (Matrix.toLpCLM 2 P₀ (WithLp.toLp 2 x)) := by
      ext i
      simp only [Matrix.toLpCLM_apply, Matrix.mulVec_mulVec, hmul]
    rw [hact]
    exact (Matrix.toLpCLM 2 (P₀ * A * P₀⁻¹)).le_opNorm _
  · refine ContinuousLinearMap.opNorm_le_bound _ (Matrix.qOpNorm_nonneg P A) fun y ↦ ?_
    let x : n → ℝ := P₀⁻¹ *ᵥ y.ofLp
    have hPx : Matrix.toLpCLM 2 P₀ (WithLp.toLp 2 x) = y := by
      ext i
      simp only [x, Matrix.toLpCLM_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P₀ hdet,
        Matrix.one_mulVec]
    have hPAx : Matrix.toLpCLM 2 (P₀ * A * P₀⁻¹) y =
        Matrix.toLpCLM 2 P₀ (WithLp.toLp 2 (A *ᵥ x)) := by
      ext i
      simp only [x, Matrix.toLpCLM_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [hPAx, ← qNorm_eq_norm_toLpCLM_sqrt hP, ← hPx, ← qNorm_eq_norm_toLpCLM_sqrt hP]
    exact Matrix.qNorm_mulVec_le_qOpNorm hP A x

private lemma tendsto_weightedLogNorm_aux [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    Tendsto (fun θ : ℝ ↦ (Matrix.qOpNorm P (1 + θ • A) - 1) / θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (Matrix.lpLogNorm 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹))) := by
  have : Nontrivial (EuclideanSpace ℝ n) := nontrivial_withLp_local 2
  set P₀ : Matrix n n ℝ := CFC.sqrt P
  have hdet : IsUnit P₀.det := (sqrt_spec hP).2.1
  have hfun : (fun θ : ℝ ↦ (Matrix.qOpNorm P (1 + θ • A) - 1) / θ) =
      fun θ : ℝ ↦ (‖(1 : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n) +
        θ • Matrix.toLpCLM 2 (P₀ * A * P₀⁻¹)‖ - 1) / θ := by
    ext θ
    rw [qOpNorm_eq_norm_toLpCLM_sqrtConj hP]
    have hconj : P₀ * (1 + θ • A) * P₀⁻¹ = 1 + θ • (P₀ * A * P₀⁻¹) := by
      rw [mul_add, Matrix.mul_one, add_mul, Matrix.mul_nonsing_inv P₀ hdet,
        Matrix.mul_smul, Matrix.smul_mul]
    rw [hconj, Matrix.toLpCLM_add, Matrix.toLpCLM_one, Matrix.toLpCLM_smul]
  rw [hfun, Matrix.lpLogNorm_def]
  exact ContinuousLinearMap.tendsto_div_norm_one_add_smul_sub_one_nhdsGT _

/-- **Similarity reduction of the weighted $P$-logarithmic norm**: on a nonempty finite index type
with `P.PosDef`, `weightedLogNorm P A = Matrix.lpLogNorm 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹)`. -/
theorem weightedLogNorm_eq_lpLogNorm_two_sqrtConj [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    weightedLogNorm P A = Matrix.lpLogNorm 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹) := by
  rw [weightedLogNorm_def]
  exact (tendsto_weightedLogNorm_aux hP A).limUnder_eq

/-- Existence of the defining right-hand limit for `weightedLogNorm P A` when `P.PosDef`. -/
theorem tendsto_weightedLogNorm [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) :
    Tendsto (fun θ : ℝ ↦ (Matrix.qOpNorm P (1 + θ • A) - 1) / θ)
      (𝓝[>] (0 : ℝ)) (𝓝 (weightedLogNorm P A)) := by
  rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP]
  exact tendsto_weightedLogNorm_aux hP A

/-- **Weighted spectral formula**: for `P.PosDef` on a nonempty finite index type,
`weightedLogNorm P A = (1 / 2) * λ_max(Â + Âᵀ)` where `Â = CFC.sqrt P * A * (CFC.sqrt P)⁻¹`. -/
theorem weightedLogNorm_eq_half_maxEigenvalue_sqrtConj [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (A : Matrix n n ℝ) :
    weightedLogNorm P A =
      (1 / 2 : ℝ) *
        (Matrix.isHermitian_add_transpose (CFC.sqrt P * A * (CFC.sqrt P)⁻¹)).maxEigenvalue := by
  rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, Matrix.lpLogNorm_two_eq_half_maxEigenvalue]

/-- At `P = 1`, `weightedLogNorm 1 A` coincides with the Euclidean logarithmic norm
`Matrix.lpLogNorm 2 A`. -/
theorem weightedLogNorm_one_eq_lpLogNorm_two [Nonempty n] (A : Matrix n n ℝ) :
    weightedLogNorm (1 : Matrix n n ℝ) A = Matrix.lpLogNorm 2 A := by
  rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj Matrix.PosDef.one, CFC.sqrt_one, inv_one,
    Matrix.one_mul, Matrix.mul_one]

/-- **Euclidean spectral formula**: at `P = 1` on a nonempty finite index type,
`weightedLogNorm 1 A = (1 / 2) * λ_max(A + Aᵀ)`. -/
theorem weightedLogNorm_one_eq_half_maxEigenvalue [Nonempty n] (A : Matrix n n ℝ) :
    weightedLogNorm (1 : Matrix n n ℝ) A =
      (1 / 2 : ℝ) * (Matrix.isHermitian_add_transpose A).maxEigenvalue := by
  rw [weightedLogNorm_one_eq_lpLogNorm_two, Matrix.lpLogNorm_two_eq_half_maxEigenvalue]

/-- Subadditivity of `weightedLogNorm P` for `P.PosDef`. -/
theorem weightedLogNorm_add_le [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (A B : Matrix n n ℝ) :
    weightedLogNorm P (A + B) ≤ weightedLogNorm P A + weightedLogNorm P B := by
  rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP,
    weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, mul_add, add_mul]
  exact Matrix.lpLogNorm_add_le 2 _ _

/-- Positive homogeneity of `weightedLogNorm P` for `P.PosDef`. -/
theorem weightedLogNorm_smul_of_nonneg [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {c : ℝ} (hc : 0 ≤ c) (A : Matrix n n ℝ) :
    weightedLogNorm P (c • A) = c * weightedLogNorm P A := by
  rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP,
    Matrix.mul_smul, Matrix.smul_mul]
  exact Matrix.lpLogNorm_smul_of_nonneg 2 hc _

/-- Convexity of `weightedLogNorm P` for `P.PosDef`: for every `c ∈ [0, 1]`,
`weightedLogNorm P (c • A + (1 - c) • B) ≤ c * weightedLogNorm P A + (1 - c) * weightedLogNorm P B`.
-/
theorem weightedLogNorm_convex_combo_le [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) (A B : Matrix n n ℝ) :
    weightedLogNorm P (c • A + (1 - c) • B) ≤
      c * weightedLogNorm P A + (1 - c) * weightedLogNorm P B := by
  refine (weightedLogNorm_add_le hP (c • A) ((1 - c) • B)).trans_eq ?_
  rw [weightedLogNorm_smul_of_nonneg hP hc.1,
    weightedLogNorm_smul_of_nonneg hP (sub_nonneg.mpr hc.2)]

/-- Lipschitz estimate for `weightedLogNorm P` with respect to `Matrix.qOpNorm P`:
`|weightedLogNorm P A - weightedLogNorm P B| ≤ Matrix.qOpNorm P (A - B)`. -/
theorem abs_weightedLogNorm_sub_le [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    (A B : Matrix n n ℝ) :
    |weightedLogNorm P A - weightedLogNorm P B| ≤ Matrix.qOpNorm P (A - B) := by
  rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP,
    qOpNorm_eq_norm_toLpCLM_sqrtConj hP, mul_sub, sub_mul]
  exact Matrix.abs_lpLogNorm_sub_le 2 _ _

/-- Continuity of `A ↦ weightedLogNorm P A` on `Matrix n n ℝ` for `P.PosDef`. -/
theorem continuous_weightedLogNorm [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef) :
    Continuous (weightedLogNorm P : Matrix n n ℝ → ℝ) := by
  have hfun : (weightedLogNorm P : Matrix n n ℝ → ℝ) =
      fun A ↦ Matrix.lpLogNorm 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹) :=
    funext (weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP)
  rw [hfun]
  exact (Matrix.continuous_lpLogNorm 2).comp
    ((continuous_const.mul continuous_id).mul continuous_const)

private lemma inner_toLpCLM_sqrtConj {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ)
    (x : n → ℝ) :
    ⟪WithLp.toLp 2 (CFC.sqrt P *ᵥ x),
      Matrix.toLpCLM 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹)
        (WithLp.toLp 2 (CFC.sqrt P *ᵥ x))⟫_ℝ = Matrix.qInner P (A *ᵥ x) x := by
  set P₀ : Matrix n n ℝ := CFC.sqrt P
  have hdet : IsUnit P₀.det := (sqrt_spec hP).2.1
  have hPsymm : P.IsSymm := by
    change Pᵀ = P
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have hmul : (P₀ * A * P₀⁻¹) * P₀ = P₀ * A := by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P₀ hdet, Matrix.mul_one]
  rw [Matrix.toLpCLM_apply, PiLp.inner_apply, Matrix.mulVec_mulVec, hmul,
    Matrix.qInner_symm hPsymm, Matrix.qInner_def, ← (sqrt_spec hP).1]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec_mulVec]
  have hdot : dotProduct (P₀ *ᵥ x) (P₀ *ᵥ (A *ᵥ x)) =
      dotProduct x (P₀ᵀ *ᵥ (P₀ *ᵥ (A *ᵥ x))) := by
    symm
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simpa only [dotProduct, Matrix.mulVec_mulVec, Matrix.mul_assoc, mul_comm, P₀] using hdot

omit [DecidableEq n] in
private lemma dotProduct_symmQuad_eq_two_mul_qInner {P : Matrix n n ℝ} (hP : P.PosDef)
    (A : Matrix n n ℝ) (x : n → ℝ) :
    dotProduct x ((P * A + Aᵀ * P) *ᵥ x) = 2 * Matrix.qInner P (A *ᵥ x) x := by
  have hPsymm : P.IsSymm := by
    change Pᵀ = P
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.isHermitian
  have h1 : dotProduct x ((P * A) *ᵥ x) = Matrix.qInner P (A *ᵥ x) x := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.qInner_def, Matrix.qInner_symm hPsymm]
  have h2 : dotProduct x ((Aᵀ * P) *ᵥ x) = Matrix.qInner P (A *ᵥ x) x := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      ← Matrix.qInner_def]
  rw [Matrix.add_mulVec, dotProduct_add, h1, h2]
  ring

/-- Pointwise quadratic upper bound for the weighted $P$-logarithmic norm:
`Matrix.qInner P (A *ᵥ x) x ≤ weightedLogNorm P A * Matrix.qNormSq P x`. -/
theorem qInner_mulVec_le_weightedLogNorm_mul_qNormSq [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (A : Matrix n n ℝ) (x : n → ℝ) :
    Matrix.qInner P (A *ᵥ x) x ≤ weightedLogNorm P A * Matrix.qNormSq P x := by
  rw [← inner_toLpCLM_sqrtConj hP A x, weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP,
    Matrix.lpLogNorm_def, ← Matrix.qNorm_sq hP.posSemidef, qNorm_eq_norm_toLpCLM_sqrt hP]
  simpa only [Matrix.toLpCLM_apply] using
    ContinuousLinearMap.inner_le_logNorm_mul_norm_sq
      (Matrix.toLpCLM 2 (CFC.sqrt P * A * (CFC.sqrt P)⁻¹)) (WithLp.toLp 2 (CFC.sqrt P *ᵥ x))

/-- Symmetrized quadratic-form upper bound for `weightedLogNorm P A`:
`dotProduct x ((P * A + Aᵀ * P) *ᵥ x) ≤ 2 * weightedLogNorm P A * Matrix.qNormSq P x`. -/
theorem dotProduct_symm_mulVec_le_two_mul_weightedLogNorm_mul_qNormSq [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) (A : Matrix n n ℝ) (x : n → ℝ) :
    dotProduct x ((P * A + Aᵀ * P) *ᵥ x) ≤ 2 * weightedLogNorm P A * Matrix.qNormSq P x := by
  rw [dotProduct_symmQuad_eq_two_mul_qInner hP A x, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (qInner_mulVec_le_weightedLogNorm_mul_qNormSq hP A x) (by norm_num)

/-- **Weighted Rayleigh quotient maximum formula**: for `P.PosDef` on a nonempty finite index type,
`weightedLogNorm P A` is the maximum of `Matrix.qInner P (A *ᵥ x) x / Matrix.qNormSq P x` over all
nonzero vectors `x : n → ℝ`. -/
theorem isGreatest_qInner_div_qNormSq_weightedLogNorm [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (A : Matrix n n ℝ) :
    IsGreatest
      {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ r = Matrix.qInner P (A *ᵥ x) x / Matrix.qNormSq P x}
      (weightedLogNorm P A) := by
  set P₀ : Matrix n n ℝ := CFC.sqrt P
  set Ahat : Matrix n n ℝ := P₀ * A * P₀⁻¹
  have hdet : IsUnit P₀.det := (sqrt_spec hP).2.1
  refine ⟨?_, ?_⟩
  · set hH := Matrix.isHermitian_add_transpose Ahat
    obtain ⟨j, hj⟩ := hH.isGreatest_range_eigenvalues_maxEigenvalue.1
    let u : EuclideanSpace ℝ n := hH.eigenvectorBasis j
    have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.norm_eq_one j
    have hAu : (Ahat + Ahatᵀ).toEuclideanLin u = hH.maxEigenvalue • u := by
      have hv := hH.mulVec_eigenvectorBasis j
      rw [hj] at hv
      exact congrArg (WithLp.toLp 2) hv
    have hu_val : ⟪u, Matrix.toLpCLM 2 Ahat u⟫_ℝ = weightedLogNorm P A := by
      have hclm : Matrix.toLpCLM 2 Ahat u = Ahat.toEuclideanLin u := by
        ext i
        simp [Matrix.toLpCLM_apply]
      have hT : ⟪u, Ahatᵀ.toEuclideanLin u⟫_ℝ = ⟪u, Ahat.toEuclideanLin u⟫_ℝ := by
        rw [← Matrix.conjTranspose_eq_transpose_of_trivial Ahat,
          Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          real_inner_comm]
      have hquad : ⟪u, Matrix.toLpCLM 2 Ahat u⟫_ℝ =
          (1 / 2 : ℝ) * ⟪u, (Ahat + Ahatᵀ).toEuclideanLin u⟫_ℝ := by
        have hadd : (Ahat + Ahatᵀ).toEuclideanLin u =
            Ahat.toEuclideanLin u + Ahatᵀ.toEuclideanLin u := by simp [map_add]
        rw [hclm, hadd, inner_add_right, hT]
        ring
      rw [hquad, hAu, real_inner_smul_right, inner_self_eq_norm_sq_to_K, hu_norm,
        weightedLogNorm_eq_half_maxEigenvalue_sqrtConj hP]
      simp [Ahat, P₀]
    let x₀ : n → ℝ := P₀⁻¹ *ᵥ u.ofLp
    have hPx₀ : WithLp.toLp 2 (P₀ *ᵥ x₀) = u := by
      ext i
      simp only [x₀, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv P₀ hdet, Matrix.one_mulVec]
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      have hu0 : u = 0 := by
        rw [← hPx₀, h0, Matrix.mulVec_zero]
        rfl
      rw [hu0, norm_zero] at hu_norm
      exact zero_ne_one hu_norm
    have hx₀_norm : Matrix.qNormSq P x₀ = 1 := by
      rw [← Matrix.qNorm_sq hP.posSemidef, qNorm_eq_norm_toLpCLM_sqrt hP,
        Matrix.toLpCLM_apply, WithLp.ofLp_toLp]
      change ‖WithLp.toLp 2 (P₀ *ᵥ x₀)‖ ^ 2 = 1
      rw [hPx₀, hu_norm, one_pow]
    refine ⟨x₀, hx₀_ne, ?_⟩
    rw [hx₀_norm, div_one, ← inner_toLpCLM_sqrtConj hP A x₀]
    change weightedLogNorm P A = ⟪WithLp.toLp 2 (P₀ *ᵥ x₀),
      Matrix.toLpCLM 2 Ahat (WithLp.toLp 2 (P₀ *ᵥ x₀))⟫_ℝ
    rw [hPx₀, hu_val]
  · rintro r ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (Matrix.qNormSq_pos hP hx)).mpr
      (qInner_mulVec_le_weightedLogNorm_mul_qNormSq hP A x)

/-- **Symmetrized weighted Rayleigh quotient maximum formula**: for `P.PosDef` on a nonempty finite
index type, `weightedLogNorm P A` is the maximum of
`dotProduct x ((P * A + Aᵀ * P) *ᵥ x) / (2 * Matrix.qNormSq P x)` over all nonzero `x : n → ℝ`. -/
theorem isGreatest_symmQuad_div_two_qNormSq_weightedLogNorm [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (A : Matrix n n ℝ) :
    IsGreatest
      {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
        r = dotProduct x ((P * A + Aᵀ * P) *ᵥ x) / (2 * Matrix.qNormSq P x)}
      (weightedLogNorm P A) := by
  have hset :
      {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧
        r = dotProduct x ((P * A + Aᵀ * P) *ᵥ x) / (2 * Matrix.qNormSq P x)} =
      {r : ℝ | ∃ x : n → ℝ, x ≠ 0 ∧ r = Matrix.qInner P (A *ᵥ x) x / Matrix.qNormSq P x} := by
    ext r
    simp only [Set.mem_ofPred_eq]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    rw [dotProduct_symmQuad_eq_two_mul_qInner hP A x,
      mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hset]
  exact isGreatest_qInner_div_qNormSq_weightedLogNorm hP A

/-- Quadratic-form characterization of upper bounds on `weightedLogNorm P A`: for `P.PosDef` on a
nonempty finite index type and any `c : ℝ`, `weightedLogNorm P A ≤ c` if and only if
`dotProduct x ((P * A + Aᵀ * P) *ᵥ x) ≤ 2 * c * Matrix.qNormSq P x` for every `x : n → ℝ`. -/
theorem weightedLogNorm_le_iff_forall_symmQuad_le [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosDef) (A : Matrix n n ℝ) (c : ℝ) :
    weightedLogNorm P A ≤ c ↔
      ∀ x : n → ℝ, dotProduct x ((P * A + Aᵀ * P) *ᵥ x) ≤ 2 * c * Matrix.qNormSq P x := by
  constructor
  · intro hle x
    refine (dotProduct_symm_mulVec_le_two_mul_weightedLogNorm_mul_qNormSq hP A x).trans ?_
    have hnn : 0 ≤ Matrix.qNormSq P x := Matrix.qNormSq_nonneg hP.posSemidef x
    nlinarith
  · intro hall
    obtain ⟨x₀, hx₀, hval⟩ := (isGreatest_symmQuad_div_two_qNormSq_weightedLogNorm hP A).1
    rw [hval]
    have hpos : 0 < 2 * Matrix.qNormSq P x₀ := by linarith [Matrix.qNormSq_pos hP hx₀]
    rw [div_le_iff₀ hpos]
    linarith [hall x₀]

end WeightedLogNorm

/-! ### 6. Fundamental Matrix Solutions and Linear Time-Varying Logarithmic-Norm Bounds -/

section LinearTimeVaryingBounds

/-- If `A : ℝ → E →L[ℝ] E` is continuous on `[t₀, ∞)`, then `s ↦ (A s).logNorm` is continuous on
`[t₀, ∞)`. -/
theorem continuousOn_logNorm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {t₀ : ℝ} (hA : ContinuousOn A (Set.Ici t₀)) :
    ContinuousOn (fun s ↦ (A s).logNorm) (Set.Ici t₀) :=
  ContinuousLinearMap.continuous_logNorm.comp_continuousOn hA

private lemma aestronglyMeasurable_and_integrableOn_norm_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : ℝ → E →L[ℝ] E} {t₀ τ t : ℝ}
    (hA : ContinuousOn A (Set.Ici t₀)) (hτ : t₀ ≤ τ) :
    AEStronglyMeasurable A (volume.restrict (Set.Icc τ t)) ∧
      IntegrableOn (fun s ↦ ‖A s‖) (Set.Icc τ t) := by
  have hsub : Set.Icc τ t ⊆ Set.Ici t₀ := fun s hs ↦ hτ.trans hs.1
  have hcont : ContinuousOn A (Set.Icc τ t) := hA.mono hsub
  exact ⟨hcont.aestronglyMeasurable measurableSet_Icc, hcont.norm.integrableOn_Icc⟩

/-- **Two-sided transition-operator logarithmic-norm bounds on `[t₀, ∞)`**: for a continuous
operator family `A : ℝ → E →L[ℝ] E` on `Set.Ici t₀` over a nontrivial real Banach space `E` and
any `t₀ ≤ τ ≤ t`, the operator norm of `ODE.l1LinearPropagator A t τ` is sandwiched between
`Real.exp (-∫ s in τ..t, (-A s).logNorm)` and `Real.exp (∫ s in τ..t, (A s).logNorm)`. -/
theorem propagator_norm_bounds_of_continuousOn {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E] {A : ℝ → E →L[ℝ] E} {t₀ τ t : ℝ}
    (hA : ContinuousOn A (Set.Ici t₀)) (hτ : t₀ ≤ τ) (hτt : τ ≤ t) :
    Real.exp (-∫ s in τ..t, (-A s).logNorm) ≤ ‖ODE.l1LinearPropagator A t τ‖ ∧
      ‖ODE.l1LinearPropagator A t τ‖ ≤ Real.exp (∫ s in τ..t, (A s).logNorm) := by
  obtain ⟨hmeas, hint⟩ := aestronglyMeasurable_and_integrableOn_norm_Icc hA hτ
  exact ODE.norm_l1LinearPropagator_bounds hτt hmeas hint

section FundamentalMatrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix-valued curve `Φ : ℝ → Matrix n n ℝ` is a fundamental matrix solution on `[t₀, ∞)` for
the linear time-varying system `x'(t) = A(t) x(t)` if at every `t ∈ Set.Ici t₀`, `Φ` has
derivative `A t * Φ t` within `Set.Ici t₀` and `Φ t` is invertible (`IsUnit (Φ t)`). -/
def IsFundamentalMatrixSol (A Φ : ℝ → Matrix n n ℝ) (t₀ : ℝ) : Prop :=
  (∀ t ∈ Set.Ici t₀, HasDerivWithinAt Φ (A t * Φ t) (Set.Ici t₀) t) ∧
    ∀ t ∈ Set.Ici t₀, IsUnit (Φ t)

/-- Definitional unfolding of `Papers.arxiv_2206_12945.IsFundamentalMatrixSol`. -/
theorem isFundamentalMatrixSol_def (A Φ : ℝ → Matrix n n ℝ) (t₀ : ℝ) :
    IsFundamentalMatrixSol A Φ t₀ =
      ((∀ t ∈ Set.Ici t₀, HasDerivWithinAt Φ (A t * Φ t) (Set.Ici t₀) t) ∧
        ∀ t ∈ Set.Ici t₀, IsUnit (Φ t)) := by rfl

@[grind =]
theorem isFundamentalMatrixSol_iff {A Φ : ℝ → Matrix n n ℝ} {t₀ : ℝ} :
    IsFundamentalMatrixSol A Φ t₀ ↔
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt Φ (A t * Φ t) (Set.Ici t₀) t) ∧
        ∀ t ∈ Set.Ici t₀, IsUnit (Φ t) := Iff.rfl

/-- A fundamental matrix solution satisfies `HasDerivWithinAt Φ (A t * Φ t) (Set.Ici t₀) t` for all
`t ∈ Set.Ici t₀`. -/
theorem IsFundamentalMatrixSol.hasDerivWithinAt {A Φ : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hΦ : IsFundamentalMatrixSol A Φ t₀) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt Φ (A t * Φ t) (Set.Ici t₀) t :=
  hΦ.1 t ht

/-- Every value `Φ t` (`t ∈ Set.Ici t₀`) of a fundamental matrix solution is invertible. -/
theorem IsFundamentalMatrixSol.isUnit {A Φ : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hΦ : IsFundamentalMatrixSol A Φ t₀) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    IsUnit (Φ t) :=
  hΦ.2 t ht

section FundamentalMatrixNormed

open scoped Matrix.Norms.Elementwise

/-- Every fundamental matrix solution is continuous on `Set.Ici t₀`. -/
theorem IsFundamentalMatrixSol.continuousOn {A Φ : ℝ → Matrix n n ℝ} {t₀ : ℝ}
    (hΦ : IsFundamentalMatrixSol A Φ t₀) : ContinuousOn Φ (Set.Ici t₀) :=
  fun t ht ↦ (hΦ.1 t ht).continuousWithinAt

/-- Identification of the state-transition matrix `Φ t * (Φ τ)⁻¹` of a fundamental matrix solution
with `ODE.l1LinearPropagator (fun s ↦ Matrix.toLpCLM p (A s)) t τ` for `t₀ ≤ τ ≤ t`. -/
theorem fundamentalMatrix_toLpCLM_eq_l1LinearPropagator (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A Φ : ℝ → Matrix n n ℝ} {t₀ τ t : ℝ} (hA : ContinuousOn A (Set.Ici t₀))
    (hΦ : IsFundamentalMatrixSol A Φ t₀) (hτ : t₀ ≤ τ) (hτt : τ ≤ t) :
    Matrix.toLpCLM p (Φ t * (Φ τ)⁻¹) =
      ODE.l1LinearPropagator (fun s ↦ Matrix.toLpCLM p (A s)) t τ := by
  have hB_cont : ContinuousOn (fun s ↦ Matrix.toLpCLM p (A s)) (Set.Ici t₀) :=
    (Matrix.continuous_toLpCLM p).comp_continuousOn hA
  have hB_Icc : ContinuousOn (fun s ↦ Matrix.toLpCLM p (A s)) (Set.Icc τ t) :=
    hB_cont.mono fun s hs ↦ hτ.trans hs.1
  obtain ⟨hB_meas, hB_norm⟩ :=
    aestronglyMeasurable_and_integrableOn_norm_Icc (t := t) hB_cont hτ
  have hdet : IsUnit (Φ τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦ.isUnit hτ)
  ext v
  let L : Matrix n n ℝ →L[ℝ] WithLp p (n → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ Matrix.toLpCLM p (M * (Φ τ)⁻¹) v
        map_add' := fun M₁ M₂ ↦ by simp [add_mul]
        map_smul' := fun c M ↦ by simp }
  let z : ℝ → WithLp p (n → ℝ) := fun r ↦ L (Φ r)
  have hz_tau : z τ = v := by
    simp only [z, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.mul_nonsing_inv (Φ τ) hdet, Matrix.toLpCLM_one, one_apply_eq_self]
  have hz_deriv : ∀ r ∈ Set.Ici t₀,
      HasDerivWithinAt z (Matrix.toLpCLM p (A r) (z r)) (Set.Ici t₀) r := fun r hr ↦ by
    have hd : HasDerivWithinAt z (L (A r * Φ r)) (Set.Ici t₀) r :=
      L.hasFDerivAt.comp_hasDerivWithinAt r (hΦ.hasDerivWithinAt hr)
    have hval : L (A r * Φ r) = Matrix.toLpCLM p (A r) (z r) := by
      simp only [z, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLpCLM_mul, ContinuousLinearMap.comp_apply]
    exact hval ▸ hd
  have hz_cont : ContinuousOn z (Set.Icc τ t) :=
    L.continuous.comp_continuousOn (hΦ.continuousOn.mono fun s hs ↦ hτ.trans hs.1)
  have hz_int : ∀ r ∈ Set.uIcc τ t, z r = z τ + ∫ s in τ..r, Matrix.toLpCLM p (A s) (z s) := by
    intro r hr
    rw [Set.uIcc_of_le hτt] at hr
    have hsub : Set.Icc τ r ⊆ Set.Icc τ t := Set.Icc_subset_Icc_right hr.2
    have hint : IntervalIntegrable (fun s ↦ Matrix.toLpCLM p (A s) (z s)) volume τ r :=
      ((hB_Icc.clm_apply hz_cont).mono
        (by rw [Set.uIcc_of_le hr.1]; exact hsub)).intervalIntegrable
    have hftc : ∫ s in τ..r, Matrix.toLpCLM p (A s) (z s) = z r - z τ :=
      intervalIntegral.integral_eq_sub_of_hasDeriv_right
        (by rw [Set.uIcc_of_le hr.1]; exact hz_cont.mono hsub)
        (fun s hs ↦ by
          rw [min_eq_left hr.1] at hs
          exact ((hz_deriv s (hτ.trans hs.1.le)).hasDerivAt
            (Ici_mem_nhds (hτ.trans_lt hs.1))).hasDerivWithinAt)
        hint
    rw [hftc, add_sub_cancel]
  have heq := ODE.eq_l1LinearPropagator_apply (A := fun s ↦ Matrix.toLpCLM p (A s)) (z := z)
    (s := τ) (t := t) (by rwa [Set.uIcc_of_le hτt]) (by rwa [Set.uIcc_of_le hτt])
    (by rwa [Set.uIcc_of_le hτt]) hz_int
  rw [hz_tau] at heq
  exact congrArg (fun u : WithLp p (n → ℝ) ↦ u.ofLp _) heq

/-- **Two-sided $\ell^p$ transition-matrix logarithmic-norm bounds**: if `A` is continuous on
`[t₀, ∞)` and `Φ` is a fundamental matrix solution of `x'(t) = A(t) x(t)` on `[t₀, ∞)`, then for
all `t₀ ≤ τ ≤ t`,
`Real.exp (-∫ s in τ..t, Matrix.lpLogNorm p (-A s)) ≤ ‖Matrix.toLpCLM p (Φ t * (Φ τ)⁻¹)‖` and
`‖Matrix.toLpCLM p (Φ t * (Φ τ)⁻¹)‖ ≤ Real.exp (∫ s in τ..t, Matrix.lpLogNorm p (A s))`. -/
theorem fundamentalMatrix_norm_bounds [Nonempty n] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {A Φ : ℝ → Matrix n n ℝ} {t₀ τ t : ℝ} (hA : ContinuousOn A (Set.Ici t₀))
    (hΦ : IsFundamentalMatrixSol A Φ t₀) (hτ : t₀ ≤ τ) (hτt : τ ≤ t) :
    Real.exp (-∫ s in τ..t, Matrix.lpLogNorm p (-A s)) ≤ ‖Matrix.toLpCLM p (Φ t * (Φ τ)⁻¹)‖ ∧
      ‖Matrix.toLpCLM p (Φ t * (Φ τ)⁻¹)‖ ≤ Real.exp (∫ s in τ..t, Matrix.lpLogNorm p (A s)) := by
  have : Nontrivial (WithLp p (n → ℝ)) := nontrivial_withLp_local p
  rw [fundamentalMatrix_toLpCLM_eq_l1LinearPropagator p hA hΦ hτ hτt]
  have hB : ContinuousOn (fun s ↦ Matrix.toLpCLM p (A s)) (Set.Ici t₀) :=
    (Matrix.continuous_toLpCLM p).comp_continuousOn hA
  have hbounds := propagator_norm_bounds_of_continuousOn hB hτ hτt
  simpa only [← Matrix.toLpCLM_neg, ← Matrix.lpLogNorm_def] using hbounds

/-- **Two-sided weighted $P$-norm transition-matrix logarithmic-norm bounds**: for `P.PosDef`,
continuous `A` on `[t₀, ∞)`, and a fundamental matrix solution `Φ` on `[t₀, ∞)`, for all
`t₀ ≤ τ ≤ t`,
`Real.exp (-∫ s in τ..t, weightedLogNorm P (-A s)) ≤ Matrix.qOpNorm P (Φ t * (Φ τ)⁻¹)` and
`Matrix.qOpNorm P (Φ t * (Φ τ)⁻¹) ≤ Real.exp (∫ s in τ..t, weightedLogNorm P (A s))`. -/
theorem fundamentalMatrix_qOpNorm_bounds [Nonempty n] {P : Matrix n n ℝ} (hP : P.PosDef)
    {A Φ : ℝ → Matrix n n ℝ} {t₀ τ t : ℝ} (hA : ContinuousOn A (Set.Ici t₀))
    (hΦ : IsFundamentalMatrixSol A Φ t₀) (hτ : t₀ ≤ τ) (hτt : τ ≤ t) :
    Real.exp (-∫ s in τ..t, weightedLogNorm P (-A s)) ≤ Matrix.qOpNorm P (Φ t * (Φ τ)⁻¹) ∧
      Matrix.qOpNorm P (Φ t * (Φ τ)⁻¹) ≤ Real.exp (∫ s in τ..t, weightedLogNorm P (A s)) := by
  set P₀ : Matrix n n ℝ := CFC.sqrt P
  have hP₀_det : IsUnit P₀.det := (sqrt_spec hP).2.1
  have hP₀_unit : IsUnit P₀ := (Matrix.isUnit_iff_isUnit_det P₀).mpr hP₀_det
  let Ahat : ℝ → Matrix n n ℝ := fun s ↦ P₀ * A s * P₀⁻¹
  let Ψ : ℝ → Matrix n n ℝ := fun s ↦ P₀ * Φ s
  let mulL : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ P₀ * M
        map_add' := fun M₁ M₂ ↦ mul_add P₀ M₁ M₂
        map_smul' := fun c M ↦ Matrix.mul_smul P₀ c M }
  have hAhat_cont : ContinuousOn Ahat (Set.Ici t₀) :=
    ((continuousOn_const.mul hA).mul continuousOn_const)
  have hΨ_sol : IsFundamentalMatrixSol Ahat Ψ t₀ := by
    refine ⟨fun s hs ↦ ?_, fun s hs ↦ hP₀_unit.mul (hΦ.isUnit hs)⟩
    have hd : HasDerivWithinAt Ψ (mulL (A s * Φ s)) (Set.Ici t₀) s :=
      mulL.hasFDerivAt.comp_hasDerivWithinAt s (hΦ.hasDerivWithinAt hs)
    have hval : mulL (A s * Φ s) = Ahat s * Ψ s := by
      simp only [mulL, Ahat, Ψ, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
        AddHom.coe_mk, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc P₀⁻¹ P₀, Matrix.nonsing_inv_mul P₀ hP₀_det, Matrix.one_mul]
    exact hval ▸ hd
  have htrans : Ψ t * (Ψ τ)⁻¹ = P₀ * (Φ t * (Φ τ)⁻¹) * P₀⁻¹ := by
    have hΦτ_det : IsUnit (Φ τ).det := (Matrix.isUnit_iff_isUnit_det _).mp (hΦ.isUnit hτ)
    have hinv : (P₀ * Φ τ)⁻¹ = (Φ τ)⁻¹ * P₀⁻¹ := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Φ τ), Matrix.mul_nonsing_inv (Φ τ) hΦτ_det,
        Matrix.one_mul, Matrix.mul_nonsing_inv P₀ hP₀_det]
    simp only [Ψ, hinv, Matrix.mul_assoc]
  have hbounds := fundamentalMatrix_norm_bounds 2 hAhat_cont hΨ_sol hτ hτt
  rw [htrans, ← qOpNorm_eq_norm_toLpCLM_sqrtConj hP] at hbounds
  have hpos : ∀ s : ℝ, Matrix.lpLogNorm 2 (Ahat s) = weightedLogNorm P (A s) := fun s ↦
    (weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP (A s)).symm
  have hneg : ∀ s : ℝ, Matrix.lpLogNorm 2 (-Ahat s) = weightedLogNorm P (-A s) := fun s ↦ by
    rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP (-A s)]
    congr 1
    simp [Ahat, P₀]
  simpa only [hpos, hneg] using hbounds

end FundamentalMatrixNormed

end FundamentalMatrix

/-- **Two-sided logarithmic-norm trajectory bounds for linear time-varying systems**: if
`A : ℝ → E →L[ℝ] E` is continuous on `[t₀, ∞)` and `z : ℝ → E` satisfies
`HasDerivWithinAt z (A s (z s)) (Set.Ici t₀) s` for all `s ∈ Set.Ici t₀`, then for every
`t ∈ Set.Ici t₀`,
`‖z t₀‖ * Real.exp (-∫ s in t₀..t, (-A s).logNorm) ≤ ‖z t‖` and
`‖z t‖ ≤ ‖z t₀‖ * Real.exp (∫ s in t₀..t, (A s).logNorm)`. -/
theorem linearODESol_norm_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {z : ℝ → E} {t₀ : ℝ}
    (hA : ContinuousOn A (Set.Ici t₀))
    (hz : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt z (A s (z s)) (Set.Ici t₀) s)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ‖z t₀‖ * Real.exp (-∫ s in t₀..t, (-A s).logNorm) ≤ ‖z t‖ ∧
      ‖z t‖ ≤ ‖z t₀‖ * Real.exp (∫ s in t₀..t, (A s).logNorm) := by
  obtain ⟨hA_meas, hA_norm⟩ := aestronglyMeasurable_and_integrableOn_norm_Icc hA le_rfl
  have hz_cont_Ici : ContinuousOn z (Set.Ici t₀) := fun s hs ↦ (hz s hs).continuousWithinAt
  have hz_cont : ContinuousOn z (Set.Icc t₀ t) := hz_cont_Ici.mono Set.Icc_subset_Ici_self
  have hAz_cont : ContinuousOn (fun s ↦ A s (z s)) (Set.Icc t₀ t) :=
    (hA.mono Set.Icc_subset_Ici_self).clm_apply hz_cont
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hAz_cont
  let K : ℝ≥0 := Real.toNNReal (max C 0)
  have hlip : LipschitzOnWith K z (Set.Icc t₀ t) :=
    (convex_Icc t₀ t).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs ↦ (hz s hs.1).mono Set.Icc_subset_Ici_self)
      (fun s hs ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
        exact (hC s hs).trans (le_max_left C 0))
  have hlip_u : LipschitzOnWith K z (Set.uIcc t₀ t) := by rwa [Set.uIcc_of_le ht]
  have hz_ac : AbsolutelyContinuousOnInterval z t₀ t := hlip_u.absolutelyContinuousOnInterval
  have hz_deriv : ∀ᵐ s ∂volume.restrict (Set.Icc t₀ t), HasDerivAt z (A s (z s)) s := by
    rw [ae_restrict_iff' measurableSet_Icc]
    have hne : ∀ᵐ s : ℝ, s ≠ t₀ := by rw [ae_iff]; simp
    filter_upwards [hne] with s hsne hs
    exact (hz s hs.1).hasDerivAt (Ici_mem_nhds (lt_of_le_of_ne hs.1 hsne.symm))
  exact ODE.norm_le_and_ge_exp_integral_logNorm ht hA_meas hA_norm hz_ac hz_deriv t ⟨ht, le_rfl⟩

/-- **Two-sided weighted $P$-norm trajectory bounds for linear time-varying matrix ODEs**: for
`P.PosDef` on a nonempty finite index type, continuous `A : ℝ → Matrix n n ℝ` on `[t₀, ∞)`, and
`z : ℝ → (n → ℝ)` satisfying `HasDerivWithinAt z (A s *ᵥ z s) (Set.Ici t₀) s` on `[t₀, ∞)`,
every `t ∈ Set.Ici t₀` satisfies
`Matrix.qNorm P (z t₀) * Real.exp (-∫ s in t₀..t, weightedLogNorm P (-A s)) ≤ Matrix.qNorm P (z t)`
and
`Matrix.qNorm P (z t) ≤ Matrix.qNorm P (z t₀) * Real.exp (∫ s in t₀..t, weightedLogNorm P (A s))`.
-/
theorem linearODESol_qNorm_bounds {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P : Matrix n n ℝ} (hP : P.PosDef) {A : ℝ → Matrix n n ℝ} {z : ℝ → n → ℝ} {t₀ : ℝ}
    (hA : ContinuousOn A (Set.Ici t₀))
    (hz : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt z (A s *ᵥ z s) (Set.Ici t₀) s)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    Matrix.qNorm P (z t₀) * Real.exp (-∫ s in t₀..t, weightedLogNorm P (-A s)) ≤
        Matrix.qNorm P (z t) ∧
      Matrix.qNorm P (z t) ≤
        Matrix.qNorm P (z t₀) * Real.exp (∫ s in t₀..t, weightedLogNorm P (A s)) := by
  set P₀ : Matrix n n ℝ := CFC.sqrt P
  have hP₀_det : IsUnit P₀.det := (sqrt_spec hP).2.1
  let L : (n → ℝ) →L[ℝ] EuclideanSpace ℝ n :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 (P₀ *ᵥ v)
        map_add' := fun u v ↦ by ext i; simp [Matrix.mulVec_add]
        map_smul' := fun c v ↦ by ext i; simp [Matrix.mulVec_smul] }
  let B : ℝ → EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n :=
    fun s ↦ Matrix.toLpCLM 2 (P₀ * A s * P₀⁻¹)
  let y : ℝ → EuclideanSpace ℝ n := fun s ↦ L (z s)
  have hB_cont : ContinuousOn B (Set.Ici t₀) :=
    (Matrix.continuous_toLpCLM 2).comp_continuousOn
      ((continuousOn_const.mul hA).mul continuousOn_const)
  have hy_deriv : ∀ s ∈ Set.Ici t₀, HasDerivWithinAt y (B s (y s)) (Set.Ici t₀) s := fun s hs ↦ by
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt s (hz s hs)
    have hval : L (A s *ᵥ z s) = B s (y s) := by
      ext i
      simp only [L, B, y, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toLpCLM_apply, Matrix.mulVec_mulVec]
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul P₀ hP₀_det, Matrix.mul_one]
    rwa [hval] at hd
  have hbounds := linearODESol_norm_bounds hB_cont hy_deriv ht
  have hy_norm : ∀ s : ℝ, ‖y s‖ = Matrix.qNorm P (z s) := fun s ↦ by
    rw [qNorm_eq_norm_toLpCLM_sqrt hP]
    congr 1
    ext i
    simp [y, L, P₀, Matrix.toLpCLM_apply]
  have hpos : ∀ s : ℝ, (B s).logNorm = weightedLogNorm P (A s) := fun s ↦ by
    rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, Matrix.lpLogNorm_def]
  have hneg : ∀ s : ℝ, (-B s).logNorm = weightedLogNorm P (-A s) := fun s ↦ by
    rw [weightedLogNorm_eq_lpLogNorm_two_sqrtConj hP, Matrix.lpLogNorm_def]
    congr 1
    simp only [B, ← Matrix.toLpCLM_neg]
    congr 1
    simp [P₀]
  simpa only [hy_norm, hpos, hneg] using hbounds

end LinearTimeVaryingBounds

/-! ### 7. Unconditional Non-Degenerate Witnesses -/

section Witnesses

open scoped Matrix.Norms.Elementwise

/-- Unconditional non-degenerate witness for `IsIncrementallyAsymptoticallyStableOn` on a proper
nonempty subset `X = [-1, 1] ⊂ ℝ` for `x'(t) = -x(t)`, together with two distinct solutions
`t ↦ Real.exp (-t)` and `t ↦ -Real.exp (-t)` starting in `X`. -/
theorem exists_isIncrementallyAsymptoticallyStableOn_proper_witness :
    ∃ (f : ℝ → ℝ → ℝ) (X : Set ℝ) (x xStar : ℝ → ℝ),
      X ≠ Set.univ ∧ X.Nonempty ∧
      IsIncrementallyAsymptoticallyStableOn f 0 0 X ∧
      IsPerturbedODESol f 0 0 x ∧ IsPerturbedODESol f 0 0 xStar ∧
      x 0 ∈ X ∧ xStar 0 ∈ X ∧ x 0 ≠ xStar 0 := by
  let f : ℝ → ℝ → ℝ := fun y _ ↦ -y
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let x : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let xStar : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hsol_eq : ∀ y : ℝ → ℝ, IsPerturbedODESol f 0 0 y →
      ∀ t ∈ Set.Ici (0 : ℝ), y t = y 0 * Real.exp (-t) := by
    intro y hy t ht
    have hderiv : ∀ s ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ Real.exp r * y r) 0 (Set.Ici 0) s := fun s hs ↦ by
      have hmul : HasDerivWithinAt (fun r ↦ Real.exp r * y r)
          (Real.exp s * y s + Real.exp s * (f (y s) s + 0)) (Set.Ici 0) s :=
        (Real.hasDerivAt_exp s).hasDerivWithinAt.mul (hy.hasDerivWithinAt hs)
      convert hmul using 1
      dsimp only [f]
      ring
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hcont : ContinuousOn (fun r ↦ Real.exp r * y r) (Set.Icc 0 t) :=
        fun s hs ↦ (hderiv s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
      have hd_ioo : ∀ s ∈ Set.Ioo (0 : ℝ) t,
          HasDerivAt (fun r ↦ Real.exp r * y r) 0 s := fun s hs ↦
        (hderiv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
      obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope (fun r ↦ Real.exp r * y r) (fun _ ↦ 0)
        ht_pos hcont hd_ioo
      have hconst : Real.exp t * y t = y 0 := by
        have hsub : Real.exp t * y t - Real.exp 0 * y 0 = 0 := by
          have := (div_eq_iff (sub_ne_zero.mpr ht_pos.ne')).mp hc.symm
          linarith
        rw [Real.exp_zero, one_mul] at hsub
        linarith
      calc y t = Real.exp (-t) * (Real.exp t * y t) := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
        _ = y 0 * Real.exp (-t) := by rw [hconst, mul_comm]
  refine ⟨f, X, x, xStar, ?_, ⟨0, by norm_num [X]⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : (2 : ℝ) ∈ X := h ▸ Set.mem_univ 2
    norm_num [X] at h2
  · refine ⟨fun y hy hy0 t ht ↦ ?_, fun r s ↦ 1 * r * Real.exp (-1 * s),
        ODE.isClassKL_mul_exp one_pos one_pos, fun y yStar hy hyStar _ _ t ht ↦ ?_⟩
    · rw [hsol_eq y hy t ht]
      have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos _
      have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      exact ⟨by nlinarith [hy0.1], by nlinarith [hy0.2]⟩
    · rw [hsol_eq y hy t ht, hsol_eq yStar hyStar t ht, ← sub_mul, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      simp [mul_comm]
  · intro t _
    have hd : HasDerivAt x (-x t) t := by
      have hc : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
        (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      convert hc using 1
      dsimp only [x]
      ring
    simpa [f] using hd.hasDerivWithinAt
  · intro t _
    have hd : HasDerivAt xStar (-xStar t) t := by
      have hc : HasDerivAt (fun s ↦ -Real.exp (-s)) (-(Real.exp (-t) * (-1))) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
      convert hc using 1
      dsimp only [xStar]
      ring
    simpa [f] using hd.hasDerivWithinAt
  · simp [X, x]
  · simp [X, xStar]
  · norm_num [x, xStar]

/-- Unconditional non-degenerate witness for `IsFundamentalMatrixSol` and
`fundamentalMatrix_qOpNorm_bounds` on `Fin 2` with a non-identity positive-definite weight matrix
`P = Matrix.diagonal ![1, 4]`, nontrivial constant system matrix
`A = fun _ ↦ Matrix.diagonal ![-1, -2]`, and fundamental matrix
`Φ t = Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)]`. -/
theorem exists_isFundamentalMatrixSol_weighted_witness :
    ∃ (P : Matrix (Fin 2) (Fin 2) ℝ) (A Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ),
      P.PosDef ∧ P ≠ 1 ∧ A 0 ≠ 0 ∧ ContinuousOn A (Set.Ici 0) ∧
      IsFundamentalMatrixSol A Φ 0 ∧
      ∀ τ t : ℝ, 0 ≤ τ → τ ≤ t →
        Real.exp (-∫ s in τ..t, weightedLogNorm P (-A s)) ≤ Matrix.qOpNorm P (Φ t * (Φ τ)⁻¹) ∧
          Matrix.qOpNorm P (Φ t * (Φ τ)⁻¹) ≤ Real.exp (∫ s in τ..t, weightedLogNorm P (A s)) := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let A : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Matrix.diagonal ![-1, -2]
  let Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.diagonal ![Real.exp (-t), Real.exp (-2 * t)]
  have hP : P.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hP_ne : P ≠ 1 := fun h ↦ by
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h
    norm_num [P] at h11
  have hA_ne : A 0 ≠ 0 := fun h ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A] at h00
  have hA_cont : ContinuousOn A (Set.Ici 0) := continuousOn_const
  have hΦ : IsFundamentalMatrixSol A Φ 0 := by
    refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · let E₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
      let E₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
      have h1 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) (Set.Ici 0) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
        convert hc.hasDerivWithinAt using 1
        ring
      have h2 : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-2 * s))
          (-2 * Real.exp (-2 * t)) (Set.Ici 0) t := by
        have hc : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2 * 1)) t :=
          (Real.hasDerivAt_exp (-2 * t)).comp t ((hasDerivAt_id t).const_mul (-2))
        convert hc.hasDerivWithinAt using 1
        ring
      have hsum : HasDerivWithinAt (fun s : ℝ ↦ Real.exp (-s) • E₀ + Real.exp (-2 * s) • E₁)
          ((-Real.exp (-t)) • E₀ + (-2 * Real.exp (-2 * t)) • E₁) (Set.Ici 0) t :=
        (h1.smul_const E₀).add (h2.smul_const E₁)
      have hΦ_eq : (fun s : ℝ ↦ Real.exp (-s) • E₀ + Real.exp (-2 * s) • E₁) = Φ := by
        ext s i j
        fin_cases i <;> fin_cases j <;> simp [E₀, E₁, Φ]
      have hd_eq : (-Real.exp (-t)) • E₀ + (-2 * Real.exp (-2 * t)) • E₁ = A t * Φ t := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [E₀, E₁, A, Φ]
      rw [hΦ_eq, hd_eq] at hsum
      exact hsum
    · rw [Matrix.isUnit_iff_isUnit_det]
      have hdet : (Φ t).det = Real.exp (-t) * Real.exp (-2 * t) := by
        simp [Φ, Matrix.det_diagonal, Fin.prod_univ_two]
      rw [hdet]
      exact (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne'.isUnit
  exact ⟨P, A, Φ, hP, hP_ne, hA_ne, hA_cont, hΦ, fun τ t hτ hτt ↦
    fundamentalMatrix_qOpNorm_bounds hP hA_cont hΦ hτ hτt⟩

end Witnesses

end Papers.arxiv_2206_12945
