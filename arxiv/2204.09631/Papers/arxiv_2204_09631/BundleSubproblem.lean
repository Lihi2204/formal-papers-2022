module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jingyi Wang and Cosmin G. Petra,
"An optimization algorithm for nonsmooth nonconvex problems with upper-C^2 objective",
arXiv:2204.09631 (arXiv:2204.09631v1), https://arxiv.org/abs/2204.09631. Original paper
copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2204_09631.ProblemCore

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Convex.Cone.FiniteDuality

/-!
# Upper-$C^2$ Assumptions, Bundle Subproblem, and Algorithm Trajectory Semantics

This module formalizes the upper-$C^2$ objective and bounded constraint-Hessian assumptions,
quadratic bundle model and subproblem KKT equivalence, finite-step KKT termination, $\ell_1$
merit and line-search criteria, and Algorithm 1 trajectory validity semantics from
`arXiv:2204.09631v1`.

## Main declarations

- **Upper-$C^2$ and constraint-Hessian assumptions**:
  `Papers.«arxiv-2204.09631».IsUpperC2OnBox`,
  `Papers.«arxiv-2204.09631».isUpperC2OnBox_of_isWeaklyConcave`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.HasBoundedConstraintHessian`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.exists_hasBoundedConstraintHessian_of_contDiff`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.HasBoundedConstraintHessian.abs_c_add_smul_sub_le`,
  `Papers.«arxiv-2204.09631».BoxEqProblem.abs_c_add_smul_sub_le_of_lipschitzOn_fderiv`,
  `Papers.«arxiv-2204.09631».exists_feasible_hessian_bound_zero_not_taylor`.
- **Quadratic bundle model, subproblem, and KKT equivalence**:
  `Papers.«arxiv-2204.09631».bundleQuadModelX`, `Papers.«arxiv-2204.09631».bundleQuadModel`,
  `Papers.«arxiv-2204.09631».IsBundleSubproblemFeasible`,
  `Papers.«arxiv-2204.09631».IsBundleSubproblemOpt`,
  `Papers.«arxiv-2204.09631».IsBundleSubproblemKKT`,
  `Papers.«arxiv-2204.09631».eq_of_isBundleSubproblemOpt`,
  `Papers.«arxiv-2204.09631».existsUnique_isBundleSubproblemOpt`,
  `Papers.«arxiv-2204.09631».isBundleSubproblemOpt_of_isBundleSubproblemKKT`,
  `Papers.«arxiv-2204.09631».exists_isBundleSubproblemKKT_of_isBundleSubproblemOpt`,
  `Papers.«arxiv-2204.09631».isBundleSubproblemOpt_iff_exists_kkt`,
  `Papers.«arxiv-2204.09631».isClarkeKKTAt_of_bundleSubproblemKKT_zero`,
  `Papers.«arxiv-2204.09631».isClarkeKKTPoint_of_bundleSubproblemOpt_zero`.
- **$\ell_1$ merit, decrease ratios, line search, and trajectory semantics**:
  `Papers.«arxiv-2204.09631».bundleL1Merit`, `Papers.«arxiv-2204.09631».bundlePredChange`,
  `Papers.«arxiv-2204.09631».bundleStepPredChange`, `Papers.«arxiv-2204.09631».bundleRatio`,
  `Papers.«arxiv-2204.09631».bundleStepRatio`,
  `Papers.«arxiv-2204.09631».IsBundleLineSearchStep`,
  `Papers.«arxiv-2204.09631».IsAltBundleLineSearchStep`,
  `Papers.«arxiv-2204.09631».isBundleLineSearchStep_of_alt`,
  `Papers.«arxiv-2204.09631».BundleThresholds`, `Papers.«arxiv-2204.09631».BundleTrajectory`,
  `Papers.«arxiv-2204.09631».IsBundleRun`, `Papers.«arxiv-2204.09631».IsBundleRun.x_mem_zeroBox`.

## Source correspondence

Anchored to `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (under standard Lean axioms):
Assumption 3.1, Assumption 3.2, Eq. (3.1), Eq. (3.2), Eq. (3.3), Eq. (3.4), Eq. (3.5),
Eq. (3.6), Eq. (3.7), Eq. (3.8), Eq. (3.9), Eq. (3.10), Eq. (3.11), Eq. (3.12), Algorithm 1,
Eq. (3.13), and Lemma 3.5.

## Formalization note

In `arXiv:2204.09631v1`, `Sections_journal/Algorithm2.tex` (Assumption 3.2, lines 14–16)
writes $\frac{1}{2}\lvert x^T \nabla^2 c_j(x) x\rvert \le H_u^c \|x\|^2$ for feasible $x$, while
the surrounding prose (lines 13 and 17: *"uniform boundedness on the Hessian of the constraints"*
and Lipschitz continuous derivative) and the line-search proofs (lines 408 and 1318) use the
intended directional box-wide bound
$\frac{1}{2}\lvert d^T \nabla^2 c_j(z) d\rvert \le H_u^c \|d\|^2$ across all $z \in [0, x_u]$
and $d \in \mathbb{R}^n$, which is formalized by `BoxEqProblem.HasBoundedConstraintHessian`.
-/

public section

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff NNReal

namespace Papers.arxiv_2204_09631

open Optimization VariationalAnalysis NonsmoothOptimization

private lemma innerSL_eq_toDual' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (g : H) : innerSL ℝ g = InnerProductSpace.toDual ℝ H g := by
  ext v; rfl

private lemma toDual_gradient_eq_fderiv' {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {f : H → ℝ} {x : H}
    (hf : DifferentiableAt ℝ f x) :
    InnerProductSpace.toDual ℝ H (∇ f x) = fderiv ℝ f x :=
  hf.hasGradientAt.hasFDerivAt.fderiv.symm

/-! ### 1. Upper-$C^2$ and Bounded Constraint Hessian Assumptions -/

section Assumptions

/-- Box-domain upper-$C^2$ regularity: `r` is `L`-Lipschitz on `zeroBox xUpper`, locally
`L`-Lipschitz at every point of `zeroBox xUpper`, and satisfies the quadratic majorant inequality
`r y - r x - ⟪g, y - x⟫_ℝ ≤ C * ‖y - x‖ ^ 2` for all `x, y ∈ zeroBox xUpper` and
`g ∈ clarkeGradSubdiff r x`, with `C > 0`. -/
def IsUpperC2OnBox {n : ℕ} (xUpper : EuclideanSpace ℝ (Fin n)) (C : ℝ) (L : NNReal)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  0 < C ∧ LipschitzOnWith L r (zeroBox xUpper) ∧
    (∀ x ∈ zeroBox xUpper, VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) r x) ∧
    ∀ x ∈ zeroBox xUpper, ∀ y ∈ zeroBox xUpper,
      ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
        r y - r x - ⟪g, y - x⟫_ℝ ≤ C * ‖y - x‖ ^ 2

/-- Definitional unfolding of `IsUpperC2OnBox`. -/
theorem isUpperC2OnBox_def {n : ℕ} (xUpper : EuclideanSpace ℝ (Fin n)) (C : ℝ) (L : NNReal)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsUpperC2OnBox xUpper C L r =
      (0 < C ∧ LipschitzOnWith L r (zeroBox xUpper) ∧
        (∀ x ∈ zeroBox xUpper, VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) r x) ∧
        ∀ x ∈ zeroBox xUpper, ∀ y ∈ zeroBox xUpper,
          ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
            r y - r x - ⟪g, y - x⟫_ℝ ≤ C * ‖y - x‖ ^ 2) := by rfl

@[grind =]
theorem isUpperC2OnBox_iff {n : ℕ} (xUpper : EuclideanSpace ℝ (Fin n)) (C : ℝ) (L : NNReal)
    (r : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsUpperC2OnBox xUpper C L r ↔
      0 < C ∧ LipschitzOnWith L r (zeroBox xUpper) ∧
        (∀ x ∈ zeroBox xUpper, VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) r x) ∧
        ∀ x ∈ zeroBox xUpper, ∀ y ∈ zeroBox xUpper,
          ∀ g ∈ VariationalAnalysis.clarkeGradSubdiff r x,
            r y - r x - ⟪g, y - x⟫_ℝ ≤ C * ‖y - x‖ ^ 2 := Iff.rfl

/-- Bridge from global `NonsmoothOptimization.IsWeaklyConcave (2 * C) r` (`0 < C`), continuity of
`r`, `LipschitzOnWith L r (zeroBox xUpper)`, and local `L`-Lipschitzness at points of `zeroBox` to
`IsUpperC2OnBox xUpper C L r`. -/
theorem isUpperC2OnBox_of_isWeaklyConcave {n : ℕ} (xUpper : EuclideanSpace ℝ (Fin n)) {C : ℝ}
    (hC : 0 < C) {L : NNReal} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_lip : LipschitzOnWith L r (zeroBox xUpper))
    (hr_loc : ∀ x ∈ zeroBox xUpper, VariationalAnalysis.IsLocallyLipschitzWithAt (L : ℝ) r x)
    (hr_cont : Continuous r)
    (hr_wc : NonsmoothOptimization.IsWeaklyConcave (2 * C) r) :
    IsUpperC2OnBox xUpper C L r := by
  refine ⟨hC, hr_lip, hr_loc, fun x _ y _ g hg ↦ ?_⟩
  have hg' : g ∈ NonsmoothOptimization.clarkeGradSet r x := by
    rw [NonsmoothOptimization.mem_clarkeGradSet_iff]
    simpa [VariationalAnalysis.mem_clarkeGradSubdiff_iff, innerSL_eq_toDual'] using hg
  have hle := hr_wc.le_subgradient hr_cont hg' y
  have hhalf : (2 * C) / 2 = C := by ring
  rw [hhalf] at hle
  linarith

/-- Bridge from global `LipschitzWith L r` and `NonsmoothOptimization.IsWeaklyConcave (2 * C) r`
(`0 < C`) to `IsUpperC2OnBox xUpper C L r`. -/
theorem isUpperC2OnBox_of_lipschitzWith_isWeaklyConcave {n : ℕ} (xUpper : EuclideanSpace ℝ (Fin n))
    {C : ℝ} (hC : 0 < C) {L : NNReal} {r : EuclideanSpace ℝ (Fin n) → ℝ}
    (hr_lip : LipschitzWith L r)
    (hr_wc : NonsmoothOptimization.IsWeaklyConcave (2 * C) r) :
    IsUpperC2OnBox xUpper C L r :=
  isUpperC2OnBox_of_isWeaklyConcave xUpper hC (hr_lip.lipschitzOnWith)
    (fun _ _ ↦ ⟨NNReal.coe_nonneg L, Set.univ, Filter.univ_mem, fun y _ z _ ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using hr_lip.dist_le_mul y z⟩)
    hr_lip.continuous hr_wc

/-- Uniform boundedness of the directional constraint Hessian
`(1 / 2) * |fderiv (fderiv (c_j)) z d d| ≤ Hc * ‖d‖ ^ 2` across `z ∈ zeroBox P.xUpper`, with
`fderiv (c_j)` differentiable everywhere. -/
def BoxEqProblem.HasBoundedConstraintHessian {n m : ℕ} (P : BoxEqProblem n m) (Hc : ℝ) : Prop :=
  0 ≤ Hc ∧
    (∀ j : Fin m, Differentiable ℝ (fun x ↦ P.c x j)) ∧
    (∀ j : Fin m, Differentiable ℝ (fderiv ℝ (fun x ↦ P.c x j))) ∧
    ∀ j : Fin m, ∀ z ∈ zeroBox P.xUpper, ∀ d : EuclideanSpace ℝ (Fin n),
      (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d d| ≤ Hc * ‖d‖ ^ 2

/-- Definitional unfolding of `BoxEqProblem.HasBoundedConstraintHessian`. -/
theorem BoxEqProblem.hasBoundedConstraintHessian_def {n m : ℕ} (P : BoxEqProblem n m) (Hc : ℝ) :
    P.HasBoundedConstraintHessian Hc =
      (0 ≤ Hc ∧
        (∀ j : Fin m, Differentiable ℝ (fun x ↦ P.c x j)) ∧
        (∀ j : Fin m, Differentiable ℝ (fderiv ℝ (fun x ↦ P.c x j))) ∧
        ∀ j : Fin m, ∀ z ∈ zeroBox P.xUpper, ∀ d : EuclideanSpace ℝ (Fin n),
          (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d d| ≤ Hc * ‖d‖ ^ 2) := by rfl

@[grind =]
theorem BoxEqProblem.hasBoundedConstraintHessian_iff {n m : ℕ} (P : BoxEqProblem n m) (Hc : ℝ) :
    P.HasBoundedConstraintHessian Hc ↔
      0 ≤ Hc ∧
        (∀ j : Fin m, Differentiable ℝ (fun x ↦ P.c x j)) ∧
        (∀ j : Fin m, Differentiable ℝ (fderiv ℝ (fun x ↦ P.c x j))) ∧
        ∀ j : Fin m, ∀ z ∈ zeroBox P.xUpper, ∀ d : EuclideanSpace ℝ (Fin n),
          (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d d| ≤ Hc * ‖d‖ ^ 2 := Iff.rfl

/-- Compactness bridge: if each constraint component `x ↦ P.c x j` is globally `C^2`, then
`∃ Hc ≥ 0, P.HasBoundedConstraintHessian Hc`. -/
theorem BoxEqProblem.exists_hasBoundedConstraintHessian_of_contDiff {n m : ℕ} (P : BoxEqProblem n m)
    (hc : ∀ j : Fin m, ContDiff ℝ 2 (fun x ↦ P.c x j)) :
    ∃ Hc ≥ 0, P.HasBoundedConstraintHessian Hc := by
  classical
  let K : Set (EuclideanSpace ℝ (Fin n)) := zeroBox P.xUpper
  have hK_comp : IsCompact K := isCompact_zeroBox P.xUpper
  have hdiff1 : ∀ j : Fin m, Differentiable ℝ (fun x ↦ P.c x j) := fun j ↦
    (hc j).differentiable (by norm_num)
  have hc_fderiv : ∀ j : Fin m, ContDiff ℝ 1 (fderiv ℝ (fun x ↦ P.c x j)) := fun j ↦ by
    have h2 : ContDiff ℝ (1 + 1) (fun x ↦ P.c x j) := hc j
    exact (contDiff_succ_iff_fderiv.1 h2).2.2
  have hdiff2 : ∀ j : Fin m, Differentiable ℝ (fderiv ℝ (fun x ↦ P.c x j)) := fun j ↦
    (hc_fderiv j).differentiable (by norm_num)
  have hcont2 : ∀ j : Fin m, Continuous (fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j))) := fun j ↦
    (hc_fderiv j).continuous_fderiv one_ne_zero
  have hj_bdd : ∀ j : Fin m, ∃ Hj ≥ 0,
      ∀ z ∈ K, ‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z‖ ≤ Hj := fun j ↦ by
    by_cases hKne : K.Nonempty
    · have hcont_norm : Continuous (fun z ↦ ‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z‖) :=
        @Continuous.norm _ (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          _ _ _ (hcont2 j)
      obtain ⟨z₀, hz₀, hmax⟩ := hK_comp.exists_isMaxOn hKne hcont_norm.continuousOn
      exact ⟨‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z₀‖,
        ContinuousLinearMap.opNorm_nonneg _, fun z hz ↦ hmax hz⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      exact ⟨0, le_rfl, fun z hz ↦ absurd (hKne ▸ hz) (Set.notMem_empty z)⟩
  choose Hj hHj0 hHj using hj_bdd
  let Hmax : ℝ := ∑ j : Fin m, Hj j
  have hHmax0 : 0 ≤ Hmax := Finset.sum_nonneg fun j _ ↦ hHj0 j
  refine ⟨Hmax / 2, by positivity, by positivity, hdiff1, hdiff2, fun j z hz d ↦ ?_⟩
  have hHj_le : Hj j ≤ Hmax :=
    Finset.single_le_sum (fun k _ ↦ hHj0 k) (Finset.mem_univ j)
  have hnorm_dd : |fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d d| ≤
      ‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z‖ * ‖d‖ ^ 2 := by
    calc |fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d d|
        = ‖(fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d) d‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d‖ * ‖d‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg d)
      _ = ‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z‖ * ‖d‖ ^ 2 := by ring
  calc (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z d d|
      ≤ (1 / 2 : ℝ) * (‖fderiv ℝ (fderiv ℝ (fun x ↦ P.c x j)) z‖ * ‖d‖ ^ 2) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (Hmax * ‖d‖ ^ 2) := by
          gcongr
          exact (hHj j z hz).trans hHj_le
    _ = (Hmax / 2) * ‖d‖ ^ 2 := by ring

/-- Second-order Taylor remainder along `x + β • d` under `HasBoundedConstraintHessian Hc` for
`x, x + d ∈ zeroBox P.xUpper` and `β ∈ [0, 1]`:
`|c_j (x + β • d) - (c_j x + β * ⟪∇ c_j(x), d⟫)| ≤ β ^ 2 * Hc * ‖d‖ ^ 2`. -/
theorem BoxEqProblem.HasBoundedConstraintHessian.abs_c_add_smul_sub_le {n m : ℕ}
    {P : BoxEqProblem n m} {Hc : ℝ} (hHc : P.HasBoundedConstraintHessian Hc)
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroBox P.xUpper) (hxd : x + d ∈ zeroBox P.xUpper)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (j : Fin m) :
    |P.c (x + β • d) j - (P.c x j + β * ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ)| ≤
      β ^ 2 * Hc * ‖d‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ P.c (x + t • d) j
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun z ↦ P.c z j) (x + t • d) d
  let φ'' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ (fun z ↦ P.c z j)) (x + t • d) d d
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    change HasDerivAt ((fun z ↦ P.c z j) ∘ fun s ↦ x + s • d) _ t
    exact (hHc.2.1 j (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hφ'_deriv : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have hf2 : HasDerivAt (fun s : ℝ ↦ fderiv ℝ (fun z ↦ P.c z j) (x + s • d))
        (fderiv ℝ (fderiv ℝ (fun z ↦ P.c z j)) (x + t • d) d) t :=
      (hHc.2.2.1 j (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)
    have heval : HasFDerivAt (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d)
        (ContinuousLinearMap.apply ℝ ℝ d) (fderiv ℝ (fun z ↦ P.c z j) (x + t • d)) :=
      (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt
    exact heval.comp_hasDerivAt t hf2
  have hseg : ∀ t ∈ Set.Icc 0 β, x + t • d ∈ zeroBox P.xUpper := fun t ht ↦ by
    have ht1 : t ≤ 1 := ht.2.trans hβ1
    have hcombo : (1 - t) • x + t • (x + d) = x + t • d := by
      rw [sub_smul, one_smul, smul_add]; abel
    rw [← hcombo]
    exact convex_zeroBox P.xUpper hx hxd (sub_nonneg.2 ht1) ht.1 (sub_add_cancel 1 t)
  have hinner_eq : ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ = φ' 0 := by
    have hgrad : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (fun z ↦ P.c z j) x) = fderiv ℝ (fun z ↦ P.c z j) x :=
      toDual_gradient_eq_fderiv' (hHc.2.1 j x)
    have hval := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d) hgrad
    change ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ = fderiv ℝ (fun z ↦ P.c z j) x d at hval
    rw [hval]
    change fderiv ℝ (fun z ↦ P.c z j) x d = fderiv ℝ (fun z ↦ P.c z j) (x + (0 : ℝ) • d) d
    rw [zero_smul, add_zero]
  rw [hinner_eq]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp
  have hbound_φ'' : ∀ t ∈ Set.Icc 0 β, |φ'' t| ≤ 2 * Hc * ‖d‖ ^ 2 := fun t ht ↦ by
    have hbd := hHc.2.2.2 j (x + t • d) (hseg t ht) d
    change (1 / 2 : ℝ) * |φ'' t| ≤ Hc * ‖d‖ ^ 2 at hbd
    linarith
  have hφ'_diff_bound : ∀ t ∈ Set.Icc 0 β, |φ' t - φ' 0| ≤ 2 * Hc * ‖d‖ ^ 2 * t := fun t ht ↦ by
    have hmvt := (convex_Icc 0 β).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := φ') (f' := φ'')
      (fun s _ ↦ (hφ'_deriv s).hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hbound_φ'' s hs)
      (left_mem_Icc.mpr hβ_pos.le) ht
    have htn : |t| = t := abs_of_nonneg ht.1
    simpa [Real.norm_eq_abs, sub_zero, htn, mul_assoc] using hmvt
  let rem : ℝ → ℝ := fun t ↦ φ t - (φ 0 + t * φ' 0)
  let B : ℝ → ℝ := fun t ↦ t ^ 2 * Hc * ‖d‖ ^ 2
  have hrem_deriv : ∀ t : ℝ, HasDerivAt rem (φ' t - φ' 0) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ φ 0 + s * φ' 0) (φ' 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (φ' 0)).const_add (φ 0)
    exact (hφ_deriv t).sub hlin
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (2 * Hc * ‖d‖ ^ 2 * t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hsq.mul_const Hc).mul_const (‖d‖ ^ 2) using 1
    ring
  have hmono_sub : MonotoneOn (fun t ↦ B t - rem t) (Set.Icc 0 β) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 β)
      (fun t _ ↦ ((hB_deriv t).sub (hrem_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hB_deriv t).sub (hrem_deriv t)).hasDerivWithinAt)
      fun t ht ↦ by
        have ht_icc := interior_subset ht
        have hab := (abs_le.1 (hφ'_diff_bound t ht_icc)).2
        linarith
  have hmono_add : MonotoneOn (fun t ↦ B t + rem t) (Set.Icc 0 β) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 β)
      (fun t _ ↦ ((hB_deriv t).add (hrem_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hB_deriv t).add (hrem_deriv t)).hasDerivWithinAt)
      fun t ht ↦ by
        have ht_icc := interior_subset ht
        have hab := (abs_le.1 (hφ'_diff_bound t ht_icc)).1
        linarith
  have h1 := hmono_sub (left_mem_Icc.mpr hβ_pos.le) (right_mem_Icc.mpr hβ_pos.le) hβ_pos.le
  have h2 := hmono_add (left_mem_Icc.mpr hβ_pos.le) (right_mem_Icc.mpr hβ_pos.le) hβ_pos.le
  have hB0 : B 0 = 0 := by simp [B]
  have hrem0 : rem 0 = 0 := by simp [rem]
  change B 0 - rem 0 ≤ B β - rem β at h1
  change B 0 + rem 0 ≤ B β + rem β at h2
  rw [hB0, hrem0] at h1 h2
  have hφ0 : φ 0 = P.c x j := by simp [φ]
  have hle_rem : |rem β| ≤ B β := abs_le.2 ⟨by linarith, by linarith⟩
  change |P.c (x + β • d) j - (P.c x j + β * φ' 0)| ≤ β ^ 2 * Hc * ‖d‖ ^ 2
  simpa [rem, φ, B, hφ0] using hle_rem

/-- Relaxed second-order Taylor remainder under `C^{1+}` (differentiable constraints with
`(2 * Hc)`-Lipschitz Fréchet derivative on `zeroBox P.xUpper`), formalizing the prose remark in
`Algorithm2.tex:17`. -/
theorem BoxEqProblem.abs_c_add_smul_sub_le_of_lipschitzOn_fderiv {n m : ℕ}
    {P : BoxEqProblem n m} {Hc : ℝ} (hHc0 : 0 ≤ Hc)
    (hdiff : ∀ j : Fin m, Differentiable ℝ (fun x ↦ P.c x j))
    (hlip : ∀ j : Fin m,
      LipschitzOnWith (Real.toNNReal (2 * Hc)) (fderiv ℝ (fun x ↦ P.c x j)) (zeroBox P.xUpper))
    {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ zeroBox P.xUpper) (hxd : x + d ∈ zeroBox P.xUpper)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (j : Fin m) :
    |P.c (x + β • d) j - (P.c x j + β * ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ)| ≤
      β ^ 2 * Hc * ‖d‖ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ P.c (x + t • d) j
  let φ' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun z ↦ P.c z j) (x + t • d) d
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • d) d t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const d).const_add x
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    change HasDerivAt ((fun z ↦ P.c z j) ∘ fun s ↦ x + s • d) _ t
    exact (hdiff j (x + t • d)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hseg : ∀ t ∈ Set.Icc 0 β, x + t • d ∈ zeroBox P.xUpper := fun t ht ↦ by
    have ht1 : t ≤ 1 := ht.2.trans hβ1
    have hcombo : (1 - t) • x + t • (x + d) = x + t • d := by
      rw [sub_smul, one_smul, smul_add]; abel
    rw [← hcombo]
    exact convex_zeroBox P.xUpper hx hxd (sub_nonneg.2 ht1) ht.1 (sub_add_cancel 1 t)
  have hinner_eq : ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ = φ' 0 := by
    have hgrad : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (∇ (fun z ↦ P.c z j) x) = fderiv ℝ (fun z ↦ P.c z j) x :=
      toDual_gradient_eq_fderiv' (hdiff j x)
    have hval := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) ↦ L d) hgrad
    change ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ = fderiv ℝ (fun z ↦ P.c z j) x d at hval
    rw [hval]
    change fderiv ℝ (fun z ↦ P.c z j) x d = fderiv ℝ (fun z ↦ P.c z j) (x + (0 : ℝ) • d) d
    rw [zero_smul, add_zero]
  rw [hinner_eq]
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · simp
  have hφ'_diff_bound : ∀ t ∈ Set.Icc 0 β, |φ' t - φ' 0| ≤ 2 * Hc * ‖d‖ ^ 2 * t := fun t ht ↦ by
    have hdist := (hlip j).dist_le_mul (x + t • d) (hseg t ht) x hx
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity),
      show x + t • d - x = t • d by abel, norm_smul, Real.norm_of_nonneg ht.1] at hdist
    have hsub : φ' t - φ' 0 =
        (fderiv ℝ (fun z ↦ P.c z j) (x + t • d) - fderiv ℝ (fun z ↦ P.c z j) x) d := by
      simp [φ', zero_smul, add_zero]
    rw [hsub]
    calc |(fderiv ℝ (fun z ↦ P.c z j) (x + t • d) - fderiv ℝ (fun z ↦ P.c z j) x) d|
        = ‖(fderiv ℝ (fun z ↦ P.c z j) (x + t • d) - fderiv ℝ (fun z ↦ P.c z j) x) d‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun z ↦ P.c z j) (x + t • d) - fderiv ℝ (fun z ↦ P.c z j) x‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * Hc * (t * ‖d‖)) * ‖d‖ :=
          mul_le_mul_of_nonneg_right hdist (norm_nonneg d)
      _ = 2 * Hc * ‖d‖ ^ 2 * t := by ring
  let rem : ℝ → ℝ := fun t ↦ φ t - (φ 0 + t * φ' 0)
  let B : ℝ → ℝ := fun t ↦ t ^ 2 * Hc * ‖d‖ ^ 2
  have hrem_deriv : ∀ t : ℝ, HasDerivAt rem (φ' t - φ' 0) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ φ 0 + s * φ' 0) (φ' 0) t := by
      simpa using ((hasDerivAt_id t).mul_const (φ' 0)).const_add (φ 0)
    exact (hφ_deriv t).sub hlin
  have hB_deriv : ∀ t : ℝ, HasDerivAt B (2 * Hc * ‖d‖ ^ 2 * t) t := fun t ↦ by
    have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    convert (hsq.mul_const Hc).mul_const (‖d‖ ^ 2) using 1
    ring
  have hmono_sub : MonotoneOn (fun t ↦ B t - rem t) (Set.Icc 0 β) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 β)
      (fun t _ ↦ ((hB_deriv t).sub (hrem_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hB_deriv t).sub (hrem_deriv t)).hasDerivWithinAt)
      fun t ht ↦ by linarith [(abs_le.1 (hφ'_diff_bound t (interior_subset ht))).2]
  have hmono_add : MonotoneOn (fun t ↦ B t + rem t) (Set.Icc 0 β) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 β)
      (fun t _ ↦ ((hB_deriv t).add (hrem_deriv t)).continuousAt.continuousWithinAt)
      (fun t _ ↦ ((hB_deriv t).add (hrem_deriv t)).hasDerivWithinAt)
      fun t ht ↦ by linarith [(abs_le.1 (hφ'_diff_bound t (interior_subset ht))).1]
  have h1 := hmono_sub (left_mem_Icc.mpr hβ_pos.le) (right_mem_Icc.mpr hβ_pos.le) hβ_pos.le
  have h2 := hmono_add (left_mem_Icc.mpr hβ_pos.le) (right_mem_Icc.mpr hβ_pos.le) hβ_pos.le
  have hB0 : B 0 = 0 := by simp [B]
  have hrem0 : rem 0 = 0 := by simp [rem]
  change B 0 - rem 0 ≤ B β - rem β at h1
  change B 0 + rem 0 ≤ B β + rem β at h2
  rw [hB0, hrem0] at h1 h2
  have hφ0 : φ 0 = P.c x j := by simp [φ]
  have hle_rem : |rem β| ≤ B β := abs_le.2 ⟨by linarith, by linarith⟩
  change |P.c (x + β • d) j - (P.c x j + β * φ' 0)| ≤ β ^ 2 * Hc * ‖d‖ ^ 2
  simpa [rem, φ, B, hφ0] using hle_rem

/-- Counterexample showing that the literal feasible-point quadratic-form bound of
`Algorithm2.tex:14-16` does not imply `BoxEqProblem.HasBoundedConstraintHessian` or the
second-order Taylor remainder bound used in Lemma 3.4 and Lemma 3.12: on `[0, 1]` with
`c_0(x) = x_0 + x_0^2`, the unique feasible point is `0`, so the feasible-point Hessian bound
holds with `Hc = 0`, yet `HasBoundedConstraintHessian 0` and the Taylor remainder bound fail at
`x = 1`, `d = -2 / 3`, `β = 1`. -/
theorem exists_feasible_hessian_bound_zero_not_taylor :
    ∃ (P : BoxEqProblem 1 1) (x d : EuclideanSpace ℝ (Fin 1)),
      (∀ j : Fin 1, ContDiff ℝ 2 (fun z ↦ P.c z j)) ∧
      (∀ j : Fin 1, ∀ z ∈ P.feasibleSet,
        (1 / 2 : ℝ) * |fderiv ℝ (fderiv ℝ (fun w ↦ P.c w j)) z z z| ≤ 0 * ‖z‖ ^ 2) ∧
      ¬ P.HasBoundedConstraintHessian 0 ∧
      x ∈ zeroBox P.xUpper ∧
      x + d ∈ zeroBox P.xUpper ∧
      (∀ j : Fin 1, P.c x j + ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ = 0) ∧
      ¬ (|P.c (x + (1 : ℝ) • d) 0 -
          (P.c x 0 + (1 : ℝ) * ⟪∇ (fun z ↦ P.c z 0) x, d⟫_ℝ)| ≤
        (1 : ℝ) ^ 2 * 0 * ‖d‖ ^ 2) := by
  let P : BoxEqProblem 1 1 :=
    { r := fun _ ↦ 0
      c := fun z _ ↦ z 0 + (z 0) ^ 2
      xUpper := WithLp.toLp 2 ![1] }
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let d : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-(2 / 3 : ℝ)]
  have hx : x ∈ zeroBox P.xUpper := by
    rw [mem_zeroBox_iff]; intro i; fin_cases i; norm_num [P, x]
  have hxd : x + d ∈ zeroBox P.xUpper := by
    rw [mem_zeroBox_iff]; intro i; fin_cases i
    change 0 ≤ (1 : ℝ) + -(2 / 3) ∧ (1 : ℝ) + -(2 / 3) ≤ 1; norm_num
  have hgrad_x : ∇ (fun z : EuclideanSpace ℝ (Fin 1) ↦ P.c z 0) x = WithLp.toLp 2 ![3] := by
    have hL : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ P.c z 0)
        (innerSL ℝ (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1))) x := by
      have hp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := x)
      have hsq : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (z 0) ^ 2)
          ((2 * x 0) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) x := by
        simpa using hp.pow 2
      refine (hp.add hsq).congr_fderiv ?_
      ext v
      have hpv : (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) v = v 0 := rfl
      have hx0 : x 0 = 1 := rfl
      simp only [add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
        Matrix.cons_val_zero]
      rw [hpv, hx0]
      change v 0 + 2 * 1 * v 0 = v 0 * (3 : ℝ); ring
    rw [gradient, hL.fderiv, innerSL_eq_toDual', LinearIsometryEquiv.symm_apply_apply]
  have hlin : ∀ j : Fin 1, P.c x j + ⟪∇ (fun z ↦ P.c z j) x, d⟫_ℝ = 0 := fun j ↦ by
    fin_cases j
    rw [hgrad_x, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]
    have hx0 : x 0 = 1 := rfl
    have hd0 : d 0 = -(2 / 3 : ℝ) := rfl
    have h3 : (WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) 0 = 3 := rfl
    change (x 0 + (x 0) ^ 2) + d 0 * star ((WithLp.toLp 2 ![3] : EuclideanSpace ℝ (Fin 1)) 0) = 0
    rw [hx0, hd0, h3, star_trivial]; norm_num
  have hnot : ¬ (|P.c (x + (1 : ℝ) • d) 0 -
      (P.c x 0 + (1 : ℝ) * ⟪∇ (fun z ↦ P.c z 0) x, d⟫_ℝ)| ≤
      (1 : ℝ) ^ 2 * 0 * ‖d‖ ^ 2) := by
    rw [one_smul, one_mul, hlin 0, sub_zero, mul_zero, zero_mul]
    have hval : P.c (x + d) 0 = 4 / 9 := by
      change ((1 : ℝ) + -(2 / 3)) + ((1 : ℝ) + -(2 / 3)) ^ 2 = 4 / 9; norm_num
    rw [hval]; norm_num
  refine ⟨P, x, d, fun j ↦ ?_, fun j z hz ↦ ?_,
    fun hHc0 ↦ hnot (hHc0.abs_c_add_smul_sub_le hx hxd zero_le_one le_rfl 0),
    hx, hxd, hlin, hnot⟩
  · have hp : ContDiff ℝ 2 (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact hp.add (hp.pow 2)
  · have hz0 : z = 0 := by
      rcases ((BoxEqProblem.isFeasible_iff P z).1 (P.mem_feasibleSet_iff.1 hz)) with ⟨hc0, hbox⟩
      have h0 : z 0 + (z 0) ^ 2 = 0 := congrFun hc0 j
      have hnn : 0 ≤ z 0 := ((mem_zeroBox_iff.1 hbox) 0).1
      have hz0_val : z 0 = 0 := by nlinarith
      ext i; fin_cases i; exact hz0_val
    subst hz0; simp

end Assumptions

/-! ### 2. Quadratic Bundle Model, Subproblem, KKT Equivalence, and Finite Termination -/

section BundleSubproblem

/-- Quadratic model $\phi_k(x) = r(x_k) + g_k^T(x - x_k) + \frac{1}{2}\alpha_k \|x - x_k\|^2$
in the primal decision variable `x`. -/
noncomputable def bundleQuadModelX {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  r xk + ⟪gk, x - xk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖x - xk‖ ^ 2

/-- Definitional unfolding of `bundleQuadModelX`. -/
theorem bundleQuadModelX_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bundleQuadModelX r xk gk αk x =
      r xk + ⟪gk, x - xk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖x - xk‖ ^ 2 := by rfl

@[simp, grind =]
theorem bundleQuadModelX_apply {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bundleQuadModelX r xk gk αk x =
      r xk + ⟪gk, x - xk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖x - xk‖ ^ 2 := by rfl

/-- Step-variable quadratic model $\Phi_k(d) = r_k + g_k^T d + \frac{1}{2}\alpha_k \|d\|^2$. -/
noncomputable def bundleQuadModel {n : ℕ} (rk : ℝ) (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) : ℝ :=
  rk + ⟪gk, d⟫_ℝ + (1 / 2 : ℝ) * αk * ‖d‖ ^ 2

/-- Definitional unfolding of `bundleQuadModel`. -/
theorem bundleQuadModel_def {n : ℕ} (rk : ℝ) (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    bundleQuadModel rk gk αk d = rk + ⟪gk, d⟫_ℝ + (1 / 2 : ℝ) * αk * ‖d‖ ^ 2 := by rfl

@[simp, grind =]
theorem bundleQuadModel_apply {n : ℕ} (rk : ℝ) (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (d : EuclideanSpace ℝ (Fin n)) :
    bundleQuadModel rk gk αk d = rk + ⟪gk, d⟫_ℝ + (1 / 2 : ℝ) * αk * ‖d‖ ^ 2 := by rfl

/-- Reformulation identity `bundleQuadModelX r xk gk αk x = bundleQuadModel (r xk) gk αk (x - xk)`.
-/
theorem bundleQuadModelX_eq_bundleQuadModel {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    bundleQuadModelX r xk gk αk x = bundleQuadModel (r xk) gk αk (x - xk) := by rfl

/-- Exact zero-order model value `bundleQuadModel rk gk αk 0 = rk`. -/
theorem bundleQuadModel_zero {n : ℕ} (rk : ℝ) (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) :
    bundleQuadModel rk gk αk 0 = rk := by
  simp

/-- Exact Fréchet gradient of `bundleQuadModel rk gk αk` at arbitrary `d`: `gk + αk • d`. -/
theorem hasGradientAt_bundleQuadModel {n : ℕ} (rk : ℝ)
    (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (d : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (bundleQuadModel rk gk αk) (gk + αk • d) d := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero,
    Asymptotics.isLittleO_iff]
  intro ε hε
  by_cases hα : αk = 0
  · refine Filter.mem_of_superset Filter.univ_mem fun h _ ↦ ?_
    have hrem : bundleQuadModel rk gk αk (d + h) - bundleQuadModel rk gk αk d -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gk + αk • d)) h = 0 := by
      simp [bundleQuadModel_apply, hα, InnerProductSpace.toDual_apply_apply, inner_add_right]
    change ‖bundleQuadModel rk gk αk (d + h) - bundleQuadModel rk gk αk d -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gk + αk • d)) h‖ ≤ ε * ‖h‖
    rw [hrem, norm_zero]
    positivity
  · let δ : ℝ := ε / ((1 / 2 : ℝ) * |αk|)
    have hδ : 0 < δ := div_pos hε (by positivity)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hδ] with h hh
    have hh_lt : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
    have hrem : bundleQuadModel rk gk αk (d + h) - bundleQuadModel rk gk αk d -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gk + αk • d)) h =
        (1 / 2 : ℝ) * αk * ‖h‖ ^ 2 := by
      rw [bundleQuadModel_apply, bundleQuadModel_apply, InnerProductSpace.toDual_apply_apply,
        inner_add_right, inner_add_left, real_inner_smul_left, norm_add_sq_real]
      ring
    change ‖bundleQuadModel rk gk αk (d + h) - bundleQuadModel rk gk αk d -
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (gk + αk • d)) h‖ ≤ ε * ‖h‖
    rw [hrem, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_sq]
    have hmul : (1 / 2 : ℝ) * |αk| * ‖h‖ ≤ ε := by
      have h1 : (1 / 2 : ℝ) * |αk| * ‖h‖ ≤ (1 / 2 : ℝ) * |αk| * δ :=
        mul_le_mul_of_nonneg_left hh_lt.le (by positivity)
      have h2 : (1 / 2 : ℝ) * |αk| * δ = ε := by
        dsimp [δ]; field_simp
      linarith
    calc (1 / 2 : ℝ) * |αk| * ‖h‖ ^ 2
        = ((1 / 2 : ℝ) * |αk| * ‖h‖) * ‖h‖ := by ring
      _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg h)

/-- Exact Fréchet gradient of `bundleQuadModel rk gk αk` at `0`: `HasGradientAt ... gk 0`. -/
theorem hasGradientAt_bundleQuadModel_zero {n : ℕ} (rk : ℝ)
    (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) :
    HasGradientAt (bundleQuadModel rk gk αk) gk 0 := by
  simpa using hasGradientAt_bundleQuadModel rk gk αk 0

/-- Feasibility predicate for the linearized quadratic bundle subproblem at `xk`: linearized
equalities `c_j(xk) + ⟪∇ c_j(xk), d⟫ = 0` and box bounds `-xk ≤ d ≤ xUpper - xk` (equivalently
`xk + d ∈ zeroBox P.xUpper`). -/
def IsBundleSubproblemFeasible {n m : ℕ} (P : BoxEqProblem n m)
    (xk d : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ j : Fin m, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ = 0) ∧
    (∀ i : Fin n, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i)

/-- Definitional unfolding of `IsBundleSubproblemFeasible`. -/
theorem isBundleSubproblemFeasible_def {n m : ℕ} (P : BoxEqProblem n m)
    (xk d : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemFeasible P xk d =
      ((∀ j : Fin m, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ = 0) ∧
        (∀ i : Fin n, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i)) := by rfl

@[grind =]
theorem isBundleSubproblemFeasible_iff {n m : ℕ} (P : BoxEqProblem n m)
    (xk d : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemFeasible P xk d ↔
      (∀ j : Fin m, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ = 0) ∧
        (∀ i : Fin n, -xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i) := Iff.rfl

/-- Box reformulation: `-xk i ≤ d i ∧ d i ≤ P.xUpper i - xk i` holds iff
`xk + d ∈ zeroBox P.xUpper`. -/
theorem isBundleSubproblemFeasible_iff_add_mem_zeroBox {n m : ℕ} (P : BoxEqProblem n m)
    (xk d : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemFeasible P xk d ↔
      (∀ j : Fin m, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ = 0) ∧
        xk + d ∈ zeroBox P.xUpper := by
  rw [isBundleSubproblemFeasible_iff, mem_zeroBox_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  simp only [PiLp.add_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Global primal optimality predicate for the linearized quadratic bundle subproblem. -/
def IsBundleSubproblemOpt {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) : Prop :=
  IsBundleSubproblemFeasible P xk dk ∧
    ∀ d : EuclideanSpace ℝ (Fin n), IsBundleSubproblemFeasible P xk d →
      bundleQuadModel (P.r xk) gk αk dk ≤ bundleQuadModel (P.r xk) gk αk d

/-- Definitional unfolding of `IsBundleSubproblemOpt`. -/
theorem isBundleSubproblemOpt_def {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemOpt P xk gk αk dk =
      (IsBundleSubproblemFeasible P xk dk ∧
        ∀ d : EuclideanSpace ℝ (Fin n), IsBundleSubproblemFeasible P xk d →
          bundleQuadModel (P.r xk) gk αk dk ≤ bundleQuadModel (P.r xk) gk αk d) := by rfl

@[grind =]
theorem isBundleSubproblemOpt_iff {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemOpt P xk gk αk dk ↔
      IsBundleSubproblemFeasible P xk dk ∧
        ∀ d : EuclideanSpace ℝ (Fin n), IsBundleSubproblemFeasible P xk d →
          bundleQuadModel (P.r xk) gk αk dk ≤ bundleQuadModel (P.r xk) gk αk d := Iff.rfl

/-- First-order KKT conditions for the linearized quadratic bundle subproblem: stationarity
`gk + αk • dk - (∑ j, lam j • ∇ c_j(xk)) - zetaL + zetaU = 0`, bound complementarity, linearized
equality complementarity, multiplier and bound nonnegativity, and linearized equality feasibility.
-/
def IsBundleSubproblemKKT {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (lam : Fin m → ℝ)
    (zetaL zetaU : EuclideanSpace ℝ (Fin n)) : Prop :=
  gk + αk • dk - (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) - zetaL + zetaU = 0 ∧
    (∀ i, zetaU i * (dk i - (P.xUpper i - xk i)) = 0) ∧
    (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
    (∀ j, lam j * (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) = 0) ∧
    (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ dk i - (-xk i) ∧ 0 ≤ P.xUpper i - xk i - dk i) ∧
    (∀ j, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = 0)

/-- Definitional unfolding of `IsBundleSubproblemKKT`. -/
theorem isBundleSubproblemKKT_def {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (lam : Fin m → ℝ)
    (zetaL zetaU : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU =
      (gk + αk • dk - (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) - zetaL + zetaU = 0 ∧
        (∀ i, zetaU i * (dk i - (P.xUpper i - xk i)) = 0) ∧
        (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
        (∀ j, lam j * (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) = 0) ∧
        (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ dk i - (-xk i) ∧ 0 ≤ P.xUpper i - xk i - dk i) ∧
        (∀ j, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = 0)) := by rfl

@[grind =]
theorem isBundleSubproblemKKT_iff {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk : ℝ) (lam : Fin m → ℝ)
    (zetaL zetaU : EuclideanSpace ℝ (Fin n)) :
    IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU ↔
      gk + αk • dk - (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) - zetaL + zetaU = 0 ∧
        (∀ i, zetaU i * (dk i - (P.xUpper i - xk i)) = 0) ∧
        (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
        (∀ j, lam j * (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) = 0) ∧
        (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ dk i - (-xk i) ∧ 0 ≤ P.xUpper i - xk i - dk i) ∧
        (∀ j, P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ = 0) := Iff.rfl

/-- Equivalence between the step-variable bound complementarity conditions and the shifted
trial-point form in terms of `xk + dk` and `xUpper`. -/
theorem isBundleSubproblemKKT_bound_iff {n : ℕ}
    (xUpper xk dk zetaL zetaU : EuclideanSpace ℝ (Fin n)) :
    ((∀ i, zetaU i * (dk i - (xUpper i - xk i)) = 0) ∧
      (∀ i, zetaL i * (dk i - (-xk i)) = 0) ∧
      (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ dk i - (-xk i) ∧ 0 ≤ xUpper i - xk i - dk i)) ↔
    ((∀ i, zetaU i * ((xk i + dk i) - xUpper i) = 0) ∧
      (∀ i, zetaL i * (xk i + dk i) = 0) ∧
      (∀ i, 0 ≤ zetaL i ∧ 0 ≤ zetaU i ∧ 0 ≤ xk i + dk i ∧ 0 ≤ xUpper i - (xk i + dk i))) := by
  refine and_congr ?_ (and_congr ?_ ?_) <;> refine forall_congr' fun i ↦ ?_
  · rw [show dk i - (xUpper i - xk i) = (xk i + dk i) - xUpper i by ring]
  · rw [show dk i - (-xk i) = xk i + dk i by ring]
  · rw [show dk i - (-xk i) = xk i + dk i by ring,
      show xUpper i - xk i - dk i = xUpper i - (xk i + dk i) by ring]

/-- Every tuple satisfying `IsBundleSubproblemKKT` is primal feasible for the subproblem. -/
theorem IsBundleSubproblemKKT.feasible {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} {lam : Fin m → ℝ}
    {zetaL zetaU : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU) :
    IsBundleSubproblemFeasible P xk dk :=
  ⟨hkkt.2.2.2.2.2, fun i ↦ ⟨by linarith [(hkkt.2.2.2.2.1 i).2.2.1],
    by linarith [(hkkt.2.2.2.2.1 i).2.2.2]⟩⟩

/-- Every global minimizer of `bundleQuadModel` over the feasible polyhedron is uniquely determined
and exists whenever `0 < αk` and the subproblem feasible set is nonempty. -/
theorem eq_of_isBundleSubproblemOpt {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk d₁ d₂ : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hα : 0 < αk)
    (hd₁ : IsBundleSubproblemOpt P xk gk αk d₁)
    (hd₂ : IsBundleSubproblemOpt P xk gk αk d₂) : d₁ = d₂ := by
  by_contra hne
  have hconv : Convex ℝ {d : EuclideanSpace ℝ (Fin n) | IsBundleSubproblemFeasible P xk d} := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · simp only [inner_add_right, inner_smul_right]
      have h1 := congr_arg (a * ·) (hu.1 j)
      have h2 := congr_arg (b * ·) (hv.1 j)
      have hab1 : a * P.c xk j + b * P.c xk j = P.c xk j := by rw [← add_mul, hab, one_mul]
      linarith
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hL : a * (-xk i) + b * (-xk i) = -xk i := by rw [← add_mul, hab, one_mul]
      have hU : a * (P.xUpper i - xk i) + b * (P.xUpper i - xk i) = P.xUpper i - xk i := by
        rw [← add_mul, hab, one_mul]
      exact ⟨by nlinarith [(hu.2 i).1, (hv.2 i).1], by nlinarith [(hu.2 i).2, (hv.2 i).2]⟩
  have hm_feas : IsBundleSubproblemFeasible P xk ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) :=
    hconv hd₁.1 hd₂.1 (by norm_num) (by norm_num) (by norm_num)
  have hmid : bundleQuadModel (P.r xk) gk αk ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂) =
      (1 / 2 : ℝ) * bundleQuadModel (P.r xk) gk αk d₁ +
        (1 / 2 : ℝ) * bundleQuadModel (P.r xk) gk αk d₂ -
        (1 / 8 : ℝ) * αk * ‖d₁ - d₂‖ ^ 2 := by
    rw [bundleQuadModel_apply, bundleQuadModel_apply, bundleQuadModel_apply, inner_add_right,
      inner_smul_right, inner_smul_right]
    have hnorm : ‖(1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂‖ ^ 2 =
        (1 / 2 : ℝ) * ‖d₁‖ ^ 2 + (1 / 2 : ℝ) * ‖d₂‖ ^ 2 - (1 / 4 : ℝ) * ‖d₁ - d₂‖ ^ 2 := by
      have h1 : (1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂ = (1 / 2 : ℝ) • (d₁ + d₂) := by
        rw [smul_add]
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow,
        norm_add_sq_real, norm_sub_sq_real]
      ring
    rw [hnorm]
    ring
  have hpos : 0 < (1 / 8 : ℝ) * αk * ‖d₁ - d₂‖ ^ 2 := by
    have hnorm_pos : 0 < ‖d₁ - d₂‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  have heq : bundleQuadModel (P.r xk) gk αk d₁ = bundleQuadModel (P.r xk) gk αk d₂ :=
    le_antisymm (hd₁.2 d₂ hd₂.1) (hd₂.2 d₁ hd₁.1)
  linarith [hd₁.2 _ hm_feas]

/-- Existence and uniqueness of the optimal step `dk` to the quadratic bundle subproblem whenever
`0 < αk` and the linearized feasible set is nonempty. -/
theorem existsUnique_isBundleSubproblemOpt {n m : ℕ} (P : BoxEqProblem n m)
    (xk gk : EuclideanSpace ℝ (Fin n)) {αk : ℝ} (hα : 0 < αk)
    (hfeas : ∃ d₀ : EuclideanSpace ℝ (Fin n), IsBundleSubproblemFeasible P xk d₀) :
    ∃! dk : EuclideanSpace ℝ (Fin n), IsBundleSubproblemOpt P xk gk αk dk := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := {d | IsBundleSubproblemFeasible P xk d}
  have hS_ne : S.Nonempty := hfeas
  have hS_closed : IsClosed S := by
    have heq : S = (⋂ j : Fin m, {d : EuclideanSpace ℝ (Fin n) |
        P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ = 0}) ∩
        EuclideanSpace.box (-xk) (P.xUpper - xk) := by
      ext d
      simp only [S, mem_ofPred_eq, isBundleSubproblemFeasible_iff, mem_inter_iff, mem_iInter,
        EuclideanSpace.mem_box, Set.mem_Icc, Pi.neg_apply, Pi.sub_apply]
    rw [heq]
    refine (isClosed_iInter fun j ↦ isClosed_eq
      (continuous_const.add (continuous_const.inner continuous_id)) continuous_const).inter
      (EuclideanSpace.isClosed_box _ _)
  have hS_compact : IsCompact S := by
    have hsub : S ⊆ EuclideanSpace.box (-xk) (P.xUpper - xk) := fun d hd ↦
      EuclideanSpace.mem_box.2 fun i ↦ ⟨(hd.2 i).1, (hd.2 i).2⟩
    exact (EuclideanSpace.isCompact_box (-xk) (P.xUpper - xk)).of_isClosed_subset hS_closed hsub
  have hcont_obj : Continuous (bundleQuadModel (P.r xk) gk αk) :=
    ((continuous_const.add (continuous_const.inner continuous_id)).add
      (continuous_const.mul (continuous_norm.pow 2)))
  obtain ⟨dk, hdkS, hmin⟩ := hS_compact.exists_isMinOn hS_ne hcont_obj.continuousOn
  exact ⟨dk, ⟨hdkS, fun d hd ↦ hmin hd⟩,
    fun d₁ hd₁ ↦ eq_of_isBundleSubproblemOpt hα hd₁ ⟨hdkS, fun d hd ↦ hmin hd⟩⟩

/-- **KKT sufficiency for the quadratic bundle subproblem**: for `0 ≤ αk`, any tuple
`(dk, lam, zetaL, zetaU)` satisfying `IsBundleSubproblemKKT` attains global primal optimality
`IsBundleSubproblemOpt`. -/
theorem isBundleSubproblemOpt_of_isBundleSubproblemKKT {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hα : 0 ≤ αk) {lam : Fin m → ℝ}
    {zetaL zetaU : EuclideanSpace ℝ (Fin n)}
    (hkkt : IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU) :
    IsBundleSubproblemOpt P xk gk αk dk := by
  refine ⟨hkkt.feasible, fun d hd ↦ ?_⟩
  have hstat : gk + αk • dk = (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) + zetaL - zetaU := by
    have h := hkkt.1
    rw [← sub_eq_zero]
    rw [← h]
    abel
  have hdiff_quad : bundleQuadModel (P.r xk) gk αk d - bundleQuadModel (P.r xk) gk αk dk =
      ⟪gk + αk • dk, d - dk⟫_ℝ + (1 / 2 : ℝ) * αk * ‖d - dk‖ ^ 2 := by
    rw [bundleQuadModel_apply, bundleQuadModel_apply, inner_add_left, inner_sub_right,
      inner_sub_right, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      norm_sub_sq_real, real_inner_comm dk d]
    ring
  have hlin_c : ⟪∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk, d - dk⟫_ℝ = 0 := by
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [real_inner_smul_left, inner_sub_right]
    have hd_eq := hd.1 j
    have hdk_eq := hkkt.2.2.2.2.2 j
    rw [show ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ - ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ =
        (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, d⟫_ℝ) -
        (P.c xk j + ⟪∇ (fun z ↦ P.c z j) xk, dk⟫_ℝ) by ring, hd_eq, hdk_eq, sub_self, mul_zero]
  have hlin_box : 0 ≤ ⟪zetaL - zetaU, d - dk⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, PiLp.sub_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hUi : -(zetaU i * (d i - dk i)) ≥ 0 := by
      rcases eq_or_ne (zetaU i) 0 with h0 | hne
      · simp [h0]
      · have hact : dk i = P.xUpper i - xk i :=
          sub_eq_zero.1 ((mul_eq_zero.1 (hkkt.2.1 i)).resolve_left hne)
        have hle : d i - dk i ≤ 0 := by linarith [(hd.2 i).2, hact]
        exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hkkt.2.2.2.2.1 i).2.1 hle)
    have hLi : zetaL i * (d i - dk i) ≥ 0 := by
      rcases eq_or_ne (zetaL i) 0 with h0 | hne
      · simp [h0]
      · have hact : dk i = -xk i :=
          sub_eq_zero.1 ((mul_eq_zero.1 (hkkt.2.2.1 i)).resolve_left hne)
        have hge : 0 ≤ d i - dk i := by linarith [(hd.2 i).1, hact]
        exact mul_nonneg (hkkt.2.2.2.2.1 i).1 hge
    linarith
  have hinner_nn : 0 ≤ ⟪gk + αk • dk, d - dk⟫_ℝ := by
    rw [hstat, add_sub_assoc, inner_add_left, hlin_c, zero_add]
    exact hlin_box
  have hquad_nn : 0 ≤ (1 / 2 : ℝ) * αk * ‖d - dk‖ ^ 2 := by positivity
  linarith

private lemma inner_grad_nonneg_of_feasibleRay {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {S : Set E} {F : E → ℝ} {x₀ g : E}
    (hx₀ : x₀ ∈ S) (hS : Convex ℝ S) (hmin : ∀ d ∈ S, F x₀ ≤ F d)
    (hgrad : HasGradientAt F g x₀) {v : E} (hv : ∃ α : ℝ, 0 < α ∧ x₀ + α • v ∈ S) :
    0 ≤ ⟪g, v⟫_ℝ := by
  by_contra! hneg
  obtain ⟨α, hα_pos, hα_mem⟩ := hv
  let φ : ℝ → ℝ := fun t ↦ F (x₀ + t • v)
  have hline : HasDerivAt (fun t : ℝ ↦ x₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x₀
  have hφ : HasDerivAt φ ⟪g, v⟫_ℝ 0 := by
    change HasDerivAt (F ∘ fun t : ℝ ↦ x₀ + t • v) _ 0
    have hgrad0 : HasFDerivAt F (InnerProductSpace.toDual ℝ E g) (x₀ + (0 : ℝ) • v) := by
      simpa using hgrad.hasFDerivAt
    have h1 := hgrad0.comp_hasDerivAt 0 hline
    simpa [InnerProductSpace.toDual_apply_apply] using h1
  have htend : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (𝓝[>] (0 : ℝ)) (𝓝 ⟪g, v⟫_ℝ) := by
    have h1 := hφ.tendsto_slope_zero_right
    simpa [slope_def_field, φ, div_eq_inv_mul] using h1
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), (φ t - φ 0) / t < 0 :=
    htend.eventually (Iio_mem_nhds hneg)
  have hIoi : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hltα : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < α :=
    nhdsWithin_le_nhds (Iio_mem_nhds hα_pos)
  obtain ⟨t, ht_lt, ht_pos, ht_ltα⟩ := (hev.and (hIoi.and hltα)).exists
  have hmem : x₀ + t • v ∈ S := by
    have hcombo : (1 - t / α) • x₀ + (t / α) • (x₀ + α • v) = x₀ + t • v := by
      rw [sub_smul, one_smul, smul_add, smul_smul, div_mul_cancel₀ _ hα_pos.ne']
      abel
    rw [← hcombo]
    have hr0 : 0 ≤ t / α := div_nonneg ht_pos.le hα_pos.le
    have hr1 : t / α ≤ 1 := (div_le_one hα_pos).2 ht_ltα.le
    exact hS hx₀ hα_mem (sub_nonneg.2 hr1) hr0 (sub_add_cancel 1 (t / α))
  have hle : φ 0 ≤ φ t := by simpa [φ] using hmin (x₀ + t • v) hmem
  have hquot_nn : 0 ≤ (φ t - φ 0) / t := div_nonneg (sub_nonneg.2 hle) ht_pos.le
  linarith

/-- **KKT necessity for the quadratic bundle subproblem**: any primal minimizer `dk` of
`IsBundleSubproblemOpt P xk gk αk dk` admits multipliers `(lam, zetaL, zetaU)` satisfying
`IsBundleSubproblemKKT P xk gk αk dk lam zetaL zetaU`, proved directly via finite-cone algebraic
bipolarity (`Submodule.FG.cone_dual_dual_flip_id`). -/
theorem exists_isBundleSubproblemKKT_of_isBundleSubproblemOpt {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ}
    (hopt : IsBundleSubproblemOpt P xk gk αk dk) :
    ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
      IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  let S : Set E := {d | IsBundleSubproblemFeasible P xk d}
  have hS_conv : Convex ℝ S := by
    intro u hu v hv a b ha hb hab
    refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
    · simp only [inner_add_right, inner_smul_right]
      have h1 := congr_arg (a * ·) (hu.1 j)
      have h2 := congr_arg (b * ·) (hv.1 j)
      have hab1 : a * P.c xk j + b * P.c xk j = P.c xk j := by rw [← add_mul, hab, one_mul]
      linarith
    · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : a * (-xk i) ≤ a * u i := mul_le_mul_of_nonneg_left (hu.2 i).1 ha
      have h2 : b * (-xk i) ≤ b * v i := mul_le_mul_of_nonneg_left (hv.2 i).1 hb
      have h3 : a * u i ≤ a * (P.xUpper i - xk i) := mul_le_mul_of_nonneg_left (hu.2 i).2 ha
      have h4 : b * v i ≤ b * (P.xUpper i - xk i) := mul_le_mul_of_nonneg_left (hv.2 i).2 hb
      have hL : a * (-xk i) + b * (-xk i) = -xk i := by rw [← add_mul, hab, one_mul]
      have hU : a * (P.xUpper i - xk i) + b * (P.xUpper i - xk i) = P.xUpper i - xk i := by
        rw [← add_mul, hab, one_mul]
      exact ⟨by linarith, by linarith⟩
  have hstat : ∀ v : E, (∃ α : ℝ, 0 < α ∧ dk + α • v ∈ S) → 0 ≤ ⟪gk + αk • dk, v⟫_ℝ :=
    fun v hv ↦ inner_grad_nonneg_of_feasibleRay hopt.1 hS_conv hopt.2
      (hasGradientAt_bundleQuadModel (P.r xk) gk αk dk) hv
  let I_L := {i : Fin n // dk i = -xk i}
  let I_U := {i : Fin n // dk i = P.xUpper i - xk i}
  let gen : Fin m ⊕ Fin m ⊕ I_L ⊕ I_U → E :=
    Sum.elim (fun j ↦ ∇ (fun z ↦ P.c z j) xk)
      (Sum.elim (fun j ↦ -∇ (fun z ↦ P.c z j) xk)
        (Sum.elim (fun i ↦ EuclideanSpace.single i.1 (1 : ℝ))
          (fun i ↦ -EuclideanSpace.single i.1 (1 : ℝ))))
  let C : PointedCone ℝ E := PointedCone.hull ℝ (Set.range gen)
  have hCFG : C.FG := Submodule.fg_span (Set.finite_range gen)
  have hmemC : gk + αk • dk ∈ C := by
    rw [← hCFG.cone_dual_dual_flip_id]
    intro φ hφ
    have hφ_nonneg : ∀ k, 0 ≤ φ (gen k) := fun k ↦ hφ (PointedCone.subset_hull ⟨k, rfl⟩)
    let z : E := (InnerProductSpace.toDual ℝ E).symm φ.toContinuousLinearMap
    have hφ_eq : ∀ v : E, φ v = ⟪z, v⟫_ℝ := fun v ↦ by
      have h1 : (InnerProductSpace.toDual ℝ E) z v = φ.toContinuousLinearMap v := by simp [z]
      simpa [InnerProductSpace.toDual_apply_apply] using h1.symm
    have hz_eq : ∀ j : Fin m, ⟪∇ (fun z ↦ P.c z j) xk, z⟫_ℝ = 0 := fun j ↦ by
      have h1 := hφ_nonneg (Sum.inl j)
      have h2 := hφ_nonneg (Sum.inr (Sum.inl j))
      rw [hφ_eq, show gen (Sum.inl j) = ∇ (fun z ↦ P.c z j) xk from rfl,
        real_inner_comm] at h1
      rw [hφ_eq, show gen (Sum.inr (Sum.inl j)) = -∇ (fun z ↦ P.c z j) xk from rfl,
        inner_neg_right, real_inner_comm] at h2
      linarith
    have hz_L : ∀ i : Fin n, dk i = -xk i → 0 ≤ z i := fun i hi ↦ by
      have h1 := hφ_nonneg (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩)))
      rw [hφ_eq, show gen (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))) =
        EuclideanSpace.single i (1 : ℝ) from rfl, EuclideanSpace.inner_single_right] at h1
      simpa using h1
    have hz_U : ∀ i : Fin n, dk i = P.xUpper i - xk i → z i ≤ 0 := fun i hi ↦ by
      have h1 := hφ_nonneg (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩)))
      rw [hφ_eq, show gen (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩))) =
        -EuclideanSpace.single i (1 : ℝ) from rfl, inner_neg_right,
        EuclideanSpace.inner_single_right] at h1
      simpa using h1
    have hz_cone : ∃ α : ℝ, 0 < α ∧ dk + α • z ∈ S := by
      have hpos_i : ∀ i : Fin n, ∃ t > (0 : ℝ),
          -xk i ≤ dk i + t * z i ∧ dk i + t * z i ≤ P.xUpper i - xk i := fun i ↦ by
        rcases eq_or_lt_of_le (hopt.1.2 i).1 with hL | hL
        · have hzi := hz_L i hL.symm
          rcases eq_or_lt_of_le (hopt.1.2 i).2 with hU | hU
          · have hzi' := hz_U i hU
            have hzi0 : z i = 0 := le_antisymm hzi' hzi
            exact ⟨1, one_pos, by linarith, by linarith⟩
          · by_cases hzp : z i = 0
            · exact ⟨1, one_pos, by linarith, by linarith⟩
            · have hz_pos : 0 < z i := lt_of_le_of_ne hzi (Ne.symm hzp)
              refine ⟨(P.xUpper i - xk i - dk i) / z i, div_pos (sub_pos.2 hU) hz_pos, ?_, ?_⟩
              · rw [div_mul_cancel₀ _ hzp]; linarith [hU]
              · rw [div_mul_cancel₀ _ hzp]; linarith
        · rcases eq_or_lt_of_le (hopt.1.2 i).2 with hU | hU
          · have hzi := hz_U i hU
            by_cases hzn : z i = 0
            · exact ⟨1, one_pos, by linarith, by linarith⟩
            · have hz_neg : z i < 0 := lt_of_le_of_ne hzi hzn
              refine ⟨(-xk i - dk i) / z i, div_pos_of_neg_of_neg (sub_neg.2 hL) hz_neg, ?_, ?_⟩
              · rw [div_mul_cancel₀ _ hzn]; linarith
              · rw [div_mul_cancel₀ _ hzn]; linarith [hL]
          · by_cases hzp : z i = 0
            · exact ⟨1, one_pos, by linarith, by linarith⟩
            · let ti : ℝ := min ((P.xUpper i - xk i - dk i) / |z i|) ((dk i - (-xk i)) / |z i|)
              have hti : 0 < ti := lt_min (div_pos (sub_pos.2 hU) (abs_pos.2 hzp))
                (div_pos (sub_pos.2 hL) (abs_pos.2 hzp))
              have hbd1 : ti * |z i| ≤ P.xUpper i - xk i - dk i := by
                have := min_le_left ((P.xUpper i - xk i - dk i) / |z i|) ((dk i - (-xk i)) / |z i|)
                calc ti * |z i| ≤ ((P.xUpper i - xk i - dk i) / |z i|) * |z i| :=
                      mul_le_mul_of_nonneg_right this (abs_nonneg _)
                  _ = P.xUpper i - xk i - dk i := div_mul_cancel₀ _ (abs_ne_zero.2 hzp)
              have hbd2 : ti * |z i| ≤ dk i - (-xk i) := by
                have := min_le_right ((P.xUpper i - xk i - dk i) / |z i|) ((dk i - (-xk i)) / |z i|)
                calc ti * |z i| ≤ ((dk i - (-xk i)) / |z i|) * |z i| :=
                      mul_le_mul_of_nonneg_right this (abs_nonneg _)
                  _ = dk i - (-xk i) := div_mul_cancel₀ _ (abs_ne_zero.2 hzp)
              have habs := abs_le.1 (show |ti * z i| ≤ ti * |z i| by
                rw [abs_mul, abs_of_pos hti])
              exact ⟨ti, hti, by linarith [habs.1], by linarith [habs.2]⟩
      choose ti hti_pos hti_L hti_U using hpos_i
      let tmin : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty then
        (Finset.univ : Finset (Fin n)).inf' h ti else 1
      have htmin_pos : 0 < tmin := by
        dsimp [tmin]; split_ifs with hne
        · rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hti_pos i
        · exact one_pos
      have htmin_le : ∀ i : Fin n, tmin ≤ ti i := fun i ↦ by
        dsimp [tmin]; split_ifs with hne
        · exact Finset.inf'_le _ (Finset.mem_univ i)
        · exact absurd ⟨i, Finset.mem_univ i⟩ hne
      refine ⟨tmin, htmin_pos, fun j ↦ ?_, fun i ↦ ?_⟩
      · rw [inner_add_right, inner_smul_right, hz_eq j, mul_zero, add_zero]
        exact hopt.1.1 j
      · have hL_i : -xk i ≤ dk i + ti i * z i := hti_L i
        have hU_i : dk i + ti i * z i ≤ P.xUpper i - xk i := hti_U i
        have hL_dk : -xk i ≤ dk i := (hopt.1.2 i).1
        have hU_dk : dk i ≤ P.xUpper i - xk i := (hopt.1.2 i).2
        have hcomb_eq : dk i + tmin * z i =
            (1 - tmin / ti i) * dk i + (tmin / ti i) * (dk i + ti i * z i) := by
          field_simp [(hti_pos i).ne']; ring
        have hr0 : 0 ≤ tmin / ti i := div_nonneg htmin_pos.le (hti_pos i).le
        have hr1 : tmin / ti i ≤ 1 := (div_le_one (hti_pos i)).2 (htmin_le i)
        change -xk i ≤ (dk + tmin • z) i ∧ (dk + tmin • z) i ≤ P.xUpper i - xk i
        rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hcomb_eq]
        exact ⟨by nlinarith, by nlinarith⟩
    rw [LinearMap.id_apply, hφ_eq, real_inner_comm]
    exact hstat z hz_cone
  obtain ⟨coeff, hcoeff⟩ := (Submodule.mem_span_range_iff_exists_fun (Nonneg ℝ)).mp hmemC
  let lam : Fin m → ℝ := fun j ↦
    (coeff (Sum.inl j) : ℝ) - (coeff (Sum.inr (Sum.inl j)) : ℝ)
  let zetaL : E := WithLp.toLp 2 fun i ↦
    if hi : dk i = -xk i then (coeff (Sum.inr (Sum.inr (Sum.inl ⟨i, hi⟩))) : ℝ) else 0
  let zetaU : E := WithLp.toLp 2 fun i ↦
    if hi : dk i = P.xUpper i - xk i then (coeff (Sum.inr (Sum.inr (Sum.inr ⟨i, hi⟩))) : ℝ) else 0
  have hsingle_sum : ∀ (v : Fin n → ℝ),
      ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) = WithLp.toLp 2 v := fun v ↦ by
    ext k
    change (∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ)).ofLp k = v k
    rw [WithLp.ofLp_sum]
    simp [Finset.sum_apply, Pi.single_apply]
  have hsum_L : ∑ i : I_L, (coeff (Sum.inr (Sum.inr (Sum.inl i))) : ℝ) •
      EuclideanSpace.single i.1 (1 : ℝ) = zetaL := by
    have hzL_filt : ∑ i : Fin n, (zetaL i) • EuclideanSpace.single i (1 : ℝ) = zetaL :=
      hsingle_sum (fun i ↦ zetaL i)
    rw [← hzL_filt]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ dk i = -xk i)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ dk i = -xk i),
        zetaL i • EuclideanSpace.single i (1 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot := (Finset.mem_filter.1 hi).2
        simp [zetaL, hnot]
    rw [hzero, add_zero]
    symm
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ dk i = -xk i),
          zetaL i • EuclideanSpace.single i (1 : ℝ)
        = ∑ i : I_L, zetaL i.1 • EuclideanSpace.single i.1 (1 : ℝ) :=
            Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ dk i = -xk i))
              (p := fun i : Fin n ↦ dk i = -xk i) (fun i ↦ by simp)
              (fun i ↦ zetaL i • EuclideanSpace.single i (1 : ℝ))
      _ = ∑ i : I_L, (coeff (Sum.inr (Sum.inr (Sum.inl i))) : ℝ) •
            EuclideanSpace.single i.1 (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [zetaL, i.2]
  have hsum_U : ∑ i : I_U, (coeff (Sum.inr (Sum.inr (Sum.inr i))) : ℝ) •
      (-EuclideanSpace.single i.1 (1 : ℝ)) = -zetaU := by
    have hzU_filt : ∑ i : Fin n, (zetaU i) • EuclideanSpace.single i (1 : ℝ) = zetaU :=
      hsingle_sum (fun i ↦ zetaU i)
    rw [← neg_inj, neg_neg, ← hzU_filt, ← Finset.sum_neg_distrib]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n ↦ dk i = P.xUpper i - xk i)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ dk i = P.xUpper i - xk i),
        zetaU i • EuclideanSpace.single i (1 : ℝ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hnot := (Finset.mem_filter.1 hi).2
        simp [zetaU, hnot]
    rw [hzero, add_zero]
    calc ∑ i : I_U, -((coeff (Sum.inr (Sum.inr (Sum.inr i))) : ℝ) •
            (-EuclideanSpace.single i.1 (1 : ℝ)))
        = ∑ i : I_U, (coeff (Sum.inr (Sum.inr (Sum.inr i))) : ℝ) •
            EuclideanSpace.single i.1 (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [smul_neg]
      _ = ∑ i : I_U, zetaU i.1 • EuclideanSpace.single i.1 (1 : ℝ) :=
            Finset.sum_congr rfl fun i _ ↦ by simp [zetaU, i.2]
      _ = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ dk i = P.xUpper i - xk i),
            zetaU i • EuclideanSpace.single i (1 : ℝ) :=
            (Finset.sum_subtype (Finset.univ.filter (fun i : Fin n ↦ dk i = P.xUpper i - xk i))
              (p := fun i : Fin n ↦ dk i = P.xUpper i - xk i) (fun i ↦ by simp)
              (fun i ↦ zetaU i • EuclideanSpace.single i (1 : ℝ))).symm
  have hsum_lam : ∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk =
      (∑ j : Fin m, (coeff (Sum.inl j) : ℝ) • ∇ (fun z ↦ P.c z j) xk) +
        ∑ j : Fin m, (coeff (Sum.inr (Sum.inl j)) : ℝ) • (-∇ (fun z ↦ P.c z j) xk) := by
    simp only [lam, smul_neg, Finset.sum_neg_distrib, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_smul]
  have hstat_eq : gk + αk • dk =
      (∑ j : Fin m, lam j • ∇ (fun z ↦ P.c z j) xk) + zetaL - zetaU := by
    have hsplit := hcoeff
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at hsplit
    change (∑ j : Fin m, (coeff (Sum.inl j) : ℝ) • ∇ (fun z ↦ P.c z j) xk) +
        ((∑ j : Fin m, (coeff (Sum.inr (Sum.inl j)) : ℝ) • (-∇ (fun z ↦ P.c z j) xk)) +
          ((∑ i : I_L, (coeff (Sum.inr (Sum.inr (Sum.inl i))) : ℝ) •
              EuclideanSpace.single i.1 (1 : ℝ)) +
            ∑ i : I_U, (coeff (Sum.inr (Sum.inr (Sum.inr i))) : ℝ) •
              (-EuclideanSpace.single i.1 (1 : ℝ)))) = gk + αk • dk at hsplit
    rw [hsum_L, hsum_U] at hsplit
    rw [← hsplit, hsum_lam]
    abel
  refine ⟨lam, zetaL, zetaU, ?_, fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, hopt.1.1⟩
  · rw [hstat_eq]; abel
  · dsimp only [zetaU]; split_ifs with hU
    · rw [hU, sub_self, mul_zero]
    · simp
  · dsimp only [zetaL]; split_ifs with hL
    · rw [hL, sub_self, mul_zero]
    · simp
  · rw [hopt.1.1 j, mul_zero]
  · refine ⟨?_, ?_, by linarith [(hopt.1.2 i).1], by linarith [(hopt.1.2 i).2]⟩
    · dsimp only [zetaL]; split_ifs with hL
      · exact (coeff _).2
      · exact le_rfl
    · dsimp only [zetaU]; split_ifs with hU
      · exact (coeff _).2
      · exact le_rfl

/-- Exact KKT equivalence for the quadratic bundle subproblem when `0 ≤ αk`. -/
theorem isBundleSubproblemOpt_iff_exists_kkt {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk dk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} (hα : 0 ≤ αk) :
    IsBundleSubproblemOpt P xk gk αk dk ↔
      ∃ (lam : Fin m → ℝ) (zetaL zetaU : EuclideanSpace ℝ (Fin n)),
        IsBundleSubproblemKKT P xk gk dk αk lam zetaL zetaU :=
  ⟨fun hopt ↦ exists_isBundleSubproblemKKT_of_isBundleSubproblemOpt hopt,
    fun ⟨_, _, _, hkkt⟩ ↦ isBundleSubproblemOpt_of_isBundleSubproblemKKT hα hkkt⟩

/-- Finite-step KKT termination: if `dk = 0` solves the linearized subproblem KKT system at `xk`
with `gk ∈ clarkeGradSubdiff P.r xk`, then `(xk, -lam, zetaL, zetaU)` is a Clarke KKT tuple for `P`
(in particular, `P.IsClarkeKKTPoint xk`). -/
theorem isClarkeKKTAt_of_bundleSubproblemKKT_zero {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk : EuclideanSpace ℝ (Fin n)} {αk : ℝ} {lam : Fin m → ℝ}
    {zetaL zetaU : EuclideanSpace ℝ (Fin n)}
    (hgk : gk ∈ VariationalAnalysis.clarkeGradSubdiff P.r xk)
    (hkkt : IsBundleSubproblemKKT P xk gk 0 αk lam zetaL zetaU) :
    P.IsClarkeKKTAt xk (-lam) zetaL zetaU := by
  rw [BoxEqProblem.isClarkeKKTAt_iff]
  refine ⟨⟨gk, hgk, ?_⟩, fun i ↦ ?_, fun i ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun i ↦ ?_⟩
  · have hstat := hkkt.1
    rw [smul_zero, add_zero] at hstat
    simpa [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sub_eq_add_neg, add_assoc] using hstat
  · simpa [sub_neg_eq_add, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hkkt.2.1 i
  · simpa using hkkt.2.2.1 i
  · simpa using hkkt.2.2.2.2.2 j
  · have hcj : P.c xk j = 0 := by simpa using hkkt.2.2.2.2.2 j
    simp [hcj]
  · refine ⟨(hkkt.2.2.2.2.1 i).1, (hkkt.2.2.2.2.1 i).2.1, ?_, ?_⟩
    · simpa using (hkkt.2.2.2.2.1 i).2.2.2
    · simpa using (hkkt.2.2.2.2.1 i).2.2.1

/-- Finite-step optimality corollary: if `dk = 0` is optimal for the linearized bundle subproblem
at `xk` with `gk ∈ clarkeGradSubdiff P.r xk`, then `P.IsClarkeKKTPoint xk`. -/
theorem isClarkeKKTPoint_of_bundleSubproblemOpt_zero {n m : ℕ} {P : BoxEqProblem n m}
    {xk gk : EuclideanSpace ℝ (Fin n)} {αk : ℝ}
    (hgk : gk ∈ VariationalAnalysis.clarkeGradSubdiff P.r xk)
    (hopt : IsBundleSubproblemOpt P xk gk αk 0) :
    P.IsClarkeKKTPoint xk := by
  obtain ⟨lam, zetaL, zetaU, hkkt⟩ := exists_isBundleSubproblemKKT_of_isBundleSubproblemOpt hopt
  rw [BoxEqProblem.isClarkeKKTPoint_iff]
  exact ⟨-lam, zetaL, zetaU, isClarkeKKTAt_of_bundleSubproblemKKT_zero hgk hkkt⟩

end BundleSubproblem

/-! ### 3. Merit Function, Ratios, Line Search, and Trajectory Semantics -/

section MeritAndTrajectory

/-- Exact $\ell_1$ merit function $\phi_{1,\theta}(x) = r(x) + \theta \|c(x)\|_1$. -/
noncomputable def bundleL1Merit {n m : ℕ} (P : BoxEqProblem n m) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  P.r x + θ * PaperLib.Matrix.vecL1Norm (P.c x)

/-- Definitional unfolding of `bundleL1Merit`. -/
theorem bundleL1Merit_def {n m : ℕ} (P : BoxEqProblem n m) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bundleL1Merit P θ x = P.r x + θ * PaperLib.Matrix.vecL1Norm (P.c x) := by rfl

@[simp, grind =]
theorem bundleL1Merit_apply {n m : ℕ} (P : BoxEqProblem n m) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    bundleL1Merit P θ x = P.r x + θ * PaperLib.Matrix.vecL1Norm (P.c x) := by rfl

/-- Predicted objective change $\delta_k = \Phi_k(0) - \Phi_k(d_k)$ at trial step `dk`. -/
noncomputable def bundlePredChange {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (dk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -⟪gk, dk⟫_ℝ - (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2

/-- Definitional unfolding of `bundlePredChange`. -/
theorem bundlePredChange_def {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (dk : EuclideanSpace ℝ (Fin n)) :
    bundlePredChange gk αk dk = -⟪gk, dk⟫_ℝ - (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2 := by rfl

@[simp, grind =]
theorem bundlePredChange_apply {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    (dk : EuclideanSpace ℝ (Fin n)) :
    bundlePredChange gk αk dk = -⟪gk, dk⟫_ℝ - (1 / 2 : ℝ) * αk * ‖dk‖ ^ 2 := by rfl

/-- Model difference identity
`bundleQuadModel rk gk αk 0 - bundleQuadModel rk gk αk dk = bundlePredChange gk αk dk`. -/
theorem bundleQuadModel_zero_sub {n : ℕ} (rk : ℝ) (gk : EuclideanSpace ℝ (Fin n))
    (αk : ℝ) (dk : EuclideanSpace ℝ (Fin n)) :
    bundleQuadModel rk gk αk 0 - bundleQuadModel rk gk αk dk = bundlePredChange gk αk dk := by
  simp [bundleQuadModel_apply, bundlePredChange_apply]; ring

/-- Damped predicted objective change $\delta_k^{\beta} = \Phi_k(0) - \Phi_k(\beta_k d_k)$. -/
noncomputable def bundleStepPredChange {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (αk βk : ℝ)
    (dk : EuclideanSpace ℝ (Fin n)) : ℝ :=
  bundlePredChange gk αk (βk • dk)

/-- Definitional unfolding of `bundleStepPredChange`. -/
theorem bundleStepPredChange_def {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (αk βk : ℝ)
    (dk : EuclideanSpace ℝ (Fin n)) :
    bundleStepPredChange gk αk βk dk = bundlePredChange gk αk (βk • dk) := by rfl

/-- Closed-form expression for `bundleStepPredChange` when `0 ≤ βk`. -/
theorem bundleStepPredChange_eq_of_nonneg {n : ℕ} (gk : EuclideanSpace ℝ (Fin n)) (αk : ℝ)
    {βk : ℝ} (hβ : 0 ≤ βk) (dk : EuclideanSpace ℝ (Fin n)) :
    bundleStepPredChange gk αk βk dk =
      -βk * ⟪gk, dk⟫_ℝ - (1 / 2 : ℝ) * βk ^ 2 * αk * ‖dk‖ ^ 2 := by
  rw [bundleStepPredChange_def, bundlePredChange_apply, inner_smul_right, norm_smul,
    Real.norm_of_nonneg hβ, mul_pow]
  ring

/-- Trial-step objective acceptance margin $\rho_k$. -/
noncomputable def bundleRatio {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk ηlp ηlm : ℝ) : ℝ :=
  let δ := bundlePredChange gk αk dk
  if 0 ≤ δ then r xk - r (xk + dk) - ηlp * δ else r xk - r (xk + dk) - ηlm * δ

/-- Definitional unfolding of `bundleRatio`. -/
theorem bundleRatio_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk ηlp ηlm : ℝ) :
    bundleRatio r xk gk dk αk ηlp ηlm =
      (let δ := bundlePredChange gk αk dk
       if 0 ≤ δ then r xk - r (xk + dk) - ηlp * δ else r xk - r (xk + dk) - ηlm * δ) := by rfl

/-- Damped serious-step objective acceptance margin $\rho_k^{\beta}$. -/
noncomputable def bundleStepRatio {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk βk ηgp ηgm : ℝ) : ℝ :=
  let δβ := bundleStepPredChange gk αk βk dk
  if 0 ≤ δβ then r xk - r (xk + βk • dk) - ηgp * δβ
  else r xk - r (xk + βk • dk) - ηgm * δβ

/-- Definitional unfolding of `bundleStepRatio`. -/
theorem bundleStepRatio_def {n : ℕ} (r : EuclideanSpace ℝ (Fin n) → ℝ)
    (xk gk dk : EuclideanSpace ℝ (Fin n)) (αk βk ηgp ηgm : ℝ) :
    bundleStepRatio r xk gk dk αk βk ηgp ηgm =
      (let δβ := bundleStepPredChange gk αk βk dk
       if 0 ≤ δβ then r xk - r (xk + βk • dk) - ηgp * δβ
       else r xk - r (xk + βk • dk) - ηgm * δβ) := by rfl

/-- Three-branch constraint line-search inequalities for step size `βk` along direction `dk`. -/
def IsBundleLineSearchStep {n m : ℕ} (P : BoxEqProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (θk αk βk ηgp ηgm ηβ : ℝ) : Prop :=
  (θk * PaperLib.Matrix.vecL1Norm (P.c xk) + βk * (lam ⬝ᵥ P.c xk) ≥
    θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) - ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) ∧
  (θk * PaperLib.Matrix.vecL1Norm (P.c xk) + ηgp * βk * (lam ⬝ᵥ P.c xk) ≥
    θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) - ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) ∧
  (θk * PaperLib.Matrix.vecL1Norm (P.c xk) + ηgm * βk * (lam ⬝ᵥ P.c xk) ≥
    θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) - ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2)

/-- Definitional unfolding of `IsBundleLineSearchStep`. -/
theorem isBundleLineSearchStep_def {n m : ℕ} (P : BoxEqProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (θk αk βk ηgp ηgm ηβ : ℝ) :
    IsBundleLineSearchStep P xk dk lam θk αk βk ηgp ηgm ηβ =
      ((θk * PaperLib.Matrix.vecL1Norm (P.c xk) + βk * (lam ⬝ᵥ P.c xk) ≥
          θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
            ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) ∧
        (θk * PaperLib.Matrix.vecL1Norm (P.c xk) + ηgp * βk * (lam ⬝ᵥ P.c xk) ≥
          θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
            ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) ∧
        (θk * PaperLib.Matrix.vecL1Norm (P.c xk) + ηgm * βk * (lam ⬝ᵥ P.c xk) ≥
          θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
            ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2)) := by rfl

/-- Absolute-value constraint line-search inequality for step size `βk` along direction `dk`. -/
def IsAltBundleLineSearchStep {n m : ℕ} (P : BoxEqProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (θk αk βk ηgm ηβ : ℝ) : Prop :=
  θk * PaperLib.Matrix.vecL1Norm (P.c xk) - ηgm * βk * |lam ⬝ᵥ P.c xk| ≥
    θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) - ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2

/-- Definitional unfolding of `IsAltBundleLineSearchStep`. -/
theorem isAltBundleLineSearchStep_def {n m : ℕ} (P : BoxEqProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (θk αk βk ηgm ηβ : ℝ) :
    IsAltBundleLineSearchStep P xk dk lam θk αk βk ηgm ηβ =
      (θk * PaperLib.Matrix.vecL1Norm (P.c xk) - ηgm * βk * |lam ⬝ᵥ P.c xk| ≥
        θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
          ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2) := by rfl

@[simp, grind =]
theorem isAltBundleLineSearchStep_iff {n m : ℕ} (P : BoxEqProblem n m)
    (xk dk : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ)
    (θk αk βk ηgm ηβ : ℝ) :
    IsAltBundleLineSearchStep P xk dk lam θk αk βk ηgm ηβ ↔
      θk * PaperLib.Matrix.vecL1Norm (P.c xk) - ηgm * βk * |lam ⬝ᵥ P.c xk| ≥
        θk * PaperLib.Matrix.vecL1Norm (P.c (xk + βk • dk)) -
          ηβ * (1 / 2 : ℝ) * αk * βk * ‖dk‖ ^ 2 := Iff.rfl

/-- For `0 ≤ βk` and `0 < ηgp ≤ 1 ≤ ηgm`, the absolute-value line-search inequality
`IsAltBundleLineSearchStep` implies all three inequalities in `IsBundleLineSearchStep`. -/
theorem isBundleLineSearchStep_of_alt {n m : ℕ} {P : BoxEqProblem n m}
    {xk dk : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ}
    {θk αk βk ηgp ηgm ηβ : ℝ} (hβ : 0 ≤ βk) (hgp0 : 0 < ηgp) (hgp1 : ηgp ≤ 1)
    (hgm1 : 1 ≤ ηgm)
    (halt : IsAltBundleLineSearchStep P xk dk lam θk αk βk ηgm ηβ) :
    IsBundleLineSearchStep P xk dk lam θk αk βk ηgp ηgm ηβ := by
  have habs_nonneg : 0 ≤ βk * |lam ⬝ᵥ P.c xk| := mul_nonneg hβ (abs_nonneg _)
  have h1 : -ηgm * (βk * |lam ⬝ᵥ P.c xk|) ≤ -(βk * |lam ⬝ᵥ P.c xk|) := by nlinarith
  have h2 : -(βk * |lam ⬝ᵥ P.c xk|) ≤ -ηgp * (βk * |lam ⬝ᵥ P.c xk|) := by nlinarith
  have hneg_le : -|lam ⬝ᵥ P.c xk| ≤ lam ⬝ᵥ P.c xk := (abs_le.1 le_rfl).1
  have hb1 : -ηgm * βk * |lam ⬝ᵥ P.c xk| ≤ βk * (lam ⬝ᵥ P.c xk) := by
    have hmul : -(βk * |lam ⬝ᵥ P.c xk|) ≤ βk * (lam ⬝ᵥ P.c xk) := by
      calc -(βk * |lam ⬝ᵥ P.c xk|) = βk * (-|lam ⬝ᵥ P.c xk|) := by ring
        _ ≤ βk * (lam ⬝ᵥ P.c xk) := mul_le_mul_of_nonneg_left hneg_le hβ
    linarith
  have hb2 : -ηgm * βk * |lam ⬝ᵥ P.c xk| ≤ ηgp * βk * (lam ⬝ᵥ P.c xk) := by
    have hmul : -ηgp * (βk * |lam ⬝ᵥ P.c xk|) ≤ ηgp * βk * (lam ⬝ᵥ P.c xk) := by
      calc -ηgp * (βk * |lam ⬝ᵥ P.c xk|) = (ηgp * βk) * (-|lam ⬝ᵥ P.c xk|) := by ring
        _ ≤ (ηgp * βk) * (lam ⬝ᵥ P.c xk) :=
              mul_le_mul_of_nonneg_left hneg_le (mul_nonneg hgp0.le hβ)
    linarith
  have hb3 : -ηgm * βk * |lam ⬝ᵥ P.c xk| ≤ ηgm * βk * (lam ⬝ᵥ P.c xk) := by
    have hmul : (ηgm * βk) * (-|lam ⬝ᵥ P.c xk|) ≤ (ηgm * βk) * (lam ⬝ᵥ P.c xk) :=
      mul_le_mul_of_nonneg_left hneg_le (mul_nonneg (by linarith) hβ)
    linarith
  rw [isAltBundleLineSearchStep_iff] at halt
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Scalar acceptance, proximal-growth, and penalty thresholds of the simplified bundle method. -/
@[ext]
structure BundleThresholds where
  /-- Trial acceptance lower factor $\eta_l^+ \in (0, 1]$. -/
  ηlp : ℝ
  /-- Trial acceptance upper factor $\eta_l^- \ge 1$. -/
  ηlm : ℝ
  /-- Serious-step acceptance lower factor $\eta_\gamma^+ \in (0, 1]$. -/
  ηgp : ℝ
  /-- Serious-step acceptance upper factor $\eta_\gamma^- \ge 1$. -/
  ηgm : ℝ
  /-- Line-search curvature factor $\eta_\beta \in (0, \eta_\gamma^+)$. -/
  ηβ : ℝ
  /-- Proximal growth factor $\eta_\alpha > 1$. -/
  ηα : ℝ
  /-- Penalty margin $\gamma > 0$. -/
  γ : ℝ
  ηlp_pos : 0 < ηlp
  ηlp_le_one : ηlp ≤ 1
  ηlm_ge_one : 1 ≤ ηlm
  ηβ_pos : 0 < ηβ
  ηβ_lt_ηgp : ηβ < ηgp
  ηgp_le_one : ηgp ≤ 1
  ηgm_ge_one : 1 ≤ ηgm
  ηα_gt_one : 1 < ηα
  γ_pos : 0 < γ

/-- Execution trace of the simplified bundle method for a `BoxEqProblem n m`. -/
structure BundleTrajectory (n m : ℕ) where
  /-- Serious-point iterate sequence $x_k \in \mathbb{R}^n$. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Clarke generalized gradient sequence $g_k \in \bar{\partial} r(x_k)$. -/
  g : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Quadratic proximal parameter sequence $\alpha_k > 0$. -/
  α : ℕ → ℝ
  /-- Exact $\ell_1$-merit penalty sequence $\theta_k$. -/
  θ : ℕ → ℝ
  /-- Quadratic subproblem primal step sequence $d_k \in \mathbb{R}^n$. -/
  d : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Equality-constraint multiplier sequence $\lambda^{k+1} \in \mathbb{R}^m$. -/
  lam : ℕ → Fin m → ℝ
  /-- Lower-bound multiplier sequence $\zeta_l^{k+1} \in \mathbb{R}^n$. -/
  zetaL : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Upper-bound multiplier sequence $\zeta_u^{k+1} \in \mathbb{R}^n$. -/
  zetaU : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Backtracking line-search step-size sequence $\beta_k \in (0, 1]$. -/
  β : ℕ → ℝ
  /-- Acceptance flag (`true` for a serious step, `false` for a rejected trial step). -/
  isSerious : ℕ → Bool

/-- Validity predicate `IsBundleRun P cfg tr` stating that `tr : BundleTrajectory n m` obeys the
infinite-step specification of the simplified bundle method on `P : BoxEqProblem n m` without
inconsistent subproblem constraints (`‖d_k‖ > 0` at every iteration). -/
def IsBundleRun {n m : ℕ} (P : BoxEqProblem n m) (cfg : BundleThresholds)
    (tr : BundleTrajectory n m) : Prop :=
  0 < tr.α 0 ∧
  0 ≤ tr.θ 0 ∧
  tr.x 0 ∈ zeroBox P.xUpper ∧
  ∀ k : ℕ,
    tr.g k ∈ VariationalAnalysis.clarkeGradSubdiff P.r (tr.x k) ∧
    0 < tr.α k ∧
    tr.d k ≠ 0 ∧
    IsBundleSubproblemKKT P (tr.x k) (tr.g k) (tr.d k) (tr.α k)
      (tr.lam k) (tr.zetaL k) (tr.zetaU k) ∧
    tr.θ (k + 1) = max (tr.θ k) (cfg.ηgm * ‖tr.lam k‖ + cfg.γ) ∧
    (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm →
      ∃ j : ℕ,
        tr.β k = (1 / 2 : ℝ) ^ j ∧
        IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k)
          (tr.θ (k + 1)) (tr.α k) (tr.β k) cfg.ηgm cfg.ηβ ∧
        ∀ i < j, ¬ IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k)
          (tr.θ (k + 1)) (tr.α k) ((1 / 2 : ℝ) ^ i) cfg.ηgm cfg.ηβ) ∧
    (tr.isSerious k = true →
      0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm ∧
      0 ≤ bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k)
        cfg.ηgp cfg.ηgm ∧
      tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧
      tr.α (k + 1) = tr.α k) ∧
    (tr.isSerious k = false →
      (bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm ≤ 0 ∨
        (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm ∧
          bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k)
            cfg.ηgp cfg.ηgm < 0)) ∧
      tr.x (k + 1) = tr.x k ∧
      tr.α (k + 1) = cfg.ηα * tr.α k)

/-- Definitional unfolding of `IsBundleRun`. -/
theorem isBundleRun_def {n m : ℕ} (P : BoxEqProblem n m) (cfg : BundleThresholds)
    (tr : BundleTrajectory n m) :
    IsBundleRun P cfg tr =
      (0 < tr.α 0 ∧
      0 ≤ tr.θ 0 ∧
      tr.x 0 ∈ zeroBox P.xUpper ∧
      ∀ k : ℕ,
        tr.g k ∈ VariationalAnalysis.clarkeGradSubdiff P.r (tr.x k) ∧
        0 < tr.α k ∧
        tr.d k ≠ 0 ∧
        IsBundleSubproblemKKT P (tr.x k) (tr.g k) (tr.d k) (tr.α k)
          (tr.lam k) (tr.zetaL k) (tr.zetaU k) ∧
        tr.θ (k + 1) = max (tr.θ k) (cfg.ηgm * ‖tr.lam k‖ + cfg.γ) ∧
        (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm →
          ∃ j : ℕ,
            tr.β k = (1 / 2 : ℝ) ^ j ∧
            IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k)
              (tr.θ (k + 1)) (tr.α k) (tr.β k) cfg.ηgm cfg.ηβ ∧
            ∀ i < j, ¬ IsAltBundleLineSearchStep P (tr.x k) (tr.d k) (tr.lam k)
              (tr.θ (k + 1)) (tr.α k) ((1 / 2 : ℝ) ^ i) cfg.ηgm cfg.ηβ) ∧
        (tr.isSerious k = true →
          0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm ∧
          0 ≤ bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k)
            cfg.ηgp cfg.ηgm ∧
          tr.x (k + 1) = tr.x k + tr.β k • tr.d k ∧
          tr.α (k + 1) = tr.α k) ∧
        (tr.isSerious k = false →
          (bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm ≤ 0 ∨
            (0 < bundleRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) cfg.ηlp cfg.ηlm ∧
              bundleStepRatio P.r (tr.x k) (tr.g k) (tr.d k) (tr.α k) (tr.β k)
                cfg.ηgp cfg.ηgm < 0)) ∧
          tr.x (k + 1) = tr.x k ∧
          tr.α (k + 1) = cfg.ηα * tr.α k)) := by rfl

/-- Invariance of box membership `tr.x k ∈ zeroBox P.xUpper` along any valid bundle run. -/
theorem IsBundleRun.x_mem_zeroBox {n m : ℕ} {P : BoxEqProblem n m} {cfg : BundleThresholds}
    {tr : BundleTrajectory n m} (hrun : IsBundleRun P cfg tr) :
    ∀ k : ℕ, tr.x k ∈ zeroBox P.xUpper := by
  intro k
  induction k with
  | zero => exact hrun.2.2.1
  | succ k ih =>
      obtain ⟨_, _, _, hkkt, _, hls, hser_pos, hser_neg⟩ := hrun.2.2.2 k
      cases hser : tr.isSerious k
      · rw [(hser_neg hser).2.1]; exact ih
      · obtain ⟨hrho, _, hx_eq, _⟩ := hser_pos hser
        obtain ⟨j, hβ_eq, _, _⟩ := hls hrho
        have hβ0 : 0 ≤ tr.β k := by rw [hβ_eq]; positivity
        have hβ1 : tr.β k ≤ 1 := by rw [hβ_eq]; exact pow_le_one₀ (by positivity) (by norm_num)
        rw [hx_eq]
        have hstep_in : tr.x k + tr.d k ∈ zeroBox P.xUpper := mem_zeroBox_iff.2 fun i ↦ by
          simp only [PiLp.add_apply]
          exact ⟨by linarith [(hkkt.2.2.2.2.1 i).2.2.1], by linarith [(hkkt.2.2.2.2.1 i).2.2.2]⟩
        have hcombo : (1 - tr.β k) • tr.x k + tr.β k • (tr.x k + tr.d k) =
            tr.x k + tr.β k • tr.d k := by
          rw [sub_smul, one_smul, smul_add]; abel
        rw [← hcombo]
        exact convex_zeroBox P.xUpper ih hstep_in (sub_nonneg.2 hβ1) hβ0
          (sub_add_cancel 1 (tr.β k))

end MeritAndTrajectory

end Papers.arxiv_2204_09631
