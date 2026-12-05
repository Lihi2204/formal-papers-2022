module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunfei Song, "Positive Invariance Condition
   for Continuous Dynamical Systems Based on Nagumo Theorem", arXiv:2207.05429,
   https://arxiv.org/abs/2207.05429. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.NonautonomousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.Analysis.ODE.NagumoViability
import PaperLib.Analysis.ODE.PeanoDissipative
import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Invariant Sets and Nagumo's Theorem for Continuous Dynamical Systems

This module formalizes Section 2.1 ("Invariant Set and Nagumo Theorem") of Yunfei Song,
*Positive Invariance Condition for Continuous Dynamical Systems Based on Nagumo Theorem*
(`arXiv:2207.05429v1`), in Lean with standard axioms.

We model continuous non-autonomous initial value problems `x'(t) = f(t, x(t))` (`t ≥ 0`), positive
(forward) invariance from arbitrary nonnegative initial times `t₀ ≥ 0` and from initial time
`t₀ = 0`, the linear eigenvector-span positive-invariance example, the distance-quotient `liminf`
characterization of the Bouligand tangent cone `posTangentConeAt S x`, and Nagumo's theorem for
closed convex subsets of finite-dimensional real inner product spaces (including
`EuclideanSpace ℝ (Fin n)`) without any Lipschitz assumption on `f`.

## Main declarations

- **Non-autonomous IVP solutions and global uniqueness**:
  - `ODE.IsIVPSolutionOn`, `ODE.isIVPSolutionOn_def`, `ODE.isIVPSolutionOn_iff`,
    `ODE.IsIVPSolutionOn.init`, `ODE.IsIVPSolutionOn.hasDerivWithinAt`,
    `ODE.IsIVPSolutionOn.continuousOn`, `ODE.IsIVPSolutionOn.hasDerivAt`,
    `ODE.IsIVPSolutionOn.restrict`, `ODE.IsIVPSolutionOn.autonomous_shift_zero`,
    `ODE.IsIVPSolutionOn.autonomous_unshift_zero`, `ODE.isIVPSolutionOn_autonomous_shift_iff`:
    right-differentiable forward IVP trajectories on `Set.Ici t₀`, restriction, and autonomous
    time-shift invariance.
  - `ODE.glueIVP`, `ODE.glueIVP_def`, `ODE.glueIVP_of_le`, `ODE.glueIVP_of_gt`,
    `ODE.glueIVP_of_ge`, `ODE.isIVPSolutionOn_glueIVP`: piecewise gluing of a compact-interval
    solution on `[t₁, t₂]` (`t₁ < t₂`) with a forward IVP solution on `[t₂, ∞)`.
  - `ODE.HasUniqueGlobalIVPOn`, `ODE.hasUniqueGlobalIVPOn_def`, `ODE.hasUniqueGlobalIVPOn_iff`,
    `ODE.HasUniqueGlobalIVPOn.mono`, `ODE.HasUniqueGlobalIVPOn.eqOn`: existence and forward
    uniqueness of global IVP solutions starting in `S` at every `t₀ ≥ 0`.
  - `ODE.isIVPSolutionOn_nonautFlowGlobal_of_compact_lipschitz`,
    `ODE.hasUniqueGlobalIVPOn_of_compact_lipschitz`,
    `ODE.hasUniqueGlobalIVPOn_of_lipschitzWith`,
    `ODE.hasUniqueGlobalIVPOn_autonomous_of_lipschitzWith`,
    `ODE.hasUniqueGlobalIVPOn_affine_of_continuousOn`,
    `ODE.isIVPSolutionOn_exp_sub_smul`, `ODE.hasUniqueGlobalIVPOn_autonomous_linear`,
    `ODE.isIVPSolutionOn_matrix_toEuclideanLin`, `ODE.hasUniqueGlobalIVPOn_matrix_toEuclideanLin`:
    concrete global existence and uniqueness theorems for compact-interval Lipschitz, uniformly
    Lipschitz, autonomous Lipschitz, continuous time-varying affine, bounded linear, and matrix
    linear systems.
- **Positively invariant sets and linear eigenvector-span invariance**:
  - `ODE.IsPositivelyInvariantIVP`, `ODE.isPositivelyInvariantIVP_def`,
    `ODE.isPositivelyInvariantIVP_iff`, `ODE.IsPositivelyInvariantFromZero`,
    `ODE.isPositivelyInvariantFromZero_def`, `ODE.isPositivelyInvariantFromZero_iff`,
    `ODE.IsPositivelyInvariantIVP.isPositivelyInvariantFromZero`,
    `ODE.isPositivelyInvariantIVP_autonomous_iff_fromZero`: forward invariance from all `t₀ ≥ 0`
    versus `t₀ = 0`, and their equivalence for autonomous vector fields.
  - `ODE.exp_smul_apply_of_mem_eigenspace`, `ODE.isPositivelyInvariantIVP_submodule_of_mapsTo`,
    `ODE.isPositivelyInvariantIVP_matrix_submodule`,
    `ODE.isPositivelyInvariantIVP_iSup_eigenspace`: exponential action on eigenvectors, positive
    invariance of operator-invariant subspaces, and positive invariance of the span of all
    eigenvectors of `A.toEuclideanLin`.
- **Bouligand tangent cone distance-quotient characterizations**:
  - `ODE.infDist_smul_div_nonneg`, `ODE.infDist_smul_div_le_norm_of_mem_closure`,
    `ODE.isBoundedUnder_infDist_smul_div`,
    `ODE.mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero`,
    `ODE.mem_posTangentConeAt_iff_liminf_of_mem`,
    `ODE.mem_posTangentConeAt_iff_liminf_of_mem_frontier`,
    `ODE.mem_posTangentConeAt_iff_tendsto_infDist_div_of_convex`: explicit `0 ≤ q(t) ≤ ‖y‖`
    bounds, filter boundedness/coboundedness guards, exact `liminf_{t → 0⁺} d(x + t y, S) / t = 0`
    characterization on `closure S`, and full `𝓝[>] 0` limit characterization for convex sets.
- **Nagumo's theorem and statement discrepancy witness**:
  - `ODE.IsPositivelyInvariantIVP.mem_posTangentConeAt`,
    `ODE.isPositivelyInvariantIVP_iff_forall_mem_posTangentConeAt`,
    `ODE.isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt`,
    `ODE.isPositivelyInvariantIVP_euclideanSpace_iff_frontier`,
    `ODE.isPositivelyInvariantFromZero_of_frontier_mem_posTangentConeAt`,
    `ODE.isPositivelyInvariantFromZero_autonomous_iff_frontier`: Nagumo's necessary and sufficient
    tangent-cone condition for continuous non-autonomous and autonomous systems on closed convex
    sets without spatial Lipschitz hypotheses.
  - `ODE.isPositivelyInvariantFromZero_sin_halfspace_counterexample`: concrete non-autonomous
    counterexample on `EuclideanSpace ℝ (Fin 1)` separating initial-time `t₀ = 0` invariance from
    pointwise tangent-cone membership at `t > 0`.

## Source correspondence

Anchored to `invariancecondition.tex` (`arXiv:2207.05429v1`,
Section 2.1, lines 183–243):
- Equation (1) (`\label{eqn:dy1}`, lines 186–191): `ODE.IsIVPSolutionOn`,
  `ODE.HasUniqueGlobalIVPOn`, and concrete instantiation theorems
  `ODE.hasUniqueGlobalIVPOn_of_lipschitzWith`,
  `ODE.hasUniqueGlobalIVPOn_autonomous_of_lipschitzWith`,
  `ODE.hasUniqueGlobalIVPOn_affine_of_continuousOn`, and
  `ODE.hasUniqueGlobalIVPOn_matrix_toEuclideanLin`.
- Definition 2.1 and prose reformulation (lines 196–204): `ODE.IsPositivelyInvariantFromZero`,
  `ODE.IsPositivelyInvariantIVP`, `ODE.IsPositivelyInvariantIVP.isPositivelyInvariantFromZero`,
  and `ODE.isPositivelyInvariantIVP_autonomous_iff_fromZero`.
- Footnote 1 linear eigenvector-span example (lines 205–207):
  `ODE.exp_smul_apply_of_mem_eigenspace`, `ODE.isPositivelyInvariantIVP_matrix_submodule`, and
  `ODE.isPositivelyInvariantIVP_iSup_eigenspace`.
- Equation (3) (`\label{tancon}`, lines 226–229):
  `ODE.mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero`,
  `ODE.mem_posTangentConeAt_iff_liminf_of_mem_frontier`, and
  `ODE.mem_posTangentConeAt_iff_tendsto_infDist_div_of_convex`.
- Theorem 2.2 (`\label{nagumo}` with `\label{cond3}`, lines 212–230):
  `ODE.isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt`,
  `ODE.isPositivelyInvariantIVP_euclideanSpace_iff_frontier`,
  `ODE.isPositivelyInvariantFromZero_of_frontier_mem_posTangentConeAt`, and
  `ODE.isPositivelyInvariantFromZero_autonomous_iff_frontier`.

## Formalization Notes

- **Initial-time scope in Definition 2.1 versus Theorem 2.2 (`arXiv:2207.05429v1`, lines 196–223)**:
  Definition 2.1 formulates positive invariance solely from initial time `t₀ = 0` (`x(0) ∈ S`
  implies `x(t) ∈ S` for all `t ≥ 0`), whereas the prose immediately following Definition 2.1
  (line 204: "once the trajectory of the system enters the set, then it will never leave the set in
  the future"), the global uniqueness hypothesis of Theorem 2.2 (line 218: "for every initial point
  `x(t₀) ∈ S`"), and the downstream invariance criteria in Section 3.2 quantify over arbitrary
  initial times `t₀ ≥ 0`. For genuinely time-dependent systems `x'(t) = f(t, x(t))`, invariance
  solely from `t₀ = 0` (`ODE.IsPositivelyInvariantFromZero`) does not imply the necessity direction
  `f(t, x) ∈ T_S(x)` for all `t ≥ 0` and `x ∈ ∂S` when trajectories starting at `t₀ = 0` move
  strictly into the interior of `S` before `f(t, ·)` later points outward at `∂S`. This statement
  discrepancy is witnessed by `ODE.isPositivelyInvariantFromZero_sin_halfspace_counterexample` on
  `S = {x ∈ ℝ¹ | 0 ≤ x₀}` with `f(t, x) = sin(t) e₀`, where every trajectory starting in `S` at
  `t₀ = 0` satisfies `x₀(t) = x₀(0) + 1 - cos(t) ≥ 0` for all `t ≥ 0`, yet `0 ∈ ∂S` and
  `f(3π/2, 0) = -e₀ ∉ T_S(0)`. Theorem 2.2 holds as an exact equivalence for forward invariance
  from every `t₀ ≥ 0` (`ODE.isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt`), as a
  sufficiency criterion for `t₀ = 0` invariance
  (`ODE.isPositivelyInvariantFromZero_of_frontier_mem_posTangentConeAt`), and as an equivalence for
  `t₀ = 0` invariance on autonomous systems
  (`ODE.isPositivelyInvariantFromZero_autonomous_iff_frontier`).
- **Minor codomain typographical note (`arXiv:2207.05429v1`, lines 189–190 and 216)**:
  Line 189 writes "`f(t, x)` is a real valued continuous function" and line 216 writes
  `f : ℝ_+ × ℝ^n → ℝ` for the right-hand side of `x'(t) = f(t, x)` where `x(t) ∈ ℝ^n`; in context
  the codomain is the state space `ℝ^n` (`E`).
-/

@[expose] public section

namespace Papers.arxiv_2207_05429.ODE

open Filter Function Metric NormedSpace Set _root_.ODE
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Continuous Non-Autonomous IVP Solutions and Global Uniqueness -/

section GlueIVP

variable {E : Type*}

/-- Piecewise concatenation of a curve `y : ℝ → E` on `(-∞, t₂]` with a curve `z : ℝ → E` on
`(t₂, ∞)`, used to glue local compact-interval trajectories with global forward solutions. -/
noncomputable def glueIVP (t₂ : ℝ) (y z : ℝ → E) (t : ℝ) : E :=
  by classical exact if t ≤ t₂ then y t else z t

/-- Definitional unfolding of `ODE.glueIVP`. -/
theorem glueIVP_def (t₂ : ℝ) (y z : ℝ → E) (t : ℝ) :
    glueIVP t₂ y z t = @ite _ (t ≤ t₂) (Classical.propDecidable _) (y t) (z t) := rfl

/-- Evaluation of `ODE.glueIVP` to the left of or at the junction `t₂`. -/
theorem glueIVP_of_le {t₂ : ℝ} (y z : ℝ → E) {t : ℝ} (ht : t ≤ t₂) :
    glueIVP t₂ y z t = y t := by
  rw [glueIVP_def, ite_eq_left_iff]
  exact fun h ↦ absurd ht h

/-- Evaluation of `ODE.glueIVP` strictly to the right of the junction `t₂`. -/
theorem glueIVP_of_gt {t₂ : ℝ} (y z : ℝ → E) {t : ℝ} (ht : t₂ < t) :
    glueIVP t₂ y z t = z t := by
  rw [glueIVP_def, ite_eq_right_iff]
  exact fun h ↦ absurd h (not_le.mpr ht)

/-- When `y` and `z` match at `t₂`, `ODE.glueIVP` agrees with `z` on all of `Set.Ici t₂`. -/
theorem glueIVP_of_ge {t₂ : ℝ} {y z : ℝ → E} (hyz : y t₂ = z t₂) {t : ℝ} (ht : t₂ ≤ t) :
    glueIVP t₂ y z t = z t := by
  rcases eq_or_lt_of_le ht with rfl | hgt
  · rw [glueIVP_of_le y z le_rfl, hyz]
  · exact glueIVP_of_gt y z hgt

end GlueIVP

section IVPSolutions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a forward solution of the continuous non-autonomous initial value
problem `x'(t) = f t (x t)` on `Set.Ici t₀` starting at `x(t₀) = x₀` if `x t₀ = x₀` and `x` has
within-set derivative `f t (x t)` within `Set.Ici t₀` at every `t ≥ t₀`. -/
def IsIVPSolutionOn (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) : Prop :=
  x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t

/-- Definitional equality for `ODE.IsIVPSolutionOn`. -/
theorem isIVPSolutionOn_def (f : ℝ → E → E) (t₀ : ℝ) (x₀ : E) (x : ℝ → E) :
    IsIVPSolutionOn f t₀ x₀ x =
      (x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t) := rfl

@[simp, grind =]
theorem isIVPSolutionOn_iff {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsIVPSolutionOn f t₀ x₀ x ↔
      x t₀ = x₀ ∧ ∀ t ∈ Ici t₀, HasDerivWithinAt x (f t (x t)) (Ici t₀) t := Iff.rfl

/-- Initial-value projection for `ODE.IsIVPSolutionOn`. -/
theorem IsIVPSolutionOn.init {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn f t₀ x₀ x) : x t₀ = x₀ := hx.1

/-- Within-ray derivative projection for `ODE.IsIVPSolutionOn`. -/
theorem IsIVPSolutionOn.hasDerivWithinAt {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn f t₀ x₀ x) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt x (f t (x t)) (Ici t₀) t := hx.2 t ht

/-- Every forward IVP solution on `Set.Ici t₀` is continuous on `Set.Ici t₀`. -/
theorem IsIVPSolutionOn.continuousOn {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn f t₀ x₀ x) : ContinuousOn x (Ici t₀) :=
  fun t ht ↦ (hx.2 t ht).continuousWithinAt

/-- At every strictly future time `t > t₀`, a forward IVP solution has an ordinary two-sided
derivative `HasDerivAt x (f t (x t)) t`. -/
theorem IsIVPSolutionOn.hasDerivAt {f : ℝ → E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn f t₀ x₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (f t (x t)) t :=
  (hx.2 t ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Restricting a forward IVP solution on `[t₀, ∞)` to a later initial time `t₁ ≥ t₀` yields a
forward IVP solution on `[t₁, ∞)` starting at `x t₁`. -/
theorem IsIVPSolutionOn.restrict {f : ℝ → E → E} {t₀ t₁ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn f t₀ x₀ x) (ht₀₁ : t₀ ≤ t₁) :
    IsIVPSolutionOn f t₁ (x t₁) x :=
  ⟨rfl, fun t ht ↦ (hx.2 t (ht₀₁.trans ht)).mono (Ici_subset_Ici.mpr ht₀₁)⟩

/-- Shifting an autonomous forward IVP solution `x` on `[t₀, ∞)` to `s ↦ x (t₀ + s)` produces a
forward IVP solution on `[0, ∞)` with the same initial state `x₀`. -/
theorem IsIVPSolutionOn.autonomous_shift_zero {g : E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E}
    (hx : IsIVPSolutionOn (fun _ ↦ g) t₀ x₀ x) :
    IsIVPSolutionOn (fun _ ↦ g) 0 x₀ (fun s ↦ x (t₀ + s)) := by
  refine ⟨by dsimp only; rw [add_zero, hx.1], fun s hs ↦ ?_⟩
  have hmem : t₀ + s ∈ Ici t₀ := le_add_of_nonneg_right hs
  have hinner : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Ici 0) s :=
    ((hasDerivAt_id' s).const_add t₀).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ ↦ t₀ + r) (Ici 0) (Ici t₀) :=
    fun r hr ↦ le_add_of_nonneg_right hr
  exact ((hx.2 (t₀ + s) hmem).scomp s hinner hmaps).congr_deriv (one_smul ℝ _)

/-- Translating an autonomous forward IVP solution `y` on `[0, ∞)` to `t ↦ y (t - t₀)` produces a
forward IVP solution on `[t₀, ∞)` with initial state `x₀` at `t₀`. -/
theorem IsIVPSolutionOn.autonomous_unshift_zero {g : E → E} {t₀ : ℝ} {x₀ : E} {y : ℝ → E}
    (hy : IsIVPSolutionOn (fun _ ↦ g) 0 x₀ y) :
    IsIVPSolutionOn (fun _ ↦ g) t₀ x₀ (fun t ↦ y (t - t₀)) := by
  refine ⟨by dsimp only; rw [sub_self, hy.1], fun t ht ↦ ?_⟩
  have hmem : t - t₀ ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht
  have hinner : HasDerivWithinAt (fun r : ℝ ↦ r - t₀) 1 (Ici t₀) t :=
    ((hasDerivAt_id' t).sub_const t₀).hasDerivWithinAt
  have hmaps : MapsTo (fun r : ℝ ↦ r - t₀) (Ici t₀) (Ici 0) :=
    fun r hr ↦ sub_nonneg.mpr hr
  exact ((hy.2 (t - t₀) hmem).scomp t hinner hmaps).congr_deriv (one_smul ℝ _)

/-- Equivalence between autonomous IVP solutions on `[t₀, ∞)` and time-shifted solutions on
`[0, ∞)`. -/
theorem isIVPSolutionOn_autonomous_shift_iff {g : E → E} {t₀ : ℝ} {x₀ : E} {x : ℝ → E} :
    IsIVPSolutionOn (fun _ ↦ g) t₀ x₀ x ↔
      IsIVPSolutionOn (fun _ ↦ g) 0 x₀ (fun s ↦ x (t₀ + s)) := by
  refine ⟨IsIVPSolutionOn.autonomous_shift_zero, fun h ↦ ?_⟩
  have hun := h.autonomous_unshift_zero (t₀ := t₀)
  have hfun : (fun t ↦ x (t₀ + (t - t₀))) = x :=
    funext fun s ↦ congrArg x (add_sub_cancel t₀ s)
  rwa [hfun] at hun

/-- Piecewise gluing of a trajectory `y` solving `y' = f(t, y)` on `[t₁, t₂]` (`t₁ < t₂`) with a
forward IVP solution `z` on `[t₂, ∞)` matching `y t₂ = z t₂` produces a forward IVP solution on
`[t₁, ∞)`. -/
theorem isIVPSolutionOn_glueIVP {f : ℝ → E → E} {t₁ t₂ : ℝ} {x₁ : E} {y z : ℝ → E}
    (ht₁₂ : t₁ < t₂) (hy_init : y t₁ = x₁)
    (hy_deriv : ∀ t ∈ Icc t₁ t₂, HasDerivWithinAt y (f t (y t)) (Icc t₁ t₂) t)
    (hz : IsIVPSolutionOn f t₂ (y t₂) z) :
    IsIVPSolutionOn f t₁ x₁ (glueIVP t₂ y z) := by
  have heq_left : EqOn (glueIVP t₂ y z) y (Icc t₁ t₂) := fun s hs ↦ glueIVP_of_le y z hs.2
  have heq_right : EqOn (glueIVP t₂ y z) z (Ici t₂) := fun s hs ↦ glueIVP_of_ge hz.1.symm hs
  refine ⟨by rw [glueIVP_of_le y z ht₁₂.le, hy_init], fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₂ with ht_lt | h_eq | ht_gt
  · have hmem : t ∈ Icc t₁ t₂ := ⟨ht, ht_lt.le⟩
    have hd_icc : HasDerivWithinAt (glueIVP t₂ y z) (f t (glueIVP t₂ y z t)) (Icc t₁ t₂) t := by
      rw [heq_left hmem]
      exact (hy_deriv t hmem).congr heq_left (heq_left hmem)
    have hnhds : Icc t₁ t₂ ∈ 𝓝[Ici t₁] t := by
      rw [← Ici_inter_Iic]
      exact inter_mem_nhdsWithin _ (Iic_mem_nhds ht_lt)
    exact hd_icc.mono_of_mem_nhdsWithin hnhds
  · subst t
    have hm_t₂ : t₂ ∈ Icc t₁ t₂ := ⟨ht₁₂.le, le_rfl⟩
    have hd_icc : HasDerivWithinAt (glueIVP t₂ y z)
        (f t₂ (glueIVP t₂ y z t₂)) (Icc t₁ t₂) t₂ := by
      rw [heq_left hm_t₂]
      exact (hy_deriv t₂ hm_t₂).congr heq_left (heq_left hm_t₂)
    have hnhds_left : Icc t₁ t₂ ∈ 𝓝[Iic t₂] t₂ := by
      rw [← Ici_inter_Iic, inter_comm]
      exact inter_mem_nhdsWithin _ (Ici_mem_nhds ht₁₂)
    have hd_left := hd_icc.mono_of_mem_nhdsWithin hnhds_left
    have hd_right : HasDerivWithinAt (glueIVP t₂ y z)
        (f t₂ (glueIVP t₂ y z t₂)) (Ici t₂) t₂ := by
      rw [heq_right (le_rfl : t₂ ∈ Ici t₂)]
      exact (hz.2 t₂ le_rfl).congr heq_right (heq_right le_rfl)
    have hunion := hd_left.union hd_right
    rw [Iic_union_Ici] at hunion
    exact hunion.mono (subset_univ _)
  · have hd_ici : HasDerivWithinAt (glueIVP t₂ y z) (f t (glueIVP t₂ y z t)) (Ici t₂) t := by
      rw [heq_right ht_gt.le]
      exact (hz.2 t ht_gt.le).congr heq_right (heq_right ht_gt.le)
    exact (hd_ici.hasDerivAt (Ici_mem_nhds ht_gt)).hasDerivWithinAt

/-- A non-autonomous vector field `f : ℝ → E → E` admits globally unique forward IVP solutions
from every initial point in `S` at every nonnegative initial time `t₀ ≥ 0` if for each `t₀ ≥ 0`
and `x₀ ∈ S` there exists a forward IVP solution on `Set.Ici t₀` to which every forward IVP
solution with the same initial data is equal on `Set.Ici t₀`. -/
def HasUniqueGlobalIVPOn (f : ℝ → E → E) (S : Set E) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ S, ∃ x : ℝ → E,
    IsIVPSolutionOn f t₀ x₀ x ∧
    ∀ y : ℝ → E, IsIVPSolutionOn f t₀ x₀ y → EqOn y x (Ici t₀)

/-- Definitional equality for `ODE.HasUniqueGlobalIVPOn`. -/
theorem hasUniqueGlobalIVPOn_def (f : ℝ → E → E) (S : Set E) :
    HasUniqueGlobalIVPOn f S =
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ S, ∃ x : ℝ → E,
        IsIVPSolutionOn f t₀ x₀ x ∧
        ∀ y : ℝ → E, IsIVPSolutionOn f t₀ x₀ y → EqOn y x (Ici t₀)) := rfl

@[simp, grind =]
theorem hasUniqueGlobalIVPOn_iff {f : ℝ → E → E} {S : Set E} :
    HasUniqueGlobalIVPOn f S ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ S, ∃ x : ℝ → E,
        IsIVPSolutionOn f t₀ x₀ x ∧
        ∀ y : ℝ → E, IsIVPSolutionOn f t₀ x₀ y → EqOn y x (Ici t₀) := Iff.rfl

/-- Subset monotonicity of `ODE.HasUniqueGlobalIVPOn`. -/
theorem HasUniqueGlobalIVPOn.mono {f : ℝ → E → E} {S₁ S₂ : Set E} (hsub : S₁ ⊆ S₂)
    (h : HasUniqueGlobalIVPOn f S₂) : HasUniqueGlobalIVPOn f S₁ :=
  fun t₀ ht₀ x₀ hx₀ ↦ h t₀ ht₀ x₀ (hsub hx₀)

/-- Any two forward IVP solutions with the same initial data `(t₀, x₀) ∈ Ici 0 ×ˢ S` agree on
`Set.Ici t₀` under `ODE.HasUniqueGlobalIVPOn f S`. -/
theorem HasUniqueGlobalIVPOn.eqOn {f : ℝ → E → E} {S : Set E} (h : HasUniqueGlobalIVPOn f S)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {x₀ : E} (hx₀ : x₀ ∈ S) {y₁ y₂ : ℝ → E}
    (hy₁ : IsIVPSolutionOn f t₀ x₀ y₁) (hy₂ : IsIVPSolutionOn f t₀ x₀ y₂) :
    EqOn y₁ y₂ (Ici t₀) := by
  obtain ⟨x, -, huniq⟩ := h t₀ ht₀ x₀ hx₀
  exact (huniq y₁ hy₁).trans (huniq y₂ hy₂).symm

end IVPSolutions

section GlobalIVPInstantiations

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- On a complete real normed space, if `f : ℝ → E → E` is jointly continuous on
`Set.Ici 0 ×ˢ Set.univ` and spatially Lipschitz on every compact time interval `[a, b]`
(`0 ≤ a ≤ b`), then `ODE.nonautFlowGlobal f t₀ x₀` solves the forward IVP on `Set.Ici t₀` for
every `t₀ ≥ 0` and `x₀ : E`. -/
theorem isIVPSolutionOn_nonautFlowGlobal_of_compact_lipschitz {f : ℝ → E → E}
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hf_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x y : E, ‖f t x - f t y‖ ≤ K * ‖x - y‖)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (x₀ : E) :
    IsIVPSolutionOn f t₀ x₀ (nonautFlowGlobal f t₀ x₀) := by
  refine ⟨nonautFlowGlobal_init f t₀ x₀, fun t ht ↦ ?_⟩
  set b : ℝ := t + 1
  have ht₀b : t₀ ≤ b := ht.trans (by linarith)
  obtain ⟨K, hK⟩ := hf_lip t₀ b ht₀ ht₀b
  have hf_box : ContinuousOn (uncurry f) (Icc t₀ b ×ˢ univ) :=
    hf_cont.mono (prod_mono_left fun s hs ↦ ht₀.trans hs.1)
  have ht₀_mem : t₀ ∈ Icc t₀ b := ⟨le_rfl, ht₀b⟩
  have ht_mem : t ∈ Icc t₀ b := ⟨ht, by linarith⟩
  have heq : EqOn (nonautFlowGlobal f t₀ x₀) (nonautFlow f t₀ b t₀ x₀) (Icc t₀ b) :=
    fun s hs ↦ nonautFlowGlobal_eq_nonautFlow ht₀_mem hs hf_box hK x₀
  have hd_icc : HasDerivWithinAt (nonautFlowGlobal f t₀ x₀)
      (f t (nonautFlowGlobal f t₀ x₀ t)) (Icc t₀ b) t := by
    rw [heq ht_mem]
    exact (hasDerivWithinAt_nonautFlow ht₀_mem hf_box hK x₀ ht_mem).congr heq (heq ht_mem)
  have hnhds : Icc t₀ b ∈ 𝓝[Ici t₀] t := by
    rw [← Ici_inter_Iic]
    exact inter_mem_nhdsWithin _ (Iic_mem_nhds (by linarith))
  exact hd_icc.mono_of_mem_nhdsWithin hnhds

/-- On a complete real normed space, any vector field `f : ℝ → E → E` that is jointly continuous
on `Set.Ici 0 ×ˢ Set.univ` and spatially Lipschitz on every compact time interval `[a, b]`
(`0 ≤ a ≤ b`) satisfies `ODE.HasUniqueGlobalIVPOn f S` for every subset `S : Set E`. -/
theorem hasUniqueGlobalIVPOn_of_compact_lipschitz {f : ℝ → E → E} {S : Set E}
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hf_lip : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      ∃ K : ℝ, ∀ t ∈ Icc a b, ∀ x y : E, ‖f t x - f t y‖ ≤ K * ‖x - y‖) :
    HasUniqueGlobalIVPOn f S := by
  intro t₀ ht₀ x₀ _
  refine ⟨nonautFlowGlobal f t₀ x₀,
    isIVPSolutionOn_nonautFlowGlobal_of_compact_lipschitz hf_cont hf_lip ht₀ x₀,
    fun y hy t ht ↦ ?_⟩
  set b : ℝ := t + 1
  have ht₀b : t₀ ≤ b := ht.trans (by linarith)
  obtain ⟨K, hK⟩ := hf_lip t₀ b ht₀ ht₀b
  have hf_box : ContinuousOn (uncurry f) (Icc t₀ b ×ˢ univ) :=
    hf_cont.mono (prod_mono_left fun s hs ↦ ht₀.trans hs.1)
  have ht₀_mem : t₀ ∈ Icc t₀ b := ⟨le_rfl, ht₀b⟩
  have ht_mem : t ∈ Icc t₀ b := ⟨ht, by linarith⟩
  have hy_eq := eq_nonautFlow_of_hasDerivAt ht₀_mem hf_box hK
    (hy.continuousOn.mono Icc_subset_Ici_self) hy.init (fun s hs ↦ hy.hasDerivAt hs.1) ht_mem
  exact hy_eq.trans (nonautFlowGlobal_eq_nonautFlow ht₀_mem ht_mem hf_box hK x₀).symm

/-- Global IVP existence and uniqueness on any complete real normed space for a jointly continuous
non-autonomous vector field `f` that is uniformly spatially `K`-Lipschitz for `t ≥ 0`. -/
theorem hasUniqueGlobalIVPOn_of_lipschitzWith {f : ℝ → E → E} {S : Set E}
    (hf_cont : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (hf_lip : ∃ K : ℝ≥0, ∀ t : ℝ, 0 ≤ t → LipschitzWith K (f t)) :
    HasUniqueGlobalIVPOn f S := by
  obtain ⟨K, hK⟩ := hf_lip
  refine hasUniqueGlobalIVPOn_of_compact_lipschitz hf_cont fun a b ha _ ↦ ⟨K, ?_⟩
  exact fun t ht x y ↦ (hK t (ha.trans ht.1)).norm_sub_le x y

/-- Global IVP existence and uniqueness on any complete real normed space for an autonomous
`K`-Lipschitz vector field `g : E → E`. -/
theorem hasUniqueGlobalIVPOn_autonomous_of_lipschitzWith {g : E → E} {K : ℝ≥0} {S : Set E}
    (hg : LipschitzWith K g) :
    HasUniqueGlobalIVPOn (fun _ ↦ g) S := by
  have hg_cont : Continuous (uncurry fun _ : ℝ ↦ g) := hg.continuous.comp continuous_snd
  exact hasUniqueGlobalIVPOn_of_lipschitzWith hg_cont.continuousOn ⟨K, fun _ _ ↦ hg⟩

/-- Global IVP existence and uniqueness on any complete real normed space for a continuous
time-varying affine system `x'(t) = A(t) x(t) + c(t)`, where `A : ℝ → E →L[ℝ] E` and `c : ℝ → E`
are continuous on `Set.Ici 0`. -/
theorem hasUniqueGlobalIVPOn_affine_of_continuousOn {A : ℝ → E →L[ℝ] E} {c : ℝ → E} {S : Set E}
    (hA : ContinuousOn A (Ici 0)) (hc : ContinuousOn c (Ici 0)) :
    HasUniqueGlobalIVPOn (fun t x ↦ A t x + c t) S := by
  have hf_cont : ContinuousOn (uncurry fun t x ↦ A t x + c t) (Ici 0 ×ˢ univ) := by
    have hA' : ContinuousOn (fun p : ℝ × E ↦ A p.1) (Ici 0 ×ˢ univ) :=
      hA.comp continuousOn_fst fun _ hp ↦ hp.1
    have hc' : ContinuousOn (fun p : ℝ × E ↦ c p.1) (Ici 0 ×ˢ univ) :=
      hc.comp continuousOn_fst fun _ hp ↦ hp.1
    exact (hA'.clm_apply continuousOn_snd).add hc'
  refine hasUniqueGlobalIVPOn_of_compact_lipschitz hf_cont fun a b ha _ ↦ ?_
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hA.mono fun t ht ↦ ha.trans ht.1)
  refine ⟨K, fun t ht x y ↦ ?_⟩
  rw [add_sub_add_right_eq_sub, ← map_sub]
  exact ((A t).le_opNorm (x - y)).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _))

/-- Explicit exponential solution `t ↦ NormedSpace.exp ((t - t₀) • L) x₀` of the autonomous
bounded linear IVP `x'(t) = L (x t)` on `Set.Ici t₀`. -/
theorem isIVPSolutionOn_exp_sub_smul (L : E →L[ℝ] E) (t₀ : ℝ) (x₀ : E) :
    IsIVPSolutionOn (fun _ x ↦ L x) t₀ x₀ (fun t ↦ NormedSpace.exp ((t - t₀) • L) x₀) := by
  refine ⟨by simp, fun t _ ↦ ?_⟩
  have hd1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • L) x₀)
      (L (NormedSpace.exp ((t - t₀) • L) x₀)) (t - t₀) :=
    ((hasDerivAt_exp_smul_const' L (t - t₀)).clm_apply (hasDerivAt_const (t - t₀) x₀)).congr_deriv
      (by simp [mul_apply_eq_comp])
  have hd_comp := hd1.scomp t ((hasDerivAt_id' t).sub_const t₀)
  exact (hd_comp.congr_deriv (one_smul ℝ _)).hasDerivWithinAt

/-- Global IVP existence and uniqueness for an autonomous bounded linear operator `L : E →L[ℝ] E`
on a complete real normed space. -/
theorem hasUniqueGlobalIVPOn_autonomous_linear (L : E →L[ℝ] E) (S : Set E) :
    HasUniqueGlobalIVPOn (fun _ x ↦ L x) S :=
  hasUniqueGlobalIVPOn_autonomous_of_lipschitzWith L.lipschitzWith

/-- Explicit matrix-exponential IVP solution `t ↦ exp ((t - t₀) • A.toEuclideanLin) x₀` for the
autonomous linear system `x'(t) = A x(t)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isIVPSolutionOn_matrix_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsIVPSolutionOn (fun _ x ↦ A.toEuclideanLin x) t₀ x₀
      (fun t ↦ NormedSpace.exp ((t - t₀) • A.toEuclideanLin.toContinuousLinearMap) x₀) :=
  isIVPSolutionOn_exp_sub_smul A.toEuclideanLin.toContinuousLinearMap t₀ x₀

/-- Global IVP existence and uniqueness for the autonomous matrix linear system
`x'(t) = A x(t)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem hasUniqueGlobalIVPOn_matrix_toEuclideanLin {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    HasUniqueGlobalIVPOn (fun _ x ↦ A.toEuclideanLin x) S :=
  hasUniqueGlobalIVPOn_autonomous_linear A.toEuclideanLin.toContinuousLinearMap S

end GlobalIVPInstantiations

/-! ### 2. Positively Invariant Sets and the Linear Eigenvector-Span Example -/

section PositiveInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set `S : Set E` is positively (forward) invariant for the non-autonomous IVP `x' = f(t, x)`
from every initial time `t₀ ≥ 0` if every forward IVP solution starting in `S` at any `t₀ ≥ 0`
remains in `S` for all `t ≥ t₀`. -/
def IsPositivelyInvariantIVP (f : ℝ → E → E) (S : Set E) : Prop :=
  ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ S, ∀ x : ℝ → E, IsIVPSolutionOn f t₀ x₀ x → ∀ t ∈ Ici t₀, x t ∈ S

/-- Definitional equality for `ODE.IsPositivelyInvariantIVP`. -/
theorem isPositivelyInvariantIVP_def (f : ℝ → E → E) (S : Set E) :
    IsPositivelyInvariantIVP f S =
      (∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ S, ∀ x : ℝ → E,
        IsIVPSolutionOn f t₀ x₀ x → ∀ t ∈ Ici t₀, x t ∈ S) := rfl

@[simp, grind =]
theorem isPositivelyInvariantIVP_iff {f : ℝ → E → E} {S : Set E} :
    IsPositivelyInvariantIVP f S ↔
      ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ ∈ S, ∀ x : ℝ → E,
        IsIVPSolutionOn f t₀ x₀ x → ∀ t ∈ Ici t₀, x t ∈ S := Iff.rfl

/-- A set `S : Set E` is positively invariant from initial time `0` for `x' = f(t, x)` if every
forward IVP solution starting in `S` at `t₀ = 0` remains in `S` for all `t ≥ 0`. -/
def IsPositivelyInvariantFromZero (f : ℝ → E → E) (S : Set E) : Prop :=
  ∀ x₀ ∈ S, ∀ x : ℝ → E, IsIVPSolutionOn f 0 x₀ x → ∀ t ∈ Ici (0 : ℝ), x t ∈ S

/-- Definitional equality for `ODE.IsPositivelyInvariantFromZero`. -/
theorem isPositivelyInvariantFromZero_def (f : ℝ → E → E) (S : Set E) :
    IsPositivelyInvariantFromZero f S =
      (∀ x₀ ∈ S, ∀ x : ℝ → E, IsIVPSolutionOn f 0 x₀ x → ∀ t ∈ Ici (0 : ℝ), x t ∈ S) := rfl

@[simp, grind =]
theorem isPositivelyInvariantFromZero_iff {f : ℝ → E → E} {S : Set E} :
    IsPositivelyInvariantFromZero f S ↔
      ∀ x₀ ∈ S, ∀ x : ℝ → E, IsIVPSolutionOn f 0 x₀ x → ∀ t ∈ Ici (0 : ℝ), x t ∈ S := Iff.rfl

/-- Forward invariance from every `t₀ ≥ 0` implies forward invariance from `t₀ = 0`. -/
theorem IsPositivelyInvariantIVP.isPositivelyInvariantFromZero {f : ℝ → E → E} {S : Set E}
    (h : IsPositivelyInvariantIVP f S) : IsPositivelyInvariantFromZero f S :=
  h 0 le_rfl

/-- For an autonomous vector field `fun _ ↦ g`, positive invariance from every initial time
`t₀ ≥ 0` is equivalent to positive invariance from initial time `t₀ = 0`. -/
theorem isPositivelyInvariantIVP_autonomous_iff_fromZero {g : E → E} {S : Set E} :
    IsPositivelyInvariantIVP (fun _ ↦ g) S ↔ IsPositivelyInvariantFromZero (fun _ ↦ g) S := by
  refine ⟨IsPositivelyInvariantIVP.isPositivelyInvariantFromZero, fun h0 t₀ _ x₀ hx₀ x hx t ht ↦ ?_⟩
  have hmem := h0 x₀ hx₀ (fun s ↦ x (t₀ + s)) hx.autonomous_shift_zero (t - t₀) (sub_nonneg.mpr ht)
  simpa only [add_sub_cancel] using hmem

end PositiveInvariance

section LinearEigenvectorSpan

/-- For any eigenvector `v ∈ Module.End.eigenspace L.toLinearMap μ` of a bounded linear operator
`L : E →L[ℝ] E` on a complete real normed space, the operator exponential acts by scalar
multiplication `exp (t • L) v = Real.exp (μ * t) • v` for all `t ≥ 0`. -/
theorem exp_smul_apply_of_mem_eigenspace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (L : E →L[ℝ] E) {μ : ℝ} {v : E} {t : ℝ}
    (hv : v ∈ Module.End.eigenspace L.toLinearMap μ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • L) v = Real.exp (μ * t) • v := by
  have hLv : L v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  have hsol_exp : IsIVPSolutionOn (fun _ x ↦ L x) 0 v (fun s ↦ NormedSpace.exp (s • L) v) := by
    simpa only [sub_zero] using isIVPSolutionOn_exp_sub_smul L 0 v
  have hsol_eig : IsIVPSolutionOn (fun _ x ↦ L x) 0 v (fun s ↦ Real.exp (μ * s) • v) := by
    refine ⟨by simp, fun s _ ↦ ?_⟩
    have hd_sc : HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r)) (Real.exp (μ * s) * μ) s :=
      (((hasDerivAt_id' s).const_mul μ).exp).congr_deriv (by ring)
    have hd_vec : HasDerivAt (fun r : ℝ ↦ Real.exp (μ * r) • v) (L (Real.exp (μ * s) • v)) s :=
      (hd_sc.smul_const v).congr_deriv (by rw [map_smul, hLv, smul_smul, mul_comm])
    exact hd_vec.hasDerivWithinAt
  exact (hasUniqueGlobalIVPOn_autonomous_linear L univ).eqOn le_rfl (mem_univ v)
    hsol_exp hsol_eig ht

/-- Every `L`-invariant submodule `W` of a finite-dimensional real normed space `E` is positively
invariant under the linear IVP `x'(t) = L (x t)`. -/
theorem isPositivelyInvariantIVP_submodule_of_mapsTo {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E) (W : Submodule ℝ E)
    (hW : ∀ v ∈ W, L v ∈ W) :
    IsPositivelyInvariantIVP (fun _ x ↦ L x) (W : Set E) := by
  have htan : ∀ v ∈ (W : Set E), L v ∈ tangentConeAt ℝ≥0 (W : Set E) v := fun v hv ↦ by
    have hadd : v + L v ∈ (W : Set E) := W.add_mem hv (hW v hv)
    simpa only [add_sub_cancel_left] using sub_mem_tangentConeAt_of_convex W.convex hv hadd
  have hexp_mem := (exp_smul_apply_mem_iff_mem_tangentConeAt W.isClosed_of_finiteDimensional L).mpr
    htan
  intro t₀ ht₀ x₀ hx₀ x hx t ht
  rw [(hasUniqueGlobalIVPOn_autonomous_linear L univ).eqOn ht₀ (mem_univ x₀)
    hx (isIVPSolutionOn_exp_sub_smul L t₀ x₀) ht]
  exact hexp_mem (t - t₀) (sub_nonneg.mpr ht) x₀ hx₀

/-- Any `A.toEuclideanLin`-invariant submodule `W` of `EuclideanSpace ℝ (Fin n)` is positively
invariant for the matrix linear system `x'(t) = A x(t)`. -/
theorem isPositivelyInvariantIVP_matrix_submodule {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ v ∈ W, A.toEuclideanLin v ∈ W) :
    IsPositivelyInvariantIVP (fun _ x ↦ A.toEuclideanLin x)
      (W : Set (EuclideanSpace ℝ (Fin n))) :=
  isPositivelyInvariantIVP_submodule_of_mapsTo A.toEuclideanLin.toContinuousLinearMap W hW

/-- The span of all eigenvectors of `A.toEuclideanLin` (`⨆ μ : ℝ, eigenspace A.toEuclideanLin μ`)
is positively invariant for the linear system `x'(t) = A x(t)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem isPositivelyInvariantIVP_iSup_eigenspace {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    IsPositivelyInvariantIVP (fun _ x ↦ A.toEuclideanLin x)
      ((⨆ μ : ℝ, Module.End.eigenspace A.toEuclideanLin μ :
        Submodule ℝ (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n))) := by
  refine isPositivelyInvariantIVP_matrix_submodule A _ fun v hv ↦ ?_
  have hmap : (⨆ μ : ℝ, Module.End.eigenspace A.toEuclideanLin μ).map A.toEuclideanLin ≤
      ⨆ μ : ℝ, Module.End.eigenspace A.toEuclideanLin μ := by
    rw [Submodule.map_iSup]
    refine iSup_le fun μ ↦ ?_
    rintro w ⟨u, hu, rfl⟩
    refine Submodule.mem_iSup_of_mem μ ?_
    rw [Module.End.mem_eigenspace_iff.mp hu]
    exact Submodule.smul_mem _ μ hu
  exact hmap (Submodule.mem_map_of_mem hv)

end LinearEigenvectorSpan

/-! ### 3. Bouligand Tangent Cone Distance-Quotient `liminf` Formula -/

section TangentConeLiminf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Nonnegativity of the Bouligand distance quotient `Metric.infDist (x + t • y) S / t` for
`t > 0`. -/
theorem infDist_smul_div_nonneg (S : Set E) (x y : E) {t : ℝ} (ht : 0 < t) :
    0 ≤ Metric.infDist (x + t • y) S / t :=
  div_nonneg Metric.infDist_nonneg ht.le

/-- Upper bound `Metric.infDist (x + t • y) S / t ≤ ‖y‖` for every `x ∈ closure S`, `y : E`, and
`t > 0`. -/
theorem infDist_smul_div_le_norm_of_mem_closure {S : Set E} {x : E} (y : E) {t : ℝ}
    (hx : x ∈ closure S) (ht : 0 < t) :
    Metric.infDist (x + t • y) S / t ≤ ‖y‖ := by
  rw [div_le_iff₀ ht]
  calc Metric.infDist (x + t • y) S
      ≤ Metric.infDist x S + dist (x + t • y) x := Metric.infDist_le_infDist_add_dist
    _ = ‖t • y‖ := by rw [Metric.infDist_zero_of_mem_closure hx, zero_add, dist_self_add_left]
    _ = ‖y‖ * t := by rw [norm_smul, Real.norm_of_nonneg ht.le, mul_comm]

/-- For `x ∈ closure S`, the distance quotient `t ↦ Metric.infDist (x + t • y) S / t` is bounded
above, cobounded above, bounded below, and cobounded below along `𝓝[>] (0 : ℝ)`. -/
theorem isBoundedUnder_infDist_smul_div {S : Set E} {x : E} (y : E) (hx : x ∈ closure S) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ Metric.infDist (x + t • y) S / t) ∧
    IsCoboundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ Metric.infDist (x + t • y) S / t) ∧
    IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ Metric.infDist (x + t • y) S / t) ∧
    IsCoboundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) (fun t ↦ Metric.infDist (x + t • y) S / t) := by
  have hle : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun t ↦ Metric.infDist (x + t • y) S / t) :=
    ⟨‖y‖, eventually_map.mpr (eventually_nhdsWithin_of_forall fun t ht ↦
      infDist_smul_div_le_norm_of_mem_closure y hx (mem_Ioi.mp ht))⟩
  have hge : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun t ↦ Metric.infDist (x + t • y) S / t) :=
    ⟨0, eventually_map.mpr (eventually_nhdsWithin_of_forall fun t ht ↦
      infDist_smul_div_nonneg S x y (mem_Ioi.mp ht))⟩
  exact ⟨hle, hge.isCobounded_le, hge, hle.isCobounded_ge⟩

/-- Distance-quotient `liminf` characterization of `posTangentConeAt S x` at any point
`x ∈ closure S`: a vector `y : E` belongs to `posTangentConeAt S x` if and only if
`Filter.liminf (fun t : ℝ ↦ Metric.infDist (x + t • y) S / t) (𝓝[>] 0) = 0`. -/
theorem mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero {S : Set E} {x y : E}
    (hx : x ∈ closure S) :
    y ∈ posTangentConeAt S x ↔
      Filter.liminf (fun t : ℝ ↦ Metric.infDist (x + t • y) S / t) (𝓝[>] 0) = 0 := by
  have hSne : S.Nonempty := closure_nonempty_iff.mp ⟨x, hx⟩
  set q : ℝ → ℝ := fun t ↦ Metric.infDist (x + t • y) S / t
  obtain ⟨-, -, hbdd_ge, hcob_ge⟩ := isBoundedUnder_infDist_smul_div y hx
  have h0_le : 0 ≤ Filter.liminf q (𝓝[>] 0) :=
    le_liminf_of_le hcob_ge (eventually_nhdsWithin_of_forall fun t ht ↦
      infDist_smul_div_nonneg S x y (mem_Ioi.mp ht))
  rw [show posTangentConeAt S x = tangentConeAt ℝ≥0 S x from rfl,
    mem_tangentConeAt_nnreal_iff_infDist hSne]
  constructor
  · rintro ⟨h, hh_pos, hh0, hlim⟩
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) h0_le
    rw [zero_add]
    have htend : Tendsto h atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within h hh0
        (Eventually.of_forall fun k ↦ mem_Ioi.mpr (hh_pos k))
    have hev : ∀ᶠ k in atTop, q (h k) ≤ ε :=
      (hlim.eventually (gt_mem_nhds hε)).mono fun _ hk ↦ hk.le
    have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), q t ≤ ε := by
      rw [Filter.Frequently]
      intro hnot
      obtain ⟨k, hk1, hk2⟩ := (hev.and (htend.eventually hnot)).exists
      exact hk2 hk1
    exact liminf_le_of_frequently_le hfreq hbdd_ge
  · intro hliminf
    have hex : ∀ k : ℕ, ∃ t : ℝ, q t < 1 / (k + 1 : ℝ) ∧ t ∈ Ioo 0 (1 / (k + 1 : ℝ)) := by
      intro k
      have hε : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
      have hlt : Filter.liminf q (𝓝[>] 0) < 1 / (k + 1 : ℝ) := by rwa [hliminf]
      have hfreq : ∃ᶠ t in 𝓝[>] (0 : ℝ), q t < 1 / (k + 1 : ℝ) :=
        frequently_lt_of_liminf_lt hcob_ge hlt
      exact (hfreq.and_eventually (Ioo_mem_nhdsGT hε)).exists
    choose h hh using hex
    refine ⟨h, fun k ↦ (hh k).2.1,
      squeeze_zero (fun k ↦ (hh k).2.1.le) (fun k ↦ (hh k).2.2.le)
        tendsto_one_div_add_atTop_nhds_zero_nat,
      squeeze_zero (fun k ↦ infDist_smul_div_nonneg S x y (hh k).2.1)
        (fun k ↦ (hh k).1.le) tendsto_one_div_add_atTop_nhds_zero_nat⟩

/-- Distance-quotient `liminf` characterization of `posTangentConeAt S x` at any point `x ∈ S`. -/
theorem mem_posTangentConeAt_iff_liminf_of_mem {S : Set E} {x y : E} (hx : x ∈ S) :
    y ∈ posTangentConeAt S x ↔
      Filter.liminf (fun t : ℝ ↦ Metric.infDist (x + t • y) S / t) (𝓝[>] 0) = 0 :=
  mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero (subset_closure hx)

/-- Distance-quotient `liminf` characterization of `posTangentConeAt S x` at any boundary point
`x ∈ frontier S`. -/
theorem mem_posTangentConeAt_iff_liminf_of_mem_frontier {S : Set E} {x y : E}
    (hx : x ∈ frontier S) :
    y ∈ posTangentConeAt S x ↔
      Filter.liminf (fun t : ℝ ↦ Metric.infDist (x + t • y) S / t) (𝓝[>] 0) = 0 :=
  mem_posTangentConeAt_iff_liminf_infDist_div_eq_zero hx.1

/-- For a convex set `S : Set E` and `x ∈ S`, `y ∈ posTangentConeAt S x` if and only if the
distance quotient `t ↦ Metric.infDist (x + t • y) S / t` converges to `0` along `𝓝[>] 0`. -/
theorem mem_posTangentConeAt_iff_tendsto_infDist_div_of_convex {S : Set E} {x y : E}
    (hS : Convex ℝ S) (hx : x ∈ S) :
    y ∈ posTangentConeAt S x ↔
      Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • y) S / t) (𝓝[>] 0) (𝓝 0) :=
  mem_tangentConeAt_nnreal_iff_tendsto_infDist_of_convex hS hx

end TangentConeLiminf

/-! ### 4. Nagumo's Theorem for Continuous Non-Autonomous Systems -/

section NagumoNonautonomous

/-- Necessity of the Bouligand tangent-cone condition in any real normed space: if `S` is
positively invariant from all `t₀ ≥ 0` and admits global IVP solutions starting in `S`, then
`f t x ∈ posTangentConeAt S x` for every `t ≥ 0` and `x ∈ S`. -/
theorem IsPositivelyInvariantIVP.mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → E} {S : Set E} {t : ℝ} {x : E}
    (hinv : IsPositivelyInvariantIVP f S) (huniq : HasUniqueGlobalIVPOn f S)
    (ht : 0 ≤ t) (hx : x ∈ S) :
    f t x ∈ posTangentConeAt S x := by
  obtain ⟨γ, hγ, -⟩ := huniq t ht x hx
  have hmem := hinv t ht x hx γ hγ
  have hshift_init : γ (t + 0) = x := by rw [add_zero, hγ.init]
  have hinner : HasDerivWithinAt (fun s : ℝ ↦ t + s) 1 (Ici 0) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_add t).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ ↦ t + s) (Ici 0) (Ici t) :=
    fun s hs ↦ le_add_of_nonneg_right hs
  have hγ_t : HasDerivWithinAt γ (f t x) (Ici t) (t + 0) := by
    simpa only [add_zero, hγ.init] using hγ.hasDerivWithinAt le_rfl
  have hshift_deriv : HasDerivWithinAt (fun s : ℝ ↦ γ (t + s)) (f t x) (Ici 0) 0 :=
    (hγ_t.scomp 0 hinner hmaps).congr_deriv (one_smul ℝ _)
  refine hasDerivWithinAt_mem_tangentConeAt hshift_init hshift_deriv ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hmem (t + s) (le_add_of_nonneg_right hs)

section InnerProductHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Obtuse-angle tangent-cone inequality for the Hilbert metric projection `P` onto a nonempty
complete convex set `S`: if `v ∈ posTangentConeAt S (P y)`, then `⟪y - P y, v⟫_ℝ ≤ 0`. -/
private lemma inner_sub_hilbertProjection_le_zero_of_mem_posTangentConeAt
    {S : Set E} (hne : S.Nonempty) (hcomp : IsComplete S) (hconv : Convex ℝ S)
    {v y : E} (hv : v ∈ posTangentConeAt S (GameTheory.hilbertProjection S hne hcomp hconv y)) :
    ⟪y - GameTheory.hilbertProjection S hne hcomp hconv y, v⟫_ℝ ≤ 0 := by
  set p := GameTheory.hilbertProjection S hne hcomp hconv y
  obtain ⟨h, q, hh_pos, -, hqS, hq_lim⟩ := mem_tangentConeAt_nnreal_iff_seq.mp hv
  have hle : ∀ k : ℕ, ⟪y - p, (h k)⁻¹ • (q k - p)⟫_ℝ ≤ 0 := fun k ↦ by
    rw [real_inner_smul_right]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (hh_pos k).le)
      (GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv y (hqS k))
  exact le_of_tendsto' (Filter.Tendsto.inner tendsto_const_nhds hq_lim) hle

/-- Squared-distance minimality of `GameTheory.hilbertProjection` over `S`. -/
private lemma norm_sub_hilbertProjection_sq_le {S : Set E} (hne : S.Nonempty)
    (hcomp : IsComplete S) (hconv : Convex ℝ S) (z : E) {w : E} (hw : w ∈ S) :
    ‖z - GameTheory.hilbertProjection S hne hcomp hconv z‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
  set p := GameTheory.hilbertProjection S hne hcomp hconv z
  have hsub : z - w = (z - p) - (w - p) := by abel
  have hinner : ⟪z - p, w - p⟫_ℝ ≤ 0 :=
    GameTheory.inner_hilbertProjection_le_zero hne hcomp hconv z hw
  have hsq : ‖z - w‖ ^ 2 = ‖z - p‖ ^ 2 - 2 * ⟪z - p, w - p⟫_ℝ + ‖w - p‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real]
  linarith [sq_nonneg ‖w - p‖]

end InnerProductHelpers

section InnerProductFiniteDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Local viable trajectory step via Cauchy–Peano existence for the projected vector field
`y ↦ f t (P y)` and lower-right Dini comparison on `‖y(t) - P(y(t))‖²`. -/
private lemma exists_local_viable_Icc_of_posTangentConeAt {f : ℝ → E → E} {S : Set E}
    (hne : S.Nonempty) (hS : IsClosed S) (hconv : Convex ℝ S)
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (htan : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, f t x ∈ posTangentConeAt S x)
    {t₁ : ℝ} (ht₁ : 0 ≤ t₁) {x₁ : E} (hx₁ : x₁ ∈ S) :
    ∃ (δ : ℝ) (y : ℝ → E), 0 < δ ∧ y t₁ = x₁ ∧
      (∀ t ∈ Icc t₁ (t₁ + δ), y t ∈ S) ∧
      ∀ t ∈ Icc t₁ (t₁ + δ), HasDerivWithinAt y (f t (y t)) (Icc t₁ (t₁ + δ)) t := by
  have hcomp : IsComplete S := hS.isComplete
  let P : E → E := GameTheory.hilbertProjection S hne hcomp hconv
  have hP_cont : Continuous P := GameTheory.continuous_hilbertProjection S hne hcomp hconv
  let F : ℝ → E → E := fun t z ↦ f t (P z)
  have hF_cont : ContinuousOn (uncurry F) (Ici 0 ×ˢ univ) :=
    hf.comp (continuousOn_fst.prodMk (hP_cont.comp continuous_snd).continuousOn)
      fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hbox_sub : Icc t₁ (t₁ + 1) ×ˢ closedBall x₁ 1 ⊆ Ici 0 ×ˢ univ :=
    fun p hp ↦ ⟨ht₁.trans hp.1.1, mem_univ _⟩
  have hK_compact : IsCompact (Icc t₁ (t₁ + 1) ×ˢ closedBall x₁ 1) :=
    isCompact_Icc.prod (isCompact_closedBall x₁ 1)
  obtain ⟨M, hM⟩ := hK_compact.exists_bound_of_continuousOn (hF_cont.mono hbox_sub)
  let L : ℝ := max M 0 + 1
  have hL_pos : 0 < L := by positivity
  let δ : ℝ := min 1 (1 / L)
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos zero_lt_one hL_pos)
  have hsub_δ : Icc t₁ (t₁ + δ) ×ˢ closedBall x₁ 1 ⊆ Icc t₁ (t₁ + 1) ×ˢ closedBall x₁ 1 :=
    prod_subset_prod_left (Icc_subset_Icc_right (by linarith [min_le_left 1 (1 / L)]))
  have ht₁_mem : t₁ ∈ Icc t₁ (t₁ + δ) := ⟨le_rfl, by linarith⟩
  have hmul : L * max (t₁ + δ - t₁) (t₁ - t₁) ≤ 1 := by
    rw [add_sub_cancel_left, sub_self, max_eq_left hδ_pos.le]
    calc L * δ ≤ L * (1 / L) := mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = 1 := mul_one_div_cancel hL_pos.ne'
  have hF_bound : ∀ t ∈ Icc t₁ (t₁ + δ), ∀ z ∈ closedBall x₁ 1, ‖F t z‖ ≤ L := fun t ht z hz ↦
    (hM (t, z) (hsub_δ ⟨ht, hz⟩)).trans
      ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
  obtain ⟨y, hy_cont, hy_init, -, hy_deriv⟩ :=
    exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn ht₁_mem zero_le_one hL_pos.le hmul
      (hF_cont.mono (hsub_δ.trans hbox_sub)) hF_bound
  let φ : ℝ → ℝ := fun s ↦ ‖y (t₁ + s) - P (y (t₁ + s))‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 δ) :=
    (((hy_cont.comp (continuous_const.add continuous_id)).sub
      (hP_cont.comp (hy_cont.comp (continuous_const.add continuous_id)))).norm.pow 2).continuousOn
  have hdini : ∀ s ∈ Ico 0 δ, ∀ ε > 0, ∀ η > 0,
      ∃ h ∈ Ioo 0 η, φ (s + h) ≤ φ s + ε * h := by
    rintro s ⟨hs0, hsδ⟩ ε hε η hη
    set t : ℝ := t₁ + s
    have ht_def : t = t₁ + s := rfl
    have ht_icc : t ∈ Icc t₁ (t₁ + δ) := ⟨by linarith, by linarith⟩
    have ht_nonneg : 0 ≤ t := by linarith
    have hnhds_r : Icc t₁ (t₁ + δ) ∈ 𝓝[Ici t] t :=
      Filter.mem_of_superset
        (inter_mem_nhdsWithin (Ici t) (Iic_mem_nhds (by linarith)))
        fun r hr ↦ ⟨ht_icc.1.trans hr.1, hr.2⟩
    have hd_right : HasDerivWithinAt y (F t (y t)) (Ici t) t :=
      (hy_deriv t ht_icc).mono_of_mem_nhdsWithin hnhds_r
    have hid_gt : Tendsto (fun h : ℝ ↦ h) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hslope : Tendsto (fun h : ℝ ↦ h⁻¹ • (y (t + h) - y t)) (𝓝[>] 0) (𝓝 (F t (y t))) := by
      have h1 := hasDerivWithinAt_iff_tendsto_slope.mp hd_right
      have hmap : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝[Ici t \ {t}] t) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa only [add_zero] using tendsto_const_nhds.add hid_gt) ?_
        filter_upwards [self_mem_nhdsWithin] with h hh
        have hh_pos : 0 < h := mem_Ioi.mp hh
        exact ⟨le_add_of_nonneg_right hh_pos.le, ne_of_gt (lt_add_of_pos_right t hh_pos)⟩
      refine (h1.comp hmap).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h _
      simp only [Function.comp_def, slope_def_module, add_sub_cancel_left]
    have hdiff0 : Tendsto (fun h : ℝ ↦ y (t + h) - y t) (𝓝[>] 0) (𝓝 0) := by
      have ht_add : Tendsto (fun h : ℝ ↦ t + h) (𝓝[>] 0) (𝓝 t) := by
        simpa only [add_zero] using (tendsto_const_nhds (x := t)).add hid_gt
      have hc1 : Tendsto (fun h : ℝ ↦ y (t + h)) (𝓝[>] 0) (𝓝 (y t)) :=
        (hy_cont.tendsto t).comp ht_add
      simpa only [sub_self] using hc1.sub_const (y t)
    let ψ : ℝ → ℝ := fun h ↦
      2 * ⟪y t - P (y t), h⁻¹ • (y (t + h) - y t)⟫_ℝ +
        ‖y (t + h) - y t‖ * ‖h⁻¹ • (y (t + h) - y t)‖
    have hψ_lim : Tendsto ψ (𝓝[>] 0) (𝓝 (2 * ⟪y t - P (y t), F t (y t)⟫_ℝ)) := by
      have h1 :=
        (Filter.Tendsto.inner (tendsto_const_nhds (x := y t - P (y t))) hslope).const_mul (2 : ℝ)
      have h2 : Tendsto (fun h : ℝ ↦ ‖y (t + h) - y t‖ * ‖h⁻¹ • (y (t + h) - y t)‖)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [norm_zero, zero_mul] using hdiff0.norm.mul hslope.norm
      simpa only [add_zero] using h1.add h2
    have hinner_le : 2 * ⟪y t - P (y t), F t (y t)⟫_ℝ ≤ 0 := by
      have hp_mem : P (y t) ∈ S := GameTheory.hilbertProjection_mem S hne hcomp hconv (y t)
      have hv := htan t ht_nonneg (P (y t)) hp_mem
      linarith [inner_sub_hilbertProjection_le_zero_of_mem_posTangentConeAt hne hcomp hconv hv]
    have hwin : Ioo (0 : ℝ) (min η (δ - s)) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (lt_min hη (sub_pos.mpr hsδ))
    obtain ⟨h, hh_ioo, hψ_lt⟩ := Filter.nonempty_of_mem
      (Filter.inter_mem hwin (hψ_lim.eventually (gt_mem_nhds (hinner_le.trans_lt hε))))
    have hh_pos : 0 < h := hh_ioo.1
    refine ⟨h, ⟨hh_pos, hh_ioo.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have hmin : φ (s + h) ≤ ‖y (t + h) - P (y t)‖ ^ 2 := by
      have hadd_eq : t₁ + (s + h) = t + h := by linarith [ht_def]
      dsimp only [φ]
      rw [hadd_eq]
      exact norm_sub_hilbertProjection_sq_le hne hcomp hconv (y (t + h))
        (GameTheory.hilbertProjection_mem S hne hcomp hconv (y t))
    have hexp : ‖y (t + h) - P (y t)‖ ^ 2 = φ s + h * ψ h := by
      have hsplit : y (t + h) - P (y t) = (y t - P (y t)) + (y (t + h) - y t) := by abel
      have hsmul : y (t + h) - y t = h • (h⁻¹ • (y (t + h) - y t)) := by
        rw [smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul]
      rw [hsplit, norm_add_sq_real]
      have hterm1 : 2 * ⟪y t - P (y t), y (t + h) - y t⟫_ℝ =
          h * (2 * ⟪y t - P (y t), h⁻¹ • (y (t + h) - y t)⟫_ℝ) := by
        conv_lhs => rw [hsmul]
        rw [real_inner_smul_right]; ring
      have hterm2 : ‖y (t + h) - y t‖ ^ 2 =
          h * (‖y (t + h) - y t‖ * ‖h⁻¹ • (y (t + h) - y t)‖) := by
        rw [sq]
        conv_lhs => rhs; rw [hsmul]
        rw [norm_smul, Real.norm_of_nonneg hh_pos.le]; ring
      dsimp only [φ, ψ, t]
      linarith
    have hmul_lt : h * ψ h < ε * h := by nlinarith [show ψ h < ε from hψ_lt]
    linarith
  have hPx₁ : P x₁ = x₁ := GameTheory.hilbertProjection_eq_self hne hcomp hconv hx₁
  have hφ0 : φ 0 = 0 := by
    dsimp only [φ]
    rw [add_zero, hy_init, hPx₁, sub_self, norm_zero, zero_pow two_ne_zero]
  have hy_mem : ∀ t ∈ Icc t₁ (t₁ + δ), y t ∈ S := fun t ht ↦ by
    have hs : t - t₁ ∈ Icc 0 δ := ⟨sub_nonneg.mpr ht.1, by linarith [ht.2]⟩
    have hle0 := hφ0 ▸ le_of_lower_dini_nonpos hφ_cont hdini (t - t₁) hs
    have hsq0 : ‖y t - P (y t)‖ ^ 2 ≤ 0 := by simpa only [φ, add_sub_cancel] using hle0
    have heq_p : y t = P (y t) :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
    rw [heq_p]
    exact GameTheory.hilbertProjection_mem S hne hcomp hconv (y t)
  refine ⟨δ, y, hδ_pos, hy_init, hy_mem, fun t ht ↦ ?_⟩
  have hPy : P (y t) = y t := GameTheory.hilbertProjection_eq_self hne hcomp hconv (hy_mem t ht)
  simpa only [F, hPy] using hy_deriv t ht

/-- On a finite-dimensional real inner product space, a closed convex set `S` is positively
invariant for a continuous non-autonomous IVP `x'(t) = f(t, x(t))` with globally unique solutions
on `S` if and only if `f t x ∈ posTangentConeAt S x` for all `t ≥ 0` and all `x ∈ S`. -/
theorem isPositivelyInvariantIVP_iff_forall_mem_posTangentConeAt {f : ℝ → E → E} {S : Set E}
    (hS : IsClosed S) (hconv : Convex ℝ S)
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f S) :
    IsPositivelyInvariantIVP f S ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ S, f t x ∈ posTangentConeAt S x := by
  refine ⟨fun hinv t ht x hx ↦ hinv.mem_posTangentConeAt huniq ht hx, fun htan ↦ ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [IsPositivelyInvariantIVP]
  intro t₀ ht₀ x₀ hx₀ x hx T hT
  have hstep : ∀ t₁ : ℝ, t₀ ≤ t₁ → x t₁ ∈ S →
      ∃ δ > (0 : ℝ), ∀ τ ∈ Icc t₁ (t₁ + δ), x τ ∈ S := by
    intro t₁ ht₀₁ hxt₁
    have ht₁ : 0 ≤ t₁ := ht₀.trans ht₀₁
    obtain ⟨δ, y, hδ, hy_init, hy_mem, hy_deriv⟩ :=
      exists_local_viable_Icc_of_posTangentConeAt hne hS hconv hf htan ht₁ hxt₁
    obtain ⟨z, hz, -⟩ := huniq (t₁ + δ) (by linarith) (y (t₁ + δ))
      (hy_mem (t₁ + δ) ⟨by linarith, le_rfl⟩)
    have hw : IsIVPSolutionOn f t₁ (x t₁) (glueIVP (t₁ + δ) y z) :=
      isIVPSolutionOn_glueIVP (by linarith) hy_init hy_deriv hz
    have heq := huniq.eqOn ht₁ hxt₁ (hx.restrict ht₀₁) hw
    refine ⟨δ, hδ, fun τ hτ ↦ ?_⟩
    rw [heq hτ.1, glueIVP_of_le y z hτ.2]
    exact hy_mem τ hτ
  let A : Set ℝ := {s ∈ Icc t₀ T | ∀ τ ∈ Icc t₀ s, x τ ∈ S}
  have ht₀_A : t₀ ∈ A := ⟨⟨le_rfl, hT⟩, fun τ hτ ↦ by
    rw [le_antisymm hτ.2 hτ.1, hx.init]; exact hx₀⟩
  have hA_ne : A.Nonempty := ⟨t₀, ht₀_A⟩
  have hA_bdd : BddAbove A := ⟨T, fun _ hs ↦ hs.1.2⟩
  set sStar : ℝ := sSup A
  have hsStar_icc : sStar ∈ Icc t₀ T :=
    ⟨le_csSup hA_bdd ht₀_A, csSup_le hA_ne fun _ hs ↦ hs.1.2⟩
  have hsStar_lt_mem : ∀ τ : ℝ, t₀ ≤ τ → τ < sStar → x τ ∈ S := fun τ hτ₀ hτ_lt ↦ by
    obtain ⟨s, hsA, hτs⟩ := exists_lt_of_lt_csSup hA_ne hτ_lt
    exact hsA.2 τ ⟨hτ₀, hτs.le⟩
  have hxsStar : x sStar ∈ S := by
    rcases eq_or_lt_of_le hsStar_icc.1 with h_eq | h_pos
    · rw [← h_eq, hx.init]; exact hx₀
    · let seq : ℕ → ℝ := fun k ↦ sStar - (sStar - t₀) / (k + 1 : ℝ)
      have hseq_mem : ∀ k : ℕ, seq k ∈ Ici t₀ := fun k ↦ by
        change t₀ ≤ sStar - (sStar - t₀) / (k + 1 : ℝ)
        have hle : (sStar - t₀) / (k + 1 : ℝ) ≤ sStar - t₀ :=
          div_le_self (sub_nonneg.mpr h_pos.le) (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith
      have hseq_lt : ∀ k : ℕ, seq k < sStar := fun k ↦ by
        change sStar - (sStar - t₀) / (k + 1 : ℝ) < sStar
        have hdiv : 0 < (sStar - t₀) / (k + 1 : ℝ) := div_pos (sub_pos.mpr h_pos) (by positivity)
        linarith
      have hseq_lim : Tendsto seq atTop (𝓝 sStar) := by
        have h0 : Tendsto (fun k : ℕ ↦ (sStar - t₀) * (1 / (k + 1 : ℝ))) atTop (𝓝 0) := by
          simpa only [mul_zero] using
            tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (sStar - t₀)
        simpa only [sub_zero, mul_one_div] using tendsto_const_nhds.sub h0
      have hseq_within : Tendsto seq atTop (𝓝[Ici t₀] sStar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
          (Eventually.of_forall hseq_mem)
      exact hS.mem_of_tendsto ((hx.continuousOn sStar hsStar_icc.1).tendsto.comp hseq_within)
        (Eventually.of_forall fun k ↦ hsStar_lt_mem (seq k) (hseq_mem k) (hseq_lt k))
  have hsStar_A : sStar ∈ A := ⟨hsStar_icc, fun τ hτ ↦
    (eq_or_lt_of_le hτ.2).elim (fun h ↦ h ▸ hxsStar) (hsStar_lt_mem τ hτ.1)⟩
  have hsStar_eq : sStar = T := by
    by_contra hne_T
    have hlt_T : sStar < T := lt_of_le_of_ne hsStar_icc.2 hne_T
    obtain ⟨δ, hδ, hδ_mem⟩ := hstep sStar hsStar_icc.1 hxsStar
    let s' : ℝ := min T (sStar + δ)
    have hs'_gt : sStar < s' := lt_min hlt_T (by linarith)
    have hs'_A : s' ∈ A := ⟨⟨hsStar_icc.1.trans hs'_gt.le, min_le_left _ _⟩, fun τ hτ ↦
      (le_total τ sStar).elim (fun hle ↦ hsStar_A.2 τ ⟨hτ.1, hle⟩)
        (fun hge ↦ hδ_mem τ ⟨hge, hτ.2.trans (min_le_right _ _)⟩)⟩
    linarith [le_csSup hA_bdd hs'_A]
  exact hsStar_eq ▸ hxsStar

/-- **Nagumo's theorem for continuous non-autonomous dynamical systems**: let `E` be a
finite-dimensional real inner product space, `S : Set E` a closed convex subset, and
`f : ℝ → E → E` a mapping continuous on `Set.Ici 0 ×ˢ Set.univ` with globally unique forward IVP
solutions starting in `S`. Then `S` is positively invariant from all `t₀ ≥ 0` if and only if
`f t x ∈ posTangentConeAt S x` for all `t ≥ 0` and all boundary points `x ∈ frontier S`. -/
theorem isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt {f : ℝ → E → E} {S : Set E}
    (hS : IsClosed S) (hconv : Convex ℝ S)
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f S) :
    IsPositivelyInvariantIVP f S ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ frontier S, f t x ∈ posTangentConeAt S x := by
  rw [isPositivelyInvariantIVP_iff_forall_mem_posTangentConeAt hS hconv hf huniq]
  exact forall₂_congr fun t _ ↦ forall_mem_tangentConeAt_iff_frontier hS (f t)

/-- Sufficiency of the boundary tangent-cone condition for positive invariance from initial time
`t₀ = 0` on closed convex subsets of finite-dimensional real inner product spaces. -/
theorem isPositivelyInvariantFromZero_of_frontier_mem_posTangentConeAt {f : ℝ → E → E} {S : Set E}
    (hS : IsClosed S) (hconv : Convex ℝ S)
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f S)
    (htan : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ frontier S, f t x ∈ posTangentConeAt S x) :
    IsPositivelyInvariantFromZero f S :=
  ((isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt hS hconv hf huniq).mpr
    htan).isPositivelyInvariantFromZero

/-- For an autonomous continuous vector field `g : E → E` with globally unique forward IVP
solutions on a closed convex set `S`, positive invariance from initial time `t₀ = 0` is equivalent
to `g x ∈ posTangentConeAt S x` for every `x ∈ frontier S`. -/
theorem isPositivelyInvariantFromZero_autonomous_iff_frontier {g : E → E} {S : Set E}
    (hS : IsClosed S) (hconv : Convex ℝ S) (hg : Continuous g)
    (huniq : HasUniqueGlobalIVPOn (fun _ ↦ g) S) :
    IsPositivelyInvariantFromZero (fun _ ↦ g) S ↔
      ∀ x ∈ frontier S, g x ∈ posTangentConeAt S x := by
  have hg_cont : Continuous (uncurry fun _ : ℝ ↦ g) := hg.comp continuous_snd
  rw [← isPositivelyInvariantIVP_autonomous_iff_fromZero,
    isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt hS hconv hg_cont.continuousOn huniq]
  exact ⟨fun h x hx ↦ h 0 le_rfl x hx, fun h _ _ x hx ↦ h x hx⟩

end InnerProductFiniteDim

/-- Specialization of Nagumo's theorem to `EuclideanSpace ℝ (Fin n)`: a closed convex set
`S ⊆ EuclideanSpace ℝ (Fin n)` is positively invariant for `x'(t) = f(t, x(t))` (`t ≥ 0`) if and
only if `f t x ∈ posTangentConeAt S x` for every `t ≥ 0` and every `x ∈ frontier S`. -/
theorem isPositivelyInvariantIVP_euclideanSpace_iff_frontier {n : ℕ}
    {f : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS : IsClosed S) (hconv : Convex ℝ S)
    (hf : ContinuousOn (uncurry f) (Ici 0 ×ˢ univ))
    (huniq : HasUniqueGlobalIVPOn f S) :
    IsPositivelyInvariantIVP f S ↔
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ frontier S, f t x ∈ posTangentConeAt S x :=
  isPositivelyInvariantIVP_iff_frontier_mem_posTangentConeAt hS hconv hf huniq

end NagumoNonautonomous

/-! ### 5. Statement Discrepancy Counterexample (`t₀ = 0` vs `∀ t₀ ≥ 0`) -/

section NonautonomousCounterexample

/-- On `EuclideanSpace ℝ (Fin 1)`, the closed convex half-line `S = {x | 0 ≤ x 0}` and the smooth
non-autonomous vector field `f t _ = EuclideanSpace.single 0 (Real.sin t)` satisfy global IVP
uniqueness and positive invariance from `t₀ = 0` (`x(t) 0 = x(0) 0 + 1 - cos t ≥ 0`), yet at the
boundary point `0 ∈ frontier S` and time `t = 3π/2 ≥ 0` one has `f (3π/2) 0 ∉ posTangentConeAt S 0`
(and hence `¬ IsPositivelyInvariantIVP f S`). -/
theorem isPositivelyInvariantFromZero_sin_halfspace_counterexample :
    let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0}
    let f : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun t _ ↦ EuclideanSpace.single 0 (Real.sin t)
    (IsClosed S ∧ Convex ℝ S) ∧
    (Continuous (uncurry f) ∧ HasUniqueGlobalIVPOn f S) ∧
    IsPositivelyInvariantFromZero f S ∧
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier S ∧
      0 ≤ 3 * Real.pi / 2 ∧
      f (3 * Real.pi / 2) 0 ∉ posTangentConeAt S 0 ∧
      ¬ IsPositivelyInvariantIVP f S) := by
  intro S f
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let coord0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have he₀_0 : coord0 e₀ = 1 := by simp [coord0, e₀]
  have hf_eq : ∀ t x, f t x = Real.sin t • e₀ := fun t _ ↦ by
    ext i; fin_cases i; simp [f, e₀]
  have hS_pre : S = coord0 ⁻¹' Ici 0 := by ext x; simp [S, coord0]
  have hS_closed : IsClosed S := hS_pre ▸ isClosed_Ici.preimage coord0.continuous
  have hS_conv : Convex ℝ S := hS_pre ▸ (convex_Ici 0).linear_preimage coord0.toLinearMap
  have hf_cont : Continuous (uncurry f) := by
    have hfun : uncurry f = fun p : ℝ × EuclideanSpace ℝ (Fin 1) ↦ Real.sin p.1 • e₀ := by
      ext p i; exact congrArg (· i) (hf_eq p.1 p.2)
    rw [hfun]
    exact (Real.continuous_sin.comp continuous_fst).smul continuous_const
  have hf_uniq : HasUniqueGlobalIVPOn f S :=
    hasUniqueGlobalIVPOn_of_lipschitzWith hf_cont.continuousOn
      ⟨0, fun t _ ↦ LipschitzWith.const (EuclideanSpace.single 0 (Real.sin t))⟩
  have hf_fromZero : IsPositivelyInvariantFromZero f S := by
    intro x₀ hx₀ x hx t ht
    let xSol : ℝ → EuclideanSpace ℝ (Fin 1) := fun s ↦ x₀ + (1 - Real.cos s) • e₀
    have hxSol : IsIVPSolutionOn f 0 x₀ xSol := by
      refine ⟨by simp [xSol], fun s _ ↦ ?_⟩
      have hd_sc : HasDerivAt (fun r : ℝ ↦ 1 - Real.cos r) (Real.sin s) s :=
        ((Real.hasDerivAt_cos s).const_sub 1).congr_deriv (neg_neg (Real.sin s))
      have hd_add : HasDerivAt xSol (0 + Real.sin s • e₀) s :=
        (hasDerivAt_const s x₀).add (hd_sc.smul_const e₀)
      exact (hd_add.congr_deriv (by rw [zero_add, ← hf_eq s (xSol s)])).hasDerivWithinAt
    rw [hf_uniq.eqOn le_rfl hx₀ hx hxSol ht]
    have hx₀_ge : 0 ≤ coord0 x₀ := hx₀
    have hxSol_0 : coord0 (xSol t) = coord0 x₀ + (1 - Real.cos t) := by
      simp [xSol, map_add, map_smul, he₀_0]
    change 0 ≤ coord0 (xSol t)
    linarith [Real.cos_le_one t]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := by simp [S]
  have h0_not_int : (0 : EuclideanSpace ℝ (Fin 1)) ∉ interior S := by
    intro hint
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
    let v : EuclideanSpace ℝ (Fin 1) := (-ε / 2) • e₀
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    have hv_ball : v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) ε := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [v]
      rw [norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hv_S : 0 ≤ coord0 v := hball hv_ball
    have hv_0 : coord0 v = -ε / 2 := by simp [v, map_smul, he₀_0]
    linarith
  have h0_front : (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier S :=
    ⟨subset_closure h0_mem, h0_not_int⟩
  have ht_nonneg : 0 ≤ 3 * Real.pi / 2 := by positivity
  have hnot_tan : f (3 * Real.pi / 2) 0 ∉ posTangentConeAt S 0 := by
    intro htan
    obtain ⟨h, y, hh_pos, -, hyS, hlim⟩ := mem_tangentConeAt_nnreal_iff_seq.mp htan
    have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
      have heq_arg : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [heq_arg, Real.sin_add_pi, Real.sin_pi_div_two]
    have hcoord_lim_target : coord0 (f (3 * Real.pi / 2) 0) = -1 := by
      simp [coord0, f, hsin]
    have hcoord_lim : Tendsto (fun k : ℕ ↦ (h k)⁻¹ * y k 0) atTop (𝓝 (-1)) := by
      have h1 := (coord0.continuous.tendsto _).comp hlim
      rw [hcoord_lim_target] at h1
      exact h1.congr fun k ↦ by simp [coord0]
    have hnonneg : ∀ k : ℕ, 0 ≤ (h k)⁻¹ * y k 0 := fun k ↦
      mul_nonneg (inv_nonneg.mpr (hh_pos k).le) (hyS k)
    linarith [ge_of_tendsto' hcoord_lim hnonneg]
  have hnot_inv : ¬ IsPositivelyInvariantIVP f S := fun hinv ↦
    hnot_tan (hinv.mem_posTangentConeAt hf_uniq ht_nonneg h0_mem)
  exact ⟨⟨hS_closed, hS_conv⟩, ⟨hf_cont, hf_uniq⟩, hf_fromZero,
    ⟨h0_front, ht_nonneg, hnot_tan, hnot_inv⟩⟩

end NonautonomousCounterexample

end Papers.arxiv_2207_05429.ODE
