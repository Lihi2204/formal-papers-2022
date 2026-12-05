module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramzi May, "On the convergence of the
   continuous version of the Moudafi's viscosity approximation method", arXiv:2211.06948,
   https://arxiv.org/abs/2211.06948. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2211_06948.ConvexPrelims
public import Papers.arxiv_2211_06948.IntegralPrelims

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Viscosity Operators, Trajectory Definitions, and Global Projected Cauchy Solver

This module formalizes Definition 3.1, the Lipschitz estimates  from
Step 1 of Theorem 3.1, and the global projected Cauchy–Lipschitz solver on `[0, ∞)` used in
Sections 3 and 4 of Ramzi May, *On the convergence of the continuous version of the Moudafi's
viscosity approximation method* (`arXiv:2211.06948`, staged source `main.tex` dated
September 27, 2023).

## Main declarations

- `Papers.arxiv_2211_06948.viscRhs`, `Papers.arxiv_2211_06948.viscRhs_def`,
  `Papers.arxiv_2211_06948.viscRhs_eq_of_mem`, `Papers.arxiv_2211_06948.viscRhs_mem`,
  `Papers.arxiv_2211_06948.norm_viscRhs_sub_le`,
  `Papers.arxiv_2211_06948.perturbedViscRhs`, `Papers.arxiv_2211_06948.perturbedViscRhs_def`,
  `Papers.arxiv_2211_06948.perturbedViscRhs_mem`,
  `Papers.arxiv_2211_06948.norm_perturbedViscRhs_sub_le`.
- `Papers.arxiv_2211_06948.IsCDSTrajectory`, `Papers.arxiv_2211_06948.isCDSTrajectory_def`,
  `Papers.arxiv_2211_06948.isCDSTrajectory_iff`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.contDiffOn`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.mem_set`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.initial`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.derivWithin_add_eq`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.continuousOn`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.hasDerivWithinAt`,
  `Papers.arxiv_2211_06948.IsCDSTrajectory.hasDerivAt`.
- `Papers.arxiv_2211_06948.IsPCDSTrajectory`,
  `Papers.arxiv_2211_06948.isPCDSTrajectory_def`,
  `Papers.arxiv_2211_06948.isPCDSTrajectory_iff`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.contDiffOn`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.mem_set`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.initial`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.derivWithin_add_eq`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.continuousOn`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.hasDerivWithinAt`,
  `Papers.arxiv_2211_06948.IsPCDSTrajectory.hasDerivAt`.
- `Papers.arxiv_2211_06948.exists_and_eqOn_global_projected_ode`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2211.06948`, September 27, 2023):

-  (Section 3, Definition 3.1): `IsCDSTrajectory` and its projection lemmas.
- ,  (Section 3, Theorem 3.1, Step 1): `viscRhs`, `norm_viscRhs_sub_le`,
  `exists_and_eqOn_global_projected_ode`.
-  (Section 4, Theorem 4.1): `perturbedViscRhs`, `IsPCDSTrajectory`.
-/

public section

namespace Papers.arxiv_2211_06948

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

/-! ### Projected viscosity operators and Lipschitz estimates -/

section ProjectedOperators

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Auxiliary projected viscosity vector field `g(t, x) = θ(t) f(P_C x) + (1 - θ(t)) T(P_C x)` on
`H` extending the right-hand side of `(CDS)` globally to `H`. -/
@[expose] noncomputable def viscRhs (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (t : ℝ)
    (x : H) : H :=
  θ t • f (metricProj C x) + (1 - θ t) • T (metricProj C x)

/-- Definitional unfolding of `viscRhs`. -/
theorem viscRhs_def (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (t : ℝ) (x : H) :
    viscRhs C f T θ t x = θ t • f (metricProj C x) + (1 - θ t) • T (metricProj C x) := rfl

/-- On `C`, `viscRhs` reduces to `θ(t) f(x) + (1 - θ(t)) T(x)`. -/
theorem viscRhs_eq_of_mem {C : Set H} (f T : H → H) (θ : ℝ → ℝ) (t : ℝ) {x : H} (hx : x ∈ C) :
    viscRhs C f T θ t x = θ t • f x + (1 - θ t) • T x := by
  simp [viscRhs_def, hx]

/-- When `f, T` map `C` into `C` and `θ(t) ∈ [0, 1]`, `viscRhs ... t x ∈ C` for every `x : H`. -/
theorem viscRhs_mem {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} (hf_maps : MapsTo f C C) (hT_maps : MapsTo T C C)
    {θ : ℝ → ℝ} {t : ℝ} (hθ₀ : 0 ≤ θ t) (hθ₁ : θ t ≤ 1) (x : H) :
    viscRhs C f T θ t x ∈ C := by
  rw [viscRhs_def]
  exact hC_conv (hf_maps (metricProj_mem hC_ne hC_closed hC_conv x))
    (hT_maps (metricProj_mem hC_ne hC_closed hC_conv x)) hθ₀ (sub_nonneg.mpr hθ₁)
    (add_sub_cancel (θ t) 1)

/-- Sharp Lipschitz estimate for the projected viscosity operator: for `0 ≤ α` and
`θ(t) ∈ [0, 1]`, `‖g(t, x₁) - g(t, x₂)‖ ≤ (1 - (1 - α) θ(t)) ‖x₁ - x₂‖`. -/
theorem norm_viscRhs_sub_le {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₀ : 0 ≤ α)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} {t : ℝ} (hθ₀ : 0 ≤ θ t) (hθ₁ : θ t ≤ 1) (x₁ x₂ : H) :
    ‖viscRhs C f T θ t x₁ - viscRhs C f T θ t x₂‖ ≤ (1 - (1 - α) * θ t) * ‖x₁ - x₂‖ := by
  let p₁ := metricProj C x₁
  let p₂ := metricProj C x₂
  have hp₁ : p₁ ∈ C := metricProj_mem hC_ne hC_closed hC_conv x₁
  have hp₂ : p₂ ∈ C := metricProj_mem hC_ne hC_closed hC_conv x₂
  have hproj : ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ := norm_metricProj_sub_le C x₁ x₂
  have hsplit : viscRhs C f T θ t x₁ - viscRhs C f T θ t x₂ =
      θ t • (f p₁ - f p₂) + (1 - θ t) • (T p₁ - T p₂) := by
    simp only [viscRhs_def, p₁, p₂, smul_sub]
    abel
  rw [hsplit]
  calc ‖θ t • (f p₁ - f p₂) + (1 - θ t) • (T p₁ - T p₂)‖
      ≤ ‖θ t • (f p₁ - f p₂)‖ + ‖(1 - θ t) • (T p₁ - T p₂)‖ := norm_add_le _ _
    _ = θ t * ‖f p₁ - f p₂‖ + (1 - θ t) * ‖T p₁ - T p₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₀,
          Real.norm_of_nonneg (sub_nonneg.mpr hθ₁)]
    _ ≤ θ t * (α * ‖p₁ - p₂‖) + (1 - θ t) * ‖p₁ - p₂‖ := by
        gcongr
        · exact hf_lip p₁ hp₁ p₂ hp₂
        · exact hT_lip p₁ hp₁ p₂ hp₂
    _ = (1 - (1 - α) * θ t) * ‖p₁ - p₂‖ := by ring
    _ ≤ (1 - (1 - α) * θ t) * ‖x₁ - x₂‖ := by
        have hcoeff : 0 ≤ 1 - (1 - α) * θ t := by nlinarith
        exact mul_le_mul_of_nonneg_left hproj hcoeff

/-- Projected perturbed viscosity vector field
`P_C(θ(t) f(P_C x) + (1 - θ(t)) T(P_C x) + h(t))` on `H` for `(PCDS)`. -/
@[expose] noncomputable def perturbedViscRhs (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H)
    (t : ℝ) (x : H) : H :=
  metricProj C (viscRhs C f T θ t x + h t)

/-- Definitional unfolding of `perturbedViscRhs`. -/
theorem perturbedViscRhs_def (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H) (t : ℝ)
    (x : H) :
    perturbedViscRhs C f T θ h t x = metricProj C (viscRhs C f T θ t x + h t) := rfl

/-- `perturbedViscRhs` always takes values in `C` when `C` is nonempty, closed, and convex. -/
theorem perturbedViscRhs_mem {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H) (t : ℝ) (x : H) :
    perturbedViscRhs C f T θ h t x ∈ C :=
  metricProj_mem hC_ne hC_closed hC_conv _

/-- Global Lipschitz bound in `x` for `perturbedViscRhs` when `α ≤ 1` and `θ(t) ≥ 0`. -/
theorem norm_perturbedViscRhs_sub_le {C : Set H} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {f T : H → H} {α : ℝ} (hα₁ : α ≤ 1)
    (hf_lip : ∀ x ∈ C, ∀ y ∈ C, ‖f x - f y‖ ≤ α * ‖x - y‖)
    (hT_lip : ∀ x ∈ C, ∀ y ∈ C, ‖T x - T y‖ ≤ ‖x - y‖)
    {θ : ℝ → ℝ} {t : ℝ} (hθ₀ : 0 ≤ θ t) (h : ℝ → H) (x₁ x₂ : H) :
    ‖perturbedViscRhs C f T θ h t x₁ - perturbedViscRhs C f T θ h t x₂‖ ≤
      (1 + 2 * θ t) * ‖x₁ - x₂‖ := by
  let p₁ := metricProj C x₁
  let p₂ := metricProj C x₂
  have hp₁ : p₁ ∈ C := metricProj_mem hC_ne hC_closed hC_conv x₁
  have hp₂ : p₂ ∈ C := metricProj_mem hC_ne hC_closed hC_conv x₂
  have hproj : ‖p₁ - p₂‖ ≤ ‖x₁ - x₂‖ := norm_metricProj_sub_le C x₁ x₂
  have hterm1 : θ t * (α * ‖p₁ - p₂‖) ≤ θ t * ‖p₁ - p₂‖ :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hα₁) hθ₀
  calc ‖perturbedViscRhs C f T θ h t x₁ - perturbedViscRhs C f T θ h t x₂‖
      ≤ ‖(viscRhs C f T θ t x₁ + h t) - (viscRhs C f T θ t x₂ + h t)‖ :=
        norm_metricProj_sub_le C _ _
    _ = ‖θ t • (f p₁ - f p₂) + (1 - θ t) • (T p₁ - T p₂)‖ := by
        simp only [viscRhs_def, p₁, p₂, add_sub_add_right_eq_sub, smul_sub]
        congr 1; abel
    _ ≤ ‖θ t • (f p₁ - f p₂)‖ + ‖(1 - θ t) • (T p₁ - T p₂)‖ := norm_add_le _ _
    _ = θ t * ‖f p₁ - f p₂‖ + |1 - θ t| * ‖T p₁ - T p₂‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg hθ₀, Real.norm_eq_abs]
    _ ≤ θ t * (α * ‖p₁ - p₂‖) + (1 + θ t) * ‖p₁ - p₂‖ := by
        have habs : |1 - θ t| ≤ 1 + θ t := by
          calc |1 - θ t| ≤ |(1 : ℝ)| + |θ t| := abs_sub _ _
            _ = 1 + θ t := by rw [abs_one, abs_of_nonneg hθ₀]
        gcongr
        · exact hf_lip p₁ hp₁ p₂ hp₂
        · exact hT_lip p₁ hp₁ p₂ hp₂
    _ ≤ (1 + 2 * θ t) * ‖p₁ - p₂‖ := by linarith
    _ ≤ (1 + 2 * θ t) * ‖x₁ - x₂‖ :=
        mul_le_mul_of_nonneg_left hproj (by positivity)

end ProjectedOperators

/-! ### Trajectory definitions for `(CDS)` and `(PCDS)` -/

section TrajectoryDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Trajectory predicate for the continuous viscosity dynamical system `(CDS)`:
`x : ℝ → H` is `C¹` on `[0, ∞)`, takes values in `C` for all `t ≥ 0`, satisfies `x(0) = x₀`, and
solves `x'(t) + x(t) = θ(t) f(x(t)) + (1 - θ(t)) T(x(t))` for every `t ≥ 0`. -/
@[expose] def IsCDSTrajectory (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (x₀ : H) (x : ℝ → H) :
    Prop :=
  ContDiffOn ℝ 1 x (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), x t ∈ C) ∧
    x 0 = x₀ ∧
    ∀ t ∈ Ici (0 : ℝ),
      derivWithin x (Ici 0) t + x t = θ t • f (x t) + (1 - θ t) • T (x t)

/-- Definitional unfolding of `IsCDSTrajectory`. -/
theorem isCDSTrajectory_def (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (x₀ : H) (x : ℝ → H) :
    IsCDSTrajectory C f T θ x₀ x =
      (ContDiffOn ℝ 1 x (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), x t ∈ C) ∧
        x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          derivWithin x (Ici 0) t + x t = θ t • f (x t) + (1 - θ t) • T (x t)) := rfl

/-- Logical equivalence unfolding `IsCDSTrajectory`. -/
@[simp, grind =]
theorem isCDSTrajectory_iff {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H} :
    IsCDSTrajectory C f T θ x₀ x ↔
      ContDiffOn ℝ 1 x (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), x t ∈ C) ∧
        x 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          derivWithin x (Ici 0) t + x t = θ t • f (x t) + (1 - θ t) • T (x t) := Iff.rfl

/-- A trajectory of `(CDS)` is `C¹` on `[0, ∞)`. -/
theorem IsCDSTrajectory.contDiffOn {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T θ x₀ x) : ContDiffOn ℝ 1 x (Ici 0) := hx.1

/-- A trajectory of `(CDS)` stays in `C` for all `t ≥ 0`. -/
theorem IsCDSTrajectory.mem_set {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T θ x₀ x) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) : x t ∈ C := hx.2.1 t ht

/-- A trajectory of `(CDS)` starts at `x(0) = x₀`. -/
theorem IsCDSTrajectory.initial {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T θ x₀ x) : x 0 = x₀ := hx.2.2.1

/-- A trajectory of `(CDS)` satisfies `x'(t) + x(t) = θ(t) f(x(t)) + (1 - θ(t)) T(x(t))` on
`[0, ∞)`. -/
theorem IsCDSTrajectory.derivWithin_add_eq {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    derivWithin x (Ici 0) t + x t = θ t • f (x t) + (1 - θ t) • T (x t) := hx.2.2.2 t ht

/-- A trajectory of `(CDS)` is continuous on `[0, ∞)`. -/
theorem IsCDSTrajectory.continuousOn {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T θ x₀ x) : ContinuousOn x (Ici 0) :=
  hx.contDiffOn.continuousOn

/-- A trajectory of `(CDS)` is differentiable within `[0, ∞)` at every `t ≥ 0`. -/
theorem IsCDSTrajectory.hasDerivWithinAt {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H}
    {x : ℝ → H} (hx : IsCDSTrajectory C f T θ x₀ x) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt x (derivWithin x (Ici 0) t) (Ici 0) t :=
  (hx.contDiffOn.differentiableOn one_ne_zero t ht).hasDerivWithinAt

/-- A trajectory of `(CDS)` is differentiable at every `t > 0`. -/
theorem IsCDSTrajectory.hasDerivAt {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {x₀ : H} {x : ℝ → H}
    (hx : IsCDSTrajectory C f T θ x₀ x) {t : ℝ} (ht : 0 < t) :
    HasDerivAt x (derivWithin x (Ici 0) t) t :=
  (hx.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

end TrajectoryDefs

section PCDSTrajectoryDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Trajectory predicate for the perturbed continuous viscosity dynamical system `(PCDS)`:
`y : ℝ → H` is `C¹` on `[0, ∞)`, takes values in `C`, satisfies `y(0) = x₀`, and solves
`y'(t) + y(t) = P_C(θ(t) f(y(t)) + (1 - θ(t)) T(y(t)) + h(t))` for every `t ≥ 0`. -/
@[expose] def IsPCDSTrajectory (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H) (x₀ : H)
    (y : ℝ → H) : Prop :=
  ContDiffOn ℝ 1 y (Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), y t ∈ C) ∧
    y 0 = x₀ ∧
    ∀ t ∈ Ici (0 : ℝ),
      derivWithin y (Ici 0) t + y t =
        metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t)

/-- Definitional unfolding of `IsPCDSTrajectory`. -/
theorem isPCDSTrajectory_def (C : Set H) (f T : H → H) (θ : ℝ → ℝ) (h : ℝ → H) (x₀ : H)
    (y : ℝ → H) :
    IsPCDSTrajectory C f T θ h x₀ y =
      (ContDiffOn ℝ 1 y (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), y t ∈ C) ∧
        y 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          derivWithin y (Ici 0) t + y t =
            metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t)) := rfl

/-- Logical equivalence unfolding `IsPCDSTrajectory`. -/
@[simp, grind =]
theorem isPCDSTrajectory_iff {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H} {x₀ : H}
    {y : ℝ → H} :
    IsPCDSTrajectory C f T θ h x₀ y ↔
      ContDiffOn ℝ 1 y (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), y t ∈ C) ∧
        y 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ),
          derivWithin y (Ici 0) t + y t =
            metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) := Iff.rfl

/-- A trajectory of `(PCDS)` is `C¹` on `[0, ∞)`. -/
theorem IsPCDSTrajectory.contDiffOn {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H} {x₀ : H}
    {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) : ContDiffOn ℝ 1 y (Ici 0) := hy.1

/-- A trajectory of `(PCDS)` stays in `C` for all `t ≥ 0`. -/
theorem IsPCDSTrajectory.mem_set {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H} {x₀ : H}
    {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) {t : ℝ} (ht : t ∈ Ici (0 : ℝ)) :
    y t ∈ C := hy.2.1 t ht

/-- A trajectory of `(PCDS)` starts at `y(0) = x₀`. -/
theorem IsPCDSTrajectory.initial {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H} {x₀ : H}
    {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) : y 0 = x₀ := hy.2.2.1

/-- A trajectory of `(PCDS)` satisfies the projected perturbed differential equation on `[0, ∞)`. -/
theorem IsPCDSTrajectory.derivWithin_add_eq {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H}
    {x₀ : H} {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    derivWithin y (Ici 0) t + y t =
      metricProj C (θ t • f (y t) + (1 - θ t) • T (y t) + h t) := hy.2.2.2 t ht

/-- A trajectory of `(PCDS)` is continuous on `[0, ∞)`. -/
theorem IsPCDSTrajectory.continuousOn {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H} {x₀ : H}
    {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) :
    ContinuousOn y (Ici 0) := hy.contDiffOn.continuousOn

/-- A trajectory of `(PCDS)` is differentiable within `[0, ∞)` at every `t ≥ 0`. -/
theorem IsPCDSTrajectory.hasDerivWithinAt {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H}
    {x₀ : H} {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) {t : ℝ}
    (ht : t ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt y (derivWithin y (Ici 0) t) (Ici 0) t :=
  (hy.contDiffOn.differentiableOn one_ne_zero t ht).hasDerivWithinAt

/-- A trajectory of `(PCDS)` is differentiable at every `t > 0`. -/
theorem IsPCDSTrajectory.hasDerivAt {C : Set H} {f T : H → H} {θ : ℝ → ℝ} {h : ℝ → H} {x₀ : H}
    {y : ℝ → H} (hy : IsPCDSTrajectory C f T θ h x₀ y) {t : ℝ} (ht : 0 < t) :
    HasDerivAt y (derivWithin y (Ici 0) t) t :=
  (hy.hasDerivWithinAt ht.le).hasDerivAt (Ici_mem_nhds ht)

end PCDSTrajectoryDefs

/-! ### Global Cauchy–Lipschitz solver and variation-of-constants invariance -/

section GlobalCauchySolver

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exists_local_step_cauchy {V : ℝ → H → H} {T₀ : ℝ} {K : ℝ≥0} {x₀ y₀ : H} {B : ℝ≥0}
    (hV_lip : ∀ t ∈ Icc 0 (T₀ + 2), LipschitzWith K (V t))
    (hV_cont : ∀ z : H, ContinuousOn (fun t ↦ V t z) (Icc 0 (T₀ + 2)))
    (hB : ∀ t ∈ Icc 0 (T₀ + 2), ‖V t x₀‖ ≤ B)
    {t₀ : ℝ} (ht₀0 : 0 ≤ t₀) (ht₀T : t₀ ≤ T₀ + 1) :
    let τ : ℝ := 1 / (2 * ((K : ℝ) + 1))
    ∃ α : ℝ → H, α t₀ = y₀ ∧
      ∀ t ∈ Icc t₀ (t₀ + τ), HasDerivWithinAt α (V t (α t)) (Icc t₀ (t₀ + τ)) t := by
  intro τ
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_le_one : τ ≤ 1 := by
    dsimp only [τ]
    rw [div_le_one (by positivity)]
    linarith [K.coe_nonneg]
  let R : ℝ≥0 := ‖y₀ - x₀‖₊
  let a : ℝ≥0 := 2 * R + ⟨(B : ℝ) / ((K : ℝ) + 1), by positivity⟩ + 1
  let L : ℝ≥0 := K * a + B
  have hsub : Icc t₀ (t₀ + τ) ⊆ Icc 0 (T₀ + 2) :=
    fun _ ht ↦ ⟨le_trans ht₀0 ht.1, by linarith [ht.2]⟩
  have hpl : IsPicardLindelof V (tmin := t₀) (tmax := t₀ + τ)
      ⟨t₀, ⟨le_rfl, by linarith⟩⟩ x₀ a R L K := by
    refine
      { lipschitzOnWith := fun t ht ↦ (hV_lip t (hsub ht)).lipschitzOnWith
        continuousOn := fun z _ ↦ (hV_cont z).mono hsub
        norm_le := fun t ht z hz ↦ ?_
        mul_max_le := ?_ }
    · have h1 : ‖V t z - V t x₀‖ ≤ (K : ℝ) * (a : ℝ) := by
        rw [← dist_eq_norm]
        refine (hV_lip t (hsub ht)).dist_le_mul z x₀ |>.trans ?_
        exact mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) K.coe_nonneg
      calc ‖V t z‖ ≤ ‖V t z - V t x₀‖ + ‖V t x₀‖ := norm_le_norm_sub_add _ _
        _ ≤ (K : ℝ) * (a : ℝ) + (B : ℝ) := add_le_add h1 (hB t (hsub ht))
    · have hmax : max (t₀ + τ - t₀) (t₀ - t₀) = τ := by
        simp [max_eq_left hτ_pos.le]
      have ha_cast : (a : ℝ) = 2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1 := by
        dsimp only [a]
        push_cast
        rfl
      rw [hmax, ha_cast]
      dsimp only [L, τ]
      push_cast
      have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      have hpos_a : 0 ≤ 2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1 := by positivity
      calc ((K : ℝ) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ)) *
              (1 / (2 * ((K : ℝ) + 1)))
          ≤ (((K : ℝ) + 1) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ)) /
              (2 * ((K : ℝ) + 1)) := by
            have hnum : (K : ℝ) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ) ≤
                ((K : ℝ) + 1) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ) := by
              nlinarith
            calc ((K : ℝ) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ)) *
                    (1 / (2 * ((K : ℝ) + 1)))
                = ((K : ℝ) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ)) /
                    (2 * ((K : ℝ) + 1)) := by ring
              _ ≤ (((K : ℝ) + 1) * (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) + (B : ℝ)) /
                    (2 * ((K : ℝ) + 1)) :=
                div_le_div_of_nonneg_right hnum (by positivity)
        _ = (2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1) / 2 +
              ((B : ℝ) / ((K : ℝ) + 1)) / 2 := by
            field_simp [hK1.ne']
        _ ≤ 2 * (R : ℝ) + (B : ℝ) / ((K : ℝ) + 1) + 1 - (R : ℝ) := by
            have hnonneg : 0 ≤ (R : ℝ) := R.coe_nonneg
            have hBnonneg : 0 ≤ (B : ℝ) / ((K : ℝ) + 1) := by positivity
            linarith
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (mem_closedBall_iff_norm.mpr (by dsimp only [R]; exact le_rfl))

private lemma exists_sol_on_Icc_cauchy {V : ℝ → H → H} {T₀ : ℝ} (hT₀ : 0 ≤ T₀) {K : ℝ≥0}
    (hV_lip : ∀ t ∈ Icc 0 (T₀ + 2), LipschitzWith K (V t))
    (hV_cont : ∀ z : H, ContinuousOn (fun t ↦ V t z) (Icc 0 (T₀ + 2))) (x₀ : H) :
    ∃ z : ℝ → H, z 0 = x₀ ∧
      ∀ t ∈ Icc 0 T₀, HasDerivWithinAt z (V t (z t)) (Icc 0 T₀) t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hV_cont x₀)
  let B : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  have hB : ∀ t ∈ Icc 0 (T₀ + 2), ‖V t x₀‖ ≤ B := fun t ht ↦
    (hM t ht).trans (le_max_left M 0)
  let τ : ℝ := 1 / (2 * ((K : ℝ) + 1))
  have hτ_pos : 0 < τ := by dsimp only [τ]; positivity
  have hτ_le_one : τ ≤ 1 := by
    dsimp only [τ]
    rw [div_le_one (by positivity)]
    linarith [K.coe_nonneg]
  have hstep_ind : ∀ n : ℕ, (n : ℝ) * τ ≤ T₀ + 1 →
      ∃ z : ℝ → H, z 0 = x₀ ∧
        ∀ t ∈ Icc 0 ((n : ℝ) * τ), HasDerivWithinAt z (V t (z t)) (Icc 0 ((n : ℝ) * τ)) t := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ ↦ x₀, rfl, fun t ht ↦ ?_⟩
      simp only [Nat.cast_zero, zero_mul, Icc_self, mem_singleton_iff] at ht
      subst ht
      rw [hasDerivWithinAt_iff_tendsto]
      simp only [Nat.cast_zero, zero_mul, Icc_self, nhdsWithin_singleton]
      rw [tendsto_pure_left]
      intro s hs
      simpa using mem_of_mem_nhds hs
    | succ n ih =>
      intro hn1
      have hn0 : (n : ℝ) * τ ≤ T₀ + 1 := by
        have : ((n + 1 : ℕ) : ℝ) * τ = (n : ℝ) * τ + τ := by push_cast; ring
        linarith
      obtain ⟨z, hz0, hz_deriv⟩ := ih hn0
      obtain ⟨α, hα0, hα_deriv⟩ := exists_local_step_cauchy (y₀ := z ((n : ℝ) * τ))
        hV_lip hV_cont hB (by positivity) hn0
      let b₁ : ℝ := (n : ℝ) * τ
      let b₂ : ℝ := ((n + 1 : ℕ) : ℝ) * τ
      have hb₂_eq : b₂ = b₁ + τ := by dsimp only [b₁, b₂]; push_cast; ring
      have hb₁_nn : 0 ≤ b₁ := by dsimp only [b₁]; positivity
      let z' : ℝ → H := fun t ↦ if t ≤ b₁ then z t else α t
      have hz'_eq_z : ∀ t ≤ b₁, z' t = z t := fun t ht ↦ by simp [z', ht]
      have hz'_eq_α : ∀ t ≥ b₁, z' t = α t := by
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · simp [z', b₁, hα0]
        · simp [z', not_le.mpr hlt]
      refine ⟨z', ?_, fun t ht ↦ ?_⟩
      · rw [hz'_eq_z 0 hb₁_nn, hz0]
      · have hunion : Icc (0 : ℝ) b₂ = Icc 0 b₁ ∪ Icc b₁ b₂ :=
          (Icc_union_Icc_eq_Icc hb₁_nn (by linarith)).symm
        rcases le_or_gt t b₁ with hle | hgt
        · have hd1 : HasDerivWithinAt z' (V t (z' t)) (Icc 0 b₁) t := by
            rw [hz'_eq_z t hle]
            exact (hz_deriv t ⟨ht.1, hle⟩).congr (fun s hs ↦ hz'_eq_z s hs.2) (hz'_eq_z t hle)
          rcases lt_or_eq_of_le hle with hlt | h_eq
          · have hnhds : Icc (0 : ℝ) b₁ ∈ 𝓝[Icc 0 b₂] t :=
              mem_nhdsWithin.mpr ⟨Iio b₁, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
            exact hd1.mono_of_mem_nhdsWithin hnhds
          · subst h_eq
            have hd2 : HasDerivWithinAt z' (V b₁ (z' b₁)) (Icc b₁ b₂) b₁ := by
              rw [hz'_eq_α b₁ le_rfl, hb₂_eq]
              exact (hα_deriv b₁ ⟨le_rfl, by linarith⟩).congr
                (fun s hs ↦ hz'_eq_α s hs.1) (hz'_eq_α b₁ le_rfl)
            rw [hunion]
            exact hd1.union hd2
        · have hd2 : HasDerivWithinAt z' (V t (z' t)) (Icc b₁ b₂) t := by
            rw [hz'_eq_α t hgt.le, hb₂_eq]
            exact (hα_deriv t ⟨hgt.le, hb₂_eq ▸ ht.2⟩).congr
              (fun s hs ↦ hz'_eq_α s hs.1) (hz'_eq_α t hgt.le)
          have hnhds : Icc b₁ b₂ ∈ 𝓝[Icc 0 b₂] t :=
            mem_nhdsWithin.mpr ⟨Ioi b₁, isOpen_Ioi, hgt, fun s hs ↦ ⟨hs.1.le, hs.2.2⟩⟩
          exact hd2.mono_of_mem_nhdsWithin hnhds
  obtain ⟨N, hN⟩ := exists_nat_gt (T₀ / τ)
  have hNT : T₀ < (N : ℝ) * τ := (div_lt_iff₀ hτ_pos).mp hN
  let M_step : ℕ := Nat.find (⟨N, hNT.le⟩ : ∃ m : ℕ, T₀ ≤ (m : ℝ) * τ)
  have hM_ge : T₀ ≤ (M_step : ℝ) * τ := Nat.find_spec (⟨N, hNT.le⟩ : ∃ m : ℕ, T₀ ≤ (m : ℝ) * τ)
  have hM_le : (M_step : ℝ) * τ ≤ T₀ + 1 := by
    cases hM0 : M_step with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      linarith
    | succ m =>
      have hlt : (m : ℝ) * τ < T₀ := by
        by_contra! hge
        have hmin := Nat.find_min (⟨N, hNT.le⟩ : ∃ k : ℕ, T₀ ≤ (k : ℝ) * τ)
          (show m < M_step by omega)
        exact hmin hge
      have hsucc : ((m + 1 : ℕ) : ℝ) * τ = (m : ℝ) * τ + τ := by push_cast; ring
      linarith
  obtain ⟨z, hz0, hz_deriv⟩ := hstep_ind M_step hM_le
  have hsub : Icc (0 : ℝ) T₀ ⊆ Icc 0 ((M_step : ℝ) * τ) := Icc_subset_Icc_right hM_ge
  exact ⟨z, hz0, fun t ht ↦ (hz_deriv t (hsub ht)).mono hsub⟩

/-- **Global existence and uniqueness for projected evolution equations**: if `C` is closed and
convex, `G : ℝ → H → H` maps `[0, ∞) × H` into `C`, is continuous in `t` on `[0, ∞)`, and is
locally-in-time uniformly Lipschitz in `x`, then `z'(t) + z(t) = G(t, z(t))` with `z(0) = x₀ ∈ C`
admits a global `C¹([0, ∞), H)` solution remaining in `C`, unique on `[0, ∞)`. -/
theorem exists_and_eqOn_global_projected_ode {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {G : ℝ → H → H}
    (hG_mem : ∀ t ∈ Ici (0 : ℝ), ∀ x : H, G t x ∈ C)
    (hG_lip : ∀ T₀ ≥ (0 : ℝ), ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T₀, LipschitzWith K (G t))
    (hG_cont : ∀ x : H, ContinuousOn (fun t ↦ G t x) (Ici 0))
    {x₀ : H} (hx₀ : x₀ ∈ C) :
    (∃ z : ℝ → H,
      ContDiffOn ℝ 1 z (Ici 0) ∧
        (∀ t ∈ Ici (0 : ℝ), z t ∈ C) ∧
        z 0 = x₀ ∧
        ∀ t ∈ Ici (0 : ℝ), derivWithin z (Ici 0) t + z t = G t (z t)) ∧
      ∀ z₁ z₂ : ℝ → H,
        ContDiffOn ℝ 1 z₁ (Ici 0) → z₁ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), derivWithin z₁ (Ici 0) t + z₁ t = G t (z₁ t)) →
        ContDiffOn ℝ 1 z₂ (Ici 0) → z₂ 0 = x₀ →
        (∀ t ∈ Ici (0 : ℝ), derivWithin z₂ (Ici 0) t + z₂ t = G t (z₂ t)) →
        EqOn z₁ z₂ (Ici 0) := by
  classical
  let V : ℝ → H → H := fun t z ↦ -z + G t z
  have hV_lip : ∀ T₀ ≥ (0 : ℝ), ∃ K : ℝ≥0, ∀ t ∈ Icc 0 T₀, LipschitzWith K (V t) := by
    intro T₀ hT₀
    obtain ⟨K_G, hKG⟩ := hG_lip T₀ hT₀
    refine ⟨1 + K_G, fun t ht ↦ ?_⟩
    simpa [V, sub_eq_add_neg] using LipschitzWith.id.neg.add (hKG t ht)
  have hV_cont : ∀ z : H, ContinuousOn (fun t ↦ V t z) (Ici 0) :=
    fun z ↦ continuousOn_const.add (hG_cont z)
  have hex_Icc : ∀ T₀ ≥ (0 : ℝ), ∃ z : ℝ → H, z 0 = x₀ ∧
      ∀ t ∈ Icc 0 T₀, HasDerivWithinAt z (V t (z t)) (Icc 0 T₀) t := by
    intro T₀ hT₀
    obtain ⟨K, hK⟩ := hV_lip (T₀ + 2) (by linarith)
    exact exists_sol_on_Icc_cauchy hT₀ hK (fun z ↦ (hV_cont z).mono Icc_subset_Ici_self) x₀
  have huniq_Icc : ∀ {T₀ : ℝ} {z₁ z₂ : ℝ → H}, 0 ≤ T₀ →
      z₁ 0 = x₀ → (∀ t ∈ Icc 0 T₀, HasDerivWithinAt z₁ (V t (z₁ t)) (Icc 0 T₀) t) →
      z₂ 0 = x₀ → (∀ t ∈ Icc 0 T₀, HasDerivWithinAt z₂ (V t (z₂ t)) (Icc 0 T₀) t) →
      EqOn z₁ z₂ (Icc 0 T₀) := by
    intro T₀ z₁ z₂ hT₀ hz₁0 hz₁d hz₂0 hz₂d
    obtain ⟨K, hK⟩ := hV_lip T₀ hT₀
    let V_trunc : ℝ → H → H := fun t z ↦ if t ∈ Icc 0 T₀ then V t z else 0
    refine ODE_solution_unique (K := K) (v := V_trunc)
      (fun t ↦ by
        dsimp only [V_trunc]
        split_ifs with ht
        · exact hK t ht
        · intro _ _; simp)
      (HasDerivWithinAt.continuousOn hz₁d)
      (fun t ht ↦ ?_)
      (HasDerivWithinAt.continuousOn hz₂d)
      (fun t ht ↦ ?_)
      (hz₁0.trans hz₂0.symm)
    · have ht_icc : t ∈ Icc 0 T₀ := ⟨ht.1, ht.2.le⟩
      have hnhds : Icc (0 : ℝ) T₀ ∈ 𝓝[Ici t] t :=
        mem_nhdsWithin.mpr ⟨Iio T₀, isOpen_Iio, ht.2, fun s hs ↦ ⟨le_trans ht.1 hs.2, hs.1.le⟩⟩
      have hd1 := (hz₁d t ht_icc).mono_of_mem_nhdsWithin hnhds
      dsimp only [V_trunc]
      rwa [show (if t ∈ Icc 0 T₀ then V t (z₁ t) else 0) = V t (z₁ t) by simp [ht_icc]]
    · have ht_icc : t ∈ Icc 0 T₀ := ⟨ht.1, ht.2.le⟩
      have hnhds : Icc (0 : ℝ) T₀ ∈ 𝓝[Ici t] t :=
        mem_nhdsWithin.mpr ⟨Iio T₀, isOpen_Iio, ht.2, fun s hs ↦ ⟨le_trans ht.1 hs.2, hs.1.le⟩⟩
      have hd2 := (hz₂d t ht_icc).mono_of_mem_nhdsWithin hnhds
      dsimp only [V_trunc]
      rwa [show (if t ∈ Icc 0 T₀ then V t (z₂ t) else 0) = V t (z₂ t) by simp [ht_icc]]
  let z : ℝ → H := fun t ↦ (hex_Icc (max t 0 + 1) (by positivity)).choose t
  have hz_agree : ∀ {T₀ : ℝ}, 0 ≤ T₀ →
      ∃ w : ℝ → H, w 0 = x₀ ∧
        (∀ t ∈ Icc 0 T₀, HasDerivWithinAt w (V t (w t)) (Icc 0 T₀) t) ∧
        EqOn z w (Icc 0 T₀) := by
    intro T₀ hT₀
    obtain ⟨w, hw0, hwd⟩ := hex_Icc T₀ hT₀
    refine ⟨w, hw0, hwd, fun t ht ↦ ?_⟩
    let B : ℝ := max (max t 0 + 1) T₀
    have hB0 : 0 ≤ B := le_trans hT₀ (le_max_right _ _)
    obtain ⟨wB, hwB0, hwBd⟩ := hex_Icc B hB0
    let zt := (hex_Icc (max t 0 + 1) (by positivity)).choose
    have hzt_spec := (hex_Icc (max t 0 + 1) (by positivity)).choose_spec
    have hsub1 : Icc (0 : ℝ) (max t 0 + 1) ⊆ Icc 0 B :=
      Icc_subset_Icc_right (le_max_left _ _)
    have hsub2 : Icc (0 : ℝ) T₀ ⊆ Icc 0 B :=
      Icc_subset_Icc_right (le_max_right _ _)
    have heq1 : z t = wB t :=
      huniq_Icc (by positivity) hzt_spec.1 hzt_spec.2 hwB0
        (fun s hs ↦ (hwBd s (hsub1 hs)).mono hsub1) ⟨ht.1, by linarith [le_max_left t 0]⟩
    have heq2 : w t = wB t :=
      huniq_Icc hT₀ hw0 hwd hwB0 (fun s hs ↦ (hwBd s (hsub2 hs)).mono hsub2) ht
    exact heq1.trans heq2.symm
  have hz0 : z 0 = x₀ := by
    obtain ⟨w, hw0, _, heq⟩ := hz_agree le_rfl
    rw [heq ⟨le_rfl, le_rfl⟩, hw0]
  have hz_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (V t (z t)) (Ici 0) t := by
    intro t ht
    obtain ⟨w, _, hwd, heq⟩ := hz_agree (show 0 ≤ t + 1 by linarith [show 0 ≤ t from ht])
    have ht_icc : t ∈ Icc 0 (t + 1) := ⟨ht, by linarith⟩
    have hd_w : HasDerivWithinAt z (V t (z t)) (Icc 0 (t + 1)) t := by
      rw [heq ht_icc]
      exact (hwd t ht_icc).congr heq (heq ht_icc)
    have hnhds : Icc (0 : ℝ) (t + 1) ∈ 𝓝[Ici (0 : ℝ)] t :=
      mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, show t < t + 1 by linarith,
        fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
    exact hd_w.mono_of_mem_nhdsWithin hnhds
  have hz_derivWithin : ∀ t ∈ Ici (0 : ℝ), derivWithin z (Ici 0) t = V t (z t) :=
    fun t ht ↦ (hz_deriv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)
  have hz_cont : ContinuousOn z (Ici 0) := HasDerivWithinAt.continuousOn hz_deriv
  have hz_c1 : ContDiffOn ℝ 1 z (Ici 0) := by
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
    refine ⟨fun t ht ↦ (hz_deriv t ht).differentiableWithinAt, ?_⟩
    refine (ContinuousOn.add (f := fun s ↦ -z s) (g := fun s ↦ G s (z s)) hz_cont.neg ?_).congr
      fun t ht ↦ ?_
    · intro t ht
      obtain ⟨K_G, hKG⟩ := hG_lip (t + 1) (by linarith [show 0 ≤ t from ht])
      have hcont_t : ContinuousWithinAt (fun s ↦ G s (z t)) (Ici 0) t := hG_cont (z t) t ht
      rw [Metric.continuousWithinAt_iff] at hcont_t ⊢
      intro ε hε
      obtain ⟨δ₁, hδ₁, h1⟩ := hcont_t (ε / 2) (half_pos hε)
      have hz_cont_t := hz_cont t ht
      rw [Metric.continuousWithinAt_iff] at hz_cont_t
      obtain ⟨δ₂, hδ₂, h2⟩ := hz_cont_t ((ε / 2) / ((K_G : ℝ) + 1)) (by positivity)
      refine ⟨min (min δ₁ δ₂) 1, lt_min (lt_min hδ₁ hδ₂) zero_lt_one, fun s hs hdist ↦ ?_⟩
      have hs_icc : s ∈ Icc 0 (t + 1) := by
        refine ⟨hs, ?_⟩
        have hd1 : |s - t| < 1 := lt_of_lt_of_le hdist (min_le_right _ _)
        linarith [(abs_lt.mp hd1).2]
      have hlip_s : ‖G s (z s) - G s (z t)‖ ≤ (K_G : ℝ) * dist (z s) (z t) := by
        rw [← dist_eq_norm]
        exact (hKG s hs_icc).dist_le_mul (z s) (z t)
      have hd1 : dist (G s (z t)) (G t (z t)) < ε / 2 :=
        h1 hs (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      have hd2 : dist (z s) (z t) < (ε / 2) / ((K_G : ℝ) + 1) :=
        h2 hs (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
      calc dist (G s (z s)) (G t (z t))
          ≤ dist (G s (z s)) (G s (z t)) + dist (G s (z t)) (G t (z t)) := dist_triangle _ _ _
        _ = ‖G s (z s) - G s (z t)‖ + dist (G s (z t)) (G t (z t)) := by rw [dist_eq_norm]
        _ < ((K_G : ℝ) + 1) * ((ε / 2) / ((K_G : ℝ) + 1)) + ε / 2 := by
            have hK1_pos : (0 : ℝ) < (K_G : ℝ) + 1 := by positivity
            have hle_k : (K_G : ℝ) * dist (z s) (z t) ≤ ((K_G : ℝ) + 1) * dist (z s) (z t) :=
              mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
            have hmul : ((K_G : ℝ) + 1) * dist (z s) (z t) <
                ((K_G : ℝ) + 1) * ((ε / 2) / ((K_G : ℝ) + 1)) :=
              mul_lt_mul_of_pos_left hd2 hK1_pos
            linarith
        _ = ε := by
            have hK1_ne : ((K_G : ℝ) + 1) ≠ 0 := by positivity
            field_simp [hK1_ne]
            ring
    · change derivWithin z (Ici 0) t = -z t + G t (z t)
      rw [hz_derivWithin t ht]
  have hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ C := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · rwa [hz0]
    · let F : ℝ → H := fun s ↦ Real.exp s • z s
      have hF_cont : ContinuousOn F (Icc 0 t) :=
        Real.continuous_exp.continuousOn.smul (hz_cont.mono Icc_subset_Ici_self)
      have hF_deriv_Ioo : ∀ s ∈ Ioo 0 t, HasDerivAt F (Real.exp s • G s (z s)) s := by
        intro s hs
        have hzd : HasDerivAt z (V s (z s)) s :=
          (hz_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
        refine ((Real.hasDerivAt_exp s).smul hzd).congr_deriv ?_
        dsimp only [V]
        rw [smul_add, smul_neg]
        abel
      have hG_z_cont : ContinuousOn (fun s ↦ G s (z s)) (Ici 0) :=
        ((hz_c1.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl).add hz_cont).congr
          fun s hs ↦ by
            change G s (z s) = derivWithin z (Ici 0) s + z s
            rw [hz_derivWithin s hs]
            dsimp only [V]
            abel
      have hF_int : IntervalIntegrable (fun s ↦ Real.exp s • G s (z s)) volume 0 t :=
        (Real.continuous_exp.continuousOn.smul (hG_z_cont.mono Icc_subset_Ici_self)
          ).intervalIntegrable_of_Icc ht_pos.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht_pos.le hF_cont
        hF_deriv_Ioo hF_int
      have hFt : Real.exp t • z t = x₀ + ∫ s in (0 : ℝ)..t, Real.exp s • G s (z s) := by
        have h1 : F t - x₀ = ∫ s in (0 : ℝ)..t, Real.exp s • G s (z s) := by
          have hftc' : F t - F 0 = ∫ s in (0 : ℝ)..t, Real.exp s • G s (z s) := hftc.symm
          rw [← hftc']
          simp [F, hz0]
        exact eq_add_of_sub_eq' h1
      have hzt_eq : z t = Real.exp (-t) • x₀ +
          (1 - Real.exp (-t)) •
            ((∫ s in (0 : ℝ)..t, Real.exp s)⁻¹ •
              ∫ s in (0 : ℝ)..t, Real.exp s • G s (z s)) := by
        have hw_int : ∫ s in (0 : ℝ)..t, Real.exp s = Real.exp t - 1 := by
          simp [integral_exp]
        have hw_ne : Real.exp t - 1 ≠ 0 := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr ht_pos).ne'
        have hcoeff : (1 - Real.exp (-t)) * (Real.exp t - 1)⁻¹ = Real.exp (-t) := by
          have hexp_mul : Real.exp (-t) * Real.exp t = 1 := by
            rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
          calc (1 - Real.exp (-t)) * (Real.exp t - 1)⁻¹
              = (Real.exp (-t) * (Real.exp t - 1)) * (Real.exp t - 1)⁻¹ := by
                congr 1; linear_combination -hexp_mul
            _ = Real.exp (-t) := mul_inv_cancel_right₀ hw_ne _
        calc z t = Real.exp (-t) • (Real.exp t • z t) := by
              rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
          _ = Real.exp (-t) • x₀ +
                Real.exp (-t) • ∫ s in (0 : ℝ)..t, Real.exp s • G s (z s) := by
              rw [hFt, smul_add]
          _ = Real.exp (-t) • x₀ +
                (1 - Real.exp (-t)) •
                  ((∫ s in (0 : ℝ)..t, Real.exp s)⁻¹ •
                    ∫ s in (0 : ℝ)..t, Real.exp s • G s (z s)) := by
              rw [hw_int, smul_smul, hcoeff]
      have havg : (∫ s in (0 : ℝ)..t, Real.exp s)⁻¹ •
          (∫ s in (0 : ℝ)..t, Real.exp s • G s (z s)) ∈ C :=
        inv_integral_smul_integral_mem hC_closed hC_conv ht_pos
          Real.continuous_exp.continuousOn (fun _ _ ↦ Real.exp_nonneg _)
          (by rw [integral_exp, Real.exp_zero]; linarith [Real.one_lt_exp_iff.mpr ht_pos])
          (hG_z_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hG_mem s hs.1 (z s))
      rw [hzt_eq]
      have h1 : 0 ≤ Real.exp (-t) := Real.exp_nonneg _
      have h2 : 0 ≤ 1 - Real.exp (-t) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht_pos.le))
      exact hC_conv hx₀ havg h1 h2 (add_sub_cancel _ _)
  refine ⟨⟨z, hz_c1, hz_mem, hz0, fun t ht ↦ ?_⟩,
    fun z₁ z₂ hz₁_c1 hz₁0 hz₁_eq hz₂_c1 hz₂0 hz₂_eq t ht ↦ ?_⟩
  · rw [hz_derivWithin t ht]
    dsimp only [V]; abel
  · have hz₁_d : ∀ s ∈ Icc 0 (t + 1), HasDerivWithinAt z₁ (V s (z₁ s)) (Icc 0 (t + 1)) s := by
      intro s hs
      have hd := (hz₁_c1.differentiableOn one_ne_zero s hs.1).hasDerivWithinAt
      have heq_v : derivWithin z₁ (Ici 0) s = V s (z₁ s) := by
        dsimp only [V]
        rw [← hz₁_eq s hs.1]
        abel
      rw [heq_v] at hd
      exact hd.mono Icc_subset_Ici_self
    have hz₂_d : ∀ s ∈ Icc 0 (t + 1), HasDerivWithinAt z₂ (V s (z₂ s)) (Icc 0 (t + 1)) s := by
      intro s hs
      have hd := (hz₂_c1.differentiableOn one_ne_zero s hs.1).hasDerivWithinAt
      have heq_v : derivWithin z₂ (Ici 0) s = V s (z₂ s) := by
        dsimp only [V]
        rw [← hz₂_eq s hs.1]
        abel
      rw [heq_v] at hd
      exact hd.mono Icc_subset_Ici_self
    exact huniq_Icc (by linarith [show 0 ≤ t from ht]) hz₁0 hz₁_d hz₂0 hz₂_d ⟨ht, by linarith⟩

end GlobalCauchySolver

end Papers.arxiv_2211_06948
