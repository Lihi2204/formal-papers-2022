module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicoleta Bîlă, "On a Side Condition for
   Wronskian-Involving Differential Equations", arXiv:2206.05673 (v2),
   https://arxiv.org/abs/2206.05673. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2206_05673.SideConditionODE

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Tzitzeica Space Curves and Side-Condition ODE Reduction

Formalization of Section 3.1 (`arXiv:2206.05673v2`) connecting parametrized curves in
`EuclideanSpace ℝ (Fin 3)` to third-order Wronskians, osculating planes, distance from the origin
to the osculating plane, Frenet curvature and torsion, the Tzitzeica curve condition, and the
side-condition reduction theorem for Tzitzeica curves, verified under standard Lean axioms.

## Main declarations

* `spaceCurve`, `spaceCurve_def`, `spaceCurve_apply`, `contDiffAt_spaceCurve_iff`,
  `contDiffOn_spaceCurve_iff`, `deriv_spaceCurve`, `iteratedDeriv_two_spaceCurve`,
  `iteratedDeriv_three_spaceCurve`: parametrized space curves `(x(t), y(t), z(t))` in
  `EuclideanSpace ℝ (Fin 3)` and their coordinate derivative identities.
* `curveBinormalVec`, `curveBinormalVec_def`, `curveBinormalVec_apply`,
  `inner_spaceCurve_curveBinormalVec`, `inner_curveBinormalVec_iteratedDeriv3`: unnormalized
  binormal vector `r'(t) × r''(t)` and triple-product bridges to `wronskian3` and
  `wronskian3Deriv`.
* `osculatingPlane`, `osculatingPlane_def`, `mem_osculatingPlane_iff`,
  `osculatingPlaneDist`, `osculatingPlaneDist_def`, `osculatingPlaneDist_apply`,
  `osculatingPlaneDist_spaceCurve`, `abs_osculatingPlaneDist_eq_infDist`,
  `frenetCurvature_spaceCurve`, `frenetTorsion_spaceCurve`,
  `satisfiesWronskianNonvanishing_iff_geometric`: osculating plane, signed and unsigned distance
  from the origin (`Metric.infDist`), curvature and torsion formulas, and geometric equivalence of
  simultaneous Wronskian nonvanishing.
* `IsTzitzeicaCurveOn`, `isTzitzeicaCurveOn_def`, `isTzitzeicaCurveOn_iff`,
  `isTzitzeicaCurveOn_iff_wronskian`, `tzitzeica_sideCondition_reduction`,
  `sideCondition_isTzitzeicaCurve`: Tzitzeica curve predicate, Wronskian equivalence, algebraic
  side-condition reduction, and main side-condition existence theorem.
* `exp_triple_isTzitzeicaCurve_witness`: explicit exponential-triple Tzitzeica curve witness with
  curve constant `α = -3 / 10`.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 3.1,
  , ):
  * `\ref{eq0}`: `spaceCurve`, `curveBinormalVec`, `inner_spaceCurve_curveBinormalVec`,
    `inner_curveBinormalVec_iteratedDeriv3`.
  * `\ref{tau1}`: `osculatingPlane`, `osculatingPlaneDist`, `osculatingPlaneDist_spaceCurve`,
    `abs_osculatingPlaneDist_eq_infDist`, `frenetCurvature_spaceCurve`, `frenetTorsion_spaceCurve`,
    `satisfiesWronskianNonvanishing_iff_geometric`.
  * `\ref{condition}`, `\ref{TzitzeicaWronskian}`: `IsTzitzeicaCurveOn`,
    `isTzitzeicaCurveOn_iff_wronskian`.
  * `\ref{TzitzeicaCurveEqn}`, `\ref{eqn_alpha}`: `tzitzeica_sideCondition_reduction`.
  * : `sideCondition_isTzitzeicaCurve`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2206_05673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Parametrized Space Curves and Triple-Product Bridges -/

section SpaceCurveBridges

/-- Parametrized space curve `r(t) = (x(t), y(t), z(t))` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def spaceCurve (x y z : ℝ → ℝ) (t : ℝ) : ℝ³ :=
  WithLp.toLp 2 ![x t, y t, z t]

theorem spaceCurve_def (x y z : ℝ → ℝ) (t : ℝ) :
    spaceCurve x y z t = WithLp.toLp 2 ![x t, y t, z t] := rfl

@[simp, grind =] theorem spaceCurve_apply (x y z : ℝ → ℝ) (t : ℝ) :
    spaceCurve x y z t = WithLp.toLp 2 ![x t, y t, z t] := rfl

/-- A space curve `(x(t), y(t), z(t))` is `C^n` at `t` if and only if each coordinate is `C^n`
at `t`. -/
theorem contDiffAt_spaceCurve_iff {n : WithTop ℕ∞} {x y z : ℝ → ℝ} {t : ℝ} :
    ContDiffAt ℝ n (spaceCurve x y z) t ↔
      ContDiffAt ℝ n x t ∧ ContDiffAt ℝ n y t ∧ ContDiffAt ℝ n z t := by
  rw [contDiffAt_euclidean]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hx, hy, hz⟩ i ↦ ?_⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- A space curve `(x(t), y(t), z(t))` is `C^n` on `I` if and only if each coordinate is `C^n`
on `I`. -/
theorem contDiffOn_spaceCurve_iff {n : WithTop ℕ∞} {x y z : ℝ → ℝ} {I : Set ℝ} :
    ContDiffOn ℝ n (spaceCurve x y z) I ↔
      ContDiffOn ℝ n x I ∧ ContDiffOn ℝ n y I ∧ ContDiffOn ℝ n z I := by
  rw [contDiffOn_euclidean]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨hx, hy, hz⟩ i ↦ ?_⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private lemma hasDerivAt_spaceCurve {x y z : ℝ → ℝ} {a₀ a₁ a₂ t : ℝ}
    (hx : HasDerivAt x a₀ t) (hy : HasDerivAt y a₁ t) (hz : HasDerivAt z a₂ t) :
    HasDerivAt (spaceCurve x y z) (WithLp.toLp 2 ![a₀, a₁, a₂]) t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁, a₂] : Fin 3 → ℝ) i) := by
    ext
    simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- First derivative of a differentiable space curve `(x(t), y(t), z(t))`. -/
theorem deriv_spaceCurve {x y z : ℝ → ℝ} {t : ℝ}
    (hx : DifferentiableAt ℝ x t) (hy : DifferentiableAt ℝ y t) (hz : DifferentiableAt ℝ z t) :
    deriv (spaceCurve x y z) t = WithLp.toLp 2 ![deriv x t, deriv y t, deriv z t] :=
  (hasDerivAt_spaceCurve hx.hasDerivAt hy.hasDerivAt hz.hasDerivAt).deriv

private lemma differentiableAt_deriv_of_contDiffAt2 {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 2 u t) : DifferentiableAt ℝ (deriv u) t := by
  have hu' : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u t := hu
  exact (hu'.derivWithin (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero

private lemma differentiableAt_iteratedDeriv2_of_contDiffAt3 {u : ℝ → ℝ} {t : ℝ}
    (hu : ContDiffAt ℝ 3 u t) : DifferentiableAt ℝ (iteratedDeriv 2 u) t := by
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin 2) ℝ).symm.differentiableAt.comp _
    (hu.differentiableAt_iteratedFDeriv (by norm_num))

/-- Second iterated derivative of a `C^2` space curve `(x(t), y(t), z(t))` at `t`. -/
theorem iteratedDeriv_two_spaceCurve {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hz : ContDiffAt ℝ 2 z t) :
    iteratedDeriv 2 (spaceCurve x y z) t =
      WithLp.toLp 2 ![iteratedDeriv 2 x t, iteratedDeriv 2 y t, iteratedDeriv 2 z t] := by
  have hev : deriv (spaceCurve x y z) =ᶠ[𝓝 t]
      spaceCurve (deriv x) (deriv y) (deriv z) := by
    filter_upwards [hx.eventually (by simp), hy.eventually (by simp),
      hz.eventually (by simp)] with s hxs hys hzs
    exact deriv_spaceCurve (hxs.differentiableAt (by norm_num))
      (hys.differentiableAt (by norm_num)) (hzs.differentiableAt (by norm_num))
  rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq,
    deriv_spaceCurve (differentiableAt_deriv_of_contDiffAt2 hx)
      (differentiableAt_deriv_of_contDiffAt2 hy)
      (differentiableAt_deriv_of_contDiffAt2 hz)]
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ',
    ← iteratedDeriv_one, ← iteratedDeriv_succ',
    ← iteratedDeriv_one, ← iteratedDeriv_succ']

/-- Third iterated derivative of a `C^3` space curve `(x(t), y(t), z(t))` at `t`. -/
theorem iteratedDeriv_three_spaceCurve {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hz : ContDiffAt ℝ 3 z t) :
    iteratedDeriv 3 (spaceCurve x y z) t =
      WithLp.toLp 2 ![iteratedDeriv 3 x t, iteratedDeriv 3 y t, iteratedDeriv 3 z t] := by
  have hev : iteratedDeriv 2 (spaceCurve x y z) =ᶠ[𝓝 t]
      spaceCurve (iteratedDeriv 2 x) (iteratedDeriv 2 y) (iteratedDeriv 2 z) := by
    filter_upwards [hx.eventually (by simp), hy.eventually (by simp),
      hz.eventually (by simp)] with s hxs hys hzs
    exact iteratedDeriv_two_spaceCurve (hxs.of_le (by norm_num))
      (hys.of_le (by norm_num)) (hzs.of_le (by norm_num))
  rw [iteratedDeriv_succ, hev.deriv_eq,
    deriv_spaceCurve (differentiableAt_iteratedDeriv2_of_contDiffAt3 hx)
      (differentiableAt_iteratedDeriv2_of_contDiffAt3 hy)
      (differentiableAt_iteratedDeriv2_of_contDiffAt3 hz)]
  simp only [← iteratedDeriv_succ]

/-- Unnormalized binormal vector `r'(t) × r''(t)` of a space curve `r : ℝ → ℝ³`. -/
noncomputable def curveBinormalVec (r : ℝ → ℝ³) (t : ℝ) : ℝ³ :=
  WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))

theorem curveBinormalVec_def (r : ℝ → ℝ³) (t : ℝ) :
    curveBinormalVec r t =
      WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t)) := rfl

@[simp, grind =] theorem curveBinormalVec_apply (r : ℝ → ℝ³) (t : ℝ) :
    curveBinormalVec r t =
      WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t)) := rfl

private lemma cross_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    WithLp.toLp 2 (WithLp.ofLp (WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³) ⨯₃
      WithLp.ofLp (WithLp.toLp 2 ![b₀, b₁, b₂] : ℝ³)) =
      WithLp.toLp 2 ![a₁ * b₂ - a₂ * b₁, a₂ * b₀ - a₀ * b₂, a₀ * b₁ - a₁ * b₀] := by
  ext i
  fin_cases i <;> simp [cross_apply]

private lemma inner_toLp_vec3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³), WithLp.toLp 2 ![b₀, b₁, b₂]⟫ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma deriv_deriv_spaceCurve {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hz : ContDiffAt ℝ 2 z t) :
    deriv (deriv (spaceCurve x y z)) t =
      WithLp.toLp 2 ![iteratedDeriv 2 x t, iteratedDeriv 2 y t, iteratedDeriv 2 z t] := by
  rw [← iteratedDeriv_one, ← iteratedDeriv_succ', iteratedDeriv_two_spaceCurve hx hy hz]

/-- Scalar triple product `⟪r(t), r'(t) × r''(t)⟫` equals `W(x, y, z)(t)`. -/
theorem inner_spaceCurve_curveBinormalVec {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hz : ContDiffAt ℝ 2 z t) :
    ⟪spaceCurve x y z t, curveBinormalVec (spaceCurve x y z) t⟫ = wronskian3 x y z t := by
  rw [spaceCurve_def, curveBinormalVec_def,
    deriv_spaceCurve (hx.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)),
    deriv_deriv_spaceCurve hx hy hz, cross_toLp_vec3, inner_toLp_vec3, wronskian3_eq]
  ring

/-- Scalar triple product `⟪r'(t) × r''(t), r'''(t)⟫` equals `W(x', y', z')(t)`. -/
theorem inner_curveBinormalVec_iteratedDeriv3 {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hz : ContDiffAt ℝ 3 z t) :
    ⟪curveBinormalVec (spaceCurve x y z) t, iteratedDeriv 3 (spaceCurve x y z) t⟫ =
      wronskian3Deriv x y z t := by
  rw [curveBinormalVec_def,
    deriv_spaceCurve (hx.differentiableAt (by norm_num))
      (hy.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)),
    deriv_deriv_spaceCurve (hx.of_le (by norm_num))
      (hy.of_le (by norm_num)) (hz.of_le (by norm_num)),
    iteratedDeriv_three_spaceCurve hx hy hz,
    cross_toLp_vec3, inner_toLp_vec3, wronskian3Deriv_eq]
  ring

end SpaceCurveBridges

/-! ### 2. Osculating Plane, Distance to Origin, Curvature, and Torsion -/

section OsculatingPlaneAndInvariants

/-- The osculating plane of `r : ℝ → ℝ³` at parameter `t`:
`{p | ⟪p - r t, r'(t) × r''(t)⟫ = 0}`. -/
def osculatingPlane (r : ℝ → ℝ³) (t : ℝ) : Set ℝ³ :=
  {p | ⟪p - r t, curveBinormalVec r t⟫ = 0}

theorem osculatingPlane_def (r : ℝ → ℝ³) (t : ℝ) :
    osculatingPlane r t = {p | ⟪p - r t, curveBinormalVec r t⟫ = 0} := rfl

@[simp, grind =] theorem mem_osculatingPlane_iff (r : ℝ → ℝ³) (t : ℝ) (p : ℝ³) :
    p ∈ osculatingPlane r t ↔
      ⟪p - r t,
        WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))⟫ = 0 :=
  Iff.rfl

/-- Signed distance `d(t) = ⟪r(t), r'(t) × r''(t)⟫ / ‖r'(t) × r''(t)‖` from the origin to the
osculating plane of `r` at parameter `t`. -/
noncomputable def osculatingPlaneDist (r : ℝ → ℝ³) (t : ℝ) : ℝ :=
  ⟪r t, curveBinormalVec r t⟫ / ‖curveBinormalVec r t‖

theorem osculatingPlaneDist_def (r : ℝ → ℝ³) (t : ℝ) :
    osculatingPlaneDist r t = ⟪r t, curveBinormalVec r t⟫ / ‖curveBinormalVec r t‖ := rfl

@[simp, grind =] theorem osculatingPlaneDist_apply (r : ℝ → ℝ³) (t : ℝ) :
    osculatingPlaneDist r t =
      ⟪r t, WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))⟫ /
        ‖WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))‖ := rfl

/-- Coordinate Wronskian formula for `osculatingPlaneDist` along `spaceCurve x y z`. -/
theorem osculatingPlaneDist_spaceCurve {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 2 x t) (hy : ContDiffAt ℝ 2 y t) (hz : ContDiffAt ℝ 2 z t) :
    osculatingPlaneDist (spaceCurve x y z) t =
      wronskian3 x y z t / ‖curveBinormalVec (spaceCurve x y z) t‖ := by
  rw [osculatingPlaneDist_def, inner_spaceCurve_curveBinormalVec hx hy hz]

/-- When `r'(t) × r''(t) ≠ 0`, `|osculatingPlaneDist r t|` equals the Euclidean distance
`Metric.infDist 0 (osculatingPlane r t)` from the origin to the osculating plane. -/
theorem abs_osculatingPlaneDist_eq_infDist {r : ℝ → ℝ³} {t : ℝ}
    (hb : curveBinormalVec r t ≠ 0) :
    |osculatingPlaneDist r t| = Metric.infDist 0 (osculatingPlane r t) := by
  set b := curveBinormalVec r t
  have hb0 : ‖b‖ ≠ 0 := norm_ne_zero_iff.mpr hb
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hne : (osculatingPlane r t).Nonempty := ⟨r t, by simp [osculatingPlane_def]⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hne).mpr fun p hp ↦ ?_
    change ⟪p - r t, b⟫ = 0 at hp
    have hinner : ⟪p, b⟫ = ⟪r t, b⟫ := by
      rw [inner_sub_left, sub_eq_zero] at hp
      exact hp
    rw [osculatingPlaneDist_def, abs_div, abs_norm, div_le_iff₀ hb_pos, dist_zero_left, ← hinner]
    exact abs_real_inner_le_norm p b
  · let p₀ : ℝ³ := (⟪r t, b⟫ / ‖b‖ ^ 2) • b
    have hp₀ : p₀ ∈ osculatingPlane r t := by
      change ⟪p₀ - r t, b⟫ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 hb0), sub_self]
    refine (Metric.infDist_le_dist_of_mem hp₀).trans_eq ?_
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, abs_div, abs_sq, sq,
      div_mul_eq_mul_div, mul_div_mul_right _ _ hb0, osculatingPlaneDist_def, abs_div, abs_norm]

/-- Cross-product formula for Frenet curvature along `spaceCurve x y z`. -/
theorem frenetCurvature_spaceCurve (x y z : ℝ → ℝ) (t : ℝ) :
    InnerProductGeometry.frenetCurvature (spaceCurve x y z) t =
      ‖curveBinormalVec (spaceCurve x y z) t‖ / ‖deriv (spaceCurve x y z) t‖ ^ 3 := by
  rw [InnerProductGeometry.frenetCurvature_eq_norm_crossProduct_div, curveBinormalVec_def]

/-- Wronskian formula for Frenet torsion along `spaceCurve x y z` when
`curveBinormalVec (spaceCurve x y z) t ≠ 0`. -/
theorem frenetTorsion_spaceCurve {x y z : ℝ → ℝ} {t : ℝ}
    (hx : ContDiffAt ℝ 3 x t) (hy : ContDiffAt ℝ 3 y t) (hz : ContDiffAt ℝ 3 z t)
    (hb : curveBinormalVec (spaceCurve x y z) t ≠ 0) :
    InnerProductGeometry.frenetTorsion (spaceCurve x y z) t =
      wronskian3Deriv x y z t / ‖curveBinormalVec (spaceCurve x y z) t‖ ^ 2 := by
  have hr : ContDiffAt ℝ 3 (spaceCurve x y z) t :=
    contDiffAt_spaceCurve_iff.mpr ⟨hx, hy, hz⟩
  have hreg : deriv (spaceCurve x y z) t ≠ 0 := fun h0 ↦ by
    apply hb
    rw [curveBinormalVec_def, h0]
    ext i
    simp
  have hacc : InnerProductGeometry.curveNormalAccel (spaceCurve x y z) t ≠ 0 :=
    (InnerProductGeometry.curveNormalAccel_ne_zero_iff_crossProduct_ne_zero hreg).mpr
      (by simpa [curveBinormalVec_def] using hb)
  rw [InnerProductGeometry.frenetTorsion_eq_inner_crossProduct_div hr hreg hacc,
    ← curveBinormalVec_def]
  have h3 : deriv (deriv (deriv (spaceCurve x y z))) t = iteratedDeriv 3 (spaceCurve x y z) t := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h3, inner_curveBinormalVec_iteratedDeriv3 hx hy hz]

private lemma left_ne_zero_of_div_real {a b : ℝ} (h : a / b ≠ 0) : a ≠ 0 :=
  fun ha ↦ h (by rw [ha, zero_div])

/-- Geometric equivalence of `SatisfiesWronskianNonvanishing x y z I` on an open set `I`:
`W(x, y, z)(t) ≠ 0` and `W(x', y', z')(t) ≠ 0` on `I` if and only if velocity, curvature,
torsion, and osculating-plane distance are all nonzero on `I`. -/
theorem satisfiesWronskianNonvanishing_iff_geometric {x y z : ℝ → ℝ} {I : Set ℝ}
    (hI : IsOpen I)
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I) :
    SatisfiesWronskianNonvanishing x y z I ↔
      ∀ t ∈ I, deriv (spaceCurve x y z) t ≠ 0 ∧
        InnerProductGeometry.frenetCurvature (spaceCurve x y z) t ≠ 0 ∧
        InnerProductGeometry.frenetTorsion (spaceCurve x y z) t ≠ 0 ∧
        osculatingPlaneDist (spaceCurve x y z) t ≠ 0 := by
  rw [satisfiesWronskianNonvanishing_def]
  refine forall₂_congr fun t ht ↦ ?_
  have hxt : ContDiffAt ℝ 3 x t := hx.contDiffAt (hI.mem_nhds ht)
  have hyt : ContDiffAt ℝ 3 y t := hy.contDiffAt (hI.mem_nhds ht)
  have hzt : ContDiffAt ℝ 3 z t := hz.contDiffAt (hI.mem_nhds ht)
  have hxt2 : ContDiffAt ℝ 2 x t := hxt.of_le (by norm_num)
  have hyt2 : ContDiffAt ℝ 2 y t := hyt.of_le (by norm_num)
  have hzt2 : ContDiffAt ℝ 2 z t := hzt.of_le (by norm_num)
  set r := spaceCurve x y z
  set B := curveBinormalVec r t
  refine ⟨fun ⟨hW, hWd⟩ ↦ ?_, fun ⟨_, hκ, hτ, hd⟩ ↦ ?_⟩
  · have hB : B ≠ 0 := fun hB0 ↦ by
      have h0 : wronskian3 x y z t = 0 := by
        rw [← inner_spaceCurve_curveBinormalVec hxt2 hyt2 hzt2]
        change ⟪r t, B⟫ = 0
        rw [hB0, inner_zero_right]
      exact hW h0
    have hr' : deriv r t ≠ 0 := fun h0 ↦ by
      apply hB
      change curveBinormalVec r t = 0
      rw [curveBinormalVec_def, h0]
      ext i
      simp
    have hκ : InnerProductGeometry.frenetCurvature r t ≠ 0 := by
      rw [frenetCurvature_spaceCurve]
      exact div_ne_zero (norm_ne_zero_iff.mpr hB) (pow_ne_zero 3 (norm_ne_zero_iff.mpr hr'))
    have hτ : InnerProductGeometry.frenetTorsion r t ≠ 0 := by
      rw [frenetTorsion_spaceCurve hxt hyt hzt hB]
      exact div_ne_zero hWd (pow_ne_zero 2 (norm_ne_zero_iff.mpr hB))
    have hd : osculatingPlaneDist r t ≠ 0 := by
      rw [osculatingPlaneDist_spaceCurve hxt2 hyt2 hzt2]
      exact div_ne_zero hW (norm_ne_zero_iff.mpr hB)
    exact ⟨hr', hκ, hτ, hd⟩
  · have hB : B ≠ 0 := fun hB0 ↦ by
      apply hκ
      rw [frenetCurvature_spaceCurve]
      change ‖B‖ / ‖deriv r t‖ ^ 3 = 0
      rw [hB0, norm_zero, zero_div]
    have hW : wronskian3 x y z t ≠ 0 := by
      rw [osculatingPlaneDist_spaceCurve hxt2 hyt2 hzt2] at hd
      exact left_ne_zero_of_div_real hd
    have hWd : wronskian3Deriv x y z t ≠ 0 := by
      rw [frenetTorsion_spaceCurve hxt hyt hzt hB] at hτ
      exact left_ne_zero_of_div_real hτ
    exact ⟨hW, hWd⟩

end OsculatingPlaneAndInvariants

/-! ### 3. Tzitzeica Curve Definition and Wronskian Equivalences -/

section TzitzeicaDefinitions

/-- A `C^3` space curve `r : ℝ → ℝ³` is a Tzitzeica curve on `I` with curve constant `α ≠ 0`
if `r'(t) ≠ 0`, `κ(t) ≠ 0`, `τ(t) ≠ 0`, `d(t) ≠ 0`, and `τ(t) / d(t)^2 = α` for all `t ∈ I`. -/
def IsTzitzeicaCurveOn (r : ℝ → ℝ³) (I : Set ℝ) (α : ℝ) : Prop :=
  α ≠ 0 ∧ ContDiffOn ℝ 3 r I ∧
    ∀ t ∈ I, deriv r t ≠ 0 ∧ InnerProductGeometry.frenetCurvature r t ≠ 0 ∧
      InnerProductGeometry.frenetTorsion r t ≠ 0 ∧ osculatingPlaneDist r t ≠ 0 ∧
      InnerProductGeometry.frenetTorsion r t / osculatingPlaneDist r t ^ 2 = α

theorem isTzitzeicaCurveOn_def (r : ℝ → ℝ³) (I : Set ℝ) (α : ℝ) :
    IsTzitzeicaCurveOn r I α ↔
      α ≠ 0 ∧ ContDiffOn ℝ 3 r I ∧
        ∀ t ∈ I, deriv r t ≠ 0 ∧ InnerProductGeometry.frenetCurvature r t ≠ 0 ∧
          InnerProductGeometry.frenetTorsion r t ≠ 0 ∧ osculatingPlaneDist r t ≠ 0 ∧
          InnerProductGeometry.frenetTorsion r t / osculatingPlaneDist r t ^ 2 = α :=
  Iff.rfl

@[simp, grind =] theorem isTzitzeicaCurveOn_iff (r : ℝ → ℝ³) (I : Set ℝ) (α : ℝ) :
    IsTzitzeicaCurveOn r I α ↔
      α ≠ 0 ∧ ContDiffOn ℝ 3 r I ∧
        ∀ t ∈ I, deriv r t ≠ 0 ∧ InnerProductGeometry.frenetCurvature r t ≠ 0 ∧
          InnerProductGeometry.frenetTorsion r t ≠ 0 ∧
          (⟪r t, WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))⟫ /
            ‖WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))‖) ≠ 0 ∧
          InnerProductGeometry.frenetTorsion r t /
            (⟪r t, WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃ WithLp.ofLp (deriv (deriv r) t))⟫ /
              ‖WithLp.toLp 2 (WithLp.ofLp (deriv r t) ⨯₃
                WithLp.ofLp (deriv (deriv r) t))‖) ^ 2 = α :=
  Iff.rfl

/-- Characterization of Tzitzeica space curves on an open set `I` in terms of third-order
Wronskians: `IsTzitzeicaCurveOn (spaceCurve x y z) I α` holds if and only if
`SatisfiesWronskianNonvanishing x y z I` and `W(x', y', z')(t) = α * W(x, y, z)(t)^2` on `I`. -/
theorem isTzitzeicaCurveOn_iff_wronskian {x y z : ℝ → ℝ} {I : Set ℝ} {α : ℝ}
    (hI : IsOpen I)
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hα : α ≠ 0) :
    IsTzitzeicaCurveOn (spaceCurve x y z) I α ↔
      SatisfiesWronskianNonvanishing x y z I ∧
        ∀ t ∈ I, wronskian3Deriv x y z t = α * wronskian3 x y z t ^ 2 := by
  have hgeom := satisfiesWronskianNonvanishing_iff_geometric hI hx hy hz
  have hr_cd : ContDiffOn ℝ 3 (spaceCurve x y z) I :=
    contDiffOn_spaceCurve_iff.mpr ⟨hx, hy, hz⟩
  rw [isTzitzeicaCurveOn_def, hgeom]
  refine ⟨fun ⟨_, _, hpt⟩ ↦ ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩,
    fun ⟨hnv, heq⟩ ↦ ⟨hα, hr_cd, fun t ht ↦ ?_⟩⟩
  · obtain ⟨hr', hκ, hτ, hd, _⟩ := hpt t ht
    exact ⟨hr', hκ, hτ, hd⟩
  · obtain ⟨_, hκ, _, hd, hratio⟩ := hpt t ht
    have hxt : ContDiffAt ℝ 3 x t := hx.contDiffAt (hI.mem_nhds ht)
    have hyt : ContDiffAt ℝ 3 y t := hy.contDiffAt (hI.mem_nhds ht)
    have hzt : ContDiffAt ℝ 3 z t := hz.contDiffAt (hI.mem_nhds ht)
    have hB : curveBinormalVec (spaceCurve x y z) t ≠ 0 := fun hB0 ↦ by
      apply hκ
      rw [frenetCurvature_spaceCurve, hB0, norm_zero, zero_div]
    have hnB : ‖curveBinormalVec (spaceCurve x y z) t‖ ≠ 0 := norm_ne_zero_iff.mpr hB
    rw [frenetTorsion_spaceCurve hxt hyt hzt hB] at hratio
    rw [osculatingPlaneDist_spaceCurve (hxt.of_le (by norm_num))
      (hyt.of_le (by norm_num)) (hzt.of_le (by norm_num))] at hratio hd
    have hW : wronskian3 x y z t ≠ 0 := left_ne_zero_of_div_real hd
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hnB),
      div_eq_iff (pow_ne_zero 2 hW)] at hratio
    exact hratio
  · obtain ⟨hr', hκ, hτ, hd⟩ := hnv t ht
    have hxt : ContDiffAt ℝ 3 x t := hx.contDiffAt (hI.mem_nhds ht)
    have hyt : ContDiffAt ℝ 3 y t := hy.contDiffAt (hI.mem_nhds ht)
    have hzt : ContDiffAt ℝ 3 z t := hz.contDiffAt (hI.mem_nhds ht)
    have hB : curveBinormalVec (spaceCurve x y z) t ≠ 0 := fun hB0 ↦ by
      apply hκ
      rw [frenetCurvature_spaceCurve, hB0, norm_zero, zero_div]
    have hnB : ‖curveBinormalVec (spaceCurve x y z) t‖ ≠ 0 := norm_ne_zero_iff.mpr hB
    refine ⟨hr', hκ, hτ, hd, ?_⟩
    rw [frenetTorsion_spaceCurve hxt hyt hzt hB]
    rw [osculatingPlaneDist_spaceCurve (hxt.of_le (by norm_num))
      (hyt.of_le (by norm_num)) (hzt.of_le (by norm_num))] at hd ⊢
    have hW : wronskian3 x y z t ≠ 0 := left_ne_zero_of_div_real hd
    rw [div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hnB), div_eq_iff (pow_ne_zero 2 hW)]
    exact heq t ht

/-- Algebraic reduction of the Tzitzeica Wronskian equation along solutions of
`u''' + β(t) u'' + γ(t) u' + δ u = 0` satisfying `SatisfiesWronskianNonvanishing x y z I`:
`W(x', y', z')(t) = α W(x, y, z)(t)^2` reduces to `-δ W(x, y, z)(t) = α W(x, y, z)(t)^2`,
which is pointwise equivalent to `α = -δ / W(x, y, z)(t)`. -/
theorem tzitzeica_sideCondition_reduction {β γ : ℝ → ℝ} {δ α : ℝ}
    {x y z : ℝ → ℝ} {I : Set ℝ}
    (hsolx : SolvesThirdOrderLinearODE β γ δ x I)
    (hsoly : SolvesThirdOrderLinearODE β γ δ y I)
    (hsolz : SolvesThirdOrderLinearODE β γ δ z I)
    (hcond : SatisfiesWronskianNonvanishing x y z I) :
    ((∀ t ∈ I, wronskian3Deriv x y z t = α * wronskian3 x y z t ^ 2) ↔
      (∀ t ∈ I, -δ * wronskian3 x y z t = α * wronskian3 x y z t ^ 2)) ∧
    (∀ t ∈ I, -δ * wronskian3 x y z t = α * wronskian3 x y z t ^ 2 ↔
      α = -δ / wronskian3 x y z t) := by
  have hder := wronskian3Deriv_eq_neg_mul_wronskian3 hsolx hsoly hsolz
  refine ⟨forall₂_congr fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hder t ht]
  · have hW : wronskian3 x y z t ≠ 0 := (hcond t ht).1
    rw [eq_div_iff hW]
    refine ⟨fun h ↦ mul_right_cancel₀ hW ?_, fun h ↦ ?_⟩
    · calc (α * wronskian3 x y z t) * wronskian3 x y z t
        _ = α * wronskian3 x y z t ^ 2 := by ring
        _ = -δ * wronskian3 x y z t := h.symm
    · calc -δ * wronskian3 x y z t
        _ = (α * wronskian3 x y z t) * wronskian3 x y z t := by rw [h]
        _ = α * wronskian3 x y z t ^ 2 := by ring

end TzitzeicaDefinitions

/-! ### 4. Side-Condition Theorem for Tzitzeica Curves and Exponential Witness -/

section MainTheoremAndWitness

/-- **Side-condition theorem for Tzitzeica curves**: any three `C^3` solutions `x, y, z` on a
nonempty connected open set `I ⊆ ℝ` of the trace-free homogeneous third-order linear ODE
`u''' + γ(t) u' + δ u = 0` satisfying `SatisfiesWronskianNonvanishing x y z I` parametrize a
Tzitzeica space curve on `I` with constant `α = -δ / W(x, y, z)(t) ≠ 0`. -/
theorem sideCondition_isTzitzeicaCurve {γ : ℝ → ℝ} {δ : ℝ}
    {x y z : ℝ → ℝ} {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conn : IsPreconnected I) (hI_ne : I.Nonempty)
    (hx : ContDiffOn ℝ 3 x I) (hy : ContDiffOn ℝ 3 y I) (hz : ContDiffOn ℝ 3 z I)
    (hsolx : SolvesTraceFreeThirdOrderODE γ δ x I)
    (hsoly : SolvesTraceFreeThirdOrderODE γ δ y I)
    (hsolz : SolvesTraceFreeThirdOrderODE γ δ z I)
    (hcond : SatisfiesWronskianNonvanishing x y z I) :
    ∃ α : ℝ, α ≠ 0 ∧
      (∀ t ∈ I, α = -δ / wronskian3 x y z t) ∧
      (∀ t ∈ I, -δ * wronskian3 x y z t = α * wronskian3 x y z t ^ 2) ∧
      IsTzitzeicaCurveOn (spaceCurve x y z) I α := by
  obtain ⟨t₀, ht₀⟩ := hI_ne
  have hsolx' : SolvesThirdOrderLinearODE (fun _ ↦ 0) γ δ x I := fun t ht ↦ by
    simpa using hsolx t ht
  have hsoly' : SolvesThirdOrderLinearODE (fun _ ↦ 0) γ δ y I := fun t ht ↦ by
    simpa using hsoly t ht
  have hsolz' : SolvesThirdOrderLinearODE (fun _ ↦ 0) γ δ z I := fun t ht ↦ by
    simpa using hsolz t ht
  have hW₀ : wronskian3 x y z t₀ ≠ 0 := (hcond t₀ ht₀).1
  have hWd₀ : wronskian3Deriv x y z t₀ ≠ 0 := (hcond t₀ ht₀).2
  have hder₀ : wronskian3Deriv x y z t₀ = -δ * wronskian3 x y z t₀ :=
    wronskian3Deriv_eq_neg_mul_wronskian3 hsolx' hsoly' hsolz' t₀ ht₀
  have hnegδ : -δ ≠ 0 := fun h0 ↦ by
    apply hWd₀
    rw [hder₀, h0, zero_mul]
  let α : ℝ := -δ / wronskian3 x y z t₀
  have hα : α ≠ 0 := div_ne_zero hnegδ hW₀
  have hconst := wronskian3_const_of_traceFreeODE hI_open hI_conn hx hy hz hsolx hsoly hsolz
  have hα_eq : ∀ t ∈ I, α = -δ / wronskian3 x y z t := fun t ht ↦ by
    change -δ / wronskian3 x y z t₀ = -δ / wronskian3 x y z t
    rw [hconst t ht t₀ ht₀]
  have hode : SolvesWronskianODE (fun W W' ↦ W' - α * W ^ 2) x y z I := by
    refine sideCondition_solves_wronskianODE hI_open hI_conn hx hy hz hsolx hsoly hsolz
      fun C₀ hC₀ ↦ ?_
    have hC₀_eq : C₀ = wronskian3 x y z t₀ := (hC₀ t₀ ht₀).symm
    change -δ * C₀ - α * C₀ ^ 2 = 0
    rw [hC₀_eq]
    dsimp only [α]
    field_simp [hW₀]
    ring
  have hwronskian_eq : ∀ t ∈ I, wronskian3Deriv x y z t = α * wronskian3 x y z t ^ 2 :=
    fun t ht ↦ sub_eq_zero.mp (hode t ht)
  have hred := (tzitzeica_sideCondition_reduction hsolx' hsoly' hsolz' hcond).1.mp hwronskian_eq
  have htz := (isTzitzeicaCurveOn_iff_wronskian hI_open hx hy hz hα).mpr ⟨hcond, hwronskian_eq⟩
  exact ⟨α, hα, hα_eq, hred, htz⟩

/-- Benchmark Tzitzeica curve witness on `ℝ`:
`r(t) = (exp t, exp (2t), exp (-3t))` is a Tzitzeica curve on `Set.univ` with curve constant
`α = -3 / 10`. -/
theorem exp_triple_isTzitzeicaCurve_witness :
    IsTzitzeicaCurveOn
      (spaceCurve (fun t ↦ Real.exp t) (fun t ↦ Real.exp (2 * t)) (fun t ↦ Real.exp (-3 * t)))
      Set.univ (-3 / 10) := by
  obtain ⟨hW, hWd, hnv, _⟩ := exp_triple_wronskianODE_witness
  have hx : ContDiffOn ℝ 3 (fun t ↦ Real.exp t) Set.univ := contDiff_id.exp.contDiffOn
  have hy : ContDiffOn ℝ 3 (fun t ↦ Real.exp (2 * t)) Set.univ :=
    ((contDiff_const (c := (2 : ℝ))).mul contDiff_id).exp.contDiffOn
  have hz : ContDiffOn ℝ 3 (fun t ↦ Real.exp (-3 * t)) Set.univ :=
    ((contDiff_const (c := (-3 : ℝ))).mul contDiff_id).exp.contDiffOn
  refine (isTzitzeicaCurveOn_iff_wronskian isOpen_univ hx hy hz (by norm_num)).mpr ⟨hnv, ?_⟩
  intro t _
  rw [hW t, hWd t]
  norm_num

end MainTheoremAndWitness

end Papers.arxiv_2206_05673
