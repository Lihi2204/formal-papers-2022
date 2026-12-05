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

public import PaperLib.Geometry.DifferentialGeometry.ParametricSurface.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2206_05673.TzitzeicaCurves

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tzitzeica Surfaces and Asymptotic Curves on Monge Graphs

Differential-geometric surface infrastructure for Section 3.2 of `arXiv:2206.05673v2`, connecting
level-surface asymptotic curves and signed tangent-plane distances to `ParametricSurface`
invariants (`secondFundFormMat`, `unitNormal`, `gaussCurvature`), and establishing negative
Gaussian curvature and the Tzitzeica surface condition `K / d_T^4 = c` for `S̃ : z (x^2 + y^2) = 1`
and the one-sheeted hyperboloid `M : y z = 1 - 4 x^2`, verified under standard Lean axioms.

## Main declarations

* `IsAsymptoticCurveOnLevelSurface`: intrinsic asymptotic curve predicate for a regular `C^2` space
  curve `r` on a regular level surface `{p | F p = 0}` requiring `HasGradientAt F g (r t)`,
  `g ≠ 0`, and `⟪r''(t), g⟫ = 0`.
* `secondFundFormMat_mongeGraph_quadForm`, `secondFundFormMat_mongeGraph_quadForm_eq_zero_iff`:
  equivalence between the level-surface normal acceleration pairing and the quadratic pairing
  `vel ⬝ᵥ (secondFundFormMat σ p *ᵥ vel)` on a `C^2` Monge graph `σ(u, v) = (u, v, g(u, v))`.
* `tangentPlane`, `tangentPlaneDist`, `abs_tangentPlaneDist_eq_infDist`, `IsTzitzeicaSurfaceOn`:
  tangent plane, signed Euclidean distance `⟪σ(p), N(p)⟫` from the origin to the tangent plane
  (identified with `Metric.infDist`), and the `C^2` Tzitzeica surface condition `K(p) < 0` and
  `K(p) / d_T(p)^4 = c`.
* `surfaceStildeParam`, `gaussCurvature_surfaceStildeParam_neg`,
  `isTzitzeicaSurfaceOn_surfaceStildeParam`: verification that `S̃ : z (x^2 + y^2) = 1` is a
  Tzitzeica surface with negative Gaussian curvature and Tzitzeica constant `c = -4 / 27`.
* `surfaceMParam`, `gaussCurvature_surfaceMParam_neg`, `isTzitzeicaSurfaceOn_surfaceMParam`,
  `hyperboloidEquiv`, `hyperboloidEquiv_surface_iff`: verification that `M : y z = 1 - 4 x^2` is
  a Tzitzeica surface with negative Gaussian curvature and Tzitzeica constant `c = -1`, linearly
  equivalent to the standard one-sheeted hyperboloid `X^2 + Y^2 - Z^2 = 1`.

## Source correspondence

* `NBila_v2.tex` (`arXiv:2206.05673v2`, Section 3.2, Examples 1 & 4,
  lines 362–364 and 405–406): `surfaceStildeParam`, `gaussCurvature_surfaceStildeParam_neg`,
  `isTzitzeicaSurfaceOn_surfaceStildeParam`, `surfaceMParam`, `gaussCurvature_surfaceMParam_neg`,
  `isTzitzeicaSurfaceOn_surfaceMParam`, `hyperboloidEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2206_05673

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Asymptotic Curves, Monge Graph Second Fundamental Form, and Tzitzeica Surfaces -/

section MongeSurfaceGeometry

/-- A regular `C^2` space curve `r : ℝ → ℝ³` is an **asymptotic curve** on the regular level
surface `{p | F p = 0}` on `I` if `ContDiffOn ℝ 2 r I` and, for every `t ∈ I`, `F (r t) = 0`,
`deriv r t ≠ 0`, and there is a nonzero Euclidean gradient `g` of `F` at `r t`
(`HasGradientAt F g (r t)`) orthogonal to the acceleration (`⟪deriv (deriv r) t, g⟫ = 0`). -/
def IsAsymptoticCurveOnLevelSurface (F : ℝ³ → ℝ) (r : ℝ → ℝ³) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 2 r I ∧
    ∀ t ∈ I, F (r t) = 0 ∧ deriv r t ≠ 0 ∧
      ∃ g : ℝ³, HasGradientAt F g (r t) ∧ g ≠ 0 ∧ ⟪deriv (deriv r) t, g⟫ = 0

theorem isAsymptoticCurveOnLevelSurface_def (F : ℝ³ → ℝ) (r : ℝ → ℝ³) (I : Set ℝ) :
    IsAsymptoticCurveOnLevelSurface F r I ↔
      ContDiffOn ℝ 2 r I ∧
        ∀ t ∈ I, F (r t) = 0 ∧ deriv r t ≠ 0 ∧
          ∃ g : ℝ³, HasGradientAt F g (r t) ∧ g ≠ 0 ∧ ⟪deriv (deriv r) t, g⟫ = 0 := Iff.rfl

@[simp, grind =] theorem isAsymptoticCurveOnLevelSurface_iff (F : ℝ³ → ℝ) (r : ℝ → ℝ³)
    (I : Set ℝ) :
    IsAsymptoticCurveOnLevelSurface F r I ↔
      ContDiffOn ℝ 2 r I ∧
        ∀ t ∈ I, F (r t) = 0 ∧ deriv r t ≠ 0 ∧
          ∃ g : ℝ³, HasGradientAt F g (r t) ∧ g ≠ 0 ∧ ⟪deriv (deriv r) t, g⟫ = 0 := Iff.rfl

/-- Coordinate inner product formula on `ℝ³` for explicit `WithLp.toLp 2 ![...]` vectors. -/
lemma inner_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⟪(WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³), WithLp.toLp 2 ![b₀, b₁, b₂]⟫ =
      a₀ * b₀ + a₁ * b₁ + a₂ * b₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]

private lemma cross_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    WithLp.toLp 2 (WithLp.ofLp (WithLp.toLp 2 ![a₀, a₁, a₂] : ℝ³) ⨯₃
      WithLp.ofLp (WithLp.toLp 2 ![b₀, b₁, b₂] : ℝ³)) =
      WithLp.toLp 2 ![a₁ * b₂ - a₂ * b₁, a₂ * b₀ - a₀ * b₂, a₀ * b₁ - a₁ * b₀] := by
  ext i
  fin_cases i <;> simp [cross_apply]

private def proj2CLM (i : Fin 2) : ℝ² →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) i

@[local simp] private lemma proj2CLM_apply (i : Fin 2) (q : ℝ²) : proj2CLM i q = q i := rfl

private def pair2CLM : ℝ² →L[ℝ] ℝ × ℝ :=
  (proj2CLM 0).prod (proj2CLM 1)

private lemma pair2CLM_apply (q : ℝ²) : pair2CLM q = (q 0, q 1) := rfl

private lemma pair2CLM_single0 : pair2CLM (EuclideanSpace.single (0 : Fin 2) 1) = (1, 0) := by
  ext <;> simp [pair2CLM]

private lemma pair2CLM_single1 : pair2CLM (EuclideanSpace.single (1 : Fin 2) 1) = (0, 1) := by
  ext <;> simp [pair2CLM]

private lemma monge_hasFDerivAt {g : ℝ × ℝ → ℝ} {q : ℝ²}
    (hg : DifferentiableAt ℝ g (q 0, q 1)) :
    HasFDerivAt (fun x : ℝ² ↦ WithLp.toLp 2 ![x 0, x 1, g (x 0, x 1)])
      ((proj2CLM 0).smulRight (EuclideanSpace.single (0 : Fin 3) 1) +
        (proj2CLM 1).smulRight (EuclideanSpace.single (1 : Fin 3) 1) +
        ((fderiv ℝ g (q 0, q 1)).comp pair2CLM).smulRight
          (EuclideanSpace.single (2 : Fin 3) 1)) q := by
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hfun : (fun x : ℝ² ↦ WithLp.toLp 2 ![x 0, x 1, g (x 0, x 1)]) =
      fun x ↦ proj2CLM 0 x • e0 + proj2CLM 1 x • e1 + g (pair2CLM x) • e2 := by
    funext x
    ext k
    fin_cases k <;> simp [pair2CLM_apply, e0, e1, e2]
  have h0 := (proj2CLM 0).hasFDerivAt (x := q) |>.smul_const e0
  have h1 := (proj2CLM 1).hasFDerivAt (x := q) |>.smul_const e1
  have h2 := (hg.hasFDerivAt.comp q pair2CLM.hasFDerivAt).smul_const e2
  rw [hfun]
  exact (h0.fun_add h1).fun_add h2

private lemma monge_paramTangent {g : ℝ × ℝ → ℝ} {q : ℝ²}
    (hg : DifferentiableAt ℝ g (q 0, q 1)) :
    let σ : ℝ² → ℝ³ := fun x ↦ WithLp.toLp 2 ![x 0, x 1, g (x 0, x 1)]
    ParametricSurface.paramTangent σ q 0 =
        WithLp.toLp 2 ![1, 0, fderiv ℝ g (q 0, q 1) (1, 0)] ∧
      ParametricSurface.paramTangent σ q 1 =
        WithLp.toLp 2 ![0, 1, fderiv ℝ g (q 0, q 1) (0, 1)] := by
  intro σ
  rw [ParametricSurface.paramTangent_def, ParametricSurface.paramTangent_def,
    (monge_hasFDerivAt hg).fderiv]
  constructor
  · ext k
    fin_cases k <;> simp [pair2CLM_single0]
  · ext k
    fin_cases k <;> simp [pair2CLM_single1]

private lemma monge_normalCross_ne_zero (gx gy : ℝ) :
    (WithLp.toLp 2 ![-gx, -gy, 1] : ℝ³) ≠ 0 := by
  intro h
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h
  simp at h2

private lemma monge_paramSecondDeriv {g : ℝ × ℝ → ℝ} {p : ℝ²}
    (hg : ContDiffAt ℝ 2 g (p 0, p 1)) :
    let σ : ℝ² → ℝ³ := fun x ↦ WithLp.toLp 2 ![x 0, x 1, g (x 0, x 1)]
    let g00 := fderiv ℝ (fun z ↦ fderiv ℝ g z (1, 0)) (p 0, p 1) (1, 0)
    let g01 := fderiv ℝ (fun z ↦ fderiv ℝ g z (0, 1)) (p 0, p 1) (1, 0)
    let g10 := fderiv ℝ (fun z ↦ fderiv ℝ g z (1, 0)) (p 0, p 1) (0, 1)
    let g11 := fderiv ℝ (fun z ↦ fderiv ℝ g z (0, 1)) (p 0, p 1) (0, 1)
    ParametricSurface.paramSecondDeriv σ p 0 0 = WithLp.toLp 2 ![0, 0, g00] ∧
    ParametricSurface.paramSecondDeriv σ p 0 1 = WithLp.toLp 2 ![0, 0, g01] ∧
    ParametricSurface.paramSecondDeriv σ p 1 0 = WithLp.toLp 2 ![0, 0, g10] ∧
    ParametricSurface.paramSecondDeriv σ p 1 1 = WithLp.toLp 2 ![0, 0, g11] := by
  intro σ g00 g01 g10 g11
  have hnhds : ∀ᶠ z in 𝓝 (p 0, p 1), ContDiffAt ℝ 2 g z :=
    hg.eventually (by simp)
  have hnhds_q : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ g (q 0, q 1) := by
    filter_upwards [pair2CLM.continuous.continuousAt.tendsto hnhds] with q hq
    have hq' : ContDiffAt ℝ 2 g (q 0, q 1) := hq
    exact hq'.differentiableAt (by norm_num)
  have hd0 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g z (1, 0)) (p 0, p 1) :=
    (hg.hasFDerivAt_fderiv_apply le_rfl (1, 0)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g z (0, 1)) (p 0, p 1) :=
    (hg.hasFDerivAt_fderiv_apply le_rfl (0, 1)).differentiableAt
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hev0 : (fun q ↦ ParametricSurface.paramTangent σ q 0) =ᶠ[𝓝 p]
      fun q ↦ e0 + fderiv ℝ g (pair2CLM q) (1, 0) • e2 := by
    filter_upwards [hnhds_q] with q hq
    rw [(monge_paramTangent hq).1]
    ext k
    fin_cases k <;> simp [e0, e2, pair2CLM_apply]
  have hev1 : (fun q ↦ ParametricSurface.paramTangent σ q 1) =ᶠ[𝓝 p]
      fun q ↦ e1 + fderiv ℝ g (pair2CLM q) (0, 1) • e2 := by
    filter_upwards [hnhds_q] with q hq
    rw [(monge_paramTangent hq).2]
    ext k
    fin_cases k <;> simp [e1, e2, pair2CLM_apply]
  have hf0 : HasFDerivAt (fun q ↦ e0 + fderiv ℝ g (pair2CLM q) (1, 0) • e2)
      ((fderiv ℝ (fun z ↦ fderiv ℝ g z (1, 0)) (p 0, p 1)).comp pair2CLM |>.smulRight e2) p := by
    simpa using
      (hasFDerivAt_const e0 p).fun_add ((hd0.hasFDerivAt.comp p pair2CLM.hasFDerivAt).smul_const e2)
  have hf1 : HasFDerivAt (fun q ↦ e1 + fderiv ℝ g (pair2CLM q) (0, 1) • e2)
      ((fderiv ℝ (fun z ↦ fderiv ℝ g z (0, 1)) (p 0, p 1)).comp pair2CLM |>.smulRight e2) p := by
    simpa using
      (hasFDerivAt_const e1 p).fun_add ((hd1.hasFDerivAt.comp p pair2CLM.hasFDerivAt).smul_const e2)
  rw [ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramSecondDeriv_def,
    ParametricSurface.paramSecondDeriv_def, ParametricSurface.paramSecondDeriv_def,
    hev0.fderiv_eq, hev1.fderiv_eq, hf0.fderiv, hf1.fderiv]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext k <;> fin_cases k <;>
    simp [e2, pair2CLM_single0, pair2CLM_single1, g00, g01, g10, g11]

private lemma deriv_pair_comp {g : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {s : ℝ}
    (hg : DifferentiableAt ℝ g (u s, v s))
    (hu : DifferentiableAt ℝ u s) (hv : DifferentiableAt ℝ v s) :
    deriv (fun τ ↦ g (u τ, v τ)) s =
      deriv u s * fderiv ℝ g (u s, v s) (1, 0) +
        deriv v s * fderiv ℝ g (u s, v s) (0, 1) := by
  have huv : HasDerivAt (fun τ ↦ (u τ, v τ)) (deriv u s, deriv v s) s :=
    hu.hasDerivAt.prodMk hv.hasDerivAt
  have hcomp := (hg.hasFDerivAt.comp_hasDerivAt s huv).deriv
  have hlin : fderiv ℝ g (u s, v s) (deriv u s, deriv v s) =
      deriv u s * fderiv ℝ g (u s, v s) (1, 0) +
        deriv v s * fderiv ℝ g (u s, v s) (0, 1) := by
    have hsplit : (deriv u s, deriv v s) =
        deriv u s • (1, (0 : ℝ)) + deriv v s • ((0 : ℝ), 1) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  exact hcomp.trans hlin

private lemma hasDerivAt_fderiv_pair_comp {g : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (u t, v t))
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) (w : ℝ × ℝ) :
    HasDerivAt (fun s ↦ fderiv ℝ g (u s, v s) w)
      (deriv u t * fderiv ℝ (fun z ↦ fderiv ℝ g z w) (u t, v t) (1, 0) +
        deriv v t * fderiv ℝ (fun z ↦ fderiv ℝ g z w) (u t, v t) (0, 1)) t := by
  have hd : DifferentiableAt ℝ (fun z ↦ fderiv ℝ g z w) (u t, v t) :=
    (hg.hasFDerivAt_fderiv_apply le_rfl w).differentiableAt
  have huv : HasDerivAt (fun s ↦ (u s, v s)) (deriv u t, deriv v t) t :=
    hu.hasDerivAt.prodMk hv.hasDerivAt
  refine (hd.hasFDerivAt.comp_hasDerivAt t huv).congr_deriv ?_
  have hsplit : (deriv u t, deriv v t) =
      deriv u t • (1, (0 : ℝ)) + deriv v t • ((0 : ℝ), 1) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

/-- **Quadratic-form bridge for `ParametricSurface.secondFundFormMat` on a `C^2` Monge graph**:
for a `C^2` graph `σ(u, v) = (u, v, g(u, v))` and `C^2` curve `r(t) = (u(t), v(t), g(u(t), v(t)))`,
pairing `r''(t)` with the upward normal `(-∂_u g, -∂_v g, 1)` equals
`‖normalCross σ p‖ * (vel ⬝ᵥ (secondFundFormMat σ p *ᵥ vel))`. -/
theorem secondFundFormMat_mongeGraph_quadForm {g : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (u t, v t)) (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    let σ : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 ![q 0, q 1, g (q 0, q 1)]
    let r : ℝ → ℝ³ := fun s ↦ WithLp.toLp 2 ![u s, v s, g (u s, v s)]
    let p : ℝ² := WithLp.toLp 2 ![u t, v t]
    let vel : Fin 2 → ℝ := ![deriv u t, deriv v t]
    ⟪deriv (deriv r) t,
        WithLp.toLp 2 ![-fderiv ℝ g (u t, v t) (1, 0), -fderiv ℝ g (u t, v t) (0, 1), 1]⟫ =
      ‖ParametricSurface.normalCross σ p‖ *
        (vel ⬝ᵥ (ParametricSurface.secondFundFormMat σ p *ᵥ vel)) := by
  intro σ r p vel
  have hp0 : p 0 = u t := rfl
  have hp1 : p 1 = v t := rfl
  have hg_p : ContDiffAt ℝ 2 g (p 0, p 1) := by simpa [hp0, hp1] using hg
  have hg_diff : DifferentiableAt ℝ g (p 0, p 1) := hg_p.differentiableAt (by norm_num)
  obtain ⟨ht0, ht1⟩ := monge_paramTangent hg_diff
  have hnc : ParametricSurface.normalCross σ p =
      WithLp.toLp 2 ![-fderiv ℝ g (u t, v t) (1, 0), -fderiv ℝ g (u t, v t) (0, 1), 1] := by
    rw [ParametricSurface.normalCross_def, ht0, ht1, cross_toLp3]
    ext k
    fin_cases k <;> simp [hp0, hp1]
  have hnc_ne : ParametricSurface.normalCross σ p ≠ 0 := by
    rw [hnc]
    exact monge_normalCross_ne_zero _ _
  have hnorm_ne : ‖ParametricSurface.normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc_ne
  obtain ⟨hs00, hs01, hs10, hs11⟩ := monge_paramSecondDeriv hg_p
  set g00 := fderiv ℝ (fun z ↦ fderiv ℝ g z (1, 0)) (u t, v t) (1, 0)
  set g01 := fderiv ℝ (fun z ↦ fderiv ℝ g z (0, 1)) (u t, v t) (1, 0)
  set g10 := fderiv ℝ (fun z ↦ fderiv ℝ g z (1, 0)) (u t, v t) (0, 1)
  set g11 := fderiv ℝ (fun z ↦ fderiv ℝ g z (0, 1)) (u t, v t) (0, 1)
  have hii : ∀ i j : Fin 2,
      ‖ParametricSurface.normalCross σ p‖ * ParametricSurface.secondFundFormMat σ p i j =
        inner ℝ (ParametricSurface.paramSecondDeriv σ p i j)
          (ParametricSurface.normalCross σ p) := fun i j ↦ by
    rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.unitNormal_def,
      real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hnorm_ne, one_mul]
  have hRHS : ‖ParametricSurface.normalCross σ p‖ *
      (vel ⬝ᵥ (ParametricSurface.secondFundFormMat σ p *ᵥ vel)) =
      deriv u t * deriv u t * g00 + deriv u t * deriv v t * g01 +
        deriv v t * deriv u t * g10 + deriv v t * deriv v t * g11 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_add]
    have hmul : ∀ i j : Fin 2, ‖ParametricSurface.normalCross σ p‖ *
        (vel i * (ParametricSurface.secondFundFormMat σ p i j * vel j)) =
        vel i * vel j * inner ℝ (ParametricSurface.paramSecondDeriv σ p i j)
          (ParametricSurface.normalCross σ p) := fun i j ↦ by
      rw [← hii i j]
      ring
    rw [hmul 0 0, hmul 0 1, hmul 1 0, hmul 1 1, hs00, hs01, hs10, hs11, hnc,
      inner_toLp3, inner_toLp3, inner_toLp3, inner_toLp3]
    simp [vel, hp0, hp1, g00, g01, g10, g11]
    ring
  have hu1 : DifferentiableAt ℝ u t := hu.differentiableAt (by norm_num)
  have hv1 : DifferentiableAt ℝ v t := hv.differentiableAt (by norm_num)
  have hu2 : DifferentiableAt ℝ (deriv u) t :=
    ((hu.of_le (by norm_num) : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) u t).derivWithin
      (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero
  have hv2 : DifferentiableAt ℝ (deriv v) t :=
    ((hv.of_le (by norm_num) : ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) v t).derivWithin
      (m := (1 : ℕ)) (by norm_cast)).differentiableAt one_ne_zero
  have huv_cd : ContDiffAt ℝ 2 (fun s ↦ (u s, v s)) t := hu.prodMk hv
  have hg_cd : ContDiffAt ℝ 2 (fun s ↦ g (u s, v s)) t := hg.comp t huv_cd
  have hr2 : deriv (deriv r) t =
      WithLp.toLp 2 ![deriv (deriv u) t, deriv (deriv v) t,
        deriv (deriv (fun s ↦ g (u s, v s))) t] := by
    have hcomp : iteratedDeriv 2 r t =
        WithLp.toLp 2 ![iteratedDeriv 2 u t, iteratedDeriv 2 v t,
          iteratedDeriv 2 (fun s ↦ g (u s, v s)) t] :=
      iteratedDeriv_two_spaceCurve hu hv hg_cd
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one,
      iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one] at hcomp
    exact hcomp
  have hg_nhds : ∀ᶠ s in 𝓝 t,
      DifferentiableAt ℝ g (u s, v s) ∧ DifferentiableAt ℝ u s ∧ DifferentiableAt ℝ v s := by
    have h1 : ∀ᶠ z in 𝓝 (u t, v t), DifferentiableAt ℝ g z := by
      filter_upwards [hg.eventually (by simp)] with z hz
      exact hz.differentiableAt (by norm_num)
    have h2 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g (u s, v s) :=
      huv_cd.continuousAt.tendsto h1
    have h3 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ u s :=
      (hu.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    have h4 : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ v s :=
      (hv.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by norm_num)
    exact h2.and (h3.and h4)
  have hdg_ev : deriv (fun s ↦ g (u s, v s)) =ᶠ[𝓝 t]
      fun s ↦ deriv u s * fderiv ℝ g (u s, v s) (1, 0) +
        deriv v s * fderiv ℝ g (u s, v s) (0, 1) := by
    filter_upwards [hg_nhds] with s ⟨hgs, hus, hvs⟩
    exact deriv_pair_comp hgs hus hvs
  have hdg0 := hasDerivAt_fderiv_pair_comp hg hu1 hv1 (1, 0)
  have hdg1 := hasDerivAt_fderiv_pair_comp hg hu1 hv1 (0, 1)
  have hdg2 : deriv (deriv (fun s ↦ g (u s, v s))) t =
      deriv (deriv u) t * fderiv ℝ g (u t, v t) (1, 0) +
        deriv u t * (deriv u t * g00 + deriv v t * g10) +
        (deriv (deriv v) t * fderiv ℝ g (u t, v t) (0, 1) +
        deriv v t * (deriv u t * g01 + deriv v t * g11)) := by
    rw [hdg_ev.deriv_eq]
    exact ((hu2.hasDerivAt.mul hdg0).add (hv2.hasDerivAt.mul hdg1)).deriv
  rw [hRHS, ← hnc, hr2, hnc, inner_toLp3, hdg2]
  ring

/-- Vanishing of the normal acceleration pairing on a `C^2` Monge graph is equivalent to
vanishing of the second fundamental form quadratic pairing `vel ⬝ᵥ (II *ᵥ vel)`. -/
theorem secondFundFormMat_mongeGraph_quadForm_eq_zero_iff
    {g : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {t : ℝ}
    (hg : ContDiffAt ℝ 2 g (u t, v t)) (hu : ContDiffAt ℝ 2 u t) (hv : ContDiffAt ℝ 2 v t) :
    let σ : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 ![q 0, q 1, g (q 0, q 1)]
    let r : ℝ → ℝ³ := fun s ↦ WithLp.toLp 2 ![u s, v s, g (u s, v s)]
    let p : ℝ² := WithLp.toLp 2 ![u t, v t]
    let vel : Fin 2 → ℝ := ![deriv u t, deriv v t]
    ⟪deriv (deriv r) t,
        WithLp.toLp 2 ![-fderiv ℝ g (u t, v t) (1, 0), -fderiv ℝ g (u t, v t) (0, 1), 1]⟫ = 0 ↔
      vel ⬝ᵥ (ParametricSurface.secondFundFormMat σ p *ᵥ vel) = 0 := by
  intro σ r p vel
  have hp0 : p 0 = u t := rfl
  have hp1 : p 1 = v t := rfl
  have hg_diff : DifferentiableAt ℝ g (p 0, p 1) :=
    (hg.of_le (by norm_num)).differentiableAt one_ne_zero
  obtain ⟨ht0, ht1⟩ := monge_paramTangent hg_diff
  have hnc : ParametricSurface.normalCross σ p =
      WithLp.toLp 2 ![-fderiv ℝ g (u t, v t) (1, 0), -fderiv ℝ g (u t, v t) (0, 1), 1] := by
    rw [ParametricSurface.normalCross_def, ht0, ht1, cross_toLp3]
    ext k
    fin_cases k <;> simp [hp0, hp1]
  have hnorm_ne : ‖ParametricSurface.normalCross σ p‖ ≠ 0 := by
    rw [hnc]
    exact norm_ne_zero_iff.mpr (monge_normalCross_ne_zero _ _)
  rw [secondFundFormMat_mongeGraph_quadForm hg hu hv, mul_eq_zero, or_iff_right hnorm_ne]

/-- Affine tangent plane `{q | ⟪q - σ p, N(p)⟫ = 0}` to a parametrized surface `σ : ℝ² → ℝ³`
at `p`, where `N(p) = ParametricSurface.unitNormal σ p`. -/
def tangentPlane (σ : ℝ² → ℝ³) (p : ℝ²) : Set ℝ³ :=
  {q | ⟪q - σ p, ParametricSurface.unitNormal σ p⟫ = 0}

theorem tangentPlane_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    tangentPlane σ p = {q | ⟪q - σ p, ParametricSurface.unitNormal σ p⟫ = 0} := rfl

@[simp, grind =] theorem mem_tangentPlane_iff (σ : ℝ² → ℝ³) (p : ℝ²) (q : ℝ³) :
    q ∈ tangentPlane σ p ↔ ⟪q - σ p, ParametricSurface.unitNormal σ p⟫ = 0 := Iff.rfl

/-- Signed Euclidean distance `⟪σ(p), N(p)⟫` from the origin to the tangent plane of a
parametrized surface `σ : ℝ² → ℝ³` at `p`. -/
noncomputable def tangentPlaneDist (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ :=
  ⟪σ p, ParametricSurface.unitNormal σ p⟫

theorem tangentPlaneDist_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    tangentPlaneDist σ p = ⟪σ p, ParametricSurface.unitNormal σ p⟫ := rfl

@[simp, grind =] theorem tangentPlaneDist_apply (σ : ℝ² → ℝ³) (p : ℝ²) :
    tangentPlaneDist σ p = ⟪σ p, ParametricSurface.unitNormal σ p⟫ := rfl

/-- At a regular point (`normalCross σ p ≠ 0`), `|tangentPlaneDist σ p|` equals the Euclidean
distance `Metric.infDist 0 (tangentPlane σ p)` from the origin to the tangent plane. -/
theorem abs_tangentPlaneDist_eq_infDist {σ : ℝ² → ℝ³} {p : ℝ²}
    (hreg : ParametricSurface.normalCross σ p ≠ 0) :
    |tangentPlaneDist σ p| = Metric.infDist 0 (tangentPlane σ p) := by
  set N := ParametricSurface.unitNormal σ p
  have hN_norm : ‖N‖ = 1 := by
    dsimp [N]
    rw [ParametricSurface.unitNormal_def, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hreg)]
  have hne : (tangentPlane σ p).Nonempty := ⟨σ p, by simp [tangentPlane_def]⟩
  refine le_antisymm ?_ ?_
  · refine (Metric.le_infDist hne).mpr fun q hq ↦ ?_
    change ⟪q - σ p, N⟫ = 0 at hq
    have hinner : ⟪q, N⟫ = ⟪σ p, N⟫ := by
      rw [inner_sub_left, sub_eq_zero] at hq
      exact hq
    rw [tangentPlaneDist_def, ← hinner, dist_zero_left]
    simpa [hN_norm] using abs_real_inner_le_norm q N
  · let q₀ : ℝ³ := ⟪σ p, N⟫ • N
    have hq₀ : q₀ ∈ tangentPlane σ p := by
      change ⟪q₀ - σ p, N⟫ = 0
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hN_norm, one_pow,
        mul_one, sub_self]
    refine (Metric.infDist_le_dist_of_mem hq₀).trans_eq ?_
    rw [dist_zero_left, norm_smul, Real.norm_eq_abs, hN_norm, mul_one, tangentPlaneDist_def]

/-- A `C^2` regular surface parametrization `σ : ℝ² → ℝ³` is a **Tzitzeica surface** on `U` with
constant `c ≠ 0` and negative Gaussian curvature if `ContDiffOn ℝ 2 σ U` and, for all `p ∈ U`,
`normalCross σ p ≠ 0`, `gaussCurvature σ p < 0`, `tangentPlaneDist σ p ≠ 0`, and
`K(p) / d_T(p)^4 = c`. -/
def IsTzitzeicaSurfaceOn (σ : ℝ² → ℝ³) (U : Set ℝ²) (c : ℝ) : Prop :=
  c ≠ 0 ∧ ContDiffOn ℝ 2 σ U ∧ ∀ p ∈ U,
    ParametricSurface.normalCross σ p ≠ 0 ∧
    ParametricSurface.gaussCurvature σ p < 0 ∧
    tangentPlaneDist σ p ≠ 0 ∧
    ParametricSurface.gaussCurvature σ p / tangentPlaneDist σ p ^ 4 = c

theorem isTzitzeicaSurfaceOn_def (σ : ℝ² → ℝ³) (U : Set ℝ²) (c : ℝ) :
    IsTzitzeicaSurfaceOn σ U c ↔
      c ≠ 0 ∧ ContDiffOn ℝ 2 σ U ∧ ∀ p ∈ U,
        ParametricSurface.normalCross σ p ≠ 0 ∧
        ParametricSurface.gaussCurvature σ p < 0 ∧
        tangentPlaneDist σ p ≠ 0 ∧
        ParametricSurface.gaussCurvature σ p / tangentPlaneDist σ p ^ 4 = c := Iff.rfl

@[simp, grind =] theorem isTzitzeicaSurfaceOn_iff (σ : ℝ² → ℝ³) (U : Set ℝ²) (c : ℝ) :
    IsTzitzeicaSurfaceOn σ U c ↔
      c ≠ 0 ∧ ContDiffOn ℝ 2 σ U ∧ ∀ p ∈ U,
        ParametricSurface.normalCross σ p ≠ 0 ∧
        ParametricSurface.gaussCurvature σ p < 0 ∧
        ⟪σ p, ParametricSurface.unitNormal σ p⟫ ≠ 0 ∧
        ParametricSurface.gaussCurvature σ p /
          ⟪σ p, ParametricSurface.unitNormal σ p⟫ ^ 4 = c := Iff.rfl

private lemma mongeGraph_invariants_of_partials
    (g gx gy gxx gxy gyy : ℝ² → ℝ) {p : ℝ²}
    (hg : ∀ᶠ q in 𝓝 p, HasFDerivAt g (gx q • proj2CLM 0 + gy q • proj2CLM 1) q)
    (hgx : HasFDerivAt gx (gxx p • proj2CLM 0 + gxy p • proj2CLM 1) p)
    (hgy : HasFDerivAt gy (gxy p • proj2CLM 0 + gyy p • proj2CLM 1) p) :
    let σ : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 ![q 0, q 1, g q]
    ParametricSurface.normalCross σ p ≠ 0 ∧
    ParametricSurface.gaussCurvature σ p =
      (gxx p * gyy p - gxy p ^ 2) / ‖ParametricSurface.normalCross σ p‖ ^ 4 ∧
    tangentPlaneDist σ p =
      (g p - p 0 * gx p - p 1 * gy p) / ‖ParametricSurface.normalCross σ p‖ := by
  intro σ
  let e0 : ℝ³ := EuclideanSpace.single 0 1
  let e1 : ℝ³ := EuclideanSpace.single 1 1
  let e2 : ℝ³ := EuclideanSpace.single 2 1
  have hσ_eq : σ = fun q ↦ proj2CLM 0 q • e0 + proj2CLM 1 q • e1 + g q • e2 := by
    funext q
    ext k
    fin_cases k <;> simp [σ, e0, e1, e2, proj2CLM_apply]
  have hf_nhds : ∀ᶠ q in 𝓝 p, HasFDerivAt σ
      ((proj2CLM 0).smulRight e0 + (proj2CLM 1).smulRight e1 +
        (gx q • proj2CLM 0 + gy q • proj2CLM 1).smulRight e2) q := by
    filter_upwards [hg] with q hgq
    rw [hσ_eq]
    exact (((proj2CLM 0).hasFDerivAt.smul_const e0).fun_add
      ((proj2CLM 1).hasFDerivAt.smul_const e1)).fun_add (hgq.smul_const e2)
  have ht0_ev : (fun q ↦ ParametricSurface.paramTangent σ q 0) =ᶠ[𝓝 p]
      fun q ↦ e0 + gx q • e2 := by
    filter_upwards [hf_nhds] with q hfq
    rw [ParametricSurface.paramTangent_def, hfq.fderiv]
    ext k
    fin_cases k <;> simp [e0, e1, e2, proj2CLM_apply]
  have ht1_ev : (fun q ↦ ParametricSurface.paramTangent σ q 1) =ᶠ[𝓝 p]
      fun q ↦ e1 + gy q • e2 := by
    filter_upwards [hf_nhds] with q hfq
    rw [ParametricSurface.paramTangent_def, hfq.fderiv]
    ext k
    fin_cases k <;> simp [e0, e1, e2, proj2CLM_apply]
  have ht0 : ParametricSurface.paramTangent σ p 0 = WithLp.toLp 2 ![1, 0, gx p] := by
    rw [ht0_ev.eq_of_nhds]
    ext k
    fin_cases k <;> simp [e0, e2]
  have ht1 : ParametricSurface.paramTangent σ p 1 = WithLp.toLp 2 ![0, 1, gy p] := by
    rw [ht1_ev.eq_of_nhds]
    ext k
    fin_cases k <;> simp [e1, e2]
  have hnc : ParametricSurface.normalCross σ p = WithLp.toLp 2 ![-gx p, -gy p, 1] := by
    rw [ParametricSurface.normalCross_def, ht0, ht1, cross_toLp3]
    ext k
    fin_cases k <;> simp
  have hnc_ne : ParametricSurface.normalCross σ p ≠ 0 := by
    rw [hnc]
    exact monge_normalCross_ne_zero (gx p) (gy p)
  have hnorm_ne : ‖ParametricSurface.normalCross σ p‖ ≠ 0 := norm_ne_zero_iff.mpr hnc_ne
  have hun : ParametricSurface.unitNormal σ p =
      ‖ParametricSurface.normalCross σ p‖⁻¹ • WithLp.toLp 2 ![-gx p, -gy p, 1] := by
    rw [ParametricSurface.unitNormal_def, hnc]
  have hsd0 : HasFDerivAt (fun q ↦ e0 + gx q • e2)
      ((gxx p • proj2CLM 0 + gxy p • proj2CLM 1).smulRight e2) p := by
    simpa using (hasFDerivAt_const e0 p).fun_add (hgx.smul_const e2)
  have hsd1 : HasFDerivAt (fun q ↦ e1 + gy q • e2)
      ((gxy p • proj2CLM 0 + gyy p • proj2CLM 1).smulRight e2) p := by
    simpa using (hasFDerivAt_const e1 p).fun_add (hgy.smul_const e2)
  have hsd00 : ParametricSurface.paramSecondDeriv σ p 0 0 =
      WithLp.toLp 2 ![0, 0, gxx p] := by
    rw [ParametricSurface.paramSecondDeriv_def, ht0_ev.fderiv_eq, hsd0.fderiv]
    ext k
    fin_cases k <;> simp [e2, proj2CLM_apply]
  have hsd01 : ParametricSurface.paramSecondDeriv σ p 0 1 =
      WithLp.toLp 2 ![0, 0, gxy p] := by
    rw [ParametricSurface.paramSecondDeriv_def, ht1_ev.fderiv_eq, hsd1.fderiv]
    ext k
    fin_cases k <;> simp [e2, proj2CLM_apply]
  have hsd10 : ParametricSurface.paramSecondDeriv σ p 1 0 =
      WithLp.toLp 2 ![0, 0, gxy p] := by
    rw [ParametricSurface.paramSecondDeriv_def, ht0_ev.fderiv_eq, hsd0.fderiv]
    ext k
    fin_cases k <;> simp [e2, proj2CLM_apply]
  have hsd11 : ParametricSurface.paramSecondDeriv σ p 1 1 =
      WithLp.toLp 2 ![0, 0, gyy p] := by
    rw [ParametricSurface.paramSecondDeriv_def, ht1_ev.fderiv_eq, hsd1.fderiv]
    ext k
    fin_cases k <;> simp [e2, proj2CLM_apply]
  have hsff : ∀ i j : Fin 2, ParametricSurface.secondFundFormMat σ p i j =
      ‖ParametricSurface.normalCross σ p‖⁻¹ *
        (if i = 0 ∧ j = 0 then gxx p else if i = 1 ∧ j = 1 then gyy p else gxy p) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ParametricSurface.secondFundFormMat_apply, hun, real_inner_smul_right,
        hsd00, hsd01, hsd10, hsd11, inner_toLp3]
  have hK : ParametricSurface.gaussCurvature σ p =
      (gxx p * gyy p - gxy p ^ 2) / ‖ParametricSurface.normalCross σ p‖ ^ 4 := by
    rw [ParametricSurface.gaussCurvature_eq_det_div hnc_ne,
      ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, Matrix.det_fin_two]
    simp only [hsff, Fin.isValue, and_self, ↓reduceIte, zero_ne_one, and_false,
      one_ne_zero, and_true]
    field_simp [hnorm_ne]
  have hd : tangentPlaneDist σ p =
      (g p - p 0 * gx p - p 1 * gy p) / ‖ParametricSurface.normalCross σ p‖ := by
    rw [tangentPlaneDist_def, hun, real_inner_smul_right]
    have hσp : σ p = WithLp.toLp 2 ![p 0, p 1, g p] := rfl
    rw [hσp, inner_toLp3]
    field_simp [hnorm_ne]
    ring
  exact ⟨hnc_ne, hK, hd⟩

private lemma mongeGraph_isTzitzeicaSurfaceOn
    (g gx gy gxx gxy gyy : ℝ² → ℝ) {U : Set ℝ²} {c : ℝ}
    (hc : c ≠ 0) (hg_cd : ContDiffOn ℝ 2 g U)
    (hg : ∀ p ∈ U, ∀ᶠ q in 𝓝 p, HasFDerivAt g (gx q • proj2CLM 0 + gy q • proj2CLM 1) q)
    (hgx : ∀ p ∈ U, HasFDerivAt gx (gxx p • proj2CLM 0 + gxy p • proj2CLM 1) p)
    (hgy : ∀ p ∈ U, HasFDerivAt gy (gxy p • proj2CLM 0 + gyy p • proj2CLM 1) p)
    (hhess : ∀ p ∈ U, gxx p * gyy p - gxy p ^ 2 < 0)
    (hdist : ∀ p ∈ U, g p - p 0 * gx p - p 1 * gy p ≠ 0)
    (hratio : ∀ p ∈ U,
      (gxx p * gyy p - gxy p ^ 2) / (g p - p 0 * gx p - p 1 * gy p) ^ 4 = c) :
    IsTzitzeicaSurfaceOn (fun q ↦ WithLp.toLp 2 ![q 0, q 1, g q]) U c := by
  let σ : ℝ² → ℝ³ := fun q ↦ WithLp.toLp 2 ![q 0, q 1, g q]
  have hσ_cd : ContDiffOn ℝ 2 σ U := by
    let e0 : ℝ³ := EuclideanSpace.single 0 1
    let e1 : ℝ³ := EuclideanSpace.single 1 1
    let e2 : ℝ³ := EuclideanSpace.single 2 1
    have hσ_eq : σ = fun q ↦ proj2CLM 0 q • e0 + proj2CLM 1 q • e1 + g q • e2 := by
      funext q
      ext k
      fin_cases k <;> simp [σ, e0, e1, e2, proj2CLM_apply]
    rw [hσ_eq]
    exact (((proj2CLM 0).contDiff.contDiffOn.smul contDiffOn_const).add
      ((proj2CLM 1).contDiff.contDiffOn.smul contDiffOn_const)).add
      (hg_cd.smul contDiffOn_const)
  refine ⟨hc, hσ_cd, fun p hp ↦ ?_⟩
  obtain ⟨hnc_ne, hK, hd⟩ :=
    mongeGraph_invariants_of_partials g gx gy gxx gxy gyy (hg p hp) (hgx p hp) (hgy p hp)
  have hnorm_pos : 0 < ‖ParametricSurface.normalCross σ p‖ := norm_pos_iff.mpr hnc_ne
  have hnorm_ne : ‖ParametricSurface.normalCross σ p‖ ≠ 0 := hnorm_pos.ne'
  have hK_neg : ParametricSurface.gaussCurvature σ p < 0 := by
    rw [hK]
    exact div_neg_of_neg_of_pos (hhess p hp) (pow_pos hnorm_pos 4)
  have hd_ne : tangentPlaneDist σ p ≠ 0 := by
    rw [hd]
    exact div_ne_zero (hdist p hp) hnorm_ne
  have hrat : ParametricSurface.gaussCurvature σ p / tangentPlaneDist σ p ^ 4 = c := by
    rw [hK, hd]
    have hcalc : ((gxx p * gyy p - gxy p ^ 2) / ‖ParametricSurface.normalCross σ p‖ ^ 4) /
        ((g p - p 0 * gx p - p 1 * gy p) / ‖ParametricSurface.normalCross σ p‖) ^ 4 =
        (gxx p * gyy p - gxy p ^ 2) / (g p - p 0 * gx p - p 1 * gy p) ^ 4 := by
      field_simp [hnorm_ne, hdist p hp]
    rw [hcalc, hratio p hp]
  exact ⟨hnc_ne, hK_neg, hd_ne, hrat⟩

private lemma hasFDerivAt_inv_combo {f : ℝ² → ℝ} {fx fy : ℝ} {p : ℝ²}
    (hf : HasFDerivAt f (fx • proj2CLM 0 + fy • proj2CLM 1) p) (hne : f p ≠ 0) :
    HasFDerivAt (fun q ↦ (f q)⁻¹)
      ((-fx / f p ^ 2) • proj2CLM 0 + (-fy / f p ^ 2) • proj2CLM 1) p := by
  have hinv := (hasDerivAt_inv hne).comp_hasFDerivAt p hf
  have hL : -(f p ^ 2)⁻¹ • (fx • proj2CLM 0 + fy • proj2CLM 1) =
      (-fx / f p ^ 2) • proj2CLM 0 + (-fy / f p ^ 2) • proj2CLM 1 := by
    ext v
    simp
    field_simp [hne]
  exact hL ▸ hinv

private lemma hasFDerivAt_div_combo {f g : ℝ² → ℝ} {fx fy gx gy : ℝ} {p : ℝ²}
    (hf : HasFDerivAt f (fx • proj2CLM 0 + fy • proj2CLM 1) p)
    (hg : HasFDerivAt g (gx • proj2CLM 0 + gy • proj2CLM 1) p) (hne : g p ≠ 0) :
    HasFDerivAt (fun q ↦ f q / g q)
      (((fx * g p - f p * gx) / g p ^ 2) • proj2CLM 0 +
        ((fy * g p - f p * gy) / g p ^ 2) • proj2CLM 1) p := by
  have hdiv := hf.mul ((hasDerivAt_inv hne).comp_hasFDerivAt p hg)
  have hfn : (fun q ↦ f q * ((fun y ↦ y⁻¹) ∘ g) q) = (fun q ↦ f q / g q) := by
    funext q
    exact (div_eq_mul_inv (f q) (g q)).symm
  have hL : f p • (-(g p ^ 2)⁻¹ • (gx • proj2CLM 0 + gy • proj2CLM 1)) +
      ((fun y ↦ y⁻¹) ∘ g) p • (fx • proj2CLM 0 + fy • proj2CLM 1) =
      ((fx * g p - f p * gx) / g p ^ 2) • proj2CLM 0 +
        ((fy * g p - f p * gy) / g p ^ 2) • proj2CLM 1 := by
    ext v
    simp
    field_simp [hne]
    ring
  rw [← hfn, ← hL]
  exact hdiv

end MongeSurfaceGeometry

/-! ### 2. Tzitzeica Surfaces `S̃ : z (x^2 + y^2) = 1` and `M : y z = 1 - 4 x^2` -/

section ConcreteTzitzeicaSurfaces

/-- Monge parametrization `(x, y) ↦ (x, y, (x^2 + y^2)⁻¹)` of the Tzitzeica surface
`S̃ : z (x^2 + y^2) = 1`. -/
noncomputable def surfaceStildeParam (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2)⁻¹]

theorem surfaceStildeParam_def (p : ℝ²) :
    surfaceStildeParam p = WithLp.toLp 2 ![p 0, p 1, (p 0 ^ 2 + p 1 ^ 2)⁻¹] := rfl

private lemma surfaceStilde_partials {p : ℝ²} (hp : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    (∀ᶠ q in 𝓝 p, HasFDerivAt (fun x : ℝ² ↦ (x 0 ^ 2 + x 1 ^ 2)⁻¹)
      ((-2 * q 0 / (q 0 ^ 2 + q 1 ^ 2) ^ 2) • proj2CLM 0 +
        (-2 * q 1 / (q 0 ^ 2 + q 1 ^ 2) ^ 2) • proj2CLM 1) q) ∧
    HasFDerivAt (fun x : ℝ² ↦ -2 * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2)
      (((6 * p 0 ^ 2 - 2 * p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • proj2CLM 0 +
        (8 * p 0 * p 1 / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • proj2CLM 1) p ∧
    HasFDerivAt (fun x : ℝ² ↦ -2 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2)
      ((8 * p 0 * p 1 / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • proj2CLM 0 +
        ((6 * p 1 ^ 2 - 2 * p 0 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • proj2CLM 1) p := by
  let P0 := proj2CLM 0
  let P1 := proj2CLM 1
  let r2 : ℝ² → ℝ := fun q ↦ q 0 ^ 2 + q 1 ^ 2
  have hr2_eq : r2 = fun q ↦ P0 q * P0 q + P1 q * P1 q := by
    funext q
    simp [r2, P0, P1, sq, proj2CLM_apply]
  have hr2_fd : ∀ q : ℝ², HasFDerivAt r2 ((2 * q 0) • P0 + (2 * q 1) • P1) q := fun q ↦ by
    rw [hr2_eq]
    have h0 : HasFDerivAt (fun x ↦ P0 x * P0 x) ((2 * q 0) • P0) q := by
      have hL : P0 q • P0 + P0 q • P0 = (2 * q 0) • P0 := by
        ext v; simp [P0, proj2CLM_apply]; ring
      exact hL ▸ (P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))
    have h1 : HasFDerivAt (fun x ↦ P1 x * P1 x) ((2 * q 1) • P1) q := by
      have hL : P1 q • P1 + P1 q • P1 = (2 * q 1) • P1 := by
        ext v; simp [P1, proj2CLM_apply]; ring
      exact hL ▸ (P1.hasFDerivAt (x := q)).mul (P1.hasFDerivAt (x := q))
    exact h0.add h1
  have hr2_cont : Continuous r2 := continuous_iff_continuousAt.mpr fun q ↦ (hr2_fd q).continuousAt
  have hnhds : ∀ᶠ q in 𝓝 p, r2 q ≠ 0 := hr2_cont.continuousAt.eventually_ne hp
  have hg_ev : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x : ℝ² ↦ (x 0 ^ 2 + x 1 ^ 2)⁻¹)
      ((-2 * q 0 / (q 0 ^ 2 + q 1 ^ 2) ^ 2) • P0 +
        (-2 * q 1 / (q 0 ^ 2 + q 1 ^ 2) ^ 2) • P1) q := by
    filter_upwards [hnhds] with q hq
    simpa [r2, neg_div] using hasFDerivAt_inv_combo (hr2_fd q) hq
  have hden_fd : HasFDerivAt (fun q ↦ r2 q ^ 2)
      ((4 * p 0 * r2 p) • P0 + (4 * p 1 * r2 p) • P1) p := by
    have hsq : (fun q ↦ r2 q ^ 2) = fun q ↦ r2 q * r2 q := by funext q; ring
    have hL : r2 p • ((2 * p 0) • P0 + (2 * p 1) • P1) +
        r2 p • ((2 * p 0) • P0 + (2 * p 1) • P1) =
        (4 * p 0 * r2 p) • P0 + (4 * p 1 * r2 p) • P1 := by
      ext v; simp [P0, P1]; ring
    rw [hsq, ← hL]
    exact (hr2_fd p).mul (hr2_fd p)
  have hden_ne : r2 p ^ 2 ≠ 0 := pow_ne_zero 2 hp
  set D := r2 p
  have hD : D ≠ 0 := hp
  have hgx_fd : HasFDerivAt (fun x : ℝ² ↦ -2 * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2)
      (((6 * p 0 ^ 2 - 2 * p 1 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • P0 +
        (8 * p 0 * p 1 / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • P1) p := by
    have hnum : HasFDerivAt (fun q ↦ -2 * P0 q) ((-2 : ℝ) • P0 + (0 : ℝ) • P1) p := by
      simpa using (P0.hasFDerivAt (x := p)).const_mul (-2)
    have hc1 : (-2 * D ^ 2 - -2 * P0 p * (4 * p 0 * D)) / (D ^ 2) ^ 2 =
        (6 * p 0 ^ 2 - 2 * p 1 ^ 2) / D ^ 3 := by
      have hP0 : P0 p = p 0 := rfl
      rw [hP0]; field_simp [hD]; dsimp [D, r2]; ring
    have hc2 : (0 * D ^ 2 - -2 * P0 p * (4 * p 1 * D)) / (D ^ 2) ^ 2 =
        8 * p 0 * p 1 / D ^ 3 := by
      have hP0 : P0 p = p 0 := rfl
      rw [hP0]; field_simp [hD]; ring
    have hres := hasFDerivAt_div_combo hnum hden_fd hden_ne
    change HasFDerivAt (fun x : ℝ² ↦ -2 * x 0 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) _ p at hres
    rwa [hc1, hc2] at hres
  have hgy_fd : HasFDerivAt (fun x : ℝ² ↦ -2 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2)
      ((8 * p 0 * p 1 / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • P0 +
        ((6 * p 1 ^ 2 - 2 * p 0 ^ 2) / (p 0 ^ 2 + p 1 ^ 2) ^ 3) • P1) p := by
    have hnum : HasFDerivAt (fun q ↦ -2 * P1 q) ((0 : ℝ) • P0 + (-2 : ℝ) • P1) p := by
      simpa using (P1.hasFDerivAt (x := p)).const_mul (-2)
    have hc1 : (0 * D ^ 2 - -2 * P1 p * (4 * p 0 * D)) / (D ^ 2) ^ 2 =
        8 * p 0 * p 1 / D ^ 3 := by
      have hP1 : P1 p = p 1 := rfl
      rw [hP1]; field_simp [hD]; ring
    have hc2 : (-2 * D ^ 2 - -2 * P1 p * (4 * p 1 * D)) / (D ^ 2) ^ 2 =
        (6 * p 1 ^ 2 - 2 * p 0 ^ 2) / D ^ 3 := by
      have hP1 : P1 p = p 1 := rfl
      rw [hP1]; field_simp [hD]; dsimp [D, r2]; ring
    have hres := hasFDerivAt_div_combo hnum hden_fd hden_ne
    change HasFDerivAt (fun x : ℝ² ↦ -2 * x 1 / (x 0 ^ 2 + x 1 ^ 2) ^ 2) _ p at hres
    rwa [hc1, hc2] at hres
  exact ⟨hg_ev, hgx_fd, hgy_fd⟩

/-- For `p 0 ^ 2 + p 1 ^ 2 ≠ 0`, the surface `S̃ : z (x^2 + y^2) = 1` (`surfaceStildeParam`)
has strictly negative Gaussian curvature. -/
theorem gaussCurvature_surfaceStildeParam_neg (p : ℝ²) (hp : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    ParametricSurface.gaussCurvature surfaceStildeParam p < 0 := by
  obtain ⟨hg_ev, hgx_fd, hgy_fd⟩ := surfaceStilde_partials hp
  obtain ⟨hnc_ne, hK, _⟩ := mongeGraph_invariants_of_partials
    (fun q ↦ (q 0 ^ 2 + q 1 ^ 2)⁻¹)
    (fun q ↦ -2 * q 0 / (q 0 ^ 2 + q 1 ^ 2) ^ 2)
    (fun q ↦ -2 * q 1 / (q 0 ^ 2 + q 1 ^ 2) ^ 2)
    (fun q ↦ (6 * q 0 ^ 2 - 2 * q 1 ^ 2) / (q 0 ^ 2 + q 1 ^ 2) ^ 3)
    (fun q ↦ 8 * q 0 * q 1 / (q 0 ^ 2 + q 1 ^ 2) ^ 3)
    (fun q ↦ (6 * q 1 ^ 2 - 2 * q 0 ^ 2) / (q 0 ^ 2 + q 1 ^ 2) ^ 3)
    hg_ev hgx_fd hgy_fd
  have hnorm_pos : 0 < ‖ParametricSurface.normalCross surfaceStildeParam p‖ :=
    norm_pos_iff.mpr hnc_ne
  change ParametricSurface.gaussCurvature
    (fun q : ℝ² ↦ WithLp.toLp 2 ![q 0, q 1, (q 0 ^ 2 + q 1 ^ 2)⁻¹]) p < 0
  rw [hK]
  set r2 := p 0 ^ 2 + p 1 ^ 2
  have hr2_ne : r2 ≠ 0 := hp
  have hr2_pos : 0 < r2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
  have hnum : ((6 * p 0 ^ 2 - 2 * p 1 ^ 2) / r2 ^ 3) * ((6 * p 1 ^ 2 - 2 * p 0 ^ 2) / r2 ^ 3) -
      (8 * p 0 * p 1 / r2 ^ 3) ^ 2 = -12 / r2 ^ 4 := by
    field_simp [hr2_ne]
    dsimp [r2]
    ring
  rw [hnum]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) (pow_pos hr2_pos 4))
    (pow_pos hnorm_pos 4)

/-- `surfaceStildeParam` is a Tzitzeica surface on `{p | p 0 ^ 2 + p 1 ^ 2 ≠ 0}` with Tzitzeica
constant `-4 / 27`. -/
theorem isTzitzeicaSurfaceOn_surfaceStildeParam :
    IsTzitzeicaSurfaceOn surfaceStildeParam {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 ≠ 0} (-4 / 27) := by
  have hg_cd : ContDiffOn ℝ 2 (fun q : ℝ² ↦ (q 0 ^ 2 + q 1 ^ 2)⁻¹)
      {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 ≠ 0} :=
    (((proj2CLM 0).contDiff.contDiffOn.pow 2).add
      ((proj2CLM 1).contDiff.contDiffOn.pow 2)).inv (fun _ hp ↦ hp)
  refine mongeGraph_isTzitzeicaSurfaceOn
    (fun q ↦ (q 0 ^ 2 + q 1 ^ 2)⁻¹)
    (fun q ↦ -2 * q 0 / (q 0 ^ 2 + q 1 ^ 2) ^ 2)
    (fun q ↦ -2 * q 1 / (q 0 ^ 2 + q 1 ^ 2) ^ 2)
    (fun q ↦ (6 * q 0 ^ 2 - 2 * q 1 ^ 2) / (q 0 ^ 2 + q 1 ^ 2) ^ 3)
    (fun q ↦ 8 * q 0 * q 1 / (q 0 ^ 2 + q 1 ^ 2) ^ 3)
    (fun q ↦ (6 * q 1 ^ 2 - 2 * q 0 ^ 2) / (q 0 ^ 2 + q 1 ^ 2) ^ 3)
    (by norm_num) hg_cd
    (fun p hp ↦ (surfaceStilde_partials hp).1)
    (fun p hp ↦ (surfaceStilde_partials hp).2.1)
    (fun p hp ↦ (surfaceStilde_partials hp).2.2)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · set r2 := p 0 ^ 2 + p 1 ^ 2
    have hr2_ne : r2 ≠ 0 := hp
    have hr2_pos : 0 < r2 := lt_of_le_of_ne (by positivity) (Ne.symm hp)
    have hnum : ((6 * p 0 ^ 2 - 2 * p 1 ^ 2) / r2 ^ 3) *
        ((6 * p 1 ^ 2 - 2 * p 0 ^ 2) / r2 ^ 3) - (8 * p 0 * p 1 / r2 ^ 3) ^ 2 =
        -12 / r2 ^ 4 := by
      field_simp [hr2_ne]; dsimp [r2]; ring
    rw [hnum]
    exact div_neg_of_neg_of_pos (by norm_num) (pow_pos hr2_pos 4)
  · set r2 := p 0 ^ 2 + p 1 ^ 2
    have hr2_ne : r2 ≠ 0 := hp
    have hval : r2⁻¹ - p 0 * (-2 * p 0 / r2 ^ 2) - p 1 * (-2 * p 1 / r2 ^ 2) = 3 / r2 := by
      field_simp [hr2_ne]; dsimp [r2]; ring
    rw [hval]
    exact div_ne_zero (by norm_num) hp
  · set r2 := p 0 ^ 2 + p 1 ^ 2
    have hr2_ne : r2 ≠ 0 := hp
    have hnum : ((6 * p 0 ^ 2 - 2 * p 1 ^ 2) / r2 ^ 3) *
        ((6 * p 1 ^ 2 - 2 * p 0 ^ 2) / r2 ^ 3) - (8 * p 0 * p 1 / r2 ^ 3) ^ 2 =
        -12 / r2 ^ 4 := by
      field_simp [hr2_ne]; dsimp [r2]; ring
    have hval : r2⁻¹ - p 0 * (-2 * p 0 / r2 ^ 2) - p 1 * (-2 * p 1 / r2 ^ 2) = 3 / r2 := by
      field_simp [hr2_ne]; dsimp [r2]; ring
    rw [hnum, hval]
    field_simp [hr2_ne]
    ring

/-- Monge parametrization `(x, y) ↦ (x, y, (1 - 4 x^2) / y)` of the Tzitzeica surface
`M : y z = 1 - 4 x^2`. -/
noncomputable def surfaceMParam (p : ℝ²) : ℝ³ :=
  WithLp.toLp 2 ![p 0, p 1, (1 - 4 * p 0 ^ 2) / p 1]

theorem surfaceMParam_def (p : ℝ²) :
    surfaceMParam p = WithLp.toLp 2 ![p 0, p 1, (1 - 4 * p 0 ^ 2) / p 1] := rfl

private lemma surfaceM_partials {p : ℝ²} (hp : p 1 ≠ 0) :
    (∀ᶠ q in 𝓝 p, HasFDerivAt (fun x : ℝ² ↦ (1 - 4 * x 0 ^ 2) / x 1)
      ((-8 * q 0 / q 1) • proj2CLM 0 + ((4 * q 0 ^ 2 - 1) / q 1 ^ 2) • proj2CLM 1) q) ∧
    HasFDerivAt (fun x : ℝ² ↦ -8 * x 0 / x 1)
      ((-8 / p 1) • proj2CLM 0 + (8 * p 0 / p 1 ^ 2) • proj2CLM 1) p ∧
    HasFDerivAt (fun x : ℝ² ↦ (4 * x 0 ^ 2 - 1) / x 1 ^ 2)
      ((8 * p 0 / p 1 ^ 2) • proj2CLM 0 + (2 * (1 - 4 * p 0 ^ 2) / p 1 ^ 3) • proj2CLM 1) p := by
  let P0 := proj2CLM 0
  let P1 := proj2CLM 1
  have hnum_fd : ∀ q : ℝ², HasFDerivAt (fun x : ℝ² ↦ 1 - 4 * x 0 ^ 2)
      ((-8 * q 0) • P0 + (0 : ℝ) • P1) q := fun q ↦ by
    have hfun : (fun x : ℝ² ↦ 1 - 4 * x 0 ^ 2) = fun x ↦ 1 - 4 * (P0 x * P0 x) := by
      funext x; simp [P0, sq, proj2CLM_apply]
    have hsq : HasFDerivAt (fun x ↦ P0 x * P0 x) ((2 * q 0) • P0) q := by
      have hL : P0 q • P0 + P0 q • P0 = (2 * q 0) • P0 := by
        ext v; simp [P0, proj2CLM_apply]; ring
      exact hL ▸ (P0.hasFDerivAt (x := q)).mul (P0.hasFDerivAt (x := q))
    have hL : (0 : ℝ² →L[ℝ] ℝ) - (4 : ℝ) • ((2 * q 0) • P0) =
        (-8 * q 0) • P0 + (0 : ℝ) • P1 := by
      ext v; simp [P0, P1, proj2CLM_apply]; ring
    rw [hfun, ← hL]
    exact (hasFDerivAt_const 1 q).sub (hsq.const_mul 4)
  have hden_fd : ∀ q : ℝ², HasFDerivAt P1 ((0 : ℝ) • P0 + (1 : ℝ) • P1) q := fun q ↦ by
    simpa using P1.hasFDerivAt (x := q)
  have hnhds : ∀ᶠ q in 𝓝 p, q 1 ≠ 0 :=
    (P1.continuous.continuousAt.eventually_ne hp)
  have hg_ev : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun x : ℝ² ↦ (1 - 4 * x 0 ^ 2) / x 1)
      ((-8 * q 0 / q 1) • P0 + ((4 * q 0 ^ 2 - 1) / q 1 ^ 2) • P1) q := by
    filter_upwards [hnhds] with q hq
    have hc1 : (-8 * q 0 * P1 q - (1 - 4 * q 0 ^ 2) * 0) / P1 q ^ 2 = -8 * q 0 / q 1 := by
      have hP1 : P1 q = q 1 := rfl
      rw [hP1]; field_simp [hq]; ring
    have hc2 : (0 * P1 q - (1 - 4 * q 0 ^ 2) * 1) / P1 q ^ 2 = (4 * q 0 ^ 2 - 1) / q 1 ^ 2 := by
      have hP1 : P1 q = q 1 := rfl
      rw [hP1]; field_simp [hq]; ring
    have hres := hasFDerivAt_div_combo (hnum_fd q) (hden_fd q) hq
    change HasFDerivAt (fun x : ℝ² ↦ (1 - 4 * x 0 ^ 2) / x 1) _ q at hres
    rwa [hc1, hc2] at hres
  have hgx_fd : HasFDerivAt (fun x : ℝ² ↦ -8 * x 0 / x 1)
      ((-8 / p 1) • P0 + (8 * p 0 / p 1 ^ 2) • P1) p := by
    have hn0 : HasFDerivAt (fun q ↦ -8 * P0 q) ((-8 : ℝ) • P0 + (0 : ℝ) • P1) p := by
      simpa using (P0.hasFDerivAt (x := p)).const_mul (-8)
    have hc1 : (-8 * P1 p - -8 * P0 p * 0) / P1 p ^ 2 = -8 / p 1 := by
      have hP1 : P1 p = p 1 := rfl
      rw [hP1]; field_simp [hp]; ring
    have hc2 : (0 * P1 p - -8 * P0 p * 1) / P1 p ^ 2 = 8 * p 0 / p 1 ^ 2 := by
      have hP0 : P0 p = p 0 := rfl
      have hP1 : P1 p = p 1 := rfl
      rw [hP0, hP1]; field_simp [hp]; ring
    have hres := hasFDerivAt_div_combo hn0 (hden_fd p) hp
    change HasFDerivAt (fun x : ℝ² ↦ -8 * x 0 / x 1) _ p at hres
    rwa [hc1, hc2] at hres
  have hgy_fd : HasFDerivAt (fun x : ℝ² ↦ (4 * x 0 ^ 2 - 1) / x 1 ^ 2)
      ((8 * p 0 / p 1 ^ 2) • P0 + (2 * (1 - 4 * p 0 ^ 2) / p 1 ^ 3) • P1) p := by
    have hn0 : HasFDerivAt (fun x : ℝ² ↦ 4 * x 0 ^ 2 - 1)
        ((8 * p 0) • P0 + (0 : ℝ) • P1) p := by
      have hfun : (fun x : ℝ² ↦ 4 * x 0 ^ 2 - 1) = fun x ↦ -(1 - 4 * x 0 ^ 2) := by
        funext x; ring
      have hL : -((-8 * p 0) • P0 + (0 : ℝ) • P1) = (8 * p 0) • P0 + (0 : ℝ) • P1 := by
        ext v; simp [P0, P1, proj2CLM_apply]
      rw [hfun, ← hL]
      exact (hnum_fd p).neg
    have hd0 : HasFDerivAt (fun x : ℝ² ↦ P1 x ^ 2) ((0 : ℝ) • P0 + (2 * p 1) • P1) p := by
      have hsq : (fun x : ℝ² ↦ P1 x ^ 2) = fun x ↦ P1 x * P1 x := by funext x; ring
      have hL : P1 p • P1 + P1 p • P1 = (0 : ℝ) • P0 + (2 * p 1) • P1 := by
        ext v; simp [P0, P1, proj2CLM_apply]; ring
      rw [hsq, ← hL]
      exact (P1.hasFDerivAt (x := p)).mul (P1.hasFDerivAt (x := p))
    have hc1 : (8 * p 0 * P1 p ^ 2 - (4 * p 0 ^ 2 - 1) * 0) / (P1 p ^ 2) ^ 2 =
        8 * p 0 / p 1 ^ 2 := by
      have hP1 : P1 p = p 1 := rfl
      rw [hP1]; field_simp [hp]; ring
    have hc2 : (0 * P1 p ^ 2 - (4 * p 0 ^ 2 - 1) * (2 * p 1)) / (P1 p ^ 2) ^ 2 =
        2 * (1 - 4 * p 0 ^ 2) / p 1 ^ 3 := by
      have hP1 : P1 p = p 1 := rfl
      rw [hP1]; field_simp [hp]; ring
    have hres := hasFDerivAt_div_combo hn0 hd0 (pow_ne_zero 2 hp)
    change HasFDerivAt (fun x : ℝ² ↦ (4 * x 0 ^ 2 - 1) / x 1 ^ 2) _ p at hres
    rwa [hc1, hc2] at hres
  exact ⟨hg_ev, hgx_fd, hgy_fd⟩

/-- For `p 1 ≠ 0`, the surface `M : y z = 1 - 4 x^2` (`surfaceMParam`) has strictly negative
Gaussian curvature. -/
theorem gaussCurvature_surfaceMParam_neg (p : ℝ²) (hp : p 1 ≠ 0) :
    ParametricSurface.gaussCurvature surfaceMParam p < 0 := by
  obtain ⟨hg_ev, hgx_fd, hgy_fd⟩ := surfaceM_partials hp
  obtain ⟨hnc_ne, hK, _⟩ := mongeGraph_invariants_of_partials
    (fun q ↦ (1 - 4 * q 0 ^ 2) / q 1)
    (fun q ↦ -8 * q 0 / q 1)
    (fun q ↦ (4 * q 0 ^ 2 - 1) / q 1 ^ 2)
    (fun q ↦ -8 / q 1)
    (fun q ↦ 8 * q 0 / q 1 ^ 2)
    (fun q ↦ 2 * (1 - 4 * q 0 ^ 2) / q 1 ^ 3)
    hg_ev hgx_fd hgy_fd
  have hnorm_pos : 0 < ‖ParametricSurface.normalCross surfaceMParam p‖ :=
    norm_pos_iff.mpr hnc_ne
  change ParametricSurface.gaussCurvature
    (fun q : ℝ² ↦ WithLp.toLp 2 ![q 0, q 1, (1 - 4 * q 0 ^ 2) / q 1]) p < 0
  rw [hK]
  have hnum : (-8 / p 1) * (2 * (1 - 4 * p 0 ^ 2) / p 1 ^ 3) - (8 * p 0 / p 1 ^ 2) ^ 2 =
      -16 / p 1 ^ 4 := by
    field_simp [hp]
    ring
  have hp4 : 0 < p 1 ^ 4 := by
    rw [show p 1 ^ 4 = (p 1 ^ 2) ^ 2 by ring]
    exact sq_pos_of_ne_zero (pow_ne_zero 2 hp)
  rw [hnum]
  exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (by norm_num) hp4) (pow_pos hnorm_pos 4)

/-- `surfaceMParam` is a Tzitzeica surface on `{p | p 1 ≠ 0}` with Tzitzeica constant `-1`. -/
theorem isTzitzeicaSurfaceOn_surfaceMParam :
    IsTzitzeicaSurfaceOn surfaceMParam {p : ℝ² | p 1 ≠ 0} (-1) := by
  have hg_cd : ContDiffOn ℝ 2 (fun q : ℝ² ↦ (1 - 4 * q 0 ^ 2) / q 1) {p : ℝ² | p 1 ≠ 0} :=
    (contDiffOn_const.sub (contDiffOn_const.mul ((proj2CLM 0).contDiff.contDiffOn.pow 2))).div
      (proj2CLM 1).contDiff.contDiffOn (fun _ hp ↦ hp)
  refine mongeGraph_isTzitzeicaSurfaceOn
    (fun q ↦ (1 - 4 * q 0 ^ 2) / q 1)
    (fun q ↦ -8 * q 0 / q 1)
    (fun q ↦ (4 * q 0 ^ 2 - 1) / q 1 ^ 2)
    (fun q ↦ -8 / q 1)
    (fun q ↦ 8 * q 0 / q 1 ^ 2)
    (fun q ↦ 2 * (1 - 4 * q 0 ^ 2) / q 1 ^ 3)
    (by norm_num) hg_cd
    (fun p hp ↦ (surfaceM_partials hp).1)
    (fun p hp ↦ (surfaceM_partials hp).2.1)
    (fun p hp ↦ (surfaceM_partials hp).2.2)
    (fun p hp ↦ ?_) (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · have hp1 : p 1 ≠ 0 := hp
    have hnum : (-8 / p 1) * (2 * (1 - 4 * p 0 ^ 2) / p 1 ^ 3) - (8 * p 0 / p 1 ^ 2) ^ 2 =
        -16 / p 1 ^ 4 := by
      field_simp [hp1]; ring
    have hp4 : 0 < p 1 ^ 4 := by
      rw [show p 1 ^ 4 = (p 1 ^ 2) ^ 2 by ring]
      exact sq_pos_of_ne_zero (pow_ne_zero 2 hp1)
    rw [hnum]
    exact div_neg_of_neg_of_pos (by norm_num) hp4
  · have hp1 : p 1 ≠ 0 := hp
    have hval : (1 - 4 * p 0 ^ 2) / p 1 - p 0 * (-8 * p 0 / p 1) -
        p 1 * ((4 * p 0 ^ 2 - 1) / p 1 ^ 2) = 2 / p 1 := by
      field_simp [hp1]; ring
    rw [hval]
    exact div_ne_zero (by norm_num) hp1
  · have hp1 : p 1 ≠ 0 := hp
    have hnum : (-8 / p 1) * (2 * (1 - 4 * p 0 ^ 2) / p 1 ^ 3) - (8 * p 0 / p 1 ^ 2) ^ 2 =
        -16 / p 1 ^ 4 := by
      field_simp [hp1]; ring
    have hval : (1 - 4 * p 0 ^ 2) / p 1 - p 0 * (-8 * p 0 / p 1) -
        p 1 * ((4 * p 0 ^ 2 - 1) / p 1 ^ 2) = 2 / p 1 := by
      field_simp [hp1]; ring
    rw [hnum, hval]
    field_simp [hp1]
    ring

/-- Euclidean gradient of the level function `p ↦ p 2 * (p 0 ^ 2 + p 1 ^ 2) - 1` defining
`S̃ : z (x^2 + y^2) = 1`. -/
theorem hasGradientAt_surfaceStildeLevel (p : ℝ³) :
    HasGradientAt (fun q : ℝ³ ↦ q 2 * (q 0 ^ 2 + q 1 ^ 2) - 1)
      (WithLp.toLp 2 ![2 * p 0 * p 2, 2 * p 1 * p 2, p 0 ^ 2 + p 1 ^ 2]) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let P0 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0
  let P1 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1
  let P2 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2
  have hfun : (fun q : ℝ³ ↦ q 2 * (q 0 ^ 2 + q 1 ^ 2) - 1) =
      fun q ↦ P2 q * (P0 q * P0 q + P1 q * P1 q) - 1 := by
    funext q; simp [P0, P1, P2, sq]
  have h0sq : HasFDerivAt (fun q : ℝ³ ↦ P0 q * P0 q) ((2 * p 0) • P0) p := by
    have hL : P0 p • P0 + P0 p • P0 = (2 * p 0) • P0 := by ext v; simp [P0]; ring
    exact hL ▸ (P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))
  have h1sq : HasFDerivAt (fun q : ℝ³ ↦ P1 q * P1 q) ((2 * p 1) • P1) p := by
    have hL : P1 p • P1 + P1 p • P1 = (2 * p 1) • P1 := by ext v; simp [P1]; ring
    exact hL ▸ (P1.hasFDerivAt (x := p)).mul (P1.hasFDerivAt (x := p))
  have hfd := ((P2.hasFDerivAt (x := p)).mul (h0sq.add h1sq)).sub (hasFDerivAt_const (1 : ℝ) p)
  have hL : P2 p • ((2 * p 0) • P0 + (2 * p 1) • P1) + (P0 p * P0 p + P1 p * P1 p) • P2 - 0 =
      InnerProductSpace.toDual ℝ ℝ³
        (WithLp.toLp 2 ![2 * p 0 * p 2, 2 * p 1 * p 2, p 0 ^ 2 + p 1 ^ 2]) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply]
    have hv : v = WithLp.toLp 2 ![v 0, v 1, v 2] := by
      ext i; fin_cases i <;> rfl
    conv_rhs => rw [hv, inner_toLp3]
    simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, P0, P1, P2,
      PiLp.proj_apply]
    ring
  rw [hfun, ← hL]
  exact hfd

/-- Euclidean gradient of the level function `p ↦ p 1 * p 2 + 4 * p 0 ^ 2 - 1` defining
`M : y z = 1 - 4 x^2`. -/
theorem hasGradientAt_surfaceMLevel (p : ℝ³) :
    HasGradientAt (fun q : ℝ³ ↦ q 1 * q 2 + 4 * q 0 ^ 2 - 1)
      (WithLp.toLp 2 ![8 * p 0, p 2, p 1]) p := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let P0 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 0
  let P1 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 1
  let P2 : ℝ³ →L[ℝ] ℝ := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) 2
  have hfun : (fun q : ℝ³ ↦ q 1 * q 2 + 4 * q 0 ^ 2 - 1) =
      fun q ↦ P1 q * P2 q + 4 * (P0 q * P0 q) - 1 := by
    funext q; simp [P0, P1, P2, sq]
  have h0sq : HasFDerivAt (fun q : ℝ³ ↦ P0 q * P0 q) ((2 * p 0) • P0) p := by
    have hL : P0 p • P0 + P0 p • P0 = (2 * p 0) • P0 := by ext v; simp [P0]; ring
    exact hL ▸ (P0.hasFDerivAt (x := p)).mul (P0.hasFDerivAt (x := p))
  have hfd := (((P1.hasFDerivAt (x := p)).mul (P2.hasFDerivAt (x := p))).add
    (h0sq.const_mul 4)).sub (hasFDerivAt_const (1 : ℝ) p)
  have hL : P1 p • P2 + P2 p • P1 + (4 : ℝ) • ((2 * p 0) • P0) - 0 =
      InnerProductSpace.toDual ℝ ℝ³ (WithLp.toLp 2 ![8 * p 0, p 2, p 1]) := by
    ext v
    rw [InnerProductSpace.toDual_apply_apply]
    have hv : v = WithLp.toLp 2 ![v 0, v 1, v 2] := by
      ext i; fin_cases i <;> rfl
    conv_rhs => rw [hv, inner_toLp3]
    simp only [sub_apply, add_apply, smul_apply, zero_apply, smul_eq_mul, P0, P1, P2,
      PiLp.proj_apply]
    ring
  rw [hfun, ← hL]
  exact hfd

/-- Continuous linear map `(x, y, z) ↦ (2 x, (y + z) / 2, (y - z) / 2)` on `ℝ³`. -/
noncomputable def hyperboloidToCLM : ℝ³ →L[ℝ] ℝ³ :=
  let P := fun i : Fin 3 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  ((2 : ℝ) • P 0).smulRight (EuclideanSpace.single 0 1) +
    (((1 / 2 : ℝ) • P 1 + (1 / 2 : ℝ) • P 2)).smulRight (EuclideanSpace.single 1 1) +
    (((1 / 2 : ℝ) • P 1 - (1 / 2 : ℝ) • P 2)).smulRight (EuclideanSpace.single 2 1)

/-- Inverse continuous linear map `(X, Y, Z) ↦ (X / 2, Y + Z, Y - Z)` on `ℝ³`. -/
noncomputable def hyperboloidInvCLM : ℝ³ →L[ℝ] ℝ³ :=
  let P := fun i : Fin 3 ↦ PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) i
  (((1 / 2 : ℝ) • P 0)).smulRight (EuclideanSpace.single 0 1) +
    (P 1 + P 2).smulRight (EuclideanSpace.single 1 1) +
    (P 1 - P 2).smulRight (EuclideanSpace.single 2 1)

private lemma hyperboloidToCLM_apply (p : ℝ³) :
    hyperboloidToCLM p = WithLp.toLp 2 ![2 * p 0, (p 1 + p 2) / 2, (p 1 - p 2) / 2] := by
  ext i
  fin_cases i <;> simp [hyperboloidToCLM] <;> ring

private lemma hyperboloidInvCLM_apply (q : ℝ³) :
    hyperboloidInvCLM q = WithLp.toLp 2 ![q 0 / 2, q 1 + q 2, q 1 - q 2] := by
  ext i
  fin_cases i <;> simp [hyperboloidInvCLM]
  ring

/-- Linear equivalence `(x, y, z) ↦ (2 x, (y + z) / 2, (y - z) / 2)` on `ℝ³` carrying the
surface `M : y z = 1 - 4 x^2` onto the standard unit one-sheeted hyperboloid
`X^2 + Y^2 - Z^2 = 1`. -/
noncomputable def hyperboloidEquiv : ℝ³ ≃L[ℝ] ℝ³ where
  toFun := hyperboloidToCLM
  invFun := hyperboloidInvCLM
  map_add' := hyperboloidToCLM.map_add
  map_smul' := hyperboloidToCLM.map_smul
  left_inv p := by
    rw [hyperboloidToCLM_apply, hyperboloidInvCLM_apply]
    ext i
    fin_cases i <;> simp <;> ring
  right_inv q := by
    rw [hyperboloidInvCLM_apply, hyperboloidToCLM_apply]
    ext i
    fin_cases i <;> simp
    ring
  continuous_toFun := hyperboloidToCLM.continuous
  continuous_invFun := hyperboloidInvCLM.continuous

theorem hyperboloidEquiv_def (p : ℝ³) :
    hyperboloidEquiv p = WithLp.toLp 2 ![2 * p 0, (p 1 + p 2) / 2, (p 1 - p 2) / 2] :=
  hyperboloidToCLM_apply p

@[simp, grind =] theorem hyperboloidEquiv_apply (p : ℝ³) :
    hyperboloidEquiv p = WithLp.toLp 2 ![2 * p 0, (p 1 + p 2) / 2, (p 1 - p 2) / 2] :=
  hyperboloidToCLM_apply p

/-- Under `hyperboloidEquiv`, the surface `M : y z = 1 - 4 x^2` is equivalent to the unit
one-sheeted hyperboloid `X^2 + Y^2 - Z^2 = 1`. -/
theorem hyperboloidEquiv_surface_iff (p : ℝ³) :
    (hyperboloidEquiv p) 0 ^ 2 + (hyperboloidEquiv p) 1 ^ 2 - (hyperboloidEquiv p) 2 ^ 2 = 1 ↔
      p 1 * p 2 = 1 - 4 * p 0 ^ 2 := by
  simp only [hyperboloidEquiv_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, WithLp.ofLp_toLp]
  have hid : (2 * p 0) ^ 2 + ((p 1 + p 2) / 2) ^ 2 - ((p 1 - p 2) / 2) ^ 2 =
      1 - (1 - 4 * p 0 ^ 2 - p 1 * p 2) := by
    ring
  rw [hid]
  constructor <;> intro h <;> linarith

end ConcreteTzitzeicaSurfaces

/-! ### 3. Positive-Half-Line Real-Power Calculus Helpers -/

section PositiveRealCalculus

/-- Half-integer real power identity `t ^ (k / 2) = (Real.sqrt t) ^ k` for `t > 0` and `k : ℤ`. -/
lemma rpow_half_intCast {t : ℝ} (ht : 0 < t) (k : ℤ) :
    t ^ ((k : ℝ) / 2) = (Real.sqrt t) ^ k := by
  have hs : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
  calc t ^ ((k : ℝ) / 2)
    _ = ((Real.sqrt t ^ (2 : ℕ)) : ℝ) ^ ((k : ℝ) / 2) := by rw [Real.sq_sqrt ht.le]
    _ = (Real.sqrt t) ^ ((2 : ℝ) * ((k : ℝ) / 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hs]
        norm_num
    _ = (Real.sqrt t) ^ (k : ℝ) := by rw [mul_div_cancel₀ _ two_ne_zero]
    _ = (Real.sqrt t) ^ k := Real.rpow_intCast _ k

private lemma hasDerivAt_const_mul_rpow {c p : ℝ} {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ c * s ^ p) (c * p * t ^ (p - 1)) t := by
  simpa [mul_assoc] using (Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt ht))).const_mul c

private lemma continuousOn_const_mul_rpow (c p : ℝ) :
    ContinuousOn (fun s : ℝ ↦ c * s ^ p) (Set.Ioi 0) :=
  continuousOn_const.mul (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht))

/-- Evaluates `deriv f` on `Set.Ioi 0` from pointwise `HasDerivAt` hypotheses. -/
lemma deriv_eq_on_Ioi {f f₁ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t) :
    ∀ t ∈ Set.Ioi (0 : ℝ), deriv f t = f₁ t :=
  fun t ht ↦ (hf t ht).deriv

/-- Evaluates `deriv (deriv f)` on `Set.Ioi 0` from chained `HasDerivAt` hypotheses. -/
lemma deriv_deriv_eq_on_Ioi {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₂ t) t) :
    ∀ t ∈ Set.Ioi (0 : ℝ), deriv (deriv f) t = f₂ t := fun t ht ↦ by
  have hev : deriv f =ᶠ[𝓝 t] f₁ :=
    eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds ht, deriv_eq_on_Ioi hf⟩
  rw [hev.deriv_eq, (hf₁ t ht).deriv]

/-- Evaluates `iteratedDeriv 2 f` on `Set.Ioi 0` from chained `HasDerivAt` hypotheses. -/
lemma iteratedDeriv2_eq_on_Ioi {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₂ t) t) :
    ∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 2 f t = f₂ t := fun t ht ↦ by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_eq_on_Ioi hf hf₁ t ht

/-- Evaluates `iteratedDeriv 3 f` on `Set.Ioi 0` from chained `HasDerivAt` hypotheses. -/
lemma iteratedDeriv3_eq_on_Ioi {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₂ (f₃ t) t) :
    ∀ t ∈ Set.Ioi (0 : ℝ), iteratedDeriv 3 f t = f₃ t := fun t ht ↦ by
  have hev : iteratedDeriv 2 f =ᶠ[𝓝 t] f₂ :=
    eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi 0, isOpen_Ioi.mem_nhds ht, iteratedDeriv2_eq_on_Ioi hf hf₁⟩
  rw [iteratedDeriv_succ, hev.deriv_eq, (hf₂ t ht).deriv]

/-- Deduces `ContDiffOn ℝ 1 f (Set.Ioi 0)` from a continuous first derivative on `Set.Ioi 0`. -/
lemma contDiffOn_one_Ioi {f f₁ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t)
    (hc : ContinuousOn f₁ (Set.Ioi 0)) :
    ContDiffOn ℝ 1 f (Set.Ioi 0) :=
  (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt,
     fun h ↦ absurd h (by decide), contDiffOn_zero.mpr (hc.congr (deriv_eq_on_Ioi hf))⟩

/-- Deduces `ContDiffOn ℝ 2 f (Set.Ioi 0)` from a continuous second derivative on `Set.Ioi 0`. -/
lemma contDiffOn_two_Ioi {f f₁ f₂ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₂ t) t)
    (hc : ContinuousOn f₂ (Set.Ioi 0)) :
    ContDiffOn ℝ 2 f (Set.Ioi 0) :=
  (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt,
     fun h ↦ absurd h (by decide), (contDiffOn_one_Ioi hf₁ hc).congr (deriv_eq_on_Ioi hf)⟩

/-- Deduces `ContDiffOn ℝ 3 f (Set.Ioi 0)` from a continuous third derivative on `Set.Ioi 0`. -/
lemma contDiffOn_three_Ioi {f f₁ f₂ f₃ : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (f₁ t) t)
    (hf₁ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₁ (f₂ t) t)
    (hf₂ : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f₂ (f₃ t) t)
    (hc : ContinuousOn f₃ (Set.Ioi 0)) :
    ContDiffOn ℝ 3 f (Set.Ioi 0) :=
  (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun t ht ↦ (hf t ht).differentiableAt.differentiableWithinAt,
     fun h ↦ absurd h (by decide), (contDiffOn_two_Ioi hf₁ hf₂ hc).congr (deriv_eq_on_Ioi hf)⟩

/-- Derivative of a three-term real-power polynomial times `exp (σ t ^ (3 / 2))` on `Set.Ioi 0`. -/
lemma hasDerivAt_rpow_exp_combo
    (a b c pa pb pc σ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    HasDerivAt
      (fun s : ℝ ↦ (a * s ^ pa + b * s ^ pb + c * s ^ pc) * Real.exp (σ * s ^ (3 / 2 : ℝ)))
      (((a * pa * t ^ (pa - 1) + b * pb * t ^ (pb - 1) + c * pc * t ^ (pc - 1)) +
        (a * t ^ pa + b * t ^ pb + c * t ^ pc) * (σ * (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ))) *
        Real.exp (σ * t ^ (3 / 2 : ℝ))) t := by
  have hp := ((hasDerivAt_const_mul_rpow ht (c := a) (p := pa)).add
    (hasDerivAt_const_mul_rpow ht (c := b) (p := pb))).add
    (hasDerivAt_const_mul_rpow ht (c := c) (p := pc))
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ σ * s ^ (3 / 2 : ℝ))
      (σ * (3 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) t := by
    simpa [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num] using
      hasDerivAt_const_mul_rpow ht (c := σ) (p := (3 / 2 : ℝ))
  refine (hp.mul hexp_arg.exp).congr_deriv ?_
  dsimp only [Pi.add_apply]
  ring

/-- Continuity of a three-term real-power polynomial times `exp (σ t ^ (3 / 2))` on `Set.Ioi 0`. -/
lemma continuousOn_rpow_exp_combo (a b c pa pb pc σ : ℝ) :
    ContinuousOn
      (fun s : ℝ ↦ (a * s ^ pa + b * s ^ pb + c * s ^ pc) * Real.exp (σ * s ^ (3 / 2 : ℝ)))
      (Set.Ioi 0) :=
  (((continuousOn_const_mul_rpow a pa).add (continuousOn_const_mul_rpow b pb)).add
    (continuousOn_const_mul_rpow c pc)).mul
    (Real.continuous_exp.comp_continuousOn (continuousOn_const_mul_rpow σ (3 / 2 : ℝ)))

end PositiveRealCalculus

end Papers.arxiv_2206_05673
