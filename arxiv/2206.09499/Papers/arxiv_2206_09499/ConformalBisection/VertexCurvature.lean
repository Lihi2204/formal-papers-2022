module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Koshkin, "Bisecting horn angles",
   arXiv:2206.09499 (v1), https://arxiv.org/abs/2206.09499, DOI:
   https://doi.org/10.1080/07468342.2020.1700745. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09499.ConformalBisection.SchwarzReflection
public import Papers.arxiv_2206_09499.MetricBisection.CircleCircle

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Metric-Conformal Vertex Curvature Agreement and Non-Vacuity Witnesses

This module formalizes the vertex curvature comparison between metric and conformal bisectors
from Section 3 (, line 222) of Sergiy Koshkin's *Bisecting horn angles*
(`arXiv:2206.09499`) on `EuclideanSpace ℝ (Fin 2)` under standard Lean axioms, together with
non-degenerate concrete witnesses for Theorem 3:

- **Parabolic metric bisector**: full signed curvature formula
  `planarSignedCurvature_parabola_eq` and vertex curvature agreement
  `planarSignedCurvature_parabola_vertex`.
- **Elliptic metric bisector**: smooth parametrization `ellipticBisectorCurve`, locus membership
  and surjectivity onto `focalEllipseLocus` (`ellipticBisectorCurve_mem_focalEllipseLocus`,
  `range_ellipticBisectorCurve_eq_focalEllipseLocus`), and vertex curvature agreement
  `planarSignedCurvature_ellipticBisectorCurve_zero`.
- **Hyperbolic metric bisector**: smooth parametrization `hyperbolicBisectorCurve`, locus
  membership and surjectivity onto `hyperbolaBranchLocus` for `R₁ ≠ R₂`
  (`hyperbolicBisectorCurve_mem_hyperbolaBranchLocus`,
  `range_hyperbolicBisectorCurve_eq_hyperbolaBranchLocus`), the equal-radius degenerate line
  identification `range_hyperbolicBisectorCurve_eq_affineLine_of_eq`, and vertex curvature
  agreement `planarSignedCurvature_hyperbolicBisectorCurve_zero`.
- **Metric vs. conformal bisector distinctness**: `parabolaLocus_ne_genCircle`,
  `focalEllipseLocus_ne_genCircle`, and `hyperbolaBranchLocus_ne_genCircle`.
- **Non-vacuity witness**: `conformalBisection_nonvacuous_witness`.

## Source correspondence

- `main.tex` (`arXiv:2206.09499`), Section 3:
  - Vertex curvature comparison and distinctness (`main.tex` line 222):
    `planarSignedCurvature_parabola_eq`, `planarSignedCurvature_parabola_vertex`,
    `ellipticBisectorCurve`, `ellipticBisectorCurve_mem_focalEllipseLocus`,
    `range_ellipticBisectorCurve_eq_focalEllipseLocus`,
    `planarSignedCurvature_ellipticBisectorCurve_zero`, `hyperbolicBisectorCurve`,
    `hyperbolicBisectorCurve_mem_hyperbolaBranchLocus`,
    `range_hyperbolicBisectorCurve_eq_hyperbolaBranchLocus`,
    `range_hyperbolicBisectorCurve_eq_affineLine_of_eq`,
    `planarSignedCurvature_hyperbolicBisectorCurve_zero`,
    `parabolaLocus_ne_genCircle`, `focalEllipseLocus_ne_genCircle`,
    `hyperbolaBranchLocus_ne_genCircle`.
-/

public section

namespace Papers.arxiv_2206_09499

open AffineSubspace EuclideanGeometry Set
open scoped Real InnerProductSpace EuclideanSpace

private lemma inner_rot90_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪rot90 u, rot90 u⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_rot90, hu, one_pow]

private lemma coord_frame_props {V u P : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) (x y : ℝ)
    (hP : P - V = x • u + y • rot90 u) :
    ⟪P - V, u⟫_ℝ = x ∧ ⟪P - V, rot90 u⟫_ℝ = y ∧ ‖P - V‖ ^ 2 = x ^ 2 + y ^ 2 := by
  have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hn2 : ⟪rot90 u, rot90 u⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
  have hx : ⟪P - V, u⟫_ℝ = x := by
    rw [hP, inner_add_left, real_inner_smul_left, real_inner_smul_left, hu2, inner_rot90_self]
    ring
  have hy : ⟪P - V, rot90 u⟫_ℝ = y := by
    rw [hP, inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_self_rot90, hn2]
    ring
  exact ⟨hx, hy, by rw [norm_sq_eq_inner_sq_add_inner_rot90_sq hu, hx, hy]⟩

/-! ### Vertex Curvature Agreement Between Metric and Conformal Bisectors (`main.tex` line 222) -/

/-- **Full signed curvature formula for the parabolic metric bisector (`main.tex` line 222)**:
for `‖u‖ = 1`, `0 < R`, and any `x : ℝ`, the parabolic metric bisector
`t ↦ V + t • u + (t ^ 2 / (4 * R)) • rot90 u` has signed curvature
`(1 / (2 * R)) / (√(1 + (x / (2 * R)) ^ 2)) ^ 3`. -/
theorem planarSignedCurvature_parabola_eq {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) (x : ℝ) :
    planarSignedCurvature (fun t : ℝ ↦ V + t • u + (t ^ 2 / (4 * R)) • rot90 u) x =
      (1 / (2 * R)) / (Real.sqrt (1 + (x / (2 * R)) ^ 2)) ^ 3 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ V + t • u + (t ^ 2 / (4 * R)) • rot90 u
  have hd1 : ∀ t : ℝ, HasDerivAt γ (u + (t / (2 * R)) • rot90 u) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / (4 * R)) (t / (2 * R)) t := by
      convert ((hasDerivAt_pow 2 t).div_const (4 * R)) using 1; field_simp [hR.ne']; ring
    exact ((((hasDerivAt_id t).smul_const u).const_add V).congr_deriv (by simp)).add
      (h2.smul_const _)
  have hderiv1 : deriv γ = fun t ↦ u + (t / (2 * R)) • rot90 u := funext fun t ↦ (hd1 t).deriv
  have hd2 : HasDerivAt (deriv γ) ((1 / (2 * R)) • rot90 u) x := by
    have hd2' := (((hasDerivAt_id x).div_const (2 * R)).smul_const (rot90 u)).const_add u
    rw [hderiv1]; simpa using hd2'
  have hvel : deriv γ x = u + (x / (2 * R)) • rot90 u := by rw [hderiv1]
  have hcross : planarCross (deriv γ x) (deriv (deriv γ) x) = 1 / (2 * R) := by
    rw [hvel, hd2.deriv, planarCross_add_left, planarCross_smul_left, planarCross_smul_right,
      planarCross_smul_right, planarCross_self_rot90, planarCross_self, hu, one_pow]; ring
  have hnorm : ‖deriv γ x‖ = Real.sqrt (1 + (x / (2 * R)) ^ 2) := by
    have hsq := (coord_frame_props (V := 0) (P := deriv γ x) hu 1 (x / (2 * R))
      (by rw [sub_zero, one_smul]; exact hvel)).2.2
    rw [sub_zero, one_pow] at hsq; rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  rw [planarSignedCurvature_def, hcross, hnorm]

/-- **Line-circle vertex curvature agreement (`main.tex` line 222)**: for `‖u‖ = 1` and `0 < R`,
the parabolic metric bisector `t ↦ V + t • u + (t ^ 2 / (4 * R)) • rot90 u` has signed curvature
at `t = 0` equal to `(0 + R⁻¹) / 2`, matching the conformal bisector curvature. -/
theorem planarSignedCurvature_parabola_vertex {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) :
    planarSignedCurvature (fun t : ℝ ↦ V + t • u + (t ^ 2 / (4 * R)) • rot90 u) 0 =
      (0 + R⁻¹) / 2 := by
  rw [planarSignedCurvature_parabola_eq hu hR 0]; norm_num; ring

private lemma planarSignedCurvature_vertex_of_trig_hyp {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {a b s : ℝ} (ha : 0 < a) {f g : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (g t) t) (hg : ∀ t, HasDerivAt g (s * f t) t)
    (hf0 : f 0 = 0) (hg0 : g 0 = 1) :
    planarSignedCurvature (fun t : ℝ ↦ V + (a * f t) • u + (b * (1 - g t)) • rot90 u) 0 =
      -(b * s) / a ^ 2 := by
  set γ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ V + (a * f t) • u + (b * (1 - g t)) • rot90 u
  have hd1 : ∀ t, HasDerivAt γ ((a * g t) • u + ((-b * s) * f t) • rot90 u) t := fun t ↦ by
    have h2 : HasDerivAt (fun r : ℝ ↦ b * (1 - g r)) ((-b * s) * f t) t := by
      convert ((hasDerivAt_const t (1 : ℝ)).sub (hg t)).const_mul b using 1; ring
    exact (((((hf t).const_mul a).smul_const u).const_add V).congr_deriv (by simp)).add
      (h2.smul_const (rot90 u))
  have hderiv1 : deriv γ = fun t ↦ (a * g t) • u + ((-b * s) * f t) • rot90 u :=
    funext fun t ↦ (hd1 t).deriv
  have hderiv1_zero : deriv γ 0 = a • u := by simp [hderiv1, hf0, hg0]
  have hd2_zero : HasDerivAt (deriv γ) ((-b * s) • rot90 u) 0 := by
    rw [hderiv1]
    have h1 : HasDerivAt (fun r : ℝ ↦ (a * g r) • u) (0 : EuclideanSpace ℝ (Fin 2)) 0 := by
      convert (((hg 0).const_mul a).smul_const u) using 1; simp [hf0]
    have h2 : HasDerivAt (fun r : ℝ ↦ ((-b * s) * f r) • rot90 u) ((-b * s) • rot90 u) 0 := by
      convert (((hf 0).const_mul (-b * s)).smul_const (rot90 u)) using 1; simp [hg0]
    simpa using h1.fun_add h2
  have hnorm_zero : ‖deriv γ 0‖ = a := by
    rw [hderiv1_zero, norm_smul, Real.norm_eq_abs, abs_of_pos ha, hu, mul_one]
  rw [planarSignedCurvature_def, hnorm_zero, hderiv1_zero, hd2_zero.deriv,
    planarCross_smul_left, planarCross_smul_right, planarCross_self_rot90, hu, one_pow, mul_one]
  field_simp [ha.ne']

/-- Smooth trigonometric parametrization of the elliptic metric bisector passing through `V` at
`t = 0` with tangent vector `u` for two same-side circles of radii `R₁, R₂ > 0`. -/
@[expose] noncomputable def ellipticBisectorCurve (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  V + (Real.sqrt (R₁ * R₂) * Real.sin t) • u +
    (((R₁ + R₂) / 2) * (1 - Real.cos t)) • rot90 u

/-- Definitional unfolding of `ellipticBisectorCurve`. -/
theorem ellipticBisectorCurve_def (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ t : ℝ) :
    ellipticBisectorCurve V u R₁ R₂ t =
      V + (Real.sqrt (R₁ * R₂) * Real.sin t) • u +
        (((R₁ + R₂) / 2) * (1 - Real.cos t)) • rot90 u := rfl

/-- Every point of `ellipticBisectorCurve V u R₁ R₂` lies on `focalEllipseLocus` for foci
`V + R₁ • rot90 u`, `V + R₂ • rot90 u` and major axis `R₁ + R₂` (`0 < R₁, 0 < R₂`). -/
theorem ellipticBisectorCurve_mem_focalEllipseLocus {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (t : ℝ) :
    ellipticBisectorCurve V u R₁ R₂ t ∈
      focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := by
  rw [mem_focalEllipseLocus_iff_coord hu hR₁ hR₂]
  obtain ⟨hx, hy, _⟩ := coord_frame_props (V := V) (P := ellipticBisectorCurve V u R₁ R₂ t) hu
    (Real.sqrt (R₁ * R₂) * Real.sin t) (((R₁ + R₂) / 2) * (1 - Real.cos t))
    (by rw [ellipticBisectorCurve_def]; module)
  rw [hx, hy, mul_pow, Real.sq_sqrt (mul_pos hR₁ hR₂).le]
  field_simp [(mul_pos hR₁ hR₂).ne', (add_pos hR₁ hR₂).ne']
  ring_nf; linear_combination Real.sin_sq_add_cos_sq t

/-- **Surjectivity of the elliptic metric-bisector parametrization (`main.tex` line 222)**:
for `‖u‖ = 1` and `0 < R₁, 0 < R₂`, the range of `ellipticBisectorCurve V u R₁ R₂` is the
entire `focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂)`. -/
theorem range_ellipticBisectorCurve_eq_focalEllipseLocus {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    Set.range (ellipticBisectorCurve V u R₁ R₂) =
      focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) := by
  ext B
  simp only [Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ellipticBisectorCurve_mem_focalEllipseLocus hu hR₁ hR₂ t
  · intro hB
    rw [mem_focalEllipseLocus_iff_coord hu hR₁ hR₂] at hB
    set x : ℝ := ⟪B - V, u⟫_ℝ
    set y : ℝ := ⟪B - V, rot90 u⟫_ℝ
    set a : ℝ := Real.sqrt (R₁ * R₂)
    set b : ℝ := (R₁ + R₂) / 2
    have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hR₁ hR₂)
    have hb : 0 < b := by positivity
    set X : ℝ := x / a
    set Y : ℝ := (b - y) / b
    have hXY : X ^ 2 + Y ^ 2 = 1 := by
      have ha_sq : a ^ 2 = R₁ * R₂ := Real.sq_sqrt (mul_pos hR₁ hR₂).le
      dsimp only [X, Y]
      rw [div_pow, div_pow, ha_sq]
      have h1 : (b - y) ^ 2 / b ^ 2 =
          (y - (R₁ + R₂) / 2) ^ 2 / ((R₁ + R₂) / 2) ^ 2 := by dsimp only [b]; ring
      rw [h1]; exact hB
    have hY_sq_le : Y ^ 2 ≤ 1 := by nlinarith [sq_nonneg X]
    have hY_abs : |Y| ≤ 1 := by
      rw [← sq_le_sq₀ (abs_nonneg Y) zero_le_one, sq_abs, one_pow]
      exact hY_sq_le
    set θ : ℝ := Real.arccos Y
    have hcosθ : Real.cos θ = Y :=
      Real.cos_arccos (abs_le.mp hY_abs).1 (abs_le.mp hY_abs).2
    have hsinθ_nn : 0 ≤ Real.sin θ :=
      Real.sin_nonneg_of_nonneg_of_le_pi (Real.arccos_nonneg Y) (Real.arccos_le_pi Y)
    have hsinθ_abs : Real.sin θ = |X| := by
      have hsq : Real.sin θ ^ 2 = |X| ^ 2 := by
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        rw [hcosθ] at hsc
        rw [sq_abs]; linarith
      exact (sq_eq_sq₀ hsinθ_nn (abs_nonneg X)).mp hsq
    have hex : ∃ t : ℝ, Real.sin t = X ∧ Real.cos t = Y := by
      by_cases hX : 0 ≤ X
      · exact ⟨θ, by rw [hsinθ_abs, abs_of_nonneg hX], hcosθ⟩
      · exact ⟨-θ, by rw [Real.sin_neg, hsinθ_abs, abs_of_neg (not_le.mp hX), neg_neg],
          by rw [Real.cos_neg, hcosθ]⟩
    obtain ⟨t, hsin, hcos⟩ := hex
    refine ⟨t, ?_⟩
    have hx_eq : a * Real.sin t = x := by
      rw [hsin]; dsimp only [X]; exact mul_div_cancel₀ x ha.ne'
    have hy_eq : b * (1 - Real.cos t) = y := by
      rw [hcos]; dsimp only [Y]; field_simp [hb.ne']; ring
    have hBV := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
    simp only [ellipticBisectorCurve_def]
    change V + (a * Real.sin t) • u + (b * (1 - Real.cos t)) • rot90 u = B
    rw [hx_eq, hy_eq, add_assoc, ← hBV, add_sub_cancel]

/-- **Same-side circle-circle vertex curvature agreement (`main.tex` line 222)**: for `‖u‖ = 1`
and `0 < R₁, 0 < R₂`, the elliptic metric bisector `ellipticBisectorCurve V u R₁ R₂` has signed
curvature at `t = 0` equal to `(R₁⁻¹ + R₂⁻¹) / 2`, matching the conformal bisector curvature. -/
theorem planarSignedCurvature_ellipticBisectorCurve_zero {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    planarSignedCurvature (ellipticBisectorCurve V u R₁ R₂) 0 = (R₁⁻¹ + R₂⁻¹) / 2 := by
  have h := planarSignedCurvature_vertex_of_trig_hyp (V := V) (b := (R₁ + R₂) / 2) (s := -1) hu
    (Real.sqrt_pos.mpr (mul_pos hR₁ hR₂)) Real.hasDerivAt_sin
    (fun t ↦ by convert Real.hasDerivAt_cos t using 1; ring) Real.sin_zero Real.cos_zero
  change planarSignedCurvature (fun t : ℝ ↦ V + (Real.sqrt (R₁ * R₂) * Real.sin t) • u +
    (((R₁ + R₂) / 2) * (1 - Real.cos t)) • rot90 u) 0 = (R₁⁻¹ + R₂⁻¹) / 2
  rw [h, Real.sq_sqrt (mul_pos hR₁ hR₂).le]; field_simp [hR₁.ne', hR₂.ne']; ring

/-- Smooth hyperbolic parametrization of the opposite-side metric bisector passing through `V` at
`t = 0` with tangent vector `u` for two opposite-side circles of radii `R₁, R₂ > 0`. -/
@[expose] noncomputable def hyperbolicBisectorCurve (V u : EuclideanSpace ℝ (Fin 2))
    (R₁ R₂ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  V + (Real.sqrt (R₁ * R₂) * Real.sinh t) • u +
    (((R₁ - R₂) / 2) * (1 - Real.cosh t)) • rot90 u

/-- Definitional unfolding of `hyperbolicBisectorCurve`. -/
theorem hyperbolicBisectorCurve_def (V u : EuclideanSpace ℝ (Fin 2)) (R₁ R₂ t : ℝ) :
    hyperbolicBisectorCurve V u R₁ R₂ t =
      V + (Real.sqrt (R₁ * R₂) * Real.sinh t) • u +
        (((R₁ - R₂) / 2) * (1 - Real.cosh t)) • rot90 u := rfl

/-- Every point of `hyperbolicBisectorCurve V u R₁ R₂` lies on `hyperbolaBranchLocus` for foci
`V + R₁ • rot90 u`, `V - R₂ • rot90 u` and focal-distance difference `R₁ - R₂`
(`0 < R₁, 0 < R₂`). -/
theorem hyperbolicBisectorCurve_mem_hyperbolaBranchLocus {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (t : ℝ) :
    hyperbolicBisectorCurve V u R₁ R₂ t ∈
      hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) := by
  rw [mem_hyperbolaBranchLocus_iff]
  set x : ℝ := Real.sqrt (R₁ * R₂) * Real.sinh t
  set y : ℝ := ((R₁ - R₂) / 2) * (1 - Real.cosh t)
  have hxy_id : x ^ 2 = R₁ * R₂ * (Real.cosh t ^ 2 - 1) := by
    have hcosh : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq t]
    simp only [x, mul_pow, Real.sq_sqrt (mul_pos hR₁ hR₂).le, hcosh]
  set s₁ : ℝ := ((R₁ + R₂) * Real.cosh t + (R₁ - R₂)) / 2
  set s₂ : ℝ := ((R₁ + R₂) * Real.cosh t - (R₁ - R₂)) / 2
  have hcosh_ge : 1 ≤ Real.cosh t := Real.one_le_cosh t
  have hs₁_nn : 0 ≤ s₁ := by dsimp only [s₁]; nlinarith
  have hs₂_nn : 0 ≤ s₂ := by dsimp only [s₂]; nlinarith
  have hd1_sq : dist (hyperbolicBisectorCurve V u R₁ R₂ t) (V + R₁ • rot90 u) ^ 2 = s₁ ^ 2 := by
    rw [dist_eq_norm, (coord_frame_props (V := V + R₁ • rot90 u) hu x (y - R₁)
      (by simp only [hyperbolicBisectorCurve, x, y]; module)).2.2, hxy_id]; dsimp only [y, s₁]; ring
  have hd2_sq : dist (hyperbolicBisectorCurve V u R₁ R₂ t) (V - R₂ • rot90 u) ^ 2 = s₂ ^ 2 := by
    rw [dist_eq_norm, (coord_frame_props (V := V - R₂ • rot90 u) hu x (y + R₂)
      (by simp only [hyperbolicBisectorCurve, x, y]; module)).2.2, hxy_id]; dsimp only [y, s₂]; ring
  rw [(sq_eq_sq₀ dist_nonneg hs₁_nn).mp hd1_sq, (sq_eq_sq₀ dist_nonneg hs₂_nn).mp hd2_sq]
  dsimp only [s₁, s₂]; ring

/-- **Surjectivity of the hyperbolic metric-bisector parametrization (`main.tex` line 222)**:
for `‖u‖ = 1`, `0 < R₁, 0 < R₂`, and `R₁ ≠ R₂`, the range of `hyperbolicBisectorCurve V u R₁ R₂`
is the entire `hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂)`. -/
theorem range_hyperbolicBisectorCurve_eq_hyperbolaBranchLocus {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₁₂ : R₁ ≠ R₂) :
    Set.range (hyperbolicBisectorCurve V u R₁ R₂) =
      hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) := by
  ext B
  simp only [Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact hyperbolicBisectorCurve_mem_hyperbolaBranchLocus hu hR₁ hR₂ t
  · intro hB
    rw [mem_hyperbolaBranchLocus_iff] at hB
    set n := rot90 u
    have hn2 : ⟪n, n⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
    set x : ℝ := ⟪B - V, u⟫_ℝ
    set y : ℝ := ⟪B - V, n⟫_ℝ
    have hd_sq : ∀ r : ℝ, dist B (V + r • n) ^ 2 = x ^ 2 + (y - r) ^ 2 := fun r ↦ by
      rw [dist_eq_norm, show B - (V + r • n) = (B - V) - r • n by abel,
        norm_sq_eq_inner_sq_add_inner_rot90_sq hu ((B - V) - r • n)]
      have h1 : ⟪(B - V) - r • n, u⟫_ℝ = x := by
        rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
      have h2 : ⟪(B - V) - r • n, n⟫_ℝ = y - r := by
        rw [inner_sub_left, real_inner_smul_left, hn2, mul_one]
      rw [h1, h2]
    set d₁ : ℝ := dist B (V + R₁ • n)
    set d₂ : ℝ := dist B (V - R₂ • n)
    have hd1_sq : d₁ ^ 2 = x ^ 2 + (y - R₁) ^ 2 := hd_sq R₁
    have hd2_sq : d₂ ^ 2 = x ^ 2 + (y + R₂) ^ 2 := by
      have h := hd_sq (-R₂)
      rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h
      exact h
    have hdiff : d₁ - d₂ = R₁ - R₂ := hB
    have hR₁₂_ne : R₁ - R₂ ≠ 0 := sub_ne_zero.mpr hR₁₂
    have hsum_pos : 0 < R₁ + R₂ := by positivity
    set Y : ℝ := (R₁ - R₂ - 2 * y) / (R₁ - R₂)
    have hsum_d : d₁ + d₂ = (R₁ + R₂) * Y := by
      have hmul : (R₁ - R₂) * (d₁ + d₂) = (R₁ - R₂) * ((R₁ + R₂) * Y) := by
        calc
          (R₁ - R₂) * (d₁ + d₂) = (d₁ - d₂) * (d₁ + d₂) := by rw [hdiff]
          _ = d₁ ^ 2 - d₂ ^ 2 := by ring
          _ = (x ^ 2 + (y - R₁) ^ 2) - (x ^ 2 + (y + R₂) ^ 2) := by rw [hd1_sq, hd2_sq]
          _ = (R₁ + R₂) * (R₁ - R₂ - 2 * y) := by ring
          _ = (R₁ - R₂) * ((R₁ + R₂) * Y) := by dsimp only [Y]; field_simp [hR₁₂_ne]
      exact mul_left_cancel₀ hR₁₂_ne hmul
    have hY_nonneg : 0 ≤ Y := by
      have hnn : 0 ≤ (R₁ + R₂) * Y := by
        rw [← hsum_d]; exact add_nonneg dist_nonneg dist_nonneg
      exact nonneg_of_mul_nonneg_right hnn hsum_pos
    have hy_Y : y = ((R₁ - R₂) / 2) * (1 - Y) := by
      dsimp only [Y]; field_simp [hR₁₂_ne]; ring
    have hx_sq : x ^ 2 = R₁ * R₂ * (Y ^ 2 - 1) := by
      have h2d1 : 2 * d₁ = (R₁ + R₂) * Y + (R₁ - R₂) := by linarith
      have h4d1 : 4 * d₁ ^ 2 = ((R₁ + R₂) * Y + (R₁ - R₂)) ^ 2 := by
        linear_combination (2 * d₁ + ((R₁ + R₂) * Y + (R₁ - R₂))) * h2d1
      rw [hd1_sq, hy_Y] at h4d1
      linarith
    set a : ℝ := Real.sqrt (R₁ * R₂)
    have ha : 0 < a := Real.sqrt_pos.mpr (mul_pos hR₁ hR₂)
    set X : ℝ := x / a
    have hYX : Y ^ 2 - X ^ 2 = 1 := by
      have ha_sq : a ^ 2 = R₁ * R₂ := Real.sq_sqrt (mul_pos hR₁ hR₂).le
      have hX_sq : X ^ 2 = x ^ 2 / a ^ 2 := by dsimp only [X]; rw [div_pow]
      rw [hX_sq, ha_sq, hx_sq]
      field_simp [(mul_pos hR₁ hR₂).ne']; ring
    have hY_ge_one : 1 ≤ Y := by
      have hY_sq : 1 ≤ Y ^ 2 := by linarith [sq_nonneg X]
      nlinarith
    have hYX_pos : 0 < Y + X := by
      have hX_lt : X ^ 2 < Y ^ 2 := by linarith
      have hX_abs : |X| < |Y| := (sq_lt_sq).mp hX_lt
      rw [abs_of_pos (by linarith : 0 < Y)] at hX_abs
      linarith [(abs_lt.mp hX_abs).1]
    set t : ℝ := Real.log (Y + X)
    have hexp_t : Real.exp t = Y + X := Real.exp_log hYX_pos
    have hexp_neg_t : Real.exp (-t) = Y - X := by
      rw [Real.exp_neg, hexp_t]
      exact inv_eq_of_mul_eq_one_right (by linear_combination hYX)
    have hcosh_t : Real.cosh t = Y := by rw [Real.cosh_eq, hexp_t, hexp_neg_t]; ring
    have hsinh_t : Real.sinh t = X := by rw [Real.sinh_eq, hexp_t, hexp_neg_t]; ring
    refine ⟨t, ?_⟩
    have hx_eq : a * Real.sinh t = x := by
      rw [hsinh_t]; dsimp only [X]; exact mul_div_cancel₀ x ha.ne'
    have hy_eq : ((R₁ - R₂) / 2) * (1 - Real.cosh t) = y := by rw [hcosh_t, ← hy_Y]
    have hBV := eq_inner_smul_add_rot90_of_norm_eq_one hu (B - V)
    simp only [hyperbolicBisectorCurve_def]
    change V + (a * Real.sinh t) • u + (((R₁ - R₂) / 2) * (1 - Real.cosh t)) • n = B
    rw [hx_eq, hy_eq, add_assoc, ← hBV, add_sub_cancel]

/-- **Equal-radius case of the hyperbolic metric-bisector parametrization (`main.tex` line 222)**:
for `‖u‖ = 1` and `0 < R`, when `R₁ = R₂ = R`, the range of `hyperbolicBisectorCurve V u R R`
is the common tangent line `affineLine V u`, which also equals
`hyperbolaBranchLocus (V + R • rot90 u) (V - R • rot90 u) 0`. -/
theorem range_hyperbolicBisectorCurve_eq_affineLine_of_eq {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R : ℝ} (hR : 0 < R) :
    Set.range (hyperbolicBisectorCurve V u R R) =
        (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) ∧
      Set.range (hyperbolicBisectorCurve V u R R) =
        hyperbolaBranchLocus (V + R • rot90 u) (V - R • rot90 u) 0 := by
  have h1 : Set.range (hyperbolicBisectorCurve V u R R) =
      (affineLine V u : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext B
    simp only [Set.mem_range, SetLike.mem_coe, mem_affineLine_iff_exists_smul]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨R * Real.sinh t, ?_⟩
      simp only [hyperbolicBisectorCurve_def, sub_self, zero_div, zero_mul, zero_smul, add_zero,
        ← sq, Real.sqrt_sq hR.le]
    · rintro ⟨x, rfl⟩
      set s : ℝ := x / R
      set r : ℝ := Real.sqrt (s ^ 2 + 1)
      have hr_sq : r ^ 2 = s ^ 2 + 1 := Real.sq_sqrt (by positivity)
      have hr_gt : |s| < r := by
        have hsq_lt : s ^ 2 < r ^ 2 := by linarith
        have habs := (sq_lt_sq).mp hsq_lt
        rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at habs
      have hpos : 0 < r + s := by linarith [(abs_lt.mp hr_gt).1]
      set t : ℝ := Real.log (r + s)
      have hexp_t : Real.exp t = r + s := Real.exp_log hpos
      have hexp_neg_t : Real.exp (-t) = r - s := by
        rw [Real.exp_neg, hexp_t]
        exact inv_eq_of_mul_eq_one_right (by linear_combination hr_sq)
      have hsinh_t : Real.sinh t = s := by rw [Real.sinh_eq, hexp_t, hexp_neg_t]; ring
      refine ⟨t, ?_⟩
      simp only [hyperbolicBisectorCurve_def, sub_self, zero_div, zero_mul, zero_smul, add_zero,
        ← sq, Real.sqrt_sq hR.le, hsinh_t]
      dsimp only [s]; rw [mul_div_cancel₀ x hR.ne']
  refine ⟨h1, ?_⟩
  rw [h1]
  ext B
  rw [SetLike.mem_coe, mem_affineLine_iff_inner_rot90 hu, mem_hyperbolaBranchLocus_iff]
  set n := rot90 u
  have hn2 : ⟪n, n⟫_ℝ = 1 := inner_rot90_self_of_norm_eq_one hu
  set x : ℝ := ⟪B - V, u⟫_ℝ
  set y : ℝ := ⟪B - V, n⟫_ℝ
  have hd_sq : ∀ r : ℝ, dist B (V + r • n) ^ 2 = x ^ 2 + (y - r) ^ 2 := fun r ↦ by
    rw [dist_eq_norm, show B - (V + r • n) = (B - V) - r • n by abel,
      norm_sq_eq_inner_sq_add_inner_rot90_sq hu ((B - V) - r • n)]
    have hux : ⟪(B - V) - r • n, u⟫_ℝ = x := by
      rw [inner_sub_left, real_inner_smul_left, inner_rot90_self, mul_zero, sub_zero]
    have hny : ⟪(B - V) - r • n, n⟫_ℝ = y - r := by
      rw [inner_sub_left, real_inner_smul_left, hn2, mul_one]
    rw [hux, hny]
  have hd1_sq : dist B (V + R • n) ^ 2 = x ^ 2 + (y - R) ^ 2 := hd_sq R
  have hd2_sq : dist B (V - R • n) ^ 2 = x ^ 2 + (y + R) ^ 2 := by
    have h := hd_sq (-R)
    rw [neg_smul, ← sub_eq_add_neg, sub_neg_eq_add] at h
    exact h
  have heq_iff : dist B (V + R • n) - dist B (V - R • n) = 0 ↔
      dist B (V + R • n) ^ 2 = dist B (V - R • n) ^ 2 := by
    rw [sub_eq_zero, sq_eq_sq₀ dist_nonneg dist_nonneg]
  rw [heq_iff, hd1_sq, hd2_sq]
  constructor
  · intro hy
    change y = 0 at hy
    rw [hy]; ring
  · intro hsq
    have h0 : 4 * R * y = 0 := by linarith
    exact (mul_eq_zero.mp h0).resolve_left (by positivity)

/-- **Opposite-side circle-circle vertex curvature agreement (`main.tex` line 222)**: for
`‖u‖ = 1` and `0 < R₁, 0 < R₂`, the hyperbolic metric bisector
`hyperbolicBisectorCurve V u R₁ R₂` has signed curvature at `t = 0` equal to
`(R₁⁻¹ + (-R₂⁻¹)) / 2`, matching the conformal bisector curvature. -/
theorem planarSignedCurvature_hyperbolicBisectorCurve_zero {V u : EuclideanSpace ℝ (Fin 2)}
    (hu : ‖u‖ = 1) {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) :
    planarSignedCurvature (hyperbolicBisectorCurve V u R₁ R₂) 0 = (R₁⁻¹ + (-R₂⁻¹)) / 2 := by
  have h := planarSignedCurvature_vertex_of_trig_hyp (V := V) (b := (R₁ - R₂) / 2) (s := 1) hu
    (Real.sqrt_pos.mpr (mul_pos hR₁ hR₂)) Real.hasDerivAt_sinh
    (fun t ↦ by convert Real.hasDerivAt_cosh t using 1; ring) Real.sinh_zero Real.cosh_zero
  change planarSignedCurvature (fun t : ℝ ↦ V + (Real.sqrt (R₁ * R₂) * Real.sinh t) • u +
    (((R₁ - R₂) / 2) * (1 - Real.cosh t)) • rot90 u) 0 = (R₁⁻¹ + (-R₂⁻¹)) / 2
  rw [h, Real.sq_sqrt (mul_pos hR₁ hR₂).le]; field_simp [hR₁.ne', hR₂.ne']; ring

/-- **Parabolic metric bisector vs. generalized circles (`main.tex` line 222)**: for `‖u‖ = 1`
and `0 < R`, the parabolic metric bisector `parabolaLocus (V + R • rot90 u)
(affineLine (V - R • rot90 u) u)` does not equal `genCircle V u κ` for any `κ : ℝ`. -/
theorem parabolaLocus_ne_genCircle {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R : ℝ} (hR : 0 < R) (κ : ℝ) :
    parabolaLocus (V + R • rot90 u) (affineLine (V - R • rot90 u) u) ≠ genCircle V u κ := by
  intro heq
  have hmem : ∀ t : ℝ, V + t • u + (t ^ 2 / (4 * R)) • rot90 u ∈ genCircle V u κ := fun t ↦ by
    rw [← heq, mem_parabolaLocus_iff_coord hu hR]
    obtain ⟨hx, hy, _⟩ := coord_frame_props (V := V) (P := V + t • u + (t ^ 2 / (4 * R)) • rot90 u)
      hu t (t ^ 2 / (4 * R)) (by module)
    rw [hx, hy]
  have hrel : ∀ t : ℝ, κ * (t ^ 2 + (t ^ 2 / (4 * R)) ^ 2) - 2 * (t ^ 2 / (4 * R)) = 0 := by
    intro t
    have ht := hmem t
    rw [mem_genCircle_iff] at ht
    obtain ⟨_, hy, hnorm⟩ := coord_frame_props (V := V)
      (P := V + t • u + (t ^ 2 / (4 * R)) • rot90 u) hu t (t ^ 2 / (4 * R)) (by module)
    rwa [hnorm, hy] at ht
  have h1 := hrel (4 * R)
  have h2 := hrel (8 * R)
  have h1' : κ * (32 * R ^ 2) - 8 * R = 0 := by
    have h4R : 4 * R ≠ 0 := by positivity
    rw [← h1]; field_simp [h4R]; ring
  have h2' : κ * (320 * R ^ 2) - 32 * R = 0 := by
    have h8R : 8 * R ≠ 0 := by positivity
    rw [← h2]; field_simp [h8R]; ring
  have hR0 : 48 * R = 0 := by linarith [h1', h2']
  linarith

/-- **Elliptic metric bisector vs. generalized circles (`main.tex` line 222)**: for `‖u‖ = 1`
and `0 < R₁ < R₂`, the elliptic metric bisector `focalEllipseLocus (V + R₁ • rot90 u)
(V + R₂ • rot90 u) (R₁ + R₂)` does not equal `genCircle V u κ` for any `κ : ℝ`. -/
theorem focalEllipseLocus_ne_genCircle {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₁₂ : R₁ < R₂) (κ : ℝ) :
    focalEllipseLocus (V + R₁ • rot90 u) (V + R₂ • rot90 u) (R₁ + R₂) ≠ genCircle V u κ := by
  intro heq
  have hR₂ : 0 < R₂ := hR₁.trans hR₁₂
  have hmem : ∀ t : ℝ, ellipticBisectorCurve V u R₁ R₂ t ∈ genCircle V u κ := fun t ↦ by
    rw [← heq]
    exact ellipticBisectorCurve_mem_focalEllipseLocus hu hR₁ hR₂ t
  have hrel : ∀ t : ℝ,
      κ * ((Real.sqrt (R₁ * R₂) * Real.sin t) ^ 2 +
        (((R₁ + R₂) / 2) * (1 - Real.cos t)) ^ 2) -
        2 * (((R₁ + R₂) / 2) * (1 - Real.cos t)) = 0 := by
    intro t
    have ht := hmem t
    rw [mem_genCircle_iff] at ht
    obtain ⟨_, hy, hnorm⟩ := coord_frame_props (V := V) (P := ellipticBisectorCurve V u R₁ R₂ t)
      hu (Real.sqrt (R₁ * R₂) * Real.sin t) (((R₁ + R₂) / 2) * (1 - Real.cos t))
      (by rw [ellipticBisectorCurve_def]; module)
    rwa [hnorm, hy] at ht
  have hpi := hrel Real.pi
  have hpi2 := hrel (Real.pi / 2)
  rw [Real.sin_pi, Real.cos_pi] at hpi
  rw [Real.sin_pi_div_two, Real.cos_pi_div_two] at hpi2
  have hsq : Real.sqrt (R₁ * R₂) ^ 2 = R₁ * R₂ := Real.sq_sqrt (mul_pos hR₁ hR₂).le
  have hpi' : κ * (R₁ + R₂) ^ 2 = 2 * (R₁ + R₂) := by linear_combination hpi
  have hκ_sum : κ * (R₁ + R₂) = 2 :=
    mul_right_cancel₀ (by positivity : R₁ + R₂ ≠ 0) (by linear_combination hpi')
  have hpi2' : κ * (4 * R₁ * R₂ + (R₁ + R₂) ^ 2) = 4 * (R₁ + R₂) := by
    linear_combination 4 * hpi2 - 4 * κ * hsq
  have hdiff_sq : 2 * (R₁ - R₂) ^ 2 = 0 := by
    linear_combination -(R₁ + R₂) * hpi2' + (4 * R₁ * R₂ + (R₁ + R₂) ^ 2) * hκ_sum
  linarith [sq_eq_zero_iff.mp (by linarith : (R₁ - R₂) ^ 2 = 0)]

/-- **Hyperbolic metric bisector vs. generalized circles (`main.tex` line 222)**: for `‖u‖ = 1`,
`0 < R₁`, `0 < R₂`, and `R₁ ≠ R₂`, the hyperbolic metric bisector
`hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂)` does not equal
`genCircle V u κ` for any `κ : ℝ`. -/
theorem hyperbolaBranchLocus_ne_genCircle {V u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hR₁₂ : R₁ ≠ R₂) (κ : ℝ) :
    hyperbolaBranchLocus (V + R₁ • rot90 u) (V - R₂ • rot90 u) (R₁ - R₂) ≠ genCircle V u κ := by
  intro heq
  have hmem : ∀ t : ℝ, hyperbolicBisectorCurve V u R₁ R₂ t ∈ genCircle V u κ := fun t ↦ by
    rw [← heq]
    exact hyperbolicBisectorCurve_mem_hyperbolaBranchLocus hu hR₁ hR₂ t
  have hrel : ∀ t : ℝ,
      κ * ((Real.sqrt (R₁ * R₂) * Real.sinh t) ^ 2 +
        (((R₁ - R₂) / 2) * (1 - Real.cosh t)) ^ 2) -
        2 * (((R₁ - R₂) / 2) * (1 - Real.cosh t)) = 0 := by
    intro t
    have ht := hmem t
    rw [mem_genCircle_iff] at ht
    obtain ⟨_, hy, hnorm⟩ := coord_frame_props (V := V) (P := hyperbolicBisectorCurve V u R₁ R₂ t)
      hu (Real.sqrt (R₁ * R₂) * Real.sinh t) (((R₁ - R₂) / 2) * (1 - Real.cosh t))
      (by rw [hyperbolicBisectorCurve_def]; module)
    rwa [hnorm, hy] at ht
  have h0' : ∃ t : ℝ, Real.cosh t = 2 := by
    refine ⟨Real.log (2 + Real.sqrt 3), ?_⟩
    have hpos : 0 < 2 + Real.sqrt 3 := by positivity
    have hinv : (2 + Real.sqrt 3)⁻¹ = 2 - Real.sqrt 3 := by
      have : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      exact inv_eq_of_mul_eq_one_right this
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]; ring
  have h1' : ∃ t : ℝ, Real.cosh t = 3 := by
    refine ⟨Real.log (3 + Real.sqrt 8), ?_⟩
    have hpos : 0 < 3 + Real.sqrt 8 := by positivity
    have hinv : (3 + Real.sqrt 8)⁻¹ = 3 - Real.sqrt 8 := by
      have : (3 + Real.sqrt 8) * (3 - Real.sqrt 8) = 1 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
      exact inv_eq_of_mul_eq_one_right this
    rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hpos, hinv]; ring
  rcases h0' with ⟨t₁, ht₁⟩
  rcases h1' with ⟨t₂, ht₂⟩
  have hsq : Real.sqrt (R₁ * R₂) ^ 2 = R₁ * R₂ := Real.sq_sqrt (mul_pos hR₁ hR₂).le
  have hs1 : Real.sinh t₁ ^ 2 = 3 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t₁, ht₁]
  have hs2 : Real.sinh t₂ ^ 2 = 8 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq t₂, ht₂]
  have e1 := hrel t₁
  have e2 := hrel t₂
  rw [mul_pow, hsq, hs1, ht₁] at e1
  rw [mul_pow, hsq, hs2, ht₂] at e2
  have e1' : κ * (3 * (R₁ * R₂) + ((R₁ - R₂) / 2) ^ 2) + (R₁ - R₂) = 0 := by linarith
  have e2' : κ * (8 * (R₁ * R₂) + (R₁ - R₂) ^ 2) + 2 * (R₁ - R₂) = 0 := by linarith
  have hκ0 : κ * (R₁ + R₂) ^ 2 = 0 := by linear_combination 2 * e2' - 4 * e1'
  have hκ : κ = 0 := (mul_eq_zero.mp hκ0).resolve_right (by positivity)
  rw [hκ, zero_mul, zero_add] at e2'
  exact hR₁₂ (sub_eq_zero.mp (by linarith))

/-! ### Non-Degenerate Concrete Witness for Theorem 3 -/

/-- **Non-vacuity witness for Theorem 3 (`main.tex` line 218)**: concrete Euclidean instantiation
at vertex `0` with tangent `e₀ = (1, 0)` witnessing non-degenerate conformal bisectors across all
three geometric configurations (line-circle, same-side circle-circle,
opposite-side circle-circle). -/
theorem conformalBisection_nonvacuous_witness :
    let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)
    IsConformalBisector 0 u 0 1 2⁻¹ ∧
      genCircle 0 u 2⁻¹ =
        (Sphere.mk (WithLp.toLp 2 (![0, 2] : Fin 2 → ℝ)) 2 : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsConformalBisector 0 u 1 3⁻¹ (3 / 2)⁻¹ ∧
      genCircle 0 u (3 / 2)⁻¹ =
        (Sphere.mk (WithLp.toLp 2 (![0, 3 / 2] : Fin 2 → ℝ)) (3 / 2) :
          Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsConformalBisector 0 u 1 (-3⁻¹) 3⁻¹ ∧
      genCircle 0 u 3⁻¹ =
        (Sphere.mk (WithLp.toLp 2 (![0, 3] : Fin 2 → ℝ)) 3 : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro u
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num [u]
    nlinarith [norm_nonneg u]
  have hsphere : ∀ r : ℝ, 0 < r → genCircle 0 u r⁻¹ =
      (Sphere.mk (WithLp.toLp 2 (![0, r] : Fin 2 → ℝ)) r : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun r hr ↦ by
      rw [genCircle_ne_zero_eq_sphere hu (inv_ne_zero hr.ne'), inv_inv, abs_inv, inv_inv,
        abs_of_pos hr, zero_add]
      congr 1; ext i; fin_cases i <;> simp [u]
  refine ⟨by simpa using conformalBisector_line_circle_radius (V := 0) hu zero_lt_one,
    hsphere 2 (by norm_num), ?_, hsphere (3 / 2) (by norm_num), ?_, hsphere 3 (by norm_num)⟩
  · have h := (conformalBisector_sameSide_harmonicMean (V := 0) hu zero_lt_one
      (by norm_num : (0 : ℝ) < 3)).1
    rw [inv_one] at h; rwa [show (2 * 1 * 3 / (1 + 3) : ℝ)⁻¹ = (3 / 2)⁻¹ by norm_num] at h
  · have h := (conformalBisector_oppSide_signedCurvature (V := 0) hu zero_lt_one
      (by norm_num : (0 : ℝ) < 3)).1
    rw [inv_one] at h; rwa [show ((1 - 3⁻¹) / 2 : ℝ) = 3⁻¹ by norm_num] at h

end Papers.arxiv_2206_09499
