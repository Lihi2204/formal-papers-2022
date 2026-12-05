module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Pointwise optimal
   multivariate spline method for recovery of twice differentiable functions on a simplex",
   arXiv:2212.11070, https://arxiv.org/abs/2212.11070v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11070.Auxiliary

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Properties of the Multivariate Error Function `E` (Theorem `Th2`)

This module formalizes Theorem `Th2` (`main.tex:333-343`, proved in Section 8,
`main.tex:776-853`): the multivariate Euler-spline error function
`errorFn T x = R² / 4 + ‖x - φ(x)‖² - (1 / 2) ‖x - c‖²` is `C¹` on `ℝ^d` with gradient
`∇E(x) = x + c - 2 φ(x)`, its gradient is `1`-Lipschitz on `ℝ^d`, hence `E ∈ W²(ℝ^d)` (and
`±E ∈ W²(P)` for every set `P`), and `E` vanishes together with its gradient at every vertex
of `T` (`I(E) = 0`).

## Main declarations

- `hasGradientAt_errorFn`, `gradient_errorFn`: `∇E(x) = x + c - 2 • projU T x`.
- `contDiff_errorFn`: `E ∈ C¹(ℝ^d)`.
- `gradient_errorFn_lipschitz`: `‖∇E(x) - ∇E(y)‖ ≤ ‖x - y‖` (eq. `gradient`).
- `errorFn_mem_W2Class_univ`, `errorFn_mem_W2Class`, `neg_errorFn_mem_W2Class`.
- `errorFn_vertex`, `gradient_errorFn_vertex`, `infoVec_errorFn`, `infoVec_neg_errorFn`.
- `thm_errorFn_properties`: bundled Theorem `Th2` (`main.tex:333`).
-/

public section

namespace Papers.arxiv_2212_11070

noncomputable section

open scoped RealInnerProductSpace

variable {d : ℕ}

/-- Quadratic remainder bound for the first-order Taylor expansion of `errorFn T`
(`main.tex:795-829`): `|E(u) - E(x) - ⟪x + c - 2 φ(x), u - x⟫| ≤ (5 / 2) ‖u - x‖²`. -/
private lemma abs_errorFn_sub_linear_le (T : SimplexD d) (x u : E d) :
    |errorFn T u - errorFn T x - ⟪x + T.circumcenter - (2 : ℝ) • projU T x, u - x⟫| ≤
      (5 / 2 : ℝ) * ‖u - x‖ ^ 2 := by
  set dx : E d := u - x
  set p : E d := x - projU T x
  set q : E d := projU T x - projU T u
  have huφ : u - projU T u = dx + p + q := by simp only [dx, p, q]; abel
  have huc : u - T.circumcenter = (x - T.circumcenter) + dx := by simp only [dx]; abel
  have hlin : x + T.circumcenter - (2 : ℝ) • projU T x =
      (2 : ℝ) • p - (x - T.circumcenter) := by
    simp only [p, two_smul]; abel
  have hdiff_eq :
      errorFn T u - errorFn T x - ⟪x + T.circumcenter - (2 : ℝ) • projU T x, dx⟫ =
      (1 / 2 : ℝ) * ‖dx‖ ^ 2 + ‖q‖ ^ 2 + 2 * ⟪dx, q⟫ + 2 * ⟪p, q⟫ := by
    rw [errorFn_def, errorFn_def, huφ, huc, hlin]
    have h1 : ‖dx + p + q‖ ^ 2 =
        ‖dx‖ ^ 2 + ‖p‖ ^ 2 + ‖q‖ ^ 2 + 2 * ⟪dx, p⟫ + 2 * ⟪dx, q⟫ + 2 * ⟪p, q⟫ := by
      rw [norm_add_sq_real (dx + p) q, norm_add_sq_real dx p, inner_add_left]
      ring
    have h2 : ‖(x - T.circumcenter) + dx‖ ^ 2 =
        ‖x - T.circumcenter‖ ^ 2 + 2 * ⟪x - T.circumcenter, dx⟫ + ‖dx‖ ^ 2 :=
      norm_add_sq_real (x - T.circumcenter) dx
    have h3 : ⟪(2 : ℝ) • p - (x - T.circumcenter), dx⟫ =
        2 * ⟪p, dx⟫ - ⟪x - T.circumcenter, dx⟫ := by
      rw [inner_sub_left, inner_smul_left]
      simp only [conj_trivial]
    have h4 : ⟪p, dx⟫ = ⟪dx, p⟫ := real_inner_comm dx p
    rw [h1, h2, h3, h4]
    ring
  set a : ℝ := ⟪u - projU T u, q⟫
  set b : ℝ := ⟪-p, q⟫
  have ha_le : a ≤ 0 := projU_inner_le_zero T u (projU_mem T x)
  have hb_le : b ≤ 0 := by
    have h := projU_inner_le_zero T x (projU_mem T u)
    have heq : b = ⟪x - projU T x, projU T u - projU T x⟫ := by
      simp only [b, p, q]
      have hq : projU T u - projU T x = -(projU T x - projU T u) := by abel
      rw [hq, inner_neg_left, inner_neg_right]
    linarith
  have ha_eq : a = ⟪dx, q⟫ + ⟪p, q⟫ + ‖q‖ ^ 2 := by
    simp only [a, huφ, inner_add_left, real_inner_self_eq_norm_sq]
  have hb_eq : b = -⟪p, q⟫ := by
    simp only [b, inner_neg_left]
  have hab_sum : a + b = ⟪dx, q⟫ + ‖q‖ ^ 2 := by linarith
  have hmain : errorFn T u - errorFn T x - ⟪x + T.circumcenter - (2 : ℝ) • projU T x, dx⟫ =
      (a - b) + (1 / 2 : ℝ) * ‖dx‖ ^ 2 + ⟪dx, q⟫ := by
    rw [hdiff_eq, ha_eq, hb_eq]
    ring
  have hq_le : ‖q‖ ≤ ‖dx‖ := by
    have h := lemma_phiLip T x u
    have hrev : ‖x - u‖ = ‖dx‖ := norm_sub_rev x u
    rwa [hrev] at h
  have hcs : |⟪dx, q⟫| ≤ ‖dx‖ ^ 2 := by
    calc |⟪dx, q⟫| ≤ ‖dx‖ * ‖q‖ := abs_real_inner_le_norm dx q
      _ ≤ ‖dx‖ * ‖dx‖ := mul_le_mul_of_nonneg_left hq_le (norm_nonneg dx)
      _ = ‖dx‖ ^ 2 := (sq ‖dx‖).symm
  have hneg_ab : -(a + b) ≤ ‖dx‖ ^ 2 := by
    have hq2 : 0 ≤ ‖q‖ ^ 2 := sq_nonneg _
    have h1 : -⟪dx, q⟫ ≤ |⟪dx, q⟫| := neg_le_abs _
    linarith
  have hab_diff : |a - b| ≤ -(a + b) := by
    rw [abs_le]
    constructor <;> linarith
  rw [hmain]
  calc |(a - b) + (1 / 2 : ℝ) * ‖dx‖ ^ 2 + ⟪dx, q⟫|
      ≤ |a - b| + |(1 / 2 : ℝ) * ‖dx‖ ^ 2| + |⟪dx, q⟫| := by
        calc |(a - b) + (1 / 2 : ℝ) * ‖dx‖ ^ 2 + ⟪dx, q⟫|
            ≤ |(a - b) + (1 / 2 : ℝ) * ‖dx‖ ^ 2| + |⟪dx, q⟫| := abs_add_le _ _
          _ ≤ |a - b| + |(1 / 2 : ℝ) * ‖dx‖ ^ 2| + |⟪dx, q⟫| := by
              linarith [abs_add_le (a - b) ((1 / 2 : ℝ) * ‖dx‖ ^ 2)]
    _ = |a - b| + (1 / 2 : ℝ) * ‖dx‖ ^ 2 + |⟪dx, q⟫| := by
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖dx‖ ^ 2)]
    _ ≤ ‖dx‖ ^ 2 + (1 / 2 : ℝ) * ‖dx‖ ^ 2 + ‖dx‖ ^ 2 := by linarith
    _ = (5 / 2 : ℝ) * ‖dx‖ ^ 2 := by ring

/-- The error function `errorFn T` has gradient `x + c - 2 φ(x)` at every `x ∈ ℝ^d`
(`main.tex:790`, eq. `grad_e`). -/
theorem hasGradientAt_errorFn (T : SimplexD d) (x : E d) :
    HasGradientAt (errorFn T) (x + T.circumcenter - (2 : ℝ) • projU T x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (5 / 2 : ℝ), by positivity, fun h hh ↦ ?_⟩
  simp only [dist_zero_right] at hh
  have hbound := abs_errorFn_sub_linear_le T x (x + h)
  have hsub : x + h - x = h := add_sub_cancel_left x h
  rw [hsub] at hbound
  simp only [Real.norm_eq_abs, InnerProductSpace.toDual_apply_apply]
  have h1 : (5 / 2 : ℝ) * ‖h‖ ^ 2 ≤ c * ‖h‖ := by
    have hle : (5 / 2 : ℝ) * ‖h‖ ≤ c := by linarith
    nlinarith [norm_nonneg h]
  exact le_trans hbound h1

/-- Explicit formula for the gradient of `errorFn T` (`main.tex:338`, eq. `grad_e`). -/
theorem gradient_errorFn (T : SimplexD d) (x : E d) :
    gradient (errorFn T) x = x + T.circumcenter - (2 : ℝ) • projU T x :=
  (hasGradientAt_errorFn T x).gradient

/-- `errorFn T` is differentiable everywhere on `ℝ^d`. -/
theorem differentiable_errorFn (T : SimplexD d) : Differentiable ℝ (errorFn T) :=
  fun x ↦ (hasGradientAt_errorFn T x).differentiableAt

/-- `errorFn T` is continuously differentiable (`C¹`) on `ℝ^d` (`main.tex:338`). -/
theorem contDiff_errorFn (T : SimplexD d) : ContDiff ℝ 1 (errorFn T) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨differentiable_errorFn T, ?_⟩
  have hfderiv : fderiv ℝ (errorFn T) =
      fun x ↦ (InnerProductSpace.toDual ℝ (E d)) (x + T.circumcenter - (2 : ℝ) • projU T x) := by
    ext x v
    rw [(hasGradientAt_errorFn T x).hasFDerivAt.fderiv]
  rw [hfderiv]
  exact (InnerProductSpace.toDual ℝ (E d)).continuous.comp
    ((continuous_id.add continuous_const).sub ((continuous_projU T).const_smul (2 : ℝ)))

/-- The gradient of `errorFn T` is `1`-Lipschitz on `ℝ^d` (`main.tex:340`, eq. `gradient`). -/
theorem gradient_errorFn_lipschitz (T : SimplexD d) (x y : E d) :
    ‖gradient (errorFn T) x - gradient (errorFn T) y‖ ≤ ‖x - y‖ := by
  rw [gradient_errorFn, gradient_errorFn]
  have hdiff : (x + T.circumcenter - (2 : ℝ) • projU T x) -
      (y + T.circumcenter - (2 : ℝ) • projU T y) =
      (x - y) + (2 : ℝ) • (projU T y - projU T x) := by
    simp only [smul_sub]; abel
  rw [hdiff]
  have hx : ⟪x - projU T x, projU T y - projU T x⟫ ≤ 0 :=
    projU_inner_le_zero T x (projU_mem T y)
  have hy : ⟪y - projU T y, projU T x - projU T y⟫ ≤ 0 :=
    projU_inner_le_zero T y (projU_mem T x)
  have hsq : ‖(x - y) + (2 : ℝ) • (projU T y - projU T x)‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      inner_smul_right]
    have hid : ⟪x - y, projU T y - projU T x⟫ + ‖projU T y - projU T x‖ ^ 2 =
        ⟪x - projU T x, projU T y - projU T x⟫ + ⟪y - projU T y, projU T x - projU T y⟫ := by
      have h1 : x - y = (x - projU T x) - (y - projU T y) - (projU T y - projU T x) := by abel
      have h2 : ⟪y - projU T y, projU T y - projU T x⟫ =
          -⟪y - projU T y, projU T x - projU T y⟫ := by
        have hneg : projU T y - projU T x = -(projU T x - projU T y) := by abel
        rw [hneg, inner_neg_right]
      rw [h1, inner_sub_left, inner_sub_left, h2, real_inner_self_eq_norm_sq]
      ring
    linarith
  nlinarith [norm_nonneg ((x - y) + (2 : ℝ) • (projU T y - projU T x)), norm_nonneg (x - y)]

/-- `errorFn T` belongs to `W²(ℝ^d)` (`main.tex:342`). -/
theorem errorFn_mem_W2Class_univ (T : SimplexD d) :
    errorFn T ∈ W2Class (Set.univ : Set (E d)) :=
  prop_W2_univ (contDiff_errorFn T) (gradient_errorFn_lipschitz T)

/-- `errorFn T` belongs to `W²(P)` for every subset `P ⊆ ℝ^d`. -/
theorem errorFn_mem_W2Class (T : SimplexD d) (P : Set (E d)) :
    errorFn T ∈ W2Class P := by
  have huniv := errorFn_mem_W2Class_univ T
  rw [mem_W2Class_iff] at huniv ⊢
  exact ⟨huniv.1.mono (Set.subset_univ P), fun x _ y _ hxy ↦ huniv.2 x trivial y trivial hxy⟩

/-- `-errorFn T` has gradient `-(x + c - 2 φ(x))` at every `x ∈ ℝ^d`. -/
lemma hasGradientAt_neg_errorFn (T : SimplexD d) (x : E d) :
    HasGradientAt (-errorFn T) (-(x + T.circumcenter - (2 : ℝ) • projU T x)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  simpa [map_neg] using (hasGradientAt_errorFn T x).hasFDerivAt.neg

/-- `-errorFn T` belongs to `W²(P)` for every subset `P ⊆ ℝ^d` (`main.tex:970`). -/
theorem neg_errorFn_mem_W2Class (T : SimplexD d) (P : Set (E d)) :
    (-errorFn T) ∈ W2Class P := by
  have huniv : (-errorFn T) ∈ W2Class (Set.univ : Set (E d)) := by
    have hcd : ContDiff ℝ 1 (-errorFn T) := (contDiff_errorFn T).neg
    apply prop_W2_univ hcd
    intro x y
    have hgx : gradient (-errorFn T) x = -gradient (errorFn T) x := by
      rw [(hasGradientAt_neg_errorFn T x).gradient, gradient_errorFn]
    have hgy : gradient (-errorFn T) y = -gradient (errorFn T) y := by
      rw [(hasGradientAt_neg_errorFn T y).gradient, gradient_errorFn]
    rw [hgx, hgy, neg_sub_neg, norm_sub_rev]
    exact gradient_errorFn_lipschitz T x y
  rw [mem_W2Class_iff] at huniv ⊢
  exact ⟨huniv.1.mono (Set.subset_univ P), fun x _ y _ hxy ↦ huniv.2 x trivial y trivial hxy⟩

/-- `errorFn T` vanishes at every vertex of `T` (`main.tex:342`). -/
theorem errorFn_vertex (T : SimplexD d) (i : Fin (d + 1)) :
    errorFn T (T.points i) = 0 := by
  rw [errorFn_def, projU_vertex]
  have hsub : T.points i - (halfSimplex T).points i =
      (1 / 2 : ℝ) • (T.points i - T.circumcenter) := by
    simp only [halfSimplex_points, smul_add, smul_sub]
    ext k; simp; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
    norm_vertex_sub_circumcenter]
  ring

/-- `∇E` vanishes at every vertex of `T` (`main.tex:342`). -/
theorem gradient_errorFn_vertex (T : SimplexD d) (i : Fin (d + 1)) :
    gradient (errorFn T) (T.points i) = 0 := by
  rw [gradient_errorFn, projU_vertex, halfSimplex_points]
  ext k
  simp
  ring

/-- `gradientWithin (errorFn T) P x = gradient (errorFn T) x` whenever
`UniqueDiffWithinAt ℝ P x`. -/
lemma gradientWithin_errorFn_eq (T : SimplexD d) {P : Set (E d)} {x : E d}
    (huniq : UniqueDiffWithinAt ℝ P x) :
    gradientWithin (errorFn T) P x = gradient (errorFn T) x := by
  rw [gradientWithin, gradient,
    ((hasGradientAt_errorFn T x).hasFDerivAt.hasFDerivWithinAt).fderivWithin huniq,
    (hasGradientAt_errorFn T x).hasFDerivAt.fderiv]

/-- `errorFn T` has zero information vector `I(E) = 0` on any convex domain `P ⊇ T`
(`main.tex:970`). -/
theorem infoVec_errorFn (T : SimplexD d) {P : Set (E d)} (hP : Convex ℝ P)
    (hTP : simplexSet T ⊆ P) :
    infoVec T P (errorFn T) = 0 := by
  have huniq : UniqueDiffOn ℝ P := uniqueDiffOn_of_convex_superset_simplex T hP hTP
  ext i : 2
  · simp [errorFn_vertex]
  · simp only [infoVec_snd, Prod.snd_zero, Pi.zero_apply]
    rw [gradientWithin_errorFn_eq T (huniq (T.points i) (hTP (vertex_mem_simplexSet T i))),
      gradient_errorFn_vertex]

/-- `-errorFn T` also has zero information vector `I(-E) = 0` on any convex domain `P ⊇ T`
(`main.tex:970`). -/
theorem infoVec_neg_errorFn (T : SimplexD d) {P : Set (E d)} (hP : Convex ℝ P)
    (hTP : simplexSet T ⊆ P) :
    infoVec T P (-errorFn T) = 0 := by
  have huniq : UniqueDiffOn ℝ P := uniqueDiffOn_of_convex_superset_simplex T hP hTP
  ext i : 2
  · simp [errorFn_vertex]
  · simp only [infoVec_snd, Prod.snd_zero, Pi.zero_apply]
    have hgrad_w : gradientWithin (-errorFn T) P (T.points i) =
        gradient (-errorFn T) (T.points i) := by
      rw [gradientWithin, gradient,
        ((hasGradientAt_neg_errorFn T (T.points i)).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (huniq (T.points i) (hTP (vertex_mem_simplexSet T i))),
        (hasGradientAt_neg_errorFn T (T.points i)).hasFDerivAt.fderiv]
    rw [hgrad_w, (hasGradientAt_neg_errorFn T (T.points i)).gradient, ← gradient_errorFn,
      gradient_errorFn_vertex, neg_zero]

/-- Theorem `Th2` (`main.tex:333-343`): bundled statement of all regularity, gradient,
Lipschitz, `W²`, and vanishing properties of the error function `errorFn T`. -/
theorem thm_errorFn_properties (T : SimplexD d) :
    ContDiff ℝ 1 (errorFn T) ∧
    (∀ x : E d, gradient (errorFn T) x = x + T.circumcenter - (2 : ℝ) • projU T x) ∧
    (∀ x y : E d, ‖gradient (errorFn T) x - gradient (errorFn T) y‖ ≤ ‖x - y‖) ∧
    errorFn T ∈ W2Class (Set.univ : Set (E d)) ∧
    (∀ i : Fin (d + 1), errorFn T (T.points i) = 0 ∧ gradient (errorFn T) (T.points i) = 0) :=
  ⟨contDiff_errorFn T, gradient_errorFn T, gradient_errorFn_lipschitz T,
    errorFn_mem_W2Class_univ T, fun i ↦ ⟨errorFn_vertex T i, gradient_errorFn_vertex T i⟩⟩

end

end Papers.arxiv_2212_11070
