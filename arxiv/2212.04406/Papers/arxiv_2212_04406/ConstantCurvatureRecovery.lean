module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpaceForm.ModelMetric
public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine
public import Papers.arxiv_2212_04406.MasterEquation

/-!
# Constant-Curvature Laws of Cosines and Geodesic Bisection Curvature Recovery

Formalization of Sections 2.1.1–2.1.2 (Eqs. (8)–(11) and Figures `\ref{fig:tikzTriang}` &
`\ref{fig:embedded}`) of `main.tex` (J.F. Du Plessis and Xerxes D.
Arsiwalla, *A Cosine Rule-Based Discrete Sectional Curvature for Graphs*):

1. **Constant-curvature geometric laws of cosines** (Section 2.1.1, Eqs. (8)–(11), completing
   Erratum 1 item 4): exact cosine laws and vanishing of
   `Papers.arxiv_2212_04406.unifiedCosRuleResidual` on `EuclideanSpace ℝ (Fin n)` ($K = 0$),
   `SpaceForm.SphereSpace n K` ($K > 0$), and `SpaceForm.HyperbolicSpace n K` ($K < 0$).
2. **Geodesic segment cutting and isosceles midpoint bisection** (Section 2.1.2,
   Figs. `\ref{fig:tikzTriang}` & `\ref{fig:embedded}`): cutting the longer leg of an arbitrary
   triangle to form an isosceles triangle, bisecting the base at its geodesic midpoint to obtain two
   right-angled geodesic triangles, and proving exact recovery
   `Papers.arxiv_2212_04406.isoscelesBisectionCurvature p q r m = K` in all three
   constant-curvature model spaces, together with concrete non-vacuity witnesses on $S^2(1)$,
   $\mathbb{R}^2$, and $\mathbb{H}^2(-1)$.

## Main declarations

- **Geometric cosine laws**:
  - `Papers.arxiv_2212_04406.sphereVertexAngle`,
    `Papers.arxiv_2212_04406.hyperbolicVertexAngle`,
    `Papers.arxiv_2212_04406.euclidean_law_of_cosines`,
    `Papers.arxiv_2212_04406.sphereSpace_law_of_cosines`,
    `Papers.arxiv_2212_04406.sphereSpace_unifiedCosRuleResidual_eq_zero`,
    `Papers.arxiv_2212_04406.hyperbolicSpace_law_of_cosines`,
    `Papers.arxiv_2212_04406.hyperbolicSpace_unifiedCosRuleResidual_eq_zero`.
- **Geodesic cutting, midpoint bisection, and exact curvature recovery**:
  - `Papers.arxiv_2212_04406.IsIsoscelesGeodesicBisection`,
    `Papers.arxiv_2212_04406.isoscelesBisectionCurvature`,
    `Papers.arxiv_2212_04406.euclidean_exists_segment_cut`,
    `Papers.arxiv_2212_04406.euclidean_isoscelesBisectionCurvature_eq_zero`,
    `Papers.arxiv_2212_04406.euclidean_exists_cut_bisection_recovery`,
    `Papers.arxiv_2212_04406.sphereSpace_exists_segment_cut`,
    `Papers.arxiv_2212_04406.sphereSpace_isoscelesBisectionCurvature_eq`,
    `Papers.arxiv_2212_04406.sphereSpace_isStrictTriangle_and_perim_of_linearIndependent`,
    `Papers.arxiv_2212_04406.sphereSpace_exists_cut_bisection_recovery`,
    `Papers.arxiv_2212_04406.hyperbolicSpace_exists_segment_cut`,
    `Papers.arxiv_2212_04406.hyperbolicSpace_isoscelesBisectionCurvature_eq`,
    `Papers.arxiv_2212_04406.hyperbolicSpace_exists_cut_bisection_recovery`.

## Source correspondence

Read against `main.tex`:
- Section `\ref{sec:Riem}`, Eqs. (8)–(11) & Erratum 1 item 4: `euclidean_law_of_cosines`,
  `sphereSpace_law_of_cosines`, `hyperbolicSpace_law_of_cosines`.
- Section 2.1.2, Figs. `\ref{fig:tikzTriang}` & `\ref{fig:embedded}`: geodesic segment cutting,
  isosceles midpoint bisection, and exact recovery across `SphereSpace`, `EuclideanSpace`, and
  `HyperbolicSpace`.

## Formalization Notes

1. **Hyperbolic law of cosines sign (Eq. (10), line 142)**: `hyperbolicSpace_law_of_cosines`
   and `hyperbolicSpace_unifiedCosRuleResidual_eq_zero` supply the repaired minus-sign geometric
   hyperbolic law of cosines on `SpaceForm.HyperbolicSpace n K` ($K < 0$).
-/

public section
noncomputable section

open Filter Metric Set
open scoped Topology InnerProductSpace RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2212_04406

/-! ### 1. Constant-Curvature Geometric Laws of Cosines (Section 2.1.1, Eqs. (8)–(11)) -/

section CosineLaws

/-- Intrinsic spherical angle at vertex `p` between the great-circle arcs `p → q` and `p → r`
in `SpaceForm.SphereSpace n K`. -/
@[expose] def sphereVertexAngle {n : ℕ} {K : ℝ} (p q r : SpaceForm.SphereSpace n K) : ℝ :=
  InnerProductGeometry.sphericalAngle q.val p.val r.val

/-- Definitional unfolding of `sphereVertexAngle`. -/
lemma sphereVertexAngle_def {n : ℕ} {K : ℝ} (p q r : SpaceForm.SphereSpace n K) :
    sphereVertexAngle p q r = InnerProductGeometry.sphericalAngle q.val p.val r.val := by rfl

/-- Symmetry of `sphereVertexAngle` in its outer vertices. -/
theorem sphereVertexAngle_comm {n : ℕ} {K : ℝ} (p q r : SpaceForm.SphereSpace n K) :
    sphereVertexAngle p q r = sphereVertexAngle p r q :=
  InnerProductGeometry.sphericalAngle_comm q.val p.val r.val

/-- Bounds `0 ≤ sphereVertexAngle p q r ≤ π`. -/
theorem sphereVertexAngle_mem_Icc {n : ℕ} {K : ℝ} (p q r : SpaceForm.SphereSpace n K) :
    sphereVertexAngle p q r ∈ Icc 0 Real.pi :=
  ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩

/-- Intrinsic hyperbolic angle at vertex `p` between the geodesic rays `p → q` and `p → r`
in `SpaceForm.HyperbolicSpace n K`. -/
@[expose] def hyperbolicVertexAngle {n : ℕ} {K : ℝ}
    (p q r : SpaceForm.HyperbolicSpace n K) : ℝ :=
  TauCeti.Hyperboloid.hyperboloidAngle p.toHyperboloid q.toHyperboloid r.toHyperboloid

/-- Definitional unfolding of `hyperbolicVertexAngle`. -/
lemma hyperbolicVertexAngle_def {n : ℕ} {K : ℝ} (p q r : SpaceForm.HyperbolicSpace n K) :
    hyperbolicVertexAngle p q r =
      TauCeti.Hyperboloid.hyperboloidAngle p.toHyperboloid q.toHyperboloid r.toHyperboloid := by
  rfl

/-- Symmetry of `hyperbolicVertexAngle` in its outer vertices. -/
theorem hyperbolicVertexAngle_comm {n : ℕ} {K : ℝ} (p q r : SpaceForm.HyperbolicSpace n K) :
    hyperbolicVertexAngle p q r = hyperbolicVertexAngle p r q :=
  TauCeti.Hyperboloid.hyperboloidAngle_comm p.toHyperboloid q.toHyperboloid r.toHyperboloid

/-- Bounds `0 ≤ hyperbolicVertexAngle p q r ≤ π`. -/
theorem hyperbolicVertexAngle_mem_Icc {n : ℕ} {K : ℝ} (p q r : SpaceForm.HyperbolicSpace n K) :
    hyperbolicVertexAngle p q r ∈ Icc 0 Real.pi :=
  TauCeti.Hyperboloid.hyperboloidAngle_mem_Icc p.toHyperboloid q.toHyperboloid r.toHyperboloid

/-- **Euclidean law of cosines** (`K = 0`, Eq. (8)) on `EuclideanSpace ℝ (Fin n)`. -/
theorem euclidean_law_of_cosines {n : ℕ} (p q r : EuclideanSpace ℝ (Fin n)) :
    dist q r ^ 2 =
      dist p q ^ 2 + dist p r ^ 2 - 2 * dist p q * dist p r * Real.cos (∠ q p r) := by
  rw [dist_comm p q, dist_comm p r, dist_eq_norm_vsub, dist_eq_norm_vsub, dist_eq_norm_vsub,
    EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub, vsub_eq_sub,
    show q - r = (q - p) - (r - p) by abel, norm_sub_sq_real,
    ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
  ring

private lemma sphere_sqrt_mul_dist_eq_angle {n : ℕ} {K : ℝ} (hK : 0 < K)
    (x y : SpaceForm.SphereSpace n K) :
    Real.sqrt K * dist x y = InnerProductGeometry.angle x.val.1 y.val.1 := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos hK,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hK).ne', InnerProductGeometry.angle,
    x.norm_val, y.norm_val, mul_one, div_one]

/-- **Spherical law of cosines** (`0 < K`, Eq. (9)) on `SpaceForm.SphereSpace n K`, holding
unconditionally for all triples `(p, q, r)`. -/
theorem sphereSpace_law_of_cosines {n : ℕ} {K : ℝ} (hK : 0 < K)
    (p q r : SpaceForm.SphereSpace n K) :
    Real.cos (Real.sqrt K * dist q r) =
      Real.cos (Real.sqrt K * dist p q) * Real.cos (Real.sqrt K * dist p r) +
        Real.sin (Real.sqrt K * dist p q) * Real.sin (Real.sqrt K * dist p r) *
          Real.cos (sphereVertexAngle p q r) := by
  have norm_proj : ∀ x y : SpaceForm.SphereSpace n K,
      ‖y.val.1 - ⟪x.val.1, y.val.1⟫ • x.val.1‖ = Real.sin (Real.sqrt K * dist x y) := by
    intro x y
    have hsq : ‖y.val.1 - ⟪x.val.1, y.val.1⟫ • x.val.1‖ ^ 2 =
        Real.sin (Real.sqrt K * dist x y) ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
        x.norm_val, y.norm_val,
        ← SpaceForm.SphereSpace.cos_sqrt_mul_dist hK x y,
        ← SpaceForm.SphereSpace.cos_sqrt_mul_dist hK y x, dist_comm y x]
      have hsc := Real.sin_sq_add_cos_sq (Real.sqrt K * dist x y)
      nlinarith [sq_abs (Real.cos (Real.sqrt K * dist x y))]
    have hsin : 0 ≤ Real.sin (Real.sqrt K * dist x y) := by
      rw [sphere_sqrt_mul_dist_eq_angle hK]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _)
    nlinarith [norm_nonneg (y.val.1 - ⟪x.val.1, y.val.1⟫ • x.val.1)]
  have hexp : ⟪q.val.1 - ⟪p.val.1, q.val.1⟫ • p.val.1,
      r.val.1 - ⟪p.val.1, r.val.1⟫ • p.val.1⟫ =
      ⟪q.val.1, r.val.1⟫ - ⟪p.val.1, q.val.1⟫ * ⟪p.val.1, r.val.1⟫ := by
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, p.norm_val, real_inner_comm q.val.1 p.val.1]
    ring
  have hcos : ⟪q.val.1 - ⟪p.val.1, q.val.1⟫ • p.val.1,
      r.val.1 - ⟪p.val.1, r.val.1⟫ • p.val.1⟫ =
      Real.sin (Real.sqrt K * dist p q) * Real.sin (Real.sqrt K * dist p r) *
        Real.cos (sphereVertexAngle p q r) := by
    rw [sphereVertexAngle_def, InnerProductGeometry.sphericalAngle_def,
      ← InnerProductGeometry.cos_angle_mul_norm_mul_norm, norm_proj p q, norm_proj p r]
    ring
  rw [SpaceForm.SphereSpace.cos_sqrt_mul_dist hK q r,
    SpaceForm.SphereSpace.cos_sqrt_mul_dist hK p q,
    SpaceForm.SphereSpace.cos_sqrt_mul_dist hK p r]
  linarith

/-- Vanishing of the unified cosine-rule residual (`Eq. (11)`) on `SpaceForm.SphereSpace n K`
for `0 < K`. -/
theorem sphereSpace_unifiedCosRuleResidual_eq_zero {n : ℕ} {K : ℝ} (hK : 0 < K)
    (p q r : SpaceForm.SphereSpace n K) :
    unifiedCosRuleResidual (dist p q) (dist p r) (dist q r) (sphereVertexAngle p q r) K = 0 := by
  rw [unifiedCosRuleResidual_of_nonneg hK.le, mul_comm (dist q r), mul_comm (dist p q),
    mul_comm (dist p r), sphereSpace_law_of_cosines hK p q r, sub_self]

/-- **Repaired hyperbolic law of cosines** (`K < 0`, Eq. (10) with minus sign, completing Erratum 1
item 4) on `SpaceForm.HyperbolicSpace n K`. -/
theorem hyperbolicSpace_law_of_cosines {n : ℕ} {K : ℝ} (hK : K < 0)
    (p q r : SpaceForm.HyperbolicSpace n K) :
    Real.cosh (Real.sqrt (-K) * dist q r) =
      Real.cosh (Real.sqrt (-K) * dist p q) * Real.cosh (Real.sqrt (-K) * dist p r) -
        Real.sinh (Real.sqrt (-K) * dist p q) * Real.sinh (Real.sqrt (-K) * dist p r) *
          Real.cos (hyperbolicVertexAngle p q r) := by
  have hs := (Real.sqrt_pos.mpr (neg_pos.mpr hK)).ne'
  have hd (x y : SpaceForm.HyperbolicSpace n K) :
      Real.sqrt (-K) * dist x y =
        TauCeti.Hyperboloid.hyperboloidDist x.toHyperboloid y.toHyperboloid := by
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hK, mul_div_cancel₀ _ hs,
      TauCeti.HyperboloidSpace.dist_eq, ← SpaceForm.HyperbolicSpace.toHyperboloid_def,
      ← SpaceForm.HyperbolicSpace.toHyperboloid_def]
  rw [hd q r, hd p q, hd p r, hyperbolicVertexAngle_def]
  exact TauCeti.Hyperboloid.cosh_hyperboloidDist_eq_first_law_of_cosines
    p.toHyperboloid q.toHyperboloid r.toHyperboloid

/-- Vanishing of the unified cosine-rule residual (`Eq. (11)`) on `SpaceForm.HyperbolicSpace n K`
for `K < 0`. -/
theorem hyperbolicSpace_unifiedCosRuleResidual_eq_zero {n : ℕ} {K : ℝ} (hK : K < 0)
    (p q r : SpaceForm.HyperbolicSpace n K) :
    unifiedCosRuleResidual (dist p q) (dist p r) (dist q r)
      (hyperbolicVertexAngle p q r) K = 0 := by
  rw [unifiedCosRuleResidual_of_neg hK, mul_comm (dist q r), mul_comm (dist p q),
    mul_comm (dist p r), hyperbolicSpace_law_of_cosines hK p q r, sub_self]

end CosineLaws

/-! ### 2. Geodesic Segment Cutting, Isosceles Midpoint Bisection, and Exact Curvature Recovery -/

section GeodesicBisectionRecovery

/-- An **isosceles geodesic bisection** `(p, q, r; m)` in a metric space `X`: the apex `p` is
equidistant from `q` and `r`, and `m` is a metric midpoint dividing the base `q r` in half
(Figures `\ref{fig:tikzTriang}` and `\ref{fig:embedded}`). -/
@[expose] def IsIsoscelesGeodesicBisection {X : Type*} [PseudoMetricSpace X] (p q r m : X) : Prop :=
  dist p q = dist p r ∧ dist q m = dist q r / 2 ∧ dist m r = dist q r / 2

/-- Definitional unfolding of `IsIsoscelesGeodesicBisection`. -/
lemma isIsoscelesGeodesicBisection_def {X : Type*} [PseudoMetricSpace X] (p q r m : X) :
    IsIsoscelesGeodesicBisection p q r m =
      (dist p q = dist p r ∧ dist q m = dist q r / 2 ∧ dist m r = dist q r / 2) := by rfl

/-- The discrete sectional curvature estimate computed from an isosceles geodesic bisection
`(p, q, r; m)` with legs `a = dist p m`, `b = dist q r / 2`, and hypotenuse `c = dist p q`. -/
@[expose] def isoscelesBisectionCurvature {X : Type*} [PseudoMetricSpace X] (p q r m : X) : ℝ :=
  discreteSectionalCurvature (dist p m) (dist q r / 2) (dist p q)

/-- Definitional unfolding of `isoscelesBisectionCurvature`. -/
lemma isoscelesBisectionCurvature_def {X : Type*} [PseudoMetricSpace X] (p q r m : X) :
    isoscelesBisectionCurvature p q r m =
      discreteSectionalCurvature (dist p m) (dist q r / 2) (dist p q) := by rfl

/-! #### 2.1 Euclidean space `EuclideanSpace ℝ (Fin n)` (`K = 0`) -/

/-- Geodesic segment cutting in `EuclideanSpace ℝ (Fin n)`: for `0 ≤ t ≤ dist p r`, there exists
`r'` on `segment ℝ p r` at distance `t` from `p` and `dist p r - t` from `r`. -/
theorem euclidean_exists_segment_cut {n : ℕ} (p r : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ dist p r) :
    ∃ r' ∈ segment ℝ p r, dist p r' = t ∧ dist r' r = dist p r - t := by
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := r)) with h0 | hpos
  · have ht' : t = 0 := le_antisymm (ht.trans h0.symm.le) ht0
    exact ⟨p, left_mem_segment ℝ p r, by simp [ht'], by simp [← h0, ht']⟩
  · set s := t / dist p r
    have hs0 : 0 ≤ s := div_nonneg ht0 hpos.le
    have hs1 : s ≤ 1 := (div_le_one hpos).mpr ht
    refine ⟨AffineMap.lineMap p r s, lineMap_mem_segment ℝ p r ⟨hs0, hs1⟩, ?_, ?_⟩
    · rw [dist_eq_norm, AffineMap.lineMap_apply_module',
        show p - (s • (r - p) + p) = -(s • (r - p)) by abel, norm_neg, norm_smul,
        Real.norm_of_nonneg hs0, ← dist_eq_norm, dist_comm, div_mul_cancel₀ _ hpos.ne']
    · rw [dist_eq_norm, AffineMap.lineMap_apply_module',
        show s • (r - p) + p - r = (s - 1) • (r - p) by module, norm_smul,
        Real.norm_of_nonpos (sub_nonpos.mpr hs1), neg_sub, ← dist_eq_norm, dist_comm,
        sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']

/-- Apollonius / Euclidean median identity for `midpoint ℝ q r`. -/
theorem euclidean_median_sq_identity {n : ℕ} (p q r : EuclideanSpace ℝ (Fin n)) :
    dist p q ^ 2 + dist p r ^ 2 =
      2 * dist p (midpoint ℝ q r) ^ 2 + 2 * (dist q r / 2) ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, dist_eq_norm, div_pow, midpoint_eq_smul_add,
    invOf_eq_inv, smul_add, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    show p - ((2 : ℝ)⁻¹ • q + (2 : ℝ)⁻¹ • r) =
      (2 : ℝ)⁻¹ • (p - q) + (2 : ℝ)⁻¹ • (p - r) by module]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm q p, real_inner_comm r p,
    real_inner_comm r q]
  ring

/-- Characterization of the metric midpoint in `EuclideanSpace ℝ (Fin n)` via the parallelogram
law. -/
private lemma euclidean_eq_midpoint_of_dist {n : ℕ} {q r m : EuclideanSpace ℝ (Fin n)}
    (hqm : dist q m = dist q r / 2) (hmr : dist m r = dist q r / 2) :
    m = midpoint ℝ q r := by
  have hsq : dist m (midpoint ℝ q r) ^ 2 = 0 := by
    have hmed := euclidean_median_sq_identity m q r
    rw [dist_comm m q, hqm, hmr] at hmed
    linarith
  exact eq_of_dist_eq_zero (sq_eq_zero_iff.mp hsq)

/-- Midpoint right-angle orthogonality in `EuclideanSpace ℝ (Fin n)`: for an isosceles triangle
(`dist p q = dist p r`), the median from `p` to `midpoint ℝ q r` is perpendicular to the base. -/
theorem euclidean_midpoint_angle_eq_pi_div_two {n : ℕ} {p q r : EuclideanSpace ℝ (Fin n)}
    (hiso : dist p q = dist p r) :
    ∠ p (midpoint ℝ q r) q = Real.pi / 2 := by
  rw [EuclideanGeometry.angle, vsub_eq_sub, vsub_eq_sub]
  refine (InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two _ _).mp ?_
  have hnorm : ‖p - q‖ ^ 2 = ‖p - r‖ ^ 2 := by
    rw [← dist_eq_norm, ← dist_eq_norm, hiso]
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq] at hnorm
  simp only [inner_sub_left, inner_sub_right, real_inner_comm q p, real_inner_comm r p] at hnorm
  rw [midpoint_eq_smul_add, invOf_eq_inv, smul_add]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm q p, real_inner_comm r p,
    real_inner_comm r q]
  linarith

/-- **Exact zero-curvature recovery in Euclidean space**: for any strict isosceles triangle
bisected at its metric midpoint `m`, `isoscelesBisectionCurvature p q r m = 0`. -/
theorem euclidean_isoscelesBisectionCurvature_eq_zero {n : ℕ}
    {p q r m : EuclideanSpace ℝ (Fin n)}
    (hbis : IsIsoscelesGeodesicBisection p q r m)
    (htri : IsStrictTriangle (dist p q) (dist p r) (dist q r)) :
    isoscelesBisectionCurvature p q r m = 0 := by
  rcases hbis with ⟨hiso, hqm, hmr⟩
  have hm : m = midpoint ℝ q r := euclidean_eq_midpoint_of_dist hqm hmr
  have hpyth : dist p q ^ 2 = dist p m ^ 2 + (dist q r / 2) ^ 2 := by
    have hmed := euclidean_median_sq_identity p q r
    rw [← hm, ← hiso] at hmed
    linarith
  rcases isStrictTriangle_iff.mp htri with ⟨hpq, _, hqr, _, _, hlt⟩
  have hpm_pos : 0 < dist p m := by
    by_contra hle
    have h0 : dist p m = 0 := le_antisymm (not_lt.mp hle) dist_nonneg
    rw [h0, zero_pow two_ne_zero, zero_add] at hpyth
    have heq : dist p q = dist q r / 2 := by nlinarith
    linarith
  have hsub_tri : IsStrictTriangle (dist p m) (dist q r / 2) (dist p q) := by
    refine isStrictTriangle_iff.mpr ⟨hpm_pos, half_pos hqr, hpq, ?_, ?_, ?_⟩
    · nlinarith [mul_pos hpm_pos (half_pos hqr)]
    · nlinarith [mul_pos hpm_pos hpq]
    · nlinarith [mul_pos (half_pos hqr) hpq]
  exact (discreteSectionalCurvature_eq_zero_iff hsub_tri).mpr hpyth

/-- **Full Euclidean cut-and-bisect recovery** (Figs. `\ref{fig:tikzTriang}` &
`\ref{fig:embedded}`): any strict Euclidean triangle `(p, q, r)` with `dist p q ≤ dist p r` can be
cut along `[p, r]` to an isosceles triangle `(p, q, r')` and bisected at `m ∈ [q, r']` to form
right-angled triangles recovering `isoscelesBisectionCurvature p q r' m = 0`. -/
theorem euclidean_exists_cut_bisection_recovery {n : ℕ}
    {p q r : EuclideanSpace ℝ (Fin n)}
    (htri : IsStrictTriangle (dist p q) (dist p r) (dist q r))
    (hle : dist p q ≤ dist p r) :
    ∃ r' ∈ segment ℝ p r, ∃ m ∈ segment ℝ q r',
      dist p r' = dist p q ∧ dist r' r = dist p r - dist p q ∧
      IsIsoscelesGeodesicBisection p q r' m ∧
      ∠ p m q = Real.pi / 2 ∧
      isoscelesBisectionCurvature p q r' m = 0 := by
  rcases isStrictTriangle_iff.mp htri with ⟨hpq, hpr, hqr, hqr_lt, hpr_lt, hpq_lt⟩
  rcases euclidean_exists_segment_cut p r hpq.le hle with ⟨r', hr'_seg, hpr', hrr'⟩
  rcases euclidean_exists_segment_cut q r' (by positivity)
    (half_le_self dist_nonneg) with ⟨m, hm_seg, hqm, hmr'⟩
  have hmr'' : dist m r' = dist q r' / 2 := by linarith
  have hbis : IsIsoscelesGeodesicBisection p q r' m := ⟨hpr'.symm, hqm, hmr''⟩
  have hm_eq : m = midpoint ℝ q r' := euclidean_eq_midpoint_of_dist hqm hmr''
  have hqr'_pos : 0 < dist q r' := by
    by_contra hle0
    have h0 : dist q r' = 0 := le_antisymm (not_lt.mp hle0) dist_nonneg
    have hqr'_eq : q = r' := eq_of_dist_eq_zero h0
    subst hqr'_eq
    linarith
  have hqr'_lt : dist q r' < dist p q + dist p r' := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hr'_eq : r' = r := by
        rw [dist_comm] at hrr'
        exact (eq_of_dist_eq_zero (by linarith)).symm
      subst hr'_eq; linarith
    · by_contra hge
      have htri_le : dist q r' ≤ dist q p + dist p r' := dist_triangle q p r'
      have heq_sum : dist q r' = dist p q + dist p r' := by
        rw [dist_comm q p] at htri_le; linarith
      rw [segment_eq_image_lineMap] at hr'_seg
      rcases hr'_seg with ⟨s, hs, rfl⟩
      have hs_pos : 0 < s := by
        refine lt_of_le_of_ne hs.1 fun hs0 ↦ ?_
        rw [← hs0, AffineMap.lineMap_apply_module', zero_smul, zero_add, dist_self] at hpr'
        exact hpq.ne hpr'
      have hr'_sub : AffineMap.lineMap p r s - p = s • (r - p) := by
        rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
      have hnorm_r' : ‖r - p‖ * s = ‖q - p‖ := by
        have h1 : dist p (AffineMap.lineMap p r s) = s * dist r p := by
          rw [dist_comm, dist_eq_norm, hr'_sub, norm_smul, Real.norm_of_nonneg hs.1,
            ← dist_eq_norm]
        rw [hpr', dist_comm p q, dist_eq_norm, dist_eq_norm] at h1
        linarith
      have hsq_qr' : ‖q - AffineMap.lineMap p r s‖ ^ 2 = (‖q - p‖ + ‖r - p‖ * s) ^ 2 := by
        rw [← dist_eq_norm, heq_sum, dist_comm p q, dist_comm p _, dist_eq_norm, dist_eq_norm,
          hr'_sub, norm_smul, Real.norm_of_nonneg hs.1]
        ring
      have hsub_eq : q - AffineMap.lineMap p r s = (q - p) - s • (r - p) := by
        rw [← hr'_sub]; abel
      rw [hsub_eq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hs.1, real_inner_smul_right]
        at hsq_qr'
      have hinner_neg : ⟪q - p, r - p⟫ = -‖q - p‖ * ‖r - p‖ := by
        have hmul : s * (⟪q - p, r - p⟫ + ‖q - p‖ * ‖r - p‖) = 0 := by nlinarith
        linarith [eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hmul).resolve_left hs_pos.ne')]
      have hsq_qr : dist q r ^ 2 = (dist p q + dist p r) ^ 2 := by
        rw [dist_eq_norm, dist_comm p q, dist_comm p r, dist_eq_norm, dist_eq_norm,
          show q - r = (q - p) - (r - p) by abel, norm_sub_sq_real, hinner_neg]
        ring
      have heq_qr : dist q r = dist p q + dist p r := by
        nlinarith [dist_nonneg (x := q) (y := r), dist_nonneg (x := p) (y := q),
          dist_nonneg (x := p) (y := r)]
      linarith
  have hsub_tri : IsStrictTriangle (dist p q) (dist p r') (dist q r') :=
    isStrictTriangle_iff.mpr ⟨hpq, by linarith, hqr'_pos, hqr'_lt, by linarith, by linarith⟩
  exact ⟨r', hr'_seg, m, hm_seg, hpr', hrr', hbis,
    hm_eq ▸ euclidean_midpoint_angle_eq_pi_div_two hpr'.symm,
    euclidean_isoscelesBisectionCurvature_eq_zero hbis hsub_tri⟩

/-! #### 2.2 Spherical space `SpaceForm.SphereSpace n K` (`0 < K`) -/

/-- Geodesic segment cutting in `SpaceForm.SphereSpace n K` (`0 < K`): for `0 ≤ t ≤ dist p r`
with `dist p r < π / √K`, there exists `r' ∈ sphereGeodesicSegment p r` with `dist p r' = t`
and `dist r' r = dist p r - t`. -/
theorem sphereSpace_exists_segment_cut {n : ℕ} {K : ℝ} (hK : 0 < K)
    (p r : SpaceForm.SphereSpace n K) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ dist p r)
    (hlt : dist p r < Real.pi / Real.sqrt K) :
    ∃ r' ∈ SpaceForm.sphereGeodesicSegment p r, dist p r' = t ∧ dist r' r = dist p r - t := by
  have hs := Real.sqrt_pos.mpr hK
  set θ := Real.sqrt K * dist p r
  set α := Real.sqrt K * t
  have hθ0 : 0 ≤ θ := mul_nonneg hs.le dist_nonneg
  have hθ_lt : θ < Real.pi := by have := (lt_div_iff₀ hs).mp hlt; dsimp only [θ]; linarith
  have hα0 : 0 ≤ α := mul_nonneg hs.le ht0
  have hαθ : α ≤ θ := mul_le_mul_of_nonneg_left ht hs.le
  rcases eq_or_lt_of_le hθ0 with h0 | hθ_pos
  · have hα_eq : α = 0 := le_antisymm (hαθ.trans h0.symm.le) hα0
    have ht_eq : t = 0 := (mul_eq_zero.mp hα_eq).resolve_left hs.ne'
    have hd_eq : dist p r = 0 := (mul_eq_zero.mp h0.symm).resolve_left hs.ne'
    exact ⟨p, SpaceForm.mem_sphereGeodesicSegment.mpr ⟨1, 0, zero_le_one, le_rfl, by simp⟩,
      by simp [ht_eq], by simp [hd_eq, ht_eq]⟩
  · have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
    set a := Real.sin (θ - α) / Real.sin θ
    set b := Real.sin α / Real.sin θ
    have ha0 : 0 ≤ a := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hαθ)
      (by linarith)) hsin_pos.le
    have hb0 : 0 ≤ b := div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hα0
      (hαθ.trans hθ_lt.le)) hsin_pos.le
    set w : EuclideanSpace ℝ (Fin (n + 1)) := a • p.val.1 + b • r.val.1
    have hpr_inner : ⟪p.val.1, r.val.1⟫ = Real.cos θ :=
      (SpaceForm.SphereSpace.cos_sqrt_mul_dist hK p r).symm
    have htrig : Real.sin (θ - α) ^ 2 + Real.sin α ^ 2 +
        2 * Real.sin (θ - α) * Real.sin α * Real.cos θ = Real.sin θ ^ 2 := by
      rw [Real.sin_sub]
      have hca := Real.sin_sq_add_cos_sq α; have hct := Real.sin_sq_add_cos_sq θ
      linear_combination Real.sin θ ^ 2 * hca - Real.sin α ^ 2 * hct
    have hw_norm : ‖w‖ = 1 := by
      have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, p.norm_val, r.norm_val,
          real_inner_comm, hpr_inner]
        dsimp only [a, b]
        field_simp [hsin_pos.ne']
        linarith
      nlinarith [norm_nonneg w]
    let r' : SpaceForm.SphereSpace n K := ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩⟩
    have hpw : ⟪p.val.1, w⟫ = Real.cos α := by
      simp only [w, inner_add_right, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, p.norm_val, hpr_inner]
      dsimp only [a, b]; field_simp [hsin_pos.ne']; rw [Real.sin_sub]; ring
    have hwr : ⟪w, r.val.1⟫ = Real.cos (θ - α) := by
      simp only [w, inner_add_left, real_inner_smul_left]
      rw [real_inner_self_eq_norm_sq, r.norm_val, hpr_inner]
      dsimp only [a, b]; field_simp [hsin_pos.ne']; rw [Real.sin_sub, Real.cos_sub]
      linear_combination -Real.sin α * Real.sin_sq_add_cos_sq θ
    refine ⟨r', SpaceForm.mem_sphereGeodesicSegment.mpr ⟨a, b, ha0, hb0, rfl⟩, ?_, ?_⟩
    · rw [SpaceForm.SphereSpace.dist_eq_of_pos hK, show r'.val.1 = w from rfl, hpw,
        Real.arccos_cos hα0 (hαθ.trans hθ_lt.le), mul_div_cancel_left₀ _ hs.ne']
    · rw [SpaceForm.SphereSpace.dist_eq_of_pos hK, show r'.val.1 = w from rfl, hwr,
        Real.arccos_cos (sub_nonneg.mpr hαθ) (by linarith),
        show θ - α = Real.sqrt K * (dist p r - t) by dsimp only [θ, α]; ring,
        mul_div_cancel_left₀ _ hs.ne']

/-- Spherical median identity: for any `p, q, r : SpaceForm.SphereSpace n K` (`0 < K`) with
`dist q r < π / √K`, the midpoint `m` of `q` and `r` satisfies
`cos(√K d(p, q)) + cos(√K d(p, r)) = 2 cos(√K d(p, m)) cos(√K d(q, r) / 2)`. -/
theorem sphereSpace_exists_midpoint_identity {n : ℕ} {K : ℝ} (hK : 0 < K)
    (p q r : SpaceForm.SphereSpace n K) (hqr : dist q r < Real.pi / Real.sqrt K) :
    ∃ m ∈ SpaceForm.sphereGeodesicSegment q r,
      dist q m = dist q r / 2 ∧ dist m r = dist q r / 2 ∧
      Real.cos (Real.sqrt K * dist p q) + Real.cos (Real.sqrt K * dist p r) =
        2 * Real.cos (Real.sqrt K * dist p m) * Real.cos (Real.sqrt K * (dist q r / 2)) := by
  have hs := Real.sqrt_pos.mpr hK
  set θ := Real.sqrt K * dist q r
  have hθ0 : 0 ≤ θ := mul_nonneg hs.le dist_nonneg
  have hθ_lt : θ < Real.pi := by have := (lt_div_iff₀ hs).mp hqr; dsimp only [θ]; linarith
  have hcos_half_pos : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  set c := (2 * Real.cos (θ / 2))⁻¹
  have hc0 : 0 ≤ c := by positivity
  set w : EuclideanSpace ℝ (Fin (n + 1)) := c • q.val.1 + c • r.val.1
  have hqr_inner : ⟪q.val.1, r.val.1⟫ = Real.cos θ :=
    (SpaceForm.SphereSpace.cos_sqrt_mul_dist hK q r).symm
  have hdouble : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h
    linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [w, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, q.norm_val, r.norm_val,
        real_inner_comm, hqr_inner]
      dsimp only [c]; field_simp [hcos_half_pos.ne']; linarith
    nlinarith [norm_nonneg w]
  let m : SpaceForm.SphereSpace n K := ⟨⟨w, mem_sphere_zero_iff_norm.mpr hw_norm⟩⟩
  have hqw : ⟪q.val.1, w⟫ = Real.cos (θ / 2) := by
    simp only [w, inner_add_right, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, q.norm_val, hqr_inner]
    dsimp only [c]; field_simp [hcos_half_pos.ne']; linarith
  have hwr : ⟪w, r.val.1⟫ = Real.cos (θ / 2) := by
    simp only [w, inner_add_left, real_inner_smul_left]
    rw [real_inner_self_eq_norm_sq, r.norm_val, hqr_inner]
    dsimp only [c]; field_simp [hcos_half_pos.ne']; linarith
  have hpm : Real.cos (Real.sqrt K * dist p m) =
      c * (Real.cos (Real.sqrt K * dist p q) + Real.cos (Real.sqrt K * dist p r)) := by
    rw [SpaceForm.SphereSpace.cos_sqrt_mul_dist hK p m, show m.val.1 = w from rfl]
    simp only [w, inner_add_right, real_inner_smul_right,
      SpaceForm.SphereSpace.cos_sqrt_mul_dist hK p q,
      SpaceForm.SphereSpace.cos_sqrt_mul_dist hK p r]
    ring
  refine ⟨m, SpaceForm.mem_sphereGeodesicSegment.mpr ⟨c, c, hc0, hc0, rfl⟩, ?_, ?_, ?_⟩
  · rw [SpaceForm.SphereSpace.dist_eq_of_pos hK, show m.val.1 = w from rfl, hqw,
      Real.arccos_cos (by positivity) (by linarith),
      show θ / 2 = Real.sqrt K * (dist q r / 2) by dsimp only [θ]; ring,
      mul_div_cancel_left₀ _ hs.ne']
  · rw [SpaceForm.SphereSpace.dist_eq_of_pos hK, show m.val.1 = w from rfl, hwr,
      Real.arccos_cos (by positivity) (by linarith),
      show θ / 2 = Real.sqrt K * (dist q r / 2) by dsimp only [θ]; ring,
      mul_div_cancel_left₀ _ hs.ne']
  · rw [hpm, show Real.sqrt K * (dist q r / 2) = θ / 2 by dsimp only [θ]; ring]
    dsimp only [c]; field_simp [hcos_half_pos.ne']

/-- Uniqueness of the spherical metric midpoint when `dist q r < π / √K`. -/
private lemma sphereSpace_midpoint_unique {n : ℕ} {K : ℝ} (hK : 0 < K)
    {q r m₁ m₂ : SpaceForm.SphereSpace n K}
    (h1q : dist q m₁ = dist q r / 2) (h1r : dist m₁ r = dist q r / 2)
    (h2q : dist q m₂ = dist q r / 2) (h2r : dist m₂ r = dist q r / 2)
    (hqr : dist q r < Real.pi / Real.sqrt K) :
    m₁ = m₂ := by
  have hs := Real.sqrt_pos.mpr hK
  have hθ_lt : Real.sqrt K * dist q r < Real.pi := by have := (lt_div_iff₀ hs).mp hqr; linarith
  have hcos_pos : 0 < Real.cos (Real.sqrt K * (dist q r / 2)) := by
    have : 0 ≤ Real.sqrt K * (dist q r / 2) := by positivity
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hdouble : 1 + Real.cos (Real.sqrt K * dist q r) =
      2 * Real.cos (Real.sqrt K * (dist q r / 2)) ^ 2 := by
    have h := Real.cos_two_mul (Real.sqrt K * (dist q r / 2))
    rw [show 2 * (Real.sqrt K * (dist q r / 2)) = Real.sqrt K * dist q r by ring] at h
    linarith [Real.sin_sq_add_cos_sq (Real.sqrt K * (dist q r / 2))]
  set u := Real.cos (Real.sqrt K * (dist q r / 2))
  have hu : u ≠ 0 := hcos_pos.ne'
  set c := (2 * u)⁻¹
  have heq_can : ∀ m : SpaceForm.SphereSpace n K,
      dist q m = dist q r / 2 → dist m r = dist q r / 2 →
      m.val.1 = c • q.val.1 + c • r.val.1 := by
    intro m hmq hmr
    have hw_norm : ‖c • q.val.1 + c • r.val.1‖ = 1 := by
      have hsq : ‖c • q.val.1 + c • r.val.1‖ ^ 2 = 1 ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, q.norm_val, r.norm_val,
          real_inner_comm, ← SpaceForm.SphereSpace.cos_sqrt_mul_dist hK q r]
        rw [show c * (c * 1 ^ 2) + c * (c * Real.cos (Real.sqrt K * dist q r)) +
              (c * (c * Real.cos (Real.sqrt K * dist q r)) + c * (c * 1 ^ 2)) =
            2 * c ^ 2 * (1 + Real.cos (Real.sqrt K * dist q r)) by ring, hdouble]
        change 2 * (2 * u)⁻¹ ^ 2 * (2 * u ^ 2) = 1 ^ 2
        field_simp [hu]
      nlinarith [norm_nonneg (c • q.val.1 + c • r.val.1)]
    have hinner1 : ⟪m.val.1, c • q.val.1 + c • r.val.1⟫ = 1 := by
      simp only [inner_add_right, real_inner_smul_right]
      rw [real_inner_comm, ← SpaceForm.SphereSpace.cos_sqrt_mul_dist hK q m,
        ← SpaceForm.SphereSpace.cos_sqrt_mul_dist hK m r, hmq, hmr]
      change (2 * u)⁻¹ * u + (2 * u)⁻¹ * u = 1
      field_simp [hu]; norm_num
    exact (inner_eq_one_iff_of_norm_eq_one m.norm_val hw_norm).mp hinner1
  exact SpaceForm.SphereSpace.ext
    (Subtype.ext ((heq_can m₁ h1q h1r).trans (heq_can m₂ h2q h2r).symm))

/-- **Exact spherical curvature recovery**: for any strict isosceles triangle `(p, q, r)` in
`SpaceForm.SphereSpace n K` (`0 < K`) with perimeter `< 2π / √K` and metric midpoint `m`,
`isoscelesBisectionCurvature p q r m = K` and the bisected angles at `m` equal `π / 2`. -/
theorem sphereSpace_isoscelesBisectionCurvature_eq {n : ℕ} {K : ℝ} (hK : 0 < K)
    {p q r m : SpaceForm.SphereSpace n K}
    (hbis : IsIsoscelesGeodesicBisection p q r m)
    (htri : IsStrictTriangle (dist p q) (dist p r) (dist q r))
    (hperim : dist p q + dist p r + dist q r < 2 * Real.pi / Real.sqrt K) :
    sphereVertexAngle m p q = Real.pi / 2 ∧
    sphereVertexAngle m p r = Real.pi / 2 ∧
    isoscelesBisectionCurvature p q r m = K := by
  have hs := Real.sqrt_pos.mpr hK
  rcases hbis with ⟨hiso, hqm, hmr⟩
  rcases isStrictTriangle_iff.mp htri with ⟨hpq, _, hqr, hqr_lt, _, _⟩
  have h2pi : 2 * Real.pi / Real.sqrt K = 2 * (Real.pi / Real.sqrt K) :=
    mul_div_assoc 2 Real.pi (Real.sqrt K)
  have hperim' : dist p q + dist q r / 2 < Real.pi / Real.sqrt K := by linarith
  have hqr_pi : dist q r < Real.pi / Real.sqrt K := by
    have : dist q r < dist p q + dist q r / 2 := by linarith
    exact this.trans hperim'
  rcases sphereSpace_exists_midpoint_identity hK p q r hqr_pi with
    ⟨m₀, _, hm₀q, hm₀r, hmed⟩
  have hm_eq : m = m₀ := sphereSpace_midpoint_unique hK hqm hmr hm₀q hm₀r hqr_pi
  subst m
  rw [← hiso] at hmed
  have hmaster : masterResidual (dist p m₀) (dist q r / 2) (dist p q) K = 0 := by
    rw [masterResidual_of_nonneg hK.le, mul_comm (dist p q), mul_comm (dist p m₀),
      mul_comm (dist q r / 2)]
    linarith
  set x := Real.sqrt K * dist p m₀
  set y := Real.sqrt K * (dist q r / 2)
  set z := Real.sqrt K * dist p q
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 < y := mul_pos hs (half_pos hqr)
  have hz0 : 0 < z := mul_pos hs hpq
  have hyz_lt : y + z < Real.pi := by
    have hmul := (lt_div_iff₀ hs).mp hperim'
    dsimp only [y, z]; linarith
  have hy_lt_half : y < Real.pi / 2 := by
    have : y < z := mul_lt_mul_of_pos_left (by linarith) hs
    linarith
  have hz_lt_pi : z < Real.pi := by linarith
  have hcos_eq : Real.cos z = Real.cos x * Real.cos y := by
    rw [masterResidual_of_nonneg hK.le] at hmaster
    dsimp only [x, y, z]; linarith
  have hx_le_pi : x ≤ Real.pi := by
    have h := (le_div_iff₀ hs).mp (SpaceForm.SphereSpace.dist_le_pi_div_sqrt hK p m₀)
    dsimp only [x]; linarith
  have hx_lt_pi : x < Real.pi := by
    refine lt_of_le_of_ne hx_le_pi fun hpi ↦ ?_
    rw [hpi, Real.cos_pi, neg_one_mul] at hcos_eq
    have heq_ang : z = Real.pi - y := Real.injOn_cos ⟨hz0.le, hz_lt_pi.le⟩
      ⟨by linarith, by linarith⟩ (hcos_eq.trans (Real.cos_pi_sub y).symm)
    linarith
  have hx_pos : 0 < x := by
    refine lt_of_le_of_ne hx0 fun h0 ↦ ?_
    rw [← h0, Real.cos_zero, one_mul] at hcos_eq
    have heq_ang : z = y := Real.injOn_cos ⟨hz0.le, hz_lt_pi.le⟩
      ⟨hy0.le, by linarith [Real.pi_pos]⟩ hcos_eq
    have : y < z := mul_lt_mul_of_pos_left (by linarith) hs
    linarith
  have hsinx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx_pos hx_lt_pi
  have hsiny : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hsinz : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz0 hz_lt_pi
  have hz_lt_xy : z < x + y := by
    by_cases hpi : Real.pi < x + y
    · exact hz_lt_pi.trans hpi
    · have hcos_lt : Real.cos (x + y) < Real.cos z := by
        rw [Real.cos_add, hcos_eq]; nlinarith [mul_pos hsinx hsiny]
      exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, not_lt.mp hpi⟩
        ⟨hz0.le, hz_lt_pi.le⟩).mp hcos_lt
  have hx_lt_yz : x < y + z := by
    have hsin_sq : Real.sin z ^ 2 = Real.sin x ^ 2 + Real.cos x ^ 2 * Real.sin y ^ 2 := by
      have h1 := Real.sin_sq_add_cos_sq z
      have h2 := Real.sin_sq_add_cos_sq x
      have h3 := Real.sin_sq_add_cos_sq y
      rw [hcos_eq] at h1
      linear_combination h1 - Real.cos x ^ 2 * h3 - h2
    have hgt_abs : |Real.cos x| * Real.sin y < Real.sin z := by
      have hsq : (|Real.cos x| * Real.sin y) ^ 2 < Real.sin z ^ 2 := by
        rw [mul_pow, sq_abs, hsin_sq]; nlinarith [sq_pos_of_pos hsinx]
      nlinarith [abs_nonneg (Real.cos x)]
    have hcos_lt : Real.cos (y + z) < Real.cos x := by
      rw [Real.cos_add, hcos_eq]
      have hid : Real.cos x - (Real.cos y * (Real.cos x * Real.cos y) - Real.sin y * Real.sin z) =
          Real.sin y * (Real.cos x * Real.sin y + Real.sin z) := by
        linear_combination -Real.cos x * Real.sin_sq_add_cos_sq y
      have hpos_comb : 0 < Real.cos x * Real.sin y + Real.sin z := by
        have hmul := mul_le_mul_of_nonneg_right (neg_abs_le (Real.cos x)) hsiny.le
        rw [neg_mul] at hmul
        linarith
      linarith [mul_pos hsiny hpos_comb]
    exact (Real.strictAntiOn_cos.lt_iff_gt ⟨by linarith, hyz_lt.le⟩
      ⟨hx0, hx_lt_pi.le⟩).mp hcos_lt
  have hsub_tri : IsStrictTriangle (dist p m₀) (dist q r / 2) (dist p q) := by
    have hpm_pos : 0 < dist p m₀ := (mul_pos_iff_of_pos_left hs).mp hx_pos
    refine isStrictTriangle_iff.mpr ⟨hpm_pos, half_pos hqr, hpq, ?_, ?_, ?_⟩
    · exact (mul_lt_mul_iff_right₀ hs).mp (by dsimp only [x, y, z] at *; linarith)
    · linarith
    · exact (mul_lt_mul_iff_right₀ hs).mp (by dsimp only [x, y, z] at *; linarith)
  have hmax_lt : max (dist p m₀) (max (dist q r / 2) (dist p q)) < Real.pi / Real.sqrt K := by
    refine max_lt ((lt_div_iff₀ hs).mpr (by dsimp only [x] at hx_lt_pi; linarith))
      (max_lt ((lt_div_iff₀ hs).mpr (by dsimp only [y] at hy_lt_half; linarith [Real.pi_pos]))
        ((lt_div_iff₀ hs).mpr (by dsimp only [z] at hz_lt_pi; linarith)))
  have hK_le : K ≤ Real.pi ^ 2 / (max (dist p m₀) (max (dist q r / 2) (dist p q))) ^ 2 := by
    have hpos_m : 0 < max (dist p m₀) (max (dist q r / 2) (dist p q)) :=
      lt_of_lt_of_le (half_pos hqr) ((le_max_left _ _).trans (le_max_right _ _))
    rw [le_div_iff₀ (sq_pos_of_pos hpos_m)]
    have h1 := (lt_div_iff₀ hs).mp hmax_lt
    have h2 : (max (dist p m₀) (max (dist q r / 2) (dist p q)) * Real.sqrt K) ^ 2 <
        Real.pi ^ 2 := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [mul_pow, Real.sq_sqrt hK.le, mul_comm] at h2
    exact h2.le
  have hang_mid : ∀ u : SpaceForm.SphereSpace n K,
      dist m₀ u = dist q r / 2 → dist p u = dist p q → sphereVertexAngle m₀ p u = Real.pi / 2 := by
    intro u hmu hpu
    have hlaw := sphereSpace_law_of_cosines hK m₀ p u
    rw [hmu, dist_comm m₀ p, hpu, hcos_eq] at hlaw
    have h0 : Real.sin (Real.sqrt K * dist p m₀) * Real.sin (Real.sqrt K * (dist q r / 2)) *
        Real.cos (sphereVertexAngle m₀ p u) = 0 := by linarith
    have hcos0 : Real.cos (sphereVertexAngle m₀ p u) = 0 := by
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exfalso; dsimp only [x] at hsinx; linarith
        · exfalso; dsimp only [y] at hsiny; linarith
      · exact h3
    exact Real.injOn_cos (sphereVertexAngle_mem_Icc m₀ p u)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos0.trans Real.cos_pi_div_two.symm)
  exact ⟨hang_mid q (by rw [dist_comm, hqm]) rfl, hang_mid r hmr hiso.symm,
    discreteSectionalCurvature_eq_of_root hsub_tri hK_le hmaster (Or.inl hK.ne')⟩

/-- Any three linearly independent unit vectors in `SpaceForm.SphereSpace n K` (`0 < K`) satisfy
both `IsStrictTriangle` and the strict perimeter bound `< 2π / √K`. -/
theorem sphereSpace_isStrictTriangle_and_perim_of_linearIndependent {n : ℕ} {K : ℝ} (hK : 0 < K)
    {p q r : SpaceForm.SphereSpace n K}
    (hli : LinearIndependent ℝ ![p.val.1, q.val.1, r.val.1]) :
    IsStrictTriangle (dist p q) (dist p r) (dist q r) ∧
      dist p q + dist p r + dist q r < 2 * Real.pi / Real.sqrt K := by
  have hs := Real.sqrt_pos.mpr hK
  have hperim_unit := InnerProductGeometry.spherical_triangle_perimeter_lt_two_pi
    p.val.1 q.val.1 r.val.1 hli
  have hd_eq : ∀ x y : SpaceForm.SphereSpace n K,
      dist x y = InnerProductGeometry.angle x.val.1 y.val.1 / Real.sqrt K := by
    intro x y
    rw [SpaceForm.SphereSpace.dist_eq_of_pos hK, InnerProductGeometry.angle, x.norm_val, y.norm_val,
      mul_one, div_one]
  have hperim : dist p q + dist p r + dist q r < 2 * Real.pi / Real.sqrt K := by
    rw [hd_eq p q, hd_eq p r, hd_eq q r, ← add_div, ← add_div]
    refine div_lt_div_of_pos_right ?_ hs
    rw [InnerProductGeometry.angle_comm p.val.1 r.val.1]
    linarith
  have hli_neg : ∀ u v w : EuclideanSpace ℝ (Fin (n + 1)),
      LinearIndependent ℝ ![u, v, w] → LinearIndependent ℝ ![-u, v, w] := by
    intro u v w h
    rw [Fintype.linearIndependent_iff] at h ⊢
    intro g hg
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    have hg' : (-g 0) • u + g 1 • v + g 2 • w = 0 := by
      simpa [neg_smul, smul_neg] using hg
    have h0 := h ![(-g 0), g 1, g 2] (by
      simpa [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        using hg')
    intro i; fin_cases i
    · exact neg_eq_zero.mp (h0 0)
    · exact h0 1
    · exact h0 2
  have h_ineq : ∀ u v w : EuclideanSpace ℝ (Fin (n + 1)),
      LinearIndependent ℝ ![u, v, w] →
      InnerProductGeometry.angle v w <
        InnerProductGeometry.angle u v + InnerProductGeometry.angle u w := by
    intro u v w h
    have hp := InnerProductGeometry.spherical_triangle_perimeter_lt_two_pi (-u) v w
      (hli_neg u v w h)
    rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
      InnerProductGeometry.angle_comm w u] at hp
    linarith
  have h_pos : ∀ u v : EuclideanSpace ℝ (Fin (n + 1)),
      LinearIndependent ℝ ![u, v] → 0 < InnerProductGeometry.angle u v := by
    intro u v h
    refine lt_of_le_of_ne (InnerProductGeometry.angle_nonneg u v) fun h0 ↦ ?_
    have hli2 := Fintype.linearIndependent_iff.mp h
    have hcos := InnerProductGeometry.cos_angle u v
    rw [← h0, Real.cos_zero] at hcos
    have huv_ne : u ≠ 0 := fun hu ↦ one_ne_zero (hli2 ![1, 0] (by simp [Fin.sum_univ_two, hu]) 0)
    have hvv_ne : v ≠ 0 := fun hv ↦ one_ne_zero (hli2 ![0, 1] (by simp [Fin.sum_univ_two, hv]) 1)
    have hnorm_pos : 0 < ‖u‖ * ‖v‖ := mul_pos (norm_pos_iff.mpr huv_ne) (norm_pos_iff.mpr hvv_ne)
    have hinner : ⟪u, v⟫ = ‖u‖ * ‖v‖ :=
      ((div_eq_iff hnorm_pos.ne').mp hcos.symm).trans (one_mul _)
    have hvu : ⟪v, u⟫ = ‖u‖ * ‖v‖ := (real_inner_comm u v).trans hinner
    have hcomb : ‖v‖ • u + (-‖u‖) • v = 0 := by
      have hsq : ‖‖v‖ • u + (-‖u‖) • v‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hinner, hvu]; ring
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    exact (norm_pos_iff.mpr hvv_ne).ne'
      (hli2 ![‖v‖, -‖u‖] (by simpa [Fin.sum_univ_two] using hcomb) 0)
  have hli_pq : LinearIndependent ℝ ![p.val.1, q.val.1] := by
    convert hli.comp ![0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hli_pr : LinearIndependent ℝ ![p.val.1, r.val.1] := by
    convert hli.comp ![0, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hli_qr : LinearIndependent ℝ ![q.val.1, r.val.1] := by
    convert hli.comp ![1, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hli_qpr : LinearIndependent ℝ ![q.val.1, p.val.1, r.val.1] := by
    convert hli.comp ![1, 0, 2] (by decide) using 1; ext i; fin_cases i <;> rfl
  have hli_rpq : LinearIndependent ℝ ![r.val.1, p.val.1, q.val.1] := by
    convert hli.comp ![2, 0, 1] (by decide) using 1; ext i; fin_cases i <;> rfl
  refine ⟨isStrictTriangle_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hperim⟩
  · rw [hd_eq]; exact div_pos (h_pos _ _ hli_pq) hs
  · rw [hd_eq]; exact div_pos (h_pos _ _ hli_pr) hs
  · rw [hd_eq]; exact div_pos (h_pos _ _ hli_qr) hs
  · rw [hd_eq, hd_eq, hd_eq, ← add_div]; exact div_lt_div_of_pos_right (h_ineq _ _ _ hli) hs
  · rw [hd_eq, hd_eq, hd_eq, ← add_div]
    have h := h_ineq _ _ _ hli_qpr
    rw [InnerProductGeometry.angle_comm q.val.1 p.val.1] at h
    exact div_lt_div_of_pos_right h hs
  · rw [hd_eq, hd_eq, hd_eq, ← add_div]
    have h := h_ineq _ _ _ hli_rpq
    rw [InnerProductGeometry.angle_comm r.val.1 p.val.1,
      InnerProductGeometry.angle_comm r.val.1 q.val.1] at h
    exact div_lt_div_of_pos_right h hs

/-- **Full spherical cut-and-bisect recovery** (Figs. `\ref{fig:tikzTriang}` &
`\ref{fig:embedded}`): any strict spherical triangle `(p, q, r)` with perimeter `< 2π / √K` and
`dist p q ≤ dist p r` can be cut along `sphereGeodesicSegment p r` to an isosceles triangle
`(p, q, r')` and bisected at `m ∈ sphereGeodesicSegment q r'` to form right-angled geodesic
triangles recovering `isoscelesBisectionCurvature p q r' m = K`. -/
theorem sphereSpace_exists_cut_bisection_recovery {n : ℕ} {K : ℝ} (hK : 0 < K)
    {p q r : SpaceForm.SphereSpace n K}
    (htri : IsStrictTriangle (dist p q) (dist p r) (dist q r))
    (hperim : dist p q + dist p r + dist q r < 2 * Real.pi / Real.sqrt K)
    (hle : dist p q ≤ dist p r) :
    ∃ r' ∈ SpaceForm.sphereGeodesicSegment p r, ∃ m ∈ SpaceForm.sphereGeodesicSegment q r',
      dist p r' = dist p q ∧ dist r' r = dist p r - dist p q ∧
      IsIsoscelesGeodesicBisection p q r' m ∧
      sphereVertexAngle m p q = Real.pi / 2 ∧
      isoscelesBisectionCurvature p q r' m = K := by
  have hs := Real.sqrt_pos.mpr hK
  rcases isStrictTriangle_iff.mp htri with ⟨hpq, hpr, hqr, hqr_lt, hpr_lt, hpq_lt⟩
  have h2pi : 2 * Real.pi / Real.sqrt K = 2 * (Real.pi / Real.sqrt K) :=
    mul_div_assoc 2 Real.pi (Real.sqrt K)
  have hpr_pi : dist p r < Real.pi / Real.sqrt K := by
    have : 2 * dist p r < 2 * Real.pi / Real.sqrt K := by linarith
    linarith
  rcases sphereSpace_exists_segment_cut hK p r hpq.le hle hpr_pi with
    ⟨r', hr'_seg, hpr', hrr'⟩
  have hperim' : dist p q + dist p r' + dist q r' < 2 * Real.pi / Real.sqrt K := by
    have htri_qr' : dist q r' ≤ dist q r + dist r r' := dist_triangle q r r'
    rw [dist_comm r r', hrr'] at htri_qr'
    linarith
  have hqr'_pos : 0 < dist q r' := by
    by_contra hle0
    have h0 : dist q r' = 0 := le_antisymm (not_lt.mp hle0) dist_nonneg
    have hqr'_eq : q = r' := eq_of_dist_eq_zero h0
    subst hqr'_eq; linarith
  have hqr'_lt_pi : dist q r' < Real.pi / Real.sqrt K := by
    have h1 : dist q r' ≤ dist q r + dist r r' := dist_triangle q r r'
    have h2 : dist q r' ≤ dist q p + dist p r' := dist_triangle q p r'
    rw [dist_comm r r', hrr'] at h1; rw [dist_comm q p, hpr'] at h2
    linarith
  have hqr'_lt : dist q r' < dist p q + dist p r' := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hr'_eq : r' = r := by
        rw [dist_comm] at hrr'; exact (eq_of_dist_eq_zero (by linarith)).symm
      subst hr'_eq; linarith
    · by_contra hge
      have htri_le : dist q r' ≤ dist q p + dist p r' := dist_triangle q p r'
      have heq_sum : dist q r' = 2 * dist p q := by
        rw [dist_comm q p, hpr'] at htri_le; rw [hpr'] at hge; linarith
      have hpq_pi : dist p q < Real.pi / Real.sqrt K := hle.trans_lt hpr_pi
      have hlaw' := sphereSpace_law_of_cosines hK p q r'
      rw [heq_sum, hpr'] at hlaw'
      have hcos2 : Real.cos (Real.sqrt K * (2 * dist p q)) =
          Real.cos (Real.sqrt K * dist p q) ^ 2 - Real.sin (Real.sqrt K * dist p q) ^ 2 := by
        rw [show Real.sqrt K * (2 * dist p q) = 2 * (Real.sqrt K * dist p q) by ring,
          Real.cos_two_mul']
      rw [hcos2] at hlaw'
      have hsin_pq : 0 < Real.sin (Real.sqrt K * dist p q) :=
        Real.sin_pos_of_pos_of_lt_pi (mul_pos hs hpq)
          (by have := (lt_div_iff₀ hs).mp hpq_pi; linarith)
      have hcos_ang : Real.cos (sphereVertexAngle p q r') = -1 := by
        have h0 : Real.sin (Real.sqrt K * dist p q) ^ 2 *
            (1 + Real.cos (sphereVertexAngle p q r')) = 0 := by linarith
        rcases mul_eq_zero.mp h0 with hs0 | hc0
        · exfalso; nlinarith [sq_pos_of_pos hsin_pq]
        · linarith
      rcases SpaceForm.mem_sphereGeodesicSegment.mp hr'_seg with ⟨a, b, ha, hb, hr'eq⟩
      have hb_pos : 0 < b := by
        refine lt_of_le_of_ne hb fun hb0 ↦ ?_
        rw [← hb0, zero_smul, add_zero] at hr'eq
        have hnorm1 : ‖a • p.val.1‖ = 1 := hr'eq ▸ r'.norm_val
        rw [norm_smul, Real.norm_of_nonneg ha, p.norm_val, mul_one] at hnorm1
        rw [hnorm1, one_smul] at hr'eq
        have heq_p : r' = p := SpaceForm.SphereSpace.ext (Subtype.ext hr'eq)
        rw [heq_p, dist_self] at hpr'; exact hpq.ne' hpr'.symm
      have hproj_r' : r'.val.1 - ⟪p.val.1, r'.val.1⟫ • p.val.1 =
          b • (r.val.1 - ⟪p.val.1, r.val.1⟫ • p.val.1) := by
        rw [hr'eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, p.norm_val]
        module
      have hang_eq : sphereVertexAngle p q r' = sphereVertexAngle p q r := by
        rw [sphereVertexAngle_def, sphereVertexAngle_def,
          InnerProductGeometry.sphericalAngle_def, InnerProductGeometry.sphericalAngle_def,
          hproj_r', InnerProductGeometry.angle_smul_right_of_pos _ _ hb_pos]
      have hlaw := sphereSpace_law_of_cosines hK p q r
      rw [← hang_eq, hcos_ang] at hlaw
      have hcos_sum : Real.cos (Real.sqrt K * dist q r) =
          Real.cos (Real.sqrt K * (dist p q + dist p r)) := by
        rw [mul_add, Real.cos_add]; linarith
      set s := Real.sqrt K * (dist p q + dist p r)
      have hs_pos : 0 < s := mul_pos hs (by linarith)
      have hs_lt_2pi : s < 2 * Real.pi := by
        have hmul := (lt_div_iff₀ hs).mp hperim
        rw [mul_comm] at hmul; dsimp only [s]; linarith [mul_pos hs hqr]
      have hqr_lt_pi : dist q r < Real.pi / Real.sqrt K := by linarith
      have hqr_s : Real.sqrt K * dist q r < Real.pi := by
        have := (lt_div_iff₀ hs).mp hqr_lt_pi; linarith
      by_cases hs_le : s ≤ Real.pi
      · have heq_d : Real.sqrt K * dist q r = s :=
          Real.injOn_cos ⟨mul_nonneg hs.le dist_nonneg, hqr_s.le⟩ ⟨hs_pos.le, hs_le⟩ hcos_sum
        have : dist q r = dist p q + dist p r := mul_left_cancel₀ hs.ne' (heq_d.trans rfl)
        linarith
      · have hs_gt : Real.pi < s := not_le.mp hs_le
        have hcos_2pi : Real.cos (Real.sqrt K * dist q r) = Real.cos (2 * Real.pi - s) := by
          rw [hcos_sum, Real.cos_two_pi_sub]
        have heq_d : Real.sqrt K * dist q r = 2 * Real.pi - s :=
          Real.injOn_cos ⟨mul_nonneg hs.le dist_nonneg, hqr_s.le⟩
            ⟨by linarith, by linarith⟩ hcos_2pi
        have hsum_eq : dist p q + dist p r + dist q r = 2 * Real.pi / Real.sqrt K := by
          rw [eq_div_iff hs.ne']; dsimp only [s] at heq_d; ring_nf at heq_d ⊢; linarith
        linarith
  have hsub_tri : IsStrictTriangle (dist p q) (dist p r') (dist q r') :=
    isStrictTriangle_iff.mpr ⟨hpq, by linarith, hqr'_pos, hqr'_lt, by linarith, by linarith⟩
  rcases sphereSpace_exists_midpoint_identity hK p q r' hqr'_lt_pi with
    ⟨m, hm_seg, hqm, hmr', _⟩
  have hbis : IsIsoscelesGeodesicBisection p q r' m := ⟨hpr'.symm, hqm, hmr'⟩
  rcases sphereSpace_isoscelesBisectionCurvature_eq hK hbis hsub_tri hperim' with
    ⟨hang_q, _, hcurv⟩
  exact ⟨r', hr'_seg, m, hm_seg, hpr', hrr', hbis, hang_q, hcurv⟩

/-! #### 2.3 Hyperbolic space `SpaceForm.HyperbolicSpace n K` (`K < 0`) -/

/-- Geodesic segment cutting in `SpaceForm.HyperbolicSpace n K` (`K < 0`): for `0 ≤ t ≤ dist p r`,
there exists `r' ∈ hyperbolicGeodesicSegment p r` with `dist p r' = t` and
`dist r' r = dist p r - t`. -/
theorem hyperbolicSpace_exists_segment_cut {n : ℕ} {K : ℝ} (hK : K < 0)
    (p r : SpaceForm.HyperbolicSpace n K) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ dist p r) :
    ∃ r' ∈ SpaceForm.hyperbolicGeodesicSegment p r, dist p r' = t ∧ dist r' r = dist p r - t := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  set θ := Real.sqrt (-K) * dist p r
  set α := Real.sqrt (-K) * t
  have hθ0 : 0 ≤ θ := mul_nonneg hs.le dist_nonneg
  have hα0 : 0 ≤ α := mul_nonneg hs.le ht0
  have hαθ : α ≤ θ := mul_le_mul_of_nonneg_left ht hs.le
  rcases eq_or_lt_of_le hθ0 with h0 | hθ_pos
  · have hα_eq : α = 0 := le_antisymm (hαθ.trans h0.symm.le) hα0
    have ht_eq : t = 0 := (mul_eq_zero.mp hα_eq).resolve_left hs.ne'
    have hd_eq : dist p r = 0 := (mul_eq_zero.mp h0.symm).resolve_left hs.ne'
    exact ⟨p, SpaceForm.mem_hyperbolicGeodesicSegment.mpr ⟨1, 0, zero_le_one, le_rfl, by simp⟩,
      by simp [ht_eq], by simp [hd_eq, ht_eq]⟩
  · have hsinh_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
    set a := Real.sinh (θ - α) / Real.sinh θ
    set b := Real.sinh α / Real.sinh θ
    have ha0 : 0 ≤ a := div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr hαθ)) hsinh_pos.le
    have hb0 : 0 ≤ b := div_nonneg (Real.sinh_nonneg_iff.mpr hα0) hsinh_pos.le
    set w : ℝ × EuclideanSpace ℝ (Fin n) := a • p.toHyperboloid + b • r.toHyperboloid
    have hpr_lor : -TauCeti.lorentzForm
        (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = Real.cosh θ :=
      (SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p r).symm
    have hpp_lor : TauCeti.lorentzForm
        (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) p.toHyperboloid = -1 := by
      rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; exact p.val.lorentzForm_self_eq_neg_one
    have hrr_lor : TauCeti.lorentzForm
        (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = -1 := by
      rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; exact r.val.lorentzForm_self_eq_neg_one
    have htrig : Real.sinh (θ - α) ^ 2 + Real.sinh α ^ 2 +
        2 * Real.sinh (θ - α) * Real.sinh α * Real.cosh θ = Real.sinh θ ^ 2 := by
      rw [Real.sinh_sub]
      have h1 := Real.cosh_sq_sub_sinh_sq α; have h2 := Real.cosh_sq_sub_sinh_sq θ
      linear_combination Real.sinh θ ^ 2 * h1 - Real.sinh α ^ 2 * h2
    have hw_mink : TauCeti.minkowskiNormSq w = 1 := by
      have hlor : TauCeti.lorentzForm w w = -1 := by
        simp only [w, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hpp_lor, hrr_lor,
          TauCeti.lorentzForm_comm (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) p.toHyperboloid]
        have hpr' : TauCeti.lorentzForm
            (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = -Real.cosh θ := by
          linarith
        rw [hpr']; dsimp only [a, b]; field_simp [hsinh_pos.ne']; linarith
      have hself := TauCeti.lorentzForm_self w; linarith
    have hw1_pos : 0 < w.1 := by
      have hp1 : 0 < (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
        rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; exact p.val.time_pos
      have hr1 : 0 < (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)).1 := by
        rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; exact r.val.time_pos
      have hab_pos : 0 < a + b := by
        rcases eq_or_lt_of_le hα0 with hα_zero | hα_pos
        · have ha1 : a = 1 := by
            dsimp only [a]; rw [← hα_zero, sub_zero, div_self hsinh_pos.ne']
          linarith
        · have hb_pos : 0 < b := div_pos (Real.sinh_pos_iff.mpr hα_pos) hsinh_pos
          linarith
      simp only [w, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      rcases eq_or_lt_of_le ha0 with ha_z | ha_p
      · rw [← ha_z, zero_mul, zero_add]
        have hb_p : 0 < b := by linarith
        exact mul_pos hb_p hr1
      · linarith [mul_pos ha_p hp1, mul_nonneg hb0 hr1.le]
    let r' : SpaceForm.HyperbolicSpace n K :=
      ⟨TauCeti.HyperboloidSpace.ofHyperboloid ⟨w, TauCeti.mem_hyperboloid.mpr ⟨hw1_pos, hw_mink⟩⟩⟩
    have hr'_val : (r'.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) = w := by
      rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; simp [r']
    have hpw : -TauCeti.lorentzForm p.toHyperboloid w = Real.cosh α := by
      simp only [w, map_add, map_smul, smul_eq_mul, hpp_lor]
      have hpr' : TauCeti.lorentzForm
          (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = -Real.cosh θ := by
        linarith
      rw [hpr']; dsimp only [a, b]; field_simp [hsinh_pos.ne']; rw [Real.sinh_sub]; ring
    have hwr : -TauCeti.lorentzForm w r.toHyperboloid = Real.cosh (θ - α) := by
      simp only [w, map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hrr_lor]
      have hpr' : TauCeti.lorentzForm
          (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = -Real.cosh θ := by
        linarith
      rw [hpr']; dsimp only [a, b]; field_simp [hsinh_pos.ne']; rw [Real.sinh_sub, Real.cosh_sub]
      linear_combination -Real.sinh α * Real.cosh_sq_sub_sinh_sq θ
    refine ⟨r', SpaceForm.mem_hyperbolicGeodesicSegment.mpr ⟨a, b, ha0, hb0, hr'_val⟩, ?_, ?_⟩
    · have hc := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p r'
      rw [hr'_val, hpw] at hc
      exact mul_left_cancel₀ hs.ne' (Real.cosh_injOn (mul_nonneg hs.le dist_nonneg) hα0 hc)
    · have hc := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK r' r
      rw [hr'_val, hwr] at hc
      have heq := Real.cosh_injOn (mul_nonneg hs.le dist_nonneg) (sub_nonneg.mpr hαθ) hc
      exact mul_left_cancel₀ hs.ne' (heq.trans (by dsimp only [θ, α]; ring))

/-- Hyperbolic median identity: for any `p, q, r : SpaceForm.HyperbolicSpace n K` (`K < 0`),
the intrinsic hyperbolic midpoint `m := ⟨TauCeti.HyperboloidSpace.midpoint q.val r.val⟩` lies on
`hyperbolicGeodesicSegment q r`, bisects `dist q r` in half, and satisfies
`cosh(√(-K) d(p, q)) + cosh(√(-K) d(p, r)) = 2 cosh(√(-K) d(p, m)) cosh(√(-K) d(q, r) / 2)`. -/
theorem hyperbolicSpace_exists_midpoint_identity {n : ℕ} {K : ℝ} (hK : K < 0)
    (p q r : SpaceForm.HyperbolicSpace n K) :
    ∃ m ∈ SpaceForm.hyperbolicGeodesicSegment q r,
      dist q m = dist q r / 2 ∧ dist m r = dist q r / 2 ∧
      Real.cosh (Real.sqrt (-K) * dist p q) + Real.cosh (Real.sqrt (-K) * dist p r) =
        2 * Real.cosh (Real.sqrt (-K) * dist p m) *
          Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  let m : SpaceForm.HyperbolicSpace n K := ⟨TauCeti.HyperboloidSpace.midpoint q.val r.val⟩
  have hm_val : (m.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      (2 * Real.cosh (dist q.val r.val / 2))⁻¹ •
        ((q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) + r.toHyperboloid) := by
    rw [SpaceForm.HyperbolicSpace.toHyperboloid_def, SpaceForm.HyperbolicSpace.toHyperboloid_def,
      SpaceForm.HyperbolicSpace.toHyperboloid_def]
    dsimp only [m]
    rw [TauCeti.HyperboloidSpace.val_midpoint, TauCeti.hyperboloidNormalize_def,
      TauCeti.HyperboloidSpace.sqrt_minkowskiNormSq_add]
  have hqm : dist q m = dist q r / 2 := by
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hK, SpaceForm.HyperbolicSpace.dist_eq_of_neg hK]
    change dist q.val (TauCeti.HyperboloidSpace.midpoint q.val r.val) / Real.sqrt (-K) =
      (dist q.val r.val / Real.sqrt (-K)) / 2
    rw [TauCeti.HyperboloidSpace.dist_midpoint_left]; ring
  have hmr : dist m r = dist q r / 2 := by
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hK, SpaceForm.HyperbolicSpace.dist_eq_of_neg hK]
    change dist (TauCeti.HyperboloidSpace.midpoint q.val r.val) r.val / Real.sqrt (-K) =
      (dist q.val r.val / Real.sqrt (-K)) / 2
    rw [TauCeti.HyperboloidSpace.dist_midpoint_right]; ring
  have hd_qr : dist q.val r.val / 2 = Real.sqrt (-K) * (dist q r / 2) := by
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hK]; field_simp [hs.ne']
  have hpm : Real.cosh (Real.sqrt (-K) * dist p m) =
      (2 * Real.cosh (Real.sqrt (-K) * (dist q r / 2)))⁻¹ *
        (Real.cosh (Real.sqrt (-K) * dist p q) + Real.cosh (Real.sqrt (-K) * dist p r)) := by
    rw [SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p m, hm_val, ← hd_qr]
    simp only [map_add, map_smul, smul_eq_mul,
      SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p q,
      SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p r]
    ring
  have hcosh_pos : 0 < Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := Real.cosh_pos _
  refine ⟨m, SpaceForm.mem_hyperbolicGeodesicSegment.mpr
    ⟨(2 * Real.cosh (dist q.val r.val / 2))⁻¹, (2 * Real.cosh (dist q.val r.val / 2))⁻¹,
      by positivity, by positivity, by rw [hm_val, smul_add]⟩, hqm, hmr, ?_⟩
  rw [hpm]; field_simp [hcosh_pos.ne']

/-- Uniqueness of the hyperbolic metric midpoint in `SpaceForm.HyperbolicSpace n K`. -/
private lemma hyperbolicSpace_midpoint_unique {n : ℕ} {K : ℝ} (hK : K < 0)
    {q r m₁ m₂ : SpaceForm.HyperbolicSpace n K}
    (h1q : dist q m₁ = dist q r / 2) (h1r : dist m₁ r = dist q r / 2)
    (h2q : dist q m₂ = dist q r / 2) (h2r : dist m₂ r = dist q r / 2) :
    m₁ = m₂ := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  have hcosh_pos : 0 < Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := Real.cosh_pos _
  have hd_qr : dist q.val r.val / 2 = Real.sqrt (-K) * (dist q r / 2) := by
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hK]; field_simp [hs.ne']
  let m₀ : SpaceForm.HyperbolicSpace n K := ⟨TauCeti.HyperboloidSpace.midpoint q.val r.val⟩
  have hm₀_val : (m₀.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      (2 * Real.cosh (Real.sqrt (-K) * (dist q r / 2)))⁻¹ •
        ((q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) + r.toHyperboloid) := by
    rw [SpaceForm.HyperbolicSpace.toHyperboloid_def, SpaceForm.HyperbolicSpace.toHyperboloid_def,
      SpaceForm.HyperbolicSpace.toHyperboloid_def]
    dsimp only [m₀]
    rw [TauCeti.HyperboloidSpace.val_midpoint, TauCeti.hyperboloidNormalize_def,
      TauCeti.HyperboloidSpace.sqrt_minkowskiNormSq_add, hd_qr]
  have heq_m₀ : ∀ m : SpaceForm.HyperbolicSpace n K,
      dist q m = dist q r / 2 → dist m r = dist q r / 2 → m = m₀ := by
    intro m hmq hmr
    have hc : Real.cosh (Real.sqrt (-K) * dist m m₀) = 1 := by
      rw [SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK m m₀, hm₀_val]
      simp only [map_add, map_smul, smul_eq_mul,
        TauCeti.lorentzForm_comm (m.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))
          (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n))]
      have h1 : -TauCeti.lorentzForm
          (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) m.toHyperboloid =
          Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := by
        rw [← SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK q m, hmq]
      have h2 : -TauCeti.lorentzForm
          (m.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid =
          Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := by
        rw [← SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK m r, hmr]
      have h1' : TauCeti.lorentzForm
          (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) m.toHyperboloid =
          -Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := by linarith
      have h2' : TauCeti.lorentzForm
          (m.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid =
          -Real.cosh (Real.sqrt (-K) * (dist q r / 2)) := by linarith
      rw [h1', h2']; field_simp [hcosh_pos.ne']; ring
    have hd0 : Real.sqrt (-K) * dist m m₀ = 0 :=
      Real.cosh_injOn (mul_nonneg hs.le dist_nonneg) le_rfl (hc.trans Real.cosh_zero.symm)
    exact eq_of_dist_eq_zero ((mul_eq_zero.mp hd0).resolve_left hs.ne')
  exact (heq_m₀ m₁ h1q h1r).trans (heq_m₀ m₂ h2q h2r).symm

/-- **Exact hyperbolic curvature recovery**: for any strict isosceles triangle `(p, q, r)` in
`SpaceForm.HyperbolicSpace n K` (`K < 0`) and metric midpoint `m`,
`isoscelesBisectionCurvature p q r m = K` and the bisected angles at `m` equal `π / 2`. -/
theorem hyperbolicSpace_isoscelesBisectionCurvature_eq {n : ℕ} {K : ℝ} (hK : K < 0)
    {p q r m : SpaceForm.HyperbolicSpace n K}
    (hbis : IsIsoscelesGeodesicBisection p q r m)
    (htri : IsStrictTriangle (dist p q) (dist p r) (dist q r)) :
    hyperbolicVertexAngle m p q = Real.pi / 2 ∧
    hyperbolicVertexAngle m p r = Real.pi / 2 ∧
    isoscelesBisectionCurvature p q r m = K := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  rcases hbis with ⟨hiso, hqm, hmr⟩
  rcases isStrictTriangle_iff.mp htri with ⟨hpq, _, hqr, hqr_lt, _, _⟩
  rcases hyperbolicSpace_exists_midpoint_identity hK p q r with ⟨m₀, _, hm₀q, hm₀r, hmed⟩
  have hm_eq : m = m₀ := hyperbolicSpace_midpoint_unique hK hqm hmr hm₀q hm₀r
  subst m
  rw [← hiso] at hmed
  have hmaster : masterResidual (dist p m₀) (dist q r / 2) (dist p q) K = 0 := by
    rw [masterResidual_of_neg hK, mul_comm (dist p q), mul_comm (dist p m₀),
      mul_comm (dist q r / 2)]
    linarith
  set x := Real.sqrt (-K) * dist p m₀
  set y := Real.sqrt (-K) * (dist q r / 2)
  set z := Real.sqrt (-K) * dist p q
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 < y := mul_pos hs (half_pos hqr)
  have hz0 : 0 < z := mul_pos hs hpq
  have hcosh_eq : Real.cosh z = Real.cosh x * Real.cosh y := by
    rw [masterResidual_of_neg hK] at hmaster
    dsimp only [x, y, z]; linarith
  have hx_pos : 0 < x := by
    refine lt_of_le_of_ne hx0 fun h0 ↦ ?_
    rw [← h0, Real.cosh_zero, one_mul] at hcosh_eq
    have heq_ang : z = y := Real.cosh_injOn hz0.le hy0.le hcosh_eq
    have : y < z := mul_lt_mul_of_pos_left (by linarith) hs
    linarith
  have hsinhx : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx_pos
  have hsinhy : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy0
  have hsinhz : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz0
  have hz_lt_xy : z < x + y := by
    have hcosh_lt : Real.cosh z < Real.cosh (x + y) := by
      rw [Real.cosh_add, hcosh_eq]; nlinarith [mul_pos hsinhx hsinhy]
    exact (abs_of_pos hz0).symm.trans_lt
      ((Real.cosh_lt_cosh.mp hcosh_lt).trans_eq (abs_of_pos (by linarith)))
  have hx_lt_yz : x < y + z := by
    have hsinh_sq : Real.sinh z ^ 2 = Real.sinh x ^ 2 + Real.cosh x ^ 2 * Real.sinh y ^ 2 := by
      have h1 := Real.cosh_sq_sub_sinh_sq z
      have h2 := Real.cosh_sq_sub_sinh_sq x
      have h3 := Real.cosh_sq_sub_sinh_sq y
      rw [hcosh_eq] at h1
      linear_combination -h1 + Real.cosh x ^ 2 * h3 + h2
    have hgt : Real.cosh x * Real.sinh y < Real.sinh z := by
      have hsq : (Real.cosh x * Real.sinh y) ^ 2 < Real.sinh z ^ 2 := by
        rw [mul_pow, hsinh_sq]; nlinarith [sq_pos_of_pos hsinhx]
      nlinarith [Real.cosh_pos x]
    have hcosh_lt : Real.cosh x < Real.cosh (y + z) := by
      rw [Real.cosh_add, hcosh_eq]
      have hid : Real.cosh y * (Real.cosh x * Real.cosh y) + Real.sinh y * Real.sinh z -
          Real.cosh x = Real.sinh y * (Real.cosh x * Real.sinh y + Real.sinh z) := by
        linear_combination Real.cosh x * Real.cosh_sq_sub_sinh_sq y
      have hpos_comb : 0 < Real.cosh x * Real.sinh y + Real.sinh z := by positivity
      linarith [mul_pos hsinhy hpos_comb]
    exact (abs_of_pos hx_pos).symm.trans_lt
      ((Real.cosh_lt_cosh.mp hcosh_lt).trans_eq (abs_of_pos (by linarith)))
  have hsub_tri : IsStrictTriangle (dist p m₀) (dist q r / 2) (dist p q) := by
    have hpm_pos : 0 < dist p m₀ := (mul_pos_iff_of_pos_left hs).mp hx_pos
    refine isStrictTriangle_iff.mpr ⟨hpm_pos, half_pos hqr, hpq, ?_, ?_, ?_⟩
    · exact (mul_lt_mul_iff_right₀ hs).mp (by dsimp only [x, y, z] at *; linarith)
    · linarith
    · exact (mul_lt_mul_iff_right₀ hs).mp (by dsimp only [x, y, z] at *; linarith)
  have hang_mid : ∀ u : SpaceForm.HyperbolicSpace n K,
      dist m₀ u = dist q r / 2 → dist p u = dist p q →
      hyperbolicVertexAngle m₀ p u = Real.pi / 2 := by
    intro u hmu hpu
    have hlaw := hyperbolicSpace_law_of_cosines hK m₀ p u
    rw [hmu, dist_comm m₀ p, hpu, hcosh_eq] at hlaw
    have h0 : Real.sinh (Real.sqrt (-K) * dist p m₀) *
        Real.sinh (Real.sqrt (-K) * (dist q r / 2)) *
        Real.cos (hyperbolicVertexAngle m₀ p u) = 0 := by linarith
    have hcos0 : Real.cos (hyperbolicVertexAngle m₀ p u) = 0 := by
      rcases mul_eq_zero.mp h0 with h12 | h3
      · rcases mul_eq_zero.mp h12 with h1 | h2
        · exfalso; dsimp only [x] at hsinhx; linarith
        · exfalso; dsimp only [y] at hsinhy; linarith
      · exact h3
    exact Real.injOn_cos (hyperbolicVertexAngle_mem_Icc m₀ p u)
      ⟨by positivity, by linarith [Real.pi_pos]⟩ (hcos0.trans Real.cos_pi_div_two.symm)
  exact ⟨hang_mid q (by rw [dist_comm, hqm]) rfl, hang_mid r hmr hiso.symm,
    discreteSectionalCurvature_eq_of_root hsub_tri (hK.le.trans (by positivity)) hmaster
      (Or.inl hK.ne)⟩

/-- **Full hyperbolic cut-and-bisect recovery** (Figs. `\ref{fig:tikzTriang}` &
`\ref{fig:embedded}`): any strict hyperbolic triangle `(p, q, r)` with `dist p q ≤ dist p r` can
be cut along `hyperbolicGeodesicSegment p r` to an isosceles triangle `(p, q, r')` and bisected
at `m ∈ hyperbolicGeodesicSegment q r'` to form right-angled geodesic triangles recovering
`isoscelesBisectionCurvature p q r' m = K`. -/
theorem hyperbolicSpace_exists_cut_bisection_recovery {n : ℕ} {K : ℝ} (hK : K < 0)
    {p q r : SpaceForm.HyperbolicSpace n K}
    (htri : IsStrictTriangle (dist p q) (dist p r) (dist q r))
    (hle : dist p q ≤ dist p r) :
    ∃ r' ∈ SpaceForm.hyperbolicGeodesicSegment p r,
      ∃ m ∈ SpaceForm.hyperbolicGeodesicSegment q r',
      dist p r' = dist p q ∧ dist r' r = dist p r - dist p q ∧
      IsIsoscelesGeodesicBisection p q r' m ∧
      hyperbolicVertexAngle m p q = Real.pi / 2 ∧
      isoscelesBisectionCurvature p q r' m = K := by
  have hs := Real.sqrt_pos.mpr (neg_pos.mpr hK)
  rcases isStrictTriangle_iff.mp htri with ⟨hpq, hpr, hqr, hqr_lt, hpr_lt, hpq_lt⟩
  rcases hyperbolicSpace_exists_segment_cut hK p r hpq.le hle with
    ⟨r', hr'_seg, hpr', hrr'⟩
  have hqr'_pos : 0 < dist q r' := by
    by_contra hle0
    have h0 : dist q r' = 0 := le_antisymm (not_lt.mp hle0) dist_nonneg
    have hqr'_eq : q = r' := eq_of_dist_eq_zero h0
    subst hqr'_eq; linarith
  have hqr'_lt : dist q r' < dist p q + dist p r' := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hr'_eq : r' = r := by
        rw [dist_comm] at hrr'; exact (eq_of_dist_eq_zero (by linarith)).symm
      subst hr'_eq; linarith
    · by_contra hge
      have htri_le : dist q r' ≤ dist q p + dist p r' := dist_triangle q p r'
      have heq_sum : dist q r' = 2 * dist p q := by
        rw [dist_comm q p, hpr'] at htri_le; rw [hpr'] at hge; linarith
      rcases SpaceForm.mem_hyperbolicGeodesicSegment.mp hr'_seg with ⟨a, b, ha, hb, hr'eq⟩
      set θ := Real.sqrt (-K) * dist p r
      set α := Real.sqrt (-K) * dist p q
      have hα_pos : 0 < α := mul_pos hs hpq
      have hθ_pos : 0 < θ := mul_pos hs hpr
      have hsinh_θ : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
      have hsinh_α : 0 < Real.sinh α := Real.sinh_pos_iff.mpr hα_pos
      have hpp_lor : TauCeti.lorentzForm
          (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) p.toHyperboloid = -1 := by
        rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; exact p.val.lorentzForm_self_eq_neg_one
      have hrr_lor : TauCeti.lorentzForm
          (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = -1 := by
        rw [SpaceForm.HyperbolicSpace.toHyperboloid_def]; exact r.val.lorentzForm_self_eq_neg_one
      have hpr_lor : TauCeti.lorentzForm
          (p.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) r.toHyperboloid = -Real.cosh θ := by
        have h := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p r
        dsimp only [θ]; linarith
      have h_ab1 : a + b * Real.cosh θ = Real.cosh α := by
        have h := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK p r'
        rw [hpr', hr'eq] at h
        simp only [map_add, map_smul, smul_eq_mul, hpp_lor, hpr_lor] at h
        dsimp only [α]; linarith
      have h_ab2 : a * Real.cosh θ + b = Real.cosh (θ - α) := by
        have h := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK r' r
        rw [hrr', hr'eq] at h
        simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hrr_lor, hpr_lor] at h
        have hdiff : Real.sqrt (-K) * (dist p r - dist p q) = θ - α := by
          dsimp only [θ, α]; ring
        rw [hdiff] at h; linarith
      have hid_a : Real.cosh θ * Real.cosh (θ - α) - Real.cosh α =
          Real.sinh θ * Real.sinh (θ - α) := by
        have hc := Real.cosh_sub θ (θ - α)
        rw [show θ - (θ - α) = α by ring] at hc; linarith
      have ha_eq : a = Real.sinh (θ - α) / Real.sinh θ := by
        have hsq : a * Real.sinh θ ^ 2 = Real.sinh θ * Real.sinh (θ - α) := by
          have hcs := Real.cosh_sq_sub_sinh_sq θ
          calc a * Real.sinh θ ^ 2 = (a * Real.cosh θ + b) * Real.cosh θ -
                (a + b * Real.cosh θ) - a * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2 - 1) := by ring
            _ = Real.cosh θ * Real.cosh (θ - α) - Real.cosh α := by rw [h_ab1, h_ab2, hcs]; ring
            _ = Real.sinh θ * Real.sinh (θ - α) := hid_a
        rw [eq_div_iff hsinh_θ.ne']; exact mul_left_cancel₀ hsinh_θ.ne' (by linear_combination hsq)
      have hb_eq : b = Real.sinh α / Real.sinh θ := by
        have hid_b : Real.cosh θ * Real.cosh α - Real.cosh (θ - α) = Real.sinh θ * Real.sinh α := by
          rw [Real.cosh_sub]; ring
        have hsq : b * Real.sinh θ ^ 2 = Real.sinh θ * Real.sinh α := by
          have hcs := Real.cosh_sq_sub_sinh_sq θ
          calc b * Real.sinh θ ^ 2 = (a + b * Real.cosh θ) * Real.cosh θ -
                (a * Real.cosh θ + b) - b * (Real.cosh θ ^ 2 - Real.sinh θ ^ 2 - 1) := by ring
            _ = Real.cosh θ * Real.cosh α - Real.cosh (θ - α) := by rw [h_ab1, h_ab2, hcs]; ring
            _ = Real.sinh θ * Real.sinh α := hid_b
        rw [eq_div_iff hsinh_θ.ne']; exact mul_left_cancel₀ hsinh_θ.ne' (by linear_combination hsq)
      have hqr'_cosh : Real.cosh (2 * α) =
          a * Real.cosh α + b * Real.cosh (Real.sqrt (-K) * dist q r) := by
        have h := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK q r'
        have hqp := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK q p
        have hqr_c := SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist hK q r
        rw [dist_comm q p] at hqp
        rw [heq_sum, show Real.sqrt (-K) * (2 * dist p q) = 2 * α by dsimp only [α]; ring,
          hr'eq] at h
        simp only [map_add, map_smul, smul_eq_mul] at h
        dsimp only [α] at h ⊢
        linear_combination h - a * hqp - b * hqr_c
      rw [ha_eq, hb_eq, show 2 * α = α + α by ring, Real.cosh_add] at hqr'_cosh
      have hmul : Real.sinh α * Real.cosh (Real.sqrt (-K) * dist q r) =
          Real.sinh α * Real.cosh (θ + α) := by
        have h1 : Real.sinh θ * (Real.cosh α * Real.cosh α + Real.sinh α * Real.sinh α) =
            Real.sinh (θ - α) * Real.cosh α +
              Real.sinh α * Real.cosh (Real.sqrt (-K) * dist q r) := by
          calc Real.sinh θ * (Real.cosh α * Real.cosh α + Real.sinh α * Real.sinh α)
              = Real.sinh θ * (Real.sinh (θ - α) / Real.sinh θ * Real.cosh α +
                  Real.sinh α / Real.sinh θ * Real.cosh (Real.sqrt (-K) * dist q r)) := by
                rw [hqr'_cosh]
            _ = Real.sinh (θ - α) * Real.cosh α +
                  Real.sinh α * Real.cosh (Real.sqrt (-K) * dist q r) := by
                field_simp [hsinh_θ.ne']
        rw [Real.sinh_sub] at h1; rw [Real.cosh_add]; linarith
      have hcosh_eq : Real.cosh (Real.sqrt (-K) * dist q r) =
          Real.cosh (Real.sqrt (-K) * (dist p r + dist p q)) := by
        rw [mul_add]; exact mul_left_cancel₀ hsinh_α.ne' hmul
      have hcol : dist q r = dist p r + dist p q :=
        mul_left_cancel₀ hs.ne'
          (Real.cosh_injOn (mul_nonneg hs.le dist_nonneg)
            (mul_nonneg hs.le (add_nonneg dist_nonneg dist_nonneg)) hcosh_eq)
      linarith
  have hsub_tri : IsStrictTriangle (dist p q) (dist p r') (dist q r') :=
    isStrictTriangle_iff.mpr ⟨hpq, by linarith, hqr'_pos, hqr'_lt, by linarith, by linarith⟩
  rcases hyperbolicSpace_exists_midpoint_identity hK p q r' with ⟨m, hm_seg, hqm, hmr', _⟩
  have hbis : IsIsoscelesGeodesicBisection p q r' m := ⟨hpr'.symm, hqm, hmr'⟩
  rcases hyperbolicSpace_isoscelesBisectionCurvature_eq hK hbis hsub_tri with
    ⟨hang_q, _, hcurv⟩
  exact ⟨r', hr'_seg, m, hm_seg, hpr', hrr', hbis, hang_q, hcurv⟩

/-- Non-vacuity witness on `SpaceForm.SphereSpace 2 1`: an explicit octant geodesic triangle is
cut, bisected at its midpoint, and recovers curvature `1` with midpoint right angle `π / 2`. -/
theorem exists_sphereSpace_bisection_recovery_witness :
    ∃ (p q r r' m : SpaceForm.SphereSpace 2 1),
      r' ∈ SpaceForm.sphereGeodesicSegment p r ∧
      m ∈ SpaceForm.sphereGeodesicSegment q r' ∧
      IsIsoscelesGeodesicBisection p q r' m ∧
      sphereVertexAngle m p q = Real.pi / 2 ∧
      isoscelesBisectionCurvature p q r' m = 1 := by
  let p : SpaceForm.SphereSpace 2 1 := SpaceForm.SphereSpace.northPole
  let q : SpaceForm.SphereSpace 2 1 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  let r : SpaceForm.SphereSpace 2 1 := ⟨⟨EuclideanSpace.single 1 1, by simp⟩⟩
  have hli : LinearIndependent ℝ ![p.val.1, q.val.1, r.val.1] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hg
    fin_cases i
    · simpa [p, q, r] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hg
    · simpa [p, q, r] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hg
    · simpa [p, q, r] using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hg
  obtain ⟨htri, hperim⟩ :=
    sphereSpace_isStrictTriangle_and_perim_of_linearIndependent zero_lt_one hli
  have hle : dist p q ≤ dist p r := by
    rw [SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one,
      SpaceForm.SphereSpace.dist_eq_of_pos zero_lt_one]
    have hpq : ⟪p.val.1, q.val.1⟫ = 0 := by simp [p, q, PiLp.inner_apply]
    have hpr : ⟪p.val.1, r.val.1⟫ = 0 := by simp [p, r, PiLp.inner_apply]
    rw [hpq, hpr]
  obtain ⟨r', hr'_seg, m, hm_seg, _, _, hbis, hang, hcurv⟩ :=
    sphereSpace_exists_cut_bisection_recovery zero_lt_one htri hperim hle
  exact ⟨p, q, r, r', m, hr'_seg, hm_seg, hbis, hang, hcurv⟩

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: an explicit right triangle `(0, e₀, e₁)` is
cut, bisected at its midpoint, and recovers curvature `0` with midpoint right angle `π / 2`. -/
theorem exists_euclidean_bisection_recovery_witness :
    ∃ (p q r r' m : EuclideanSpace ℝ (Fin 2)),
      r' ∈ segment ℝ p r ∧
      m ∈ segment ℝ q r' ∧
      IsIsoscelesGeodesicBisection p q r' m ∧
      ∠ p m q = Real.pi / 2 ∧
      isoscelesBisectionCurvature p q r' m = 0 := by
  let p : EuclideanSpace ℝ (Fin 2) := 0
  let q : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let r : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hpq : dist p q = 1 := by simp [p, q]
  have hpr : dist p r = 1 := by simp [p, r]
  have hqr : dist q r = Real.sqrt 2 := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [q, r]; norm_num
  have hsqrt_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt (2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have htri : IsStrictTriangle (dist p q) (dist p r) (dist q r) := by
    rw [hpq, hpr, hqr]
    exact isStrictTriangle_iff.mpr ⟨zero_lt_one, zero_lt_one, by positivity, by linarith,
      by linarith, by linarith⟩
  obtain ⟨r', hr'_seg, m, hm_seg, _, _, hbis, hang, hcurv⟩ :=
    euclidean_exists_cut_bisection_recovery htri (by rw [hpq, hpr])
  exact ⟨p, q, r, r', m, hr'_seg, hm_seg, hbis, hang, hcurv⟩

/-- Non-vacuity witness on `SpaceForm.HyperbolicSpace 2 (-1)`: an explicit triangle in
$\mathbb{H}^2(-1)$ is cut, bisected at its midpoint, and recovers curvature `-1` with midpoint
right angle `π / 2`. -/
theorem exists_hyperbolicSpace_bisection_recovery_witness :
    ∃ (p q r r' m : SpaceForm.HyperbolicSpace 2 (-1)),
      r' ∈ SpaceForm.hyperbolicGeodesicSegment p r ∧
      m ∈ SpaceForm.hyperbolicGeodesicSegment q r' ∧
      IsIsoscelesGeodesicBisection p q r' m ∧
      hyperbolicVertexAngle m p q = Real.pi / 2 ∧
      isoscelesBisectionCurvature p q r' m = -1 := by
  let p : SpaceForm.HyperbolicSpace 2 (-1) := SpaceForm.HyperbolicSpace.origin
  let q : SpaceForm.HyperbolicSpace 2 (-1) :=
    (SpaceForm.HyperbolicSpace.homeomorphEuclidean 2 (-1)).symm (EuclideanSpace.single 0 1)
  let r : SpaceForm.HyperbolicSpace 2 (-1) :=
    (SpaceForm.HyperbolicSpace.homeomorphEuclidean 2 (-1)).symm (EuclideanSpace.single 1 1)
  have hq_val : (q.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      (Real.sqrt 2, EuclideanSpace.single 0 1) := by
    rw [SpaceForm.HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]; simp; norm_num
  have hr_val : (r.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin 2)) =
      (Real.sqrt 2, EuclideanSpace.single 1 1) := by
    rw [SpaceForm.HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]; simp; norm_num
  have hd_eq : ∀ x y : SpaceForm.HyperbolicSpace 2 (-1),
      dist x y = TauCeti.Hyperboloid.hyperboloidDist x.toHyperboloid y.toHyperboloid := by
    intro x y
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0), neg_neg,
      Real.sqrt_one, div_one, TauCeti.HyperboloidSpace.dist_eq,
      SpaceForm.HyperbolicSpace.toHyperboloid_def, SpaceForm.HyperbolicSpace.toHyperboloid_def]
  have hpq_ne : q.toHyperboloid ≠ p.toHyperboloid := fun h ↦ by
    have h0 := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin 2) ↦ v.2 0) (congrArg Subtype.val h)
    rw [hq_val, SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin] at h0; simp at h0
  have hpr_ne : r.toHyperboloid ≠ p.toHyperboloid := fun h ↦ by
    have h0 := congrArg (fun v : ℝ × EuclideanSpace ℝ (Fin 2) ↦ v.2 1) (congrArg Subtype.val h)
    rw [hr_val, SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin] at h0; simp at h0
  have hright : TauCeti.Hyperboloid.hyperboloidAngle
      p.toHyperboloid q.toHyperboloid r.toHyperboloid = Real.pi / 2 := by
    rw [TauCeti.Hyperboloid.hyperboloidAngle_eq_pi_div_two_iff hpq_ne hpr_ne,
      TauCeti.Hyperboloid.cosh_hyperboloidDist, TauCeti.Hyperboloid.cosh_hyperboloidDist,
      TauCeti.Hyperboloid.cosh_hyperboloidDist]
    simp only [p, SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin, hq_val, hr_val,
      TauCeti.lorentzForm_apply, inner_zero_left, zero_sub, one_mul, neg_neg, PiLp.inner_apply,
      Fin.sum_univ_two, PiLp.single_apply]
    norm_num
  have hnoncol := (TauCeti.Hyperboloid.isNoncollinearTriple_iff_angle_mem_Ioo
    p.toHyperboloid q.toHyperboloid r.toHyperboloid).mpr
    ⟨hpq_ne, hpr_ne, by rw [hright]; positivity, by rw [hright]; linarith [Real.pi_pos]⟩
  rcases TauCeti.Hyperboloid.isNoncollinearTriple_iff.mp hnoncol with ⟨h1, h2, h3⟩
  have htri : IsStrictTriangle (dist p q) (dist p r) (dist q r) := by
    rw [hd_eq p q, hd_eq p r, hd_eq q r] at *
    exact isStrictTriangle_iff.mpr
      ⟨(TauCeti.Hyperboloid.hyperboloidDist_pos_iff _ _).mpr hpq_ne.symm,
       (TauCeti.Hyperboloid.hyperboloidDist_pos_iff _ _).mpr hpr_ne.symm,
       (TauCeti.Hyperboloid.hyperboloidDist_pos_iff _ _).mpr
         (TauCeti.Hyperboloid.ne_of_isNoncollinearTriple_qr hnoncol), h1, h2, h3⟩
  have hle : dist p q ≤ dist p r := by
    have hc : Real.cosh (dist p q) = Real.cosh (dist p r) := by
      rw [hd_eq p q, hd_eq p r, TauCeti.Hyperboloid.cosh_hyperboloidDist,
        TauCeti.Hyperboloid.cosh_hyperboloidDist]
      simp [p, hq_val, hr_val, TauCeti.lorentzForm_apply]
    exact (Real.cosh_injOn dist_nonneg dist_nonneg hc).le
  obtain ⟨r', hr'_seg, m, hm_seg, _, _, hbis, hang, hcurv⟩ :=
    hyperbolicSpace_exists_cut_bisection_recovery (by norm_num : (-1 : ℝ) < 0) htri hle
  exact ⟨p, q, r, r', m, hr'_seg, hm_seg, hbis, hang, hcurv⟩

end GeodesicBisectionRecovery

end Papers.arxiv_2212_04406

end

