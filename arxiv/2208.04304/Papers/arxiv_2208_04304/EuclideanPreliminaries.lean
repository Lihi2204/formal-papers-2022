module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Song Dai, "A Remark on the Rigidity of
   Delaunay Triangulated Plane", arXiv:2208.04304 (v1), https://arxiv.org/abs/2208.04304. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.GeodesicStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Restriction
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Euclidean PL Metrics, Circumcircle Delaunay Equivalence, Subcomplex Polyhedra, and Estimates

This module formalizes in Lean with standard axioms the Euclidean piecewise-linear (PL) metric
preliminaries, circumcircle characterization of the Euclidean Delaunay condition, subcomplex
polyhedra and covered-ball finiteness properties, vertex degree bounds, and single-triangle
edge-ratio and conformal-factor gradient estimates for Song Dai's paper *A Remark on the Rigidity
of Delaunay Triangulated Plane* (`arXiv:2208.04304v1`).

## Main declarations

- Euclidean PL metric predicates, curvature, dilation invariance, and cotangent weights:
  `IsUniformlyAcute`, `IsUniformlyAcute.isUniformlyDelaunay`, `IsUniformlyAcute.isDelaunay`,
  `IsUniformlyAcute.isUniformlyNondegenerate`, `IsFlatPLMetric`,
  `IsGeodesicHomeomorphism.isFlatPLMetric`, `boundaryCurvature`,
  `discreteCurvature_conformalScale_const`, `boundaryCurvature_conformalScale_const`,
  `cotanWeight_nonneg_of_two_opp`, `cotanWeight_ge_tan_half_of_two_opp`,
  `cotanWeight_nonneg_of_isLinkCycle`, `cotanWeight_ge_tan_half_of_isLinkCycle`.
- Planar circumcircles and Delaunay empty-circumdisk equivalence:
  `circumcenter`, `openCircumdisk`, `existsUnique_circumcenter`,
  `delaunay_angle_sum_le_pi_iff_notMem_openCircumdisk`,
  `IsGeodesicEmbedding.triangleDet_mul_neg_of_shared_edge`,
  `IsGeodesicEmbedding.isDelaunay_iff_notMem_openCircumdisk`.
- Subcomplex polyhedra, covered-disk vertex finiteness, and vertex degree bounds:
  `subcomplexPolyhedron`, `inducedSubcomplex`, `inducedSubcomplexIncl`,
  `range_inducedSubcomplexIncl`, `finite_vertices_mem_closedBall_of_isEmbedding`,
  `finite_vertices_mem_ball_of_isEmbedding`, `subcomplexPolyhedron_ball_mem_and_adj`,
  `subcomplexPolyhedron_ball_edge_mem`,
  `image_subcomplexPolyhedron_inducedSubcomplex_subset_convex`,
  `degree_le_two_pi_div_of_isLinkCycle`, `degree_le_two_pi_div_of_geodesicHomeomorphism`,
  `degree_le_two_pi_div_add_one`, `degree_estimate_boundary_counterexample`.
- Edge-length ratios, conformal-factor gradient estimate, and triangle area bounds:
  `edge_ratio_bounds_of_uniformlyNondegenerate`,
  `exp_half_sub_ge_sin_sq_of_uniformlyNondegenerate`, `conformal_factor_grad_estimate`,
  `grad_estimate_literal_sign_counterexample`,
  `triangle_area_bounds_of_uniformlyNondegenerate` (all in namespace `Papers.«arxiv-2208.04304»`).

## Source correspondence

Corresponds to `Delaunay.tex` (`arXiv:2208.04304v1`):
- Section 1, lines 76--80: `IsUniformlyAcute`, `IsUniformlyAcute.isUniformlyDelaunay`,
  `IsUniformlyAcute.isDelaunay`, `IsUniformlyAcute.isUniformlyNondegenerate`.
- Section 1, Remark 1.1 (lines 81--83): `circumcenter`, `openCircumdisk`,
  `delaunay_angle_sum_le_pi_iff_notMem_openCircumdisk`,
  `IsGeodesicEmbedding.isDelaunay_iff_notMem_openCircumdisk`.
- Section 1, Remark 1.2 (lines 84--86): `degree_le_two_pi_div_of_isLinkCycle`,
  `degree_le_two_pi_div_of_geodesicHomeomorphism`, `degree_le_two_pi_div_add_one`,
  `degree_estimate_boundary_counterexample`.
- Section 1, lines 89--98 and Remark 1.3 (lines 96--98): `IsFlatPLMetric`,
  `IsGeodesicHomeomorphism.isFlatPLMetric`, `boundaryCurvature`,
  `discreteCurvature_conformalScale_const`, `boundaryCurvature_conformalScale_const`,
  `cotanWeight_nonneg_of_two_opp`, `cotanWeight_ge_tan_half_of_two_opp`,
  `cotanWeight_nonneg_of_isLinkCycle`, `cotanWeight_ge_tan_half_of_isLinkCycle`.
- Section 4, lines 246 and 260--263: `subcomplexPolyhedron`, `inducedSubcomplex`,
  `inducedSubcomplexIncl`, `range_inducedSubcomplexIncl`,
  `finite_vertices_mem_closedBall_of_isEmbedding`, `finite_vertices_mem_ball_of_isEmbedding`,
  `subcomplexPolyhedron_ball_mem_and_adj`, `subcomplexPolyhedron_ball_edge_mem`,
  `image_subcomplexPolyhedron_inducedSubcomplex_subset_convex`.
- Section 4, Lemma 4.3 (`\label{grad estimate}`, lines 250--256):
  `edge_ratio_bounds_of_uniformlyNondegenerate`,
  `exp_half_sub_ge_sin_sq_of_uniformlyNondegenerate`, `conformal_factor_grad_estimate`,
  `grad_estimate_literal_sign_counterexample`, `triangle_area_bounds_of_uniformlyNondegenerate`.

## Formalization notes

- Section 1, Remark 1.2 (`arXiv:2208.04304v1`, lines 84--86) states $\deg i \le 2\pi / \epsilon$
  for all $i \in V$ under the $\epsilon$-uniformly nondegenerate condition without restricting to
  interior vertices of a planar geodesic embedding. On a planar geodesic embedding of a surface
  with boundary, a boundary vertex can have $\deg i = 7 > 2\pi / \epsilon$
  (`degree_estimate_boundary_counterexample`); the sharp general bound for planar geodesic
  embeddings is $\deg i \le 2\pi / \epsilon + 1$ (`degree_le_two_pi_div_add_one`), while
  $\deg i \le 2\pi / \epsilon$ holds at interior vertices (`degree_le_two_pi_div_of_isLinkCycle`)
  and globally for planar geodesic homeomorphisms (`degree_le_two_pi_div_of_geodesicHomeomorphism`).
- Section 1, line 95 (`arXiv:2208.04304v1`) reuses the symbol $\epsilon$ in $\eta \ge \epsilon > 0$
  for the positive lower bound on the cotangent edge weight under the $\epsilon$-uniformly Delaunay
  condition $\theta^k_{ij} + \theta^l_{ij} \le \pi - \epsilon$; in terms of the angle gap
  $\epsilon$, the sharp lower bound is $\eta_{ij} \ge \tan(\epsilon / 2) > 0$
  (`cotanWeight_ge_tan_half_of_two_opp`).
- Section 4, Lemma 4.3 (`\label{grad estimate}`, `arXiv:2208.04304v1`, lines 251--256) writes
  $|u_i - u_j| \le 4 \log \sin \epsilon$ (writing $\le \sin^2 \epsilon$ on line 254 where the lower
  bound $\ge \sin^2 \epsilon$ used later on line 272 holds). Because $\epsilon \le \pi / 3$ on
  every triangle, $\log \sin \epsilon < 0$ (`grad_estimate_literal_sign_counterexample`); the sharp
  repaired estimate is $|u_i - u_j| \le -4 \log \sin \epsilon$ (`conformal_factor_grad_estimate`).
-/

@[expose] public section

namespace Papers.arxiv_2208_04304

open DiscreteConformal PreAbstractSimplicialComplex AbstractSimplicialComplex TauCeti.Green
open scoped Real

/-! ### 1. Euclidean PL Metric Predicates, Curvature, Dilation Invariance, and Cotan Weights -/

section EuclideanPredicatesAndCurvature
variable {V : Type*}

/-- An edge-length function `l` on `T` is `ε`-uniformly acute if `0 < ε` and every interior angle
of every combinatorial triangle in `T` is at most `π / 2 - ε`. -/
def IsUniformlyAcute (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → triAngle l i j k ≤ Real.pi / 2 - ε

/-- Definitional unfolding of `IsUniformlyAcute`. -/
lemma isUniformlyAcute_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (ε : ℝ) :
    IsUniformlyAcute T l ε ↔
      0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → triAngle l i j k ≤ Real.pi / 2 - ε := Iff.rfl
/-- Characterization of `IsUniformlyAcute` by positivity of `ε` and the upper angle bound
`π / 2 - ε`. -/
@[simp, grind =] lemma isUniformlyAcute_iff {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    {ε : ℝ} : IsUniformlyAcute T l ε ↔
      0 < ε ∧ ∀ i j k : V, IsTriangle T i j k → triAngle l i j k ≤ Real.pi / 2 - ε := Iff.rfl
/-- The acuteness margin `ε` of an `ε`-uniformly acute metric is strictly positive. -/
lemma IsUniformlyAcute.eps_pos {T : AbstractSimplicialComplex V} {l : V → V → ℝ} {ε : ℝ}
    (h : IsUniformlyAcute T l ε) : 0 < ε := h.1
/-- Under `IsUniformlyAcute T l ε`, every triangle angle is at most `π / 2 - ε`. -/
lemma IsUniformlyAcute.angle_le {T : AbstractSimplicialComplex V} {l : V → V → ℝ} {ε : ℝ}
    (h : IsUniformlyAcute T l ε) {i j k : V} (htri : IsTriangle T i j k) :
    triAngle l i j k ≤ Real.pi / 2 - ε := h.2 i j k htri

/-- Every `ε`-uniformly acute edge-length function is `(2 * ε)`-uniformly Delaunay. -/
theorem IsUniformlyAcute.isUniformlyDelaunay {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} {ε : ℝ} (h : IsUniformlyAcute T l ε) : IsUniformlyDelaunay T l (2 * ε) :=
  ⟨by linarith [h.eps_pos], fun _ _ _ _ _ h1 h2 ↦ by
    linarith [h.angle_le h1.rot', h.angle_le h2.rot']⟩

/-- Every `ε`-uniformly acute edge-length function satisfies the Delaunay condition. -/
theorem IsUniformlyAcute.isDelaunay {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} {ε : ℝ} (h : IsUniformlyAcute T l ε) : IsDelaunay T l :=
  h.isUniformlyDelaunay.isDelaunay

/-- Every `ε`-uniformly acute piecewise-linear metric is `(2 * ε)`-uniformly nondegenerate, since
each interior angle equals `π` minus the other two angles. -/
theorem IsUniformlyAcute.isUniformlyNondegenerate {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {ε : ℝ} (h : IsUniformlyAcute T l ε) :
    IsUniformlyNondegenerate T l (2 * ε) :=
  ⟨by linarith [h.eps_pos], fun i j k htri ↦ by
    linarith [triAngle_sum_eq_pi hl htri, h.angle_le htri.rot, h.angle_le htri.rot']⟩

/-- An edge-length function `l` on `T` is flat if its discrete Gaussian curvature vanishes at every
vertex `i : V`. -/
def IsFlatPLMetric (T : AbstractSimplicialComplex V) (l : V → V → ℝ) : Prop :=
  ∀ i : V, discreteCurvature T l i = 0
/-- Definitional unfolding of `IsFlatPLMetric`. -/
lemma isFlatPLMetric_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) :
    IsFlatPLMetric T l ↔ ∀ i : V, discreteCurvature T l i = 0 := Iff.rfl
/-- Characterization of `IsFlatPLMetric` by vanishing `discreteCurvature` at all vertices. -/
@[simp, grind =] lemma isFlatPLMetric_iff {T : AbstractSimplicialComplex V} {l : V → V → ℝ} :
    IsFlatPLMetric T l ↔ ∀ i : V, discreteCurvature T l i = 0 := Iff.rfl

/-- For any planar (`dim_ℝ E = 2`) geodesic homeomorphism of a locally finite triangulated surface,
every vertex link is a cycle and the induced PL metric is flat (`discreteCurvature = 0`
everywhere). -/
theorem IsGeodesicHomeomorphism.isFlatPLMetric {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : Module.finrank ℝ E = 2) {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → E}
    (hφ : IsGeodesicHomeomorphism T φ) : IsFlatPLMetric T (inducedMetric T φ) :=
  fun i ↦ hφ.isGeodesicEmbedding.discreteCurvature_eq_zero hdim
    (hφ.isLinkCycle_of_isLocallyFiniteSurface hdim hsurf i)

/-- Specialization of `IsGeodesicHomeomorphism.isFlatPLMetric` to geodesic homeomorphisms into `ℂ`.
-/
theorem isFlatPLMetric_inducedMetric_of_geodesicHomeomorphism {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) : IsFlatPLMetric T (inducedMetric T φ) :=
  IsGeodesicHomeomorphism.isFlatPLMetric Complex.finrank_real_complex hsurf hφ

/-- Discrete geodesic boundary curvature at a boundary vertex `i : V`:
$K^{\partial}_i(l) = \pi - \frac{1}{2} \sum_{(j, k)} \theta_l^i(j, k)$ over ordered pairs `(j, k)`
forming a triangle `{i, j, k}` of `T`. -/
noncomputable def boundaryCurvature (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) : ℝ :=
  Real.pi - (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, triAngle l i p.1.1 p.1.2
/-- Definitional unfolding of `boundaryCurvature`. -/
lemma boundaryCurvature_def (T : AbstractSimplicialComplex V) (l : V → V → ℝ) (i : V) :
    boundaryCurvature T l i = Real.pi -
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, triAngle l i p.1.1 p.1.2 := rfl
/-- Evaluation formula for `boundaryCurvature`. -/
@[simp, grind =] lemma boundaryCurvature_apply (T : AbstractSimplicialComplex V) (l : V → V → ℝ)
    (i : V) : boundaryCurvature T l i = Real.pi -
      (1 / 2 : ℝ) * ∑ᶠ p : {p : V × V // IsTriangle T i p.1 p.2}, triAngle l i p.1.1 p.1.2 := rfl
/-- Exact relation `boundaryCurvature T l i = discreteCurvature T l i - π`. -/
lemma boundaryCurvature_eq_discreteCurvature_sub_pi (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (i : V) : boundaryCurvature T l i = discreteCurvature T l i - Real.pi := by
  rw [boundaryCurvature_def, discreteCurvature_def]; ring

/-- Scaling a PL metric by a constant conformal factor `fun _ ↦ c` preserves `IsPLMetric`. -/
theorem isPLMetric_conformalScale_const {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) (c : ℝ) : IsPLMetric T (conformalScale (fun _ ↦ c) l) := by
  refine ⟨conformalScale_symm hl.symm _, fun _ _ hadj ↦ conformalScale_pos_iff.mpr
    (hl.pos_of_adj hadj), fun i j k htri ↦ ?_⟩
  have hc2 : (c + c) / 2 = c := by ring
  simp only [conformalScale_apply, hc2]
  linarith [mul_lt_mul_of_pos_left (hl.triangle_ineq htri) (Real.exp_pos c)]

/-- Triangle interior angles are invariant under constant conformal scaling `u = fun _ ↦ c`. -/
theorem triAngle_conformalScale_const (l : V → V → ℝ) (c : ℝ) (i j k : V) :
    triAngle (conformalScale (fun _ ↦ c) l) i j k = triAngle l i j k := by
  have hc2 : (c + c) / 2 = c := by ring
  have heq : conformalScale (fun _ : V ↦ c) l = fun a b ↦ Real.exp c * l a b := by
    ext a b; simp [conformalScale_apply, hc2]
  rw [heq, triAngle_const_mul (Real.exp_pos c).ne']
/-- Interior discrete Gaussian curvature `discreteCurvature` is invariant under constant conformal
scaling `u = fun _ ↦ c`. -/
theorem discreteCurvature_conformalScale_const (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (c : ℝ) (i : V) :
    discreteCurvature T (conformalScale (fun _ ↦ c) l) i = discreteCurvature T l i := by
  simp only [discreteCurvature_def, triAngle_conformalScale_const]
/-- Boundary curvature `boundaryCurvature` is invariant under constant conformal scaling
`u = fun _ ↦ c`. -/
theorem boundaryCurvature_conformalScale_const (T : AbstractSimplicialComplex V)
    (l : V → V → ℝ) (c : ℝ) (i : V) :
    boundaryCurvature T (conformalScale (fun _ ↦ c) l) i = boundaryCurvature T l i := by
  simp only [boundaryCurvature_def, triAngle_conformalScale_const]

/-- If `l'` agrees with `conformalScale (fun _ ↦ c) l` on all $1$-skeleton edges of `T`, then
`discreteCurvature` and `boundaryCurvature` of `l'` coincide with those of `l`. -/
theorem curvature_eq_of_conformalScale_const {T : AbstractSimplicialComplex V}
    {l l' : V → V → ℝ} {c : ℝ}
    (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l' a b = conformalScale (fun _ ↦ c) l a b)
    (i : V) : discreteCurvature T l' i = discreteCurvature T l i ∧
      boundaryCurvature T l' i = boundaryCurvature T l i := by
  have htri_eq (p : {p : V × V // IsTriangle T i p.1 p.2}) :
      triAngle l' i p.1.1 p.1.2 = triAngle l i p.1.1 p.1.2 := by
    rw [triAngle_def, triCosAngle_def, hconf i p.1.1 p.2.adj_12, hconf i p.1.2 p.2.adj_13,
      hconf p.1.1 p.1.2 p.2.adj_23, ← triCosAngle_def, ← triAngle_def,
      triAngle_conformalScale_const]
  exact ⟨by rw [discreteCurvature_def, discreteCurvature_def, finsum_congr htri_eq],
    by rw [boundaryCurvature_def, boundaryCurvature_def, finsum_congr htri_eq]⟩

/-- On any interior edge `{i, j}` shared by exactly two opposite vertices `k₁ ≠ k₂`, the cotangent
edge weight `cotanWeight T l i j` is nonnegative under `IsDelaunay T l`. -/
theorem cotanWeight_nonneg_of_two_opp {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) (hdel : IsDelaunay T l) {i j k₁ k₂ : V} (hne : k₁ ≠ k₂)
    (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) : 0 ≤ cotanWeight T l i j := by
  have h1 := (hopp k₁).mpr (Or.inl rfl); have h2 := (hopp k₂).mpr (Or.inr rfl)
  rw [cotanWeight_eq_half_add_of_two_opp l hne hopp]
  linarith [cotanSum_nonneg_of_add_le_pi (triAngle_pos hl h1.rot') (triAngle_lt_pi hl h1.rot')
    (triAngle_pos hl h2.rot') (triAngle_lt_pi hl h2.rot') (hdel i j k₁ k₂ hne h1 h2)]

/-- On any interior edge `{i, j}` shared by exactly two opposite vertices `k₁ ≠ k₂`, the cotangent
edge weight satisfies `0 < tan (ε / 2)` and `tan (ε / 2) ≤ cotanWeight T l i j` under
`IsUniformlyDelaunay T l ε`. -/
theorem cotanWeight_ge_tan_half_of_two_opp {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {ε : ℝ} (hudel : IsUniformlyDelaunay T l ε)
    {i j k₁ k₂ : V} (hne : k₁ ≠ k₂)
    (hopp : ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂) :
    0 < Real.tan (ε / 2) ∧ Real.tan (ε / 2) ≤ cotanWeight T l i j := by
  have h1 := (hopp k₁).mpr (Or.inl rfl); have h2 := (hopp k₂).mpr (Or.inr rfl)
  have hα0 := triAngle_pos hl h1.rot'; have hαπ := triAngle_lt_pi hl h1.rot'
  have hβ0 := triAngle_pos hl h2.rot'; have hβπ := triAngle_lt_pi hl h2.rot'
  have hle := hudel.2 i j k₁ k₂ hne h1 h2
  rw [cotanWeight_eq_half_add_of_two_opp l hne hopp]
  exact ⟨Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos hudel.1) (by linarith),
    by linarith [cotanSum_ge_of_add_le_pi_sub hα0 hαπ hβ0 hβπ hudel.1 hle]⟩

private lemma exists_two_opp_of_isLinkCycle {T : AbstractSimplicialComplex V} {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hadj : T.oneSkeleton.Adj i j) :
    ∃ k₁ k₂ : V, k₁ ≠ k₂ ∧ ∀ k : V, IsTriangle T i j k ↔ k = k₁ ∨ k = k₂ := by
  obtain ⟨m, hm, c, hc_inj, hverts, hadj_lk, -, -⟩ := exists_cyclic_enum_triangles hlink
  obtain ⟨r, rfl⟩ := hverts ▸ T.mem_vertices_vertexLink_iff.mpr hadj
  have hm0 : 0 < m := by omega
  refine ⟨c (cycPrev hm0 r), c (cycNext hm0 r), hc_inj.ne (cycPrev_ne_cycNext hm r), fun k ↦ ?_⟩
  rw [← vertexLink_oneSkeleton_adj_iff_isTriangle]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := hverts ▸ mem_vertices_of_oneSkeleton_adj hk
    rcases (cycAdj_iff_eq_next_or_prev hm0 r s).mp ((hadj_lk r s).mp hk) with rfl | rfl <;> tauto
  · rcases hk with rfl | rfl <;>
      exact (hadj_lk r _).mpr ((cycAdj_iff_eq_next_or_prev hm0 r _).mpr (by tauto))

/-- For any edge `{i, j}` incident to an interior vertex `i` (`IsLinkCycle`), `cotanWeight T l i j`
is nonnegative under `IsDelaunay T l`. -/
theorem cotanWeight_nonneg_of_isLinkCycle {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) (hdel : IsDelaunay T l) {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hadj : T.oneSkeleton.Adj i j) :
    0 ≤ cotanWeight T l i j := by
  obtain ⟨k₁, k₂, hne, hopp⟩ := exists_two_opp_of_isLinkCycle hlink hadj
  exact cotanWeight_nonneg_of_two_opp hl hdel hne hopp

/-- For any edge `{i, j}` incident to an interior vertex `i` (`IsLinkCycle`), `cotanWeight T l i j`
is bounded below by `tan (ε / 2) > 0` under `IsUniformlyDelaunay T l ε`. -/
theorem cotanWeight_ge_tan_half_of_isLinkCycle {T : AbstractSimplicialComplex V} {l : V → V → ℝ}
    (hl : IsPLMetric T l) {ε : ℝ} (hudel : IsUniformlyDelaunay T l ε) {i j : V}
    (hlink : (T.vertexLink i).IsLinkCycle) (hadj : T.oneSkeleton.Adj i j) :
    0 < Real.tan (ε / 2) ∧ Real.tan (ε / 2) ≤ cotanWeight T l i j := by
  obtain ⟨k₁, k₂, hne, hopp⟩ := exists_two_opp_of_isLinkCycle hlink hadj
  exact cotanWeight_ge_tan_half_of_two_opp hl hudel hne hopp

end EuclideanPredicatesAndCurvature

/-! ### 2. Planar Circumcircles and the Euclidean Delaunay Condition -/

section PlanarCircumcircle
variable {V : Type*}

/-- The Euclidean circumcenter in `ℂ` of three planar points `a, b, c : ℂ`. When `a, b, c` are
noncollinear (`TauCeti.Green.triangleDet a b c ≠ 0`), this is the unique point equidistant from
`a`, `b`, and `c`. -/
noncomputable def circumcenter (a b c : ℂ) : ℂ :=
  a + (2 * triangleDet a b c)⁻¹ •
    (Complex.I * ((‖c - a‖ ^ 2 : ℝ) • (b - a) - (‖b - a‖ ^ 2 : ℝ) • (c - a)))

/-- Definitional unfolding of `circumcenter`. -/
lemma circumcenter_def (a b c : ℂ) :
    circumcenter a b c = a + (2 * triangleDet a b c)⁻¹ •
      (Complex.I * ((‖c - a‖ ^ 2 : ℝ) • (b - a) - (‖b - a‖ ^ 2 : ℝ) • (c - a))) := rfl

/-- The open Euclidean circumdisk `Metric.ball (circumcenter a b c) ‖a - circumcenter a b c‖` of a
planar triangle `(a, b, c)` in `ℂ`. -/
noncomputable def openCircumdisk (a b c : ℂ) : Set ℂ :=
  Metric.ball (circumcenter a b c) ‖a - circumcenter a b c‖

/-- Definitional unfolding of `openCircumdisk`. -/
lemma openCircumdisk_def (a b c : ℂ) :
    openCircumdisk a b c = Metric.ball (circumcenter a b c) ‖a - circumcenter a b c‖ := rfl

/-- Membership in `openCircumdisk a b c` is strict Euclidean distance inequality to
`circumcenter a b c`. -/
@[simp, grind =] lemma mem_openCircumdisk_iff {a b c z : ℂ} :
    z ∈ openCircumdisk a b c ↔ dist z (circumcenter a b c) < ‖a - circumcenter a b c‖ :=
  Metric.mem_ball

private lemma complex_norm_sq_re_im (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

/-- For any noncollinear planar triple `a, b, c : ℂ` (`triangleDet a b c ≠ 0`), `circumcenter a b c`
is equidistant from `a`, `b`, and `c`. -/
theorem norm_sub_circumcenter_eq {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    ‖b - circumcenter a b c‖ = ‖a - circumcenter a b c‖ ∧
      ‖c - circumcenter a b c‖ = ‖a - circumcenter a b c‖ := by
  set u := b - a; set v := c - a; set d := triangleDet a b c
  set z : ℂ := Complex.I * ((‖v‖ ^ 2 : ℝ) • u - (‖u‖ ^ 2 : ℝ) • v)
  set w : ℂ := (2 * d)⁻¹ • z
  have hd_eq : d = u.re * v.im - u.im * v.re := by simp [d, u, v, triangleDet_def]
  have hw_re : w.re = z.re / (2 * d) := by rw [Complex.smul_re, smul_eq_mul, div_eq_inv_mul]
  have hw_im : w.im = z.im / (2 * d) := by rw [Complex.smul_im, smul_eq_mul, div_eq_inv_mul]
  have hz_re : z.re = -((v.re ^ 2 + v.im ^ 2) * u.im - (u.re ^ 2 + u.im ^ 2) * v.im) := by
    simp only [z, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.sub_im, Complex.smul_im, smul_eq_mul, complex_norm_sq_re_im]
  have hz_im : z.im = (v.re ^ 2 + v.im ^ 2) * u.re - (u.re ^ 2 + u.im ^ 2) * v.re := by
    simp only [z, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
      Complex.sub_re, Complex.smul_re, smul_eq_mul, complex_norm_sq_re_im]
  have ha_eq : a - circumcenter a b c = -w := by simp [circumcenter_def, u, v, d, z, w]
  have hb_eq : b - circumcenter a b c = u - w := by
    simp only [circumcenter_def, u, v, d, z, w]; abel
  have hc_eq : c - circumcenter a b c = v - w := by
    simp only [circumcenter_def, u, v, d, z, w]; abel
  have hsq_b : ‖u - w‖ ^ 2 = ‖-w‖ ^ 2 := by
    rw [complex_norm_sq_re_im, complex_norm_sq_re_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, hw_re, hw_im]
    field_simp; rw [hz_re, hz_im, hd_eq]; ring
  have hsq_c : ‖v - w‖ ^ 2 = ‖-w‖ ^ 2 := by
    rw [complex_norm_sq_re_im, complex_norm_sq_re_im, Complex.sub_re, Complex.sub_im,
      Complex.neg_re, Complex.neg_im, hw_re, hw_im]
    field_simp; rw [hz_re, hz_im, hd_eq]; ring
  rw [ha_eq, hb_eq, hc_eq]
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_b,
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_c⟩

/-- All three vertices `a, b, c` of a noncollinear planar triangle lie on the circumcircle
`Metric.sphere (circumcenter a b c) ‖a - circumcenter a b c‖`. -/
theorem mem_sphere_circumcenter {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    a ∈ Metric.sphere (circumcenter a b c) ‖a - circumcenter a b c‖ ∧
      b ∈ Metric.sphere (circumcenter a b c) ‖a - circumcenter a b c‖ ∧
      c ∈ Metric.sphere (circumcenter a b c) ‖a - circumcenter a b c‖ := by
  obtain ⟨hb, hc⟩ := norm_sub_circumcenter_eq hdet
  simp only [Metric.mem_sphere, dist_eq_norm, hb, hc, and_self]

/-- Existence and uniqueness of the Euclidean circumcenter for any noncollinear triple `a, b, c : ℂ`
(`triangleDet a b c ≠ 0`). -/
theorem existsUnique_circumcenter {a b c : ℂ} (hdet : triangleDet a b c ≠ 0) :
    ∃! o : ℂ, ‖b - o‖ = ‖a - o‖ ∧ ‖c - o‖ = ‖a - o‖ := by
  refine ⟨circumcenter a b c, norm_sub_circumcenter_eq hdet, fun o' ⟨hb', hc'⟩ ↦ ?_⟩
  set o := circumcenter a b c
  obtain ⟨hb, hc⟩ := norm_sub_circumcenter_eq hdet
  have hb_sq : ‖b - o‖ ^ 2 - ‖a - o‖ ^ 2 = ‖b - o'‖ ^ 2 - ‖a - o'‖ ^ 2 := by
    change ‖b - circumcenter a b c‖ ^ 2 - ‖a - circumcenter a b c‖ ^ 2 = _
    rw [hb, hb', sub_self, sub_self]
  have hc_sq : ‖c - o‖ ^ 2 - ‖a - o‖ ^ 2 = ‖c - o'‖ ^ 2 - ‖a - o'‖ ^ 2 := by
    change ‖c - circumcenter a b c‖ ^ 2 - ‖a - circumcenter a b c‖ ^ 2 = _
    rw [hc, hc', sub_self, sub_self]
  simp only [complex_norm_sq_re_im, Complex.sub_re, Complex.sub_im] at hb_sq hc_sq
  have h1 : (b.re - a.re) * (o'.re - o.re) + (b.im - a.im) * (o'.im - o.im) = 0 := by linarith
  have h2 : (c.re - a.re) * (o'.re - o.re) + (c.im - a.im) * (o'.im - o.im) = 0 := by linarith
  have hd : (b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re) ≠ 0 := by
    simpa [triangleDet_def] using hdet
  have hre : ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)) *
      (o'.re - o.re) = 0 := by linear_combination (c.im - a.im) * h1 - (b.im - a.im) * h2
  have him : ((b.re - a.re) * (c.im - a.im) - (b.im - a.im) * (c.re - a.re)) *
      (o'.im - o.im) = 0 := by linear_combination -(c.re - a.re) * h1 + (b.re - a.re) * h2
  exact Complex.ext (sub_eq_zero.mp ((mul_eq_zero.mp hre).resolve_left hd))
    (sub_eq_zero.mp ((mul_eq_zero.mp him).resolve_left hd))

private lemma circumdisk_cross_im_eq {a b k₁ k₂ o : ℂ} {R : ℝ}
    (ha : ‖a - o‖ = R) (hb : ‖b - o‖ = R) (hk₁ : ‖k₁ - o‖ = R) :
    ((b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂)).im =
      (‖k₂ - o‖ ^ 2 - R ^ 2) * triangleDet a b k₁ := by
  set a' := a - o; set b' := b - o; set k₁' := k₁ - o; set k₂' := k₂ - o
  have h1 : a'.re ^ 2 + a'.im ^ 2 = R ^ 2 := by rw [← complex_norm_sq_re_im, ha]
  have h2 : b'.re ^ 2 + b'.im ^ 2 = R ^ 2 := by rw [← complex_norm_sq_re_im, hb]
  have h3 : k₁'.re ^ 2 + k₁'.im ^ 2 = R ^ 2 := by rw [← complex_norm_sq_re_im, hk₁]
  have h4 : k₂'.re ^ 2 + k₂'.im ^ 2 = ‖k₂ - o‖ ^ 2 := (complex_norm_sq_re_im k₂').symm
  have hsub : (b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂) =
      (b' - k₁') * starRingEnd ℂ (a' - k₁') * (a' - k₂') * starRingEnd ℂ (b' - k₂') := by
    simp only [a', b', k₁', k₂']; ring_nf
  have hdet : triangleDet a b k₁ = ((k₁' - a') * starRingEnd ℂ (b' - a')).im := by
    simp [triangleDet_def, a', b', k₁']; ring
  have hdiff : ((b' - k₁') * starRingEnd ℂ (a' - k₁') * (a' - k₂') * starRingEnd ℂ (b' - k₂')).im -
      (‖k₂ - o‖ ^ 2 - R ^ 2) * ((k₁' - a') * starRingEnd ℂ (b' - a')).im = 0 := by
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.conj_re,
      Complex.conj_im]
    linear_combination
      ((k₁'.im - a'.im) * (b'.re - a'.re) - (k₁'.re - a'.re) * (b'.im - a'.im)) * h4 -
      ((k₂'.im - b'.im) * (k₁'.re - b'.re) - (k₂'.re - b'.re) * (k₁'.im - b'.im)) * h1 -
      ((k₁'.im - a'.im) * (k₂'.re - a'.re) - (k₁'.re - a'.re) * (k₂'.im - a'.im)) * h2 -
      ((k₂'.im - a'.im) * (b'.re - a'.re) - (k₂'.re - a'.re) * (b'.im - a'.im)) * h3
  rw [hsub, hdet]; linarith

private lemma triAngle_norm_add_le_pi_iff_cross_im {a b k₁ k₂ : ℂ}
    (hdet : triangleDet a b k₁ * triangleDet a b k₂ < 0) :
    triAngle (fun x y : ℂ ↦ ‖x - y‖) k₁ a b + triAngle (fun x y : ℂ ↦ ‖x - y‖) k₂ a b ≤ Real.pi ↔
      0 ≤ triangleDet a b k₁ *
        ((b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂)).im := by
  let l : ℂ → ℂ → ℝ := fun x y ↦ ‖x - y‖
  set z₁ := (b - k₁) * starRingEnd ℂ (a - k₁)
  set z₂ := (a - k₂) * starRingEnd ℂ (b - k₂)
  have hz₁_im : z₁.im = triangleDet a b k₁ := by simp [z₁, triangleDet_def]; ring
  have hz₂_im : z₂.im = -triangleDet a b k₂ := by simp [z₂, triangleDet_def]; ring
  have hd_pos : 0 < z₁.im * z₂.im := by rw [hz₁_im, hz₂_im]; linarith
  have hd₁_ne : z₁.im ≠ 0 := left_ne_zero_of_mul hd_pos.ne'
  have hd₂_ne : z₂.im ≠ 0 := right_ne_zero_of_mul hd_pos.ne'
  have hu₁ : b - k₁ ≠ 0 := fun h0 ↦ hd₁_ne (by simp [z₁, h0])
  have hv₁ : a - k₁ ≠ 0 := fun h0 ↦ hd₁_ne (by simp [z₁, h0])
  have hu₂ : a - k₂ ≠ 0 := fun h0 ↦ hd₂_ne (by simp [z₂, h0])
  have hv₂ : b - k₂ ≠ 0 := fun h0 ↦ hd₂_ne (by simp [z₂, h0])
  have hn₁ : 0 < ‖b - k₁‖ * ‖a - k₁‖ := mul_pos (norm_pos_iff.mpr hu₁) (norm_pos_iff.mpr hv₁)
  have hn₂ : 0 < ‖a - k₂‖ * ‖b - k₂‖ := mul_pos (norm_pos_iff.mpr hu₂) (norm_pos_iff.mpr hv₂)
  have hre_id (p q : ℂ) : (p * starRingEnd ℂ q).re = (‖p‖ ^ 2 + ‖q‖ ^ 2 - ‖p - q‖ ^ 2) / 2 := by
    simp only [complex_norm_sq_re_im, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]; ring
  have hcos_arccos (p q : ℂ) (hp : p ≠ 0) (hq : q ≠ 0) :
      Real.cos (Real.arccos ((p * starRingEnd ℂ q).re / (‖p‖ * ‖q‖))) =
        (p * starRingEnd ℂ q).re / (‖p‖ * ‖q‖) := by
    have hpq : 0 < ‖p‖ * ‖q‖ := mul_pos (norm_pos_iff.mpr hp) (norm_pos_iff.mpr hq)
    have hle : |(p * starRingEnd ℂ q).re| ≤ ‖p‖ * ‖q‖ :=
      (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
    exact Real.cos_arccos ((le_div_iff₀ hpq).mpr (by linarith [abs_le.mp hle]))
      ((div_le_iff₀ hpq).mpr (by linarith [abs_le.mp hle]))
  have htc₁ : triCosAngle l k₁ a b = z₁.re / (‖b - k₁‖ * ‖a - k₁‖) := by
    rw [triCosAngle_def]; dsimp only [l, z₁]
    rw [hre_id, norm_sub_rev k₁ a, norm_sub_rev k₁ b, show (b - k₁) - (a - k₁) = b - a by abel,
      norm_sub_rev b a]; ring
  have htc₂ : triCosAngle l k₂ a b = z₂.re / (‖a - k₂‖ * ‖b - k₂‖) := by
    rw [triCosAngle_def]; dsimp only [l, z₂]
    rw [hre_id, norm_sub_rev k₂ a, norm_sub_rev k₂ b, show (a - k₂) - (b - k₂) = a - b by abel]
    ring
  set θ₁ := triAngle l k₁ a b; set θ₂ := triAngle l k₂ a b
  have hcos₁ : Real.cos θ₁ = z₁.re / (‖b - k₁‖ * ‖a - k₁‖) := by
    rw [show θ₁ = Real.arccos (triCosAngle l k₁ a b) from rfl, htc₁]
    exact hcos_arccos (b - k₁) (a - k₁) hu₁ hv₁
  have hcos₂ : Real.cos θ₂ = z₂.re / (‖a - k₂‖ * ‖b - k₂‖) := by
    rw [show θ₂ = Real.arccos (triCosAngle l k₂ a b) from rfl, htc₂]
    exact hcos_arccos (a - k₂) (b - k₂) hu₂ hv₂
  have hz₁_sq : z₁.re ^ 2 + z₁.im ^ 2 = (‖b - k₁‖ * ‖a - k₁‖) ^ 2 := by
    simpa only [z₁, norm_mul, Complex.norm_conj] using (complex_norm_sq_re_im z₁).symm
  have hz₂_sq : z₂.re ^ 2 + z₂.im ^ 2 = (‖a - k₂‖ * ‖b - k₂‖) ^ 2 := by
    simpa only [z₂, norm_mul, Complex.norm_conj] using (complex_norm_sq_re_im z₂).symm
  have hθ₁_pos : 0 < θ₁ := Real.arccos_pos.mpr (by
    rw [htc₁, div_lt_one hn₁]; nlinarith [sq_pos_iff.mpr hd₁_ne])
  have hθ₁_lt : θ₁ < Real.pi := Real.arccos_lt_pi.mpr (by
    rw [htc₁, lt_div_iff₀ hn₁]; nlinarith [sq_pos_iff.mpr hd₁_ne])
  have hθ₂_pos : 0 < θ₂ := Real.arccos_pos.mpr (by
    rw [htc₂, div_lt_one hn₂]; nlinarith [sq_pos_iff.mpr hd₂_ne])
  have hθ₂_lt : θ₂ < Real.pi := Real.arccos_lt_pi.mpr (by
    rw [htc₂, lt_div_iff₀ hn₂]; nlinarith [sq_pos_iff.mpr hd₂_ne])
  have hsin₁ : Real.sin θ₁ = |z₁.im| / (‖b - k₁‖ * ‖a - k₁‖) := by
    refine (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hθ₁_pos hθ₁_lt).le
      (div_nonneg (abs_nonneg _) hn₁.le)).mp ?_
    rw [Real.sin_sq, hcos₁, div_pow, div_pow, sq_abs, one_sub_div (pow_pos hn₁ 2).ne']
    congr 1; linarith
  have hsin₂ : Real.sin θ₂ = |z₂.im| / (‖a - k₂‖ * ‖b - k₂‖) := by
    refine (sq_eq_sq₀ (Real.sin_pos_of_pos_of_lt_pi hθ₂_pos hθ₂_lt).le
      (div_nonneg (abs_nonneg _) hn₂.le)).mp ?_
    rw [Real.sin_sq, hcos₂, div_pow, div_pow, sq_abs, one_sub_div (pow_pos hn₂ 2).ne']
    congr 1; linarith
  have hmul_im : (z₁ * z₂).im = z₁.re * z₂.im + z₁.im * z₂.re := Complex.mul_im z₁ z₂
  have hsin_sum : z₁.im * (z₁ * z₂).im =
      |z₁.im| * (‖b - k₁‖ * ‖a - k₁‖ * (‖a - k₂‖ * ‖b - k₂‖)) * Real.sin (θ₁ + θ₂) := by
    rw [Real.sin_add, hsin₁, hcos₁, hsin₂, hcos₂, hmul_im]
    rcases lt_or_gt_of_ne hd₁_ne with h1 | h1
    · have h2 : z₂.im < 0 := by nlinarith
      rw [abs_of_neg h1, abs_of_neg h2]; field_simp; ring
    · have h2 : 0 < z₂.im := by nlinarith
      rw [abs_of_pos h1, abs_of_pos h2]; field_simp; ring
  have hfac_pos : 0 < |z₁.im| * (‖b - k₁‖ * ‖a - k₁‖ * (‖a - k₂‖ * ‖b - k₂‖)) :=
    mul_pos (abs_pos.mpr hd₁_ne) (mul_pos hn₁ hn₂)
  rw [← hz₁_im, show (b - k₁) * starRingEnd ℂ (a - k₁) * (a - k₂) * starRingEnd ℂ (b - k₂) =
      z₁ * z₂ by simp only [z₁, z₂]; ring, hsin_sum, mul_nonneg_iff_of_pos_left hfac_pos]
  refine ⟨fun hle ↦ Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) hle, fun hsin ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hp := Real.sin_pos_of_pos_of_lt_pi (by linarith : 0 < θ₁ + θ₂ - Real.pi) (by linarith)
  rw [Real.sin_sub_pi] at hp; linarith

/-- Euclidean Delaunay circumcircle characterization: for two planar triangles `(z_i, z_j, z_k)`
and `(z_i, z_j, z_l)` in `ℂ` lying on opposite sides of the line through `z_i` and `z_j`
(`triangleDet z_i z_j z_k * triangleDet z_i z_j z_l < 0`), the sum of the opposite Euclidean
interior angles at `z_k` and `z_l` is at most `π` if and only if `z_l` does not lie in the open
circumdisk `openCircumdisk z_i z_j z_k`. -/
theorem delaunay_angle_sum_le_pi_iff_notMem_openCircumdisk {z_i z_j z_k z_l : ℂ}
    (hdet : triangleDet z_i z_j z_k * triangleDet z_i z_j z_l < 0) :
    triAngle (fun x y : ℂ ↦ ‖x - y‖) z_k z_i z_j +
        triAngle (fun x y : ℂ ↦ ‖x - y‖) z_l z_i z_j ≤ Real.pi ↔
      z_l ∉ openCircumdisk z_i z_j z_k := by
  have hd₁ : triangleDet z_i z_j z_k ≠ 0 := left_ne_zero_of_mul hdet.ne
  obtain ⟨hOj, hOk⟩ := norm_sub_circumcenter_eq hd₁
  rw [triAngle_norm_add_le_pi_iff_cross_im hdet,
    circumdisk_cross_im_eq rfl hOj hOk, ← mul_assoc,
    mul_comm _ (‖z_l - circumcenter z_i z_j z_k‖ ^ 2 - ‖z_i - circumcenter z_i z_j z_k‖ ^ 2),
    mul_assoc, ← sq, mul_nonneg_iff_of_pos_right (sq_pos_iff.mpr hd₁),
    mem_openCircumdisk_iff, dist_eq_norm, not_lt]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
    nlinarith [norm_nonneg (z_l - circumcenter z_i z_j z_k),
      norm_nonneg (z_i - circumcenter z_i z_j z_k)]

private lemma mem_interior_convexHull_of_bary {a b c : ℂ} (hdet : triangleDet a b c ≠ 0)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t < 1) :
    a + s • (b - a) + t • (c - a) ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) := by
  rw [← affineMap_image_interior_standardTriangle a b c hdet]
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  refine ⟨⟨s, t⟩, interior_maximal (fun z (hz : z ∈ U) ↦
    mem_standardTriangle.mpr ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hU_open ⟨hs, ht, hst⟩, ?_⟩
  rw [affineMap_apply]
  change triangleCoordinates a b c hdet ⟨s, t⟩ + a = a + s • (b - a) + t • (c - a)
  have hz : (⟨s, t⟩ : ℂ) = s • (1 : ℂ) + t • Complex.I := by apply Complex.ext <;> simp
  rw [hz, map_add, map_smul, map_smul, triangleCoordinates_one, triangleCoordinates_I]; abel

/-- Under any planar geodesic embedding `φ : T.Realization → ℂ`, two distinct combinatorial
triangles `{i, j, k}` and `{i, j, l}` (`k ≠ l`) sharing edge `{i, j}` lie on strictly opposite
sides of the line through `φ (T.vertex i)` and `φ (T.vertex j)`. -/
theorem IsGeodesicEmbedding.triangleDet_mul_neg_of_shared_edge {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) {i j k l : V} (hkl : k ≠ l)
    (hk : IsTriangle T i j k) (hl : IsTriangle T i j l) :
    triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) *
      triangleDet (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex l)) < 0 := by
  classical
  set a := φ (T.vertex i); set b := φ (T.vertex j)
  set c := φ (T.vertex k); set d := φ (T.vertex l)
  have hd₁ : triangleDet a b c ≠ 0 := hφ.triangleDet_ne_zero hk
  have hd₂ : triangleDet a b d ≠ 0 := hφ.triangleDet_ne_zero hl
  by_contra hge; push Not at hge
  have hpos : 0 < triangleDet a b c * triangleDet a b d :=
    lt_of_le_of_ne hge (mul_ne_zero hd₁ hd₂).symm
  set β : ℝ := triangleDet a b d / triangleDet a b c
  have hβ_pos : 0 < β := by
    rw [div_pos_iff]; rcases lt_or_gt_of_ne hd₁ with h | h
    · exact Or.inr ⟨by nlinarith, h⟩
    · exact Or.inl ⟨by nlinarith, h⟩
  set α : ℝ := triangleDet a d c / triangleDet a b c
  have hc_comb : c - a = (-α / β) • (b - a) + β⁻¹ • (d - a) := by
    have hcram : (triangleDet a d c) • (b - a) + (triangleDet a b d) • (c - a) =
        (triangleDet a b c) • (d - a) := by
      apply Complex.ext <;> simp [triangleDet_def] <;> ring
    have h1 := congrArg (fun z : ℂ ↦ (triangleDet a b d)⁻¹ • z) hcram
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hd₂, one_smul] at h1
    have hc_eq : c - a = ((triangleDet a b d)⁻¹ * triangleDet a b c) • (d - a) -
        ((triangleDet a b d)⁻¹ * triangleDet a d c) • (b - a) := eq_sub_of_add_eq' h1
    have hαβ : -α / β = -((triangleDet a b d)⁻¹ * triangleDet a d c) := by
      dsimp only [α, β]; field_simp
    have hβi : β⁻¹ = (triangleDet a b d)⁻¹ * triangleDet a b c := by
      dsimp only [β]; field_simp
    rw [hc_eq, hαβ, hβi]; module
  set t : ℝ := min (1 / 5 : ℝ) (β / (5 * (|α| + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le : t ≤ 1 / 5 := min_le_left _ _
  have ht_bd : t * (|α| + 1) ≤ β / 5 := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (|α| + 1))).mp
      (min_le_right (1 / 5 : ℝ) (β / (5 * (|α| + 1))))
    linarith
  have habs_α : |t * (-α / β)| ≤ 1 / 5 := by
    rw [abs_mul, abs_div, abs_neg, abs_of_pos ht_pos, abs_of_pos hβ_pos, ← mul_div_assoc,
      div_le_iff₀ hβ_pos]
    nlinarith [abs_nonneg α]
  have htβ_le : t / β ≤ 1 / 5 := by rw [div_le_iff₀ hβ_pos]; nlinarith [abs_nonneg α]
  set p : ℂ := a + (1 / 2 : ℝ) • (b - a) + t • (c - a)
  have hp₁ : p ∈ interior (convexHull ℝ ({a, b, c} : Set ℂ)) :=
    mem_interior_convexHull_of_bary hd₁ (by norm_num) ht_pos (by linarith)
  have hp_eq₂ : p = a + (1 / 2 + t * (-α / β)) • (b - a) + (t / β) • (d - a) := by
    simp only [p, hc_comb, div_eq_mul_inv]; module
  have hp₂ : p ∈ interior (convexHull ℝ ({a, b, d} : Set ℂ)) := by
    rw [hp_eq₂]
    exact mem_interior_convexHull_of_bary hd₂ (by linarith [abs_le.mp habs_α])
      (div_pos ht_pos hβ_pos) (by linarith [abs_le.mp habs_α])
  have hne_simp : ({i, j, k} : Finset V) ≠ {i, j, l} := fun heq ↦ by
    have hk_mem : k ∈ ({i, j, l} : Finset V) := heq ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
    rcases hk_mem with rfl | rfl | rfl
    · exact hk.2.2.1 rfl
    · exact hk.2.1 rfl
    · exact hkl rfl
  exact Set.disjoint_left.mp (hφ.disjoint_interior_convexHull_of_ne Complex.finrank_real_complex
    hne_simp hk hl (isTriangle_iff.mp hk).2.2.2 (isTriangle_iff.mp hl).2.2.2 (by simp) (by simp))
    hp₁ hp₂

/-- For any planar geodesic embedding `φ : T.Realization → ℂ`, the induced Euclidean PL metric
satisfies `IsDelaunay` if and only if for every pair of distinct triangles `{i, j, k}` and
`{i, j, l}` sharing an edge, `φ (T.vertex l)` does not lie in `openCircumdisk` of
`(φ (T.vertex i), φ (T.vertex j), φ (T.vertex k))`. -/
theorem IsGeodesicEmbedding.isDelaunay_iff_notMem_openCircumdisk {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ) :
    IsDelaunay T (inducedMetric T φ) ↔
      ∀ i j k l : V, k ≠ l → IsTriangle T i j k → IsTriangle T i j l →
        φ (T.vertex l) ∉ openCircumdisk (φ (T.vertex i)) (φ (T.vertex j)) (φ (T.vertex k)) := by
  rw [isDelaunay_def]
  refine forall₄_congr fun i j k l ↦ imp_congr_right fun hkl ↦ imp_congr_right fun hk ↦
    imp_congr_right fun hl ↦ ?_
  have hang (w : V) : triAngle (inducedMetric T φ) w i j =
      triAngle (fun x y : ℂ ↦ ‖x - y‖) (φ (T.vertex w)) (φ (T.vertex i)) (φ (T.vertex j)) := by
    simp only [triAngle_def, triCosAngle_def, inducedMetric_apply]
  rw [hang k, hang l]
  exact delaunay_angle_sum_le_pi_iff_notMem_openCircumdisk
    (IsGeodesicEmbedding.triangleDet_mul_neg_of_shared_edge hφ hkl hk hl)

end PlanarCircumcircle

/-! ### 3. Subcomplex Polyhedra, Covered-Disk Finiteness, and Vertex Degree Bounds -/

section SubcomplexAndDegreeBounds
variable {V : Type*}

/-- The polyhedron of a sub-precomplex `T₀ : PreAbstractSimplicialComplex V` inside the ambient
weak geometric realization `T.Realization`, consisting of all points whose barycentric support is
a face of `T₀`. -/
def subcomplexPolyhedron (T : AbstractSimplicialComplex V)
    (T₀ : PreAbstractSimplicialComplex V) : Set T.Realization :=
  {x : T.Realization | x.1.support ∈ T₀}

/-- Definitional unfolding of `subcomplexPolyhedron`. -/
lemma subcomplexPolyhedron_def (T : AbstractSimplicialComplex V)
    (T₀ : PreAbstractSimplicialComplex V) :
    subcomplexPolyhedron T T₀ = {x : T.Realization | x.1.support ∈ T₀} := rfl

/-- Point membership in `subcomplexPolyhedron T T₀` is support membership in `T₀`. -/
@[simp, grind =] lemma mem_subcomplexPolyhedron_iff {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} {x : T.Realization} :
    x ∈ subcomplexPolyhedron T T₀ ↔ x.1.support ∈ T₀ := Iff.rfl

/-- Whenever `T₀ ≤ T.toPreAbstractSimplicialComplex`, `subcomplexPolyhedron T T₀` is closed in the
weak topology on `T.Realization`. -/
theorem isClosed_subcomplexPolyhedron {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} (hT₀ : T₀ ≤ T.toPreAbstractSimplicialComplex) :
    IsClosed (subcomplexPolyhedron T T₀) := T.isClosed_setOf_support_mem hT₀

/-- Whenever `T₀ ≤ T.toPreAbstractSimplicialComplex` and `T₀` is finite,
`subcomplexPolyhedron T T₀` is compact in `T.Realization`. -/
theorem isCompact_subcomplexPolyhedron_of_isFinite {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} (hT₀ : T₀ ≤ T.toPreAbstractSimplicialComplex)
    (hfin : T₀.IsFinite) : IsCompact (subcomplexPolyhedron T T₀) :=
  T.isCompact_setOf_support_mem hT₀ (isFinite_iff_faces_finite.mp hfin)

/-- A realized vertex `T.vertex v` lies in `subcomplexPolyhedron T T₀` if and only if `v` is a
vertex of `T₀`. -/
@[grind =] lemma vertex_mem_subcomplexPolyhedron_iff {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} {v : V} :
    T.vertex v ∈ subcomplexPolyhedron T T₀ ↔ v ∈ T₀.vertices := by
  rw [mem_subcomplexPolyhedron_iff, T.support_vertex, PreAbstractSimplicialComplex.mem_vertices]

/-- Monotonicity of `subcomplexPolyhedron` in the sub-precomplex argument. -/
lemma subcomplexPolyhedron_mono {T : AbstractSimplicialComplex V}
    {T₁ T₂ : PreAbstractSimplicialComplex V} (h : T₁ ≤ T₂) :
    subcomplexPolyhedron T T₁ ⊆ subcomplexPolyhedron T T₂ := fun _ hx ↦ h hx

/-- Every closed simplex of a face `σ ∈ T₀` is contained in `subcomplexPolyhedron T T₀`. -/
lemma closedSimplex_subset_subcomplexPolyhedron {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} {σ : Finset V} (hσ : σ ∈ T₀) :
    closedSimplex T σ ⊆ subcomplexPolyhedron T T₀ :=
  fun x hx ↦ (T₀.isRelLowerSet_faces hσ).2 hx (T.isRelLowerSet_faces (support_mem T x)).1

/-- The subcomplex of `T : AbstractSimplicialComplex V` induced by a vertex subset `V₀ : Set V`,
consisting of all faces of `T` whose vertices lie in `V₀`. -/
def inducedSubcomplex (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ ∈ T ∧ (σ : Set V) ⊆ V₀}
  isRelLowerSet_faces := fun _ ⟨hσ, hsub⟩ ↦
    ⟨(T.isRelLowerSet_faces hσ).1, fun {_} hτσ hτ ↦
      ⟨(T.isRelLowerSet_faces hσ).2 hτσ hτ, (Finset.coe_subset.mpr hτσ).trans hsub⟩⟩

/-- Definitional unfolding of `inducedSubcomplex`. -/
lemma inducedSubcomplex_def (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    (inducedSubcomplex T V₀).faces = {σ : Finset V | σ ∈ T ∧ (σ : Set V) ⊆ V₀} := rfl

/-- Face membership in `inducedSubcomplex T V₀`. -/
@[simp, grind =] lemma mem_inducedSubcomplex_iff {T : AbstractSimplicialComplex V} {V₀ : Set V}
    {σ : Finset V} : σ ∈ inducedSubcomplex T V₀ ↔ σ ∈ T ∧ (σ : Set V) ⊆ V₀ := Iff.rfl

/-- The vertex set of `inducedSubcomplex T V₀` is `V₀`. -/
@[simp] lemma vertices_inducedSubcomplex (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    (inducedSubcomplex T V₀).vertices = V₀ := by
  ext v
  simp only [PreAbstractSimplicialComplex.mem_vertices, mem_inducedSubcomplex_iff,
    Finset.coe_singleton, Set.singleton_subset_iff]
  exact and_iff_right (T.singleton_mem v)

/-- `inducedSubcomplex T V₀` is always a sub-precomplex of `T`. -/
lemma inducedSubcomplex_le (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    inducedSubcomplex T V₀ ≤ T.toPreAbstractSimplicialComplex :=
  fun _ h ↦ h.1

/-- If `V₀` is finite, then `inducedSubcomplex T V₀` is a finite precomplex. -/
lemma isFinite_inducedSubcomplex (T : AbstractSimplicialComplex V) {V₀ : Set V}
    (hV₀ : V₀.Finite) : (inducedSubcomplex T V₀).IsFinite := by
  rw [PreAbstractSimplicialComplex.isFinite_def, vertices_inducedSubcomplex]; exact hV₀

/-- The canonical closed topological embedding of `(T.restrict V₀).Realization` into
`T.Realization`. -/
noncomputable def inducedSubcomplexIncl (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    (T.restrict V₀).Realization → T.Realization :=
  let _ : DecidableEq V := Classical.decEq V
  (T.restrictInclusion V₀).realizationMap

/-- `inducedSubcomplexIncl T V₀` is a closed topological embedding. -/
theorem isClosedEmbedding_inducedSubcomplexIncl (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    Topology.IsClosedEmbedding (inducedSubcomplexIncl T V₀) := by
  classical exact T.isClosedEmbedding_restrictInclusion_realizationMap V₀

/-- Pointwise description of `subcomplexPolyhedron T (inducedSubcomplex T V₀)` by support
containment in `V₀`. -/
lemma subcomplexPolyhedron_inducedSubcomplex (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    subcomplexPolyhedron T (inducedSubcomplex T V₀) =
      {x : T.Realization | (x.1.support : Set V) ⊆ V₀} := by
  ext x; simp [mem_subcomplexPolyhedron_iff, support_mem T x]

/-- The range of `inducedSubcomplexIncl T V₀` equals
`subcomplexPolyhedron T (inducedSubcomplex T V₀)`. -/
theorem range_inducedSubcomplexIncl (T : AbstractSimplicialComplex V) (V₀ : Set V) :
    Set.range (inducedSubcomplexIncl T V₀) = subcomplexPolyhedron T (inducedSubcomplex T V₀) := by
  classical
  rw [subcomplexPolyhedron_inducedSubcomplex]
  ext x; exact T.mem_range_restrictInclusion_realizationMap V₀ x

/-- When `V₀ : Set V` is finite, `subcomplexPolyhedron T (inducedSubcomplex T V₀)` is compact in
`T.Realization`. -/
theorem isCompact_subcomplexPolyhedron_inducedSubcomplex {T : AbstractSimplicialComplex V}
    {V₀ : Set V} (hV₀ : V₀.Finite) :
    IsCompact (subcomplexPolyhedron T (inducedSubcomplex T V₀)) :=
  isCompact_subcomplexPolyhedron_of_isFinite (inducedSubcomplex_le T V₀)
    (isFinite_inducedSubcomplex T hV₀)

/-- Covered-disk vertex finiteness: for any topological embedding `φ' : T.Realization → ℂ` whose
range contains `Metric.closedBall z₀ r₁`, only finitely many vertices of `T` map into
`Metric.closedBall z₀ r₁`. -/
theorem finite_vertices_mem_closedBall_of_isEmbedding {T : AbstractSimplicialComplex V}
    {φ' : T.Realization → ℂ} (hφ' : Topology.IsEmbedding φ') {z₀ : ℂ} {r₁ : ℝ}
    (hsub : Metric.closedBall z₀ r₁ ⊆ Set.range φ') :
    {v : V | φ' (T.vertex v) ∈ Metric.closedBall z₀ r₁}.Finite := by
  have hcpct : IsCompact (φ' ⁻¹' Metric.closedBall z₀ r₁) := hφ'.isCompact_iff.mpr (by
    rw [Set.image_preimage_eq_of_subset hsub]; exact isCompact_closedBall z₀ r₁)
  obtain ⟨S, hS⟩ := T.exists_finset_support_subset_of_isCompact hcpct
  refine S.finite_toSet.subset fun v hv ↦ Finset.mem_coe.mpr ?_
  have hmem := hS (T.vertex v) hv
  rwa [T.support_vertex, Finset.singleton_subset_iff] at hmem

/-- Open-disk vertex finiteness: for any topological embedding `φ' : T.Realization → ℂ`, if
`r₁ < r'` and `Metric.ball z₀ r' ⊆ Set.range φ'`, then only finitely many vertices of `T` map
into `Metric.ball z₀ r₁`. -/
theorem finite_vertices_mem_ball_of_isEmbedding {T : AbstractSimplicialComplex V}
    {φ' : T.Realization → ℂ} (hφ' : Topology.IsEmbedding φ') {z₀ : ℂ} {r₁ r' : ℝ}
    (hr : r₁ < r') (hsub : Metric.ball z₀ r' ⊆ Set.range φ') :
    {v : V | φ' (T.vertex v) ∈ Metric.ball z₀ r₁}.Finite :=
  (finite_vertices_mem_closedBall_of_isEmbedding hφ'
    (fun _ hz ↦ hsub (lt_of_le_of_lt hz hr))).subset fun _ hv ↦ Metric.ball_subset_closedBall hv

/-- Open-ball vertex and incident-edge membership in a sub-precomplex `T₀`: if a geodesic embedding
`φ' : T.Realization → ℂ` maps `subcomplexPolyhedron T T₀` over `Metric.ball z₀ r₁` and
`φ' (T.vertex v) ∈ Metric.ball z₀ r₁`, then `v ∈ T₀.vertices` and every $1$-skeleton neighbor `w`
of `v` in `T` is adjacent to `v` in `T₀.oneSkeleton` (in particular, `w ∈ T₀.vertices`). -/
theorem subcomplexPolyhedron_ball_mem_and_adj {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} {φ' : T.Realization → ℂ}
    (hφ' : IsGeodesicEmbedding T φ') {z₀ : ℂ} {r₁ : ℝ}
    (hball : Metric.ball z₀ r₁ ⊆ φ' '' subcomplexPolyhedron T T₀)
    {v : V} (hv : φ' (T.vertex v) ∈ Metric.ball z₀ r₁) :
    v ∈ T₀.vertices ∧
      ∀ w : V, T.oneSkeleton.Adj v w → T₀.oneSkeleton.Adj v w ∧ w ∈ T₀.vertices := by
  classical
  have hv_mem : v ∈ T₀.vertices := by
    obtain ⟨x, hx, hfx⟩ := hball hv
    exact vertex_mem_subcomplexPolyhedron_iff.mp (hφ'.injective hfx ▸ hx)
  refine ⟨hv_mem, fun w hadj ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball _ hv
  set d : ℝ := ‖φ' (T.vertex w) - φ' (T.vertex v)‖
  set t : ℝ := min (1 / 2 : ℝ) (δ / (2 * (d + 1)))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  let p : ℂ := (1 - t) • φ' (T.vertex v) + t • φ' (T.vertex w)
  have hp_sub_v : p - φ' (T.vertex v) = t • (φ' (T.vertex w) - φ' (T.vertex v)) := by
    simp only [p]; module
  have hp_sub_w : p - φ' (T.vertex w) = (1 - t) • (φ' (T.vertex v) - φ' (T.vertex w)) := by
    simp only [p]; module
  have hp_dist : dist p (φ' (T.vertex v)) < δ := by
    rw [dist_eq_norm, hp_sub_v, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hmul := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (d + 1))).mp
      (min_le_right (1 / 2 : ℝ) (δ / (2 * (d + 1))))
    linarith [show 0 ≤ t * 1 by positivity]
  obtain ⟨x, hx_sub, hfx⟩ := hball (hδ_sub (by simpa [Metric.mem_ball] using hp_dist))
  have hp_seg : p ∈ segment ℝ (φ' (T.vertex v)) (φ' (T.vertex w)) :=
    ⟨1 - t, t, by linarith, ht_pos.le, sub_add_cancel 1 t, rfl⟩
  rw [← hφ'.image_closedSimplex_of_adj hadj] at hp_seg
  obtain ⟨y, hy_simp, hfy⟩ := hp_seg
  have hxy := hφ'.injective (hfx.trans hfy.symm); subst hxy
  have hdiff_ne : φ' (T.vertex v) - φ' (T.vertex w) ≠ 0 :=
    sub_ne_zero.mpr (hφ'.injective.ne (T.vertex_injective.ne hadj.ne))
  have hx_ne_v : x ≠ T.vertex v := fun hxv ↦ hdiff_ne (neg_eq_zero.mp (by
    have h0 : t • (φ' (T.vertex w) - φ' (T.vertex v)) = 0 := by
      rw [← hp_sub_v, ← hfx, hxv, sub_self]
    simpa [neg_sub] using (smul_eq_zero.mp h0).resolve_left ht_pos.ne'))
  have hx_ne_w : x ≠ T.vertex w := fun hxw ↦ hdiff_ne (by
    have h0 : (1 - t) • (φ' (T.vertex v) - φ' (T.vertex w)) = 0 := by
      rw [← hp_sub_w, ← hfx, hxw, sub_self]
    exact (smul_eq_zero.mp h0).resolve_left (by linarith))
  have hmem_of_ne {a b : V} (hsub : x.1.support ⊆ {a, b}) (hne : x ≠ T.vertex a) :
      b ∈ x.1.support := by
    by_contra hnb
    have hsa : x.1.support ⊆ {a} := fun u hu ↦ (Finset.mem_insert.mp (hsub hu)).elim
      Finset.mem_singleton.mpr fun hub ↦ absurd (Finset.mem_singleton.mp hub ▸ hu) hnb
    have hsum := Realization.sum_eq_one T x
    rw [Finsupp.sum, Finset.sum_subset hsa (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h),
      Finset.sum_singleton] at hsum
    exact hne ((Realization.eq_vertex_iff T x a).mpr hsum)
  have hw_supp := hmem_of_ne hy_simp hx_ne_v
  have hv_supp := hmem_of_ne (Finset.pair_comm v w ▸ hy_simp) hx_ne_w
  have hsupp_eq : x.1.support = {v, w} := Finset.Subset.antisymm hy_simp fun u hu ↦
    (Finset.mem_insert.mp hu).elim (· ▸ hv_supp) (fun h ↦ Finset.mem_singleton.mp h ▸ hw_supp)
  have hedge_mem : ({v, w} : Finset V) ∈ T₀ := hsupp_eq ▸ mem_subcomplexPolyhedron_iff.mp hx_sub
  exact ⟨PreAbstractSimplicialComplex.oneSkeleton_adj.mpr ⟨hadj.ne, hedge_mem⟩,
    PreAbstractSimplicialComplex.mem_vertices.mpr
      (PreAbstractSimplicialComplex.singleton_mem_of_mem hedge_mem (by simp))⟩

/-- Finset-edge version of `subcomplexPolyhedron_ball_mem_and_adj`: under `[DecidableEq V]`, every
edge `{v, w}` of `T` incident to a vertex `v` mapped into a covered open ball belongs to `T₀`, and
`w ∈ T₀.vertices`. -/
theorem subcomplexPolyhedron_ball_edge_mem [DecidableEq V] {T : AbstractSimplicialComplex V}
    {T₀ : PreAbstractSimplicialComplex V} {φ' : T.Realization → ℂ}
    (hφ' : IsGeodesicEmbedding T φ') {z₀ : ℂ} {r₁ : ℝ}
    (hball : Metric.ball z₀ r₁ ⊆ φ' '' subcomplexPolyhedron T T₀)
    {v w : V} (hv : φ' (T.vertex v) ∈ Metric.ball z₀ r₁) (hadj : T.oneSkeleton.Adj v w) :
    v ∈ T₀.vertices ∧ ({v, w} : Finset V) ∈ T₀ ∧ w ∈ T₀.vertices := by
  obtain ⟨hv_mem, hadj_fn⟩ := subcomplexPolyhedron_ball_mem_and_adj hφ' hball hv
  obtain ⟨hadj₀, hw_mem⟩ := hadj_fn w hadj
  exact ⟨hv_mem, (PreAbstractSimplicialComplex.oneSkeleton_adj.mp hadj₀).2, hw_mem⟩

/-- Under a planar geodesic embedding of a locally finite surface `T`, any vertex mapped into an
open ball contained in `Set.range φ'` has a cyclic link (`IsLinkCycle`). -/
theorem IsGeodesicEmbedding.isLinkCycle_of_mem_covered_ball {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ' : T.Realization → ℂ}
    (hφ' : IsGeodesicEmbedding T φ') {z₀ : ℂ} {r₁ : ℝ}
    (hsub : Metric.ball z₀ r₁ ⊆ Set.range φ')
    {v : V} (hv : φ' (T.vertex v) ∈ Metric.ball z₀ r₁) : (T.vertexLink v).IsLinkCycle :=
  hφ'.isLinkCycle_of_mem_interior_range Complex.finrank_real_complex hsurf
    (interior_maximal hsub Metric.isOpen_ball hv)

/-- Under a planar geodesic embedding `φ : T.Realization → ℂ` of a pure $2$-dimensional complex `T`,
if every vertex in `V₀` maps into a convex set `S ⊆ ℂ`, then the entire polyhedron
`subcomplexPolyhedron T (inducedSubcomplex T V₀)` maps into `S`. -/
theorem image_subcomplexPolyhedron_inducedSubcomplex_subset_convex
    {T : AbstractSimplicialComplex V} (hpure : T.IsPure 2) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {V₀ : Set V} {S : Set ℂ} (hconv : Convex ℝ S)
    (hV₀ : ∀ v ∈ V₀, φ (T.vertex v) ∈ S) :
    φ '' subcomplexPolyhedron T (inducedSubcomplex T V₀) ⊆ S := by
  classical
  rintro _ ⟨x, hx, rfl⟩
  rw [subcomplexPolyhedron_inducedSubcomplex, Set.mem_ofPred_eq] at hx
  have hmem : x.1.support ∈ T := support_mem T x
  have hpos : 1 ≤ x.1.support.card := Finset.card_pos.mpr (T.isRelLowerSet_faces hmem).1
  have hle3 : x.1.support.card ≤ 3 := hpure.card_le hmem
  rcases (by omega : x.1.support.card = 1 ∨ x.1.support.card = 2 ∨ x.1.support.card = 3) with
    hc1 | hc2 | hc3
  · obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hc1
    have hs := Realization.sum_eq_one T x
    rw [Finsupp.sum, hv, Finset.sum_singleton] at hs
    rw [(Realization.eq_vertex_iff T x v).mpr hs]
    exact hV₀ v (hx (hv ▸ Finset.mem_singleton_self v))
  · obtain ⟨u, w, huw, hsupp⟩ := Finset.card_eq_two.mp hc2
    have hx_cl : φ x ∈ φ '' closedSimplex T {u, w} := ⟨x, hsupp.subset, rfl⟩
    rw [hφ.image_closedSimplex_pair huw (hsupp ▸ hmem)] at hx_cl
    exact hconv.segment_subset (hV₀ u (hx (hsupp ▸ by simp))) (hV₀ w (hx (hsupp ▸ by simp))) hx_cl
  · obtain ⟨i, j, k, hij, hik, hjk, hsupp⟩ := Finset.card_eq_three.mp hc3
    have htri : IsTriangle T i j k := isTriangle_iff.mpr ⟨hij, hjk, hik.symm, hsupp ▸ hmem⟩
    have hx_cl : φ x ∈ φ '' closedSimplex T {i, j, k} := ⟨x, hsupp.subset, rfl⟩
    rw [hφ.image_closedSimplex_eq_convexHull Complex.finrank_real_complex htri
      (hsupp ▸ hmem) (by simp)] at hx_cl
    refine convexHull_min ?_ hconv hx_cl
    rintro _ (rfl | rfl | rfl) <;> [exact hV₀ i (hx (hsupp ▸ by simp));
      exact hV₀ j (hx (hsupp ▸ by simp)); exact hV₀ k (hx (hsupp ▸ by simp))]

/-- Interior-vertex degree bound: under a planar geodesic embedding `φ : T.Realization → ℂ` with
`ε`-uniformly nondegenerate induced metric, every interior vertex (`IsLinkCycle`) has degree at
most `2π / ε`. -/
theorem degree_le_two_pi_div_of_isLinkCycle {T : AbstractSimplicialComplex V}
    {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {i : V} (hlink : (T.vertexLink i).IsLinkCycle) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) :
    ((T.vertexLink i).vertices.ncard : ℝ) ≤ 2 * Real.pi / ε :=
  hφ.card_neighbors_le_two_pi_div Complex.finrank_real_complex hlink hnd

/-- Global degree bound for planar geodesic homeomorphisms: under a geodesic homeomorphism of a
locally finite triangulated surface onto `ℂ` with `ε`-uniformly nondegenerate induced metric,
every vertex has degree at most `2π / ε`. -/
theorem degree_le_two_pi_div_of_geodesicHomeomorphism {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicHomeomorphism T φ) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) (i : V) :
    ((T.vertexLink i).vertices.ncard : ℝ) ≤ 2 * Real.pi / ε :=
  hφ.card_neighbors_le_two_pi_div Complex.finrank_real_complex hsurf hnd i

/-- Sharp degree bound for arbitrary (interior or boundary) vertices of a locally finite planar
geodesic embedding with `ε`-uniformly nondegenerate induced metric: `deg(i) ≤ 2π / ε + 1`. -/
theorem degree_le_two_pi_div_add_one {T : AbstractSimplicialComplex V}
    (hsurf : IsLocallyFiniteSurface T) {φ : T.Realization → ℂ}
    (hφ : IsGeodesicEmbedding T φ) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε) (i : V) :
    ((T.vertexLink i).vertices.ncard : ℝ) ≤ 2 * Real.pi / ε + 1 :=
  hφ.card_neighbors_le_two_pi_div_add_one Complex.finrank_real_complex hsurf hnd i

section BoundaryCounterexample

private def fanTri (r : Fin 6) : Finset (Fin 8) :=
  {0, ⟨r.val + 1, by have := r.isLt; omega⟩, ⟨r.val + 2, by have := r.isLt; omega⟩}
private def fanTris : Finset (Finset (Fin 8)) := Finset.univ.image fanTri
private lemma fanCover (v : Fin 8) : ∃ t ∈ fanTris, v ∈ t := by fin_cases v <;> decide
private def fanComplex : AbstractSimplicialComplex (Fin 8) :=
  AbstractSimplicialComplex.ofTriangles fanTris fanCover

private lemma mem_fanComplex_iff {σ : Finset (Fin 8)} :
    σ ∈ fanComplex ↔ σ.Nonempty ∧ ∃ r : Fin 6, σ ⊆ fanTri r := by
  dsimp only [fanComplex]; rw [AbstractSimplicialComplex.mem_ofTriangles_iff]
  simp only [fanTris, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨hne, _, ⟨r, rfl⟩, h⟩ ↦ ⟨hne, r, h⟩, fun ⟨hne, r, h⟩ ↦ ⟨hne, fanTri r, ⟨r, rfl⟩, h⟩⟩

private def fanLinkPathWitness (v : Fin 8) : List (Fin 8) :=
  match v with
  | 0 => [1, 2, 3, 4, 5, 6, 7] | 1 => [0, 2] | 2 => [1, 0, 3] | 3 => [2, 0, 4]
  | 4 => [3, 0, 5] | 5 => [4, 0, 6] | 6 => [5, 0, 7] | 7 => [6, 0]

private def fanHasTri (v u w : Fin 8) : Bool :=
  u != w && v != u && v != w &&
    (List.finRange 6).any fun r ↦ decide (v ∈ fanTri r ∧ u ∈ fanTri r ∧ w ∈ fanTri r)

private def fanHasEdge (v u : Fin 8) : Bool :=
  v != u && (List.finRange 6).any fun r ↦ decide (v ∈ fanTri r ∧ u ∈ fanTri r)

private lemma fanComplex_link_adj_iff (v u w : Fin 8) :
    (fanComplex.vertexLink v).oneSkeleton.Adj u w ↔ fanHasTri v u w = true := by
  rw [oneSkeleton_vertexLink_adj_iff, mem_fanComplex_iff]
  simp [fanHasTri, Finset.insert_subset_iff, and_assoc]

private lemma fanComplex_link_vert_iff (v u : Fin 8) :
    u ∈ (fanComplex.vertexLink v).vertices ↔ fanHasEdge v u = true := by
  rw [mem_vertices_vertexLink_iff, AbstractSimplicialComplex.oneSkeleton_adj, mem_fanComplex_iff]
  simp [fanHasEdge, Finset.insert_subset_iff]

private def fanChainP : List (Fin 8) → List (Fin 8 × Fin 8)
  | [] | [_] => []
  | a :: b :: r => (a, b) :: fanChainP (b :: r)

private lemma fan_reachable_of_chainP {G : SimpleGraph (Fin 8)} :
    ∀ {xs : List (Fin 8)}, (∀ p ∈ fanChainP xs, G.Adj p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => (List.not_mem_nil hu).elim
  | [_], _, _, hu, _, hv => by rw [List.mem_singleton.mp hu, List.mem_singleton.mp hv]
  | a :: b :: r, hch, u, hu, v, hv => by
    have hab : G.Reachable a b := (hch (a, b) (by simp [fanChainP])).reachable
    have ih := fan_reachable_of_chainP (xs := b :: r) (fun p hp ↦ hch p (by simp [fanChainP, hp]))
    rcases List.mem_cons.mp hu with rfl | hu' <;> rcases List.mem_cons.mp hv with rfl | hv'
    · exact SimpleGraph.Reachable.refl _
    · exact hab.trans (ih b (by simp) v hv')
    · exact (ih u hu' b (by simp)).trans hab.symm
    · exact ih u hu' v hv'

private lemma fanTri_card_three (r : Fin 6) : (fanTri r).card = 3 := by fin_cases r <;> decide

private lemma fanComplex_isLocallyFiniteSurface : IsLocallyFiniteSurface fanComplex := by
  refine ⟨PreAbstractSimplicialComplex.isPure_iff.mpr fun σ hσ ↦ ?_, fun v ↦ Or.inr ?_⟩
  · obtain ⟨hσne, r, hsub⟩ := mem_fanComplex_iff.mp (mem_toPreAbstractSimplicialComplex.mp hσ)
    exact ⟨fanTri r, mem_toPreAbstractSimplicialComplex.mpr (mem_fanComplex_iff.mpr
      ⟨hσne.mono hsub, r, Finset.Subset.rfl⟩), hsub, fanTri_card_three r⟩
  · have hpure : (fanComplex.vertexLink v).IsPure 1 :=
      PreAbstractSimplicialComplex.isPure_iff.mpr fun ρ hρ ↦ by
        obtain ⟨hρne, hvρ, hins⟩ := mem_vertexLink_iff.mp hρ
        obtain ⟨_, r, hsub⟩ := mem_fanComplex_iff.mp hins
        have hvt : v ∈ fanTri r := hsub (Finset.mem_insert_self v ρ)
        have hsub' : ρ ⊆ (fanTri r).erase v := fun x hx ↦
          Finset.mem_erase.mpr ⟨fun hxv ↦ hvρ (hxv ▸ hx), hsub (Finset.mem_insert_of_mem hx)⟩
        exact ⟨(fanTri r).erase v, mem_vertexLink_iff.mpr ⟨hρne.mono hsub',
          Finset.notMem_erase _ _, mem_fanComplex_iff.mpr ⟨Finset.insert_nonempty v _, r,
            by rw [Finset.insert_erase hvt]⟩⟩, hsub',
          by rw [Finset.card_erase_of_mem hvt, fanTri_card_three r]⟩
    have hdeg_eq (u : Fin 8) : ({w : Fin 8 | (fanComplex.vertexLink v).oneSkeleton.Adj u w}).ncard =
        ((List.finRange 8).filter (fanHasTri v u)).length := by
      have hset : {w : Fin 8 | (fanComplex.vertexLink v).oneSkeleton.Adj u w} =
          ↑(((List.finRange 8).filter (fanHasTri v u)).toFinset) := by
        ext w; simp only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
          List.mem_finRange, true_and, fanComplex_link_adj_iff]
      rw [hset, Set.ncard_coe_finset,
        List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _)]
    have hchk : (List.finRange 8).any (fanHasEdge v) && (List.finRange 8).all (fun u ↦
        !fanHasEdge v u || (decide (u ∈ fanLinkPathWitness v) &&
          (((List.finRange 8).filter (fanHasTri v u)).length == 1 ||
           ((List.finRange 8).filter (fanHasTri v u)).length == 2))) &&
        (fanChainP (fanLinkPathWitness v)).all (fun p ↦ fanHasTri v p.1 p.2) &&
        (((List.finRange 8).filter fun u ↦ fanHasEdge v u &&
          (((List.finRange 8).filter (fanHasTri v u)).length == 1)).length == 2) = true := by
      fin_cases v <;> decide
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true,
      List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨u₀, -, hu₀⟩, hvu⟩, hch⟩, hdeg1⟩ := hchk
    have hinfo (u : Fin 8) (hu : u ∈ (fanComplex.vertexLink v).vertices) :
        u ∈ fanLinkPathWitness v ∧ (((List.finRange 8).filter (fanHasTri v u)).length = 1 ∨
          ((List.finRange 8).filter (fanHasTri v u)).length = 2) :=
      (hvu u (List.mem_finRange u)).elim
        (fun h0 ↦ absurd ((fanComplex_link_vert_iff v u).mp hu) (by rw [h0]; decide)) id
    refine PreAbstractSimplicialComplex.isLinkPath_iff.mpr
      ⟨PreAbstractSimplicialComplex.isFinite_of_finite _, hpure,
       PreAbstractSimplicialComplex.vertices_nonempty_iff.mp
         ⟨u₀, (fanComplex_link_vert_iff v u₀).mpr hu₀⟩,
       fun u hu w hw ↦ fan_reachable_of_chainP
         (fun p hp ↦ (fanComplex_link_adj_iff v p.1 p.2).mpr (hch p hp))
         u (hinfo u hu).1 w (hinfo w hw).1,
       fun u hu ↦ by rw [hdeg_eq u]; exact (hinfo u hu).2, ?_⟩
    have hset : {u ∈ (fanComplex.vertexLink v).vertices |
          ({w : Fin 8 | (fanComplex.vertexLink v).oneSkeleton.Adj u w}).ncard = 1} =
        ↑(((List.finRange 8).filter fun u ↦ fanHasEdge v u &&
          (((List.finRange 8).filter (fanHasTri v u)).length == 1)).toFinset) := by
      ext u
      simp only [Set.mem_sep_iff, Finset.mem_coe, List.mem_toFinset, List.mem_filter,
        List.mem_finRange, true_and, Bool.and_eq_true, beq_iff_eq]
      rw [fanComplex_link_vert_iff, hdeg_eq u]
    rw [hset, Set.ncard_coe_finset,
      List.toFinset_card_of_nodup ((List.nodup_finRange 8).filter _), hdeg1]

private noncomputable def fanAngle : ℝ := Real.pi / 3 - 1 / 100
private lemma fanAngle_pos : 0 < fanAngle := by dsimp [fanAngle]; linarith [Real.pi_gt_three]
private lemma fanAngle_lt_pi_div_three : fanAngle < Real.pi / 3 := by dsimp [fanAngle]; linarith
private noncomputable def fanVert (v : Fin 8) : ℂ :=
  if v = 0 then 0 else Complex.exp (↑(((v.val - 1 : ℕ) : ℝ) * fanAngle) * Complex.I)
private noncomputable def fanEmbed (x : fanComplex.Realization) : ℂ :=
  ∑ v : Fin 8, x.1 v • fanVert v

private lemma fanEmbed_vertex (i : Fin 8) : fanEmbed (fanComplex.vertex i) = fanVert i := by
  simp only [fanEmbed, AbstractSimplicialComplex.vertex_val]
  rw [Finset.sum_eq_single i (fun v _ hvi ↦ by simp [Finsupp.single_eq_of_ne hvi])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp

private lemma norm_fanVert_pos {k : Fin 8} (hk : k ≠ 0) : ‖fanVert k‖ = 1 := by
  simp only [fanVert, hk, ↓reduceIte]; exact Complex.norm_exp_ofReal_mul_I _

private lemma fanEmbed_support_sector (x : fanComplex.Realization) :
    ∃ r : Fin 6, x.1.support ⊆ fanTri r :=
  (mem_fanComplex_iff.mp (support_mem fanComplex x)).2

private lemma fanEmbed_sum_sector (z : fanComplex.Realization) (k : Fin 6)
    (hk : z.1.support ⊆ fanTri k) :
    fanEmbed z = (z.1 ⟨k.val + 1, by have := k.isLt; omega⟩ : ℂ) *
        Complex.exp (↑((k.val : ℝ) * fanAngle) * Complex.I) +
      (z.1 ⟨k.val + 2, by have := k.isLt; omega⟩ : ℂ) *
        Complex.exp (↑(((k.val + 1 : ℕ) : ℝ) * fanAngle) * Complex.I) ∧
    z.1 0 + z.1 ⟨k.val + 1, by have := k.isLt; omega⟩ +
      z.1 ⟨k.val + 2, by have := k.isLt; omega⟩ = 1 := by
  have hk6 := k.isLt
  have hne01 : (0 : Fin 8) ≠ ⟨k.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hne02 : (0 : Fin 8) ≠ ⟨k.val + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have hne12 : (⟨k.val + 1, by omega⟩ : Fin 8) ≠ ⟨k.val + 2, by omega⟩ :=
    Fin.ne_of_val_ne (by dsimp; omega)
  have hv : fanEmbed z = ∑ v ∈ fanTri k, z.1 v • fanVert v := by
    dsimp [fanEmbed]; rw [← Finset.sum_subset (Finset.subset_univ _)]
    intro v _ hv; simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hk h)]
  rw [fanTri, Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton, show fanVert 0 = 0 from rfl, smul_zero, zero_add] at hv
  simp only [fanVert, hne01.symm, hne02.symm, ↓reduceIte, Complex.real_smul] at hv
  rw [show (⟨k.val + 1, by omega⟩ : Fin 8).val - 1 = k.val by dsimp,
    show (⟨k.val + 2, by omega⟩ : Fin 8).val - 1 = k.val + 1 by dsimp] at hv
  have hs := Realization.sum_eq_one fanComplex z
  rw [Finsupp.sum, Finset.sum_subset hk (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h), fanTri,
    Finset.sum_insert (by simp [hne01, hne02]), Finset.sum_insert (by simp [hne12]),
    Finset.sum_singleton] at hs
  exact ⟨hv, by linarith⟩

private lemma fanEmbed_injective_of_le (x y : fanComplex.Realization)
    (hxy : fanEmbed x = fanEmbed y) (r s : Fin 6)
    (hxr : x.1.support ⊆ fanTri r) (hys : y.1.support ⊆ fanTri s)
    (hrs : r.val ≤ s.val) : x = y := by
  have hr6 := r.isLt; have hs6 := s.isLt
  obtain ⟨hx_eq, _⟩ := fanEmbed_sum_sector x r hxr; obtain ⟨hy_eq, _⟩ := fanEmbed_sum_sector y s hys
  set a₁ := x.1 ⟨r.val + 1, by omega⟩; set b₁ := x.1 ⟨r.val + 2, by omega⟩
  set a₂ := y.1 ⟨s.val + 1, by omega⟩; set b₂ := y.1 ⟨s.val + 2, by omega⟩
  have ha₁ := Realization.nonneg fanComplex x ⟨r.val + 1, by omega⟩
  have hb₁ := Realization.nonneg fanComplex x ⟨r.val + 2, by omega⟩
  have ha₂ := Realization.nonneg fanComplex y ⟨s.val + 1, by omega⟩
  have hb₂ := Realization.nonneg fanComplex y ⟨s.val + 2, by omega⟩
  have hrot (φ₀ : ℝ) :
      (a₁ : ℂ) * Complex.exp (↑((r.val : ℝ) * fanAngle - φ₀) * Complex.I) +
      (b₁ : ℂ) * Complex.exp (↑(((r.val + 1 : ℕ) : ℝ) * fanAngle - φ₀) * Complex.I) =
      (a₂ : ℂ) * Complex.exp (↑((s.val : ℝ) * fanAngle - φ₀) * Complex.I) +
      (b₂ : ℂ) * Complex.exp (↑(((s.val + 1 : ℕ) : ℝ) * fanAngle - φ₀) * Complex.I) := by
    have hm := congrArg (fun w : ℂ ↦ Complex.exp (↑(-φ₀) * Complex.I) * w)
      (hx_eq.symm.trans (hxy.trans hy_eq))
    simp only [mul_add, mul_left_comm (Complex.exp (↑(-φ₀) * Complex.I)), ← Complex.exp_add] at hm
    convert hm using 4 <;> push_cast <;> ring
  have him_rot (φ₀ : ℝ) :
      a₁ * Real.sin ((r.val : ℝ) * fanAngle - φ₀) +
        b₁ * Real.sin (((r.val + 1 : ℕ) : ℝ) * fanAngle - φ₀) =
      a₂ * Real.sin ((s.val : ℝ) * fanAngle - φ₀) +
        b₂ * Real.sin (((s.val + 1 : ℕ) : ℝ) * fanAngle - φ₀) := by
    simpa only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, Complex.exp_ofReal_mul_I_im] using congrArg Complex.im (hrot φ₀)
  have hsin_pos : 0 < Real.sin fanAngle :=
    Real.sin_pos_of_pos_of_lt_pi fanAngle_pos (by linarith [fanAngle_lt_pi_div_three, Real.pi_pos])
  have hvertex_eq (k : Fin 6) (hz₁ : x.1.support ⊆ fanTri k) (hz₂ : y.1.support ⊆ fanTri k)
      (ha : x.1 ⟨k.val + 1, by have := k.isLt; omega⟩ =
        y.1 ⟨k.val + 1, by have := k.isLt; omega⟩)
      (hb : x.1 ⟨k.val + 2, by have := k.isLt; omega⟩ =
        y.1 ⟨k.val + 2, by have := k.isLt; omega⟩) : x = y := by
    have hk6 := k.isLt
    have h0 : x.1 0 = y.1 0 := by
      linarith [(fanEmbed_sum_sector x k hz₁).2, (fanEmbed_sum_sector y k hz₂).2]
    refine Subtype.ext (Finsupp.ext fun v ↦ ?_)
    by_cases h0v : v = 0
    · exact h0v ▸ h0
    · by_cases h1v : v = ⟨k.val + 1, by omega⟩
      · exact h1v ▸ ha
      · by_cases h2v : v = ⟨k.val + 2, by omega⟩
        · exact h2v ▸ hb
        · have hn (z : fanComplex.Realization) (hz : z.1.support ⊆ fanTri k) : z.1 v = 0 :=
            Finsupp.notMem_support_iff.mp fun h ↦ by
              have := hz h; simp [fanTri, h0v, h1v, h2v] at this
          rw [hn x hz₁, hn y hz₂]
  rcases eq_or_lt_of_le hrs with hrs_eq | hrs_lt
  · have hrs_fin : r = s := Fin.ext hrs_eq; subst hrs_fin
    have hre := congrArg Complex.re (hrot ((r.val : ℝ) * fanAngle))
    have him := him_rot ((r.val : ℝ) * fanAngle)
    simp only [sub_self, Real.sin_zero, mul_zero, zero_add,
      show (((r.val + 1 : ℕ) : ℝ) * fanAngle - (r.val : ℝ) * fanAngle) = fanAngle by
        push_cast; ring,
      Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_zero, mul_one] at hre him
    have heq_b : b₁ = b₂ := mul_right_cancel₀ hsin_pos.ne' him
    exact hvertex_eq r hxr hys (by rw [heq_b] at hre; linarith) heq_b
  · by_cases hrs1 : r.val + 1 = s.val
    · have him := him_rot ((s.val : ℝ) * fanAngle)
      have hre := congrArg Complex.re (hrot ((s.val : ℝ) * fanAngle))
      have e1 : (r.val : ℝ) * fanAngle - (s.val : ℝ) * fanAngle = -fanAngle := by
        rw [← hrs1]; push_cast; ring
      have e2 : (((r.val + 1 : ℕ) : ℝ) * fanAngle - (s.val : ℝ) * fanAngle) = 0 := by
        rw [← hrs1]; push_cast; ring
      have e3 : (((s.val + 1 : ℕ) : ℝ) * fanAngle - (s.val : ℝ) * fanAngle) = fanAngle := by
        push_cast; ring
      rw [e1, e2, e3, sub_self, Real.sin_neg, Real.sin_zero] at him
      have ha1_z : a₁ = 0 := (mul_eq_zero.mp (by
        nlinarith [mul_nonneg ha₁ hsin_pos.le, mul_nonneg hb₂ hsin_pos.le])).resolve_right
        hsin_pos.ne'
      have hb2_z : b₂ = 0 := (mul_eq_zero.mp (by
        nlinarith [mul_nonneg ha₁ hsin_pos.le, mul_nonneg hb₂ hsin_pos.le])).resolve_right
        hsin_pos.ne'
      rw [e1, e2, e3, sub_self, ha1_z, hb2_z] at hre
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.ofReal_zero] at hre
      have hxr' : x.1.support ⊆ fanTri s := fun v hv ↦ by
        rcases Finset.mem_insert.mp (hxr hv) with rfl | hv1
        · exact Finset.mem_insert_self _ _
        · rcases Finset.mem_insert.mp hv1 with rfl | hv2
          · exact absurd (Finsupp.mem_support_iff.mp hv) (by simpa [a₁] using ha1_z)
          · rw [Finset.mem_singleton.mp hv2]; exact Finset.mem_insert_of_mem
              (Finset.mem_insert.mpr (Or.inl (Fin.ext (by dsimp; omega))))
      have hx_s2 : x.1 ⟨s.val + 2, by omega⟩ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ by
        have hx_m := hxr h; rw [fanTri] at hx_m
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_m
        rcases hx_m with hm | hm | hm <;> (have hv := congrArg Fin.val hm; dsimp at hv; omega)
      exact hvertex_eq s hxr' hys (by simpa [a₂, b₁, ← hrs1] using hre)
        (hx_s2.trans (show (0 : ℝ) = y.1 ⟨s.val + 2, by omega⟩ from hb2_z.symm))
    · set φ₀ : ℝ := (((r.val + s.val + 1 : ℕ) : ℝ) / 2) * fanAngle; have him := him_rot φ₀
      set δ₁ : ℝ := (((s.val - r.val : ℕ) : ℝ) - 1) / 2 * fanAngle
      set δ₂ : ℝ := (((s.val - r.val : ℕ) : ℝ) + 1) / 2 * fanAngle
      have hk2 : (2 : ℝ) ≤ ((s.val - r.val : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 ≤ s.val - r.val)
      have hk5 : ((s.val - r.val : ℕ) : ℝ) ≤ 5 := by exact_mod_cast (by omega : s.val - r.val ≤ 5)
      have hsin₁ : 0 < Real.sin δ₁ := Real.sin_pos_of_pos_of_lt_pi
        (by dsimp [δ₁]; nlinarith [fanAngle_pos])
        (by dsimp [δ₁]; nlinarith [fanAngle_lt_pi_div_three, fanAngle_pos])
      have hsin₂ : 0 < Real.sin δ₂ := Real.sin_pos_of_pos_of_lt_pi
        (by dsimp [δ₂]; nlinarith [fanAngle_pos])
        (by dsimp [δ₂]; nlinarith [fanAngle_lt_pi_div_three, fanAngle_pos])
      rw [show (r.val : ℝ) * fanAngle - φ₀ = -δ₂ by
          dsimp [φ₀, δ₂]; rw [Nat.cast_sub (le_of_lt hrs_lt)]; push_cast; ring,
        show (((r.val + 1 : ℕ) : ℝ) * fanAngle - φ₀) = -δ₁ by
          dsimp [φ₀, δ₁]; rw [Nat.cast_sub (le_of_lt hrs_lt)]; push_cast; ring,
        show (s.val : ℝ) * fanAngle - φ₀ = δ₁ by
          dsimp [φ₀, δ₁]; rw [Nat.cast_sub (le_of_lt hrs_lt)]; push_cast; ring,
        show (((s.val + 1 : ℕ) : ℝ) * fanAngle - φ₀) = δ₂ by
          dsimp [φ₀, δ₂]; rw [Nat.cast_sub (le_of_lt hrs_lt)]; push_cast; ring,
        Real.sin_neg, Real.sin_neg] at him
      have ha1_z : a₁ = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hsin₂.ne'
      have hb1_z : b₁ = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hsin₁.ne'
      have ha2_z : a₂ = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hsin₁.ne'
      have hb2_z : b₂ = 0 := (mul_eq_zero.mp (by nlinarith)).resolve_right hsin₂.ne'
      exact ((Realization.eq_vertex_iff fanComplex x 0).mpr (by linarith)).trans
        ((Realization.eq_vertex_iff fanComplex y 0).mpr (by linarith)).symm

private lemma fanEmbed_injective : Function.Injective fanEmbed := fun x y hxy ↦ by
  obtain ⟨r, hxr⟩ := fanEmbed_support_sector x; obtain ⟨s, hys⟩ := fanEmbed_support_sector y
  rcases le_total r.val s.val with hrs | hrs
  · exact fanEmbed_injective_of_le x y hxy r s hxr hys hrs
  · exact (fanEmbed_injective_of_le y x hxy.symm s r hys hxr hrs).symm

private lemma fanComplex_isGeodesicEmbedding : IsGeodesicEmbedding fanComplex fanEmbed := by
  have hcont : Continuous fanEmbed := continuous_finsetSum _ fun v _ ↦
    ((continuous_apply v).comp (continuous_realization_coe fanComplex)).smul continuous_const
  have _ : CompactSpace fanComplex.Realization :=
    (compactSpace_realization_iff_finite fanComplex).mpr inferInstance
  refine ⟨(hcont.isClosedEmbedding fanEmbed_injective).isEmbedding, fun i j σ hij hσ hσ_eq ↦ ?_⟩
  have hσ_fin : σ = {i, j} := Finset.coe_inj.mp (by simpa using hσ_eq); subst hσ_fin
  rw [fanEmbed_vertex, fanEmbed_vertex]; ext z; constructor
  · rintro ⟨x, hx, rfl⟩
    have hsum_ij : x.1 i + x.1 j = 1 := by
      have hs := Realization.sum_eq_one fanComplex x
      rwa [Finsupp.sum, Finset.sum_subset hx (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij] at hs
    refine ⟨x.1 i, x.1 j, Realization.nonneg _ x i, Realization.nonneg _ x j, hsum_ij, ?_⟩
    rw [fanEmbed, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 8)))
      (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hx h)]), Finset.sum_pair hij]
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    let f : Fin 8 →₀ ℝ := a • Finsupp.single i 1 + b • Finsupp.single j 1
    have hfa (v : Fin 8) : f v = (if i = v then a else 0) + (if j = v then b else 0) := by
      simp [f, Finsupp.single_apply]
    have hf_supp : f.support ⊆ {i, j} := fun v hv ↦ by
      by_contra hn; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact Finsupp.mem_support_iff.mp hv (by simp [hfa, Ne.symm hn.1, Ne.symm hn.2])
    let x : fanComplex.Realization := fanComplex.faceInclusion ⟨{i, j}, hσ⟩ ⟨f, by
      simp only [Finset.coe_image, mem_standardSimplex_iff]
      refine ⟨fun v ↦ by rw [hfa]; split_ifs <;> linarith, ?_, hf_supp⟩
      rw [Finsupp.sum, Finset.sum_subset hf_supp (fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv),
        Finset.sum_pair hij]; simp [hfa, hij, hij.symm, hab]⟩
    have hx_val : x.1 = f := faceInclusion_val _ _ _
    refine ⟨x, by rw [mem_closedSimplex_iff, hx_val]; exact hf_supp, ?_⟩
    rw [fanEmbed, ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin 8)))
      (fun _ _ hv ↦ by simp [Finsupp.notMem_support_iff.mp fun h ↦ hv (hf_supp (hx_val ▸ h))]),
      Finset.sum_pair hij]; simp [hx_val, hfa, hij, hij.symm]

private lemma norm_fanVert_sub_fanVert_succ (r : Fin 6) :
    ‖fanVert ⟨r.val + 2, by have := r.isLt; omega⟩ -
        fanVert ⟨r.val + 1, by have := r.isLt; omega⟩‖ = 2 * Real.sin (fanAngle / 2) := by
  have hr6 := r.isLt
  have h1 : (⟨r.val + 1, by omega⟩ : Fin 8) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  have h2 : (⟨r.val + 2, by omega⟩ : Fin 8) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
  simp only [fanVert, h1, h2, ↓reduceIte]
  rw [show (⟨r.val + 2, by omega⟩ : Fin 8).val - 1 = r.val + 1 by dsimp,
    show (⟨r.val + 1, by omega⟩ : Fin 8).val - 1 = r.val by dsimp,
    show Complex.exp (↑(((r.val + 1 : ℕ) : ℝ) * fanAngle) * Complex.I) -
      Complex.exp (↑((r.val : ℝ) * fanAngle) * Complex.I) =
      Complex.exp (↑((r.val : ℝ) * fanAngle) * Complex.I) *
        (Complex.exp (↑fanAngle * Complex.I) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
    norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hsq : ‖Complex.exp (↑fanAngle * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (fanAngle / 2)) ^ 2 := by
    rw [complex_norm_sq_re_im]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re, Complex.sub_im,
      Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have hcos := Real.cos_two_mul' (fanAngle / 2)
    rw [show 2 * (fanAngle / 2) = fanAngle by ring] at hcos
    nlinarith [Real.sin_sq_add_cos_sq fanAngle, Real.sin_sq_add_cos_sq (fanAngle / 2)]
  have hs_nn : 0 ≤ 2 * Real.sin (fanAngle / 2) := mul_nonneg two_pos.le
    (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [fanAngle_pos])
      (by linarith [fanAngle_lt_pi_div_three, Real.pi_pos]))
  nlinarith [norm_nonneg (Complex.exp (↑fanAngle * Complex.I) - 1)]

private lemma fanComplex_uniformlyNondegenerate :
    IsUniformlyNondegenerate fanComplex (inducedMetric fanComplex fanEmbed) fanAngle := by
  refine ⟨fanAngle_pos, fun i j k htri ↦ ?_⟩
  set l := inducedMetric fanComplex fanEmbed
  have hl_symm : ∀ a b, l a b = l b a := inducedMetric_symm fanComplex fanEmbed
  obtain ⟨hij, hjk, hki, hmem⟩ := isTriangle_iff.mp htri
  obtain ⟨-, r, hsub⟩ := mem_fanComplex_iff.mp hmem; have hr6 := r.isLt
  set u : Fin 8 := ⟨r.val + 1, by omega⟩; set v : Fin 8 := ⟨r.val + 2, by omega⟩
  have hu0 : u ≠ 0 := Fin.ne_of_val_ne (by dsimp [u]; omega)
  have hv0 : v ≠ 0 := Fin.ne_of_val_ne (by dsimp [v]; omega)
  have l0u : l 0 u = 1 := by
    simp [l, inducedMetric_apply, fanEmbed_vertex, show fanVert 0 = 0 from rfl,
      norm_fanVert_pos hu0]
  have l0v : l 0 v = 1 := by
    simp [l, inducedMetric_apply, fanEmbed_vertex, show fanVert 0 = 0 from rfl,
      norm_fanVert_pos hv0]
  have luv : l u v = 2 * Real.sin (fanAngle / 2) := by
    rw [hl_symm u v]; simp only [l, inducedMetric_apply, fanEmbed_vertex]
    exact norm_fanVert_sub_fanVert_succ r
  have h0_eq : triAngle l 0 u v = fanAngle := by
    rw [triAngle_def, triCosAngle_def, l0u, l0v, luv]
    have h1 := Real.cos_two_mul' (fanAngle / 2)
    rw [show 2 * (fanAngle / 2) = fanAngle by ring] at h1
    rw [show (1 ^ 2 + 1 ^ 2 - (2 * Real.sin (fanAngle / 2)) ^ 2) / (2 * 1 * 1) =
        Real.cos fanAngle by linarith [Real.sin_sq_add_cos_sq (fanAngle / 2)],
      Real.arccos_cos fanAngle_pos.le (by linarith [fanAngle_lt_pi_div_three, Real.pi_pos])]
  have hs_pos : 0 < Real.sin (fanAngle / 2) := Real.sin_pos_of_pos_of_lt_pi
    (by linarith [fanAngle_pos]) (by linarith [fanAngle_lt_pi_div_three, Real.pi_pos])
  have hside {a b : Fin 8} (ha : l a 0 = 1) (hb : l b 0 = 1)
      (hab : l a b = 2 * Real.sin (fanAngle / 2)) :
      triAngle l a 0 b = (Real.pi - fanAngle) / 2 := by
    rw [triAngle_def, triCosAngle_def, ha, hab, (hl_symm 0 b).trans hb]
    have hsne := hs_pos.ne'
    rw [show (1 ^ 2 + (2 * Real.sin (fanAngle / 2)) ^ 2 - 1 ^ 2) /
        (2 * 1 * (2 * Real.sin (fanAngle / 2))) = Real.cos ((Real.pi - fanAngle) / 2) by
        rw [show (Real.pi - fanAngle) / 2 = Real.pi / 2 - fanAngle / 2 by ring,
          Real.cos_pi_div_two_sub]; field_simp; ring,
      Real.arccos_cos (by linarith [fanAngle_lt_pi_div_three, Real.pi_pos])
        (by linarith [fanAngle_pos, Real.pi_pos])]
  have hu_eq := hside ((hl_symm 0 u).symm.trans l0u) ((hl_symm 0 v).symm.trans l0v) luv
  have hv_eq := hside ((hl_symm 0 v).symm.trans l0v) ((hl_symm 0 u).symm.trans l0u)
    ((hl_symm v u).trans luv)
  have heq_t : ({i, j, k} : Finset (Fin 8)) = fanTri r := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_insert_of_notMem (by simp [hij, hki.symm]), Finset.card_pair hjk,
      fanTri_card_three r])
  have hi_mem := heq_t ▸ Finset.mem_insert_self i ({j, k} : Finset (Fin 8))
  have hj_mem := heq_t ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self j ({k} : Finset (Fin 8)))
  have hk_mem := heq_t ▸ Finset.mem_insert_of_mem
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
  simp only [fanTri, Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem hk_mem
  dsimp only [u, v] at h0_eq hu_eq hv_eq
  rcases hi_mem with hil | hil | hil <;> rcases hj_mem with hjl | hjl | hjl <;>
    rcases hk_mem with hkl | hkl | hkl
  all_goals try exact absurd (hil.trans hjl.symm) hij
  all_goals try exact absurd (hkl.trans hil.symm) hki
  all_goals try exact absurd (hjl.trans hkl.symm) hjk
  all_goals rw [hil, hjl, hkl]
  all_goals first
    | exact h0_eq.ge
    | (rw [triAngle_swap (hl_symm _ _)]; exact h0_eq.ge)
    | (rw [hu_eq]; linarith [fanAngle_lt_pi_div_three])
    | (rw [triAngle_swap (hl_symm _ _), hu_eq]; linarith [fanAngle_lt_pi_div_three])
    | (rw [hv_eq]; linarith [fanAngle_lt_pi_div_three])
    | (rw [triAngle_swap (hl_symm _ _), hv_eq]; linarith [fanAngle_lt_pi_div_three])

/-- Boundary-vertex counterexample to `deg(i) ≤ 2π / ε` without an interior-vertex hypothesis: a
$6$-triangle planar geodesic fan on `Fin 8` with all interior angles at least
`ε = π / 3 - 1 / 100 > 0`, where the boundary center `0` has `deg(0) = 7 > 2π / ε`. -/
theorem degree_estimate_boundary_counterexample :
    ∃ (T : AbstractSimplicialComplex (Fin 8)) (φ : T.Realization → ℂ) (ε : ℝ),
      IsLocallyFiniteSurface T ∧ IsGeodesicEmbedding T φ ∧
        IsUniformlyNondegenerate T (inducedMetric T φ) ε ∧
        ((T.vertexLink 0).vertices.ncard : ℝ) = 7 ∧
        2 * Real.pi / ε < ((T.vertexLink 0).vertices.ncard : ℝ) := by
  have hdeg0 : ((fanComplex.vertexLink 0).vertices.ncard : ℝ) = 7 := by
    have hverts : (fanComplex.vertexLink 0).vertices =
        ↑(({1, 2, 3, 4, 5, 6, 7} : Finset (Fin 8))) := by
      ext u; rw [fanComplex_link_vert_iff]; fin_cases u <;> decide
    rw [hverts, Set.ncard_coe_finset]; norm_num
  refine ⟨fanComplex, fanEmbed, fanAngle, fanComplex_isLocallyFiniteSurface,
    fanComplex_isGeodesicEmbedding, fanComplex_uniformlyNondegenerate, hdeg0, ?_⟩
  rw [hdeg0, div_lt_iff₀ fanAngle_pos]; dsimp [fanAngle]; linarith [Real.pi_gt_three]

end BoundaryCounterexample
end SubcomplexAndDegreeBounds

/-! ### 4. Edge-Length Ratios, Conformal Gradient Estimate, and Triangle Area Bounds -/

section EdgeRatioAndGradientEstimate
variable {V : Type*}

/-- Two-sided edge-length ratio bound on any triangle `{i, j, k}` of an `ε`-uniformly nondegenerate
PL metric `l`: `sin ε ≤ l i j / l i k ∧ l i j / l i k ≤ (sin ε)⁻¹`. -/
theorem edge_ratio_bounds_of_uniformlyNondegenerate {T : AbstractSimplicialComplex V}
    {l : V → V → ℝ} (hl : IsPLMetric T l) {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε) {i j k : V} (htri : IsTriangle T i j k) :
    Real.sin ε ≤ l i j / l i k ∧ l i j / l i k ≤ (Real.sin ε)⁻¹ :=
  sin_le_div_and_div_le_inv_sin_of_angles_ge hl htri hnd.1
    (hnd.2 i j k htri) (hnd.2 j k i htri.rot) (hnd.2 k i j htri.rot')

/-- Exponential conformal-factor gradient lower bound: for two `ε`-uniformly nondegenerate PL
metrics `l, l'` on `T` satisfying `l' = conformalScale u l` on $1$-skeleton edges, every triangle
`{i, j, k}` satisfies `sin ε ^ 2 ≤ exp ((u i - u j) / 2)`. -/
theorem exp_half_sub_ge_sin_sq_of_uniformlyNondegenerate {T : AbstractSimplicialComplex V}
    {l l' : V → V → ℝ} (hl : IsPLMetric T l) (hl' : IsPLMetric T l') {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε) (hnd' : IsUniformlyNondegenerate T l' ε)
    {u : V → ℝ} (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l' a b = conformalScale u l a b)
    {i j k : V} (htri : IsTriangle T i j k) : Real.sin ε ^ 2 ≤ Real.exp ((u i - u j) / 2) := by
  have h1 := edge_ratio_bounds_of_uniformlyNondegenerate hl' hnd' htri.rot'
  have h2 := edge_ratio_bounds_of_uniformlyNondegenerate hl hnd htri.rot'.swap_23
  have hε_le : ε ≤ Real.pi / 3 := by
    linarith [triAngle_sum_eq_pi hl htri, hnd.2 i j k htri, hnd.2 j k i htri.rot,
      hnd.2 k i j htri.rot']
  have heq : Real.exp ((u i - u j) / 2) = (l' k i / l' k j) * (l k j / l k i) := by
    rw [hl'.symm k i, hl'.symm k j, hl.symm k j, hl.symm k i, hconf i k htri.adj_13,
      hconf j k htri.adj_23, conformalScale_apply, conformalScale_apply,
      show Real.exp ((u i + u k) / 2) = Real.exp ((u i - u j) / 2) * Real.exp ((u j + u k) / 2) by
        rw [← Real.exp_add]; congr 1; ring]
    have h1n := (hl.pos_13 htri).ne'; have h2n := (hl.pos_23 htri).ne'
    have he_pos := (Real.exp_pos ((u j + u k) / 2)).ne'; field_simp
  rw [heq, sq]
  exact mul_le_mul h1.1 h2.1
    (Real.sin_nonneg_of_nonneg_of_le_pi hnd.1.le (by linarith [Real.pi_pos]))
    (div_nonneg (hl'.pos_12 htri.rot').le (hl'.pos_13 htri.rot').le)

/-- Sharp conformal-factor gradient estimate: for two `ε`-uniformly nondegenerate PL metrics `l, l'`
on `T` satisfying `l' = conformalScale u l` on $1$-skeleton edges, every triangle `{i, j, k}`
satisfies `|u i - u j| ≤ -4 * log (sin ε)`. -/
theorem conformal_factor_grad_estimate {T : AbstractSimplicialComplex V}
    {l l' : V → V → ℝ} (hl : IsPLMetric T l) (hl' : IsPLMetric T l') {ε : ℝ}
    (hnd : IsUniformlyNondegenerate T l ε) (hnd' : IsUniformlyNondegenerate T l' ε)
    {u : V → ℝ} (hconf : ∀ a b : V, T.oneSkeleton.Adj a b → l' a b = conformalScale u l a b)
    {i j k : V} (htri : IsTriangle T i j k) : |u i - u j| ≤ -4 * Real.log (Real.sin ε) := by
  have hε_le : ε ≤ Real.pi / 3 := by
    linarith [triAngle_sum_eq_pi hl htri, hnd.2 i j k htri, hnd.2 j k i htri.rot,
      hnd.2 k i j htri.rot']
  have hsin_pos : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hnd.1 (by linarith [Real.pi_pos])
  have hbd_dir (a b : V) (hab : IsTriangle T a b k) : 4 * Real.log (Real.sin ε) ≤ u a - u b := by
    have hlog := Real.log_le_log (sq_pos_of_pos hsin_pos)
      (exp_half_sub_ge_sin_sq_of_uniformlyNondegenerate hl hl' hnd hnd' hconf hab)
    rw [Real.log_pow, Real.log_exp] at hlog; linarith
  exact abs_le.mpr ⟨by linarith [hbd_dir i j htri], by linarith [hbd_dir j i htri.swap_12]⟩

/-- Counterexample refuting the unnegated sign `|u i - u j| ≤ 4 * log (sin ε)`: on
`diskSingleTriangle` (`Fin 3`) with unit equilateral metric `l = fun a b ↦ if a = b then 0 else 1`,
zero conformal factor `u = 0`, and `ε = π / 3`, all hypotheses hold while
`4 * log (sin (π / 3)) < 0 = |u 0 - u 1|`. -/
theorem grad_estimate_literal_sign_counterexample :
    let l : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = b then 0 else 1
    let u : Fin 3 → ℝ := 0
    let ε : ℝ := Real.pi / 3
    IsLocallyFiniteSurface diskSingleTriangle ∧ IsPLMetric diskSingleTriangle l ∧
      IsUniformlyNondegenerate diskSingleTriangle l ε ∧ conformalScale u l = l ∧
      IsTriangle diskSingleTriangle 0 1 2 ∧ ¬ (|u 0 - u 1| ≤ 4 * Real.log (Real.sin ε)) := by
  dsimp only; set l : Fin 3 → Fin 3 → ℝ := fun a b ↦ if a = b then 0 else 1
  have hsurf : IsLocallyFiniteSurface diskSingleTriangle :=
    isLocallyFiniteSurface_of_isSurfaceTriangulation (isOncePuncturedSurfaceTriangulation_iff.mp
      (isDiskTriangulation_iff.mp isDiskTriangulation_diskSingleTriangle).1).1
  have hl : IsPLMetric diskSingleTriangle l :=
    ⟨fun a b ↦ by simp [l, eq_comm], fun a b hadj ↦ by simp [l, hadj.ne],
      fun i j k htri ↦ by simp [l, htri.1, htri.2.1, htri.2.2.1.symm]⟩
  have hnd : IsUniformlyNondegenerate diskSingleTriangle l (Real.pi / 3) := by
    refine ⟨div_pos Real.pi_pos (by norm_num), fun i j k htri ↦ ?_⟩
    rw [triAngle_def, triCosAngle_def, show l i j = 1 by simp [l, htri.1],
      show l i k = 1 by simp [l, htri.2.2.1.symm], show l j k = 1 by simp [l, htri.2.1],
      show ((1 : ℝ) ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1 * 1) = Real.cos (Real.pi / 3) by
        rw [Real.cos_pi_div_three]; norm_num,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have htri012 : IsTriangle diskSingleTriangle 0 1 2 := isTriangle_iff.mpr
    ⟨by decide, by decide, by decide, by
      change ({0, 1, 2} : Finset (Fin 3)) ∈ diskSingleTriangle.faces
      rw [diskSingleTriangle_def]; decide⟩
  have hsin_lt : Real.sin (Real.pi / 3) < 1 := by
    rw [Real.sin_pi_div_three]
    linarith [(Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num : (3 : ℝ) < 2 ^ 2)]
  have hlog_neg : Real.log (Real.sin (Real.pi / 3)) < 0 :=
    Real.log_neg (by rw [Real.sin_pi_div_three]; positivity) hsin_lt
  refine ⟨hsurf, hl, hnd, conformalScale_zero l, htri012, ?_⟩
  simp only [Pi.zero_apply, sub_zero, abs_zero, not_le]; linarith

/-- Two-sided Euclidean area bounds on an embedded triangle `{i, j, k}` of an `ε`-uniformly
nondegenerate planar geodesic embedding `φ : T.Realization → ℂ`. -/
theorem triangle_area_bounds_of_uniformlyNondegenerate [DecidableEq V]
    {T : AbstractSimplicialComplex V} {φ : T.Realization → ℂ} (hφ : IsGeodesicEmbedding T φ)
    {ε : ℝ} (hnd : IsUniformlyNondegenerate T (inducedMetric T φ) ε)
    {i j k : V} (htri : IsTriangle T i j k) :
    Real.sin ε ^ 2 / 2 * (inducedMetric T φ i j) ^ 2 ≤
        (MeasureTheory.volume (φ '' closedSimplex T {i, j, k})).toReal ∧
      (MeasureTheory.volume (φ '' closedSimplex T {i, j, k})).toReal ≤
        1 / (2 * Real.sin ε) * (inducedMetric T φ i j) ^ 2 := by
  have hbd := triArea_bounds_of_angles_ge hφ.isPLMetric_inducedMetric htri hnd.1
    (hnd.2 i j k htri) (hnd.2 j k i htri.rot) (hnd.2 k i j htri.rot')
  rw [hφ.volume_image_closedSimplex htri (isTriangle_iff.mp htri).2.2.2 (by simp),
    ENNReal.toReal_ofReal (by
      linarith [hbd.1, show 0 ≤ Real.sin ε ^ 2 / 2 * (inducedMetric T φ i j) ^ 2 by positivity])]
  exact hbd

end EdgeRatioAndGradientEstimate
end Papers.arxiv_2208_04304
