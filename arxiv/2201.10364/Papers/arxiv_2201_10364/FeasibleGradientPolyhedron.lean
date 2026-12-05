module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "Neural network-based, structure-preserving entropy closures for the
   Boltzmann moment system", arXiv:2201.10364, https://arxiv.org/abs/2201.10364. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic
import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Feasible Gradient Polyhedron for Convex Functions

This module formalizes Section 4.3, Theorem 1 of Schotthöfer, Xiao, Frank, and
Hauck (arXiv:2201.10364). Given `d + 1` local training points `x_0, ..., x_d` in `ℝ^d` whose convex
hull contains a point of interest `xStar` in its interior and gradients `g i = ∇ f^*(x_i)` of a
convex function `f^*`, the feasible gradient set `A` is a compact, bounded convex polyhedron equal
to the convex hull of its `d + 1` unique face-hyperplane intersections `v_i = ⋂_{j ≠ i} F_j`. We
also prove the sharp non-degeneracy equivalence via the weighted slack `feasibleSlack` and the
shifted formulation at arbitrary interior `xStar`. All results are proved under standard Lean
axioms.

## Main declarations

* `feasibleGradientSet`, `feasibleGradientSetAt`, `gradientFaceHyperplane`,
  `gradientFaceHyperplaneAt`, `isConvexPolyhedron_feasibleGradientSet`,
  `isConvexPolyhedron_feasibleGradientSetAt`.
* `affineSpan_eq_top_of_mem_interior_convexHull`, `affineIndependent_of_mem_interior_convexHull`,
  `exists_pos_barycentric_of_mem_interior_convexHull`,
  `linearIndependent_succAbove_of_zero_mem_interior_convexHull`,
  `ne_zero_of_zero_mem_interior_convexHull`, `zero_mem_interior_convexHull_sub`.
* `faceEvalMap`, `faceEvalMap_bijective`, `faceEvalEquiv`, `polyhedronVertex`,
  `polyhedronVertex_inner_of_ne`, `existsUnique_mem_gradientFaceHyperplane_of_ne`,
  `iInter_gradientFaceHyperplane_eq_singleton`.
* `feasibleSlack`, `weight_mul_slack_eq_feasibleSlack`, `inner_vertex_sub_eq_slack_div`,
  `inner_vertex_sub_eq_ratio`, `sign_inner_vertex_sub_eq`, `gradient_mem_feasibleGradientSet`,
  `feasibleGradientSet_eq_convexHull_vertices`, `theorem_feasibleGradientPolyhedron`,
  `theorem_feasibleGradientPolyhedron_strict`, `polyhedronVertexAt`,
  `theorem_feasibleGradientPolyhedronAt`.
-/

@[expose] public section

open Filter Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace Pointwise

namespace Papers.arxiv_2201_10364

section CoreDefinitions

variable {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
  (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))

/-- The origin-centered feasible gradient set `{v | ∀ i, ⟪v, x i⟫_ℝ ≤ ⟪g i, x i⟫_ℝ}`. -/
def feasibleGradientSet : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i, ⟪v, x i⟫_ℝ ≤ ⟪g i, x i⟫_ℝ}

/-- Definitional formula for `feasibleGradientSet`. -/
theorem feasibleGradientSet_def :
    feasibleGradientSet x g = {v | ∀ i, ⟪v, x i⟫_ℝ ≤ ⟪g i, x i⟫_ℝ} := rfl

/-- The feasible gradient set `{v | ∀ i, ⟪v, x i - xStar⟫_ℝ ≤ ⟪g i, x i - xStar⟫_ℝ}` at `xStar`. -/
def feasibleGradientSetAt : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ∀ i, ⟪v, x i - xStar⟫_ℝ ≤ ⟪g i, x i - xStar⟫_ℝ}

/-- Definitional formula for `feasibleGradientSetAt`. -/
theorem feasibleGradientSetAt_def :
    feasibleGradientSetAt xStar x g = {v | ∀ i, ⟪v, x i - xStar⟫_ℝ ≤ ⟪g i, x i - xStar⟫_ℝ} := rfl

/-- Shifting sampling points by `xStar` identifies `feasibleGradientSetAt` with
`feasibleGradientSet`. -/
theorem feasibleGradientSetAt_eq_shifted :
    feasibleGradientSetAt xStar x g = feasibleGradientSet (fun i ↦ x i - xStar) g := rfl

/-- The `i`-th bounding face hyperplane `{v | ⟪v, x i⟫_ℝ = ⟪g i, x i⟫_ℝ}`. -/
def gradientFaceHyperplane (i : Fin (d + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ⟪v, x i⟫_ℝ = ⟪g i, x i⟫_ℝ}

/-- Definitional formula for `gradientFaceHyperplane`. -/
theorem gradientFaceHyperplane_def (i : Fin (d + 1)) :
    gradientFaceHyperplane x g i = {v | ⟪v, x i⟫_ℝ = ⟪g i, x i⟫_ℝ} := rfl

/-- The `i`-th shifted face hyperplane `{v | ⟪v, x i - xStar⟫_ℝ = ⟪g i, x i - xStar⟫_ℝ}`. -/
def gradientFaceHyperplaneAt (i : Fin (d + 1)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {v | ⟪v, x i - xStar⟫_ℝ = ⟪g i, x i - xStar⟫_ℝ}

/-- Definitional formula for `gradientFaceHyperplaneAt`. -/
theorem gradientFaceHyperplaneAt_def (i : Fin (d + 1)) :
    gradientFaceHyperplaneAt xStar x g i = {v | ⟪v, x i - xStar⟫_ℝ = ⟪g i, x i - xStar⟫_ℝ} := rfl

/-- Shifting sampling points by `xStar` identifies `gradientFaceHyperplaneAt` with
`gradientFaceHyperplane`. -/
theorem gradientFaceHyperplaneAt_eq_shifted (i : Fin (d + 1)) :
    gradientFaceHyperplaneAt xStar x g i = gradientFaceHyperplane (fun k ↦ x k - xStar) g i := rfl

/-- Membership characterization for `feasibleGradientSet`. -/
@[simp] theorem mem_feasibleGradientSet {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ feasibleGradientSet x g ↔ ∀ i, ⟪v, x i⟫_ℝ ≤ ⟪g i, x i⟫_ℝ := Iff.rfl

/-- Membership characterization for `feasibleGradientSetAt`. -/
@[simp] theorem mem_feasibleGradientSetAt {xStar : EuclideanSpace ℝ (Fin d)}
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ feasibleGradientSetAt xStar x g ↔ ∀ i, ⟪v, x i - xStar⟫_ℝ ≤ ⟪g i, x i - xStar⟫_ℝ := Iff.rfl

/-- Membership characterization for `gradientFaceHyperplane`. -/
@[simp] theorem mem_gradientFaceHyperplane {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {i : Fin (d + 1)} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ gradientFaceHyperplane x g i ↔ ⟪v, x i⟫_ℝ = ⟪g i, x i⟫_ℝ := Iff.rfl

/-- Membership characterization for `gradientFaceHyperplaneAt`. -/
@[simp] theorem mem_gradientFaceHyperplaneAt {xStar : EuclideanSpace ℝ (Fin d)}
    {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} {i : Fin (d + 1)}
    {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ gradientFaceHyperplaneAt xStar x g i ↔ ⟪v, x i - xStar⟫_ℝ = ⟪g i, x i - xStar⟫_ℝ := Iff.rfl

/-- At `xStar = 0`, `feasibleGradientSetAt` coincides with `feasibleGradientSet`. -/
@[simp] theorem feasibleGradientSetAt_zero :
    feasibleGradientSetAt 0 x g = feasibleGradientSet x g := by ext v; simp

/-- At `xStar = 0`, `gradientFaceHyperplaneAt` coincides with `gradientFaceHyperplane`. -/
@[simp] theorem gradientFaceHyperplaneAt_zero (i : Fin (d + 1)) :
    gradientFaceHyperplaneAt 0 x g i = gradientFaceHyperplane x g i := by ext v; simp

/-- The origin-centered feasible gradient set is a convex polyhedron. -/
theorem isConvexPolyhedron_feasibleGradientSet :
    TauCeti.IsConvexPolyhedron (feasibleGradientSet x g) := by
  let φ : Fin (d + 1) → (EuclideanSpace ℝ (Fin d) →ᴬ[ℝ] ℝ) := fun i ↦
    { toFun := fun v ↦ ⟪v, x i⟫_ℝ - ⟪g i, x i⟫_ℝ
      linear := (innerSL ℝ (x i)).toLinearMap
      map_vadd' := fun p v ↦ by
        simp only [vadd_eq_add, ContinuousLinearMap.coe_coe, innerSL_apply_apply,
          inner_add_left, real_inner_comm]; ring
      cont := (continuous_id.inner continuous_const).sub continuous_const }
  have hEq : feasibleGradientSet x g = {v | ∀ i, φ i v ≤ 0} := by ext v; simp [φ]
  rw [hEq]
  exact TauCeti.isConvexPolyhedron_setOf_forall φ

/-- The feasible gradient set at any point of interest `xStar` is a convex polyhedron. -/
theorem isConvexPolyhedron_feasibleGradientSetAt :
    TauCeti.IsConvexPolyhedron (feasibleGradientSetAt xStar x g) :=
  isConvexPolyhedron_feasibleGradientSet (fun i ↦ x i - xStar) g

private lemma convex_gradientFaceHyperplane (i : Fin (d + 1)) :
    Convex ℝ (gradientFaceHyperplane x g i) := by
  intro u hu v hv a b _ _ hab
  simp only [mem_gradientFaceHyperplane] at hu hv ⊢
  rw [inner_add_left, inner_smul_left, inner_smul_left, hu, hv]
  simp only [RCLike.conj_to_real]
  calc a * ⟪g i, x i⟫_ℝ + b * ⟪g i, x i⟫_ℝ = (a + b) * ⟪g i, x i⟫_ℝ := by ring
    _ = ⟪g i, x i⟫_ℝ := by rw [hab, one_mul]

end CoreDefinitions

section SimplexInteriorGeometry

variable {d : ℕ} {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}

/-- If `xStar ∈ interior (convexHull ℝ (Set.range x))`, then `affineSpan ℝ (Set.range x) = ⊤`. -/
theorem affineSpan_eq_top_of_mem_interior_convexHull {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) :
    affineSpan ℝ (Set.range x) = ⊤ := by
  set s := affineSpan ℝ (Set.range x)
  have hxInt : xStar ∈ interior (s : Set (EuclideanSpace ℝ (Fin d))) :=
    interior_mono (convexHull_min (subset_affineSpan ℝ _) s.convex) hxStar
  refine eq_top_iff.mpr fun y _ ↦ ?_
  let v := y - xStar
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ xStar + t • v
  have hpre : γ ⁻¹' (s : Set (EuclideanSpace ℝ (Fin d))) ∈ 𝓝 (0 : ℝ) :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa [γ] using mem_interior_iff_mem_nhds.mp hxInt)
  obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hpre
  have ht_mem : γ (ε / 2) ∈ s := hεball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg (by positivity)]; linarith)
  have htv_dir : (ε / 2) • v ∈ s.direction := by
    simpa [γ, vsub_eq_sub] using AffineSubspace.vsub_mem_direction ht_mem (interior_subset hxInt)
  have hv_dir : v ∈ s.direction := by
    have h := s.direction.smul_mem (ε / 2)⁻¹ htv_dir
    rwa [smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h
  simpa [v, vadd_eq_add] using
    AffineSubspace.vadd_mem_of_mem_direction hv_dir (interior_subset hxInt)

/-- If the convex hull of `d + 1` points in `ℝ^d` has nonempty interior, the points are affinely
independent. -/
theorem affineIndependent_of_mem_interior_convexHull {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) : AffineIndependent ℝ x := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ x (0 : Fin (d + 1))]
  let f : {j : Fin (d + 1) // j ≠ 0} → EuclideanSpace ℝ (Fin d) := fun j ↦ x j -ᵥ x 0
  have hmem : ∀ k : Fin (d + 1), x k - x 0 ∈ Submodule.span ℝ (Set.range f) := fun k ↦ by
    by_cases hk : k = 0
    · simp [hk]
    · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  have hvec : vectorSpan ℝ (Set.range x) ≤ Submodule.span ℝ (Set.range f) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    change x i -ᵥ x j ∈ Submodule.span ℝ (Set.range f)
    rw [show x i -ᵥ x j = (x i - x 0) - (x j - x 0) by simp [vsub_eq_sub]]
    exact Submodule.sub_mem _ (hmem i) (hmem j)
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range f) := by
    rwa [← direction_affineSpan, affineSpan_eq_top_of_mem_interior_convexHull hxStar,
      AffineSubspace.direction_top] at hvec
  refine linearIndependent_of_top_le_span_of_card_eq_finrank htop ?_
  rw [Fintype.card_subtype_compl (fun j : Fin (d + 1) ↦ j = 0), Fintype.card_fin,
    Fintype.card_unique, finrank_euclideanSpace_fin]; omega

/-- Any interior point `xStar` of `convexHull ℝ (Set.range x)` admits strictly positive barycentric
weights summing to `1`. -/
theorem exists_pos_barycentric_of_mem_interior_convexHull {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) :
    ∃ a : Fin (d + 1) → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • x i = xStar := by
  have hint : xStar ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range x)) := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ (interior_subset hxStar), ?_⟩
    filter_upwards [mem_interior_iff_mem_nhds.mp hxStar] with y hy _
    exact hy
  obtain ⟨a, ha_pos, ha_sum, ha_comb⟩ :=
    (affineIndependent_of_mem_interior_convexHull hxStar).mem_intrinsicInterior_convexHull_iff.mp
      hint
  exact ⟨a, ha_pos, ha_sum, by
    rwa [Finset.affineCombination_eq_linear_combination Finset.univ x a ha_sum] at ha_comb⟩

/-- Specialization of `exists_pos_barycentric_of_mem_interior_convexHull` to `xStar = 0`. -/
theorem exists_pos_barycentric_of_zero_mem_interior_convexHull
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x))) :
    ∃ a : Fin (d + 1) → ℝ, (∀ i, 0 < a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • x i = 0 :=
  exists_pos_barycentric_of_mem_interior_convexHull h0

/-- When `0 ∈ interior (convexHull ℝ (Set.range x))`, omitting any point leaves a spanning set. -/
theorem span_succAbove_eq_top_of_zero_mem_interior_convexHull
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) : Submodule.span ℝ (Set.range (x ∘ i.succAbove)) = ⊤ := by
  obtain ⟨a, ha_pos, _, ha_zero⟩ := exists_pos_barycentric_of_zero_mem_interior_convexHull h0
  set S := Submodule.span ℝ (Set.range (x ∘ i.succAbove))
  have hmem : ∀ j : Fin (d + 1), x j ∈ S := fun j ↦ by
    by_cases hji : j = i
    · subst hji
      have hsplit := (Fin.sum_univ_succAbove (fun m ↦ a m • x m) j).symm.trans ha_zero
      have hsum_mem : ∑ k : Fin d, a (j.succAbove k) • x (j.succAbove k) ∈ S :=
        Submodule.sum_mem S fun k _ ↦ S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
      rw [show x j = (a j)⁻¹ • -(∑ k : Fin d, a (j.succAbove k) • x (j.succAbove k)) by
        rw [← eq_neg_of_add_eq_zero_left hsplit, inv_smul_smul₀ (ha_pos j).ne']]
      exact S.smul_mem _ (S.neg_mem hsum_mem)
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      exact Submodule.subset_span ⟨k, rfl⟩
  have haff_le : affineSpan ℝ (Set.range x) ≤ S.toAffineSubspace :=
    affineSpan_le.mpr (by rintro _ ⟨j, rfl⟩; exact hmem j)
  rw [affineSpan_eq_top_of_mem_interior_convexHull h0, top_le_iff] at haff_le
  exact eq_top_iff.mpr fun v _ ↦ (haff_le.symm ▸ trivial : v ∈ S.toAffineSubspace)

/-- When `0 ∈ interior (convexHull ℝ (Set.range x))`, every `x ∘ i.succAbove` is linearly
independent. -/
theorem linearIndependent_succAbove_of_zero_mem_interior_convexHull
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) : LinearIndependent ℝ (x ∘ i.succAbove) :=
  linearIndependent_of_top_le_span_of_card_eq_finrank
    (span_succAbove_eq_top_of_zero_mem_interior_convexHull h0 i).ge
    (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])

/-- When `1 ≤ d` and `0 ∈ interior (convexHull ℝ (Set.range x))`, every `x i` is nonzero. -/
theorem ne_zero_of_zero_mem_interior_convexHull (hd : 1 ≤ d)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) : x i ≠ 0 := by
  obtain ⟨j, hji⟩ := Fintype.exists_ne_of_one_lt_card (by rw [Fintype.card_fin]; omega) i
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hji.symm
  simpa [Function.comp_apply, hk] using
    (linearIndependent_succAbove_of_zero_mem_interior_convexHull h0 j).ne_zero k

/-- Translating `x` by an interior point `xStar` puts `0` in the interior of the shifted hull. -/
theorem zero_mem_interior_convexHull_sub {xStar : EuclideanSpace ℝ (Fin d)}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range fun k ↦ x k - xStar)) := by
  have hrange : Set.range (fun k ↦ x k - xStar) = (-xStar) +ᵥ Set.range x := by
    ext y
    simp only [Set.mem_range, Set.mem_vadd_set_iff_neg_vadd_mem, neg_neg, vadd_eq_add]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk]; abel⟩, fun ⟨k, hk⟩ ↦ ⟨k, by rw [hk]; abel⟩⟩
  have hhull : convexHull ℝ (Set.range fun k ↦ x k - xStar) =
      (Homeomorph.addLeft (-xStar)) '' convexHull ℝ (Set.range x) := by
    rw [hrange, convexHull_vadd]; rfl
  rw [hhull, ← Homeomorph.image_interior]
  exact ⟨xStar, hxStar, by simp⟩

end SimplexInteriorGeometry

section FaceOperatorsAndVertices

variable {d : ℕ} (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d))

/-- The continuous linear face evaluation operator `v ↦ fun k ↦ ⟪v, x (i.succAbove k)⟫_ℝ` into
`Fin d → ℝ` (carrying the supremum norm `‖·‖_∞`). -/
noncomputable def faceEvalMap (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ) :=
  ContinuousLinearMap.pi fun k : Fin d ↦ innerSL ℝ (x (i.succAbove k))

/-- Definitional formula for `faceEvalMap`. -/
theorem faceEvalMap_def (i : Fin (d + 1)) :
    faceEvalMap x i = ContinuousLinearMap.pi fun k : Fin d ↦ innerSL ℝ (x (i.succAbove k)) := rfl

/-- Coordinatewise evaluation of `faceEvalMap`. -/
@[simp] theorem faceEvalMap_apply (i : Fin (d + 1)) (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    faceEvalMap x i v k = ⟪v, x (i.succAbove k)⟫_ℝ := by simp [faceEvalMap, real_inner_comm]

/-- When `0 ∈ interior (convexHull ℝ (Set.range x))`, `faceEvalMap x i` is bijective. -/
theorem faceEvalMap_bijective
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) : Function.Bijective (faceEvalMap x i) := by
  have hinj : Function.Injective (faceEvalMap x i) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have horth : ∀ y ∈ Submodule.span ℝ (Set.range (x ∘ i.succAbove)), ⟪v, y⟫_ℝ = 0 := fun y hy ↦
      Submodule.span_induction (by rintro _ ⟨k, rfl⟩; simpa using congrFun hv k) (by simp)
        (fun _ _ _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
        (fun _ _ _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    exact inner_self_eq_zero.mp (horth v (by
      rw [span_succAbove_eq_top_of_zero_mem_interior_convexHull h0 i]; trivial))
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = Module.finrank ℝ (Fin d → ℝ) := by
    rw [finrank_euclideanSpace_fin, Module.finrank_pi, Fintype.card_fin]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin
    (f := (faceEvalMap x i).toLinearMap)).mp hinj⟩

variable (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))

/-- The continuous linear equivalence `EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ)` induced by
`faceEvalMap x i` when `0 ∈ interior (convexHull ℝ (Set.range x))`. -/
noncomputable def faceEvalEquiv (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) :=
  (LinearEquiv.ofBijective (faceEvalMap x i).toLinearMap
    (faceEvalMap_bijective x h0 i)).toContinuousLinearEquiv

/-- Coordinatewise evaluation of `faceEvalEquiv`. -/
@[simp] theorem faceEvalEquiv_apply (i : Fin (d + 1)) (v : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    faceEvalEquiv x h0 i v k = ⟪v, x (i.succAbove k)⟫_ℝ := faceEvalMap_apply x i v k

/-- The underlying continuous linear map of `faceEvalEquiv x h0 i` is `faceEvalMap x i`. -/
theorem faceEvalEquiv_toContinuousLinearMap (i : Fin (d + 1)) :
    (faceEvalEquiv x h0 i : EuclideanSpace ℝ (Fin d) →L[ℝ] (Fin d → ℝ)) = faceEvalMap x i := by
  ext v k; simp

variable (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))

/-- The unique vertex `v_i` opposite the `i`-th face hyperplane, solving
`⟪v_i, x j⟫_ℝ = ⟪g j, x j⟫_ℝ` for all `j ≠ i`. -/
noncomputable def polyhedronVertex (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  (faceEvalEquiv x h0 i).symm fun k ↦ ⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ

/-- Definitional formula for `polyhedronVertex`. -/
theorem polyhedronVertex_def (i : Fin (d + 1)) :
    polyhedronVertex x h0 g i =
      (faceEvalEquiv x h0 i).symm fun k ↦ ⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ := rfl

/-- `polyhedronVertex x h0 g i` satisfies the face hyperplane equation at `i.succAbove k`. -/
@[simp] theorem polyhedronVertex_inner_succAbove (i : Fin (d + 1)) (k : Fin d) :
    ⟪polyhedronVertex x h0 g i, x (i.succAbove k)⟫_ℝ =
      ⟪g (i.succAbove k), x (i.succAbove k)⟫_ℝ := by
  simpa [polyhedronVertex] using congrFun ((faceEvalEquiv x h0 i).apply_symm_apply
    (fun m ↦ ⟪g (i.succAbove m), x (i.succAbove m)⟫_ℝ)) k

/-- For every `j ≠ i`, `⟪polyhedronVertex x h0 g i, x j⟫_ℝ = ⟪g j, x j⟫_ℝ`. -/
theorem polyhedronVertex_inner_of_ne {i j : Fin (d + 1)} (hji : j ≠ i) :
    ⟪polyhedronVertex x h0 g i, x j⟫_ℝ = ⟪g j, x j⟫_ℝ := by
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
  exact polyhedronVertex_inner_succAbove x h0 g i k

/-- `polyhedronVertex x h0 g i` is the unique point lying on all face hyperplanes
`gradientFaceHyperplane x g j` for `j ≠ i`. -/
theorem existsUnique_mem_gradientFaceHyperplane_of_ne
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) :
    ∃! v, ∀ j, j ≠ i → v ∈ gradientFaceHyperplane x g j := by
  refine ⟨polyhedronVertex x h0 g i, fun j hji ↦ polyhedronVertex_inner_of_ne x h0 g hji,
    fun v hv ↦ (faceEvalEquiv x h0 i).injective ?_⟩
  ext k
  simpa [faceEvalEquiv_apply] using hv (i.succAbove k) (Fin.succAbove_ne i k)

/-- The intersection of the `d` face hyperplanes other than the `i`-th is the singleton
`{polyhedronVertex x h0 g i}`. -/
theorem iInter_gradientFaceHyperplane_eq_singleton
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) :
    ⋂ j ∈ ({i}ᶜ : Set (Fin (d + 1))), gradientFaceHyperplane x g j =
      {polyhedronVertex x h0 g i} := by
  ext v
  simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun hv ↦ (existsUnique_mem_gradientFaceHyperplane_of_ne x g h0 i).unique hv
    (fun j hji ↦ polyhedronVertex_inner_of_ne x h0 g hji),
    fun hv j hji ↦ hv ▸ polyhedronVertex_inner_of_ne x h0 g hji⟩

end FaceOperatorsAndVertices

section SlackDualityAndMainTheorems

variable {d : ℕ}

/-- The weighted slack scalar `∑ m, a m * ⟪g m, x m⟫_ℝ`. -/
noncomputable def feasibleSlack (a : Fin (d + 1) → ℝ)
    (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m, a m * ⟪g m, x m⟫_ℝ

/-- Definitional formula for `feasibleSlack`. -/
theorem feasibleSlack_def (a : Fin (d + 1) → ℝ)
    (x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :
    feasibleSlack a x g = ∑ m, a m * ⟪g m, x m⟫_ℝ := rfl

variable {a : Fin (d + 1) → ℝ} {x g : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}

private lemma sum_mul_inner_eq_zero (ha_zero : ∑ m, a m • x m = 0)
    (v : EuclideanSpace ℝ (Fin d)) : ∑ m, a m * ⟪v, x m⟫_ℝ = 0 := by
  rw [show ∑ m, a m * ⟪v, x m⟫_ℝ = ⟪v, ∑ m, a m • x m⟫_ℝ by
    rw [inner_sum]; exact Finset.sum_congr rfl fun m _ ↦ (inner_smul_right _ _ _).symm,
    ha_zero, inner_zero_right]

/-- Nonemptiness of `feasibleGradientSet x g` implies `0 ≤ feasibleSlack a x g`. -/
theorem feasibleSlack_nonneg_of_nonempty (ha_nonneg : ∀ m, 0 ≤ a m) (ha_zero : ∑ m, a m • x m = 0)
    (hA : (feasibleGradientSet x g).Nonempty) : 0 ≤ feasibleSlack a x g := by
  obtain ⟨v, hv⟩ := hA
  calc (0 : ℝ) = ∑ m, a m * ⟪v, x m⟫_ℝ := (sum_mul_inner_eq_zero ha_zero v).symm
    _ ≤ ∑ m, a m * ⟪g m, x m⟫_ℝ :=
      Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hv m) (ha_nonneg m)

/-- **Exact duality identity**: when `∑ m, a m • x m = 0`, the weighted slack of every vertex
`polyhedronVertex x h0 g i` against its opposite face equals `feasibleSlack a x g`. -/
theorem weight_mul_slack_eq_feasibleSlack
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_zero : ∑ m, a m • x m = 0) (i : Fin (d + 1)) :
    a i * (⟪g i, x i⟫_ℝ - ⟪polyhedronVertex x h0 g i, x i⟫_ℝ) = feasibleSlack a x g := by
  have hsub : feasibleSlack a x g =
      ∑ m, a m * (⟪g m, x m⟫_ℝ - ⟪polyhedronVertex x h0 g i, x m⟫_ℝ) := by
    simp only [feasibleSlack_def, mul_sub, Finset.sum_sub_distrib,
      sum_mul_inner_eq_zero ha_zero (polyhedronVertex x h0 g i)]
    ring
  rw [hsub, Finset.sum_eq_single i]
  · intro m _ hmi; rw [polyhedronVertex_inner_of_ne x h0 g hmi, sub_self, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Exact edge-normal inner product `⟪v_j - v_i, x_i⟫_ℝ = feasibleSlack a x g / a_i` for `i ≠ j`. -/
theorem inner_vertex_sub_eq_slack_div
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪polyhedronVertex x h0 g j - polyhedronVertex x h0 g i, x i⟫_ℝ =
      feasibleSlack a x g / a i := by
  rw [inner_sub_left, polyhedronVertex_inner_of_ne x h0 g hij, eq_div_iff (ha_pos i).ne', mul_comm]
  exact weight_mul_slack_eq_feasibleSlack h0 ha_zero i

/-- Opposite edge-normal ratio identity
`⟪v_j - v_i, x_i⟫_ℝ = (a_j / a_i) * ⟪v_i - v_j, x_j⟫_ℝ` for `i ≠ j`. -/
theorem inner_vertex_sub_eq_ratio
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0) {i j : Fin (d + 1)} (hij : i ≠ j) :
    ⟪polyhedronVertex x h0 g j - polyhedronVertex x h0 g i, x i⟫_ℝ =
      (a j / a i) * ⟪polyhedronVertex x h0 g i - polyhedronVertex x h0 g j, x j⟫_ℝ := by
  rw [inner_vertex_sub_eq_slack_div h0 ha_pos ha_zero hij,
    inner_vertex_sub_eq_slack_div h0 ha_pos ha_zero hij.symm]
  have hai := (ha_pos i).ne'
  have haj := (ha_pos j).ne'
  field_simp

/-- Sign-agreement lemma: all edge-normal inner products `⟪v_j - v_i, x_i⟫_ℝ` (`i ≠ j`) share the
same sign. -/
theorem sign_inner_vertex_sub_eq
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0)
    {i j k l : Fin (d + 1)} (hij : i ≠ j) (hkl : k ≠ l) :
    Real.sign ⟪polyhedronVertex x h0 g j - polyhedronVertex x h0 g i, x i⟫_ℝ =
      Real.sign ⟪polyhedronVertex x h0 g l - polyhedronVertex x h0 g k, x k⟫_ℝ := by
  rw [inner_vertex_sub_eq_slack_div h0 ha_pos ha_zero hij,
    inner_vertex_sub_eq_slack_div h0 ha_pos ha_zero hkl]
  rcases lt_trichotomy (feasibleSlack a x g) 0 with hneg | hzero | hpos
  · rw [Real.sign_of_neg (div_neg_of_neg_of_pos hneg (ha_pos i)),
      Real.sign_of_neg (div_neg_of_neg_of_pos hneg (ha_pos k))]
  · simp [hzero]
  · rw [Real.sign_of_pos (div_pos hpos (ha_pos i)),
      Real.sign_of_pos (div_pos hpos (ha_pos k))]

private lemma inner_sum_smul_polyhedronVertex
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (c : Fin (d + 1) → ℝ) (j : Fin (d + 1)) :
    ⟪∑ i, c i • polyhedronVertex x h0 g i, x j⟫_ℝ =
      (∑ i, c i) * ⟪g j, x j⟫_ℝ - c j * (⟪g j, x j⟫_ℝ - ⟪polyhedronVertex x h0 g j, x j⟫_ℝ) := by
  rw [sum_inner]
  have hdecomp : ∑ i, ⟪c i • polyhedronVertex x h0 g i, x j⟫_ℝ =
      (∑ i, c i) * ⟪g j, x j⟫_ℝ -
        ∑ i, c i * (⟪g j, x j⟫_ℝ - ⟪polyhedronVertex x h0 g i, x j⟫_ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_left]; simp only [RCLike.conj_to_real]; ring
  have hzero : ∑ i, c i * (⟪g j, x j⟫_ℝ - ⟪polyhedronVertex x h0 g i, x j⟫_ℝ) =
      c j * (⟪g j, x j⟫_ℝ - ⟪polyhedronVertex x h0 g j, x j⟫_ℝ) := by
    rw [Finset.sum_eq_single j]
    · intro i _ hij; rw [polyhedronVertex_inner_of_ne x h0 g hij.symm, sub_self, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hdecomp, hzero]

private lemma tangent_le_of_convexOn_of_differentiableAt
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ s f) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ s) (hv : v ∈ s)
    (hdu : DifferentiableAt ℝ f u) : f u + ⟪gradient f u, v - u⟫_ℝ ≤ f v := by
  have hfd : HasFDerivAt f (innerSL ℝ (gradient f u)) (u + (0 : ℝ) • (v - u)) := by
    simpa using hasGradientAt_iff_hasFDerivAt_innerSL.mp hdu.hasGradientAt
  have hpath : HasDerivAt (fun t : ℝ ↦ u + t • (v - u)) (v - u) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (v - u)).const_add u
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (u + t • (v - u))) ⟪gradient f u, v - u⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply] using (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt
  have hslope_le :
      ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun r : ℝ ↦ f (u + r • (v - u))) 0 t ≤ f v - f u := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hconv := hf.2 hu hv (show 0 ≤ 1 - t by linarith [ht.2]) ht.1.le (by ring)
    rw [show (1 - t) • u + t • v = u + t • (v - u) by rw [smul_sub, sub_smul, one_smul]; abel]
      at hconv
    simp only [slope_def_field, sub_zero, zero_smul, add_zero, smul_eq_mul] at hconv ⊢
    exact (div_le_iff₀ ht.1).mpr (by linarith)
  linarith [le_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
    (nhdsWithin_mono _ fun _ ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))) hslope_le]

private lemma inner_gradient_lt_of_strictConvexOn
    {s : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : StrictConvexOn ℝ s f) {u v : EuclideanSpace ℝ (Fin d)} (hu : u ∈ s) (hv : v ∈ s)
    (huv : u ≠ v) (hdu : DifferentiableAt ℝ f u) (hdv : DifferentiableAt ℝ f v) :
    ⟪gradient f u, v - u⟫_ℝ < ⟪gradient f v, v - u⟫_ℝ := by
  let m : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v
  have hm : m ∈ s := hf.1 hu hv (by norm_num) (by norm_num) (by norm_num)
  have hstrict :=
    hf.2 hu hv huv (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have h1 := tangent_le_of_convexOn_of_differentiableAt hf.convexOn hu hm hdu
  have h2 := tangent_le_of_convexOn_of_differentiableAt hf.convexOn hv hm hdv
  rw [show m - u = (1 / 2 : ℝ) • (v - u) by dsimp only [m]; rw [smul_sub]; module,
    inner_smul_right] at h1
  rw [show m - v = -((1 / 2 : ℝ) • (v - u)) by dsimp only [m]; rw [smul_sub]; module,
    inner_neg_right, inner_smul_right] at h2
  linarith

/-- For a convex function `fStar` differentiable at `xStar` and each `x i`, `gradient fStar xStar`
belongs to `feasibleGradientSetAt`. -/
theorem gradient_mem_feasibleGradientSetAt {xStar : EuclideanSpace ℝ (Fin d)}
    {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hxStar : xStar ∈ convexHull ℝ (Set.range x))
    (hdStar : DifferentiableAt ℝ fStar xStar) (hdx : ∀ i, DifferentiableAt ℝ fStar (x i)) :
    gradient fStar xStar ∈
      feasibleGradientSetAt xStar x (fun i ↦ gradient fStar (x i)) := fun i ↦ by
  have hi := subset_convexHull ℝ (Set.range x) (Set.mem_range_self i)
  have h1 := tangent_le_of_convexOn_of_differentiableAt hf hxStar hi hdStar
  have h2 := tangent_le_of_convexOn_of_differentiableAt hf hi hxStar (hdx i)
  rw [show xStar - x i = -(x i - xStar) by abel, inner_neg_right] at h2
  linarith

/-- For a convex function `fStar` differentiable at `0` and each `x i`, `gradient fStar 0` belongs
to `feasibleGradientSet`. -/
theorem gradient_mem_feasibleGradientSet {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range x))
    (hd0 : DifferentiableAt ℝ fStar 0) (hdx : ∀ i, DifferentiableAt ℝ fStar (x i)) :
    gradient fStar 0 ∈ feasibleGradientSet x (fun i ↦ gradient fStar (x i)) := by
  simpa using gradient_mem_feasibleGradientSetAt hf h0 hd0 hdx

/-- Whenever `feasibleGradientSet x g` is nonempty, every vertex belongs to it. -/
theorem polyhedronVertex_mem_feasibleGradientSet
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hA : (feasibleGradientSet x g).Nonempty) (i : Fin (d + 1)) :
    polyhedronVertex x h0 g i ∈ feasibleGradientSet x g := by
  obtain ⟨a, ha_pos, _, ha_zero⟩ := exists_pos_barycentric_of_zero_mem_interior_convexHull h0
  have hS := feasibleSlack_nonneg_of_nonempty (fun m ↦ (ha_pos m).le) ha_zero hA
  intro j
  by_cases hji : j = i
  · subst hji
    have hmul : 0 ≤ a j * (⟪g j, x j⟫_ℝ - ⟪polyhedronVertex x h0 g j, x j⟫_ℝ) := by
      rw [weight_mul_slack_eq_feasibleSlack h0 ha_zero j]; exact hS
    linarith [nonneg_of_mul_nonneg_right hmul (ha_pos j)]
  · rw [polyhedronVertex_inner_of_ne x h0 g hji]

private lemma barycentric_repr_of_mem_feasibleGradientSet
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0)
    (hS : 0 < feasibleSlack a x g) {w : EuclideanSpace ℝ (Fin d)}
    (hw : w ∈ feasibleGradientSet x g) :
    let μ : Fin (d + 1) → ℝ := fun i ↦ a i * (⟪g i, x i⟫_ℝ - ⟪w, x i⟫_ℝ) / feasibleSlack a x g
    (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i = 1 ∧ ∑ i, μ i • polyhedronVertex x h0 g i = w := by
  intro μ
  have hμ_nn : ∀ i, 0 ≤ μ i := fun i ↦
    div_nonneg (mul_nonneg (ha_pos i).le (sub_nonneg.mpr (hw i))) hS.le
  have hμ_sum : ∑ i, μ i = 1 := by
    have hnum : ∑ i, a i * (⟪g i, x i⟫_ℝ - ⟪w, x i⟫_ℝ) = feasibleSlack a x g := by
      simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_inner_eq_zero ha_zero w, sub_zero]; rfl
    rw [← Finset.sum_div, hnum, div_self hS.ne']
  refine ⟨hμ_nn, hμ_sum, (faceEvalEquiv x h0 0).injective ?_⟩
  ext k
  set j : Fin (d + 1) := (0 : Fin (d + 1)).succAbove k
  rw [faceEvalEquiv_apply, faceEvalEquiv_apply]
  rw [inner_sum_smul_polyhedronVertex h0 μ j, hμ_sum, one_mul]
  have hslack := weight_mul_slack_eq_feasibleSlack (g := g) h0 ha_zero j
  have hprod : μ j * (⟪g j, x j⟫_ℝ - ⟪polyhedronVertex x h0 g j, x j⟫_ℝ) =
      ⟪g j, x j⟫_ℝ - ⟪w, x j⟫_ℝ := by
    dsimp only [μ]
    rw [div_mul_eq_mul_div, mul_assoc, mul_left_comm, hslack, mul_div_cancel_right₀ _ hS.ne']
  linarith

/-- **V-representation of the feasible gradient polyhedron**: whenever `feasibleGradientSet x g`
is nonempty and `0 ∈ interior (convexHull ℝ (Set.range x))`, it equals the convex hull of its
`d + 1` vertices. -/
theorem feasibleGradientSet_eq_convexHull_vertices
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hA : (feasibleGradientSet x g).Nonempty) :
    feasibleGradientSet x g = convexHull ℝ (Set.range (polyhedronVertex x h0 g)) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (by
    rintro _ ⟨i, rfl⟩; exact polyhedronVertex_mem_feasibleGradientSet h0 hA i)
    (isConvexPolyhedron_feasibleGradientSet x g).convex)
  obtain ⟨a, ha_pos, _, ha_zero⟩ := exists_pos_barycentric_of_zero_mem_interior_convexHull h0
  intro w hw
  rcases eq_or_lt_of_le (feasibleSlack_nonneg_of_nonempty (fun m ↦ (ha_pos m).le) ha_zero hA) with
    hS0 | hS_pos
  · have hsum0 : ∑ i, a i * (⟪g i, x i⟫_ℝ - ⟪w, x i⟫_ℝ) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, sum_mul_inner_eq_zero ha_zero w, sub_zero]
      exact hS0.symm
    have heq_all : ∀ i, ⟪w, x i⟫_ℝ = ⟪g i, x i⟫_ℝ := fun i ↦ by
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
        mul_nonneg (ha_pos m).le (sub_nonneg.mpr (hw m))).mp hsum0 i (Finset.mem_univ i)
      linarith [(mul_eq_zero.mp hterm0).resolve_left (ha_pos i).ne']
    have hw0 := (existsUnique_mem_gradientFaceHyperplane_of_ne x g h0 0).unique
      (fun j _ ↦ heq_all j) (fun j hj ↦ polyhedronVertex_inner_of_ne x h0 g hj)
    exact hw0 ▸ subset_convexHull ℝ _ (Set.mem_range_self 0)
  · obtain ⟨hμ_nn, hμ_sum, hμ_comb⟩ :=
      barycentric_repr_of_mem_feasibleGradientSet h0 ha_pos ha_zero hS_pos hw
    rw [show w = Finset.univ.centerMass
      (fun i ↦ a i * (⟪g i, x i⟫_ℝ - ⟪w, x i⟫_ℝ) / feasibleSlack a x g)
      (polyhedronVertex x h0 g) by
      simp only [Finset.centerMass, hμ_sum, inv_one, one_smul]; exact hμ_comb.symm]
    exact Finset.centerMass_mem_convexHull Finset.univ (fun i _ ↦ hμ_nn i)
      (by linarith) (fun i _ ↦ Set.mem_range_self i)

/-- Nonempty `feasibleGradientSet x g` is compact when `0 ∈ interior (convexHull ℝ (Set.range x))`.
-/
theorem isCompact_feasibleGradientSet
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hA : (feasibleGradientSet x g).Nonempty) : IsCompact (feasibleGradientSet x g) := by
  rw [feasibleGradientSet_eq_convexHull_vertices h0 hA]
  exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

/-- Nonempty `feasibleGradientSet x g` is bounded when
`0 ∈ interior (convexHull ℝ (Set.range x))`. -/
theorem isBounded_feasibleGradientSet
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hA : (feasibleGradientSet x g).Nonempty) : Bornology.IsBounded (feasibleGradientSet x g) :=
  (isCompact_feasibleGradientSet h0 hA).isBounded

/-- **Feasible gradient polyhedron theorem**: if `fStar` is convex on `convexHull ℝ (Set.range x)`,
differentiable at `0` and every `x i`, and `0` lies in the interior of the hull, then `A` is a
compact, bounded convex polyhedron equal to the convex hull of its `d + 1` vertices
`v_i = ⋂_{j ≠ i} F_j`, each of which belongs to `A`. -/
theorem theorem_feasibleGradientPolyhedron {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hd0 : DifferentiableAt ℝ fStar 0) (hdx : ∀ i, DifferentiableAt ℝ fStar (x i)) :
    let g := fun i ↦ gradient fStar (x i)
    let v := polyhedronVertex x h0 g
    TauCeti.IsConvexPolyhedron (feasibleGradientSet x g) ∧
      Bornology.IsBounded (feasibleGradientSet x g) ∧
      IsCompact (feasibleGradientSet x g) ∧
      (∀ i, ⋂ j ∈ ({i}ᶜ : Set (Fin (d + 1))), gradientFaceHyperplane x g j = {v i}) ∧
      (∀ i, v i ∈ feasibleGradientSet x g) ∧
      feasibleGradientSet x g = convexHull ℝ (Set.range v) := by
  intro g v
  have hA : (feasibleGradientSet x g).Nonempty :=
    ⟨gradient fStar 0, gradient_mem_feasibleGradientSet hf (interior_subset h0) hd0 hdx⟩
  exact ⟨isConvexPolyhedron_feasibleGradientSet x g, isBounded_feasibleGradientSet h0 hA,
    isCompact_feasibleGradientSet h0 hA,
    fun i ↦ iInter_gradientFaceHyperplane_eq_singleton x g h0 i,
    fun i ↦ polyhedronVertex_mem_feasibleGradientSet h0 hA i,
    feasibleGradientSet_eq_convexHull_vertices h0 hA⟩

/-- Every vertex strictly satisfies its opposite face inequality iff `0 < feasibleSlack a x g`. -/
theorem polyhedronVertex_inner_lt_iff_feasibleSlack_pos
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0) :
    (∀ i, ⟪polyhedronVertex x h0 g i, x i⟫_ℝ < ⟪g i, x i⟫_ℝ) ↔ 0 < feasibleSlack a x g := by
  refine ⟨fun hlt ↦ ?_, fun hS i ↦ ?_⟩
  · rw [← weight_mul_slack_eq_feasibleSlack h0 ha_zero 0]
    exact mul_pos (ha_pos 0) (sub_pos.mpr (hlt 0))
  · have hmul : 0 < a i * (⟪g i, x i⟫_ℝ - ⟪polyhedronVertex x h0 g i, x i⟫_ℝ) := by
      rw [weight_mul_slack_eq_feasibleSlack h0 ha_zero i]; exact hS
    exact sub_pos.mp (pos_of_mul_pos_right hmul (ha_pos i).le)

/-- When `0 < feasibleSlack a x g`, the `d + 1` vertices are affinely independent. -/
theorem affineIndependent_polyhedronVertex_of_feasibleSlack_pos
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0)
    (hS : 0 < feasibleSlack a x g) : AffineIndependent ℝ (polyhedronVertex x h0 g) := by
  rw [affineIndependent_iff_of_fintype]
  intro w hw_sum hw_vsub j
  have hlin : ∑ i, w i • polyhedronVertex x h0 g i = 0 := by
    rwa [Finset.weightedVSub_eq_linear_combination Finset.univ hw_sum] at hw_vsub
  have h0inner : ⟪∑ i, w i • polyhedronVertex x h0 g i, x j⟫_ℝ = 0 := by
    rw [hlin, inner_zero_left]
  rw [inner_sum_smul_polyhedronVertex h0 w j, hw_sum, zero_mul, zero_sub] at h0inner
  have hslack_pos := sub_pos.mpr
    ((polyhedronVertex_inner_lt_iff_feasibleSlack_pos h0 ha_pos ha_zero).mpr hS j)
  exact (mul_eq_zero.mp (by linarith)).resolve_right hslack_pos.ne'

/-- When `0 < feasibleSlack a x g`, the `i`-th facet equals the convex hull of the opposite `d`
vertices. -/
theorem feasibleGradientSet_inter_faceHyperplane_eq_convexHull
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0)
    (hS : 0 < feasibleSlack a x g) (i : Fin (d + 1)) :
    feasibleGradientSet x g ∩ gradientFaceHyperplane x g i =
      convexHull ℝ (polyhedronVertex x h0 g '' {j | j ≠ i}) := by
  have hlt := (polyhedronVertex_inner_lt_iff_feasibleSlack_pos h0 ha_pos ha_zero).mpr hS
  have hA : (feasibleGradientSet x g).Nonempty := ⟨polyhedronVertex x h0 g 0, fun j ↦ by
    by_cases hj : j = 0
    · subst hj; exact (hlt 0).le
    · rw [polyhedronVertex_inner_of_ne x h0 g hj]⟩
  refine Set.Subset.antisymm ?_ (convexHull_min (by
    rintro _ ⟨j, hji, rfl⟩
    exact ⟨polyhedronVertex_mem_feasibleGradientSet h0 hA j,
      polyhedronVertex_inner_of_ne x h0 g hji.symm⟩)
    ((isConvexPolyhedron_feasibleGradientSet x g).convex.inter
      (convex_gradientFaceHyperplane x g i)))
  rintro w ⟨hwA, hwF⟩
  obtain ⟨hμ_nn, hμ_sum, hμ_comb⟩ :=
    barycentric_repr_of_mem_feasibleGradientSet h0 ha_pos ha_zero hS hwA
  let μ : Fin (d + 1) → ℝ := fun j ↦ a j * (⟪g j, x j⟫_ℝ - ⟪w, x j⟫_ℝ) / feasibleSlack a x g
  have hμi : μ i = 0 := by
    dsimp only [μ]; rw [mem_gradientFaceHyperplane.mp hwF, sub_self, mul_zero, zero_div]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, μ j = 1 := by
    have hadd := Finset.add_sum_erase Finset.univ μ (Finset.mem_univ i)
    rw [hμi, zero_add] at hadd; exact hadd.trans hμ_sum
  have hcomb_erase : ∑ j ∈ Finset.univ.erase i, μ j • polyhedronVertex x h0 g j = w := by
    have hadd := Finset.add_sum_erase Finset.univ
      (fun j ↦ μ j • polyhedronVertex x h0 g j) (Finset.mem_univ i)
    rw [hμi, zero_smul, zero_add] at hadd; exact hadd.trans hμ_comb
  rw [show w = (Finset.univ.erase i).centerMass μ (polyhedronVertex x h0 g) by
    simp only [Finset.centerMass, hsum_erase, inv_one, one_smul]; exact hcomb_erase.symm]
  exact Finset.centerMass_mem_convexHull (Finset.univ.erase i) (fun j _ ↦ hμ_nn j)
    (by linarith) (fun j hj ↦ ⟨j, (Finset.mem_erase.mp hj).1, rfl⟩)

/-- Strict convexity on `convexHull ℝ (Set.range x)` with `1 ≤ d` forces
`0 < feasibleSlack a x (fun i ↦ gradient fStar (x i))`. -/
theorem feasibleSlack_pos_of_strictConvexOn (hd : 1 ≤ d) {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0)
    (hf : StrictConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hd0 : DifferentiableAt ℝ fStar 0) (hdx : ∀ i, DifferentiableAt ℝ fStar (x i)) :
    0 < feasibleSlack a x (fun i ↦ gradient fStar (x i)) := by
  have hlt : ∀ i : Fin (d + 1),
      a i * ⟪gradient fStar 0, x i⟫_ℝ < a i * ⟪gradient fStar (x i), x i⟫_ℝ := fun i ↦ by
    have hgrad := inner_gradient_lt_of_strictConvexOn hf (interior_subset h0)
      (subset_convexHull ℝ _ (Set.mem_range_self i))
      (ne_zero_of_zero_mem_interior_convexHull hd h0 i).symm hd0 (hdx i)
    simp only [sub_zero] at hgrad
    exact mul_lt_mul_of_pos_left hgrad (ha_pos i)
  calc (0 : ℝ) = ∑ i, a i * ⟪gradient fStar 0, x i⟫_ℝ :=
        (sum_mul_inner_eq_zero ha_zero (gradient fStar 0)).symm
    _ < ∑ i, a i * ⟪gradient fStar (x i), x i⟫_ℝ :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt i

/-- **Sharp non-degeneracy theorem for the feasible gradient polyhedron**: characterizes strict
face inequalities, affine independence and distinctness of vertices, facet V-representations and
distinctness of facets via `0 < feasibleSlack a x g`, and establishes automatic strictness under
strict convexity with `1 ≤ d`. -/
theorem theorem_feasibleGradientPolyhedron_strict {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (ha_pos : ∀ m, 0 < a m) (ha_zero : ∑ m, a m • x m = 0)
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hd0 : DifferentiableAt ℝ fStar 0) (hdx : ∀ i, DifferentiableAt ℝ fStar (x i)) :
    let g := fun i ↦ gradient fStar (x i)
    let v := polyhedronVertex x h0 g
    0 ≤ feasibleSlack a x g ∧
      ((∀ i, ⟪v i, x i⟫_ℝ < ⟪g i, x i⟫_ℝ) ↔ 0 < feasibleSlack a x g) ∧
      (0 < feasibleSlack a x g →
        AffineIndependent ℝ v ∧
          Function.Injective v ∧
          (∀ i, feasibleGradientSet x g ∩ gradientFaceHyperplane x g i =
            convexHull ℝ (v '' {j | j ≠ i})) ∧
          Function.Injective (fun i ↦ feasibleGradientSet x g ∩ gradientFaceHyperplane x g i)) ∧
      (StrictConvexOn ℝ (convexHull ℝ (Set.range x)) fStar → 1 ≤ d →
        0 < feasibleSlack a x g) := by
  intro g v
  have hA : (feasibleGradientSet x g).Nonempty :=
    ⟨gradient fStar 0, gradient_mem_feasibleGradientSet hf (interior_subset h0) hd0 hdx⟩
  refine ⟨feasibleSlack_nonneg_of_nonempty (fun m ↦ (ha_pos m).le) ha_zero hA,
    polyhedronVertex_inner_lt_iff_feasibleSlack_pos h0 ha_pos ha_zero, fun hS ↦ ?_,
    fun hsc hd ↦ feasibleSlack_pos_of_strictConvexOn hd h0 ha_pos ha_zero hsc hd0 hdx⟩
  have haff := affineIndependent_polyhedronVertex_of_feasibleSlack_pos h0 ha_pos ha_zero hS
  have hlt := (polyhedronVertex_inner_lt_iff_feasibleSlack_pos h0 ha_pos ha_zero).mpr hS
  refine ⟨haff, haff.injective,
    fun i ↦ feasibleGradientSet_inter_faceHyperplane_eq_convexHull h0 ha_pos ha_zero hS i,
    fun i j hij ↦ by_contra fun hne ↦ ?_⟩
  dsimp only at hij
  have hmem : v j ∈ feasibleGradientSet x g ∩ gradientFaceHyperplane x g i :=
    ⟨polyhedronVertex_mem_feasibleGradientSet h0 hA j,
      polyhedronVertex_inner_of_ne x h0 g hne⟩
  rw [hij] at hmem
  exact (hlt j).ne hmem.2

end SlackDualityAndMainTheorems

section ShiftedPolyhedron

variable {d : ℕ} (xStar : EuclideanSpace ℝ (Fin d))
  (x : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
  (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
  (g : Fin (d + 1) → EuclideanSpace ℝ (Fin d))

/-- The `i`-th polyhedron vertex at an arbitrary interior point of interest `xStar`. -/
noncomputable def polyhedronVertexAt (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  polyhedronVertex (fun k ↦ x k - xStar) (zero_mem_interior_convexHull_sub hxStar) g i

/-- Definitional formula for `polyhedronVertexAt`. -/
theorem polyhedronVertexAt_def (i : Fin (d + 1)) :
    polyhedronVertexAt xStar x hxStar g i =
      polyhedronVertex (fun k ↦ x k - xStar) (zero_mem_interior_convexHull_sub hxStar) g i := rfl

/-- For `j ≠ i`, `⟪polyhedronVertexAt xStar x hxStar g i, x j - xStar⟫_ℝ = ⟪g j, x j - xStar⟫_ℝ`.
-/
theorem polyhedronVertexAt_inner_of_ne {i j : Fin (d + 1)} (hji : j ≠ i) :
    ⟪polyhedronVertexAt xStar x hxStar g i, x j - xStar⟫_ℝ = ⟪g j, x j - xStar⟫_ℝ :=
  polyhedronVertex_inner_of_ne (fun k ↦ x k - xStar)
    (zero_mem_interior_convexHull_sub hxStar) g hji

/-- The intersection of the `d` shifted face hyperplanes other than the `i`-th is the singleton
`{polyhedronVertexAt xStar x hxStar g i}`. -/
theorem iInter_gradientFaceHyperplaneAt_eq_singleton (i : Fin (d + 1)) :
    ⋂ j ∈ ({i}ᶜ : Set (Fin (d + 1))), gradientFaceHyperplaneAt xStar x g j =
      {polyhedronVertexAt xStar x hxStar g i} :=
  iInter_gradientFaceHyperplane_eq_singleton (fun k ↦ x k - xStar) g
    (zero_mem_interior_convexHull_sub hxStar) i

/-- At `xStar = 0`, `polyhedronVertexAt` agrees with `polyhedronVertex`. -/
theorem polyhedronVertexAt_zero
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (convexHull ℝ (Set.range x)))
    (i : Fin (d + 1)) :
    polyhedronVertexAt 0 x h0 g i = polyhedronVertex x h0 g i :=
  (existsUnique_mem_gradientFaceHyperplane_of_ne x g h0 i).unique
    (fun j hji ↦ by simpa using polyhedronVertexAt_inner_of_ne 0 x h0 g hji)
    (fun j hji ↦ polyhedronVertex_inner_of_ne x h0 g hji)

/-- **Shifted feasible gradient polyhedron theorem**: lifts the polyhedron characterization to an
arbitrary interior point of interest `xStar`. -/
theorem theorem_feasibleGradientPolyhedronAt {x : Fin (d + 1) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {fStar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hxStar : xStar ∈ interior (convexHull ℝ (Set.range x)))
    (hf : ConvexOn ℝ (convexHull ℝ (Set.range x)) fStar)
    (hdStar : DifferentiableAt ℝ fStar xStar) (hdx : ∀ i, DifferentiableAt ℝ fStar (x i)) :
    let g := fun i ↦ gradient fStar (x i)
    let v := polyhedronVertexAt xStar x hxStar g
    TauCeti.IsConvexPolyhedron (feasibleGradientSetAt xStar x g) ∧
      Bornology.IsBounded (feasibleGradientSetAt xStar x g) ∧
      IsCompact (feasibleGradientSetAt xStar x g) ∧
      (∀ i, ⋂ j ∈ ({i}ᶜ : Set (Fin (d + 1))), gradientFaceHyperplaneAt xStar x g j = {v i}) ∧
      (∀ i, v i ∈ feasibleGradientSetAt xStar x g) ∧
      feasibleGradientSetAt xStar x g = convexHull ℝ (Set.range v) := by
  intro g v
  have h0' := zero_mem_interior_convexHull_sub hxStar
  have hA' : (feasibleGradientSet (fun k ↦ x k - xStar) g).Nonempty :=
    ⟨gradient fStar xStar,
      gradient_mem_feasibleGradientSetAt hf (interior_subset hxStar) hdStar hdx⟩
  exact ⟨isConvexPolyhedron_feasibleGradientSetAt xStar x g,
    isBounded_feasibleGradientSet h0' hA', isCompact_feasibleGradientSet h0' hA',
    fun i ↦ iInter_gradientFaceHyperplaneAt_eq_singleton xStar x hxStar g i,
    fun i ↦ polyhedronVertex_mem_feasibleGradientSet h0' hA' i,
    feasibleGradientSet_eq_convexHull_vertices h0' hA'⟩

end ShiftedPolyhedron

end Papers.arxiv_2201_10364
